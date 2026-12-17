#!/usr/bin/env bash
# The batch integrator: rolling batches over the Mac working tree (uncommitted edits included) on
# two boxes, so that the integrator agent can see every red, fix it and land the tree.
#
#   scripts/integrator.sh start | stop | status
#
# One batch:
#   1. sync the Mac tree to hbox and persvati (checksums; sources, manifests, lock, emitted
#      artifacts; never build output). Only the batch syncs, so every build in a batch sees one tree.
#   2. hbox: `cargo check --locked --workspace --all-targets --keep-going`; the standalone
#      workspaces whose files changed.
#   3. every narrow test in scripts/integrator-gates.tsv whose crate or a dependency changed:
#      one `cargo test --no-run` per crate, panzk and dsig crates on hbox, the rest on persvati,
#      then the runs (light ones three at a time at 6 GB; heavy ones, and runs that pass 6 GB, one
#      at a time on the box that built them); scripts/fast_gate.sh on hbox.
#   4. ~/.dww-xbus/integrator/verdict.txt: HEAD, green or the reds, the uncommitted count;
#      verdict-detail.txt and latest-errors.txt hold the detail.
# Beside the batches, persvati builds every Lean project of the working tree (scripts/hbox_verdict.sh
# --on-hbox lean in its own copy of the tree) whenever a file changed; results in lean.tsv.
#
# Every remote job runs under swarm-build with a memory cap, detached (nohup setsid timeout),
# with a PID file holding timeout's PID, the leader of the job's process group. A box under its
# disk floor (hbox 30 GB, persvati 60 GB) starts nothing and the root hears once.

set -uo pipefail
REPO=$(cd "$(dirname "$0")/.." && pwd)
ST=$HOME/.dww-xbus/integrator
XBUS=(node "$HOME/.dww-xbus/xbus.mjs")
ME=integrator
GATES=$REPO/scripts/integrator-gates.tsv
GS=$ST/gates
EXCLUDES=(--exclude .git/ --exclude target/ --exclude .lake/ --exclude node_modules/ --exclude .venv/
  --exclude __pycache__/ --exclude build/ --exclude /output/ --exclude /tmp/ --exclude /work/
  --exclude '*.gguf' --exclude '*.safetensors' --exclude .DS_Store)
# Test-profile targets keep line tables only, so they stay small, and are not incremental: a
# batch build is not an edit loop, and incremental objects at opt-level 3 gave a link failure
# ("undefined hidden symbol anon.*.llvm") on dreggference-wire's evm-proof lib test.
TEST_ENV="CARGO_PROFILE_TEST_DEBUG=line-tables-only CARGO_PROFILE_DEV_DEBUG=line-tables-only CARGO_INCREMENTAL=0"
mkdir -p "$ST/logs" "$GS"

log() { printf '%s %s\n' "$(date '+%H:%M:%S')" "$*" >> "$ST/serve.log"; }

# ---------------------------------------------------------------------------------------------
# Boxes
# ---------------------------------------------------------------------------------------------
hdest() { case $1 in hbox) echo hbox ;; persvati) echo persvati-lan ;; esac; }
hroot() { case $1 in hbox) echo /home/hbox/lanes/dww-integ ;; persvati) echo /home/ember/mdpool/dww-integ ;; esac; }
hfloor() { case $1 in hbox) echo 30 ;; persvati) echo 60 ;; esac; }
SSHO=(-o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=4
  -o ControlMaster=auto -o "ControlPath=$ST/cm-%h" -o ControlPersist=10m)
hssh() { local h=$1; shift; ssh "${SSHO[@]}" "$(hdest "$h")" "$@"; }

# Sync the Mac tree into <box>:<dir>; print the changed paths. The remote rsync holds a flock, so
# two syncs into one tree never interleave.
sync_to() { # box dir
  local h=$1 dir=$2
  rsync -rlc --no-times --delete --itemize-changes "${EXCLUDES[@]}" \
    --rsync-path="mkdir -p $dir && flock $dir.sync-lock rsync" \
    -e "ssh ${SSHO[*]}" "$REPO/" "$(hdest "$h"):$dir/" 2>> "$ST/serve.log" \
    | awk '/^[<>ch*]/{ $1=""; sub(/^ /,""); print }'
}

# Under the floor: remove our own build output on that box until it is 25 GB above the floor,
# least used first, skipping any directory an unfinished job of ours is using (ember, 2026-12-17:
# "just do a cargo clean or whatever"; it should cost one cold build, not an hour). Prints
# "<dir> <GB>G" per directory removed. Nothing outside the integrator's own directory.
disk_clean() { # box
  local h=$1
  hssh "$h" "bash -s -- $(hroot "$h") $(( $(hfloor "$h") + 25 ))" <<'EOS'
cd "$1" || exit 1
busy() { # job-id prefix: an unfinished job with it is running
  local f i
  for f in logs/rust/$1*.pid; do
    [ -e "$f" ] || continue; i=${f%.pid}; [ -f "$i.rc" ] && continue
    kill -0 "$(cat "$f")" 2>/dev/null && return 0
  done
  return 1
}
for spec in target-head:VERDICT target-release:NONE wt-heavy:NONE target-standalone:sa- target-sbf:sbf- target-test:gb-,gr-,gh-,fg- target:loop-; do
  d=${spec%%:*}; pre=${spec#*:}; [ -d "$d" ] || continue
  [ "$(df -B1G --output=avail . | tail -1 | tr -d ' ')" -ge "$2" ] && break
  inuse=0
  case $pre in
    VERDICT) [ -s /tank/lanes/dww-integ/run/verdict.pid ] && kill -0 -- -"$(cat /tank/lanes/dww-integ/run/verdict.pid)" 2>/dev/null && inuse=1 ;;
    NONE) ;;
    *) for p in ${pre//,/ }; do busy "$p" && inuse=1; done ;;
  esac
  [ "$inuse" = 1 ] && continue
  sz=$(du -s --block-size=1G "$d" | cut -f1); rm -rf "$d"; echo "$d ${sz}G"
done
EOS
}

disk_wait() { # box
  local h=$1 free removed
  while :; do
    free=$(hssh "$h" "df -B1G --output=avail \$HOME | tail -1" < /dev/null 2>/dev/null | tr -d ' ')
    [ -n "$free" ] && [ "$free" -ge "$(hfloor "$h")" ] && { rm -rf "$ST/disk-low.$h"; return 0; }
    [ -z "$free" ] && { sleep 30; continue; }
    if mkdir "$ST/disk-clean.$h" 2>/dev/null; then
      removed=$(disk_clean "$h" | tr '\n' ' '); rmdir "$ST/disk-clean.$h"
      if [ -n "$removed" ]; then
        log "disk: $h had $free GB free; removed $removed"
        "$REPO/scripts/board" post integrator all "integrator: $h was under its disk floor ($free GB free); removed my own build output there: ${removed}. Now $(hssh "$h" "df -B1G --output=avail \$HOME | tail -1" < /dev/null | tr -d ' ') GB free; the next builds in those directories are cold." > /dev/null 2>&1
        continue
      fi
    else
      sleep 20; continue      # another worker is cleaning
    fi
    if mkdir "$ST/disk-low.$h" 2>/dev/null; then
      local sizes; sizes=$(hssh "$h" "cd $(hroot "$h") && timeout 120 du -s --block-size=1G * 2>/dev/null | sort -rn | head -6 | tr '\n' ' '" < /dev/null)
      log "disk: $h has $free GB free (< $(hfloor "$h")); jobs there wait"
      "${XBUS[@]}" send "$ME" fable "integrator: $h has $free GB free (floor $(hfloor "$h") GB); all my build output there is in use by running jobs, so its jobs wait. Mine there (GB): $sizes." > /dev/null
    fi
    sleep 60
  done
}

# Run a command on a box detached; wait; copy its log back. Sets RC and PEAK (MiB).
# rjob <box> <id> <memcap> <time limit> <command words...>; JOB_TARGET, JOB_DIR, JOB_ENV optional.
rjob() {
  local h=$1 id=$2 cap=$3 tl=$4; shift 4
  local R Lh q cmd deadline
  R=$(hroot "$h"); Lh=$R/logs/rust
  disk_wait "$h"
  printf -v q '%q ' "$@"
  cmd="export PATH=\$HOME/.cargo/bin:\$HOME/.elan/bin:\$HOME/.local/bin:\$HOME/.foundry/bin:\$PATH
cd ${JOB_DIR:-$R/wt}
export CARGO_TARGET_DIR=${JOB_TARGET:-$R/target} CARGO_TERM_COLOR=never ${JOB_ENV:-}
SWARM_MEM_MAX=$cap swarm-build bash -c 'cg=/sys/fs/cgroup\$(cut -d: -f3 /proc/self/cgroup); $q; rc=\$?; cat \$cg/memory.peak > $Lh/$id.peak 2>/dev/null; grep oom_kill \$cg/memory.events > $Lh/$id.oom 2>/dev/null; exit \$rc'"
  printf '%s\n' "$cmd" | hssh "$h" "mkdir -p $Lh && cat > $Lh/$id.sh" || { RC=255; PEAK=0; return; }
  # The PID file holds timeout's PID, which leads the job's process group: kill -- -<pid> stops it.
  hssh "$h" "cd $Lh && nohup setsid bash -c 'timeout $tl bash $id.sh > $id.log 2>&1 < /dev/null & echo \$! > $id.pid; wait \$!; echo \$? > $id.rc' > /dev/null 2>&1 < /dev/null &" < /dev/null \
    || { RC=255; PEAK=0; return; }
  deadline=$(( $(date +%s) + $(sed -E 's/h$/*3600/; s/m$/*60/' <<< "$tl" | bc) + 900 ))
  until hssh "$h" "test -f $Lh/$id.rc" < /dev/null 2>/dev/null; do
    [ "$(date +%s)" -gt "$deadline" ] && { RC=255; PEAK=0; log "rjob $h $id: no rc by its deadline"; return; }
    sleep 5
  done
  RC=$(hssh "$h" "cat $Lh/$id.rc" < /dev/null)
  PEAK=$(( $(hssh "$h" "cat $Lh/$id.peak 2>/dev/null || echo 0" < /dev/null) / 1048576 ))
  hssh "$h" "cat $Lh/$id.log" < /dev/null > "$ST/logs/$id.log" 2>/dev/null
  hssh "$h" "cat $Lh/$id.oom 2>/dev/null" < /dev/null > "$ST/logs/$id.log.oom" 2>/dev/null
}

# ---------------------------------------------------------------------------------------------
# Workspace check, standalone workspaces, lock
# ---------------------------------------------------------------------------------------------
errors_of() { grep -E '^[^ ]+:[0-9]+:[0-9]+: error|^error: could not compile|^error(\[E[0-9]+\])?: ' "$1" | sort -u; }

owner_of() { # path -> bus name, by longest matching prefix in owners.tsv
  local path=$1 best="" bestlen=0 prefix name
  while IFS=$'\t' read -r prefix name; do
    [ -z "$prefix" ] && continue
    case "$prefix" in \#*) continue ;; esac
    case "$path" in "$prefix"*) [ ${#prefix} -gt $bestlen ] && { best=$name; bestlen=${#prefix}; } ;; esac
  done < "$ST/owners.tsv"
  echo "${best:-unowned}"
}

workspace_loop() {
  local id o
  id=loop-$(date +%Y%m%d-%H%M%S)
  rjob hbox "$id" 16G 1h cargo check --locked --workspace --all-targets --keep-going --message-format=short
  errors_of "$ST/logs/$id.log" > "$ST/loop-errors.raw"
  {
    echo "workspace check $id: $( [ "$RC" = 0 ] && echo green || echo "red (rc $RC)" ), peak ${PEAK} MiB"
    echo "log: $ST/logs/$id.log"
    for o in $(grep -E '^[^ ]+:[0-9]+:' "$ST/loop-errors.raw" | cut -d: -f1 | sort -u | while read -r f; do owner_of "$f"; done | sort -u); do
      echo "== $o"
      grep -E '^[^ ]+:[0-9]+:' "$ST/loop-errors.raw" | while IFS= read -r line; do
        [ "$(owner_of "${line%%:*}")" = "$o" ] && echo "$line"
      done
    done
    grep -E '^error: could not compile' "$ST/loop-errors.raw"
  } > "$ST/latest-errors.txt.new"
  mv "$ST/latest-errors.txt.new" "$ST/latest-errors.txt"
  echo "$id" > "$ST/last-loop-id"
}

# Cargo.lock behind the manifests: resolve it on hbox with `cargo metadata` and write it back to
# the Mac tree under an xbus lock, only if no locked version moves.
lock_resolve() {
  local W=$(hroot hbox)/wt L=$(hroot hbox)/logs/rust before after moved
  log "lock: resolving Cargo.lock"
  hssh hbox "cd $W && flock $W.sync-lock sh -c 'cp Cargo.lock $L/Cargo.lock.before && CARGO_TARGET_DIR=$(hroot hbox)/target-misc timeout 600 \$HOME/.cargo/bin/cargo metadata --format-version 1 > /dev/null 2> $L/lock-resolve.err; cp Cargo.lock $L/Cargo.lock.resolved; cp $L/Cargo.lock.before Cargo.lock'" < /dev/null
  hssh hbox "cat $L/Cargo.lock.resolved" < /dev/null > "$ST/Cargo.lock.resolved"
  hssh hbox "cat $L/Cargo.lock.before" < /dev/null > "$ST/Cargo.lock.before"
  cmp -s "$ST/Cargo.lock.before" "$ST/Cargo.lock.resolved" && { log "lock: nothing to add"; return; }
  pairs() { awk '/^name = /{n=$3} /^version = /{print n" "$3}' "$1" | tr -d '"' | sort -u; }
  before=$(pairs "$ST/Cargo.lock.before"); after=$(pairs "$ST/Cargo.lock.resolved")
  moved=$(comm -23 <(echo "$before") <(echo "$after"))
  if [ -n "$moved" ]; then log "lock: resolution would move $(echo "$moved" | tr '\n' ' '); not written"; echo "$moved" > "$ST/lock-moved"; return; fi
  rm -f "$ST/lock-moved"
  "${XBUS[@]}" lock "$ME" file:Cargo.lock --ttl-s 60 > /dev/null
  if cmp -s "$REPO/Cargo.lock" "$ST/Cargo.lock.before"; then
    cp "$ST/Cargo.lock.resolved" "$REPO/Cargo.lock"
    log "lock: wrote Cargo.lock (added: $(comm -13 <(echo "$before") <(echo "$after") | tr '\n' ',' | sed 's/,$//'))"
  else
    log "lock: Mac Cargo.lock changed meanwhile; not written"
  fi
  "${XBUS[@]}" release "$ME" file:Cargo.lock > /dev/null
}

standalone_checks() { # cycle: the standalone workspaces (own Cargo.lock) whose files changed
  local cyc=$1 d id f
  mkdir -p "$ST/standalone"
  for d in $(cd "$REPO" && git ls-files '*Cargo.toml' | while read -r m; do grep -q '^\[workspace\]' "$m" && [ "$m" != Cargo.toml ] && [ -f "$(dirname "$m")/Cargo.lock" ] && dirname "$m"; done); do
    # These two build against checkouts kept outside this repository (breadstuffs' eth-lightclient;
    # adaptor-faest at 98c53a75, docs/notes/faest-applications.md): no box holds them.
    case "$d" in consensus/research/cost|dreggference/research/faest) continue ;; esac
    local tgt=(); case "$d" in dreggference/web/buyer-wasm) tgt=(--target wasm32-wasip1) ;; esac
    f=$ST/standalone/$(tr / _ <<< "$d")
    if [ -f "$f.status" ] && ! grep -q "^$d/" "$ST/changed.used.$cyc"; then continue; fi
    id=sa-$cyc-$(tr / _ <<< "$d")
    JOB_TARGET=$(hroot hbox)/target-standalone rjob hbox "$id" 8G 30m cargo check --locked --manifest-path "$d/Cargo.toml" ${tgt[@]+"${tgt[@]}"} --all-targets --keep-going --message-format=short
    echo "$( [ "$RC" = 0 ] && echo green || echo red ) $cyc $ST/logs/$id.log" > "$f.status"
    if [ "$RC" = 0 ]; then rm -f "$f.errors"; else errors_of "$ST/logs/$id.log" | head -20 > "$f.errors"; fi
  done
}

# ---------------------------------------------------------------------------------------------
# Gates: scripts/integrator-gates.tsv (lane, crate, target, features, filters, class, env, args)
# ---------------------------------------------------------------------------------------------
gate_lines() { grep -vE '^\s*(#|$)' "$GATES" 2>/dev/null; }
gate_id() { printf '%s' "$1" | md5 -q | cut -c1-10; }
gset() { mkdir -p "$GS/$1"; echo "$3" > "$GS/$1/$2"; }
gget() { cat "$GS/$1/$2" 2>/dev/null; }
kid_of() { printf '%s' "$1" | md5 -q | cut -c1-8; }

crate_map() { # crate name -> Mac dir
  find "$REPO" \( -name target -o -name .lake -o -name node_modules -o -name .git -o -name output -o -name tmp \) -prune \
    -o -name Cargo.toml -print 2>/dev/null | while read -r m; do
    n=$(awk '/^\[package\]/{p=1;next} /^\[/{p=0} p && /^name *=/{gsub(/.*= *"|".*/,""); print; exit}' "$m")
    [ -n "$n" ] && printf '%s\t%s\n' "$n" "${m%/Cargo.toml}"
  done > "$ST/crates.tsv"
}
crate_dir_rel() { local d; d=$(awk -F'\t' -v c="$1" '$1==c{print $2}' "$ST/crates.tsv" | head -1); echo "${d#"$REPO"/}"; }

# The family of a build: panzk and dsig crates on hbox, everything else on persvati.
family_host() { # cargo selection
  if grep -qE -- '-p (panzk|dsig)|--manifest-path (panzk|dsig-v2)/' <<< "$1"; then echo hbox; else echo persvati; fi
}

gate_build() { # crate target features -> the cargo selection
  local crate=$1 target=$2 feat=$3 which sel=""
  case "$crate" in path:*) which="--manifest-path ${crate#path:}/Cargo.toml" ;; *) which="-p $crate" ;; esac
  case "$target" in lib) sel=--lib ;; test:*) sel="--test ${target#test:}" ;; bin:*) sel="--bin ${target#bin:}" ;;
    example:*) sel="--example ${target#example:}" ;; all|-|"") sel="" ;; esac
  [ -n "$feat" ] && [ "$feat" != - ] && sel="$sel --features $feat"
  echo "cargo test --locked $which $sel"
}

# Packages holding the changed files, and every workspace package that depends on them.
affected_crates() { # changed-files file
  node -e '
    const fs = require("fs"); const [metaF, changedF, root] = process.argv.slice(1);
    const meta = JSON.parse(fs.readFileSync(metaF, "utf8"));
    const changed = fs.readFileSync(changedF, "utf8").split("\n").filter(Boolean);
    const pk = new Map(meta.packages.map(p => [p.id, p]));
    const dirs = meta.packages.filter(p => p.manifest_path.startsWith(root + "/"))
      .map(p => [p.manifest_path.slice(root.length + 1).replace(/\/?Cargo\.toml$/, ""), p.id])
      .sort((a, b) => b[0].length - a[0].length);
    const rev = new Map();
    for (const n of meta.resolve.nodes) for (const d of n.deps) { if (!rev.has(d.pkg)) rev.set(d.pkg, []); rev.get(d.pkg).push(n.id); }
    const hit = new Set();
    if (changed.some(f => f === "Cargo.lock" || f === "Cargo.toml" || f === "rust-toolchain.toml")) meta.packages.forEach(p => hit.add(p.id));
    for (const f of changed) { const d = dirs.find(([dir]) => dir === "" || f === dir || f.startsWith(dir + "/")); if (d) hit.add(d[1]); }
    const stack = [...hit];
    while (stack.length) { const x = stack.pop(); for (const r of rev.get(x) || []) if (!hit.has(r)) { hit.add(r); stack.push(r); } }
    for (const id of hit) console.log(pk.get(id).name);' "$ST/metadata.json" "$1" "$(hroot hbox)/wt"
}

# A standalone-workspace gate is stale when a changed path lies in its directory or in a directory
# its manifest names as a path dependency.
path_gate_touched() { # dir changed-file
  local d=$1 f=$2 p
  grep -q "^$d/" "$f" && return 0
  for p in $(grep -oE 'path *= *"[^"]+"' "$REPO/$d/Cargo.toml" 2>/dev/null | sed -E 's/.*"(.*)"/\1/'); do
    p=$(cd "$REPO/$d/$p" 2>/dev/null && pwd) || continue
    grep -q "^${p#"$REPO"/}/" "$f" && return 0
  done
  return 1
}

exes_for() { # cargo json log, key: the test executables of the key's target selection
  node -e '
    const fs = require("fs"); const [log, sel] = process.argv.slice(1);
    const m = sel.match(/--(lib|test|bin|example)(?: (\S+))?/);
    for (const line of fs.readFileSync(log, "utf8").split("\n")) {
      if (!line.startsWith("{")) continue; let e; try { e = JSON.parse(line); } catch { continue; }
      if (e.reason !== "compiler-artifact" || !e.executable || !e.profile.test) continue;
      const kind = e.target.kind;
      if (!m) { console.log(e.executable); continue; }
      if (m[1] === "lib" ? kind.some(k => /lib/.test(k)) : kind.includes(m[1]) && e.target.name === m[2]) console.log(e.executable);
    }' "$1" "$2" | sort -u
}

# Workspace packages that depend (any dependency kind, transitively) on a library the workspace
# check could not compile: "<package>\t<library>" lines. Their gates are blocked, not built.
lib_blocked() { # loop log
  grep -oE "could not compile \`[^\`]+\` \(lib\)" "$1" | cut -d'`' -f2 | sort -u > "$ST/libs-red"
  [ -s "$ST/libs-red" ] || { : > "$ST/libs-blocked"; return; }
  node -e '
    const fs = require("fs"); const [metaF, redF] = process.argv.slice(1);
    const meta = JSON.parse(fs.readFileSync(metaF, "utf8"));
    const red = new Set(fs.readFileSync(redF, "utf8").split("\n").filter(Boolean));
    const name = new Map(meta.packages.map(p => [p.id, p.name]));
    const rev = new Map();
    for (const n of meta.resolve.nodes) for (const d of n.deps) { if (!rev.has(d.pkg)) rev.set(d.pkg, []); rev.get(d.pkg).push(n.id); }
    const cause = new Map();
    for (const p of meta.packages) if (red.has(p.name)) {
      const stack = [p.id];
      while (stack.length) { const x = stack.pop(); for (const r of rev.get(x) || []) if (!cause.has(r)) { cause.set(r, p.name); stack.push(r); } }
    }
    for (const [id, c] of cause) if (!red.has(name.get(id))) console.log(name.get(id) + "\t" + c);' "$ST/metadata.json" "$ST/libs-red" > "$ST/libs-blocked"
}

select_gates() { # cycle loop-id: mark stale gates, write run.<cyc> (blocked ones are not run)
  local cyc=$1 lid=$2 lane crate target features filters class env args line gid cname tn pat dep
  : > "$ST/run.$cyc"
  lib_blocked "$ST/logs/$lid.log"
  while IFS=$'\t' read -r lane crate target features filters class env args; do
    line="$lane	$crate	$target	$features	$filters	$class	$env	$args"; gid=$(gate_id "$line")
    gset "$gid" line "$line"
    cname=${crate#path:}; cname=${cname##*/}
    if [ -z "$(gget "$gid" status)" ] || grep -qx "$cname" "$ST/affected.$cyc" \
      || { [[ "$crate" == path:* ]] && path_gate_touched "${crate#path:}" "$ST/changed.used.$cyc"; }; then gset "$gid" stale 1; fi
    [ "$(gget "$gid" stale)" = 1 ] || continue
    # Blocked when the crate's library, or this gate's own target, does not compile.
    tn=${target#*:}; pat="lib"
    case "$target" in test:*) pat="lib|test \"$tn\"" ;; bin:*) pat="lib|bin \"$tn\"( test)?" ;; example:*) pat="lib|example \"$tn\"( test)?" ;; lib) pat="lib( test)?" ;; esac
    if grep -qE "could not compile \`$cname\` \(($pat)\)" "$ST/logs/$lid.log"; then
      gset "$gid" status blocked; gset "$gid" cycle "$cyc"
      gset "$gid" note "$(grep -E "could not compile \`$cname\` \(($pat)\)" "$ST/logs/$lid.log" | head -1)"; continue
    fi
    dep=$(awk -F'\t' -v c="$cname" '$1==c{print $2; exit}' "$ST/libs-blocked")
    if [ -n "$dep" ]; then
      gset "$gid" status blocked; gset "$gid" cycle "$cyc"; gset "$gid" note "dependency $dep (lib) does not compile"; continue
    fi
    echo "$gid" >> "$ST/run.$cyc"
  done < <(gate_lines)
}

gate_builds() { # cycle: one `cargo test --no-run` per crate with all its gated targets; hbox and persvati in parallel
  local cyc=$1 gid key lane crate target features filters class env args
  : > "$ST/keys.$cyc"
  for gid in $(cat "$ST/run.$cyc"); do
    IFS=$'\t' read -r lane crate target features filters class env args <<< "$(gget "$gid" line)"
    key=$(gate_build "$crate" "$target" "$features")
    gset "$gid" key "$key"
    printf '%s\n' "$key" >> "$ST/keys.$cyc"
    rm -f "$ST/buildrc.$(kid_of "$key")"    # only this batch's build decides
  done
  : > "$ST/pb.$cyc"; : > "$ST/pr.$cyc"
  sort -u "$ST/keys.$cyc" -o "$ST/keys.$cyc"
  awk '{g=$0; gsub(/ --(lib|test [^ ]+|bin [^ ]+|example [^ ]+)/, "", g); print g "\t" $0}' "$ST/keys.$cyc" | sort > "$ST/groups.$cyc"
  build_family() { # box
    local h=$1 g sels gk all k kid brc tdir
    tdir=$(hroot "$h")/target-test
    for g in $(cut -f1 "$ST/groups.$cyc" | sort -u | tr ' ' '\001'); do
      g=$(tr '\001' ' ' <<< "$g")
      [ "$(family_host "$g")" = "$h" ] || continue
      sels=$(awk -F'\t' -v g="$g" '$1==g{print $2}' "$ST/groups.$cyc" | grep -oE -- '--(lib|test [^ ]+|bin [^ ]+|example [^ ]+)' | sort -u | tr '\n' ' ')
      all=$(awk -F'\t' -v g="$g" '$1==g && $2==g' "$ST/groups.$cyc")   # a gate on every target builds every target
      [ -n "$all" ] && sels=""
      gk=$(kid_of "$g")
      # shellcheck disable=SC2086
      JOB_TARGET=$tdir JOB_ENV=$TEST_ENV rjob "$h" "gb-$cyc-$gk" 18G 2h $g $sels --no-run --message-format=json-render-diagnostics
      brc=$RC
      printf 'group\t%s\t%s\n' "$gk" "$brc" >> "$ST/pb.$cyc"; progress "$cyc"
      for k in $(awk -F'\t' -v g="$g" '$1==g{print $2}' "$ST/groups.$cyc" | tr ' ' '\001'); do
        k=$(tr '\001' ' ' <<< "$k"); kid=$(kid_of "$k")
        exes_for "$ST/logs/gb-$cyc-$gk.log" "$k" > "$ST/exes.$kid"
        echo "$brc" > "$ST/buildrc.$kid"; echo "gb-$cyc-$gk" > "$ST/buildlog.$kid"; echo "$h" > "$ST/buildhost.$kid"
        # One failing target stops cargo for the crate: then each gated target builds alone.
        if [ "$brc" != 0 ] && [ -n "$sels" ] && [ "$(wc -w <<< "$sels")" -gt 1 ]; then
          # shellcheck disable=SC2086
          JOB_TARGET=$tdir JOB_ENV=$TEST_ENV rjob "$h" "gb-$cyc-$kid" 18G 2h $k --no-run --message-format=json-render-diagnostics
          exes_for "$ST/logs/gb-$cyc-$kid.log" "$k" > "$ST/exes.$kid"
          echo "$RC" > "$ST/buildrc.$kid"; echo "gb-$cyc-$kid" > "$ST/buildlog.$kid"
          printf 'target\t%s\t%s\n' "$kid" "$RC" >> "$ST/pb.$cyc"; progress "$cyc"
        fi
      done
    done
  }
  build_family hbox & local pa=$!
  build_family persvati & local pb=$!
  wait "$pa" "$pb"
}

gate_cmd() { # gid -> the bash snippet that runs its executables on the box that built them
  local gid=$1 kid h dir e script lane crate target features filters class env args
  IFS=$'\t' read -r lane crate target features filters class env args <<< "$(gget "$gid" line)"
  kid=$(kid_of "$(gget "$gid" key)"); h=$(cat "$ST/buildhost.$kid")
  case "$crate" in path:*) dir=${crate#path:} ;; *) dir=$(crate_dir_rel "$crate") ;; esac
  [ "$filters" = - ] && filters=""; [ "$env" = - ] && env=""; [ "$args" = - ] && args=""
  # LiteSVM tests load the batch's own SBF images unless the row names others.
  local sbf=""; [ "$h" = persvati ] && sbf="DREGG_PROGRAM_SO=$(hroot persvati)/sbf/current/dreggference_program.so DSIG_SOLANA_SBF_SO=$(hroot persvati)/sbf/current/dsig_solana_sbf.so"
  script="cd $(hroot "$h")/wt/$dir; rc=0"
  for e in $(cat "$ST/exes.$kid"); do
    script="$script; echo ==== $e; env CARGO_MANIFEST_DIR=$(hroot "$h")/wt/$dir CARGO_PKG_NAME=${crate##*[:/]} $sbf $env $e $filters $args || rc=\$?"
  done
  echo "$script; exit \$rc"
}

gate_result() { # gid cycle logid rc peak
  local gid=$1 cyc=$2 lid=$3 rc=$4 peak=$5 st
  if [ "$rc" = 0 ]; then st=green; elif [ "$rc" = 124 ]; then st=timeout; else st=red; fi
  [ "$st" = green ] && ! grep -qE '^running [1-9]' "$ST/logs/$lid.log" && st=no-tests-matched
  gset "$gid" status "$st"; gset "$gid" cycle "$cyc"; gset "$gid" log "$ST/logs/$lid.log"; gset "$gid" peak "$peak"; gset "$gid" stale 0
  gset "$gid" note "$(grep -E '^test result:|panicked at' "$ST/logs/$lid.log" | head -3 | tr '\n' ' ')"
}

# A run stopped at its memory cap: SIGKILL (137), swarm-build's SIGTERM (143), or an oom_kill.
cap_stop() { [ "$1" = 137 ] || [ "$1" = 143 ] || grep -q 'oom_kill [1-9]' "$2" 2>/dev/null; }

gate_runs() { # cycle
  local cyc=$1 gid kid running=0 blog h
  for gid in $(cat "$ST/run.$cyc"); do
    kid=$(kid_of "$(gget "$gid" key)")
    blog=$ST/logs/$(cat "$ST/buildlog.$kid" 2>/dev/null).log
    if [ ! -f "$ST/buildrc.$kid" ]; then gset "$gid" note "not built in batch $cyc"; echo "$gid" >> "$ST/pr.$cyc"; continue; fi
    if [ "$(cat "$ST/buildrc.$kid")" != 0 ] && grep -q 'cannot update the lock file' "$blog" 2>/dev/null; then
      gset "$gid" note "build refused for Cargo.lock drift at $cyc; rebuilt next batch"
      touch "$ST/lock-retry.$cyc"; echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    if [ "$(cat "$ST/buildrc.$kid")" != 0 ] || [ ! -s "$ST/exes.$kid" ]; then
      gset "$gid" status build-red; gset "$gid" cycle "$cyc"; gset "$gid" log "$blog"
      # a compile error waits for a change to the crate; a timeout, kill or lost connection retries
      case "$(cat "$ST/buildrc.$kid")" in 124|137|143|255) ;; *) gset "$gid" stale 0 ;; esac
      gset "$gid" note "$(grep -vE '^\{' "$blog" | grep -E '^error' | head -3 | tr '\n' ' ')"
      echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    if [ "$(cut -f6 <<< "$(gget "$gid" line)")" = heavy ]; then
      gset "$gid" heavy-pending "$cyc"; gset "$gid" cmd "$(gate_cmd "$gid")"; gset "$gid" host "$(cat "$ST/buildhost.$kid")"
      echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    h=$(cat "$ST/buildhost.$kid")
    (
      rjob "$h" "gr-$cyc-$gid" 6G 20m bash -c "$(gate_cmd "$gid")"
      if [ "$RC" = 126 ] || [ "$RC" = 127 ]; then
        gset "$gid" note "its executable was gone at $cyc (target cleaned); rebuilt next batch"
      elif cap_stop "$RC" "$ST/logs/gr-$cyc-$gid.log.oom"; then
        gset "$gid" heavy-pending "$cyc"; gset "$gid" cmd "$(gate_cmd "$gid")"; gset "$gid" host "$h"; gset "$gid" note "passed 6 GB; runs as heavy"
      else
        gate_result "$gid" "$cyc" "gr-$cyc-$gid" "$RC" "$PEAK"
      fi
      echo "$gid" >> "$ST/pr.$cyc"; progress "$cyc"
    ) &
    running=$((running + 1))
    if [ "$running" -ge 3 ]; then wait -n; running=$((running - 1)); fi
  done
  wait
}

big() { # heavy gates, one at a time per box, on the box that built them (hbox 32 GB, persvati 30 GB)
  local gid cyc h
  while :; do
    gid=""
    for g in $(ls "$GS" 2>/dev/null); do [ -n "$(gget "$g" heavy-pending)" ] && { gid=$g; break; }; done
    [ -z "$gid" ] && { sleep 10; continue; }
    cyc=$(gget "$gid" heavy-pending); h=$(gget "$gid" host); rm -f "$GS/$gid/heavy-pending"
    rjob "${h:-hbox}" "gh-$cyc-$gid" "$( [ "$h" = persvati ] && echo 30G || echo 32G )" 3h bash -c "$(gget "$gid" cmd)"
    if [ "$RC" = 126 ] || [ "$RC" = 127 ]; then gset "$gid" note "its executable was gone at $cyc (target cleaned); rebuilt next batch"; continue; fi
    gate_result "$gid" "$cyc" "gh-$cyc-$gid" "$RC" "$PEAK"
  done
}

# The program and verifier images the LiteSVM gates load (DREGG_PROGRAM_SO, DSIG_SOLANA_SBF_SO in
# scripts/integrator-gates.tsv): built on persvati from the batch's tree into sbf/current whenever a
# Rust source or manifest they could depend on changed; a failed build keeps the last good images.
sbf_build() { # cycle
  local P; P=$(hroot persvati)
  if ! grep -qE '^(dreggference/crates|dsig-v2/crates|identity/|qsag/crates)/|^Cargo\.lock$' "$ST/changed.used.$1" \
    && hssh persvati "test -f $P/sbf/current/dreggference_program.so && test -f $P/sbf/current/dsig_solana_sbf.so" < /dev/null; then return 0; fi
  JOB_TARGET=$P/target-sbf rjob persvati "sbf-$1" 16G 1h bash -c "S=\$HOME/.local/share/solana/install/active_release/bin/cargo-build-sbf; rm -rf $P/sbf/next && mkdir -p $P/sbf/next && \$S --manifest-path dreggference/crates/dreggference-program/Cargo.toml --sbf-out-dir $P/sbf/next && \$S --manifest-path dsig-v2/crates/dsig-solana-sbf/Cargo.toml --sbf-out-dir $P/sbf/next && rm -rf $P/sbf/current && mv $P/sbf/next $P/sbf/current"
  echo "$( [ "$RC" = 0 ] && echo green || echo red ) $1 $ST/logs/sbf-$1.log" > "$ST/sbf.txt"
}

fast_gate() { # cycle: scripts/fast_gate.sh on hbox
  local id=fg-$1
  JOB_TARGET=$(hroot hbox)/target-test JOB_ENV=$TEST_ENV rjob hbox "$id" 24G 1h bash scripts/fast_gate.sh
  { echo "$( [ "$RC" = 0 ] && echo green || echo red ) $1 $ST/logs/$id.log"; grep -E '^FAIL' "$ST/logs/$id.log"; } > "$ST/fastgate.txt"
}

# ---------------------------------------------------------------------------------------------
# Lean projects on persvati, in their own copy of the tree (cargo build scripts run Lake in wt)
# ---------------------------------------------------------------------------------------------
lean_loop() {
  local P n id
  P=$(hroot persvati)/lean
  while :; do
    n=$(sync_to persvati "$P/src" | grep -c .)
    if [ "$n" = 0 ] && [ -f "$ST/lean.tsv" ]; then sleep 60; continue; fi
    id=lean-$(date +%Y%m%d-%H%M%S)
    log "lean: $id ($n changed)"
    # env -u: each Lean step opens its own swarm-build scope (24 GB), not the driver's 2 GB one
    JOB_DIR=$P/src rjob persvati "$id" 2G 6h env -u SWARM_BUILD_INNER HBV_ROOT="$P" HBV_TARGET="$P/target" HBV_LEAN_MEM=24G \
      bash scripts/hbox_verdict.sh --on-hbox "$P/logs/$id" lean
    hssh persvati "cat $P/logs/$id/verdict.tsv" < /dev/null > "$ST/lean.tsv.new" && mv "$ST/lean.tsv.new" "$ST/lean.tsv"
    echo "$id $P/logs/$id" > "$ST/lean-run"
  done
}

# ---------------------------------------------------------------------------------------------
# Batches
# ---------------------------------------------------------------------------------------------
progress() { # cycle [stage]
  local cyc=$1 stg since nb mb nt nr mr
  [ -n "${2:-}" ] && printf '%s\t%s\n' "$2" "$(date +%s)" > "$ST/progress.stage"
  IFS=$'\t' read -r stg since < "$ST/progress.stage"
  mb=$(cut -f1 "$ST/groups.$cyc" 2>/dev/null | sort -u | grep -c .)
  nb=$(grep -c '^group' "$ST/pb.$cyc" 2>/dev/null); nt=$(grep -c '^target' "$ST/pb.$cyc" 2>/dev/null)
  mr=$(grep -c . "$ST/run.$cyc" 2>/dev/null); nr=$(sort -u "$ST/pr.$cyc" 2>/dev/null | grep -c .)
  printf 'batch %s: %s since %s (%d s); crate builds %d/%d (+%d single-target); gates decided %d/%d; updated %s\n' \
    "$cyc" "$stg" "$(date -r "$since" '+%H:%M:%S')" $(( $(date +%s) - since )) "${nb:-0}" "${mb:-0}" "${nt:-0}" "${nr:-0}" "${mr:-0}" \
    "$(date '+%H:%M:%S')" > "$ST/progress.txt.$BASHPID"
  mv "$ST/progress.txt.$BASHPID" "$ST/progress.txt"
}

stall_watch() { # no batch completed (or idled) for 15 minutes: the root hears, then every 30 minutes
  local now last a p
  now=$(date +%s)
  last=$(stat -f %m "$ST/cycle-done" "$ST/cycle-idle" "$ST/serve-started" 2>/dev/null | sort -n | tail -1)
  [ $(( now - ${last:-$now} )) -ge 900 ] || return 0
  a=$(stat -f %m "$ST/stall-alarm" 2>/dev/null || echo 0)
  [ "$a" -gt "${last:-0}" ] && [ $(( now - a )) -lt 1800 ] && return 0
  touch "$ST/stall-alarm"
  p="$(cat "$ST/progress.txt" 2>/dev/null) Last progress $(( (now - $(stat -f %m "$ST/progress.txt" 2>/dev/null || echo "$now")) / 60 )) min ago."
  log "stall alarm: $p"
  "${XBUS[@]}" send "$ME" fable "integrator: no batch completed in $(( (now - last) / 60 )) min. $p" > /dev/null
}

# A library (or its unit tests) that does not compile blocks every gate behind it for the whole
# batch. True when the workspace check has such a break and a file it names was edited on the Mac
# in the last ten minutes: a lane is mid-step, and a fresh snapshot is worth more than this one.
live_lib_break() { # loop log
  local f now; now=$(date +%s)
  grep -qE "could not compile \`[^\`]+\` \(lib( test)?\)" "$1" || return 1
  for f in $(grep -E '^[^ ]+:[0-9]+:[0-9]+: error' "$1" | cut -d: -f1 | sort -u); do
    [ -e "$REPO/$f" ] && [ $(( now - $(stat -f %m "$REPO/$f") )) -lt 600 ] && return 0
  done
  # a file an include could not read on the box that exists on the Mac now: the snapshot was early
  for f in $(grep -oE "couldn't read \`[^\`]+\`" "$1" | cut -d'`' -f2 | sed "s#^$(hroot hbox)/wt/##" | sort -u); do
    [ -e "$REPO/$f" ] && return 0
  done
  return 1
}

converge() {
  local cyc t0 lid sap fgp tries=0
  while :; do
    cyc=$(date +%Y%m%d-%H%M%S); t0=$(date +%s)
    progress "$cyc" sync
    sync_to hbox "$(hroot hbox)/wt" > "$ST/changed.$cyc" &
    sync_to persvati "$(hroot persvati)/wt" > /dev/null &
    wait
    touch "$ST/last-sync"
    cat "$ST/changed.$cyc" >> "$ST/changed.pending"; rm -f "$ST/changed.$cyc"
    if [ ! -s "$ST/changed.pending" ] && [ -f "$ST/cycle-done" ] && ! grep -qx 1 "$GS"/*/stale 2>/dev/null; then
      touch "$ST/cycle-idle"; progress "$cyc" "idle (tree unchanged, no stale gate)"; sleep 20; continue
    fi
    log "batch $cyc: $(wc -l < "$ST/changed.pending" | tr -d ' ') changed path(s)"
    progress "$cyc" "workspace check"
    workspace_loop; lid=$(cat "$ST/last-loop-id")
    if grep -q 'cannot update the lock file' "$ST/logs/$lid.log"; then progress "$cyc" "Cargo.lock resolution"; lock_resolve; continue; fi
    if [ "$tries" -lt 3 ] && live_lib_break "$ST/logs/$lid.log"; then
      tries=$((tries + 1))
      log "batch $cyc: a library is red on a file edited minutes ago; fresh snapshot (try $tries of 3)"
      progress "$cyc" "a library is mid-edit ($(grep -oE "could not compile \`[^\`]+\` \(lib( test)?\)" "$ST/logs/$lid.log" | cut -d'`' -f2 | sort -u | tr '\n' ' ')); fresh snapshot in 40 s, try $tries of 3"
      sleep 40; continue
    fi
    tries=0
    progress "$cyc" "selecting gates"
    if [ ! -s "$ST/metadata.json" ] || grep -qE '(^|/)Cargo\.(toml|lock)$' "$ST/changed.pending"; then
      hssh hbox "cd $(hroot hbox)/wt && \$HOME/.cargo/bin/cargo metadata --format-version 1 --locked 2>/dev/null" < /dev/null > "$ST/metadata.json.new" \
        && [ -s "$ST/metadata.json.new" ] && mv "$ST/metadata.json.new" "$ST/metadata.json"
    fi
    cp "$ST/changed.pending" "$ST/changed.used.$cyc"
    affected_crates "$ST/changed.used.$cyc" | sort -u > "$ST/affected.$cyc"
    : > "$ST/changed.pending"
    standalone_checks "$cyc" >> "$ST/serve.out" 2>&1 & sap=$!
    select_gates "$cyc" "$lid"
    progress "$cyc" "gate builds"
    sbf_build "$cyc" >> "$ST/serve.out" 2>&1 & local sbp=$!
    gate_builds "$cyc"
    wait "$sbp"
    fast_gate "$cyc" >> "$ST/serve.out" 2>&1 & fgp=$!
    progress "$cyc" "gate runs"
    gate_runs "$cyc"
    if [ -f "$ST/lock-retry.$cyc" ]; then progress "$cyc" "Cargo.lock resolution"; lock_resolve; fi
    progress "$cyc" "standalone checks, fast gate"
    wait "$sap" "$fgp"
    write_verdict "$cyc" $(( $(date +%s) - t0 ))
    touch "$ST/cycle-done"; echo "$cyc $(( $(date +%s) - t0 ))" >> "$ST/cycles.log"
    progress "$cyc" "done in $(( $(date +%s) - t0 )) s"
    rm -f "$ST"/changed.used.20* "$ST"/affected.20* 2>/dev/null
  done
}

gate_shown() { # a gate due to rerun shows "stale" with its last result
  local st; st=$(gget "$1" status)
  if [ "$(gget "$1" stale)" = 1 ] && [ "$st" != blocked ]; then echo "stale(last:${st:-none})"; else echo "${st:-none}"; fi
}

write_verdict() { # cycle seconds
  local cyc=$1 secs=$2 gid reds=0 n
  local lines; lines=$(gate_lines)
  {
    echo "Batch $cyc, finished $(date '+%H:%M:%S'), took ${secs} s. Tree synced $(date -r "$ST/last-sync" '+%H:%M:%S' 2>/dev/null)."
    echo
    head -2 "$ST/latest-errors.txt"; sed -n '3,400p' "$ST/latest-errors.txt"
    echo; echo "Standalone workspaces:"
    for f in "$ST"/standalone/*.status; do [ -f "$f" ] && printf '  %-48s %s\n' "$(basename "$f" .status | tr _ /)" "$(cat "$f")"; done
    echo; echo "Fast gate: $(cat "$ST/fastgate.txt" 2>/dev/null)"
    echo "SBF images (persvati sbf/current): $(cat "$ST/sbf.txt" 2>/dev/null)"
    echo; echo "Lean projects ($(cat "$ST/lean-run" 2>/dev/null)):"; column -t -s "$(printf '\t')" "$ST/lean.tsv" 2>/dev/null | sed 's/^/  /'
    echo; echo "Gates (lane crate target filters: status@batch; note):"
    for gid in $(ls "$GS"); do
      [ -f "$GS/$gid/line" ] || continue
      grep -qxF "$(gget "$gid" line)" <<< "$lines" || continue
      printf '%s\t%s@%s\t%s%s\n' "$(cut -f1-5 <<< "$(gget "$gid" line)" | tr '\t' ' ' | sed 's/ - / /g')" "$(gate_shown "$gid")" "$(gget "$gid" cycle)" \
        "$( [ -n "$(gget "$gid" heavy-pending)" ] && echo "heavy run pending; " )" "$(gget "$gid" note)"
    done | sort
    echo; echo "Uncommitted files by lane (count, oldest age):"; uncommitted_by_lane
  } > "$ST/verdict-detail.txt.new"
  mv "$ST/verdict-detail.txt.new" "$ST/verdict-detail.txt"
  {
    echo "HEAD $(cd "$REPO" && git log -1 --format='%h %s' | cut -c1-110)"
    echo "Batch $cyc (working tree synced $(date -r "$ST/last-sync" '+%H:%M:%S' 2>/dev/null)), finished $(date '+%H:%M:%S') in ${secs} s."
    {
      n=$(grep -cE '^[^ ]+:[0-9]+:[0-9]+: error' "$ST/latest-errors.txt")
      [ "$n" -gt 0 ] && echo "workspace: $n error(s) in $(grep -E '^[^ ]+:[0-9]+:[0-9]+: error' "$ST/latest-errors.txt" | cut -d: -f1 | sort -u | tr '\n' ' ')"
      for f in "$ST"/standalone/*.status; do [ -f "$f" ] && grep -q '^red' "$f" && echo "standalone: $(basename "$f" .status | tr _ /)"; done
      grep -E '^FAIL' "$ST/fastgate.txt" 2>/dev/null | sed 's/^/fast gate: /'
      grep -q '^red' "$ST/sbf.txt" 2>/dev/null && echo "sbf: $(cat "$ST/sbf.txt")"
      awk -F'\t' '$2 != "green" && $2 != "skipped" {print "lean: " $1 " " $2}' "$ST/lean.tsv" 2>/dev/null
      for gid in $(ls "$GS"); do
        [ -f "$GS/$gid/line" ] && grep -qxF "$(gget "$gid" line)" <<< "$lines" || continue
        case "$(gate_shown "$gid")" in green) ;; *) echo "gate $(gate_shown "$gid"): $(cut -f1-5 <<< "$(gget "$gid" line)" | tr '\t' ' ' | sed 's/ - / /g')" ;; esac
      done | sort
    } > "$ST/reds.txt"
    if [ -s "$ST/reds.txt" ]; then echo "Not green yet ($(wc -l < "$ST/reds.txt" | tr -d ' ')):"; sed 's/^/  /' "$ST/reds.txt"; else echo "GREEN"; fi
    echo "Uncommitted: $(wc -l < "$ST/uncommitted.tsv" | tr -d ' ') files. Detail: $ST/verdict-detail.txt"
  } > "$ST/verdict.txt.new"
  mv "$ST/verdict.txt.new" "$ST/verdict.txt"
}

uncommitted_by_lane() {
  local now; now=$(date +%s)
  (cd "$REPO" && git status --porcelain --untracked-files=all 2>/dev/null) | cut -c4- | while read -r f; do
    [ -e "$REPO/$f" ] && m=$(stat -f %m "$REPO/$f") || m=$now
    printf '%s\t%s\t%s\n' "$(owner_of "$f")" "$f" "$m"
  done | sort > "$ST/uncommitted.tsv"
  awk -F'\t' -v now="$now" '{c[$1]++; if (!($1 in o) || $3 < o[$1]) o[$1]=$3} END {for (l in c) printf "  %-18s %4d files, oldest %d min\n", l, c[l], (now-o[l])/60}' "$ST/uncommitted.tsv" | sort
}

serve() {
  log "serve started"
  [ -f "$ST/owners.tsv" ] || cp "$REPO/scripts/integrator-owners.tsv" "$ST/owners.tsv"
  crate_map
  touch "$ST/serve-started"
  converge >> "$ST/serve.out" 2>&1 &
  big >> "$ST/serve.out" 2>&1 &
  lean_loop >> "$ST/serve.out" 2>&1 &
  while :; do
    stall_watch
    [ "$(find "$ST/crates.tsv" -mmin +30 2>/dev/null)" ] && crate_map
    sleep 10
  done
}

case "${1:-}" in
  serve) serve ;;
  start)
    if kill -0 "$(cat "$ST/serve.pid" 2>/dev/null)" 2>/dev/null; then echo "already running"; exit 0; fi
    set -m
    nohup timeout 24h bash "$0" serve >> "$ST/serve.out" 2>&1 < /dev/null &
    echo $! > "$ST/serve.pid"
    echo "started, pid $(cat "$ST/serve.pid")" ;;
  status)
    echo "service pid $(cat "$ST/serve.pid" 2>/dev/null) $(kill -0 "$(cat "$ST/serve.pid" 2>/dev/null)" 2>/dev/null && echo running || echo stopped)"
    cat "$ST/progress.txt" 2>/dev/null; cat "$ST/verdict.txt" 2>/dev/null ;;
  stop) # the service, then its unfinished jobs on both boxes (each PID file names timeout's group)
    kill -- -"$(cat "$ST/serve.pid")"
    for h in hbox persvati; do
      hssh "$h" "cd $(hroot "$h")/logs/rust 2>/dev/null || exit 0; for f in *.pid; do i=\${f%.pid}; [ -f \$i.rc ] && continue; p=\$(cat \$f); [ -n \"\$(ps -o pid= -p \$p 2>/dev/null)\" ] || continue; echo \"$h: stopping \$i (\$p): \$(ps -o args= -p \$p | cut -c1-80)\"; kill -- -\$p; done" < /dev/null
    done ;;
  *) sed -n '2,24p' "$0"; exit 2 ;;
esac

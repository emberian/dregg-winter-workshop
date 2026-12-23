#!/usr/bin/env bash
# The integrator: a compile loop over the Mac working tree and a test loop over that working tree,
# healed where a crate does not compile (heal_snapshot), so no lane's broken file, committed or not,
# blocks another lane's tests, and no lane has to commit to get its edit tested.
#
#   scripts/integrator.sh start | stop | status | web
#
# Fast loop, persvati, never waits for tests (a pass every few minutes):
#   snapshot the Mac tree ($ST/snap), sync it to persvati:wt, `cargo check --locked --workspace
#   --all-targets --keep-going` on its own warm target, the standalone workspaces whose files
#   changed; publish verdict.txt at once. Its snapshot ($ST/snap) is what the test loop takes.
# Lean, persvati, beside it: each Lean project holding or requiring a changed file is rebuilt
#   (`lake build` plus every lean_lib and lean_exe; warm oleans), in its own copy of the tree.
# Test loop, hbox: on the latest working-tree snapshot, healed (heal_snapshot: files that do not
#   compile replaced from HEAD or the last good tree, each substitution named), then every
#   narrow test in scripts/integrator-gates.tsv whose
#   crate or a dependency changed (one `cargo test --no-run` per crate, panzk/dsig and the rest in
#   two targets in parallel; light runs three at a time at 6 GB, heavy ones one at a time at 32 GB),
#   the SBF images the LiteSVM gates load, scripts/fast_gate.sh, the web app's wasm. A red in the
#   fast loop never blocks or restarts it.
# ~/.dww-xbus/integrator/verdict.txt: the fast loop's compile verdict first, then Lean, then the
# slow loop's gates; verdict-detail.txt and latest-errors.txt hold the detail.
#
# Every remote job runs under swarm-build with a memory cap, detached (nohup setsid timeout),
# with a PID file holding timeout's PID, the leader of the job's process group, inside a build slot
# (swarm-slot); no job starts on a box with under 20 GB free on its root disk.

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
TEST_ENV="CARGO_PROFILE_TEST_DEBUG=line-tables-only CARGO_PROFILE_DEV_DEBUG=line-tables-only CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=8"
# Everything the test loop runs on hbox together stays near its 24 threads (two families of builds
# at 8 jobs, the SBF build at 4, the web build at 2; two light runs at a time with 4 test threads and
# 4 rayon threads each unless a gate row sets its own; one heavy run at 8), so the box answers ssh
# and its timings mean something.
RUN_ENV="RUST_TEST_THREADS=4 RAYON_NUM_THREADS=4 DSIG_THREADS=4"
HEAVY_ENV="RAYON_NUM_THREADS=8 DSIG_THREADS=8"
mkdir -p "$ST/logs" "$GS"

log() { printf '%s %s\n' "$(date '+%H:%M:%S')" "$*" >> "$ST/serve.log"; }

# ---------------------------------------------------------------------------------------------
# Boxes
# ---------------------------------------------------------------------------------------------
hdest() { case $1 in hbox) echo hbox ;; persvati) echo persvati-lan ;; esac; }
hroot() { case $1 in hbox) echo /home/hbox/lanes/dww-integ ;; persvati) echo /home/ember/mdpool/dww-integ ;; esac; }
hfloor() { case $1 in hbox) echo 20 ;; persvati) echo 20 ;; esac; }   # GB free on / below which no job starts
SSHO=(-o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=3
  -o ControlMaster=auto -o "ControlPath=$ST/cm-%h" -o ControlPersist=10m)
# Every call is bounded: a wedged connection (the Mac's session crashed at 12:11 and the shared
# control connection hung every poll after it) fails after 2 minutes instead of stalling a loop.
hssh() { local h=$1; shift; timeout 120 ssh "${SSHO[@]}" "$(hdest "$h")" "$@"; }

# Retry only replayable transfers. In particular a lost reply to the detached
# job launch does not mean the command failed to start. Keep rsync's itemized
# output from *every* attempt: the retry skips files already transferred.
retry_transfer() { # label command args...
  local label=$1 attempt rc delay=1; shift
  for attempt in 1 2 3; do
    if "$@" 2>> "$ST/serve.log"; then return 0; else rc=$?; fi
    case "$1:$rc" in
      rsync:10|rsync:12|rsync:30|rsync:35|*:255|fetch_file:124) ;;
      *) break ;;
    esac
    [ "$attempt" -lt 3 ] || break
    log "warning: $label exit $rc (attempt $attempt/3); retry in ${delay}s"
    sleep "$delay"; delay=$((delay * 2))
  done
  log "warning: $label failed (exit $rc, attempt $attempt/3)"
  return "$rc"
}

remote_rsync() {
  local label=$1; shift
  retry_transfer "$label rsync" rsync -e "ssh ${SSHO[*]}" --timeout=120 "$@"
}

# Open the local file anew on each attempt. A dropped connection can
# deliver a prefix of a job log, which is not a complete result.
fetch_file() { hssh "$1" "cat $2" < /dev/null > "$3"; }

# Sync a Mac tree (default: the working tree) into <box>:<dir>; print the changed paths. The remote
# rsync holds a flock, so two syncs into one tree never interleave.
sync_to() { # box dir [source]
  local h=$1 dir=$2 src=${3:-$REPO}
  remote_rsync "$h ${dir##*/}" -rlc --no-times --delete --itemize-changes "${EXCLUDES[@]}" \
    --rsync-path="mkdir -p $dir && flock -w 90 -E 255 $dir.sync-lock rsync" \
    "$src/" "$(hdest "$h"):$dir/" \
    | awk '/^[<>ch*]/{ $1=""; sub(/^ /,""); print }'
}

# The integrator's own tree on hbox (/home/hbox/lanes/dww-integ, on the root nvme: ember, 2026-12-18:
# "keep it on /, it's way faster than /tank") stays under its cap (tree_cap). After each batch, and whenever
# hbox is under its floor, tree_trim removes per-request binaries older than six hours, then, while
# the tree is over the cap (or, under the floor, until 20 GB above it), whole build directories of its
# own that no running job of it uses, least costly to rebuild first: target-check, bins, target-web,
# target-sbf, target-test (the warm test target; the next batch rebuilds it). target-head belongs to
# lanes' hbox_verdict runs and the source trees stay. Steady state on hbox is about 95 GB plus the
# request lane's target (target-test 62, target-head 10, target-check 7, trees 9), hence 170; on
# persvati (the compile check's target ~41 GB, the Lean trees ~40 GB, never removed by the cap) 130.
tree_cap() { case $1 in hbox) echo 170 ;; persvati) echo 130 ;; esac; }
tree_specs() { # box: "<dir>:<job-id prefixes that use it>", least costly to rebuild first
  case $1 in
    hbox) echo "target-check:ck- bins:- target-web:web- target-sbf:sbf- target-req:gb-rq-,gr-rq- target-test:gb-20,gr-20,gh-,fg-,hc-" ;;
    persvati) echo "bins:- target-misc:- target-standalone:sa- target:loop-" ;;
  esac
}
tree_trim() { # box [force]
  local h=$1 out removed
  mkdir "$ST/trim.lock.$h" 2>/dev/null || return 0
  out=$(hssh "$h" "bash -s -- $(hroot "$h") $(tree_cap "$h") $(hfloor "$h") '$(tree_specs "$h")' ${2:-}" < <(cat <<'EOS'
cd "$1" || exit 1; cap=$2; floor=$3; specs=$4; force=${5:-}
find bins -mindepth 1 -maxdepth 1 -mmin +360 -exec rm -rf {} + 2>/dev/null
busy() { local f i; for f in logs/rust/$1*.pid; do [ -e "$f" ] || continue; i=${f%.pid}; [ -f "$i.rc" ] && continue; kill -0 "$(cat "$f")" 2>/dev/null && return 0; done; return 1; }
total() { timeout 600 du -s --block-size=1G . 2>/dev/null | cut -f1; }
free() { df -B1G --output=avail / | tail -1 | tr -d ' '; }
t=$(total)
for spec in $specs; do
  if [ -n "$force" ]; then [ "$(free)" -ge $((floor + 20)) ] && break; else [ "${t:-0}" -le "$cap" ] && break; fi
  d=${spec%%:*}; pre=${spec#*:}; [ -d "$d" ] || continue
  inuse=0; for p in ${pre//,/ }; do [ "$p" != - ] && busy "$p" && inuse=1; done
  [ "$inuse" = 1 ] && continue
  sz=$(du -s --block-size=1G "$d" | cut -f1); rm -rf "$d"; echo "removed $d ${sz}G"; t=$(total)
done
echo "size ${t:-?}"
EOS
) 2>/dev/null)
  rmdir "$ST/trim.lock.$h"
  grep -m1 '^size ' <<< "$out" | cut -d' ' -f2 > "$ST/tree-size.$h"
  removed=$(grep '^removed ' <<< "$out" | cut -d' ' -f2- | tr '\n' ' ')
  if [ -n "$removed" ]; then
    log "tree: removed my own $removed on $h; my tree is now $(cat "$ST/tree-size.$h") GB"
    "$REPO/scripts/board" post integrator all "integrator: cleaned my own build output on $h ($removed$( [ -n "${2:-}" ] && echo "; $h was under its $(hfloor "$h") GB floor" || echo "; my tree was over its $(tree_cap "$h") GB cap")); my tree there is now $(cat "$ST/tree-size.$h") GB. The next job rebuilds what it needs." > /dev/null 2>&1
  fi
}

# Under the floor (20 GB free on /), no job of the integrator starts on that box. On hbox it first
# cleans its own tree (tree_trim force, at most once an hour); if that is not enough, it waits, the
# verdict's header says so, and the root hears once. Nothing that is not the integrator's own is touched.
disk_wait() { # box
  local h=$1 free
  while :; do
    free=$(hssh "$h" "df -B1G --output=avail / | tail -1" < /dev/null 2>/dev/null | tr -d ' ')
    [ -n "$free" ] && [ "$free" -ge "$(hfloor "$h")" ] && { rm -rf "$ST/disk-low.$h"; return 0; }
    [ -z "$free" ] && { sleep 30; continue; }
    # under the floor on hbox: my own tree is the first thing to clean (the root reads it in the verdict)
    if [ -z "$(find "$ST/trim-forced.$h" -mmin -60 2>/dev/null)" ]; then
      touch "$ST/trim-forced.$h"; tree_trim "$h" force
      free=$(hssh "$h" "df -B1G --output=avail / | tail -1" < /dev/null 2>/dev/null | tr -d ' ')
      [ -n "$free" ] && [ "$free" -ge "$(hfloor "$h")" ] && { rm -rf "$ST/disk-low.$h"; return 0; }
    fi
    if mkdir "$ST/disk-low.$h" 2>/dev/null; then
      local sizes; sizes=$(hssh "$h" "cd $(hroot "$h") && timeout 120 du -s --block-size=1G * 2>/dev/null | sort -rn | head -6 | tr '\n' ' '" < /dev/null)
      log "disk: $h has $free GB free (< $(hfloor "$h")); jobs there wait"
      "${XBUS[@]}" send "$ME" fable "integrator: $h has $free GB free on / (floor $(hfloor "$h") GB): no job of mine starts there until it is above the floor; I delete nothing. Mine there (GB): $sizes." > /dev/null
    fi
    sleep 60
  done
}

# Run a command on a box detached; wait; copy its log back. Sets RC and PEAK (MiB).
job_run() { # logs-dir id: the body of a job, inside its cgroup
  cat <<EOF
cg=/sys/fs/cgroup\$(cut -d: -f3 /proc/self/cgroup 2>/dev/null)
mapfile -d '' -t A < $1/$2.argv
"\${A[@]}"; rc=\$?
cat "\$cg/memory.peak" > $1/$2.peak 2>/dev/null
grep oom_kill "\$cg/memory.events" > $1/$2.oom 2>/dev/null
exit \$rc
EOF
}
job_sh() { # box id memcap: the job's environment, slot and memory cap around its body
  local h=$1 R; R=$(hroot "$h")
  cat <<EOF
export PATH=\$HOME/.cargo/bin:\$HOME/.elan/bin:\$HOME/.local/bin:\$HOME/.foundry/bin:\$PATH
cd ${JOB_DIR:-$R/wt}
export CARGO_TARGET_DIR=${JOB_TARGET:-$(hroot "$h")/target} CARGO_TERM_COLOR=never RUSTC_WRAPPER=\$HOME/.cargo/bin/sccache ${JOB_ENV:-}
SWARM_MEM_MAX=$3 ${JOB_SLOT:+\$HOME/.local/bin/swarm-slot --lane integrator --slot $JOB_SLOT --jobs ${JOB_JOBS:-8} }swarm-build bash $R/logs/rust/$2.run
EOF
}
# rjob <box> <id> <memcap> <time limit> <command words...>; JOB_TARGET, JOB_DIR, JOB_ENV optional.
# JOB_SLOT names the integrator's reserved build slot on the box (~/swarm/bin/swarm-slot: lanes share
# three slots of 8 jobs per box; the integrator's builds take integ-* slots beside them, JOB_JOBS jobs
# each).
rjob() {
  local h=$1 id=$2 cap=$3 tl=$4; shift 4
  local R Lh deadline
  R=$(hroot "$h"); Lh=$R/logs/rust
  disk_wait "$h"
  # Three files: <id>.argv (the command's words, NUL-separated, run as an array: no shell re-reads
  # them), <id>.run (runs them inside the job's cgroup and records peak memory and OOM kills) and
  # <id>.sh (environment, then swarm-slot and swarm-build around `bash <id>.run`). The words after
  # swarm-build hold no `$`: systemd-run (259 on persvati) expands ${...} and $NAME in its arguments,
  # which emptied "${A[@]}" there from 18:34 on 2026-12-17 to 07:40 on 2026-12-18.
  printf '%s\0' "$@" | hssh "$h" "mkdir -p $Lh && cat > $Lh/$id.argv" || { local e=$?; RC=255; PEAK=0; log "rjob $h $id: writing its argv failed (exit $e)"; return; }
  { job_run "$Lh" "$id" | hssh "$h" "cat > $Lh/$id.run" && job_sh "$h" "$id" "$cap" | hssh "$h" "cat > $Lh/$id.sh"; } \
    || { local e=$?; RC=255; PEAK=0; log "rjob $h $id: writing the job script failed (exit $e)"; return; }
  # The PID file holds timeout's PID, which leads the job's process group: kill -- -<pid> stops it.
  # Only nohup is backgrounded: `cd X && nohup ... &` would background the whole list in a subshell
  # that keeps ssh's channel open and waits for the job, so the launch returned only when the job
  # ended, and from 12:18 (two-minute bound) every job over two minutes looked like a failed launch.
  hssh "$h" "cd $Lh || exit 1; nohup setsid bash -c 'timeout $tl bash $id.sh > $id.log 2>&1 < /dev/null & echo \$! > $id.pid; wait \$!; echo \$? > $id.rc' > /dev/null 2>&1 < /dev/null &" < /dev/null \
    || { local e=$?; RC=255; PEAK=0; log "rjob $h $id: launching failed (exit $e); the job may still run"; return; }
  deadline=$(( $(date +%s) + $(sed -E 's/h$/*3600/; s/m$/*60/' <<< "$tl" | bc) + 900 ))
  local fails=0 r
  while :; do
    r=$(hssh "$h" "test -f $Lh/$id.rc && echo y || echo n" < /dev/null 2>/dev/null)
    [ "$r" = y ] && break
    if [ "$r" != n ]; then   # no answer: after three, drop the shared connection so the next call opens a new one
      fails=$((fails + 1)); [ "$fails" -ge 3 ] && { rm -f "$ST/cm-$(hdest "$h")" "$ST"/cm-192.168.*; fails=0; log "rjob $h $id: no answer three times; reconnecting"; }
    else fails=0; fi
    [ "$(date +%s)" -gt "$deadline" ] && { RC=255; PEAK=0; log "rjob $h $id: no rc by its deadline"; return; }
    sleep 5
  done
  # Never feed an empty SSH reply to shell arithmetic (a fatal syntax
  # error), or accept a partial build log as a clean workspace check.
  local bytes
  if ! retry_transfer "$id status" fetch_file "$h" "$Lh/$id.rc" "$ST/logs/$id.rc" ||
     ! read -r RC < "$ST/logs/$id.rc" || ! [[ "$RC" =~ ^[0-9]+$ ]] ||
     ! retry_transfer "$id log" fetch_file "$h" "$Lh/$id.log" "$ST/logs/$id.log"; then
    RC=255; PEAK=0; log "warning: rjob $h $id: result transfer failed"; return
  fi
  bytes=$(hssh "$h" "cat $Lh/$id.peak" < /dev/null 2>/dev/null) || bytes=0
  [[ "$bytes" =~ ^[0-9]+$ ]] || bytes=0
  PEAK=$((bytes / 1048576))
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

workspace_loop() { # box
  local h=$1 id o
  id=loop-$(date +%Y%m%d-%H%M%S)
  JOB_SLOT=integ-check JOB_JOBS=12 rjob "$h" "$id" 16G 1h cargo check --locked --workspace --all-targets --keep-going --message-format=short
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
lock_resolve() { # box
  local h=$1 W L before after moved
  W=$(hroot "$h")/wt; L=$(hroot "$h")/logs/rust
  log "lock: resolving Cargo.lock on $h"
  hssh "$h" "cd $W && flock $W.sync-lock sh -c 'cp Cargo.lock $L/Cargo.lock.before && CARGO_TARGET_DIR=$(hroot "$h")/target-misc timeout 600 \$HOME/.cargo/bin/cargo metadata --format-version 1 > /dev/null 2> $L/lock-resolve.err; cp Cargo.lock $L/Cargo.lock.resolved; cp $L/Cargo.lock.before Cargo.lock'" < /dev/null
  hssh "$h" "cat $L/Cargo.lock.resolved" < /dev/null > "$ST/Cargo.lock.resolved"
  hssh "$h" "cat $L/Cargo.lock.before" < /dev/null > "$ST/Cargo.lock.before"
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

# A standalone workspace whose Cargo.lock lacks what a shared path crate now depends on: resolve it
# on persvati with cargo metadata, and if that only adds packages (no locked version moves or goes)
# and the Mac's lock still equals HEAD's, write it into the Mac tree and commit that one path.
standalone_lock_fix() { # dir
  local d=$1 P W added moved f
  P=$(hroot persvati); W=$P/wt; f=$ST/lockfix.$(tr / _ <<< "$d")
  hssh persvati "cd $W/$d && cp Cargo.lock /tmp/lf.\$\$ && PATH=\$HOME/.cargo/bin:\$PATH CARGO_TARGET_DIR=$P/target-misc timeout 300 cargo metadata --format-version 1 > /dev/null 2>&1; rc=\$?; cp Cargo.lock /tmp/lf.new.\$\$; cp /tmp/lf.\$\$ Cargo.lock; cat /tmp/lf.new.\$\$; rm -f /tmp/lf.\$\$ /tmp/lf.new.\$\$; exit \$rc" < /dev/null > "$f.new" 2>/dev/null || { rm -f "$f.new"; return 1; }
  pairs() { awk '/^name = /{n=$3} /^version = /{print n" "$3}' "$1" | tr -d '"' | sort -u; }
  cmp -s "$f.new" "$REPO/$d/Cargo.lock" && { rm -f "$f.new"; return 1; }
  moved=$(comm -23 <(pairs "$REPO/$d/Cargo.lock") <(pairs "$f.new") | tr '\n' ' ')
  added=$(comm -13 <(pairs "$REPO/$d/Cargo.lock") <(pairs "$f.new") | tr '\n' ',' | sed 's/,$//')
  if [ -n "$moved" ]; then log "lockfix $d: resolution would move $moved; left alone"; rm -f "$f.new"; return 1; fi
  (cd "$REPO" && git ls-files --error-unmatch "$d/Cargo.lock" > /dev/null 2>&1 && cmp -s "$d/Cargo.lock" <(git show "HEAD:$d/Cargo.lock")) \
    || { log "lockfix $d: the Mac lock has uncommitted edits; left alone"; rm -f "$f.new"; return 1; }
  "${XBUS[@]}" lock "$ME" "file:$d/Cargo.lock" --ttl-s 60 > /dev/null
  cp "$f.new" "$REPO/$d/Cargo.lock"; rm -f "$f.new"
  printf '%s'"'"'s Cargo.lock lists what its dependency graph now reaches\n\nThe integrator'"'"'s standalone check stopped at "cannot update the lock file". Resolved with cargo\nmetadata: added %s; no locked version moved or removed.\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>\n' "$d" "${added:-dependency edges only}" > "$ST/lockfix.msg"
  (cd "$REPO" && git -c commit.gpgsign=false commit -q -F "$ST/lockfix.msg" -- "$d/Cargo.lock") && log "lockfix $d: committed $(cd "$REPO" && git log -1 --format=%h) (added ${added:-edges})"
  "${XBUS[@]}" release "$ME" "file:$d/Cargo.lock" > /dev/null
  return 0
}

standalone_checks() { # changed-files file, pass id: the standalone workspaces (own Cargo.lock) whose files changed, on persvati
  local changed=$1 cyc=$2 d id f
  mkdir -p "$ST/standalone"
  for d in $(cd "$REPO" && git ls-files '*Cargo.toml' | while read -r m; do grep -q '^\[workspace\]' "$m" && [ "$m" != Cargo.toml ] && [ -f "$(dirname "$m")/Cargo.lock" ] && dirname "$m"; done); do
    # These two build against checkouts kept outside this repository (breadstuffs' eth-lightclient;
    # adaptor-faest at 98c53a75, docs/notes/faest-applications.md): no box holds them.
    case "$d" in consensus/research/cost|dreggference/research/faest) continue ;; esac
    f=$ST/standalone/$(tr / _ <<< "$d")
    if [ -f "$f.status" ] && ! grep -q "^$d/" "$changed"; then continue; fi
    id=sa-$cyc-$(tr / _ <<< "$d")
    JOB_SLOT=integ-check JOB_JOBS=12 JOB_TARGET=$(hroot persvati)/target-standalone rjob persvati "$id" 8G 30m cargo check --locked --manifest-path "$d/Cargo.toml" --all-targets --keep-going --message-format=short
    if [ "$RC" != 0 ] && grep -q 'cannot update the lock file' "$ST/logs/$id.log" && standalone_lock_fix "$d"; then
      sync_to persvati "$(hroot persvati)/wt" "$REPO" >> "$changed" || return 1
      JOB_SLOT=integ-check JOB_JOBS=12 JOB_TARGET=$(hroot persvati)/target-standalone rjob persvati "$id-b" 8G 30m cargo check --locked --manifest-path "$d/Cargo.toml" --all-targets --keep-going --message-format=short
      id=$id-b
    fi
    echo "$( [ "$RC" = 0 ] && echo green || echo red ) $cyc $ST/logs/$id.log" > "$f.status"
    if [ "$RC" = 0 ]; then rm -f "$f.errors"; else errors_of "$ST/logs/$id.log" | head -20 > "$f.errors"; fi
  done
  return 0
}

# ---------------------------------------------------------------------------------------------
# Gates: scripts/integrator-gates.tsv (lane, crate, target, features, filters, class, env, args)
# ---------------------------------------------------------------------------------------------
gate_lines() { grep -vE '^\s*(#|$)' "$GATES" 2>/dev/null; }
gate_id() { printf '%s' "$1" | md5 -q | cut -c1-10; }
gset() { mkdir -p "$GS/$1"; echo "$3" > "$GS/$1/$2"; }
gget() { cat "$GS/$1/$2" 2>/dev/null; }
kid_of() { printf '%s%s' "${KNS:-}" "$1" | md5 -q | cut -c1-8; }   # KNS: the request lane's own namespace

crate_map() { # crate name -> Mac dir
  find "$REPO" \( -name target -o -name .lake -o -name node_modules -o -name .git -o -name output -o -name tmp \) -prune \
    -o -name Cargo.toml -print 2>/dev/null | while read -r m; do
    n=$(awk '/^\[package\]/{p=1;next} /^\[/{p=0} p && /^name *=/{gsub(/.*= *"|".*/,""); print; exit}' "$m")
    [ -n "$n" ] && printf '%s\t%s\n' "$n" "${m%/Cargo.toml}"
  done > "$ST/crates.tsv"
}
crate_dir_rel() { local d; d=$(awk -F'\t' -v c="$1" '$1==c{print $2}' "$ST/crates.tsv" | head -1); echo "${d#"$REPO"/}"; }

# The family of a build, each with its own test target on hbox: a = panzk and dsig crates, b = the rest.
family_of() { # cargo selection
  if grep -qE -- '-p (panzk|dsig)|--manifest-path (panzk|dsig-v2)/' <<< "$1"; then echo a; else echo b; fi
}

# A gate that times something, and every `bin` request, builds with the workspace's `measure` profile
# (the test profile's optimisation without debug assertions) where that workspace defines it; every
# other gate keeps debug assertions on, which have caught real bugs.
is_timing() { # gate line
  [ "$(cut -f6 <<< "$1")" = bin ] && return 0
  cut -f3,5,8 <<< "$1" | grep -qiE 'bench|timing|timed|measure|wall_?time'
}
gate_build() { # crate target features [measure] -> the cargo selection
  local crate=$1 target=$2 feat=$3 which sel="" prof=""
  if [ "${4:-}" = measure ]; then
    case "$crate" in path:*) grep -q '^\[profile\.measure\]' "$REPO/${crate#path:}/Cargo.toml" 2>/dev/null && prof=" --profile measure" ;;
      *) grep -q '^\[profile\.measure\]' "$REPO/Cargo.toml" && prof=" --profile measure" ;; esac
  fi
  case "$crate" in path:*) which="--manifest-path ${crate#path:}/Cargo.toml" ;; *) which="-p $crate" ;; esac
  case "$target" in lib) sel=--lib ;; test:*) sel="--test ${target#test:}" ;; bin:*) sel="--bin ${target#bin:}" ;;
    example:*) sel="--example ${target#example:}" ;; bench:*) sel="--bench ${target#bench:}" ;; all|-|"") sel="" ;; esac
  [ -n "$feat" ] && [ "$feat" != - ] && sel="$sel --features $feat"
  echo "cargo test --locked $which $sel$prof"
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
  [ -s "$1" ] || return 0     # a log that never came back lists no executables
  node -e '
    const fs = require("fs"); const [log, sel] = process.argv.slice(1);
    const m = sel.match(/--(lib|test|bin|example|bench)(?: (\S+))?/);
    for (const line of fs.readFileSync(log, "utf8").split("\n")) {
      if (!line.startsWith("{")) continue; let e; try { e = JSON.parse(line); } catch { continue; }
      if (e.reason !== "compiler-artifact" || !e.executable) continue;
      // a harness = false test or bench is built without --test; every other gated executable is a test harness
      if (!e.profile.test && !(m && (m[1] === "test" || m[1] === "bench"))) continue;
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
  : > "$ST/run.$cyc"; : > "$ST/run.$cyc.keyed"
  lib_blocked "$ST/logs/$lid.log"
  while IFS=$'\t' read -r lane crate target features filters class env args; do
    line="$lane	$crate	$target	$features	$filters	$class	$env	$args"; gid=$(gate_id "$line")
    gset "$gid" line "$line"
    grep -qxF "$line" "$ST/oneoff.tsv" 2>/dev/null && gset "$gid" oneoff 1
    cname=${crate#path:}; cname=${cname##*/}
    if [ -z "$(gget "$gid" status)" ] || grep -qx "$cname" "$ST/affected.$cyc" \
      || { [[ "$crate" == path:* ]] && path_gate_touched "${crate#path:}" "$ST/changed.used.$cyc"; }; then gset "$gid" stale 1; fi
    [ "$(gget "$gid" stale)" = 1 ] || continue
    # Blocked when the crate's library, or this gate's own target, does not compile.
    tn=${target#*:}; pat="lib"
    case "$target" in test:*) pat="lib|test \"$tn\"" ;; bin:*) pat="lib|bin \"$tn\"( test)?" ;; example:*) pat="lib|example \"$tn\"( test)?" ;; lib) pat="lib( test)?" ;; esac
    if grep -qE "could not compile \`$cname\` \(($pat)\)" "$ST/logs/$lid.log"; then
      gset "$gid" status blocked; gset "$gid" cycle "$cyc"
      gset "$gid" note "$(grep -E "could not compile \`$cname\` \(($pat)\)" "$ST/logs/$lid.log" | head -1) $(grep -m1 -E "^$(crate_dir_rel "$cname")/[^ ]*:[0-9]+:[0-9]+: error" "$ST/logs/$lid.log" | cut -c1-140)"
      oneoff_done "$gid"; continue
    fi
    dep=$(awk -F'\t' -v c="$cname" '$1==c{print $2; exit}' "$ST/libs-blocked")
    if [ -n "$dep" ]; then
      local dd; dd=$(crate_dir_rel "$dep")
      gset "$gid" status blocked; gset "$gid" cycle "$cyc"
      gset "$gid" note "dependency $dep (lib) does not compile: $(grep -m1 -E "^${dd:-NONE}/[^ ]*:[0-9]+:[0-9]+: error" "$ST/logs/$lid.log" | cut -c1-160)"
      oneoff_done "$gid"; continue
    fi
    # one-off requests first, oldest request first; never-run gates next; then the oldest result first
    printf '%s\t%s\n' "$( [ -n "$(gget "$gid" oneoff)" ] && printf '0%05d' "$(grep -nxF "$line" "$ST/oneoff.tsv" 2>/dev/null | head -1 | cut -d: -f1)" || { [ -z "$(gget "$gid" cycle)" ] && echo 1 || echo "2$(gget "$gid" cycle)"; } )" "$gid" >> "$ST/run.$cyc.keyed"
  done < <(gate_lines)
  sort -t$'\t' -k1,1 "$ST/run.$cyc.keyed" | cut -f2 > "$ST/run.$cyc"; rm -f "$ST/run.$cyc.keyed"
}

gate_builds() { # cycle: one `cargo test --no-run` per crate with all its gated targets, in run order (requests first)
  local cyc=$1 gid key lane crate target features filters class env args
  : > "$ST/keys.$cyc"
  for gid in $(cat "$ST/run.$cyc"); do
    IFS=$'\t' read -r lane crate target features filters class env args <<< "$(gget "$gid" line)"
    key=$(gate_build "$crate" "$target" "$features" "$(is_timing "$(gget "$gid" line)" && echo measure)")
    gset "$gid" key "$key"
    printf '%s\n' "$key" >> "$ST/keys.$cyc"
    rm -f "$ST/buildrc.$(kid_of "$key")"    # only this batch's build decides
  done
  : > "$ST/pb.$cyc"; : > "$ST/pr.$cyc"
  # crate groups in the order their first gate runs, so one-off requests are built and answered first
  awk '{g=$0; gsub(/ --(lib|test [^ ]+|bin [^ ]+|example [^ ]+|bench [^ ]+)/, "", g); if (!s[g]++) print g}' "$ST/keys.$cyc" > "$ST/groups.order.$cyc"
  sort -u "$ST/keys.$cyc" -o "$ST/keys.$cyc"
  awk '{g=$0; gsub(/ --(lib|test [^ ]+|bin [^ ]+|example [^ ]+|bench [^ ]+)/, "", g); print g "\t" $0}' "$ST/keys.$cyc" | sort > "$ST/groups.$cyc"
  build_family() { # family, test target directory on hbox
    local fam=$1 tdir=$2 h=hbox g sels gk all k kid brc
    for g in $(tr ' ' '\001' < "$ST/groups.order.$cyc"); do
      g=$(tr '\001' ' ' <<< "$g")
      [ "$fam" = all ] || [ "$(family_of "$g")" = "$fam" ] || continue
      sels=$(awk -F'\t' -v g="$g" '$1==g{print $2}' "$ST/groups.$cyc" | grep -oE -- '--(lib|test [^ ]+|bin [^ ]+|example [^ ]+|bench [^ ]+)' | sort -u | tr '\n' ' ')
      all=$(awk -F'\t' -v g="$g" '$1==g && $2==g' "$ST/groups.$cyc")   # a gate on every target builds every target
      [ -n "$all" ] && sels=""
      gk=$(kid_of "$g")
      # shellcheck disable=SC2086
      JOB_DIR=$(hroot "$h")/${WT:-wt} JOB_SLOT=${BSLOT:-integ-build} JOB_JOBS=${BJOBS:-12} JOB_TARGET=$tdir JOB_ENV=$TEST_ENV rjob "$h" "gb-$cyc-$gk" 18G 2h $g $sels --no-run --message-format=json-render-diagnostics
      brc=$RC
      printf 'group\t%s\t%s\n' "$gk" "$brc" >> "$ST/pb.$cyc"; progress "$cyc"
      for k in $(awk -F'\t' -v g="$g" '$1==g{print $2}' "$ST/groups.$cyc" | tr ' ' '\001'); do
        k=$(tr '\001' ' ' <<< "$k"); kid=$(kid_of "$k")
        exes_for "$ST/logs/gb-$cyc-$gk.log" "$k" > "$ST/exes.$kid"
        echo "$brc" > "$ST/buildrc.$kid"; echo "gb-$cyc-$gk" > "$ST/buildlog.$kid"; echo "$h" > "$ST/buildhost.$kid"
        # One failing target stops cargo for the crate: then each gated target builds alone.
        if [ "$brc" != 0 ] && [ -n "$sels" ] && [ "$(wc -w <<< "$sels")" -gt 1 ]; then
          # shellcheck disable=SC2086
          JOB_DIR=$(hroot "$h")/${WT:-wt} JOB_SLOT=${BSLOT:-integ-build} JOB_JOBS=${BJOBS:-12} JOB_TARGET=$tdir JOB_ENV=$TEST_ENV rjob "$h" "gb-$cyc-$kid" 18G 2h $k --no-run --message-format=json-render-diagnostics
          exes_for "$ST/logs/gb-$cyc-$kid.log" "$k" > "$ST/exes.$kid"
          echo "$RC" > "$ST/buildrc.$kid"; echo "gb-$cyc-$kid" > "$ST/buildlog.$kid"
          printf 'target\t%s\t%s\n' "$kid" "$RC" >> "$ST/pb.$cyc"; progress "$cyc"
        fi
      done
    done
  }
  # One test target, every group one after the other at 16 jobs: two targets in parallel built
  # every shared crate (dsig-slab, panzk-zkvm and their dependencies) twice and took 148 GB.
  build_family all "${TDIR:-$(hroot hbox)/target-test}"
  rm -f "$ST/groups.order.$cyc"
}

gate_cmd() { # gid -> the bash snippet that runs its executables on the box that built them
  local gid=$1 kid h dir e script lane crate target features filters class env args
  IFS=$'\t' read -r lane crate target features filters class env args <<< "$(gget "$gid" line)"
  kid=$(kid_of "$(gget "$gid" key)"); h=$(cat "$ST/buildhost.$kid")
  case "$crate" in path:*) dir=${crate#path:} ;; *) dir=$(crate_dir_rel "$crate") ;; esac
  [ "$filters" = - ] && filters=""; [ "$env" = - ] && env=""; [ "$args" = - ] && args=""
  # LiteSVM tests load the batch's own SBF images unless the row names others; a row naming the
  # integrator's directory on one box reads the same directory on the box that runs it.
  local sbf="DREGG_PROGRAM_SO=$(hroot "$h")/sbf/current/dreggference_program.so DSIG_SOLANA_SBF_SO=$(hroot "$h")/sbf/current/dsig_solana_sbf.so SOLANA_SQUARED_SBF_SO=$(hroot "$h")/sbf/current/solana_squared_sbf.so SOLANA_SQUARED_LAST_PROOF_SO=$(hroot "$h")/sbf/current/solana_squared_sbf_last_proof.so SOLANA_SQUARED_CALLER_SO=$(hroot "$h")/sbf/current/solana_squared_caller_sbf.so DREGG_COL_DISPUTE_SO=$(hroot "$h")/sbf/current/dreggference_col_dispute.so WETH_RS_SO=$(hroot "$h")/sbf/current/weth_transfer_rs.so VOICE_RS_SO=$(hroot "$h")/sbf/current/voice_cell_rs.so"
  env=${env//\/home\/ember\/mdpool\/dww-integ\//$(hroot "$h")/}; env=${env//\/home\/hbox\/lanes\/dww-integ\//$(hroot "$h")/}
  script="cd $(hroot "$h")/${WT:-wt}/$dir; rc=0"
  for e in $(cat "$ST/exes.$kid"); do
    script="$script; echo ==== $e; env CARGO_MANIFEST_DIR=$(hroot "$h")/${WT:-wt}/$dir CARGO_PKG_NAME=${crate##*[:/]} $sbf $(qwords "$env") $e $(qwords "$filters") $(qwords "$args") || rc=\$?"
  done
  echo "$script; exit \$rc"
}

# One-off requests (`test <crate> ...` sent to integrator on the bus) are gates for one run: the
# requester hears the result line and log path once, and the line leaves oneoff.tsv.
oneoff_lines() { cat "$ST/oneoff.tsv" 2>/dev/null; }

# An answer never predates its question. Every run's tree is recorded as $ST/tree.<cycle>:
# "<epoch the tree was taken>\t<what it was>" (a batch: its working-tree snapshot; a request: the
# tree req_tree made for it). A result answers a request only when that tree was taken at or after
# the request arrived (the mtime of oneoff-time/<gid>, touched when take_requests queued it);
# otherwise oneoff_done holds it (returns 1) and the request lane runs it again on a fresh tree.
oneoff_done() { # gid
  local gid=$1 line lane rt tt tdesc
  [ -n "$(gget "$gid" oneoff)" ] || return 0
  line=$(gget "$gid" line); lane=${line%%	*}
  rt=$(stat -f %m "$ST/oneoff-time/$gid" 2>/dev/null || echo 0)
  IFS=$'\t' read -r tt tdesc < "$ST/tree.$(gget "$gid" cycle)" 2>/dev/null || tt=0
  if [ "${tt:-0}" -lt "$rt" ]; then
    log "held the result of $gid for $lane: its tree ($(date -r "${tt:-0}" '+%H:%M:%S')) predates the request ($(date -r "$rt" '+%H:%M:%S'))"
    return 1
  fi
  "${XBUS[@]}" send "$ME" "$lane" "integrator: your test $(cut -f2-5 <<< "$line" | tr '\t' ' ' | sed 's/ - / /g') -> $(gget "$gid" status) at $(gget "$gid" cycle), on $tdesc (you asked at $(date -r "$rt" '+%H:%M:%S')). $(gget "$gid" note | cut -c1-500) log: $(gget "$gid" log)" > /dev/null
  grep -vxF "$line" "$ST/oneoff.tsv" > "$ST/oneoff.tsv.new"; mv "$ST/oneoff.tsv.new" "$ST/oneoff.tsv"
  rm -f "$GS/$gid/oneoff" "$ST/oneoff-time/$gid"
}

# The tree a test, bin or check request runs on, made when the request starts, so it is never
# older than the request: the Mac working tree as it is now, or with --head the HEAD of now (its
# emitted artifacts staged). With --with over the working tree, the last batch's substitutions for
# crates that did not compile (healed.txt) are laid over it first, so another lane's broken file
# does not stop the requester; the named files go on top in every case. Sets REQ_T (epoch, read
# before anything is copied) and REQ_DESC ("... tree of HH:MM:SS ...", quoted in the reply).
req_tree() { # dir head(0|1) "withs"
  local d=$1 head=$2 withs=$3 sha p c f src subs=""
  REQ_T=$(date +%s)
  if [ "$head" = 1 ]; then
    sha=$(cd "$REPO" && git rev-parse HEAD)
    head_export "$d" "$sha" || return 1
    REQ_DESC="HEAD ${sha:0:9}, the tree of $(date -r "$REQ_T" '+%H:%M:%S')"
  else
    mkdir -p "$d" && rsync -a --delete "${EXCLUDES[@]}" "$REPO/" "$d/" 2>> "$ST/serve.log" || return 1
    REQ_DESC="the working tree of $(date -r "$REQ_T" '+%H:%M:%S')"
    if [ -n "$withs" ] && [ -s "$ST/healed.txt" ] && [ -d "$ST/healed" ]; then
      while IFS=$'\t' read -r c f src _; do
        f=${f%% *}; [ -e "$ST/healed/$f" ] || continue
        if [[ "$f" == */ ]]; then rsync -a --delete "$ST/healed/$f" "$d/$f"; else mkdir -p "$d/$(dirname "$f")" && cp -p "$ST/healed/$f" "$d/$f"; fi
        subs="$subs; $f from $src"
      done < "$ST/healed.txt"
      [ -n "$subs" ] && REQ_DESC="$REQ_DESC with the last batch's substitutions for crates that did not compile (${subs#; })"
    fi
  fi
  for p in $withs; do if [ -e "$REPO/$p" ]; then mkdir -p "$d/$(dirname "$p")" && cp -p "$REPO/$p" "$d/$p"; else rm -f "$d/$p"; fi; done
  [ -z "$withs" ] || REQ_DESC="$REQ_DESC, and $withs from your working tree"
  return 0
}

gate_result() { # gid cycle logid rc peak
  local gid=$1 cyc=$2 lid=$3 rc=$4 peak=$5 st
  if [ "$rc" = 0 ]; then st=green; elif [ "$rc" = 124 ]; then st=timeout; else st=red; fi
  [ "$st" = green ] && ! grep -qE '^running [1-9]' "$ST/logs/$lid.log" && st=no-tests-matched
  gset "$gid" status "$st"; gset "$gid" cycle "$cyc"; gset "$gid" log "$ST/logs/$lid.log"; gset "$gid" peak "$peak"; gset "$gid" stale 0
  gset "$gid" note "$(grep -E '^test result:|panicked at' "$ST/logs/$lid.log" | head -3 | tr '\n' ' ')"
  oneoff_done "$gid"
}

# A `bin` request: the executables its build made, copied under a name of their own on the box that
# built them and on persvati (where its bench cores are), so a later build cannot replace them under
# the lane. bins/ directories older than a day are removed by box_status.
bin_out() { # gid cycle kid
  local gid=$1 cyc=$2 kid=$3 h line lane crate dir rel d pd exes
  h=$(cat "$ST/buildhost.$kid"); line=$(gget "$gid" line); lane=${line%%	*}; crate=$(cut -f2 <<< "$line")
  case "$crate" in path:*) rel=${crate#path:} ;; *) rel=$(crate_dir_rel "$crate") ;; esac
  d=$(hroot "$h")/bins/$lane-$cyc-${gid:0:6}; pd=$(hroot persvati)/bins/$lane-$cyc-${gid:0:6}
  exes=$(tr '\n' ' ' < "$ST/exes.$kid")
  if hssh "$h" "mkdir -p $d && cp $exes $d/" < /dev/null \
    && { [ "$h" = persvati ] || hssh "$h" "tar -C $d -cf - ." < /dev/null | hssh persvati "mkdir -p $pd && tar -C $pd -xf -"; }; then
    gset "$gid" status built
    gset "$gid" note "binaries$( grep -q -- '--profile measure' <<< "$(gget "$gid" key)" && echo " (measure profile: no debug assertions)"): $(for e in $exes; do printf '%s ' "${e##*/}"; done)in $h:$d and persvati:$pd. Run from $(hroot persvati)/wt/$rel (the integrator's synced tree) with CARGO_MANIFEST_DIR set to that directory."
  else
    gset "$gid" status red; gset "$gid" note "built, but copying its binaries failed"
  fi
  gset "$gid" cycle "$cyc"; gset "$gid" log "$ST/logs/$(cat "$ST/buildlog.$kid").log"
  oneoff_done "$gid"
}

# A run stopped at its memory cap: SIGKILL (137), swarm-build's SIGTERM (143), or an oom_kill.
cap_stop() { [ "$1" = 137 ] || [ "$1" = 143 ] || grep -q 'oom_kill [1-9]' "$2" 2>/dev/null; }

# A device gate (its env column has DSIG_VULKAN_REQUIRE_GPU=1) opens hbox's one GPU, which the GPU
# lanes' runs and timings share under the bus lock gpu:hbox. One device gate runs at a time: the
# batch's go to the heavy lane whatever their class, and a directory mutex holds the heavy lane and
# the request lane apart (both lock as this one peer). Each run is inside the bus lock, renewed
# while it lasts. A card that stays busy for half an hour leaves the gate as it was (still stale, so
# the next batch tries it): never red for that.
is_device_gate() { [[ "$(cut -f7 <<< "$1")" == *DSIG_VULKAN_REQUIRE_GPU=1* ]]; }
gpu_hold() { # 0: holding the card (GPU_RENEW is the renewer); 1: not within 30 minutes
  local t0=$SECONDS left
  until mkdir "$ST/gpu.mutex" 2>/dev/null; do
    if ! kill -0 "$(cat "$ST/gpu.mutex/pid" 2>/dev/null)" 2>/dev/null; then
      sleep 2   # a holder writes its pid at once; one still absent or dead is a stopped service's
      kill -0 "$(cat "$ST/gpu.mutex/pid" 2>/dev/null)" 2>/dev/null || rm -rf "$ST/gpu.mutex"
      continue
    fi
    [ $((SECONDS - t0)) -ge 1800 ] && return 1
    sleep 10
  done
  echo "$BASHPID" > "$ST/gpu.mutex/pid"
  left=$((1800 - (SECONDS - t0))); [ "$left" -ge 60 ] || left=60
  if ! "${XBUS[@]}" lock "$ME" gpu:hbox --ttl-s 600 --wait-ms $((left * 1000)) 2>&1 | grep -qF 'LOCKED [gpu:hbox]'; then
    rm -rf "$ST/gpu.mutex"; return 1
  fi
  ( while sleep 240; do "${XBUS[@]}" lock "$ME" gpu:hbox --ttl-s 600 --no-wait > /dev/null 2>&1; done ) &
  GPU_RENEW=$!
}
gpu_free() { kill "$GPU_RENEW" 2>/dev/null; "${XBUS[@]}" release "$ME" gpu:hbox > /dev/null 2>&1; rm -rf "$ST/gpu.mutex"; }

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
      oneoff_done "$gid"; echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    if [ "$(cut -f6 <<< "$(gget "$gid" line)")" = bin ]; then
      bin_out "$gid" "$cyc" "$kid"; echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    if { [ "$(cut -f6 <<< "$(gget "$gid" line)")" = heavy ] || is_device_gate "$(gget "$gid" line)"; } && [ -z "${REQ_INLINE:-}" ]; then
      gset "$gid" heavy-pending "$cyc"; gset "$gid" cmd "$(gate_cmd "$gid")"; gset "$gid" host "$(cat "$ST/buildhost.$kid")"
      echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    h=$(cat "$ST/buildhost.$kid")
    (
      dev=""; is_device_gate "$(gget "$gid" line)" && dev=1   # only in the request lane
      if [ -n "$dev" ] && ! gpu_hold; then
        gset "$gid" note "gpu:hbox stayed busy for 30 min at $cyc: not run"
        echo "$gid" >> "$ST/pr.$cyc"; progress "$cyc"; exit 0
      fi
      if [ "$(cut -f6 <<< "$(gget "$gid" line)")" = heavy ]; then   # only in the request lane
        JOB_SLOT=integ-reqrun JOB_ENV=$HEAVY_ENV rjob "$h" "gr-$cyc-$gid" 32G 3h bash -c "$(gate_cmd "$gid")"
      else
        JOB_ENV=$RUN_ENV rjob "$h" "gr-$cyc-$gid" 6G 20m bash -c "$(gate_cmd "$gid")"
        if [ -n "${REQ_INLINE:-}" ] && cap_stop "$RC" "$ST/logs/gr-$cyc-$gid.log.oom"; then
          JOB_SLOT=integ-reqrun JOB_ENV=$HEAVY_ENV rjob "$h" "gr-$cyc-$gid" 32G 3h bash -c "$(gate_cmd "$gid")"
        fi
      fi
      [ -n "$dev" ] && gpu_free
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
    if [ "$running" -ge 2 ]; then wait -n; running=$((running - 1)); fi
  done
  wait
}

big() { # heavy gates and device gates, one at a time, on hbox (32 GB)
  local gid cyc h dev
  while :; do
    gid=""
    for g in $(ls "$GS" 2>/dev/null); do [ -n "$(gget "$g" heavy-pending)" ] && { gid=$g; break; }; done
    [ -z "$gid" ] && { sleep 10; continue; }
    cyc=$(gget "$gid" heavy-pending); h=$(gget "$gid" host); rm -f "$GS/$gid/heavy-pending"
    dev=""; is_device_gate "$(gget "$gid" line)" && dev=1
    if [ -n "$dev" ] && ! gpu_hold; then gset "$gid" note "gpu:hbox stayed busy for 30 min at $cyc: not run; the next batch tries it"; continue; fi
    JOB_SLOT=integ-big JOB_ENV=$HEAVY_ENV rjob "${h:-hbox}" "gh-$cyc-$gid" 32G 3h bash -c "$(gget "$gid" cmd)"
    [ -n "$dev" ] && gpu_free
    if [ "$RC" = 126 ] || [ "$RC" = 127 ]; then gset "$gid" note "its executable was gone at $cyc (target cleaned); rebuilt next batch"; continue; fi
    gate_result "$gid" "$cyc" "gh-$cyc-$gid" "$RC" "$PEAK"
  done
}

# The SBF images the LiteSVM gates load (DREGG_PROGRAM_SO, DSIG_SOLANA_SBF_SO, SOLANA_SQUARED_SBF_SO, DREGG_COL_DISPUTE_SO),
# built on hbox from the batch's tree into sbf/current whenever a Rust source or manifest they could
# depend on changed; a failed build keeps the last good images. The vault's program is built a second time with its
# feature `last-proof` (SOLANA_SQUARED_LAST_PROOF_SO), for the gates that settle by a last proof.
sbf_build() { # cycle
  local P; P=$(hroot hbox)
  if ! grep -qE '^(dreggference/crates|dsig-v2/crates|identity)/|^Cargo\.lock$' "$ST/changed.used.$1" \
    && hssh hbox "test -f $P/sbf/current/dreggference_program.so && test -f $P/sbf/current/dsig_solana_sbf.so && test -f $P/sbf/current/solana_squared_sbf.so && test -f $P/sbf/current/solana_squared_sbf_last_proof.so && test -f $P/sbf/current/solana_squared_caller_sbf.so && test -f $P/sbf/current/dreggference_col_dispute.so && test -f $P/sbf/current/weth_transfer_rs.so && test -f $P/sbf/current/voice_cell_rs.so" < /dev/null; then return 0; fi
  # Each image builds on its own and replaces only its own file in sbf/current, so one program that
  # does not build keeps its last good image and does not hold back the others. weth-transfer-rs (a
  # standalone workspace, the Rust twin the Lean sBPF WETH program is compared with) and voice-cell-rs
  # (the same for the voice cell) are SBPFv3, as are the two verifier programs.
  JOB_SLOT=integ-sbf JOB_JOBS=4 JOB_TARGET=$(hroot hbox)/target-sbf JOB_ENV=CARGO_BUILD_JOBS=4 rjob hbox "sbf-$1" 16G 1h bash -c "S=\$HOME/.local/share/solana/install/active_release/bin/cargo-build-sbf; mkdir -p $P/sbf/current; bad=; for m in dreggference/crates/dreggference-program dsig-v2/crates/dsig-solana-sbf dsig-v2/crates/solana-squared-sbf dsig-v2/crates/solana-squared-caller-sbf dreggference/crates/dreggference-col-dispute dreggference/crates/weth-transfer-rs dreggference/crates/voice-cell-rs; do rm -rf $P/sbf/next && mkdir -p $P/sbf/next && echo \"==== \$m\" && x= && case \$m in */weth-transfer-rs|*/voice-cell-rs|*/dsig-solana-sbf|*/solana-squared-sbf|*/solana-squared-caller-sbf) x=\"--arch v3 -- --locked\" ;; esac && \$S --manifest-path \$m/Cargo.toml --sbf-out-dir $P/sbf/next \$x && cp $P/sbf/next/*.so $P/sbf/current/ || bad=\"\$bad \$m\"; done; rm -rf $P/sbf/next && mkdir -p $P/sbf/next && echo \"==== dsig-v2/crates/solana-squared-sbf, last-proof\" && \$S --manifest-path dsig-v2/crates/solana-squared-sbf/Cargo.toml --sbf-out-dir $P/sbf/next --arch v3 --features last-proof -- --locked && cp $P/sbf/next/solana_squared_sbf.so $P/sbf/current/solana_squared_sbf_last_proof.so || bad=\"\$bad solana-squared-sbf,last-proof\"; echo \"failed:\$bad\"; [ -z \"\$bad\" ]"
  echo "$( [ "$RC" = 0 ] && echo green || echo "red ($(grep -m1 '^failed:' "$ST/logs/sbf-$1.log"))" ) $1 $ST/logs/sbf-$1.log" > "$ST/sbf.txt"
}

# The web app's wasm (gitignored outputs in dreggference/web/public: the wallet, its prover, the
# action gate and its receipts) built by the app's own script on hbox, in its own copy of the Mac
# tree and its own target, then copied back into the Mac's public/ so the served wallet matches the Rust.
# A batch starts it in the background when Rust changed and no web build ran in 30 minutes.
web_build() {
  local R id; R=$(hroot hbox); id=web-$(date +%Y%m%d-%H%M%S)
  mkdir "$ST/web.lock" 2>/dev/null || return 0
  if ! sync_to hbox "$R/web-src" > /dev/null; then
    echo "red $id source sync failed" > "$ST/web.txt"; rmdir "$ST/web.lock"; return 1
  fi
  JOB_SLOT=integ-web JOB_JOBS=2 JOB_DIR=$R/web-src/dreggference/web JOB_TARGET=$(hroot hbox)/target-web rjob hbox "$id" 24G 2h \
    bash scripts/build-wasm.sh
  if [ "$RC" = 0 ]; then
    remote_rsync "$id download" -rc --include '*.wasm' --include 'solana2/***' --include 'gate/***' --exclude '*' \
      "hbox:$R/web-src/dreggference/web/public/" "$REPO/dreggference/web/public/" || {
        echo "red $id download failed" > "$ST/web.txt"; rmdir "$ST/web.lock"; return 1
      }
    echo "green $(date '+%H:%M:%S') $ST/logs/$id.log" > "$ST/web.txt"
  else
    echo "red $(date '+%H:%M:%S') $ST/logs/$id.log" > "$ST/web.txt"
  fi
  touch "$ST/web-built"; rmdir "$ST/web.lock"
}

fast_gate() { # cycle: scripts/fast_gate.sh on hbox
  local id=fg-$1
  JOB_SLOT=integ-fastgate JOB_TARGET=$(hroot hbox)/target-test JOB_ENV="$TEST_ENV $RUN_ENV" rjob hbox "$id" 24G 1h bash scripts/fast_gate.sh
  { echo "$( [ "$RC" = 0 ] && echo green || echo red ) $1 $ST/logs/$id.log"; grep -E '^FAIL' "$ST/logs/$id.log"; } > "$ST/fastgate.txt"
}

# ---------------------------------------------------------------------------------------------
# Lean projects on persvati, in their own copy of the tree (cargo build scripts run Lake in wt).
# A pass rebuilds the projects that hold or require a changed Lean file (hbox_verdict.sh's path
# selectors), so warm oleans make it minutes; lean.tsv keeps each project's last result.
# ---------------------------------------------------------------------------------------------
lean_loop() {
  local P id sel
  P=$(hroot persvati)/lean
  while :; do
    # Containment (12:50): rjob has been returning before the Lean driver finished, so runs piled
    # up on persvati. Never start one while a Lean job of ours is still alive there.
    if hssh persvati "cd $(hroot persvati)/logs/rust && for f in lean-*.pid; do i=\${f%.pid}; [ -f \$i.rc ] && continue; kill -0 \$(cat \$f) 2>/dev/null && exit 0; done; exit 1" < /dev/null; then
      log "lean: a previous run is still alive on persvati; waiting"; sleep 60; continue
    elif [ "$?" != 1 ]; then
      log "warning: Lean job status unknown; waiting"; sleep 60; continue
    fi
    if ! sync_to persvati "$P/src" >> "$ST/lean-changed"; then
      log "warning: Lean sync failed; keeping changes for the next pass"; sleep 30; continue
    fi
    sel=$(grep -E '\.lean$|(^|/)lakefile\.(lean|toml)$|(^|/)lake-manifest\.json$|(^|/)lean-toolchain$' "$ST/lean-changed" \
      | sort -u | tr '\n' ' ')   # files, not directories: a directory holding Rust would add a cargo step
    [ -s "$ST/lean.tsv" ] || sel=lean
    if [ -z "$sel" ]; then : > "$ST/lean-changed"; touch "$ST/lean-idle"; sleep 30; continue; fi
    id=lean-$(date +%Y%m%d-%H%M%S); echo "$id running since $(date '+%H:%M:%S') for: $sel" > "$ST/lean-run"
    log "lean: $id for $sel"
    # env -u: each Lean step opens its own swarm-build scope (20 GB), not the driver's 2 GB one
    # shellcheck disable=SC2086
    JOB_SLOT=integ-lean JOB_DIR=$P/src rjob persvati "$id" 2G 6h env -u SWARM_BUILD_INNER HBV_ROOT="$P" HBV_TARGET="$P/target" HBV_LEAN_MEM=20G HBV_LEAN_THREADS=4 \
      bash scripts/hbox_verdict.sh --on-hbox "$P/logs/$id" $sel
    log "lean: $id returned rc ${RC:-?}"
    if [ "$RC" = 255 ] || ! retry_transfer "$id verdict" fetch_file persvati "$P/logs/$id/verdict.tsv" "$ST/lean-result.tsv"; then
      log "warning: $id missing verdict; keeping changes for the next pass"; sleep 30; continue
    fi
    : > "$ST/lean-changed"
    if ! grep '^lean:' "$ST/lean-result.tsv" > "$ST/lean-new.tsv"; then
      echo "$id finished with no matching Lean projects" > "$ST/lean-run"; sleep 30; continue
    fi
    { [ -f "$ST/lean.tsv" ] && awk -F'\t' 'NR==FNR{n[$1]=1; next} !($1 in n)' "$ST/lean-new.tsv" "$ST/lean.tsv"; cat "$ST/lean-new.tsv"; } > "$ST/lean.tsv.new"
    mv "$ST/lean.tsv.new" "$ST/lean.tsv"
    lean_budget "$P/logs/$id/lean-budget.tsv" "$P/src"
    tree_trim persvati
    echo "$id finished $(date '+%H:%M:%S'): $(awk -F'\t' '{printf "%s %s %ss; ", $1, $2, $3}' "$ST/lean-new.tsv") logs $P/logs/$id" > "$ST/lean-run"
    write_verdict
  done
}

# Ember's budget for a Lean module (2026-12-17): under 2 GB and under 60 s. Each pass's per-module log
# (scripts/lean_budget.sh) joins lean-budget.tsv, newest line per module; the report names the
# modules over budget with owner and last commit (lean-budget.txt), and lean-budget-counts.log keeps
# the count per pass so the verdict shows its direction.
lean_budget() { # remote log, remote tree root
  local new=$ST/lean-budget.new n prev
  hssh persvati "cat $1 2>/dev/null" < /dev/null > "$new"
  [ -s "$new" ] || { rm -f "$new"; return 0; }
  { [ -f "$ST/lean-budget.tsv" ] && awk -F'\t' 'NR==FNR{k[$1"/"$2]=1; next} !(($1"/"$2) in k)' "$new" "$ST/lean-budget.tsv"; cat "$new"; } > "$ST/lean-budget.tsv.next"
  mv "$ST/lean-budget.tsv.next" "$ST/lean-budget.tsv"; rm -f "$new"
  (cd "$REPO" && bash scripts/lean_budget.sh report "$ST/lean-budget.tsv" "$2") > "$ST/lean-budget.txt" 2>/dev/null
  n=$(grep -c . "$ST/lean-budget.txt"); prev=$(tail -1 "$ST/lean-budget-counts.log" 2>/dev/null | awk '{print $2}')
  echo "$(date '+%H:%M') $n $(cut -f2 "$ST/lean-budget.tsv" | sort -u | grep -c .)" >> "$ST/lean-budget-counts.log"
}

# Load and root-disk free space of both boxes, for the verdict's header (lanes judge a timing by it).
# Over load 48, the three lanes with the most processes there (by the lane directory each runs in).
box_status() {
  local h l f top
  for h in hbox persvati; do
    # The shared sccache server runs outside every job's cgroup (lanes on the box use it too), and
    # per-request binaries older than a day go.
    hssh "$h" "SCCACHE_IDLE_TIMEOUT=0 \$HOME/.cargo/bin/sccache --start-server > /dev/null 2>&1; find $(hroot "$h")/bins -mindepth 1 -maxdepth 1 -mmin +1440 -exec rm -rf {} + 2>/dev/null" < /dev/null > /dev/null 2>&1
    read -r l f < <(hssh "$h" "cut -d' ' -f1 /proc/loadavg; df -B1G --output=avail / | tail -1" < /dev/null 2>/dev/null | tr '\n' ' ')
    top=""
    if [ -n "$l" ] && [ "${l%%.*}" -ge 48 ]; then
      top=$(hssh "$h" "find /proc -mindepth 2 -maxdepth 2 -name cwd -printf '%l\n' 2>/dev/null | sed -nE 's#^/(tank/lanes|home/hbox/lanes|home/ember/mdpool)/([^/]+).*#\2#p' | sort | uniq -c | sort -rn | head -3" < /dev/null 2>/dev/null \
        | awk '{printf "%s%s %s", (NR > 1 ? ", " : ""), $2, $1}')
    fi
    echo "$h load ${l:-?} on 24 threads${top:+ (most processes: $top)}, ${f:-?} GB free on /$( [ -s "$ST/tree-size.$h" ] && echo " (my tree $(cat "$ST/tree-size.$h") GB, cap $(tree_cap "$h"))")$( [ -n "$f" ] && [ "$f" -lt 60 ] && echo ' (UNDER 60 GB: clean your own build output)')"
  done > "$ST/boxes.txt.new"
  mv "$ST/boxes.txt.new" "$ST/boxes.txt"
}

# ---------------------------------------------------------------------------------------------
# Fast loop: compile check of the working tree on persvati, every few minutes
# ---------------------------------------------------------------------------------------------
fast_loop() {
  local P id t0 lid secs
  P=$(hroot persvati)
  while :; do
    t0=$(date +%s); id=$(date +%Y%m%d-%H%M%S)
    until mkdir "$ST/snap.lock" 2>/dev/null; do sleep 1; done   # the test loop copies snap under this lock
    # The change list goes to a file and is read whole: a reader that exits at the first line
    # (`| grep -q .`) ends rsync with code 13 as soon as the list outgrows one pipe buffer, and
    # the snapshot then stops part-way on every pass (2026-12-18: 53,417 paths behind for 30 min).
    if ! rsync -a --delete --itemize-changes "${EXCLUDES[@]}" "$REPO/" "$ST/snap/" > "$ST/snap.changed" 2>> "$ST/serve.log"; then
      rm -f "$ST/snap.id"; rmdir "$ST/snap.lock"
      log "warning: $id snapshot failed; retrying next pass"; sleep 15; continue
    fi
    if [ -s "$ST/snap.changed" ] || [ ! -s "$ST/snap.id" ]; then
      echo "$id" > "$ST/snap.id"    # the snapshot the next test batch takes
    fi
    rmdir "$ST/snap.lock"
    if ! sync_to persvati "$P/wt" "$ST/snap" >> "$ST/fast-changed"; then
      log "warning: fast pass $id sync failed; keeping changes for the next pass"; sleep 15; continue
    fi
    if [ ! -s "$ST/fast-changed" ] && [ -f "$ST/fast-done" ]; then
      touch "$ST/fast-idle"; echo "fast pass: idle since $(date -r "$ST/fast-done" '+%H:%M:%S') (working tree unchanged)" > "$ST/fast-progress.txt"; sleep 15; continue
    fi
    echo "fast pass $id: compile check since $(date '+%H:%M:%S') ($(grep -c . "$ST/fast-changed") changed paths)" > "$ST/fast-progress.txt"
    workspace_loop persvati
    if [ "$RC" = 255 ]; then log "warning: fast pass $id lost its job; retrying next pass"; sleep 15; continue; fi
    lid=$(cat "$ST/last-loop-id")
    if grep -q 'cannot update the lock file' "$ST/logs/$lid.log"; then lock_resolve persvati; continue; fi
    echo "fast pass $id: standalone workspaces since $(date '+%H:%M:%S')" > "$ST/fast-progress.txt"
    standalone_checks "$ST/fast-changed" "$id" || { sleep 15; continue; }
    : > "$ST/fast-changed"
    secs=$(( $(date +%s) - t0 ))
    echo "$id $secs $lid" > "$ST/fast-pass.info"; echo "$id $secs $(head -1 "$ST/latest-errors.txt" | sed 's/^workspace check [^:]*: //')" >> "$ST/fast-passes.log"
    touch "$ST/fast-done"; echo "fast pass $id: done in $secs s" > "$ST/fast-progress.txt"
    box_status
    write_verdict
  done
}

# ---------------------------------------------------------------------------------------------
# Batches
# ---------------------------------------------------------------------------------------------
progress() { # cycle [stage]
  local cyc=$1 stg since nb mb nt nr mr pf=progress
  [[ "$cyc" == rq-* ]] && pf=request-progress   # the request lane
  [ -n "${2:-}" ] && printf '%s\t%s\n' "$2" "$(date +%s)" > "$ST/$pf.stage"
  IFS=$'\t' read -r stg since < "$ST/$pf.stage"
  mb=$(cut -f1 "$ST/groups.$cyc" 2>/dev/null | sort -u | grep -c .)
  nb=$(grep -c '^group' "$ST/pb.$cyc" 2>/dev/null); nt=$(grep -c '^target' "$ST/pb.$cyc" 2>/dev/null)
  mr=$(grep -c . "$ST/run.$cyc" 2>/dev/null); nr=$(sort -u "$ST/pr.$cyc" 2>/dev/null | grep -c .)
  printf 'batch %s: %s since %s (%d s); crate builds %d/%d (+%d single-target); gates decided %d/%d; updated %s\n' \
    "$cyc" "$stg" "$(date -r "$since" '+%H:%M:%S')" $(( $(date +%s) - since )) "${nb:-0}" "${mb:-0}" "${nt:-0}" "${nr:-0}" "${mr:-0}" \
    "$(date '+%H:%M:%S')" > "$ST/$pf.txt.$BASHPID"
  mv "$ST/$pf.txt.$BASHPID" "$ST/$pf.txt"
}

stall_watch() { # the fast loop silent 15 min, or the slow loop 90 min: the root hears, then every 30 min
  local now last a p which limit f
  now=$(date +%s)
  for which in fast slow; do
    if [ "$which" = fast ]; then f="$ST/fast-done $ST/fast-idle"; limit=900; else f="$ST/cycle-done $ST/cycle-idle"; limit=5400; fi
    # shellcheck disable=SC2086
    last=$(stat -f %m $f "$ST/serve-started" 2>/dev/null | sort -n | tail -1)
    [ $(( now - ${last:-$now} )) -ge "$limit" ] || continue
    a=$(stat -f %m "$ST/stall-alarm.$which" 2>/dev/null || echo 0)
    [ "$a" -gt "${last:-0}" ] && [ $(( now - a )) -lt 1800 ] && continue
    touch "$ST/stall-alarm.$which"
    p="$(cat "$ST/$( [ $which = fast ] && echo fast- )progress.txt" 2>/dev/null)"
    log "stall alarm ($which): $p"
    "${XBUS[@]}" send "$ME" fable "integrator: the $which loop has not completed a pass in $(( (now - last) / 60 )) min. $p" > /dev/null
  done
}

# A test batch's tree: the Mac working tree as the compile loop last snapshotted it ($ST/snap),
# uncommitted edits included, healed so that nobody's broken file stops anyone else's tests
# (ember, 2026-12-18: "we need to be more fluid and less rigid"). heal_snapshot checks the workspace
# on hbox and, for each crate that does not compile, substitutes and checks again:
#   round 1: each file its errors name, from HEAD (absent from HEAD: from the last good tree);
#   round 2: the crate's directory, from HEAD (its edited and new files; ignored artifacts stay);
#   round 3: the crate's directory from the last good tree ($ST/lastgood: per crate, the directory
#            as it was in the last snapshot in which that crate built).
# What is still red after that is blocked. $ST/healed.txt names every substitution (crate, path,
# source, the error that caused it); the lane whose file was replaced hears once.

# HEAD exported (git archive) with the emitted artifacts staged from the Mac checkout, into <dir>.
head_export() { # dir [sha]
  local d=$1 sha=${2:-}; [ -n "$sha" ] || sha=$(cd "$REPO" && git rev-parse HEAD)
  rm -rf "$d.new" && mkdir -p "$d.new" \
    && (cd "$REPO" && git archive "$sha" | tar -x -C "$d.new") \
    && (cd "$REPO" && bash scripts/emit-all --stage "$d.new") > "$ST/stage.log" 2>&1 \
    && rm -rf "$d" && mv "$d.new" "$d"
}

# The workspace check of hbox:wt (the test target's build scripts and proc macros are shared).
ws_check() { # job id
  JOB_SLOT=integ-build JOB_JOBS=16 JOB_TARGET=$(hroot hbox)/target-test JOB_ENV=$TEST_ENV rjob hbox "$1" 16G 1h \
    cargo check --locked --workspace --all-targets --keep-going --message-format=short
}

# The lane to tell about a path: the last to lock it on the bus, else its owner.
lane_of_path() {
  local l; l=$(grep -F "\"file:$1\"" "$HOME/.dww-xbus/xbus.jsonl" 2>/dev/null | grep '"type":"lock"' | tail -1 | grep -o '"from":"[^"]*"' | cut -d'"' -f4)
  echo "${l:-$(owner_of "$1")}"
}

# Record a substitution and tell the lane once (per path and error).
healed_note() { # crate path source error
  local c=$1 f=$2 src=$3 err=$4 lane key
  printf '%s\t%s\t%s\t%s\n' "$c" "$f" "$src" "$err" >> "$ST/healed.txt.new"
  lane=$(lane_of_path "$f"); key=$(printf '%s %s' "$f" "$err" | md5 -q | cut -c1-12)
  mkdir -p "$ST/notified"
  if [ "$lane" != unowned ] && [ ! -e "$ST/notified/$key" ] && ! grep -qx "$lane" "$ST/parked.txt" 2>/dev/null; then
    touch "$ST/notified/$key"
    "${XBUS[@]}" send "$ME" "$lane" "integrator: $c does not compile in the working tree, so this test batch took $f from $src and tested everything else as you have it. The error: ${err:0:300}. Your file is untouched on the Mac; fix it when you can." > /dev/null
  fi
}

heal_snapshot() { # cycle: $ST/heal (a copy of the working-tree snapshot) -> hbox:wt, healed and checked
  local cyc=$1 round lid c dir f err files
  : > "$ST/healed.txt.new"
  for round in 0 1 2 3; do
    sync_to hbox "$(hroot hbox)/wt" "$ST/heal" >> "$ST/changed.pending" || return 1
    if [ "$round" = 0 ] && { [ ! -s "$ST/metadata.json" ] || grep -qE '(^|/)Cargo\.(toml|lock)$' "$ST/changed.pending"; }; then
      hssh hbox "cd $(hroot hbox)/wt && \$HOME/.cargo/bin/cargo metadata --format-version 1 --locked 2>/dev/null" < /dev/null > "$ST/metadata.json.new" \
        && [ -s "$ST/metadata.json.new" ] && mv "$ST/metadata.json.new" "$ST/metadata.json"
    fi
    progress "$cyc" "workspace check $round of the working tree$( [ "$round" -gt 0 ] && echo ", healed")"
    lid=hc-$cyc-$round; ws_check "$lid"
    [ "$RC" != 255 ] || return 1
    grep -oE 'could not compile `[^`]+`' "$ST/logs/$lid.log" | cut -d'`' -f2 | sort -u > "$ST/heal-failed"
    [ -s "$ST/heal-failed" ] && [ "$round" -lt 3 ] || break
    for c in $(cat "$ST/heal-failed"); do
      dir=$(crate_dir_rel "$c"); [ -n "$dir" ] || continue
      err=$(grep -m1 -E "^$dir/[^ ]*:[0-9]+:[0-9]+: error" "$ST/logs/$lid.log" || grep -m1 -E '^error' "$ST/logs/$lid.log"); err=${err:0:300}
      case $round in
        0) files=$(grep -E '^[^ ]+:[0-9]+:[0-9]+: error' "$ST/logs/$lid.log" | cut -d: -f1 | grep "^$dir/" | sort -u)
           for f in $files; do
             [ -f "$REPO/$f" ] || continue
             if (cd "$REPO" && git diff --quiet HEAD -- "$f" 2>/dev/null) && (cd "$REPO" && git cat-file -e "HEAD:$f" 2>/dev/null); then continue; fi   # already HEAD's
             if (cd "$REPO" && git cat-file -e "HEAD:$f" 2>/dev/null); then
               rm -f "$ST/heal/$f"; mkdir -p "$(dirname "$ST/heal/$f")" && (cd "$REPO" && git show "HEAD:$f") > "$ST/heal/$f" && healed_note "$c" "$f" HEAD "$err"
             elif [ -f "$ST/lastgood/$f" ]; then
               rm -f "$ST/heal/$f"; mkdir -p "$(dirname "$ST/heal/$f")" && cp -p "$ST/lastgood/$f" "$ST/heal/$f" && healed_note "$c" "$f" "the last good tree" "$err"
             fi
           done ;;
        1) files=$(cd "$REPO" && { git ls-files -m -d -o --exclude-standard -- "$dir"; } | sort -u)
           [ -n "$files" ] || continue
           for f in $files; do rm -f "$ST/heal/$f"; done
           (cd "$REPO" && git archive HEAD -- "$dir") | tar -x -C "$ST/heal" 2>/dev/null
           healed_note "$c" "$dir/ ($(wc -w <<< "$files" | tr -d ' ') edited or new files)" HEAD "$err" ;;
        2) [ -d "$ST/lastgood/$dir" ] || continue
           rsync -a --delete "$ST/lastgood/$dir/" "$ST/heal/$dir/"
           healed_note "$c" "$dir/" "the last good tree" "$err" ;;
      esac
    done
  done
  mv "$ST/healed.txt.new" "$ST/healed.txt"
  echo "$lid" > "$ST/head-check-id"; echo "$cyc $(cat "$ST/slow-snap")" > "$ST/head-check.info"
  # The last good tree: every crate that built in this snapshot keeps its directory as it is now.
  lib_blocked "$ST/logs/$lid.log"
  { cat "$ST/heal-failed"; cut -f1 "$ST/libs-blocked"; } | sort -u > "$ST/heal-red"
  if [ ! -d "$ST/lastgood" ]; then cp -R "$ST/heal" "$ST/lastgood"
  else
    awk -F'\t' 'NR==FNR{r[$1]=1; next} !($1 in r){print $2}' "$ST/heal-red" "$ST/crates.tsv" | while read -r dir; do
      dir=${dir#"$REPO"/}; [ -d "$ST/heal/$dir" ] && mkdir -p "$ST/lastgood/$dir" && rsync -a --delete "$ST/heal/$dir/" "$ST/lastgood/$dir/"
    done
  fi
  # check requests start from this healed tree
  rsync -a --delete "$ST/heal/" "$ST/healed/" || return 1
  write_verdict
  return 0
}

converge() { # the test loop, on hbox, over the working tree healed by heal_snapshot
  local cyc t0 lid sid fgp sbp
  while :; do
    cyc=$(date +%Y%m%d-%H%M%S); t0=$(date +%s)
    sid=$(cat "$ST/snap.id" 2>/dev/null)
    # slow-snap names the attempt in progress. Only slow-batch.info records
    # completion, including when we restart with an interrupted batch.
    if [ -z "$sid" ] || [ "$sid" = "$(cut -d' ' -f3 "$ST/slow-batch.info" 2>/dev/null)" ]; then
      touch "$ST/cycle-idle"; progress "$cyc" "idle (working tree ${sid:-not yet snapshotted} tested; waiting for a change)"; sleep 20; continue
    fi
    drop_stale_requests
    progress "$cyc" "copy of the working-tree snapshot $sid"
    until mkdir "$ST/snap.lock" 2>/dev/null; do sleep 1; done
    if ! sid=$(cat "$ST/snap.id" 2>/dev/null) || [ -z "$sid" ] || ! rsync -a --delete "$ST/snap/" "$ST/heal/"; then
      rmdir "$ST/snap.lock"; log "warning: batch $cyc snapshot unavailable; retrying next cycle"; sleep 20; continue
    fi
    rmdir "$ST/snap.lock"
    echo "$sid" > "$ST/slow-snap"; touch "$ST/last-sync"
    log "batch $cyc on the working tree of $sid"
    if ! heal_snapshot "$cyc"; then
      log "warning: batch $cyc failed preparing $sid; keeping pending changes for the next cycle"
      progress "$cyc" "preparation failed, retrying"; sleep 20; continue
    fi
    "${XBUS[@]}" send "$ME" all "integrator: test batch $cyc tests the working tree as of ${sid:9:2}:${sid:11:2}:${sid:13:2} (uncommitted edits included); a crate that does not compile is healed from HEAD or its last good tree, named in verdict.txt. Queued requests: $(grep -c . "$ST/oneoff.tsv" 2>/dev/null || echo 0)." > /dev/null
    lid=$(cat "$ST/head-check-id")
    printf '%s\tthe working tree of %s%s\n' "$(date -j -f %Y%m%d-%H%M%S "$sid" +%s)" "${sid:9:2}:${sid:11:2}:${sid:13:2}" \
      "$(awk -F'\t' '{printf "%s%s: %s from %s", (NR > 1 ? "; " : " (substituted because they did not compile: "), $1, $2, $3} END {if (NR) printf ")"}' "$ST/healed.txt" 2>/dev/null | cut -c1-300)" > "$ST/tree.$cyc"
    progress "$cyc" "selecting gates"
    sort -u "$ST/changed.pending" > "$ST/changed.used.$cyc"
    affected_crates "$ST/changed.used.$cyc" | sort -u > "$ST/affected.$cyc"
    select_gates "$cyc" "$lid"
    progress "$cyc" "gate builds"
    sbf_build "$cyc" >> "$ST/serve.out" 2>&1 & sbp=$!
    gate_builds "$cyc"
    wait "$sbp"
    fast_gate "$cyc" >> "$ST/serve.out" 2>&1 & fgp=$!
    if grep -qE '\.rs$|Cargo\.(toml|lock)$' "$ST/changed.used.$cyc" && [ -z "$(find "$ST/web-built" -mmin -30 2>/dev/null)" ]; then
      web_build >> "$ST/serve.out" 2>&1 &
    fi
    progress "$cyc" "gate runs"
    gate_runs "$cyc"
    if [ -f "$ST/lock-retry.$cyc" ]; then progress "$cyc" "Cargo.lock resolution"; lock_resolve hbox; fi
    progress "$cyc" "fast gate"
    wait "$fgp"
    echo "$cyc $(( $(date +%s) - t0 )) $sid" > "$ST/slow-batch.info"
    : > "$ST/changed.pending"
    write_verdict
    touch "$ST/cycle-done"; echo "$cyc $(( $(date +%s) - t0 ))" >> "$ST/cycles.log"
    progress "$cyc" "measuring my hbox tree"; tree_trim hbox
    progress "$cyc" "done in $(( $(date +%s) - t0 )) s"
    rm -f "$ST"/changed.used.20* "$ST"/affected.20* 2>/dev/null
    find "$ST" -maxdepth 1 -name 'tree.20*' -mtime +2 -delete   # heavy runs answer from their batch's record for a while
  done
}

gate_shown() { # a gate due to rerun shows "stale" with its last result
  local st; st=$(gget "$1" status)
  if [ "$(gget "$1" stale)" = 1 ] && [ "$st" != blocked ]; then echo "stale(last:${st:-none})"; else echo "${st:-none}"; fi
}

write_verdict() { # from the loops' state files; called by each loop when it finishes a pass
  local fid fsecs flid cyc csecs snap n gid lines
  read -r fid fsecs flid < "$ST/fast-pass.info" 2>/dev/null
  read -r cyc csecs snap < "$ST/slow-batch.info" 2>/dev/null
  lines=$(gate_lines)
  uncommitted_by_lane > "$ST/uncommitted-by-lane.txt"
  {
    echo "Compile (fast loop, persvati): pass ${fid:-none} took ${fsecs:-?} s. Working tree as of ${fid:+${fid:9:2}:${fid:11:2}:${fid:13:2}}."
    head -2 "$ST/latest-errors.txt"; sed -n '3,400p' "$ST/latest-errors.txt"
    echo; echo "Standalone workspaces:"
    for f in "$ST"/standalone/*.status; do [ -f "$f" ] && printf '  %-48s %s\n' "$(basename "$f" .status | tr _ /)" "$(cat "$f")"; done
    echo; echo "Lean projects (persvati; $(cat "$ST/lean-run" 2>/dev/null)):"; column -t -s "$(printf '\t')" "$ST/lean.tsv" 2>/dev/null | sed 's/^/  /'
    echo; echo "Lean modules over budget (2 GB or 60 s; modules compiled since the guard was wired, newest measure):"; sed 's/^/  /' "$ST/lean-budget.txt" 2>/dev/null
    echo; echo "Tests (slow loop, hbox): batch ${cyc:-none} on snapshot ${snap:-none} took ${csecs:-?} s."
    echo "Fast gate: $(cat "$ST/fastgate.txt" 2>/dev/null)"
    echo "SBF images (hbox sbf/current): $(cat "$ST/sbf.txt" 2>/dev/null)"
    echo "Web wasm (dreggference/web/public): $(cat "$ST/web.txt" 2>/dev/null)"
    echo "Gates (lane crate target filters: status@batch; note):"
    for gid in $(ls "$GS"); do
      [ -f "$GS/$gid/line" ] || continue
      grep -qxF "$(gget "$gid" line)" <<< "$lines" || continue
      printf '%s\t%s@%s\t%s%s\n' "$(cut -f1-5 <<< "$(gget "$gid" line)" | tr '\t' ' ' | sed 's/ - / /g')" "$(gate_shown "$gid")" "$(gget "$gid" cycle)" \
        "$( [ -n "$(gget "$gid" heavy-pending)" ] && echo "heavy run pending; " )" "$(gget "$gid" note)"
    done | sort
    echo; echo "Uncommitted files by lane (count, oldest age):"; cat "$ST/uncommitted-by-lane.txt"
  } > "$ST/verdict-detail.txt.$BASHPID"
  mv "$ST/verdict-detail.txt.$BASHPID" "$ST/verdict-detail.txt"
  {
    echo "Written $(date '+%H:%M:%S'). HEAD $(cd "$REPO" && git log -1 --format='%h %s' | cut -c1-100)"
    echo "Boxes ($(date -r "$ST/boxes.txt" '+%H:%M' 2>/dev/null)): $(paste -sd ';' "$ST/boxes.txt" 2>/dev/null | sed 's/;/; /')"
    local hb; for hb in hbox persvati; do [ -d "$ST/disk-low.$hb" ] && echo "DISK: $hb is under its $(hfloor "$hb") GB floor; no job of mine starts there until it is above it (since $(date -r "$ST/disk-low.$hb" '+%H:%M'))"; done
    # The batch's tree: what was substituted because it did not compile, and what still does not.
    local hcyc hsid; read -r hcyc hsid < "$ST/head-check.info" 2>/dev/null
    if [ -n "${hsid:-}" ]; then
      echo "Test tree (batch ${hcyc:-?}): the working tree of ${hsid:9:2}:${hsid:11:2}, $( [ -s "$ST/healed.txt" ] && echo "with $(wc -l < "$ST/healed.txt" | tr -d ' ') substitution(s) because the original did not compile:" || echo "as it was (every crate compiled)")"
      awk -F'\t' '{printf "    %s: %s taken from %s: %s\n", $1, $2, $3, substr($4, 1, 160)}' "$ST/healed.txt" 2>/dev/null | head -10
      [ -s "$ST/heal-failed" ] && echo "    still not compiling after healing (gates blocked): $(tr '\n' ' ' < "$ST/heal-failed")"
    fi
    n=$(grep -cE '^[^ ]+:[0-9]+:[0-9]+: error' "$ST/latest-errors.txt")
    if grep -q ': green,' "$ST/latest-errors.txt"; then
      echo "Working tree (early warning, gates nothing): GREEN (fast pass ${fid:-?}, ${fsecs:-?} s)"
    else
      echo "Working tree (early warning, gates nothing): RED (fast pass ${fid:-?}, ${fsecs:-?} s): $n error(s) in $(grep -E '^[^ ]+:[0-9]+:[0-9]+: error' "$ST/latest-errors.txt" | cut -d: -f1 | sort -u | grep -c .) file(s); first:"
      { grep -m1 -E '^[^ ]+:[0-9]+:[0-9]+: error' "$ST/latest-errors.txt" || grep -m1 -E '^error' "$ST/logs/$flid.log" 2>/dev/null || { echo "no compiler error; the log ends:"; tail -1 "$ST/logs/$flid.log" 2>/dev/null; }; } | sed 's/^/    /' | cut -c1-220
    fi
    echo "Lean (persvati): $(cut -c1-160 "$ST/lean-run" 2>/dev/null); projects $(awk -F'\t' '{c[$2]++} END {for (s in c) printf "%s %d, ", s, c[s]}' "$ST/lean.tsv" 2>/dev/null | sed 's/, $//')"
    if [ -f "$ST/lean-budget-counts.log" ]; then
      local bn bp bm
      read -r _ bn bm < <(tail -1 "$ST/lean-budget-counts.log"); bp=$(tail -2 "$ST/lean-budget-counts.log" | head -1 | awk '{print $2}')
      echo "Lean budget (2 GB, 60 s): $bn of $bm modules measured are over ($( [ "$bn" -lt "${bp:-$bn}" ] && echo "down from $bp" || { [ "$bn" -gt "${bp:-$bn}" ] && echo "up from $bp" || echo "unchanged"; } )); worst: $(head -3 "$ST/lean-budget.txt" | awk '{print $4 " (" $1 " MiB, " $3 ")"}' | sed 's#^.*/##' | tr '\n' ';' | sed 's/;$//; s/;/; /g')"
    fi
    # One row per registered gate: lane crate target filters status stale cycle ran-ever blocker
    local gid gl
    for gid in $(ls "$GS"); do
      [ -f "$GS/$gid/line" ] || continue
      gl=$(gget "$gid" line); grep -qxF "$gl" <<< "$lines" || continue
      printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$(cut -f1-3,5 <<< "$gl")" "$( [ -n "$(gget "$gid" heavy-pending)" ] && echo heavy-queued || gget "$gid" status)" "$(gget "$gid" stale)" "$(gget "$gid" cycle)" \
        "$( [ -f "$GS/$gid/peak" ] && echo 1 || echo 0)" "$(gget "$gid" note | grep -oE '^dependency [^ ]+|could not compile `[^`]+`' | head -1 | sed -E 's/^dependency //; s/could not compile `([^`]+)`/\1/')"
    done > "$ST/gates-now.tsv"
    awk -F'\t' -v cyc="${cyc:-none}" -v snap="${snap:-none}" -v secs="${csecs:-?}" '
      { N++; s=$5; if ($8 == 0) V++ }
      s == "blocked" { B++; by[$9 == "" ? "(older note)" : $9]++; next }
      s == "heavy-queued" { H++; next }
      $7 == cyc { R++; ran[s]++ }
      $6 == 1 { D++ }
      END {
        printf "Tests: batch %s on the working tree of %s (%s s): %d of %d registered gates have a result from it (", cyc, snap, secs, R+0, N
        sep=""; for (k in ran) { printf "%s%s %d", sep, k, ran[k]; sep=", " } ; printf ")"
        printf "; heavy runs queued %d", H+0; printf "; blocked %d", B+0; if (B) { printf " (behind"; for (k in by) printf " %s %d", k, by[k]; printf ")" }
        printf "; due to rerun %d; never run %d.\n", D+0, V+0
      }' "$ST/gates-now.tsv"
    # Not green: everything else first, then each gate whose last result is not green (blocked ones are
    # counted above; verdict-detail.txt lists every gate with its note).
    {
      for f in "$ST"/standalone/*.status; do [ -f "$f" ] && grep -q '^red' "$f" && echo "standalone: $(basename "$f" .status | tr _ /)"; done
      awk -F'\t' '$2 != "green" && $2 != "skipped" {print "lean: " $1 " " $2}' "$ST/lean.tsv" 2>/dev/null
      grep -E '^FAIL' "$ST/fastgate.txt" 2>/dev/null | sed 's/^/fast gate: /'
      grep -q '^red' "$ST/sbf.txt" 2>/dev/null && echo "sbf: $(cat "$ST/sbf.txt")"
      grep -q '^red' "$ST/web.txt" 2>/dev/null && echo "web wasm: $(cat "$ST/web.txt")"
      # Lanes parked by the root ($ST/parked.txt, one name per line; a lane "x-y" is parked with "x")
      # sort last and say so: their reds wait for them.
      awk -F'\t' 'NR == FNR { if ($1 != "") pk[$1] = 1; next }
        $5 != "" && $5 != "green" && $5 != "blocked" && $5 != "heavy-queued" {
          p = 0; for (k in pk) if ($1 == k || index($1, k "-") == 1) p = 1
          printf "%d%d\t%s: %s%s@%s %s %s %s%s\n", p, $6, $1, $5, ($6 == 1 ? "(due)" : ""), substr($7, 10, 4), $2, $3, $4, (p ? " (parked lane)" : "")
        }' "$ST/parked.txt" "$ST/gates-now.tsv" 2>/dev/null | sed 's/ - / /g; s/ - (parked/ (parked/; s/ -$//' | sort | cut -f2-   # current results first, due ones next, parked lanes last
    } > "$ST/reds.txt"
    if [ -s "$ST/reds.txt" ]; then
      echo "Not green ($(wc -l < "$ST/reds.txt" | tr -d ' '); gate lines read lane: status@HHMM crate target filters):"
      head -40 "$ST/reds.txt" | cut -c1-200 | sed 's/^/  /'
      [ "$(wc -l < "$ST/reds.txt")" -gt 40 ] && echo "  ... $(( $(wc -l < "$ST/reds.txt") - 40 )) more in $ST/reds.txt"
    fi
    echo "Uncommitted: $(wc -l < "$ST/uncommitted.tsv" | tr -d ' ') files. Every gate with its note: $ST/verdict-detail.txt; compile errors by owner: $ST/latest-errors.txt"
  } > "$ST/verdict.txt.$BASHPID"
  mv "$ST/verdict.txt.$BASHPID" "$ST/verdict.txt"
}

uncommitted_by_lane() {
  local now; now=$(date +%s)
  (cd "$REPO" && git status --porcelain --untracked-files=all 2>/dev/null) | cut -c4- | while read -r f; do
    [ -e "$REPO/$f" ] && m=$(stat -f %m "$REPO/$f") || m=$now
    printf '%s\t%s\t%s\n' "$(owner_of "$f")" "$f" "$m"
  done | sort > "$ST/uncommitted.tsv"
  awk -F'\t' -v now="$now" '{c[$1]++; if (!($1 in o) || $3 < o[$1]) o[$1]=$3} END {for (l in c) printf "  %-18s %4d files, oldest %d min\n", l, c[l], (now-o[l])/60}' "$ST/uncommitted.tsv" | sort
}

# Bus intake: `test <crate> [lib|--lib|--test X|test:X|--bin X|--example X|<tests/ file name>]
# <filters...> [-- <test args>] [VAR=value ...]` from any lane becomes a one-off gate.
next_requests() { # "from<TAB>text" for bus messages to integrator after our offset
  [ -f "$ST/bus-offset" ] || stat -f %z "$HOME/.dww-xbus/xbus.jsonl" > "$ST/bus-offset"
  node -e '
    const fs = require("fs"); const [bus, offFile] = process.argv.slice(1);
    let off = Number(fs.readFileSync(offFile, "utf8")) || 0;
    const size = fs.statSync(bus).size; if (size < off) off = 0;
    const buf = Buffer.alloc(size - off); const fd = fs.openSync(bus, "r");
    fs.readSync(fd, buf, 0, buf.length, off); fs.closeSync(fd);
    const end = buf.lastIndexOf(10); if (end < 0) process.exit(0);
    for (const line of buf.subarray(0, end).toString("utf8").split("\n")) {
      if (!line.trim()) continue; let e; try { e = JSON.parse(line); } catch { continue; }
      if ((e.type === "msg" || e.type === "ask") && e.to === "integrator" && e.from !== "integrator")
        console.log(e.from + "\t" + String(e.text).replace(/\s+/g, " ").trim());
    }
    fs.writeFileSync(offFile, String(off + end + 1));' "$HOME/.dww-xbus/xbus.jsonl" "$ST/bus-offset"
}
# Requests are parsed into words by a strict grammar; no part of a message's text ever reaches a
# shell unvalidated (13:00-18:00 on 2026-12-17 the free text after a request was pasted into the
# remote command and its parentheses and apostrophes broke it). Parsing stops at the first word the
# grammar does not take; what came before must be a whole request, and the rest is ignored and named
# in the reply.
#   test  <crate> [target] [filter...] [VAR=value...] [-- test-arg...] [--head] [--with <path>...]
#   bin   <crate> <target> [--head] [--with <path>...]
#   check <crate> [lib|tests|all] [--head] [--with <path>...]
#   The base is the batch's tree (the working tree, healed) unless --head; --with lays exactly those
#   files from the working tree over the base (--tree, the old default's name, is accepted and ignored).
#   crate: a workspace member; target: lib, tests, all, --test|--bin|--bench|--example NAME,
#   test:|bin:|bench:|example:NAME, or the name of a file in the crate's tests/ (NAME [A-Za-z0-9_-]+);
#   filter [A-Za-z0-9_:.-]+; VAR=value [A-Z][A-Z0-9_]*=[A-Za-z0-9_:./,+=-]*; test-arg --?[A-Za-z0-9_][A-Za-z0-9_=.:-]*;
#   path: repository-relative, [A-Za-z0-9_./+-]+, no "..", in the working tree or in HEAD.
# Sets R_CRATE R_TARGET R_FILTERS R_ENV R_ARGS R_HEAD R_WITH R_IGNORED; prints the refusal and returns 1.
parse_request() { # verb text
  local verb=$1 toks t i=0 n dir state=open name
  R_CRATE=""; R_TARGET=""; R_FILTERS=""; R_ENV=""; R_ARGS=""; R_HEAD=0; R_WITH=""; R_IGNORED=""
  read -ra toks <<< "$2"; n=${#toks[@]}
  t=${toks[0]:-}
  if ! [[ "$t" =~ ^[A-Za-z0-9_-]+$ ]] || ! grep -q "^$t	" "$ST/crates.tsv"; then echo "the crate '${t:0:60}' is not a workspace member"; return 1; fi
  R_CRATE=$t; dir=$(awk -F'\t' -v c="$t" '$1==c{print $2; exit}' "$ST/crates.tsv"); i=1
  while [ "$i" -lt "$n" ]; do
    t=${toks[$i]}
    case "$state:$t" in
      *:--tree) ;;
      *:--head) R_HEAD=1 ;;
      *:--with) state=with ;;
      with:*)
        if [[ "$t" =~ ^[A-Za-z0-9_./+-]+$ ]] && [[ "$t" != /* ]] && [[ "$t" != *..* ]]; then
          [ -e "$REPO/$t" ] || (cd "$REPO" && git cat-file -e "HEAD:$t" 2>/dev/null) || { echo "the path '$t' is neither in the working tree nor in HEAD"; return 1; }
          R_WITH="$R_WITH $t"
        else break; fi ;;
      args:*)
        if [[ "$t" =~ ^[A-Z][A-Z0-9_]*=[A-Za-z0-9_:./,+=-]*$ ]] && [ "$verb" = test ]; then R_ENV="$R_ENV $t"
        elif [[ "$t" =~ ^--?[A-Za-z0-9_][A-Za-z0-9_=.:-]*$ ]]; then R_ARGS="$R_ARGS $t"
        else break; fi ;;
      open:--) [ "$verb" = test ] || break; state=args ;;
      open:lib|open:--lib) [ -z "$R_TARGET" ] || break; R_TARGET=lib ;;
      open:tests|open:--tests) [ -z "$R_TARGET" ] || break; R_TARGET=tests ;;
      open:all|open:--all-targets) [ -z "$R_TARGET" ] || break; R_TARGET=all ;;
      open:--test|open:--bin|open:--bench|open:--example)
        [ -z "$R_TARGET" ] || break
        name=${toks[$((i + 1))]:-}
        [[ "$name" =~ ^[A-Za-z0-9_-]+$ ]] || { echo "'$t' needs a target name ([A-Za-z0-9_-]+), not '${name:0:60}'"; return 1; }
        R_TARGET=${t#--}:$name; i=$((i + 1)) ;;
      open:test:*|open:bin:*|open:bench:*|open:example:*)
        [ -z "$R_TARGET" ] || break
        [[ "${t#*:}" =~ ^[A-Za-z0-9_-]+$ ]] || { echo "the target '${t:0:60}' is not test:|bin:|bench:|example: and a name"; return 1; }
        R_TARGET=$t ;;
      *)
        if [ "$state" = open ] && [ "$verb" = test ] && [[ "$t" =~ ^[A-Z][A-Z0-9_]*=[A-Za-z0-9_:./,+=-]*$ ]]; then R_ENV="$R_ENV $t"
        elif [ "$state" = open ] && [ -z "$R_TARGET" ] && [ -z "$R_FILTERS" ] && [[ "$t" =~ ^[A-Za-z0-9_-]+$ ]] && [ -f "$dir/tests/$t.rs" ]; then R_TARGET=test:$t
        elif [ "$state" = open ] && [ "$verb" = test ] && [[ "$t" =~ ^[A-Za-z0-9_:.-]+$ ]]; then R_FILTERS="$R_FILTERS $t"
        else break; fi ;;
    esac
    i=$((i + 1))
  done
  [ "$i" -lt "$n" ] && R_IGNORED=$(printf '%s ' "${toks[@]:$i}" | cut -c1-80)
  R_FILTERS=${R_FILTERS# }; R_ENV=${R_ENV# }; R_ARGS=${R_ARGS# }; R_WITH=${R_WITH# }
  case "$verb" in
    test) [ -n "$R_TARGET" ] || [ -n "$R_FILTERS" ] || { echo "a test request needs a target or a filter${R_IGNORED:+ (stopped at '${R_IGNORED%% *}')}"; return 1; }
          [ "$R_TARGET" != tests ] || R_TARGET=all ;;
    bin)  case "$R_TARGET" in ""|all|tests) echo "a bin request needs one target: lib, a tests/ file, --bin, --bench or --example NAME${R_IGNORED:+ (stopped at '${R_IGNORED%% *}')}"; return 1 ;; esac ;;
    check) case "$R_TARGET" in ""|lib|tests|all) ;; *) echo "check takes lib, tests or all"; return 1 ;; esac ;;
  esac
  return 0
}

# Words of a space-separated column, each quoted for the one shell that runs a gate's command.
qwords() { local w out=""; for w in $1; do printf -v w '%q' "$w"; out="$out $w"; done; printf '%s' "${out# }"; }

# `check <crate> [lib|tests|all] [--head] [--with <path>...]`: on the tree req_tree makes when the
# check starts (the working tree of then, or HEAD with the named files over it), `cargo check` of
# the crate (lib by default, tests, or all targets) and of every workspace crate depending on it
# (their libs), on hbox in its own tree (wt-check) and target (target-check), one at a time; the
# reply, within a few minutes, names the tree's time.
check_request() { # from crate target withs head(0|1)
  local from=$1 crate=$2 sel withs id tdir deps out errs n c base
  case "$3" in tests) sel=--tests ;; all) sel=--all-targets ;; *) sel=--lib ;; esac
  read -ra withs <<< "$4"
  id=ck-$(date +%Y%m%d-%H%M%S); tdir=$ST/check-tree
  {
    req_tree "$tdir" "${5:-0}" "$4" \
      || { "${XBUS[@]}" send "$ME" "$from" "integrator: check $crate: preparing its tree failed on the Mac; tell the root." > /dev/null; return; }
    base=$REQ_DESC
    deps=$(node -e '
      const fs = require("fs"); const [mf, root] = process.argv.slice(1); const m = JSON.parse(fs.readFileSync(mf, "utf8"));
      const ws = new Set(m.workspace_members); const name = new Map(m.packages.map(p => [p.id, p.name]));
      const rev = new Map(); for (const n of m.resolve.nodes) for (const d of n.deps) { if (!rev.has(d.pkg)) rev.set(d.pkg, []); rev.get(d.pkg).push(n.id); }
      const start = m.packages.find(p => p.name === root && ws.has(p.id)); const seen = new Set(); const st = start ? [start.id] : [];
      while (st.length) { const x = st.pop(); for (const r of rev.get(x) || []) if (ws.has(r) && !seen.has(r)) { seen.add(r); st.push(r); } }
      console.log([...seen].map(i => "-p " + name.get(i)).join(" "));' "$ST/metadata.json" "$crate" 2>/dev/null)
    sync_to hbox "$(hroot hbox)/wt-check" "$tdir" > /dev/null || return 1
    c="cargo check --locked --message-format=short -p $crate $sel"   # crate and deps: validated member names
    [ -n "$deps" ] && c="$c && cargo check --locked --message-format=short --keep-going $deps --lib"
    JOB_DIR=$(hroot hbox)/wt-check JOB_SLOT=integ-checkreq JOB_JOBS=12 JOB_TARGET=$(hroot hbox)/target-check rjob hbox "$id" 16G 30m bash -c "$c"
  }
  errs=$(errors_of "$ST/logs/$id.log"); n=$(grep -cE '^[^ ]+:[0-9]+:[0-9]+: error' <<< "$errs")
  if [ "$RC" = 0 ]; then out="clean"; else out="RED, $n error(s) at file positions; first: $(grep -E '^[^ ]+:[0-9]+:[0-9]+: error' <<< "$errs" | head -3 | tr '\n' ' ' | cut -c1-600)$( [ "$n" = 0 ] && grep -m1 -E '^error' "$ST/logs/$id.log" | cut -c1-300)"; fi
  log "check from $from: $crate $sel with ${withs[*]-nothing} on $base: rc $RC"
  "${XBUS[@]}" send "$ME" "$from" "integrator: check $crate $sel (and $(wc -w <<< "$deps" | awk '{print $1/2}') dependent crates' libs) on $base: $out. log: $ST/logs/$id.log" > /dev/null
}

# One-off `test` and `bin` requests run in their own lane beside the test batch, oldest first, so
# none waits behind a batch: on the tree req_tree makes when the request starts (never older than
# the request), in hbox:wt-req with its own warm target (target-req), built and run (a heavy one at
# 32 GB, inline) and answered before the next. A result oneoff_done holds (a newer identical request
# came in while it ran) stays queued and runs again on a newer tree. A request queued before the
# previous batch started is dropped with a note instead (drop_stale_requests).
request_loop() {
  local line gid env head with rc
  while :; do
    line=$(head -1 "$ST/oneoff.tsv" 2>/dev/null)
    [ -n "$line" ] || { echo "request lane: idle since $(date '+%H:%M:%S')" > "$ST/request-progress.txt"; sleep 10; continue; }
    gid=$(gate_id "$line"); rc=rq-$(date +%Y%m%d-%H%M%S); env=$(cut -f7 <<< "$line")
    head=0; [[ "$env" == *INTEG_BASE=head* ]] && head=1
    with=$(grep -oE 'INTEG_WITH=[^ ]+' <<< "$env" | cut -d= -f2 | tr ',' ' ')
    gset "$gid" line "$line"; gset "$gid" oneoff 1; echo "$gid" > "$ST/run.$rc"
    progress "$rc" "preparing $(cut -f1-3 <<< "$line" | tr '\t' ' ')"
    if ! req_tree "$ST/req" "$head" "$with"; then log "request lane: preparing the tree of $gid failed; retrying in a minute"; sleep 60; continue; fi
    printf '%s\t%s\n' "$REQ_T" "$REQ_DESC" > "$ST/tree.$rc"
    if ! sync_to hbox "$(hroot hbox)/wt-req" "$ST/req" > /dev/null; then
      log "warning: request $gid sync failed; keeping it queued"; sleep 60; continue
    fi
    progress "$rc" "build"
    KNS=req TDIR=$(hroot hbox)/target-req BSLOT=integ-req BJOBS=8 WT=wt-req gate_builds "$rc"
    progress "$rc" "run"
    KNS=req REQ_INLINE=1 WT=wt-req gate_runs "$rc"
    # every request gets its one reply (a run that set no result says so); a held one runs again
    if grep -qxF "$line" "$ST/oneoff.tsv" && [ "$(gget "$gid" cycle)" != "$rc" ]; then
      gset "$gid" status "no result"; gset "$gid" cycle "$rc"; gset "$gid" log "$ST/serve.log"
    fi
    grep -qxF "$line" "$ST/oneoff.tsv" && oneoff_done "$gid"
    rm -f "$ST/run.$rc" "$ST/pb.$rc" "$ST/pr.$rc" "$ST/keys.$rc" "$ST/groups.$rc" "$ST/tree.$rc"
  done
}

# Requests queued before the previous batch started are dropped, each with a note to its sender.
drop_stale_requests() {
  local prev line gid t lane
  prev=$(tail -1 "$ST/cycles.log" 2>/dev/null | cut -d' ' -f1)
  [ -n "$prev" ] || return 0
  t=$(date -j -f %Y%m%d-%H%M%S "$prev" +%s 2>/dev/null) || return 0
  while IFS= read -r line; do
    gid=$(gate_id "$line")
    [ "$(stat -f %m "$ST/oneoff-time/$gid" 2>/dev/null || echo 0)" -lt "$t" ] || continue
    lane=${line%%	*}
    "${XBUS[@]}" send "$ME" "$lane" "integrator: dropped your request $(cut -f2-5 <<< "$line" | tr '\t' ' ' | sed 's/ - / /g'): it waited longer than two batches, so the tree it asked about is gone. Send it again if you still need it." > /dev/null
    grep -vxF "$line" "$ST/oneoff.tsv" > "$ST/oneoff.tsv.new"; mv "$ST/oneoff.tsv.new" "$ST/oneoff.tsv"; rm -f "$ST/oneoff-time/$gid"
    log "dropped a stale request from $lane"
  done < <(oneoff_lines)
}

# `check` requests: one queue (checks.tsv), one at a time, kept across restarts.
check_loop() {
  local line from crate target with head
  while :; do
    line=$(head -1 "$ST/checks.tsv" 2>/dev/null)
    [ -n "$line" ] || { sleep 5; continue; }
    IFS=$'\t' read -r from crate target with head <<< "$line"; [ "$with" = - ] && with=""
    if ! check_request "$from" "$crate" "$target" "$with" "$head"; then
      log "warning: check $crate failed; keeping it queued"; sleep 60; continue
    fi
    grep -vxF "$line" "$ST/checks.tsv" > "$ST/checks.tsv.new"; mv "$ST/checks.tsv.new" "$ST/checks.tsv"
  done
}

# The request's time is recorded before its line is queued, so no run can start before it.
queue_request() { # line
  mkdir -p "$ST/oneoff-time"; touch "$ST/oneoff-time/$(gate_id "$1")"
  printf '%s\n' "$1" >> "$ST/oneoff.tsv"
}

take_requests() {
  local from text verb why where target ign
  while IFS=$'\t' read -r from text; do
    [[ "$from" =~ ^[A-Za-z0-9_.-]+$ ]] || continue
    text=$(sed -E 's/^[a-z0-9-]+: +//' <<< "$text")
    verb=${text%% *}
    case "$verb" in test|bin|check) ;; *) continue ;; esac
    if ! why=$(parse_request "$verb" "${text#* }"); then
      "${XBUS[@]}" send "$ME" "$from" "integrator: not taken: $why. Forms: test <crate> [lib|<tests/ file>|--bin|--bench|--example NAME] <filter...> [VAR=value...] [-- test-arg...]; bin <crate> <target>; check <crate> [lib|tests|all]; each takes [--head] [--with <path>...]. Free text after the request is ignored." > /dev/null
      log "refused from $from: $verb: $why"; continue
    fi
    parse_request "$verb" "${text#* }" > /dev/null   # in this shell, for the R_ values
    ign=${R_IGNORED:+ (ignored from '${R_IGNORED%% *}' on)}
    where=$( [ "$R_HEAD" = 1 ] && echo "HEAD as it is when it starts" || echo "the working tree as it is when it starts")${R_WITH:+ with $R_WITH from your working tree}
    if [ "$verb" = check ]; then
      printf '%s\t%s\t%s\t%s\t%s\n' "$from" "$R_CRATE" "${R_TARGET:-lib}" "${R_WITH:--}" "$R_HEAD" >> "$ST/checks.tsv"   # "-": read collapses empty tab fields
      "${XBUS[@]}" send "$ME" "$from" "integrator: checking $R_CRATE ${R_TARGET:-lib} on $where$ign ($(grep -c . "$ST/checks.tsv") in the check queue). Reply in a few minutes each." > /dev/null
      continue
    fi
    # --head or --with: req_tree in the request lane reads them (INTEG_BASE, INTEG_WITH)
    if [ "$R_HEAD" = 1 ] || [ -n "$R_WITH" ]; then
      R_ENV="$R_ENV INTEG_BASE=$( [ "$R_HEAD" = 1 ] && echo head || echo heal )${R_WITH:+ INTEG_WITH=$(tr ' ' ',' <<< "$R_WITH")}"
    fi
    R_ENV=${R_ENV# }
    target=${R_TARGET:-all}
    if [ "$verb" = bin ]; then
      queue_request "$(printf '%s\t%s\t%s\t-\t-\tbin\t%s\t-' "$from" "$R_CRATE" "$target" "${R_ENV:--}")"
      "${XBUS[@]}" send "$ME" "$from" "integrator: queued in the request lane (built, not run; $(grep -c . "$ST/oneoff.tsv") queued), from $where: $R_CRATE $target$ign. One reply with the binary's path on hbox and on persvati. Progress: $ST/progress.txt" > /dev/null
      log "bin request from $from: $R_CRATE $target"; continue
    fi
    # a request identical to a registered gate runs here too: the gate's last result is older than the question
    queue_request "$(printf '%s\t%s\t%s\t-\t%s\t%s\t%s\t%s' "$from" "$R_CRATE" "$target" "${R_FILTERS:--}" "$( [[ "$R_ARGS" == *ignored* ]] && echo heavy || echo light )" "${R_ENV:--}" "${R_ARGS:--}")"
    "${XBUS[@]}" send "$ME" "$from" "integrator: queued in the request lane ($(grep -c . "$ST/oneoff.tsv") queued, beside the test batch), on $where: $R_CRATE $target $R_FILTERS${R_ENV:+ $R_ENV}${R_ARGS:+ -- $R_ARGS}$ign. One reply with the result and log path. Progress: $ST/progress.txt" > /dev/null
    log "one-off from $from: $R_CRATE $target $R_FILTERS"
  done < <(next_requests)
}

serve() {
  log "serve started"
  [ -f "$ST/owners.tsv" ] || cp "$REPO/scripts/integrator-owners.tsv" "$ST/owners.tsv"
  crate_map
  touch "$ST/serve-started"
  rmdir "$ST/snap.lock" 2>/dev/null
  fast_loop >> "$ST/serve.out" 2>&1 &
  converge >> "$ST/serve.out" 2>&1 &
  big >> "$ST/serve.out" 2>&1 &
  request_loop >> "$ST/serve.out" 2>&1 &
  check_loop >> "$ST/serve.out" 2>&1 &
  lean_loop >> "$ST/serve.out" 2>&1 &
  [ -s "$ST/bus-offset" ] || stat -f %z "$HOME/.dww-xbus/xbus.jsonl" > "$ST/bus-offset"   # a restart keeps requests sent meanwhile
  while :; do
    stall_watch
    take_requests
    [ "$(find "$ST/crates.tsv" -mmin +30 2>/dev/null)" ] && crate_map
    sleep 10
  done
}

# The request grammar, the quoting boundaries on hostile text, and the rule that an answer never
# predates its question; run before every restart.
selftest() ( # a subshell: it points ST at a scratch directory
  fails=0
  ST=$(mktemp -d); cp "$HOME/.dww-xbus/integrator/crates.tsv" "$ST/"
  t() { # verb text expected("ok:<crate>|<target>|<filters>|<env>|<args>|<tree>|<with>|<ignored first word>" or "refused")
    if parse_request "$1" "$2" > /dev/null; then got="ok:$R_CRATE|$R_TARGET|$R_FILTERS|$R_ENV|$R_ARGS|$R_HEAD|$R_WITH|${R_IGNORED%% *}"; else got=refused; fi
    if [ "$got" != "$3" ]; then echo "selftest FAIL: $1 $2"; echo "  got  $got"; echo "  want $3"; fails=$((fails + 1)); fi
  }
  t test "dsig-slab lib mem_table::tests:: (memtable: it's \`rm -rf\`; echo (x)" "ok:dsig-slab|lib|mem_table::tests::|||0||(memtable:"
  t test "dsig-slab --test slab_floor_bench bench_x -- --ignored --nocapture DSIG_THREADS=1 (costmodel's run; \$(id))" "ok:dsig-slab|test:slab_floor_bench|bench_x|DSIG_THREADS=1|--ignored --nocapture|0||(costmodel's"
  t test "dsig-slab \$(touch /tmp/x)" refused
  t test "dsig-slab; rm -rf ~" refused
  t test "nosuch lib x" refused
  t test "dsig-slab --bench a;b" refused
  t test "dsig-slab lib x --tree" "ok:dsig-slab|lib|x|||0||"
  t test "dsig-slab lib x --head --with dsig-v2/crates/dsig-slab/Cargo.toml (mine)" "ok:dsig-slab|lib|x|||1|dsig-v2/crates/dsig-slab/Cargo.toml|(mine)"
  t bin "dsig-slab lib --with dsig-v2/crates/dsig-slab/Cargo.toml" "ok:dsig-slab|lib||||0|dsig-v2/crates/dsig-slab/Cargo.toml|"
  t bin "dsig-slab --bench slab_floor please (now)" "ok:dsig-slab|bench:slab_floor||||0||please"
  t bin "dsig-slab" refused
  t check "dsig-slab lib --with dsig-v2/crates/dsig-slab/Cargo.toml (it's mine; \`x\`)" "ok:dsig-slab|lib||||0|dsig-v2/crates/dsig-slab/Cargo.toml|(it's"
  t check "dsig-slab --with ../../etc/passwd" "ok:dsig-slab|||||0||../../etc/passwd"
  t check "dsig-slab --with dsig-v2/no/such/file.rs" refused
  for x in "a'b" 'c(d)' 'e;f' 'g`h`' 'i$(j)' 'k"l' 'm n'; do
    out=$(bash -c "printf '%s|' $(qwords "$x")")
    want=$(printf '%s|' $x)
    [ "$out" = "$want" ] || { echo "selftest FAIL: qwords '$x' -> '$out'"; fails=$((fails + 1)); }
    out=$(printf '%s\0' printf '%s' "$x" | { mapfile -d "" -t A; "${A[@]}"; })
    [ "$out" = "$x" ] || { echo "selftest FAIL: argv '$x' -> '$out'"; fails=$((fails + 1)); }
  done
  # Job files: nothing after swarm-build that systemd-run would expand, and the body runs a hostile
  # argument vector exactly (here with the Mac's bash 3 lacking mapfile -d, under a bash 5 if present).
  out=$(JOB_SLOT=integ-x job_sh persvati st-1 1G | tail -1)
  [[ "${out#*swarm-build}" != *'$'* ]] || { echo "selftest FAIL: a \$ after swarm-build: $out"; fails=$((fails + 1)); }
  local B; for B in /opt/homebrew/bin/bash /usr/local/bin/bash; do [ -x "$B" ] && break; done
  if [ -x "$B" ]; then
    printf '%s\0' printf '[%s]' "it's" '(x);`y`$(z)' > "$ST/st-1.argv"
    job_run "$ST" st-1 > "$ST/st-1.run"
    out=$("$B" "$ST/st-1.run" 2>&1)
    [ "$out" = "[it's][(x);\`y\`\$(z)]" ] || { echo "selftest FAIL: job body ran '$out'"; fails=$((fails + 1)); }
  fi
  # An answer never predates its question. A request identical to a registered gate with a result is
  # queued, not answered from that result; a result whose tree predates the request is held; one
  # whose tree was taken after it is sent and names that tree's time; req_tree takes the tree now.
  GS=$ST/gates; GATES=$ST/gates.tsv; mkdir -p "$GS"; : > "$ST/sent"
  st_send() { printf '%s\t%s\n' "$3" "$4" >> "$ST/sent"; }; XBUS=(st_send)
  next_requests() { printf 'asker\ttest dsig-slab lib mem_table::tests::\n'; }
  local reg rq rgid qgid rt w h
  reg=$(printf 'owner\tdsig-slab\tlib\t-\tmem_table::tests::\tlight\t-\t-'); printf '%s\n' "$reg" > "$GATES"
  rgid=$(gate_id "$reg"); gset "$rgid" line "$reg"; gset "$rgid" status green; gset "$rgid" cycle c-old; gset "$rgid" stale 0
  take_requests
  rq=$(printf 'asker\tdsig-slab\tlib\t-\tmem_table::tests::\tlight\t-\t-'); qgid=$(gate_id "$rq")
  grep -qxF "$rq" "$ST/oneoff.tsv" && [ -e "$ST/oneoff-time/$qgid" ] && grep -q $'^asker\tintegrator: queued in the request lane' "$ST/sent" && ! grep -q green "$ST/sent" \
    || { echo "selftest FAIL: a request identical to a registered gate was not queued: $(cat "$ST/sent")"; fails=$((fails + 1)); }
  next_requests() { printf 'asker\tcheck dsig-slab lib --head\n'; }; take_requests
  IFS=$'\t' read -r _ _ _ w h < "$ST/checks.tsv"
  [ "$w" = - ] && [ "$h" = 1 ] || { echo "selftest FAIL: a check request without --with lost its --head: $(cat "$ST/checks.tsv")"; fails=$((fails + 1)); }
  rt=$(stat -f %m "$ST/oneoff-time/$qgid")
  gset "$qgid" line "$rq"; gset "$qgid" oneoff 1; gset "$qgid" status green; gset "$qgid" cycle c-old
  printf '%s\tthe working tree of 13:12:16\n' "$((rt - 60))" > "$ST/tree.c-old"; : > "$ST/sent"
  if oneoff_done "$qgid" || [ -s "$ST/sent" ] || ! grep -qxF "$rq" "$ST/oneoff.tsv"; then
    echo "selftest FAIL: a result from a tree older than the request was sent: $(cat "$ST/sent")"; fails=$((fails + 1))
  fi
  printf '%s\tthe working tree of %s\n' "$rt" "$(date -r "$rt" '+%H:%M:%S')" > "$ST/tree.c-new"; gset "$qgid" cycle c-new
  if ! oneoff_done "$qgid" || ! grep -q "on the working tree of $(date -r "$rt" '+%H:%M:%S') (you asked at $(date -r "$rt" '+%H:%M:%S'))" "$ST/sent" || grep -qxF "$rq" "$ST/oneoff.tsv"; then
    echo "selftest FAIL: a result from a tree taken after the request was not sent with its tree's time: $(cat "$ST/sent")"; fails=$((fails + 1))
  fi
  mkdir -p "$ST/repo/sub" "$ST/healed/sub"; echo old > "$ST/repo/f.txt"; echo healed > "$ST/healed/sub/x.rs"
  printf 'c\tsub/x.rs\tHEAD\terror\n' > "$ST/healed.txt"
  rt=$(date +%s); echo new > "$ST/repo/f.txt"; echo broken > "$ST/repo/sub/x.rs"; echo mine > "$ST/repo/mine.rs"
  REPO=$ST/repo req_tree "$ST/t1" 0 ""
  [ "$(cat "$ST/t1/f.txt")" = new ] && [ "$(cat "$ST/t1/sub/x.rs")" = broken ] && [ "$REQ_T" -ge "$rt" ] && [[ "$REQ_DESC" == "the working tree of "??:??:?? ]] \
    || { echo "selftest FAIL: req_tree without --with: $REQ_T $REQ_DESC"; fails=$((fails + 1)); }
  REPO=$ST/repo req_tree "$ST/t2" 0 "mine.rs"
  [ "$(cat "$ST/t2/f.txt")" = new ] && [ "$(cat "$ST/t2/sub/x.rs")" = healed ] && [ "$(cat "$ST/t2/mine.rs")" = mine ] && [[ "$REQ_DESC" == *"substitutions"*"sub/x.rs from HEAD"*"mine.rs from your working tree" ]] \
    || { echo "selftest FAIL: req_tree with --with: $REQ_DESC"; fails=$((fails + 1)); }
  # Inject a disconnect after each of the first two files. A retry only
  # reports its remaining files, so all three must reach the selector.
  (
    sleep() { echo "$1" >> "$ST/delays"; }
    rsync() {
      [[ $1 == -e && $2 == *ServerAliveInterval=15*ServerAliveCountMax=3* ]] || return 2
      echo x >> "$ST/tries"
      local n; n=$(grep -c x "$ST/tries")
      echo ">f+++++++++ file$n.lean"
      [ "$n" = 3 ] || return 255
    }
    sync_to hbox scratch > "$ST/paths" &&
      [ "$(cat "$ST/paths")" = $'file1.lean\nfile2.lean\nfile3.lean' ] &&
      [ "$(cat "$ST/delays")" = $'1\n2' ] || exit 1
    : > "$ST/tries"
    rsync() { echo x >> "$ST/tries"; return 23; }
    if sync_to hbox scratch; then exit 1; else [ "$?" = 23 ] || exit 1; fi
    [ "$(grep -c x "$ST/tries")" = 1 ] || exit 1

    hssh() {
      if [ ! -f "$ST/read-once" ]; then touch "$ST/read-once"; echo partial; return 255; fi
      echo complete
    }
    retry_transfer result fetch_file persvati sample "$ST/fetched" &&
      [ "$(cat "$ST/fetched")" = complete ] || exit 1

    # An interrupted attempt for the same snapshot must not go idle or
    # launch a check on a half-synced tree. Stop at the next cycle's copy.
    echo 20261201-010203 > "$ST/snap.id"; cp "$ST/snap.id" "$ST/slow-snap"
    echo 'old 42 20261201-010202' > "$ST/slow-batch.info"; touch "$ST/cycle-done"
    : > "$ST/tries"
    drop_stale_requests() { :; }; progress() { :; }
    ws_check() { exit 1; }
    rsync() {
      if [ "$1" = -a ]; then
        if [ -f "$ST/again" ]; then exit 0; fi
        touch "$ST/again"; return 0
      fi
      echo x >> "$ST/tries"; echo '>f+++++++++ pending.rs'; return 255
    }
    sleep() {
      case $1 in
        1|2) return ;;
        20) [ "$(grep -c x "$ST/tries")" = 3 ] && grep -qx pending.rs "$ST/changed.pending" &&
            grep -q 'batch .*failed preparing' "$ST/serve.log" && return ;;
      esac
      exit 1
    }
    converge
  ) || { echo "selftest FAIL: remote sync recovery"; fails=$((fails + 1)); }
  rm -rf "$ST"
  [ "$fails" = 0 ] && echo "selftest: ok" || { echo "selftest: $fails failure(s)"; exit 1; }
)

case "${1:-}" in
  serve) serve ;;
  selftest) selftest ;;
  web) web_build && cat "$ST/web.txt" ;;     # build the web app's wasm now and copy it back
  start)
    selftest > /dev/null || { selftest; echo "not started: the request self-test fails"; exit 1; }
    if kill -0 "$(cat "$ST/serve.pid" 2>/dev/null)" 2>/dev/null; then echo "already running"; exit 0; fi
    set -m
    # Bound individual jobs, not the service. A service timeout also kills
    # in-flight rsync children, leaving exit 255 as the last log entry.
    nohup bash "$0" serve >> "$ST/serve.out" 2>&1 < /dev/null &
    echo $! > "$ST/serve.pid"
    echo "started, pid $(cat "$ST/serve.pid")" ;;
  status)
    echo "service pid $(cat "$ST/serve.pid" 2>/dev/null) $(kill -0 "$(cat "$ST/serve.pid" 2>/dev/null)" 2>/dev/null && echo running || echo stopped)"
    cat "$ST/fast-progress.txt" "$ST/progress.txt" 2>/dev/null; cat "$ST/verdict.txt" 2>/dev/null ;;
  stop) # the service, then its unfinished jobs on both boxes (each PID file names timeout's group)
    kill -- -"$(cat "$ST/serve.pid")"
    # a heavy run cut off here goes back in the heavy queue (big took it off when it started)
    for j in $(hssh hbox "cd $(hroot hbox)/logs/rust 2>/dev/null && for f in gh-*.pid; do i=\${f%.pid}; [ -f \$i.rc ] || echo \$i; done" < /dev/null 2>/dev/null); do
      g=${j##*-}; c=${j#gh-}; c=${c%-*}; [ -d "$GS/$g" ] && echo "$c" > "$GS/$g/heavy-pending"
    done
    for h in hbox persvati; do
      hssh "$h" "cd $(hroot "$h")/logs/rust 2>/dev/null || exit 0; for f in *.pid; do i=\${f%.pid}; [ -f \$i.rc ] && continue; p=\$(cat \$f); [ -n \"\$(ps -o pid= -p \$p 2>/dev/null)\" ] || continue; echo \"$h: stopping \$i (\$p): \$(ps -o args= -p \$p | cut -c1-80)\"; kill -- -\$p; done" < /dev/null
    done ;;
  *) sed -n '2,24p' "$0"; exit 2 ;;
esac

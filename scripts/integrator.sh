#!/usr/bin/env bash
# The integrator: the one place where cargo runs for every lane, on hbox, against the Mac's
# working tree including uncommitted edits.
#
#   scripts/integrator.sh start        start the service loop detached (PID file, 12 h limit)
#   scripts/integrator.sh status       last loop verdict, queue and running job
#   scripts/integrator.sh stop         stop the service by its PID file
#
# Lanes ask on the bus (node ~/.dww-xbus/xbus.mjs send <you> integrator "<request>"):
#   check <crate>                          cargo check --all-targets for one crate
#   test <crate> <lib|test target> [filter ...] [-- test args]
#                                          cargo test, one target, filtered
#   run [-p <crate>] <example> [args ...]  cargo run --example (test profile: opt-level 3)
#   cargo <check|test|run|build|bench|tree|metadata> ...
#                                          a cargo command as written (no shell syntax)
#   drop <job id>...                       withdraw your own queued jobs
#   lean <project dir> [lake build] <targets...>
#                                          lake build in that Lean project (the tree's .lake
#                                          on hbox stays warm between requests)
# and wait with `node ~/.dww-xbus/xbus.mjs wait <you> --for-build`. The answer comes as a bus
# message to the requester and as a published build (repo = the requester), naming the log:
# on the Mac in ~/.dww-xbus/integrator/logs/<id>.log, on hbox in
# /home/hbox/lanes/dww-integ/logs/rust/<id>.log.
#
# Between requests the loop syncs the working tree (checksums; sources, manifests, the lock
# file and emitted artifacts, never build outputs) to hbox:/home/hbox/lanes/dww-integ/wt and,
# when something changed, runs `cargo check --locked --workspace --all-targets --keep-going`
# there. Its error list, grouped by owner, is ~/.dww-xbus/integrator/latest-errors.txt; a change
# of verdict is published to the bus, and each owner with a new red gets its errors directly.
# Owners by path prefix: ~/.dww-xbus/integrator/owners.tsv (prefix, tab, bus name).
#
# Everything on hbox runs under swarm-build with a memory cap, one job at a time, detached with a
# PID file and a time limit, so a dropped connection does not lose it.

set -uo pipefail
REPO=$(cd "$(dirname "$0")/.." && pwd)
ST=$HOME/.dww-xbus/integrator
BUSFILE=$HOME/.dww-xbus/xbus.jsonl
XBUS=(node "$HOME/.dww-xbus/xbus.mjs")
ME=integrator
H=/home/hbox/lanes/dww-integ
W=$H/wt
T=$H/target
TT=$H/target-test
WL=$H/wt-lean
L=$H/logs/rust
SSH=(ssh -o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 hbox)
LOOP_EVERY=${INTEGRATOR_LOOP_S:-180}
EXCLUDES=(--exclude .git/ --exclude target/ --exclude .lake/ --exclude node_modules/ --exclude .venv/
  --exclude __pycache__/ --exclude build/ --exclude /output/ --exclude /tmp/ --exclude /work/
  --exclude '*.gguf' --exclude '*.safetensors' --exclude .DS_Store)
mkdir -p "$ST/logs"

log() { printf '%s %s\n' "$(date '+%H:%M:%S')" "$*" >> "$ST/serve.log"; }

# Sync the working tree; print how many entries changed.
sync_tree() { # [destination tree on hbox, default $W]
  local n dest=${1:-$W} lock=$ST/sync.lock${1:+.lean}
  until mkdir "$lock" 2>/dev/null; do
    [ $(( $(date +%s) - $(stat -f %m "$lock" 2>/dev/null || date +%s) )) -gt 300 ] && rmdir "$lock"
    sleep 1
  done
  "${SSH[@]}" "mkdir -p $dest $T $TT $L" || { rmdir "$lock"; return 1; }
  n=$(rsync -rlc --no-times --delete --itemize-changes "${EXCLUDES[@]}" \
    -e "ssh -o ConnectTimeout=10 -o ServerAliveInterval=15" "$REPO/" "hbox:$dest/" 2>> "$ST/serve.log" \
    | grep -c '^[<>ch*]')
  [ "$dest" = "$W" ] && touch "$ST/last-sync"
  rmdir "$lock"
  echo "${n:-0}"
}

# hbox's nvme root holds every hot target. Below DISK_MIN_G free, no job starts: each worker
# waits here, and the root hears once per stretch (disk pressure is the owner's call, never ours).
DISK_MIN_G=${INTEGRATOR_DISK_MIN_G:-30}
disk_wait() {
  local free
  while :; do
    free=$("${SSH[@]}" "df -B1G --output=avail / | tail -1" < /dev/null 2>/dev/null | tr -d ' ')
    [ -n "$free" ] && [ "$free" -ge "$DISK_MIN_G" ] && { rm -f "$ST/disk-low"; return 0; }
    [ -z "$free" ] && { sleep 30; continue; }
    if mkdir "$ST/disk-low" 2>/dev/null; then
      log "disk: hbox / has $free GB free (< $DISK_MIN_G); jobs wait"
      "${XBUS[@]}" send "$ME" fable "integrator paused: hbox nvme / has $free GB free (under $DISK_MIN_G GB). No hbox job starts until it is back above; I delete nothing. Sizes: ssh hbox du -s /home/hbox/lanes/dww-integ/*" > /dev/null
      "$REPO/scripts/board" post integrator all "integrator paused: hbox disk has $free GB free. Requests and gates wait on disk and run after." > /dev/null 2>&1
    fi
    sleep 60
  done
}

# Run a command on hbox detached; wait for it; copy its log back. Sets RC and PEAK (MiB).
# hbox_job <id> <memcap> <time limit> <command words...>
hbox_job() {
  local id=$1 cap=$2 tl=$3; shift 3
  local cmd q
  disk_wait
  printf -v q '%q ' "$@"
  cmd="cd $W
export CARGO_TARGET_DIR=${JOB_TARGET:-$T} CARGO_TERM_COLOR=never
SWARM_MEM_MAX=$cap swarm-build bash -c 'cg=/sys/fs/cgroup\$(cut -d: -f3 /proc/self/cgroup); $q; rc=\$?; cat \$cg/memory.peak > $L/$id.peak 2>/dev/null; grep oom_kill \$cg/memory.events > $L/$id.oom 2>/dev/null; exit \$rc'"
  printf '%s\n' "$cmd" | "${SSH[@]}" "cat > $L/$id.sh" || { RC=255; PEAK=0; return; }
  # The PID file holds timeout's PID, which leads the job's process group: kill -- -<pid> stops it.
  "${SSH[@]}" "cd $L && nohup setsid bash -c 'timeout $tl bash $id.sh > $id.log 2>&1 < /dev/null & echo \$! > $id.pid; wait \$!; echo \$? > $id.rc' > /dev/null 2>&1 < /dev/null &" < /dev/null \
    || { RC=255; PEAK=0; return; }
  while ! "${SSH[@]}" "test -f $L/$id.rc" < /dev/null 2>/dev/null; do sleep 4; done
  RC=$("${SSH[@]}" "cat $L/$id.rc" < /dev/null)
  PEAK=$(( $("${SSH[@]}" "cat $L/$id.peak 2>/dev/null || echo 0" < /dev/null) / 1048576 ))
  scp -q "hbox:$L/$id.log" "$ST/logs/$id.log" < /dev/null 2>/dev/null
  scp -q "hbox:$L/$id.oom" "$ST/logs/$id.log.oom" < /dev/null 2>/dev/null
}

# Errors from a --message-format=short cargo log: "path:line:col: error...", plus the summary
# lines cargo prints for a crate that failed.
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
  local id rcs n
  id=loop-$(date +%Y%m%d-%H%M%S)
  log "loop $id"
  JOB_TARGET=$T hbox_job "$id" 16G 1h cargo check --locked --workspace --all-targets --keep-going --message-format=short
  errors_of "$ST/logs/$id.log" > "$ST/loop-errors.raw"
  {
    echo "workspace check $id: $( [ "$RC" = 0 ] && echo green || echo "red (rc $RC)" ), peak ${PEAK} MiB"
    echo "log: $ST/logs/$id.log (hbox $L/$id.log)"
    local o
    for o in $(grep -E '^[^ ]+:[0-9]+:' "$ST/loop-errors.raw" | cut -d: -f1 | sort -u | while read -r f; do owner_of "$f"; done | sort -u); do
      echo "== $o"
      grep -E '^[^ ]+:[0-9]+:' "$ST/loop-errors.raw" | while IFS= read -r line; do
        [ "$(owner_of "${line%%:*}")" = "$o" ] && echo "$line"
      done
    done
    grep -E '^error: could not compile' "$ST/loop-errors.raw"
  } > "$ST/latest-errors.txt.new"
  mv "$ST/latest-errors.txt.new" "$ST/latest-errors.txt"
  # Tell each owner whose error set changed; publish when the verdict changes.
  for o in $(sed -n 's/^== //p' "$ST/latest-errors.txt"); do
    sed -n "/^== $o\$/,/^== /p" "$ST/latest-errors.txt" | grep -v '^== ' > "$ST/owner-$o.now"
    if ! cmp -s "$ST/owner-$o.now" "$ST/owner-$o.sent" 2>/dev/null; then
      n=$(wc -l < "$ST/owner-$o.now" | tr -d ' ')
      if [ "$o" = unowned ]; then
        "$REPO/scripts/board" post integrator all "workspace check $id: $n error(s) in files with no owner on record (scripts/integrator-owners.tsv). List: $ST/latest-errors.txt" > /dev/null 2>&1
      else
        "${XBUS[@]}" send "$ME" "$o" "workspace check $id: $n error(s) in your paths (Mac working tree as of the sync). $(head -c 1500 "$ST/owner-$o.now" | tr '\n' ' ')  Full list: $ST/latest-errors.txt" > /dev/null
      fi
      cp "$ST/owner-$o.now" "$ST/owner-$o.sent"
    fi
  done
  for f in "$ST"/owner-*.sent; do  # owners now clean
    [ -e "$f" ] || continue
    o=${f##*/owner-}; o=${o%.sent}
    grep -qx "== $o" "$ST/latest-errors.txt" || { rm -f "$f"; [ "$o" != unowned ] && "${XBUS[@]}" send "$ME" "$o" "workspace check $id: your paths are clean again" > /dev/null; }
  done
  rcs=$( [ "$RC" = 0 ] && echo ok || echo fail )
  if [ "$rcs" != "$(cat "$ST/last-status" 2>/dev/null)" ] || ! cmp -s "$ST/loop-errors.raw" "$ST/loop-errors.published" 2>/dev/null; then
    "${XBUS[@]}" publish-build --status "$rcs" --repo workspace --file "$ST/latest-errors.txt" > /dev/null
    cp "$ST/loop-errors.raw" "$ST/loop-errors.published"
    echo "$rcs" > "$ST/last-status"
  fi
  date +%s > "$ST/last-loop"; echo "$id" > "$ST/last-loop-id"
}

# Crate name -> directory, from every Cargo.toml in the Mac tree (for `test <crate> <target>`).
crate_map() {
  find "$REPO" \( -name target -o -name .lake -o -name node_modules -o -name .git -o -name output -o -name tmp \) -prune \
    -o -name Cargo.toml -print 2>/dev/null | while read -r m; do
    n=$(awk '/^\[package\]/{p=1;next} /^\[/{p=0} p && /^name *=/{gsub(/.*= *"|".*/,""); print; exit}' "$m")
    [ -n "$n" ] && printf '%s\t%s\n' "$n" "${m%/Cargo.toml}"
  done > "$ST/crates.tsv"
}

# Parse one bus request into jobs, one per line: "<kind>\t<command words>", kind check|heavy.
# A request it cannot read prints "MANUAL". The parser is in node (as xbus is).
parse_request() {
  node -e '
    const fs = require("fs");
    const crates = new Map(fs.readFileSync(process.argv[2], "utf8").split("\n").filter(Boolean).map(l => l.split("\t")));
    let text = process.argv[1].replace(/^\s*[a-z][a-z0-9-]*:\s+(?=(?:check|test|run|lean|lake|cargo)\b)/, "");
    const out = [];
    const repo = process.argv[3];
    const standalone = c => { const d = crates.get(c); if (!d) return null;
      try { return /^\[workspace\]/m.test(fs.readFileSync(d + "/Cargo.toml", "utf8")) ? d.slice(repo.length + 1) + "/Cargo.toml" : null; } catch { return null; } };
    const ENV = /^(?:[A-Z0-9_]*_THREADS|RUST_LOG|RUST_BACKTRACE|RUST_MIN_STACK|DSIG_[A-Z0-9_]+|PANZK_[A-Z0-9_]+)=[^\s]+$/;
    const SAFE = /^[A-Za-z0-9_.,:=\/+@%-]+$/;
    const TESTARGS = new Set(["--nocapture", "--ignored", "--include-ignored", "--exact", "--show-output"]);
    const TARGETFLAGS = new Set(["--test", "--example", "--bin", "--bench"]);
    // Lean: "lean <project dir> [lake build] <targets...>" builds those targets in the project.
    const lm = text.match(/^\s*(?:lean|lake)\s+([A-Za-z0-9_\/.-]+?)\/?:?\s+(?:lake\s+build\s+)?([^()]*)/);
    if (lm && fs.existsSync(process.argv[3] + "/" + lm[1] + "/lean-toolchain")) {
      const t = lm[2].trim().split(/\s+/).filter(x => /^[A-Za-z0-9_.«»-]+$/.test(x) && x !== "build" && x !== "lake");
      console.log("lean\t" + ["lake-build", lm[1], ...t].join(" "));
      process.exit(0);
    }
    // An embedded explicit cargo command wins.
    let m = text.match(/\bcargo (check|test|run|build|bench|tree)\b[^;()]*/);
    if (m && /^\s*(check|test|run)\b/.test(text) && !/ (-p|--manifest-path) /.test(m[0])) m = null;
    let segs;
    if (m) segs = [m[0].replace(/\s\.(\s.*)?$/, "")];
    else segs = text.replace(/\(\d\)/g, ";").replace(/\([^)]*\)/g, " ")
      .split(/;|\bthen\b|\bThen\b:?|\b(?:and|also)\b(?=\s+(?:test|check|run)\b)/);
    for (let seg of segs) {
      seg = seg.replace(/["\u2018\u2019\u201c\u201d\x27`]/g, " ").trim();
      let w = seg.split(/\s+/).filter(Boolean);
      const cut = w.findIndex(t => /\.$/.test(t));
      if (cut >= 0) w = w.slice(0, cut + 1);
      w = w.map(t => t.replace(/[.,]+$/, "")).filter(Boolean);
      if (w[0] === "cargo") w.shift();
      const verb = w.shift();
      if (!["check", "test", "run", "build"].includes(verb)) continue;
      const env = w.filter(t => ENV.test(t)); w = w.filter(t => !ENV.test(t) && t !== "with" && t !== "and" && t !== "please");
      const bad = w.findIndex(t => !SAFE.test(t)); if (bad >= 0) w = w.slice(0, bad);   // prose follows
      const pre = env.length ? ["env", ...env] : [];
      if (verb === "build") {
        if (!w.every(t => SAFE.test(t))) { out.push("MANUAL"); continue; }
        out.push("heavy\t" + [...pre, "cargo", "build", ...w.filter(t => t !== "--locked"), "--locked"].join(" "));
        continue;
      }
      if (verb === "check") {
        const ps = [], flags = [];
        for (let i = 0; i < w.length; i++) {
          const t = w[i];
          if (t === "-p") { ps.push(w[++i]); continue; }
          if (t === "--locked" || t === "--keep-going") continue;
          if (t === "--") break;
          if (t.startsWith("-")) { flags.push(t); if (["--features", "--test", "--bin", "--example", "--target", "--manifest-path"].includes(t)) flags.push(w[++i]); continue; }
          if (crates.has(t)) ps.push(t); else { if (!ps.length) out.push("MANUAL"); break; }   // prose follows
        }
        if (!ps.length && !flags.includes("--manifest-path")) continue;
        if (!flags.some(f => /^--(lib|bins?|tests?|examples?|benches|all-targets)$/.test(f))) flags.push("--all-targets");
        const own = ps.filter(standalone), ws = ps.filter(p => !standalone(p));
        if (ws.length || flags.includes("--manifest-path"))
          out.push("check\t" + [...pre, "cargo", verb, "--locked", ...ws.flatMap(p => ["-p", p]), ...flags, "--keep-going", "--message-format=short"].join(" "));
        for (const p of own)
          out.push("check\t" + [...pre, "cargo", verb, "--locked", "--manifest-path", standalone(p), ...flags, "--keep-going", "--message-format=short"].join(" "));
      } else if (verb === "test") {
        let crate = null, manifest = null, sel = [], filters = [], targs = [], flags = [], after = false;
        for (let i = 0; i < w.length; i++) {
          const t = w[i];
          if (t === "--") { after = true; continue; }
          if (!after && t === "--locked") continue;
          if (t === "-p") { crate = w[++i]; continue; }
          if (t === "--manifest-path") { manifest = w[++i]; crate = "path:" + manifest.replace(/\/?Cargo\.toml$/, ""); continue; }
          if (!crate && crates.has(t)) { crate = t; continue; }
          if (TESTARGS.has(t) || /^--test-threads=\d+$/.test(t)) { targs.push(t); continue; }
          if (after) { (t.startsWith("-") ? targs : filters).push(t); continue; }
          if (t === "lib" || t === "--lib") { sel = ["--lib"]; continue; }
          if (TARGETFLAGS.has(t)) { sel = [t, w[++i]]; continue; }
          if (t === "--features" || t === "--profile") { flags.push(t, w[++i]); continue; }
          if (t === "--release") { flags.push(t); continue; }
          if (!sel.length && crate && !manifest && fs.existsSync(crates.get(crate) + "/tests/" + t + ".rs")) { sel = ["--test", t]; continue; }
          if (t.startsWith("-")) { out.push("MANUAL"); crate = null; break; }
          filters.push(t);
        }
        if (!crate) { out.push("MANUAL"); continue; }
        if (!sel.length && !filters.length) { out.push("MANUAL"); continue; }   // never a whole crate suite
        if (!manifest && standalone(crate)) { manifest = standalone(crate); crate = "path:" + manifest.replace(/\/?Cargo\.toml$/, ""); }
        const which = manifest ? ["--manifest-path", manifest] : ["-p", crate];
        out.push("heavy\t" + [...pre, "cargo", "test", "--locked", ...which, ...sel, ...flags, "--", ...filters, ...targs].join(" "));
      } else if (verb === "run") {
        let pkg = [], ex = null, kind = "--example", args = [], feats = [], after = false;
        for (let i = 0; i < w.length; i++) {
          const t = w[i];
          if (after) { args.push(t); continue; }
          if (t === "--") { after = true; continue; }
          if (t === "--locked" || t === "--release") continue;
          if (t === "--profile") { i++; continue; }
          if (!ex && t === "-p") { pkg = ["-p", w[++i]]; continue; }
          if (t === "--features") { feats = ["--features", w[++i]]; continue; }
          if (!ex && (t === "--example" || t === "--bin")) { kind = t; ex = w[++i]; continue; }
          if (!ex) { ex = t; continue; }
          args.push(t);
        }
        if (!ex) { out.push("MANUAL"); continue; }
        out.push("heavy\t" + [...pre, "cargo", "run", "--locked", "--profile", "test", ...pkg, ...feats, kind, ex, "--", ...args].join(" "));
      }
    }
    if (!out.length) out.push("MANUAL");
    console.log(out.join("\n"));' "$1" "$ST/crates.tsv" "$REPO"
}

# ---------------------------------------------------------------------------------------------
# Jobs. Each is a directory $ST/jobs/<id> holding one file per field: from, kind (check | test |
# run | lean), words, class (light | heavy), state (queued | building | ready | running | done),
# t_queued, t_start, t_done. Workers claim a job with mkdir <job>/claim.<stage>, which is atomic.
# ---------------------------------------------------------------------------------------------
JOBS=$ST/jobs

new_job() { # from kind words...
  local from=$1 kind=$2; shift 2
  local id j
  id=$(date +%Y%m%d-%H%M%S)-$RANDOM-$from
  j=$JOBS/$id; mkdir -p "$j"
  echo "$from" > "$j/from"; echo "$kind" > "$j/kind"; echo "$*" > "$j/words"
  echo light > "$j/class"; date +%s > "$j/t_queued"; echo queued > "$j/state"
  echo "$id"
}
jf() { cat "$JOBS/$1/$2" 2>/dev/null; }
jset() { echo "$3" > "$JOBS/$1/$2"; }
claim() { mkdir "$JOBS/$1/claim.$2" 2>/dev/null; }
jobs_in() { # state [kind] [class]: ids, oldest first
  local j
  for j in $(ls "$JOBS" 2>/dev/null); do
    [ "$(jf "$j" state)" = "$1" ] || continue
    [ -z "${2:-}" ] || [ "$(jf "$j" kind)" = "$2" ] || continue
    [ -z "${3:-}" ] || [ "$(jf "$j" class)" = "$3" ] || continue
    echo "$j"
  done
}

reply() { # id status summary-file
  local id=$1 status=$2 f=$3 from summary
  summary=$(head -c 1800 "$f" | tr '\n' ' ')
  for from in $(jf "$id" from) $(jf "$id" also); do
    "${XBUS[@]}" send "$ME" "$from" "$summary" > /dev/null
    "${XBUS[@]}" publish-build --status "$status" --repo "$from" --file "$f" > /dev/null
  done
  jset "$id" state done; date +%s > "$JOBS/$id/t_done"; jset "$id" status "$status"
}

# A test request becomes a registered gate: "env A=1 cargo test --locked -p X --test T -- f --nocapture"
# -> lane, crate, target, features, filters, class, env, args.
words_to_gate() { # lane words
  local lane=$1 w=$2 env="-" crate="" target=all feat="-" filters="" args="" class=light after=0 x prev=""
  if [[ "$w" == env\ * ]]; then env=$(sed -E 's/^env ((([A-Z0-9_]+=[^ ]+) )+)cargo.*/\1/' <<< "$w"); env=${env% }; w=${w#"env $env "}; fi
  for x in $w; do
    if [ "$after" = 1 ]; then case "$x" in -*) args="$args $x" ;; *) filters="$filters $x" ;; esac; continue; fi
    case "$prev" in
      -p) crate=$x ;; --manifest-path) crate=path:${x%/Cargo.toml} ;; --test) target=test:$x ;; --bin) target=bin:$x ;;
      --example) target=example:$x ;; --features) feat=$x ;;
    esac
    case "$x" in --) after=1 ;; --lib) target=lib ;; esac
    prev=$x
  done
  case "$args" in *--ignored*|*--include-ignored*) class=heavy ;; esac
  filters=${filters# }; args=${args# }
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$lane" "$crate" "$target" "$feat" "${filters:--}" "$class" "$env" "${args:--}"
}

register_gate() { # gate line; prints "added" or "present"
  local line=$1
  touch "$GATES"
  if grep -qxF "$line" "$GATES"; then echo present; return; fi
  "${XBUS[@]}" lock "$ME" file:scripts/integrator-gates.tsv --ttl-s 30 > /dev/null
  printf '%s\n' "$line" >> "$GATES"
  "${XBUS[@]}" release "$ME" file:scripts/integrator-gates.tsv > /dev/null
  echo added
}

crate_status() { # crate -> its status in the last workspace check
  local c=$1 lid dir out; lid=$(cat "$ST/last-loop-id" 2>/dev/null)
  dir=$(crate_dir_rel "$c")
  out=$(grep -E "^$dir/[^ ]*:[0-9]+:[0-9]+: error" "$ST/logs/$lid.log" 2>/dev/null | sort -u | head -8 | tr '\n' ' ')
  if [ -n "$out" ] || grep -q "could not compile \`$c\`" "$ST/logs/$lid.log" 2>/dev/null; then echo "$c red at $lid: $out"
  elif grep -qE "^ *(Checking|Compiling) $c v" "$ST/logs/$lid.log" 2>/dev/null; then echo "$c green at $lid"
  else echo "$c not checked at $lid (a dependency did not compile, or unchanged since: see $ST/verdict.txt)"; fi
}

take_requests() {
  local from text line kind words n id
  while IFS=$'\t' read -r from text; do
    [ -z "$from" ] && continue
    if [[ "$text" =~ ^[[:space:]]*(drop|cancel|withdraw)[[:space:]] ]]; then   # drop <job id>...
      local t dropped=""
      for t in $(grep -oE '[0-9]{8}-[0-9]{6}-[0-9]+-[a-z0-9-]+' <<< "$text"); do
        [ -d "$JOBS/$t" ] && [ "$(jf "$t" from)" = "$from" ] || continue
        case "$(jf "$t" state)" in queued|ready) jset "$t" state done; date +%s > "$JOBS/$t/t_done"; jset "$t" status dropped; dropped+="$t " ;; esac
      done
      "${XBUS[@]}" send "$ME" "$from" "dropped: ${dropped:-nothing (name your own queued job ids, as in $ST/queue.txt)}" > /dev/null
      log "drop from $from: $dropped"; continue
    fi
    n=0
    while IFS= read -r line; do
      if [ "$line" = MANUAL ]; then
        printf '%s\t%s\t%s\n' "$(date '+%H:%M:%S')" "$from" "$text" >> "$ST/manual.txt"
        "${XBUS[@]}" send "$ME" "$from" "not taken as written: name the narrowest thing. Forms: check <crate>... [cargo flags] | test <crate> <lib|test target|--example X|--bin X> <filter>... [-- --nocapture] [VAR=value] | run [-p crate] <example> [args] | lean <project dir> <targets> | an explicit cargo command. A whole crate's tests are not run: give a target and a filter." > /dev/null
        continue
      fi
      kind=${line%%$'\t'*}; words=${line#*$'\t'}
      case "$kind" in heavy) case " $words " in *" cargo test "*) kind=test ;; *" cargo build "*) kind=build ;; *) kind=run ;; esac ;; esac
      # Checks are answered by the convergence loop; tests become standing gates.
      if [ "$kind" = check ] && ! grep -q -- '--manifest-path\|--features' <<< "$words"; then
        local c st=""
        for c in $(grep -oE -- '-p [^ ]+' <<< "$words" | awk '{print $2}'); do st="$st $(crate_status "$c");"; done
        "${XBUS[@]}" send "$ME" "$from" "checks are continuous now; no request needed. Last workspace check:$st The whole verdict: $ST/verdict.txt" > /dev/null
        n=$((n + 1)); continue
      fi
      if [ "$kind" = test ]; then
        local gl r; gl=$(words_to_gate "$from" "$words"); r=$(register_gate "$gl")
        "${XBUS[@]}" send "$ME" "$from" "registered as your gate ($r): $(tr '\t' ' ' <<< "$gl"). It runs in every cycle in which its crate or anything it depends on changed; its status is in $ST/verdict.txt and you hear of a red once. Remove or edit your gates in scripts/integrator-gates.tsv (xbus lock file:scripts/integrator-gates.tsv)." > /dev/null
        n=$((n + 1)); continue
      fi
      # The same command already open (any lane): one run answers both.
      id=$(for j in $(ls "$JOBS"); do [ "$(jf "$j" state)" != done ] && [ "$(jf "$j" words)" = "$words" ] && { echo "$j"; break; }; done)
      if [ -n "$id" ]; then
        echo "$from" >> "$JOBS/$id/also"; n=$((n + 1))
        "${XBUS[@]}" send "$ME" "$from" "same command as open job $id ($(jf "$id" from)); one run answers both. Queue: $ST/queue.txt" > /dev/null
        continue
      fi
      id=$(new_job "$from" "$kind" "$words"); n=$((n + 1))
      case "$text" in *heavy*|*GiB*|*" GB"*) jset "$id" class heavy ;; esac
      "${XBUS[@]}" send "$ME" "$from" "queued $id ($kind): $words. Queue: $ST/queue.txt" > /dev/null
    done < <(parse_request "$text")
    log "request from $from: $n job(s): $text"
  done < <(next_requests)
}

write_queue() { # the published queue: one line per open job, by worker, in order
  local j k s c pos now
  now=$(date +%s)
  {
    echo "integrator queue at $(date '+%H:%M:%S') (refreshed every few seconds)"
    printf '%-4s %-44s %-16s %-6s %-6s %-9s %s\n' pos id lane kind class state wait
    for k in check "test run" "light-ready" heavy lean; do
      pos=0
      for j in $(ls "$JOBS" 2>/dev/null); do
        s=$(jf "$j" state); [ "$s" = done ] && continue
        c=$(jf "$j" class); kd=$(jf "$j" kind)
        case "$k" in
          check) [ "$kd" = check ] || continue ;;
          "test run") { [ "$kd" = test ] || [ "$kd" = run ]; } && { [ "$s" = queued ] || [ "$s" = building ]; } || continue ;;
          light-ready) { [ "$kd" = test ] || [ "$kd" = run ]; } && [ "$c" = light ] && { [ "$s" = ready ] || [ "$s" = running ]; } || continue ;;
          heavy) { [ "$kd" = test ] || [ "$kd" = run ]; } && [ "$c" = heavy ] && { [ "$s" = ready ] || [ "$s" = running ]; } || continue ;;
          lean) [ "$kd" = lean ] || continue ;;
        esac
        pos=$((pos + 1))
        printf '%-4s %-44s %-16s %-6s %-6s %-9s %ss\n' "$pos" "$j" "$(jf "$j" from)" "$kd" "$c" "$s" $((now - $(jf "$j" t_queued)))
      done
    done
    echo
    local nrun nwait oldest
    nrun=$(grep -cE ' (running|building) ' "$ST/queue.txt.new"); nwait=$(grep -cE ' (queued|ready) ' "$ST/queue.txt.new")
    oldest=0
    for j in $(ls "$JOBS"); do s=$(jf "$j" state); { [ "$s" = queued ] || [ "$s" = ready ]; } || continue
      [ $((now - $(jf "$j" t_queued))) -gt "$oldest" ] && oldest=$((now - $(jf "$j" t_queued))); done
    echo "running $nrun, waiting $nwait, oldest waiting ${oldest} s"
    echo "workers: checker (workspace check answers every plain check), builder-a (panzk and dsig test builds),"
    echo "builder-b (every other crate's test builds), each with its own warm test-profile target,"
    echo "runner-1, runner-2 (light runs, 6 GB each), big (heavy runs and Lean builds, one at a time)"
  } > "$ST/queue.txt.new"
  mv "$ST/queue.txt.new" "$ST/queue.txt"
}

# Plain checks (no features, no single-target selection) are answered from the workspace check.
plain_check() { ! grep -qE -- '--(features|no-default-features|all-features|test|bin|example|bench|target|profile|manifest-path) ' <<< "$(jf "$1" words) "; }

answer_from_loop() { # job id, loop id
  local id=$1 lid=$2 crate dir f out status=ok
  f=$JOBS/$id/summary
  {
    echo "$(jf "$id" from): $(jf "$id" words) -> answered from workspace check $lid (synced $(date -r "$ST/last-sync" '+%H:%M:%S'))"
    for crate in $(grep -oE -- '-p [^ ]+' <<< "$(jf "$id" words)" | awk '{print $2}'); do
      dir=$(awk -F'\t' -v c="$crate" '$1==c{print $2}' "$ST/crates.tsv" | head -1); dir=${dir#"$REPO"/}
      out=$(grep -E "^$dir/[^ ]*:[0-9]+:[0-9]+: error" "$ST/logs/$lid.log" | sort -u)
      if [ -n "$out" ] || grep -q "could not compile \`$crate\`" "$ST/logs/$lid.log"; then
        echo "$crate: red"; echo "$out"; grep "could not compile \`$crate\`" "$ST/logs/$lid.log" | sort -u; status=fail
      elif grep -qE "^ *(Checking|Compiling) $crate v" "$ST/logs/$lid.log" || grep -q "Finished" "$ST/logs/$lid.log"; then
        echo "$crate: green (all targets)"
      else
        echo "$crate: not checked, a dependency failed: $(grep -o 'could not compile `[^`]*`' "$ST/logs/$lid.log" | sort -u | tr '\n' ' ')"; status=fail
      fi
    done
    echo "log: $ST/logs/$lid.log"
  } > "$f"
  reply "$id" "$status" "$f"
}

run_check_job() { # a check with its own flags
  local id=$1 t0
  jset "$id" state running; date +%s > "$JOBS/$id/t_start"
  # shellcheck disable=SC2046
  JOB_TARGET=$T hbox_job "c-$id" 16G 1h $(jf "$id" words)
  {
    echo "$(jf "$id" from): $(jf "$id" words) -> $( [ "$RC" = 0 ] && echo ok || echo fail) (rc $RC, wall $(( $(date +%s) - $(jf "$id" t_start) )) s, peak ${PEAK} MiB)"
    echo "log: $ST/logs/c-$id.log"
    errors_of "$ST/logs/c-$id.log" | head -40
  } > "$JOBS/$id/summary"
  reply "$id" "$( [ "$RC" = 0 ] && echo ok || echo fail)" "$JOBS/$id/summary"
}

# A manifest change that arrived without its Cargo.lock entries: resolve the lock on hbox with
# `cargo metadata` (which adds what is missing and moves no existing version), and write it back to
# the Mac tree under an xbus lock if, and only if, every package version already locked stays.
lock_resolve() {
  local before after moved
  log "lock: resolving Cargo.lock for a manifest change"
  "${SSH[@]}" "cd $W && cp Cargo.lock $L/Cargo.lock.before && CARGO_TARGET_DIR=$T timeout 600 cargo metadata --format-version 1 > /dev/null 2> $L/lock-resolve.err"
  scp -q "hbox:$W/Cargo.lock" "$ST/Cargo.lock.resolved"; scp -q "hbox:$L/Cargo.lock.before" "$ST/Cargo.lock.before"
  "${SSH[@]}" "cp $L/Cargo.lock.before $W/Cargo.lock"   # the tree stays the Mac's until written back
  cmp -s "$ST/Cargo.lock.before" "$ST/Cargo.lock.resolved" && { log "lock: nothing to add"; return; }
  pairs() { awk '/^name = /{n=$3} /^version = /{print n" "$3}' "$1" | tr -d '"' | sort -u; }
  before=$(pairs "$ST/Cargo.lock.before"); after=$(pairs "$ST/Cargo.lock.resolved")
  moved=$(comm -23 <(echo "$before") <(echo "$after"))
  if [ -n "$moved" ]; then
    "${XBUS[@]}" send "$ME" fable "integrator: resolving Cargo.lock for the current manifests would remove locked versions ($(echo "$moved" | tr '\n' ' ')); not written. Resolved lock: $ST/Cargo.lock.resolved" > /dev/null
    return
  fi
  "${XBUS[@]}" lock "$ME" file:Cargo.lock --ttl-s 60 > /dev/null
  if cmp -s "$REPO/Cargo.lock" "$ST/Cargo.lock.before"; then
    cp "$ST/Cargo.lock.resolved" "$REPO/Cargo.lock"
    local added who
    added=$(comm -13 <(echo "$before") <(echo "$after") | tr '\n' ',' | sed 's/,$//')
    who=$(cd "$REPO" && git status --porcelain -- '*Cargo.toml' | awk '{print $2}' | while read -r m; do owner_of "$m"; done | sort -u | grep -v unowned | tr '\n' ' ')
    log "lock: wrote Cargo.lock (added: $added)"
    "$REPO/scripts/board" post integrator all "Cargo.lock was behind the manifests (every --locked build failed). I resolved it on hbox with cargo metadata (no version moved; added: ${added:-dependency edges only}) and wrote it to the Mac tree. A manifest change needs its lock entry: ask me to resolve it, as a request: lock" > /dev/null 2>&1
    for o in $who; do "${XBUS[@]}" send "$ME" "$o" "your Cargo.toml change had no Cargo.lock entry; I resolved and wrote Cargo.lock (added: ${added:-edges only})" > /dev/null; done
  else
    log "lock: Mac Cargo.lock changed meanwhile; not written"
  fi
  "${XBUS[@]}" release "$ME" file:Cargo.lock > /dev/null
}

checker() {
  local last changed j plain=() lid
  while :; do
    plain=(); for j in $(jobs_in queued check); do plain_check "$j" && claim "$j" check && plain+=("$j"); done
    last=$(cat "$ST/last-loop" 2>/dev/null || echo 0)
    if [ ${#plain[@]} -gt 0 ] || [ $(( $(date +%s) - last )) -ge "$LOOP_EVERY" ]; then
      changed=$(sync_tree)
      if [ ${#plain[@]} -gt 0 ] || [ "${changed:-0}" -gt 0 ] || [ "$last" = 0 ]; then
        for j in "${plain[@]}"; do jset "$j" state running; date +%s > "$JOBS/$j/t_start"; done
        log "checker: workspace check for ${#plain[@]} check request(s), $changed change(s)"
        workspace_loop; lid=$(cat "$ST/last-loop-id")
        if grep -q 'cannot update the lock file' "$ST/logs/$lid.log"; then
          lock_resolve; sync_tree > /dev/null; workspace_loop; lid=$(cat "$ST/last-loop-id")
        fi
        for j in "${plain[@]}"; do answer_from_loop "$j" "$lid"; done
      else
        date +%s > "$ST/last-loop"
      fi
    fi
    for j in $(jobs_in queued check); do claim "$j" check && run_check_job "$j"; done
    sleep 3
  done
}

# Round-robin across lanes: the oldest job of the lane served least recently.
fair_next() { # newline-separated job ids, oldest first
  local best="" bestt="" j lane t seen=" "
  for j in $1; do
    lane=$(jf "$j" from); case "$seen" in *" $lane "*) continue ;; esac; seen+="$lane "
    t=$(cat "$ST/served/$lane" 2>/dev/null || echo 0)
    if [ -z "$best" ] || [ "$t" -lt "$bestt" ]; then best=$j; bestt=$t; fi
  done
  [ -n "$best" ] && { mkdir -p "$ST/served"; date +%s > "$ST/served/$(jf "$best" from)"; }
  echo "$best"
}

crate_dir_rel() { local d; d=$(awk -F'\t' -v c="$1" '$1==c{print $2}' "$ST/crates.tsv" | head -1); echo "${d#"$REPO"/}"; }

build_key() { # the cargo build a test or run job needs: its command without env, filters and args
  local w=$1
  w=${w%% -- *}; w=${w% --}
  [[ "$w" == env\ * ]] && w=$(sed -E 's/^env (([A-Z0-9_]+=[^ ]+ )+)//' <<< "$w")
  echo "$w"
}

in_family() { # job id, family: a = panzk and dsig crates, b = everything else
  local k; k=$(build_key "$(jf "$1" words)")
  if grep -qE -- '-p (panzk|dsig)' <<< "$k"; then [ "$2" = a ]; else [ "$2" = b ]; fi
}

builder() { # family, target dir: test and example builds (test profile); one build serves every
  local fam=$1 tdir=$2  # queued job that needs the same build
  local j k words crate exes pre g batch post envs
  while :; do
    j=$(fair_next "$( (jobs_in queued test; jobs_in queued run; jobs_in queued build) | sort | while read -r x; do in_family "$x" "$fam" && echo "$x"; done)")
    if [ -z "$j" ] || ! claim "$j" build; then sleep 3; continue; fi
    k=$(build_key "$(jf "$j" words)")
    batch=("$j")
    for g in $(jobs_in queued test; jobs_in queued run; jobs_in queued build); do
      [ "$g" != "$j" ] && [ "$(build_key "$(jf "$g" words)")" = "$k" ] && claim "$g" build && batch+=("$g")
    done
    for g in "${batch[@]}"; do
      jset "$g" state building; date +%s > "$JOBS/$g/t_start"
      words=$(jf "$g" words); post=""; envs=""
      [[ "$words" == *" -- "* ]] && post=${words#* -- }
      [[ "$words" == env\ * ]] && envs=$(sed -E 's/^env ((([A-Z0-9_]+=[^ ]+) )+)cargo.*/\1/' <<< "$words")
      echo "$post" > "$JOBS/$g/args"; echo "$envs" > "$JOBS/$g/env"
    done
    # Door builds use wt as the last cycle synced it: only the cycle syncs wt, so a gate build never
    # sees a tree (or Cargo.lock) newer than the workspace check that admitted it.
    case "$(jf "$j" kind)" in run) pre=$(sed -E 's/^cargo run /cargo build /' <<< "$k") ;; build) pre=$k ;; *) pre="$k --no-run" ;; esac
    crate=$(grep -oE -- '-p [^ ]+' <<< "$pre" | head -1 | awk '{print $2}')
    [ -z "$crate" ] && crate=path:$(grep -oE -- '--manifest-path [^ ]+' <<< "$pre" | awk '{print $2}' | sed 's#/*Cargo.toml$##')
    log "builder: $pre for ${#batch[@]} job(s)"
    # shellcheck disable=SC2086
    JOB_TARGET=$tdir hbox_job "b-$j" 18G 1h $pre --message-format=json-render-diagnostics
    exes=$(grep -o '"executable":"[^"]*"' "$ST/logs/b-$j.log" | cut -d'"' -f4 | sort -u | tr '\n' ' ')
    for g in "${batch[@]}"; do
      echo "$crate" > "$JOBS/$g/crate"
      if [ "$RC" != 0 ] || [ -z "$exes" ]; then
        {
          echo "$(jf "$g" from): $(jf "$g" words) -> build failed (rc $RC, wall $(( $(date +%s) - $(jf "$g" t_start) )) s, peak ${PEAK} MiB)"
          echo "log: $ST/logs/b-$j.log"
          grep -vE '^\{' "$ST/logs/b-$j.log" | grep -E '^error|^ *--> ' | head -40
        } > "$JOBS/$g/summary"
        reply "$g" fail "$JOBS/$g/summary"
      elif [ "$(jf "$g" kind)" = build ]; then
        {
          echo "$(jf "$g" from): $(jf "$g" words) -> ok (wall $(( $(date +%s) - $(jf "$g" t_start) )) s, peak ${PEAK} MiB)"
          echo "binaries on hbox (CARGO_TARGET_DIR $tdir; tree /home/hbox/lanes/dww-integ/wt): $exes"
          echo "log: $ST/logs/b-$j.log"
        } > "$JOBS/$g/summary"
        reply "$g" ok "$JOBS/$g/summary"
      else
        echo "$exes" > "$JOBS/$g/exes"; jset "$g" build_s $(( $(date +%s) - $(jf "$g" t_start) ))
        jset "$g" state ready
      fi
    done
  done
}

run_ready() { # job id, cap, time limit: run the built executables on hbox
  local j=$1 cap=$2 tl=$3 crate dir script e
  jset "$j" state running; date +%s > "$JOBS/$j/t_run"
  crate=$(jf "$j" crate)
  case "$crate" in path:*) dir=${crate#path:}; crate=$(basename "$dir") ;; *) dir=$(crate_dir_rel "$crate") ;; esac
  if [ "$(jf "$j" kind)" = run ]; then dir=.; fi
  script="cd $W/$dir; rc=0"
  for e in $(jf "$j" exes); do
    script="$script; echo ==== $e; env CARGO_MANIFEST_DIR=$W/$dir CARGO_PKG_NAME=$crate $(jf "$j" env) $e $(jf "$j" args) || rc=\$?"
  done
  script="$script; exit \$rc"
  JOB_TARGET=$TT hbox_job "r-$j" "$cap" "$tl" bash -c "$script"
}

# A run stopped by its memory cap: SIGKILL (137), or SIGTERM (143) from swarm-build at the cap, or
# an oom_kill in its cgroup. It moves to the big worker instead of reading as a failure.
cap_stop() { # rc oom-file
  [ "$1" = 137 ] || [ "$1" = 143 ] || grep -q 'oom_kill [1-9]' "$2" 2>/dev/null
}

finish_run() { # job id
  local j=$1 status
  if [ "$RC" = 0 ]; then status=ok; elif [ "$RC" = 124 ]; then status=timeout; else status=fail; fi
  # A filter that matched nothing is not a pass.
  [ "$(jf "$j" kind)" = test ] && [ "$status" = ok ] && ! grep -qE '^running [1-9]' "$ST/logs/r-$j.log" && status=no-tests-matched
  {
    echo "$(jf "$j" from): $(jf "$j" words) -> $status (rc $RC, build $(jf "$j" build_s) s, run $(( $(date +%s) - $(cat "$JOBS/$j/t_run") )) s, run peak ${PEAK} MiB, class $(jf "$j" class))"
    echo "log: $ST/logs/r-$j.log (build: $ST/logs/b-$j.log); binaries on hbox: $(jf "$j" exes)"
    grep -E '^test result:|^failures:|^    [A-Za-z0-9_:]+$|panicked at|^error: test failed|^running [0-9]+ test' "$ST/logs/r-$j.log" | head -40
  } > "$JOBS/$j/summary"
  reply "$j" "$status" "$JOBS/$j/summary"
}

runner() { # light runs: 6 GB, 20 minutes; a run that hits its cap moves to the big worker
  local j
  while :; do
    j=$(jobs_in ready "" light | head -1)
    if [ -z "$j" ] || ! claim "$j" run; then sleep 3; continue; fi
    run_ready "$j" 6G 20m
    if cap_stop "$RC" "$ST/logs/r-$j.log.oom"; then
      log "runner: $j hit 6 GB; to the big worker"
      jset "$j" class heavy; jset "$j" state ready; rmdir "$JOBS/$j/claim.run" 2>/dev/null
      "${XBUS[@]}" send "$ME" "$(jf "$j" from)" "$j passed 6 GB on a light runner; it runs again on the big worker (one heavy job at a time, see $ST/queue.txt)" > /dev/null
      continue
    fi
    finish_run "$j"
  done
}

big() { # heavy gates and heavy runs (32 GB, 3 hours) and Lean builds, one at a time
  local j words dir
  while :; do
    j=$( (jobs_in ready "" heavy; jobs_in queued lean) | sort | head -1)
    if [ -z "$j" ]; then heavy_gates || sleep 5; continue; fi
    claim "$j" big || continue
    if [ "$(jf "$j" kind)" = lean ]; then
      jset "$j" state running; date +%s > "$JOBS/$j/t_start"
      # Lean requests build in their own copy of the tree, so that they never share a .lake with
      # the Lake builds cargo build scripts start in the cargo tree.
      sync_tree "$WL" > /dev/null
      words=$(jf "$j" words); set -- $words; dir=$2; shift 2
      hbox_job "l-$j" 32G 2h bash -c "cd $WL/$dir && lake build $*"
      {
        echo "$(jf "$j" from): lake build $* in $dir -> $( [ "$RC" = 0 ] && echo ok || echo fail) (rc $RC, wall $(( $(date +%s) - $(jf "$j" t_start) )) s, peak ${PEAK} MiB)"
        echo "log: $ST/logs/l-$j.log"
        grep -E '^✖|^error: |^Build completed|^- ' "$ST/logs/l-$j.log" | head -40
      } > "$JOBS/$j/summary"
      reply "$j" "$( [ "$RC" = 0 ] && echo ok || echo fail)" "$JOBS/$j/summary"
    else
      run_ready "$j" 32G 3h; finish_run "$j"
    fi
  done
}

# ---------------------------------------------------------------------------------------------
# Convergence. One loop over the whole tree: sync the Mac working tree, check the workspace,
# build and run every registered gate whose crate (or anything it depends on) changed since its
# last run, publish one verdict, tell owners of new reds once, and tell lanes whose files are
# green to commit them. Gates are scripts/integrator-gates.tsv (lane, crate, target, features,
# filters, class, env, args; "-" for none); heavy gates go to the `big` worker against the cycle's build.
# ---------------------------------------------------------------------------------------------
GATES=$REPO/scripts/integrator-gates.tsv
GS=$ST/gates

gate_lines() { grep -vE '^\s*(#|$)' "$GATES" 2>/dev/null; }
gate_id() { printf '%s' "$1" | md5 -q | cut -c1-10; }
gset() { mkdir -p "$GS/$1"; echo "$3" > "$GS/$1/$2"; }
gget() { cat "$GS/$1/$2" 2>/dev/null; }

# The cargo selection of a gate: "-p crate" or "--manifest-path P", the target and features.
gate_build() { # crate target features
  local crate=$1 target=$2 feat=$3 which sel=""
  case "$crate" in path:*) which="--manifest-path ${crate#path:}/Cargo.toml" ;; *) which="-p $crate" ;; esac
  case "$target" in lib) sel=--lib ;; test:*) sel="--test ${target#test:}" ;; bin:*) sel="--bin ${target#bin:}" ;;
    example:*) sel="--example ${target#example:}" ;; all|-|"") sel="" ;; esac
  [ -n "$feat" ] && [ "$feat" != - ] && sel="$sel --features $feat"
  echo "cargo test --locked $which $sel"
}

# Crates affected by the files changed in this sync: the packages that hold them and every
# workspace package that depends on those, from cargo metadata (refreshed when a manifest changes).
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
    // Lean sources feed build scripts: a change under a Lean project marks the crates whose
    // build.rs mentions that project directory.
    const stack = [...hit];
    while (stack.length) { const x = stack.pop(); for (const r of rev.get(x) || []) if (!hit.has(r)) { hit.add(r); stack.push(r); } }
    for (const id of hit) console.log(pk.get(id).name);' "$ST/metadata.json" "$1" "$W"
}

# progress.txt: the running cycle's stage, builds done of crate groups, gates decided of gates
# due. Its mtime is the last change of progress; the stall alarm reads it.
progress() { # cycle [stage]
  local cyc=$1 stg since nb mb nt nr mr
  [ -n "${2:-}" ] && printf '%s\t%s\n' "$2" "$(date +%s)" > "$ST/progress.stage"
  IFS=$'\t' read -r stg since < "$ST/progress.stage"
  mb=$(cut -f1 "$ST/groups.$cyc" 2>/dev/null | sort -u | grep -c .)
  nb=$(grep -c '^group' "$ST/pb.$cyc" 2>/dev/null); nt=$(grep -c '^target' "$ST/pb.$cyc" 2>/dev/null)
  mr=$(grep -c . "$ST/run.$cyc" 2>/dev/null); nr=$(sort -u "$ST/pr.$cyc" 2>/dev/null | grep -c .)
  printf 'cycle %s: stage %s since %s (%d s); crate-group builds %d/%d done (+%d single-target rebuilds); gates decided %d/%d; updated %s\n' \
    "$cyc" "$stg" "$(date -r "$since" '+%H:%M:%S')" $(( $(date +%s) - since )) "${nb:-0}" "${mb:-0}" "${nt:-0}" "${nr:-0}" "${mr:-0}" \
    "$(date '+%H:%M:%S')" > "$ST/progress.txt.$BASHPID"
  mv "$ST/progress.txt.$BASHPID" "$ST/progress.txt"
}

# No cycle completed (or idled) for 15 minutes: tell the root and the board, then every 30 minutes.
stall_watch() {
  local now last a
  now=$(date +%s)
  last=$(stat -f %m "$ST/cycle-done" "$ST/cycle-idle" "$ST/serve-started" 2>/dev/null | sort -n | tail -1)
  [ $(( now - ${last:-$now} )) -ge 900 ] || return 0
  a=$(stat -f %m "$ST/stall-alarm" 2>/dev/null || echo 0)
  [ "$a" -gt "${last:-0}" ] && [ $(( now - a )) -lt 1800 ] && return 0
  touch "$ST/stall-alarm"
  local p; p="$(cat "$ST/progress.txt" 2>/dev/null) Last progress $(( (now - $(stat -f %m "$ST/progress.txt" 2>/dev/null || echo "$now")) / 60 )) min ago."
  [ -d "$ST/disk-low" ] && p="$p hbox disk is low; jobs are waiting for space."
  log "stall alarm: $p"
  "${XBUS[@]}" send "$ME" fable "integrator: no cycle completed in $(( (now - last) / 60 )) min. $p" > /dev/null
  "$REPO/scripts/board" post integrator all "integrator: the current cycle is slow ($(( (now - last) / 60 )) min). $p" > /dev/null 2>&1
}

converge() {
  local cyc t0 changed lid g line lane crate target features filters class env args gid key fam ok
  mkdir -p "$GS"
  while :; do
    cyc=$(date +%Y%m%d-%H%M%S); t0=$(date +%s)
    # 1. sync, with the list of changed paths
    progress "$cyc" sync
    until mkdir "$ST/sync.lock" 2>/dev/null; do sleep 1; done
    rsync -rlc --no-times --delete --itemize-changes "${EXCLUDES[@]}" -e "ssh -o ConnectTimeout=10 -o ServerAliveInterval=15" \
      "$REPO/" "hbox:$W/" 2>> "$ST/serve.log" | awk '/^[<>ch*]/{ $1=""; sub(/^ /,""); print }' > "$ST/changed.$cyc"
    touch "$ST/last-sync"; rmdir "$ST/sync.lock"
    cat "$ST/changed.$cyc" >> "$ST/changed.pending"
    if [ ! -s "$ST/changed.pending" ] && [ -f "$ST/cycle-done" ] && ! grep -qx 1 "$GS"/*/stale 2>/dev/null; then
      touch "$ST/cycle-idle"; progress "$cyc" "idle (tree unchanged, no stale gate)"; sleep 20; continue
    fi
    log "cycle $cyc: $(wc -l < "$ST/changed.pending" | tr -d ' ') changed path(s)"
    # 2. workspace check
    progress "$cyc" "workspace check"
    workspace_loop; lid=$(cat "$ST/last-loop-id")
    if grep -q 'cannot update the lock file' "$ST/logs/$lid.log"; then progress "$cyc" "Cargo.lock resolution"; lock_resolve; continue; fi
    # 2b. standalone workspaces (their own Cargo.lock) whose files changed
    standalone_checks "$cyc" >> "$ST/serve.out" 2>&1 & local sap=$!
    # 3. which crates changed, and so which gates are stale
    if [ ! -s "$ST/metadata.json" ] || grep -qE '(^|/)Cargo\.(toml|lock)$' "$ST/changed.pending"; then
      "${SSH[@]}" "cd $W && cargo metadata --format-version 1 --locked 2>/dev/null" > "$ST/metadata.json.new" && mv "$ST/metadata.json.new" "$ST/metadata.json"
    fi
    progress "$cyc" "selecting stale gates"
    affected_crates "$ST/changed.pending" | sort -u > "$ST/affected.$cyc"
    cp "$ST/changed.pending" "$ST/changed.used.$cyc"
    : > "$ST/changed.pending"
    : > "$ST/run.$cyc"
    while IFS=$'\t' read -r lane crate target features filters class env args; do
      line="$lane	$crate	$target	$features	$filters	$class	$env	$args"; gid=$(gate_id "$line")
      gset "$gid" line "$line"
      local cname=${crate#path:}; cname=${cname##*/}
      if [ -z "$(gget "$gid" status)" ] || grep -qx "$cname" "$ST/affected.$cyc" \
        || { [[ "$crate" == path:* ]] && path_gate_touched "${crate#path:}" "$ST/changed.used.$cyc"; }; then gset "$gid" stale 1; fi
      [ "$(gget "$gid" stale)" = 1 ] || continue
      # a gate on a crate that does not check is blocked, not run
      # Blocked when the crate's library, or this gate's own target, does not compile.
      local tn=${target#*:} pat="lib"
      case "$target" in test:*) pat="lib|test \"$tn\"" ;; bin:*) pat="lib|bin \"$tn\"( test)?" ;; example:*) pat="lib|example \"$tn\"( test)?" ;; lib) pat="lib( test)?" ;; esac
      if grep -qE "could not compile \`$cname\` \(($pat)\)" "$ST/logs/$lid.log"; then
        gset "$gid" status blocked; gset "$gid" cycle "$cyc"; gset "$gid" stale 1
        gset "$gid" note "$(grep -E "could not compile \`$cname\` \(($pat)\)" "$ST/logs/$lid.log" | head -1)"; continue
      fi
      echo "$gid" >> "$ST/run.$cyc"
    done < <(gate_lines)
    # 4. build, one cargo build per distinct selection, two families in parallel targets
    progress "$cyc" "gate builds"
    gate_builds "$cyc"
    # 5. run light gates three at a time; heavy gates go to the big worker
    progress "$cyc" "gate runs"
    gate_runs "$cyc"
    # A build refused for Cargo.lock drift leaves its gates stale: resolve the lock now; the next
    # cycle syncs it and builds them again.
    if [ -f "$ST/lock-retry.$cyc" ]; then progress "$cyc" "Cargo.lock resolution"; lock_resolve; fi
    # 6. verdict, owners, commit nudges
    progress "$cyc" "standalone checks, verdict"
    wait "$sap"
    write_verdict "$cyc" "$lid" $(( $(date +%s) - t0 ))
    commit_nudges "$cyc"
    touch "$ST/cycle-done"; echo "$cyc $(( $(date +%s) - t0 ))" >> "$ST/cycles.log"
    progress "$cyc" "done in $(( $(date +%s) - t0 )) s"
  done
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

standalone_checks() { # cycle
  local cyc=$1 d m id st o
  mkdir -p "$ST/standalone"
  for d in $(cd "$REPO" && git ls-files '*Cargo.toml' | while read -r m; do grep -q '^\[workspace\]' "$m" && [ "$m" != Cargo.toml ] && [ -f "$(dirname "$m")/Cargo.lock" ] && dirname "$m"; done); do
    case "$d" in dreggference/web/*) ;; esac
    if [ -f "$ST/standalone/$(tr / _ <<< "$d").status" ] && ! grep -q "^$d/" "$ST/changed.pending"; then continue; fi
    id=sa-$cyc-$(tr / _ <<< "$d")
    JOB_TARGET=$H/target-standalone hbox_job "$id" 8G 30m cargo check --locked --manifest-path "$d/Cargo.toml" --all-targets --keep-going --message-format=short
    st=$( [ "$RC" = 0 ] && echo green || echo red )
    echo "$st $cyc $ST/logs/$id.log" > "$ST/standalone/$(tr / _ <<< "$d").status"
    if [ "$st" = red ]; then
      errors_of "$ST/logs/$id.log" | head -20 > "$ST/standalone/$(tr / _ <<< "$d").errors"
      o=$(owner_of "$d/")
      if ! cmp -s "$ST/standalone/$(tr / _ <<< "$d").errors" "$ST/standalone/$(tr / _ <<< "$d").sent" 2>/dev/null; then
        [ "$o" != unowned ] && "${XBUS[@]}" send "$ME" "$o" "standalone workspace $d does not check at $cyc: $(head -c 1200 "$ST/standalone/$(tr / _ <<< "$d").errors" | tr '\n' ' ') log: $ST/logs/$id.log" > /dev/null
        cp "$ST/standalone/$(tr / _ <<< "$d").errors" "$ST/standalone/$(tr / _ <<< "$d").sent"
      fi
    else rm -f "$ST/standalone/$(tr / _ <<< "$d").errors"; fi
  done
}

gate_builds() { # cycle: one `cargo test --no-run` per crate (all its gated targets at once),
  local cyc=$1 gid key                       # the two crate families in parallel targets
  : > "$ST/keys.$cyc"
  for gid in $(cat "$ST/run.$cyc"); do
    IFS=$'\t' read -r lane crate target features filters class env args <<< "$(gget "$gid" line)"
    key=$(gate_build "$crate" "$target" "$features")
    gset "$gid" key "$key"
    printf '%s\n' "$key" >> "$ST/keys.$cyc"
    # this cycle's build decides: no result of an earlier cycle stands in for it
    rm -f "$ST/buildrc.$(printf '%s' "$key" | md5 -q | cut -c1-8)"
  done
  : > "$ST/pb.$cyc"; : > "$ST/pr.$cyc"
  sort -u "$ST/keys.$cyc" -o "$ST/keys.$cyc"
  # group: the key without its target selection
  awk '{g=$0; gsub(/ --(lib|test [^ ]+|bin [^ ]+|example [^ ]+)/, "", g); print g "\t" $0}' "$ST/keys.$cyc" | sort > "$ST/groups.$cyc"
  build_family() { # family target-dir
    local g sels gk all
    for g in $(cut -f1 "$ST/groups.$cyc" | sort -u | tr ' ' '\001'); do
      g=$(tr '\001' ' ' <<< "$g")
      if grep -qE -- '-p (panzk|dsig)' <<< "$g"; then [ "$1" = a ] || continue; else [ "$1" = b ] || continue; fi
      sels=$(awk -F'\t' -v g="$g" '$1==g{k=$2; sub(/^.*--locked /,"",k); print $2}' "$ST/groups.$cyc" | grep -oE -- '--(lib|test [^ ]+|bin [^ ]+|example [^ ]+)' | sort -u | tr '\n' ' ')
      # a gate on every target of the crate builds every target
      all=$(awk -F'\t' -v g="$g" '$1==g && $2==g' "$ST/groups.$cyc")
      [ -n "$all" ] && sels=""
      gk=$(printf '%s' "$g" | md5 -q | cut -c1-8)
      # shellcheck disable=SC2086
      JOB_TARGET=$2 hbox_job "gb-$cyc-$gk" 18G 1h $g $sels --no-run --message-format=json-render-diagnostics
      local brc=$RC k kid
      printf 'group\t%s\t%s\n' "$gk" "$brc" >> "$ST/pb.$cyc"; progress "$cyc"
      for k in $(awk -F'\t' -v g="$g" '$1==g{print $2}' "$ST/groups.$cyc" | tr ' ' '\001'); do
        k=$(tr '\001' ' ' <<< "$k"); kid=$(printf '%s' "$k" | md5 -q | cut -c1-8)
        exes_for "$ST/logs/gb-$cyc-$gk.log" "$k" > "$ST/exes.$kid"
        echo "$brc" > "$ST/buildrc.$kid"; echo "gb-$cyc-$gk" > "$ST/buildlog.$kid"
        # One failing target stops cargo for the crate: then each gated target builds alone, so
        # one red target does not hold back the crate's other gates.
        if [ "$brc" != 0 ] && [ -n "$sels" ] && [ "$(wc -w <<< "$sels")" -gt 1 ]; then
          # shellcheck disable=SC2086
          JOB_TARGET=$2 hbox_job "gb-$cyc-$kid" 18G 1h $k --no-run --message-format=json-render-diagnostics
          exes_for "$ST/logs/gb-$cyc-$kid.log" "$k" > "$ST/exes.$kid"
          echo "$RC" > "$ST/buildrc.$kid"; echo "gb-$cyc-$kid" > "$ST/buildlog.$kid"
          printf 'target\t%s\t%s\n' "$kid" "$RC" >> "$ST/pb.$cyc"; progress "$cyc"
        fi
      done
    done
  }
  build_family a "$TT" & local pa=$!
  build_family b "$TT-b" & local pb=$!
  wait "$pa" "$pb"
}

gate_cmd() { # gid -> the bash snippet that runs its executables on hbox
  local gid=$1 kid crate dir e script
  IFS=$'\t' read -r lane crate target features filters class env args <<< "$(gget "$gid" line)"
  kid=$(printf '%s' "$(gget "$gid" key)" | md5 -q | cut -c1-8)
  case "$crate" in path:*) dir=${crate#path:} ;; *) dir=$(crate_dir_rel "$crate") ;; esac
  [ "$filters" = - ] && filters=""; [ "$env" = - ] && env=""; [ "$args" = - ] && args=""
  script="cd $W/$dir; rc=0; n=0"
  for e in $(cat "$ST/exes.$kid"); do
    script="$script; echo ==== $e; env CARGO_MANIFEST_DIR=$W/$dir CARGO_PKG_NAME=${crate##*[:/]} $env $e $filters $args || rc=\$?"
  done
  echo "$script; exit \$rc"
}

gate_result() { # gid cycle logid rc peak
  local gid=$1 cyc=$2 lid=$3 rc=$4 peak=$5 st
  if [ "$rc" = 0 ]; then st=green; elif [ "$rc" = 124 ]; then st=timeout; else st=red; fi
  [ "$st" = green ] && ! grep -qE '^running [1-9]' "$ST/logs/$lid.log" && st=no-tests-matched
  local was; was=$(gget "$gid" status)
  gset "$gid" status "$st"; gset "$gid" cycle "$cyc"; gset "$gid" log "$ST/logs/$lid.log"; gset "$gid" peak "$peak"; gset "$gid" stale 0
  gset "$gid" note "$(grep -E '^test result:' "$ST/logs/$lid.log" | head -3 | tr '\n' ' ')"
  if [ "$st" != green ] && [ "$st" != "$was" ]; then
    IFS=$'\t' read -r lane _ <<< "$(gget "$gid" line)"
    "${XBUS[@]}" send "$ME" "$lane" "gate $st at cycle $cyc: $(gget "$gid" line | tr '\t' ' '). $(grep -E '^failures:|^    [A-Za-z0-9_:]+$|panicked at|^test result:' "$ST/logs/$lid.log" | head -12 | tr '\n' ' ') log: $ST/logs/$lid.log" > /dev/null
  fi
}

gate_runs() { # cycle
  local cyc=$1 gid kid running=0 rc
  for gid in $(cat "$ST/run.$cyc"); do
    kid=$(printf '%s' "$(gget "$gid" key)" | md5 -q | cut -c1-8)
    local blog; blog=$ST/logs/$(cat "$ST/buildlog.$kid" 2>/dev/null).log
    if [ ! -f "$ST/buildrc.$kid" ]; then   # not built this cycle (cut off): stays stale
      gset "$gid" note "not built in cycle $cyc; next cycle"; echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    if [ "$(cat "$ST/buildrc.$kid")" != 0 ] && grep -q 'cannot update the lock file' "$blog" 2>/dev/null; then
      gset "$gid" note "build refused for Cargo.lock drift at $cyc; lock resolved, rebuilt next cycle"
      touch "$ST/lock-retry.$cyc"; echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    if [ "$(cat "$ST/buildrc.$kid")" != 0 ] || [ ! -s "$ST/exes.$kid" ]; then
      local was; was=$(gget "$gid" status)
      gset "$gid" status build-red; gset "$gid" cycle "$cyc"; gset "$gid" log "$blog"
      # a compile error waits for a change to the crate; a timeout, kill or lost connection retries
      case "$(cat "$ST/buildrc.$kid")" in 124|137|255) ;; *) gset "$gid" stale 0 ;; esac
      gset "$gid" note "$(grep -vE '^\{' "$blog" | grep -E '^error' | head -3 | tr '\n' ' ')"
      if [ "$was" != build-red ]; then
        IFS=$'\t' read -r lane _ <<< "$(gget "$gid" line)"
        "${XBUS[@]}" send "$ME" "$lane" "gate build-red at cycle $cyc: $(gget "$gid" line | tr '\t' ' '). $(grep -vE '^\{' "$blog" | grep -E '^error|^ *--> ' | head -8 | tr '\n' ' ') log: $blog" > /dev/null
      fi
      echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    if [ "$(cut -f6 <<< "$(gget "$gid" line)")" = heavy ]; then
      gset "$gid" heavy-pending "$cyc"; cp "$ST/exes.$kid" "$GS/$gid/exes"; gset "$gid" cmd "$(gate_cmd "$gid")"
      echo "$gid" >> "$ST/pr.$cyc"; continue
    fi
    (
      JOB_TARGET=$TT hbox_job "gr-$cyc-$gid" 6G 20m bash -c "$(gate_cmd "$gid")"
      if cap_stop "$RC" "$ST/logs/gr-$cyc-$gid.log.oom"; then
        gset "$gid" heavy-pending "$cyc"; cp "$ST/exes.$kid" "$GS/$gid/exes"; gset "$gid" cmd "$(gate_cmd "$gid")"; gset "$gid" note "passed 6 GB; runs on the big worker"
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

heavy_gates() { # in the big worker: run pending heavy gates, newest cycle's build, one at a time
  local gid
  for gid in $(ls "$GS" 2>/dev/null); do
    [ -n "$(gget "$gid" heavy-pending)" ] || continue
    local cyc; cyc=$(gget "$gid" heavy-pending); rm -f "$GS/$gid/heavy-pending"
    hbox_job "gh-$cyc-$gid" 32G 3h bash -c "$(gget "$gid" cmd)"
    gate_result "$gid" "$cyc" "gh-$cyc-$gid" "$RC" "$PEAK"
    return 0
  done
  return 1
}

# A gate due to run again (stale) shows "stale", with its last verdict beside it; a blocked gate
# stays "blocked" (it is stale until its crate compiles).
gate_shown() { # gid
  local st; st=$(gget "$1" status)
  if [ "$(gget "$1" stale)" = 1 ] && [ "$st" != blocked ]; then echo "stale (last ${st:-none})"; else echo "${st:-none}"; fi
}

write_verdict() { # cycle loop-id seconds
  local cyc=$1 lid=$2 secs=$3 gid st lane
  {
    echo "TREE VERDICT, cycle $cyc (synced $(date -r "$ST/last-sync" '+%H:%M:%S'), cycle took ${secs} s)"
    echo "The cycle running now: $ST/progress.txt"
    echo "Gates: $(for gid in $(ls "$GS"); do [ -f "$GS/$gid/line" ] && grep -qxF "$(gget "$gid" line)" <(gate_lines) && gate_shown "$gid" | cut -d' ' -f1; done | sort | uniq -c | awk '{printf "%s %s, ", $1, $2}' | sed 's/, $//')"
    echo
    echo "Workspace check: $(head -1 "$ST/latest-errors.txt" | sed 's/^workspace check [^:]*: //')"
    sed -n '3,400p' "$ST/latest-errors.txt"
    echo
    echo "Standalone workspaces (cargo check --all-targets of their own manifest):"
    for f in "$ST"/standalone/*.status; do [ -f "$f" ] && printf '  %-48s %s\n' "$(basename "$f" .status | tr _ /)" "$(cat "$f")"; done
    echo
    echo "Gates (lane, crate, target, filters: status at cycle; note):"
    for gid in $(ls "$GS"); do
      [ -f "$GS/$gid/line" ] || continue
      grep -qxF "$(gget "$gid" line)" <(gate_lines) || continue
      printf '%s\t%s@%s\t%s%s\n' "$(cut -f1-5 <<< "$(gget "$gid" line)" | tr '\t' ' ' | sed 's/ - / /g')" "$(gate_shown "$gid")" "$(gget "$gid" cycle)" \
        "$( [ -n "$(gget "$gid" heavy-pending)" ] && echo "heavy run pending; " )" "$(gget "$gid" note)"
    done | sort
    echo
    echo "Uncommitted files by lane (count, oldest age):"
    uncommitted_by_lane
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

commit_nudges() { # cycle: a lane whose files all sit in crates that check green and whose gates are green
  local cyc=$1 lane files bad gid
  for lane in $(cut -f1 "$ST/uncommitted.tsv" | sort -u); do
    [ "$lane" = unowned ] && continue
    files=$(awk -F'\t' -v l="$lane" '$1==l{print $2}' "$ST/uncommitted.tsv")
    bad=0
    grep -q "^== $lane\$" "$ST/latest-errors.txt" && bad=1
    for gid in $(ls "$GS"); do
      [ "$(cut -f1 <<< "$(gget "$gid" line)")" = "$lane" ] || continue
      grep -qxF "$(gget "$gid" line)" <(gate_lines) || continue
      case "$(gget "$gid" status)" in green) ;; *) bad=1 ;; esac
      [ "$(gget "$gid" stale)" = 1 ] && bad=1
    done
    [ "$bad" = 0 ] || continue
    local sig; sig=$(printf '%s' "$files" | md5 -q)
    [ "$(cat "$ST/nudged.$lane" 2>/dev/null)" = "$sig" ] && continue
    echo "$sig" > "$ST/nudged.$lane"
    "${XBUS[@]}" send "$ME" "$lane" "cycle $cyc: your files check green and your gates are green. Commit them now, by path: $(printf '%s' "$files" | head -c 1200 | tr '\n' ' ')" > /dev/null
  done
}

next_requests() { # print "from<TAB>text" for bus messages to integrator after our offset
  [ -f "$ST/bus-offset" ] || stat -f %z "$BUSFILE" > "$ST/bus-offset"
  # Complete lines only: the offset advances to the last newline read.
  node -e '
    const fs = require("fs"); const [bus, offFile] = process.argv.slice(1);
    let off = Number(fs.readFileSync(offFile, "utf8")) || 0;
    const size = fs.statSync(bus).size; if (size < off) off = 0;
    const buf = Buffer.alloc(size - off); const fd = fs.openSync(bus, "r");
    fs.readSync(fd, buf, 0, buf.length, off); fs.closeSync(fd);
    const end = buf.lastIndexOf(10); if (end < 0) process.exit(0);
    for (const line of buf.subarray(0, end).toString("utf8").split("\n")) {
      if (!line.trim()) continue;
      let e; try { e = JSON.parse(line); } catch { continue; }
      if ((e.type === "msg" || e.type === "ask") && e.to === "integrator" && e.from !== "integrator")
        console.log(e.from + "\t" + String(e.text).replace(/\s+/g, " ").trim());
    }
    fs.writeFileSync(offFile, String(off + end + 1));' "$BUSFILE" "$ST/bus-offset"
}

serve() { # intake and queue file; the workers run beside it in the same process group
  log "serve started"
  [ -f "$ST/owners.tsv" ] || cp "$REPO/scripts/integrator-owners.tsv" "$ST/owners.tsv" 2>/dev/null || : > "$ST/owners.tsv"
  mkdir -p "$JOBS"
  crate_map
  # A restart leaves claims of jobs that no worker holds now: put them back in line.
  rmdir "$ST/sync.lock" 2>/dev/null
  local j
  for j in $(ls "$JOBS"); do
    case "$(jf "$j" state)" in
      building) rmdir "$JOBS/$j/claim.build" 2>/dev/null; jset "$j" state queued ;;
      running) rmdir "$JOBS/$j"/claim.* 2>/dev/null
               case "$(jf "$j" kind)" in check|lean) jset "$j" state queued ;; *) jset "$j" state ready ;; esac ;;
    esac
  done
  local w
  for w in checker builder runner big; do :; done
  converge >> "$ST/serve.out" 2>&1 &
  builder a "$TT" >> "$ST/serve.out" 2>&1 &      # the door: one-off runs and examples
  builder b "$TT-b" >> "$ST/serve.out" 2>&1 &
  WORKER=runner-1 runner >> "$ST/serve.out" 2>&1 &
  big >> "$ST/serve.out" 2>&1 &
  touch "$ST/serve-started"
  while :; do
    take_requests
    write_queue
    stall_watch
    sleep 3
  done
}

stats() { # median turnaround (queued -> done) by kind and class, over finished jobs
  local k
  for k in "check light" "test light" "run light" "test heavy" "lean light"; do
    set -- $k
    for j in $(ls "$JOBS" 2>/dev/null); do
      [ "$(jf "$j" state)" = done ] && [ "$(jf "$j" kind)" = "$1" ] && [ "$(jf "$j" class)" = "$2" ] || continue
      echo $(( $(jf "$j" t_done) - $(jf "$j" t_queued) ))
    done | sort -n | awk -v k="$k" '{a[NR]=$1} END {if (NR) printf "%s: %d done, median %d s, max %d s\n", k, NR, a[int((NR+1)/2)], a[NR]}'
  done
}

case "${1:-}" in
  serve) serve ;;
  start)
    if kill -0 "$(cat "$ST/serve.pid" 2>/dev/null)" 2>/dev/null; then echo "already running"; exit 0; fi
    set -m
    nohup timeout 12h bash "$0" serve >> "$ST/serve.out" 2>&1 < /dev/null &
    echo $! > "$ST/serve.pid"
    echo "started, pid $(cat "$ST/serve.pid")" ;;
  status)
    echo "service pid $(cat "$ST/serve.pid" 2>/dev/null) $(kill -0 "$(cat "$ST/serve.pid" 2>/dev/null)" 2>/dev/null && echo running || echo stopped)"
    head -2 "$ST/latest-errors.txt" 2>/dev/null
    grep -c ':[0-9]*:[0-9]*: error' "$ST/latest-errors.txt" 2>/dev/null | sed 's/^/errors: /'
    sed -n '3,200p' "$ST/queue.txt" 2>/dev/null | grep -c . | sed 's/^/open jobs: /'
    stats
    tail -5 "$ST/serve.log" 2>/dev/null ;;
  stop) kill -- -"$(cat "$ST/serve.pid")" ;;
  enqueue) shift; mkdir -p "$JOBS"; new_job "$@" ;;   # enqueue <from> check|test|run|lean <words...>
  stats) stats ;;
  parse) crate_map; parse_request "$2" ;;    # parse "<request text>": show the jobs it makes
  *) sed -n '2,32p' "$0"; exit 2 ;;
esac

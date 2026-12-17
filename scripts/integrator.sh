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

# Run a command on hbox detached; wait for it; copy its log back. Sets RC and PEAK (MiB).
# hbox_job <id> <memcap> <time limit> <command words...>
hbox_job() {
  local id=$1 cap=$2 tl=$3; shift 3
  local cmd q
  printf -v q '%q ' "$@"
  cmd="cd $W
export CARGO_TARGET_DIR=${JOB_TARGET:-$T} CARGO_TERM_COLOR=never
SWARM_MEM_MAX=$cap swarm-build bash -c 'cg=/sys/fs/cgroup\$(cut -d: -f3 /proc/self/cgroup); $q; rc=\$?; cat \$cg/memory.peak > $L/$id.peak 2>/dev/null; grep oom_kill \$cg/memory.events > $L/$id.oom 2>/dev/null; exit \$rc'"
  printf '%s\n' "$cmd" | "${SSH[@]}" "cat > $L/$id.sh" || { RC=255; PEAK=0; return; }
  "${SSH[@]}" "cd $L && nohup setsid bash -c 'timeout $tl bash $id.sh > $id.log 2>&1 < /dev/null; echo \$? > $id.rc' > /dev/null 2>&1 < /dev/null & echo \$! > $id.pid" \
    || { RC=255; PEAK=0; return; }
  while ! "${SSH[@]}" "test -f $L/$id.rc" 2>/dev/null; do sleep 4; done
  RC=$("${SSH[@]}" "cat $L/$id.rc")
  PEAK=$(( $("${SSH[@]}" "cat $L/$id.peak 2>/dev/null || echo 0") / 1048576 ))
  scp -q "hbox:$L/$id.log" "$ST/logs/$id.log" 2>/dev/null
  scp -q "hbox:$L/$id.oom" "$ST/logs/$id.log.oom" 2>/dev/null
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
      if (verb === "check" || verb === "build") {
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
        let pkg = [], ex = null, args = [];
        for (let i = 0; i < w.length; i++) {
          const t = w[i];
          if (!ex && t === "-p") { pkg = ["-p", w[++i]]; continue; }
          if (!ex && t === "--example") { ex = w[++i]; continue; }
          if (!ex) { ex = t; continue; }
          if (t !== "--") args.push(t);
        }
        if (!ex) { out.push("MANUAL"); continue; }
        out.push("heavy\t" + [...pre, "cargo", "run", "--locked", "--profile", "test", ...pkg, "--example", ex, "--", ...args].join(" "));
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
      case "$kind" in heavy) kind=$(awk '{print $2}' <<< "$words"); [ "$kind" = test ] || [ "$kind" = run ] || kind=$( [[ "$words" == *" test "* ]] && echo test || echo run) ;; esac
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
  w=${w%% -- *}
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
    j=$(fair_next "$( (jobs_in queued test; jobs_in queued run) | sort | while read -r x; do in_family "$x" "$fam" && echo "$x"; done)")
    if [ -z "$j" ] || ! claim "$j" build; then sleep 3; continue; fi
    k=$(build_key "$(jf "$j" words)")
    batch=("$j")
    for g in $(jobs_in queued test; jobs_in queued run); do
      [ "$g" != "$j" ] && [ "$(build_key "$(jf "$g" words)")" = "$k" ] && claim "$g" build && batch+=("$g")
    done
    for g in "${batch[@]}"; do
      jset "$g" state building; date +%s > "$JOBS/$g/t_start"
      words=$(jf "$g" words); post=""; envs=""
      [[ "$words" == *" -- "* ]] && post=${words#* -- }
      [[ "$words" == env\ * ]] && envs=$(sed -E 's/^env ((([A-Z0-9_]+=[^ ]+) )+)cargo.*/\1/' <<< "$words")
      echo "$post" > "$JOBS/$g/args"; echo "$envs" > "$JOBS/$g/env"
    done
    [ $(( $(date +%s) - $(stat -f %m "$ST/last-sync" 2>/dev/null || echo 0) )) -ge 60 ] && sync_tree > /dev/null
    if [ "$(jf "$j" kind)" = run ]; then pre=$(sed -E 's/^cargo run /cargo build /' <<< "$k"); else pre="$k --no-run"; fi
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

finish_run() { # job id
  local j=$1 status
  if [ "$RC" = 0 ]; then status=ok; elif [ "$RC" = 124 ]; then status=timeout; else status=fail; fi
  # A filter that matched nothing is not a pass.
  [ "$(jf "$j" kind)" = test ] && [ "$status" = ok ] && ! grep -qE '^running [1-9]' "$ST/logs/r-$j.log" && status=no-tests-matched
  {
    echo "$(jf "$j" from): $(jf "$j" words) -> $status (rc $RC, build $(jf "$j" build_s) s, run $(( $(date +%s) - $(cat "$JOBS/$j/t_run") )) s, run peak ${PEAK} MiB, class $(jf "$j" class))"
    echo "log: $ST/logs/r-$j.log (build: $ST/logs/b-$j.log)"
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
    if [ "$RC" = 137 ] || grep -q 'oom_kill [1-9]' "$ST/logs/r-$j.log.oom" 2>/dev/null; then
      log "runner: $j hit 6 GB; to the big worker"
      jset "$j" class heavy; jset "$j" state ready; rmdir "$JOBS/$j/claim.run" 2>/dev/null
      "${XBUS[@]}" send "$ME" "$(jf "$j" from)" "$j passed 6 GB on a light runner; it runs again on the big worker (one heavy job at a time, see $ST/queue.txt)" > /dev/null
      continue
    fi
    finish_run "$j"
  done
}

big() { # heavy runs (32 GB, 3 hours) and Lean builds, one at a time
  local j words dir
  while :; do
    j=$( (jobs_in ready "" heavy; jobs_in queued lean) | sort | head -1)
    if [ -z "$j" ] || ! claim "$j" big; then sleep 3; continue; fi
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
      if (e.type === "msg" && e.to === "integrator" && e.from !== "integrator")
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
  checker >> "$ST/serve.out" 2>&1 &
  builder a "$TT" >> "$ST/serve.out" 2>&1 &
  builder b "$TT-b" >> "$ST/serve.out" 2>&1 &
  WORKER=runner-1 runner >> "$ST/serve.out" 2>&1 &
  WORKER=runner-2 runner >> "$ST/serve.out" 2>&1 &
  big >> "$ST/serve.out" 2>&1 &
  while :; do
    take_requests
    write_queue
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

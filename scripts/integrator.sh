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
L=$H/logs/rust
SSH=(ssh -o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 hbox)
LOOP_EVERY=${INTEGRATOR_LOOP_S:-180}
EXCLUDES=(--exclude .git/ --exclude target/ --exclude .lake/ --exclude node_modules/ --exclude .venv/
  --exclude __pycache__/ --exclude build/ --exclude /output/ --exclude /tmp/ --exclude /work/
  --exclude '*.gguf' --exclude '*.safetensors' --exclude .DS_Store)
mkdir -p "$ST/logs"

log() { printf '%s %s\n' "$(date '+%H:%M:%S')" "$*" >> "$ST/serve.log"; }

# Sync the working tree; print how many entries changed.
sync_tree() {
  "${SSH[@]}" "mkdir -p $W $T $L" || return 1
  rsync -rlc --no-times --delete --itemize-changes "${EXCLUDES[@]}" \
    -e "ssh -o ConnectTimeout=10 -o ServerAliveInterval=15" "$REPO/" "hbox:$W/" 2>> "$ST/serve.log" \
    | grep -c '^[<>ch*]' || true
}

# Run a command on hbox detached; wait for it; copy its log back. Sets RC and PEAK (MiB).
# hbox_job <id> <memcap> <time limit> <command words...>
hbox_job() {
  local id=$1 cap=$2 tl=$3; shift 3
  local cmd q
  printf -v q '%q ' "$@"
  cmd="cd $W
export CARGO_TARGET_DIR=$T CARGO_TERM_COLOR=never
SWARM_MEM_MAX=$cap swarm-build bash -c 'cg=/sys/fs/cgroup\$(cut -d: -f3 /proc/self/cgroup); $q; rc=\$?; cat \$cg/memory.peak > $L/$id.peak 2>/dev/null; exit \$rc'"
  printf '%s\n' "$cmd" | "${SSH[@]}" "cat > $L/$id.sh" || { RC=255; PEAK=0; return; }
  "${SSH[@]}" "cd $L && nohup setsid bash -c 'timeout $tl bash $id.sh > $id.log 2>&1 < /dev/null; echo \$? > $id.rc' > /dev/null 2>&1 < /dev/null & echo \$! > $id.pid" \
    || { RC=255; PEAK=0; return; }
  echo "$id" > "$ST/running"
  while ! "${SSH[@]}" "test -f $L/$id.rc" 2>/dev/null; do sleep 5; done
  RC=$("${SSH[@]}" "cat $L/$id.rc")
  PEAK=$(( $("${SSH[@]}" "cat $L/$id.peak 2>/dev/null || echo 0") / 1048576 ))
  scp -q "hbox:$L/$id.log" "$ST/logs/$id.log" 2>/dev/null
  rm -f "$ST/running"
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
  hbox_job "$id" 32G 1h cargo check --locked --workspace --all-targets --keep-going --message-format=short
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
  date +%s > "$ST/last-loop"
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
    let text = process.argv[1];
    const out = [];
    const ENV = /^(?:[A-Z0-9_]*_THREADS|RUST_LOG|RUST_BACKTRACE|RUST_MIN_STACK|DSIG_[A-Z0-9_]+|PANZK_[A-Z0-9_]+)=[^\s]+$/;
    const SAFE = /^[A-Za-z0-9_.,:=\/+@%-]+$/;
    const TESTARGS = new Set(["--nocapture", "--ignored", "--include-ignored", "--exact", "--show-output"]);
    const TARGETFLAGS = new Set(["--test", "--example", "--bin", "--bench"]);
    // An embedded explicit cargo command wins.
    const m = text.match(/\bcargo (check|test|run|build|bench|tree)\b[^;()]*/);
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
          if (t.startsWith("-")) { flags.push(t); if (["--features", "--test", "--bin", "--example", "--target"].includes(t)) flags.push(w[++i]); continue; }
          if (crates.has(t)) ps.push(t); else { if (!ps.length) out.push("MANUAL"); break; }   // prose follows
        }
        if (!ps.length) continue;
        if (!flags.some(f => /^--(lib|bins?|tests?|examples?|benches|all-targets)$/.test(f))) flags.push("--all-targets");
        out.push("check\t" + [...pre, "cargo", verb, "--locked", ...ps.flatMap(p => ["-p", p]), ...flags, "--keep-going", "--message-format=short"].join(" "));
      } else if (verb === "test") {
        let crate = null, sel = [], filters = [], targs = [], flags = [], after = false;
        for (let i = 0; i < w.length; i++) {
          const t = w[i];
          if (t === "--") { after = true; continue; }
          if (t === "-p") { crate = w[++i]; continue; }
          if (!crate && crates.has(t)) { crate = t; continue; }
          if (TESTARGS.has(t) || /^--test-threads=\d+$/.test(t)) { targs.push(t); continue; }
          if (after) { (t.startsWith("-") ? targs : filters).push(t); continue; }
          if (t === "lib" || t === "--lib") { sel = ["--lib"]; continue; }
          if (TARGETFLAGS.has(t)) { sel = [t, w[++i]]; continue; }
          if (t === "--features" || t === "--profile") { flags.push(t, w[++i]); continue; }
          if (t === "--release") { flags.push(t); continue; }
          if (!sel.length && crate && fs.existsSync(crates.get(crate) + "/tests/" + t + ".rs")) { sel = ["--test", t]; continue; }
          if (t.startsWith("-")) { out.push("MANUAL"); crate = null; break; }
          filters.push(t);
        }
        if (!crate) { out.push("MANUAL"); continue; }
        if (!sel.length && !filters.length) { out.push("MANUAL"); continue; }   // never a whole crate suite
        out.push("heavy\t" + [...pre, "cargo", "test", "--locked", "-p", crate, ...sel, ...flags, "--", ...filters, ...targs].join(" "));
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
    console.log(out.join("\n"));' "$1" "$ST/crates.tsv"
}

# Queue: one file per job in $ST/queue, named <stamp>-<kind>-<from>, holding the command.
enqueue() { # from kind words...
  local from=$1 kind=$2; shift 2
  mkdir -p "$ST/queue"
  printf '%s\n' "$*" > "$ST/queue/$(date +%s%N | cut -c1-13)-$kind-$from"
}

take_requests() {
  local from text line kind words n
  while IFS=$'\t' read -r from text; do
    [ -z "$from" ] && continue
    n=0
    while IFS= read -r line; do
      if [ "$line" = MANUAL ]; then
        printf '%s\t%s\t%s\n' "$(date '+%H:%M:%S')" "$from" "$text" >> "$ST/manual.txt"
        "${XBUS[@]}" send "$ME" "$from" "received; part of it is not in the request grammar, so the integrator will translate it by hand. Grammar: check <crate>... [cargo flags] | test <crate> [lib|<test target>|--example X|--bin X] <filter>... [-- test args] [VAR=value] | run [-p crate] <example> [args] | an explicit cargo command" > /dev/null
        continue
      fi
      kind=${line%%$'\t'*}; words=${line#*$'\t'}
      enqueue "$from" "$kind" "$words"; n=$((n + 1))
      "${XBUS[@]}" send "$ME" "$from" "queued: $words" > /dev/null
    done < <(parse_request "$text")
    log "request from $from: $n job(s): $text"
  done < <(next_requests)
}

run_job() { # job file
  local f=$1 base from kind words id cap tl status t0 summary
  base=${f##*/}; kind=$(cut -d- -f2 <<< "$base"); from=${base#*-*-}
  words=$(cat "$f")
  id=req-$(date +%Y%m%d-%H%M%S)-$from
  cap=24G; tl=1h
  [ "$kind" = heavy ] && { cap=${INTEGRATOR_HEAVY_CAP:-48G}; tl=3h; }
  log "job $id ($kind) for $from: $words"
  "${XBUS[@]}" send "$ME" "$from" "started $id: $words (hbox, cap $cap)" > /dev/null
  t0=$(date +%s)
  # shellcheck disable=SC2086
  hbox_job "$id" "$cap" "$tl" $words
  rm -f "$f"
  if [ "$RC" = 0 ]; then status=ok; elif [ "$RC" = 124 ]; then status=timeout; else status=fail; fi
  {
    echo "$from: $words -> $status (rc $RC, wall $(( $(date +%s) - t0 )) s, peak ${PEAK} MiB)"
    echo "log: $ST/logs/$id.log (hbox $L/$id.log)"
    errors_of "$ST/logs/$id.log" | head -40
    grep -E '^test result:|^failures:|^    [A-Za-z0-9_:]+$|panicked at|^error: test failed' "$ST/logs/$id.log" | head -40
  } > "$ST/logs/$id.summary"
  summary=$(head -c 1800 "$ST/logs/$id.summary" | tr '\n' ' ')
  "${XBUS[@]}" send "$ME" "$from" "$summary" > /dev/null
  "${XBUS[@]}" publish-build --status "$status" --repo "$from" --file "$ST/logs/$id.summary" > /dev/null
  # The same command queued by others, against the same sync, gets the same answer.
  local g o
  for g in "$ST"/queue/*; do
    [ -f "$g" ] && [ "$(cat "$g")" = "$words" ] || continue
    o=${g##*/}; o=${o#*-*-}
    "${XBUS[@]}" send "$ME" "$o" "(same command as $from's, one run) $summary" > /dev/null
    "${XBUS[@]}" publish-build --status "$status" --repo "$o" --file "$ST/logs/$id.summary" > /dev/null
    rm -f "$g"
  done
  [ "$status" = fail ] && grep -q 'could not compile' "$ST/logs/$id.log" && echo 1 > "$ST/dirty"
}

next_job() { # checks before heavy jobs, oldest first
  ls "$ST/queue" 2>/dev/null | awk -F- '{print ($2=="check"?0:1) "\t" $0}' | sort | head -1 | cut -f2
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

serve() {
  log "serve started"
  [ -f "$ST/owners.tsv" ] || cp "$REPO/scripts/integrator-owners.tsv" "$ST/owners.tsv" 2>/dev/null || : > "$ST/owners.tsv"
  crate_map
  local last changed job synced=0 me
  me=$(stat -f %m "$0")
  while :; do
    # A new version of this script takes over between jobs, under the same PID.
    [ "$(stat -f %m "$0")" != "$me" ] && { log "script changed; re-exec"; exec bash "$0" serve; }
    take_requests
    job=$(next_job)
    last=$(cat "$ST/last-loop" 2>/dev/null || echo 0)
    # Order: queued checks, then the workspace loop when due, then tests and runs.
    if [ $(( $(date +%s) - last )) -ge "$LOOP_EVERY" ] && { [ -z "$job" ] || [ "$(cut -d- -f2 <<< "$job")" != check ]; }; then
      changed=$(sync_tree); synced=$(date +%s)
      if [ "${changed:-0}" -gt 0 ] || [ -f "$ST/dirty" ] || [ "$last" = 0 ]; then
        rm -f "$ST/dirty"
        log "sync: $changed change(s); workspace check"
        workspace_loop
      else
        date +%s > "$ST/last-loop"
      fi
      continue
    fi
    if [ -n "$job" ]; then
      if [ $(( $(date +%s) - synced )) -ge 60 ]; then   # jobs see edits at most a minute old
        changed=$(sync_tree); log "sync before job: $changed change(s)"
        [ "${changed:-0}" -gt 0 ] && echo 1 > "$ST/dirty"
        synced=$(date +%s)
      fi
      run_job "$ST/queue/$job"
      continue
    fi
    sleep 5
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
    [ -f "$ST/running" ] && echo "running job: $(cat "$ST/running")"
    head -2 "$ST/latest-errors.txt" 2>/dev/null
    grep -c ':[0-9]*:[0-9]*: error' "$ST/latest-errors.txt" 2>/dev/null | sed 's/^/errors: /'
    echo "queue: $(ls "$ST/queue" 2>/dev/null | wc -l | tr -d ' ') job(s); manual: $(cat "$ST/manual.txt" 2>/dev/null | wc -l | tr -d ' ')"
    tail -5 "$ST/serve.log" 2>/dev/null ;;
  stop) kill -- -"$(cat "$ST/serve.pid")" ;;
  enqueue) shift; enqueue "$@" ;;            # enqueue <from> check|heavy <command words...>
  parse) crate_map; parse_request "$2" ;;    # parse "<request text>": show the jobs it makes
  *) sed -n '2,32p' "$0"; exit 2 ;;
esac

#!/usr/bin/env bash
# Whole-tree verdict on hbox: every Lean project built as a project (`lake build`), the Rust
# workspace and the standalone workspaces typechecked with all targets, the wasm crates the web
# app builds typechecked for their target, then scripts/fast_gate.sh. One command from the Mac:
#
#   scripts/hbox_verdict.sh [--rev <rev>] [--with <path>]... [--overlay <dir>]... [--wait] [selector ...]
#   scripts/hbox_verdict.sh --show [<run>]       print a run's verdict table (default: latest)
#   scripts/hbox_verdict.sh --stop               stop the running verdict by its PID file
#
# Selectors (default: all of them):
#   lean                 every Lean project (a directory with a lakefile), dependencies first
#   lean:<dir>           one project, e.g. lean:panzk/lean
#   read:<dir>           what only a built project shows (scripts/check_lean_spec_lock.py --built): the axioms of its
#                        theorems, hollow statements, theorems about emitted artifacts. Selected with `lean`; a step of
#                        its own, because a finding is no reason to call the build red
#   emit                 scripts/emit-all: the generated artifacts (books, circuits, descriptors,
#                        vectors, wasm) that Git does not hold, written where cargo reads them;
#                        selected with every cargo or gate step
#   cargo                the root workspace, every standalone workspace, the wasm targets, and
#                        each root-workspace crate that has a `vulkan` feature with it on (the
#                        GPU paths, which default features leave out), all targets
#   cargo:workspace | cargo:standalone | cargo:wasm | cargo:vulkan
#   gate                 scripts/fast_gate.sh
#   <path>               a file or directory you changed: selects each Lean project that holds it
#                        or requires (by path, transitively) the project that holds it, and the
#                        cargo steps when it is Rust (.rs, Cargo.toml, Cargo.lock, build inputs)
#
# What it builds is the committed tree at <rev> (default HEAD), never the working tree, so other
# agents' unfinished edits cannot redden it. `--with <path>` lays your working-tree copy of a file
# or directory over that export (a path that no longer exists is removed from it), to check a
# change before you commit it. `--overlay <dir>` lays a directory outside the working tree over the
# export instead: its files, at their repository-relative paths under <dir> (symlinks followed),
# replace the export's, so a change that spans shared files can be checked whole before any of it
# is put where other lanes build. The export is synced by checksum into ONE warm tree,
# hbox:/tank/lanes/dww-integ/src, with each project's .lake kept between runs (Lean reads its
# oleans through the ZFS cache, so the slow disk costs little); the cargo target, which writes many
# small files, is on the nvme at /home/hbox/lanes/dww-integ/target-head. scripts/integrator.py builds
# origin/main in the same tree, under the same claim (run/claim). Keep 60 GB free on the nvme. Each step runs under `swarm-build` with its own memory cap, one step at a time; the run is
# detached (setsid, `timeout`, PID file at /tank/lanes/dww-integ/run/verdict.pid), so it survives
# the Mac losing its connection. Logs: /tank/lanes/dww-integ/logs/<run>/, one file per step, and
# verdict.tsv with one line per step: step, status (green | red | oom | timeout), wall seconds,
# peak memory of the step's cgroup in MiB, log file. A step with status oom was killed at its cap:
# the log ends without Lake's or cargo's own verdict.
#
# Only one verdict runs at a time; a second invocation while one is running refuses to sync.

set -euo pipefail
# HBV_ROOT/HBV_TARGET/HBV_LEAN_MEM name another tree, target or memory cap for the Lean steps.
# HBV_TARGET=/tank/... also puts the cargo target on the slow disk when the nvme is short of room.
D=${HBV_ROOT:-/tank/lanes/dww-integ}
T=${HBV_TARGET:-/home/hbox/lanes/dww-integ/target-head}
LEAN_MEM=${HBV_LEAN_MEM:-48G}
SSH=(ssh -o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=4 hbox)

# ---------------------------------------------------------------------------------------------
# hbox side
# ---------------------------------------------------------------------------------------------

# Lean projects in dependency order; any project not listed is built after these.
LEAN_ORDER=(
  dsig-v2/lean panzk/lean hfhss/lean dragons-breath/lean aikwua/lean
  hfhss/crates/witness-enc/lean dreggference/lean consensus docs activities
  veil
  dsig-v2/lean-real hfhss/lean-real dsig-v2/lean-proximity
)

lean_projects() { # every directory with a lakefile, in LEAN_ORDER first
  local all p seen=" "
  all=$(find . \( -name .lake -o -name target -o -name node_modules -o -name .git \) -prune -o \
          \( -name lakefile.lean -o -name lakefile.toml \) -print | xargs -r -n1 dirname | sed 's#^\./##' | sort -u)
  for p in "${LEAN_ORDER[@]}"; do
    if grep -qx "$p" <<<"$all"; then echo "$p"; seen+="$p "; fi
  done
  for p in $all; do case "$seen" in *" $p "*) ;; *) echo "$p" ;; esac; done
}

# The path dependencies a project's manifest lists (transitive), as repository-relative paths.
lean_path_deps() {
  local p=$1 dir
  [ -f "$p/lake-manifest.json" ] || return 0
  grep -o '"dir": *"[^"]*"' "$p/lake-manifest.json" | sed 's/.*"dir": *"\(.*\)"/\1/' |
    while read -r dir; do (cd "$p/$dir" 2>/dev/null && pwd -P) || true; done |
    while read -r abs; do echo "${abs#"$(pwd -P)/"}"; done
}

# Every lean_lib and lean_exe a project declares, so that the verdict builds each target, not only
# the default ones (a library or tool nothing imports is otherwise never compiled).
lean_targets() {
  local f
  if [ -f "$1/lakefile.toml" ]; then
    awk '/^\[\[lean_(lib|exe)\]\]/{t=1; next} /^\[/{t=0} t && /^name *=/{gsub(/.*= *"|".*/,""); print}' "$1/lakefile.toml"
  elif [ -f "$1/lakefile.lean" ]; then
    grep -oE '^(@\[[a-z_]+\] *)?lean_(lib|exe) +[^ ]+' "$1/lakefile.lean" | awk '{print $NF}' | tr -d '«»'
  fi
}

# The emission jobs a Lake project's own emitters write inside the project. Its modules
# may compare those files with their definitions, Git does not
# hold them, and the sync keeps this tree's old copies: they are emitted before the project builds.
lean_own_artifacts() {
  # The driver is current but a historical export may predate registries.py.
  # Let its own emit-all render the table: name, kind, directory, target, outputs.
  bash scripts/emit-all --list | awk -F'\t' -v p="$1" '!/^#/ && $2 == "lean" && $3 == p {
    n = split($5, o, " "); for (i = 1; i <= n; i++) if (index(o[i], p "/") == 1) { print $1; next } }'
}

vulkan_crates() { # root-workspace crates that have a `vulkan` feature
  cargo metadata --locked --no-deps --format-version 1 2>/dev/null \
    | jq -r '.packages[] | select(.features | has("vulkan")) | .name' | sort
}

standalone_manifests() { # workspaces of their own, or crates the root excludes, that commit a Cargo.lock
  local m excluded
  excluded=$(sed -n '/^exclude = \[/,/^\]/s/^ *"\([^"]*\)".*/\1/p' Cargo.toml)
  for m in $(find . \( -name .lake -o -name target -o -name node_modules -o -name .git \) -prune -o \
               -name Cargo.toml -print | sort); do
    m=${m#./}
    [ "$m" = Cargo.toml ] && continue
    grep -q '^\[workspace\]' "$m" || grep -qxF "$(dirname "$m")" <<<"$excluded" || continue
    [ -f "$(dirname "$m")/Cargo.lock" ] || continue
    case "$m" in dreggference/web/*|*/wasm/Cargo.toml) continue ;; esac   # the wasm step checks these
    echo "$m"
  done
}

# Standalone workspaces that read a checkout this repository does not hold, as "<manifest> <path it
# reads>": where that path is absent the step is reported as skipped, with the path.
EXTERNAL_CHECKOUTS=(
  "consensus/research/cost/Cargo.toml ../breadstuffs/eth-lightclient"
  "dreggference/research/faest/Cargo.toml dreggference/research/faest/adaptor-faest/faest-rs"
)
absent_checkout() { # the path manifest $1 reads outside the repository, if it is not here
  local e m path
  for e in "${EXTERNAL_CHECKOUTS[@]}"; do
    read -r m path <<<"$e"
    if [ "$m" = "$1" ] && [ ! -e "$path" ]; then echo "$path"; fi
  done
}

# Crates that run in the browser (dreggference/web/scripts/build-wasm.sh), as
# "<target> <manifest> [cargo args]". The wallet's module has no imports: getrandom 0.4 ends in its own
# `__getrandom_v03_custom`, behind the cfg its build.sh sets.
WASM_STEPS=(
  "wasm32-unknown-unknown dreggference/web/wallet-ext/wallet-wasm/Cargo.toml --config 'target.wasm32-unknown-unknown.rustflags=[\"--cfg=getrandom_backend=\\\"custom\\\"\"]'"
  "wasm32-unknown-unknown dreggference/web/wallet-ext/prover-wasm/Cargo.toml"
  "wasm32-unknown-unknown dreggference/web/action-gate-wasm/Cargo.toml"
  "wasm32-unknown-unknown consensus/Cargo.toml --features browser-finality --example history_web --example finality_web"
  "wasm32-wasip1 dreggference/web/webgpu-prover/wasm/Cargo.toml"
)

run_step() { # name, memcap, command string (run with bash -c in the source root)
  local name=$1 cap=$2 cmd=$3 log t0 rc status peak cg
  log="$LOGDIR/$(tr '/: ' '___' <<<"$name").log"
  echo "=== $(date -Is) $name (cap $cap): $cmd" | tee -a "$LOGDIR/driver.progress"
  t0=$SECONDS
  rc=0
  # The inner shell records its own cgroup's peak memory and OOM count before it exits.
  SWARM_MEM_MAX=$cap swarm-build bash -c '
    cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
    bash -c "$1"; rc=$?
    cat "$cg/memory.peak" > "$2.peak" 2>/dev/null
    grep -E "^oom_kill " "$cg/memory.events" > "$2.oom" 2>/dev/null
    exit $rc' _ "$cmd" "$log" > "$log" 2>&1 < /dev/null || rc=$?
  peak=$(( $(cat "$log.peak" 2>/dev/null || echo 0) / 1048576 ))
  if [ "$rc" -eq 0 ]; then status=green
  elif [ "$rc" -eq 124 ]; then status=timeout
  elif [ "$rc" -eq 137 ] || grep -q 'oom_kill [1-9]' "$log.oom" 2>/dev/null; then status=oom
  else status=red; fi
  rm -f "$log.peak" "$log.oom"
  printf '%s\t%s\t%d\t%d\t%s\n' "$name" "$status" $((SECONDS - t0)) "$peak" "$(basename "$log")" \
    | tee -a "$LOGDIR/verdict.tsv"
}

on_hbox() {
  LOGDIR=$1; shift
  cd "$D/src"
  export CARGO_TARGET_DIR=$T MATHLIB_CACHE_DIR=$D/cache/mathlib
  mkdir -p "$LOGDIR" "$MATHLIB_CACHE_DIR"
  : > "$LOGDIR/verdict.tsv"
  local sel=("$@") steps=() vk=() p q m t rest own
  [ ${#sel[@]} -eq 0 ] && sel=(lean emit cargo gate)
  mapfile -t projs < <(lean_projects)
  for s in "${sel[@]}"; do
    case "$s" in
      lean) for p in "${projs[@]}"; do steps+=("lean:$p" "read:$p"); done ;;
      lean:*|read:*|emit|gate|cargo:workspace|cargo:standalone|cargo:wasm|cargo:vulkan) steps+=("$s") ;;
      cargo) steps+=(cargo:workspace cargo:standalone cargo:wasm cargo:vulkan) ;;
      *) # a path: the project that holds it and every project that requires that one
        for p in "${projs[@]}"; do
          case "$s/" in "$p"/*) for q in "${projs[@]}"; do
              { [ "$q" = "$p" ] || lean_path_deps "$q" | grep -qx "$p"; } && steps+=("lean:$q"); done ;; esac
        done
        case "$s" in *.rs|*Cargo.toml|Cargo.lock|*/build.rs|*.wprog|*.wprg|*.slbc|*.sembook) steps+=(cargo:workspace cargo:vulkan gate) ;; esac
        [ -d "$s" ] && [ -n "$(find "$s" \( -name '*.rs' -o -name Cargo.toml \) -not -path '*/target/*' -print -quit)" ] \
          && steps+=(cargo:workspace cargo:vulkan gate)
        ;;
    esac
  done
  # Cargo and the gate read the emitted artifacts, which the export does not hold. A caller that has
  # just emitted them (scripts/integrator.py) says so with HBV_EMITTED.
  [ -n "${HBV_EMITTED:-}" ] || ! printf '%s\n' "${steps[@]}" | grep -qE '^(cargo:|gate$)' || steps+=(emit)
  # Keep the selected steps in canonical order, once each.
  local order=() x
  for p in "${projs[@]}"; do order+=("lean:$p" "read:$p"); done
  order+=(emit cargo:workspace cargo:standalone cargo:wasm cargo:vulkan gate)
  for x in "${order[@]}"; do
    printf '%s\n' "${steps[@]}" | grep -qx "$x" || continue
    case "$x" in
      lean:*)
        p=${x#lean:}
        t=$(lean_targets "$p" | tr '\n' ' ')
        # Every module Lake compiles is timed and logged (scripts/lean_budget.sh; traces unchanged).
        # LEAN_NUM_THREADS sizes Lake's own task pool, so it is the number of modules built at once
        # (at 1, a pass built one module at a time: 3 of 18 projects in 100 minutes); each module's
        # lean gets one thread through the budget wrapper (LEAN_MODULE_THREADS).
        budget="eval \"\$(bash scripts/lean_budget.sh env $p $D/cache/lean-budget)\"; export LEAN_BUDGET_LOG=$LOGDIR/lean-budget.tsv LEAN_NUM_THREADS=${HBV_LEAN_THREADS:-8} LEAN_MODULE_THREADS=1;"
        own=$(lean_own_artifacts "$p" | tr '\n' ' ')
        # A failed emit reddens the step but does not hide the project's own build errors.
        [ -z "$own" ] || budget="$budget emitted=0; bash scripts/emit-all $own || emitted=1;"
        if grep -q '"name": *"mathlib"' "$p/lake-manifest.json" 2>/dev/null; then
          run_step "$x" "$LEAN_MEM" "$budget cd $p && lake exe cache get && lake build && lake build $t && { [ ! -f tests/checks.sh ] || bash tests/checks.sh; } && [ \${emitted:-0} = 0 ]"
        else
          run_step "$x" "$LEAN_MEM" "$budget cd $p && lake build && lake build $t && { [ ! -f tests/checks.sh ] || bash tests/checks.sh; } && [ \${emitted:-0} = 0 ]"
        fi ;;
      read:*) run_step "$x" 16G "python3 scripts/check_lean_spec_lock.py --built ${x#read:}" ;;
      emit) run_step emit 48G "bash scripts/emit-all -j 6" ;;
      cargo:workspace) run_step "$x" 32G "cargo check --locked --workspace --all-targets --keep-going" ;;
      cargo:standalone)
        for m in $(standalone_manifests); do
          away=$(absent_checkout "$m")
          if [ -n "$away" ]; then
            printf '%s\t%s\t0\t0\t%s\n' "cargo:$m" "skipped" "reads $away, which is not on hbox" \
              | tee -a "$LOGDIR/verdict.tsv"
          else
            run_step "cargo:$m" 24G "cargo check --locked --all-targets --manifest-path $m"
          fi
        done ;;
      cargo:wasm)
        for t in "${WASM_STEPS[@]}"; do
          read -r tgt m rest <<<"$t"
          if rustup target list --installed | grep -qx "$tgt"; then
            run_step "wasm:$tgt:$m" 24G "cargo check --locked --target $tgt --manifest-path $m $rest"
          else
            printf '%s\t%s\t0\t0\t%s\n' "wasm:$tgt:$m" "skipped" "rust target $tgt not installed on hbox" \
              | tee -a "$LOGDIR/verdict.tsv"
          fi
        done ;;
      cargo:vulkan)
        mapfile -t vk < <(vulkan_crates)
        [ ${#vk[@]} -gt 0 ] || run_step "$x" 1G "echo 'no root-workspace crate with a vulkan feature was listed: cargo metadata or jq failed'; exit 1"
        for m in "${vk[@]}"; do
          run_step "cargo:vulkan:$m" 32G "cargo check --locked --all-targets -p $m --features $m/vulkan"
        done ;;
      gate) run_step gate 32G "bash scripts/fast_gate.sh" ;;
    esac
  done
  echo "=== $(date -Is) done" >> "$LOGDIR/driver.progress"
}

if [ "${1:-}" = --on-hbox ]; then shift; on_hbox "$@"; exit 0; fi

# ---------------------------------------------------------------------------------------------
# Mac side
# ---------------------------------------------------------------------------------------------
cd "$(dirname "$0")/.."
REV=HEAD; WAIT=0; SEL=(); WITH=(); OVERLAY=()
running() { "${SSH[@]}" "test -s $D/run/verdict.pid && kill -0 -- -\$(cat $D/run/verdict.pid) 2>/dev/null"; }
show() { # print a run's rev, verdict table and last progress line
  "${SSH[@]}" "cd $D/logs && r=${1:-\$(ls -1t | head -1)} && echo run \$r: \$(cat \$r/rev 2>/dev/null) \
    && column -t -s \"\$(printf '\\t')\" \$r/verdict.tsv; tail -1 \$r/driver.progress"
}
while [ $# -gt 0 ]; do
  case "$1" in
    --rev) REV=$2; shift 2 ;;
    --wait) WAIT=1; shift ;;
    --with) WITH+=("$2"); shift 2 ;;
    --overlay) [ -d "$2" ] || { echo "hbox_verdict: --overlay $2 is not a directory" >&2; exit 2; }
               OVERLAY+=("$2"); shift 2 ;;
    --show) show "${2:-}"; exit 0 ;;
    --stop) "${SSH[@]}" "kill -- -\$(cat $D/run/verdict.pid)"; exit 0 ;;
    --*) echo "hbox_verdict: unknown option $1" >&2; exit 2 ;;
    *) SEL+=("$1"); shift ;;
  esac
done

# One verdict at a time: a run holds run/claim from here until its driver's PID file is written, and
# the driver's process group after that (two calls a minute apart both passed a PID-file check made
# before the export and rsync, and the second sync overwrote the first run's tree). A claim older
# than 30 minutes with no driver alive is a dead caller's and is taken over.
claim() {
  "${SSH[@]}" "mkdir -p $D/run; if mkdir $D/run/claim 2>/dev/null; then exit 0; fi
    if test -s $D/run/verdict.pid && kill -0 -- -\$(cat $D/run/verdict.pid) 2>/dev/null; then exit 3; fi
    [ \$(( \$(date +%s) - \$(stat -c %Y $D/run/claim) )) -ge 1800 ] && rm -rf $D/run/claim && mkdir $D/run/claim && exit 0
    exit 3"
}
if running || ! claim; then echo "hbox_verdict: a verdict is already running or starting on hbox; see --show" >&2; exit 3; fi
SHA=$(git rev-parse --short "$REV")
RUN=$(date +%Y%m%d-%H%M%S)-$SHA
STAGE=$(mktemp -d "${TMPDIR:-/tmp}/dww-verdict.XXXXXX")
trap 'rm -rf "$STAGE"; "${SSH[@]}" "rmdir $D/run/claim 2>/dev/null" || true' EXIT
git archive --format=tar "$REV" | tar -x -C "$STAGE"
cp -p scripts/hbox_verdict.sh "$STAGE/scripts/hbox_verdict.sh"   # the driver as you have it
for p in ${WITH[@]+"${WITH[@]}"}; do
  if [ -d "$p" ]; then
    mkdir -p "$STAGE/$p"
    rsync -a --delete --exclude target/ --exclude .lake/ "$p/" "$STAGE/$p/"
  elif [ -f "$p" ]; then
    mkdir -p "$STAGE/$(dirname "$p")"; cp -p "$p" "$STAGE/$p"
  else
    rm -rf "${STAGE:?}/$p"
  fi
done
for o in ${OVERLAY[@]+"${OVERLAY[@]}"}; do
  rsync -rlL --exclude target/ --exclude .lake/ "$o/" "$STAGE/"
done
"${SSH[@]}" "mkdir -p $D/src $D/run $D/logs/$RUN $T"
# Checksums decide what changed; files that did not change keep their timestamps, so cargo and
# Lake rebuild only what differs. Build outputs (.lake, target) are never deleted, nor are the
# emitted artifacts (scripts/emit-all --outputs), which the emit step brings up to date.
PROTECT=()
# Stop before rsync --delete if the output inventory could not be read.
if ! outputs=$(bash "$STAGE/scripts/emit-all" --outputs); then
  echo "hbox_verdict: could not read the output inventory" >&2
  exit 2
fi
[ -n "$outputs" ] || { echo "hbox_verdict: empty output inventory" >&2; exit 2; }
while read -r o; do
  case $o in */) PROTECT+=(--filter "P /${o}*") ;; *) PROTECT+=(--filter "P /$o") ;; esac
done <<< "$outputs"
rsync -rlc --no-times --delete --exclude .lake/ --exclude /target/ ${PROTECT[@]+"${PROTECT[@]}"} \
  -e "ssh -o ServerAliveInterval=15" "$STAGE/" "hbox:$D/src/"
# Only nohup is backgrounded (`cd X && nohup ... &` would leave a subshell holding ssh's channel
# until the run ends, and $! would name that subshell instead of timeout, the group leader).
"${SSH[@]}" "cd $D/src || exit 1; nohup setsid env HBV_ROOT=$D HBV_TARGET=$T HBV_LEAN_MEM=$LEAN_MEM timeout 8h bash scripts/hbox_verdict.sh --on-hbox $D/logs/$RUN ${SEL[*]+${SEL[*]}} > $D/logs/$RUN/driver.log 2>&1 < /dev/null & echo \$! > $D/run/verdict.pid; rmdir $D/run/claim; echo $REV $SHA ${WITH[*]+with ${WITH[*]}} ${OVERLAY[*]+overlay ${OVERLAY[*]}} > $D/logs/$RUN/rev"
echo "hbox_verdict: run $RUN ($REV = $SHA) started; scripts/hbox_verdict.sh --show $RUN"
if [ "$WAIT" -eq 1 ]; then
  while running; do sleep 60; done
  show "$RUN"
  ! "${SSH[@]}" "cut -f2 $D/logs/$RUN/verdict.tsv | grep -qvx -e green -e skipped"
fi

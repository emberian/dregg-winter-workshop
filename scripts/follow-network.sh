#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Standalone setup for a second-machine Solana² follower and its watchdog.
#
# Defaults strictly to --dry-run. Holds no key. Pins the network manifest by its
# SHA-256 digest (never asking a server for it), installs systemd units that
# restart after a crash and after a reboot, bounds memory and disk, and runs a
# watch that tells the phone (`--tell`, as scripts/stage-helius-devnet.sh does)
# when the follower is more than a minute behind or Solana's frozen state is not
# the one it has.
set -euo pipefail
umask 077

# Load optional env file before defaults; CLI flags always win.
ENV_FILE="${SSQ_FOLLOWER_ENV_FILE:-}"
env_dir="${SSQ_FOLLOWER_DIR:-$HOME/solana-squared-follower}"
for ((i=1; i <= $#; i++)); do
  case "${!i}" in
    --) break ;;
    --env-file|--dir)
      opt="${!i}"
      i=$((i + 1))
      (( i <= $# )) || { echo "$opt requires a path" >&2; exit 2; }
      if [[ "$opt" == --env-file ]]; then ENV_FILE="${!i}"; else env_dir="${!i}"; fi ;;
  esac
done
if [[ -z "$ENV_FILE" && -r "$env_dir/follower.env" ]]; then ENV_FILE="$env_dir/follower.env"; fi
if [[ -n "$ENV_FILE" ]]; then
  [[ -r "$ENV_FILE" ]] || { echo "cannot read $ENV_FILE" >&2; exit 2; }
  set -a
  # shellcheck disable=SC1090
  source "$ENV_FILE"
  set +a
fi

EXECUTE=0
SYSTEM_MODE=0
ERASE=0
DATA_DIR="${SSQ_FOLLOWER_DIR:-$HOME/solana-squared-follower}"
BIN="${SOLANA_SQUARED_BIN:-$DATA_DIR/bin/solana-squared}"
MANIFEST="${SSQ_FOLLOWER_MANIFEST:-}"
MANIFEST_SHA256="${SSQ_FOLLOWER_MANIFEST_SHA256:-}"
BIND_ADDR="${SSQ_FOLLOWER_BIND_ADDR:-127.0.0.1:18820}"
RPC_URL="${SSQ_FOLLOWER_RPC_URL:-}"
MEMORY_MAX="${SSQ_FOLLOWER_MEMORY_MAX:-2G}"
WATCH_MEMORY_MAX="${SSQ_FOLLOWER_WATCH_MEMORY_MAX:-512M}"
DISK_LIMIT="${SSQ_FOLLOWER_DISK_LIMIT:-20G}"
BEHIND_S="${SSQ_FOLLOWER_BEHIND_S:-60}"
WATCH_EVERY_MS="${SSQ_FOLLOWER_WATCH_EVERY_MS:-5000}"
UNIT_PREFIX="${SSQ_FOLLOWER_UNIT_PREFIX:-solana2-follower}"
UNIT_DIR="${SSQ_FOLLOWER_UNIT_DIR:-}"
RUN_AS="${SSQ_FOLLOWER_USER:-}"
READY_SECONDS="${SSQ_FOLLOWER_READY_SECONDS:-60}"
TELL_CMD="${SSQ_TELL_CMD:-}"
NTFY_TOPIC_FILE="${SSQ_NTFY_TOPIC_FILE:-}"
NTFY_SERVER="${SSQ_NTFY_SERVER:-https://ntfy.sh}"
NTFY_TITLE="${SSQ_FOLLOWER_NTFY_TITLE:-Solana² follower}"

URLS=()
if [[ -n "${SSQ_FOLLOWER_URLS:-}" ]]; then
  IFS=',' read -r -a URLS <<< "$SSQ_FOLLOWER_URLS"
fi

usage() {
  cat <<'EOF'
Usage:
  scripts/follow-network.sh [OPTIONS] <subcommand>

Subcommands:
  plan          Verify the pinned manifest and print planned units and commands (default).
  install       Install and enable the follower and watch systemd units (requires --execute).
  status        Read-only status of the units, /ready, /status, disk usage, and alerts.
  stop          Stop the watch and follower units (requires --execute).
  remove        Stop, disable, and remove the units; keeps data unless --erase (requires --execute).
  help          Show this help message.

Safety Flags:
  --dry-run                   Default. Print planned files and commands; mutate nothing.
  --execute                   Apply changes (write files, control systemd units).
  --erase                     With `remove`: also delete kept batches and state under --dir.

Required (for plan and install):
  --manifest PATH             Local network manifest file (never an HTTP/HTTPS URL).
  --manifest-sha256 HEX64     Expected SHA-256 digest of --manifest (checked at setup and every start).

Options:
  --env-file PATH             Source operator env overrides (default: <dir>/follower.env if present).
  --dir PATH                  Absolute directory for pinned manifest, batches, state, and watch files
                              (default: $SSQ_FOLLOWER_DIR or ~/solana-squared-follower).
  --bin PATH                  Path to the `solana-squared` binary (default: <dir>/bin/solana-squared).
  --url URL                   Source server URL to follow (repeatable; default: manifest's public_url).
  --bind-addr IP:PORT         Follower HTTP bind address (default: 127.0.0.1:18820).
  --rpc-url URL               Solana RPC URL override (default: manifest's l1_rpc_url; no secret query).
  --memory-max SIZE           Systemd MemoryMax for the follower unit (default: 2G).
  --disk-limit SIZE           Hard byte limit on <dir>/data passed to `--max-disk` (default: 20G).
  --behind-s SECONDS          Alert via --tell when behind Solana longer than this (default: 60).
  --watch-every-ms MS         Watch polling interval in milliseconds (default: 5000).
  --unit-prefix NAME          Systemd unit prefix (default: solana2-follower).
  --system                    Install system units in /etc/systemd/system (WantedBy=multi-user.target)
                              instead of user units in ~/.config/systemd/user.
  --run-as USER               With --system: run the units as this unprivileged user.
  --unit-dir PATH             Override systemd unit directory.

Phone Alerts (same interface as scripts/stage-helius-devnet.sh):
  SSQ_NTFY_TOPIC_FILE         Mode-0600 file holding a 16..64-char ntfy topic (never placed on argv).
  SSQ_NTFY_SERVER             ntfy server URL (default: https://ntfy.sh).
  SSQ_TELL_CMD                Alternative shell command taking one plain alert message on stdin.
EOF
}

die() {
  printf 'error: %s\n' "$*" >&2
  exit 1
}

note() {
  printf '[follow-network] %s\n' "$*"
}

quote_cmd() {
  local out="" arg
  for arg in "$@"; do
    out+="$(printf '%q ' "$arg")"
  done
  printf '%s' "${out% }"
}

run_cmd() {
  if [[ "$EXECUTE" -eq 1 ]]; then
    note "exec: $(quote_cmd "$@")"
    "$@"
  else
    printf '[dry-run] %s\n' "$(quote_cmd "$@")"
  fi
}

write_file_or_preview() {
  local target="$1" mode="$2"
  local content
  content="$(cat)"
  if [[ "$EXECUTE" -eq 1 ]]; then
    mkdir -p "$(dirname "$target")"
    (
      umask 077
      local tmp="${target}.tmp.$$"
      printf '%s\n' "$content" > "$tmp"
      chmod "$mode" "$tmp"
      mv -f -- "$tmp" "$target"
    )
    note "wrote $target (mode $mode)"
  else
    printf '[dry-run] write %s (mode %s):\n' "$target" "$mode"
    printf '%s\n' "$content" | sed 's/^/  | /'
  fi
}

# --- Parse CLI flags ---
SUBCMD=""
CLI_URLS=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run|--execute|--system|--erase|-h|--help|help) ;;
    --*) [[ $# -ge 2 && "$2" != --* ]] || die "$1 requires a value" ;;
  esac
  case "$1" in
    --dry-run) EXECUTE=0; shift ;;
    --execute) EXECUTE=1; shift ;;
    --system) SYSTEM_MODE=1; shift ;;
    --erase) ERASE=1; shift ;;
    --env-file) shift 2 ;;
    --dir) DATA_DIR="$2"; shift 2 ;;
    --bin) BIN="$2"; shift 2 ;;
    --manifest) MANIFEST="$2"; shift 2 ;;
    --manifest-sha256) MANIFEST_SHA256="$2"; shift 2 ;;
    --url) CLI_URLS+=("$2"); shift 2 ;;
    --bind-addr) BIND_ADDR="$2"; shift 2 ;;
    --rpc-url) RPC_URL="$2"; shift 2 ;;
    --memory-max) MEMORY_MAX="$2"; shift 2 ;;
    --disk-limit) DISK_LIMIT="$2"; shift 2 ;;
    --behind-s) BEHIND_S="$2"; shift 2 ;;
    --watch-every-ms) WATCH_EVERY_MS="$2"; shift 2 ;;
    --unit-prefix) UNIT_PREFIX="$2"; shift 2 ;;
    --run-as) RUN_AS="$2"; shift 2 ;;
    --unit-dir) UNIT_DIR="$2"; shift 2 ;;
    -h|--help|help) usage; exit 0 ;;
    -*) die "unknown option: $1 (try --help)" ;;
    *)
      if [[ -z "$SUBCMD" ]]; then
        SUBCMD="$1"
        shift
      else
        die "unexpected argument: $1"
      fi
      ;;
  esac
done

SUBCMD="${SUBCMD:-plan}"
if (( ${#CLI_URLS[@]} > 0 )); then
  URLS=("${CLI_URLS[@]}")
fi
[[ "$SUBCMD" != plan || "$EXECUTE" -eq 0 ]] || die "use 'install' with --execute (plan is dry-run only)"
[[ "$DATA_DIR" == /* && "$DATA_DIR" != / && "$DATA_DIR" != *[[:space:]]* ]] || die "--dir must be an absolute path without spaces"
[[ "$BIN" == /* && "$BIN" != *[[:space:]]* ]] || die "--bin must be an absolute path without spaces"
[[ "$UNIT_PREFIX" =~ ^[A-Za-z0-9][A-Za-z0-9._-]*$ ]] || die "invalid --unit-prefix: $UNIT_PREFIX"
[[ "$MEMORY_MAX" =~ ^[1-9][0-9]*[KMGT]?$ ]] || die "invalid --memory-max: $MEMORY_MAX (use e.g. 2G or 1024M)"
[[ "$WATCH_MEMORY_MAX" =~ ^[1-9][0-9]*[KMGT]?$ ]] || die "invalid SSQ_FOLLOWER_WATCH_MEMORY_MAX: $WATCH_MEMORY_MAX"
[[ "$DISK_LIMIT" =~ ^[1-9][0-9]*([KMGTB]|KiB|MiB|GiB|TiB|KB|MB|GB|TB)?$ ]] || die "invalid --disk-limit: $DISK_LIMIT (use e.g. 20G or 512M)"
[[ "$BEHIND_S" =~ ^[1-9][0-9]{0,5}$ ]] || die "--behind-s must be a positive number of seconds"
[[ "$WATCH_EVERY_MS" =~ ^[1-9][0-9]{1,6}$ ]] || die "--watch-every-ms must be a positive number of milliseconds"
[[ -z "$RUN_AS" || "$RUN_AS" =~ ^[a-z_][a-z0-9_-]*$ ]] || die "invalid --run-as user: $RUN_AS"
if [[ -n "$RUN_AS" && "$SYSTEM_MODE" -eq 0 ]]; then
  die "--run-as is only used with --system"
fi

if [[ -z "$UNIT_DIR" ]]; then
  if [[ "$SYSTEM_MODE" -eq 1 ]]; then
    UNIT_DIR="/etc/systemd/system"
  else
    UNIT_DIR="$HOME/.config/systemd/user"
  fi
fi

SYSTEMCTL=(systemctl)
if [[ "$SYSTEM_MODE" -eq 0 ]]; then
  SYSTEMCTL+=(--user)
fi

FOLLOWER_UNIT="${UNIT_PREFIX}.service"
WATCH_UNIT="${UNIT_PREFIX}-watch.service"
WATCH_DIED_UNIT="${UNIT_PREFIX}-watch-died.service"
PINNED_MANIFEST="${DATA_DIR}/pinned-manifest.toml"
FOLLOWER_DATA="${DATA_DIR}/data"
TELL_SCRIPT="${DATA_DIR}/tell.sh"
TOLD_FILE="${DATA_DIR}/told.json"

validate_bind_and_urls() {
  python3 -I - "$BIND_ADDR" "$RPC_URL" "${URLS[@]+"${URLS[@]}"}" <<'PY'
import ipaddress, sys, urllib.parse
bind, rpc, *urls = sys.argv[1:]
host, sep, port = bind.rpartition(":")
if not sep:
    sys.exit(f"not an IPv4 address and port: {bind}")
try:
    ip = ipaddress.IPv4Address(host)
except ValueError:
    sys.exit(f"not an IPv4 address and port: {bind}")
if ip.is_unspecified or not port.isdigit() or not 0 < int(port) <= 65535:
    sys.exit(f"invalid bind address (refusing 0.0.0.0 or out-of-range port): {bind}")
if rpc:
    p = urllib.parse.urlparse(rpc)
    if p.scheme not in ("http", "https") or not p.netloc or any(c in rpc for c in ("?", "@", " ", "\t", "\n")):
        sys.exit(f"invalid --rpc-url (must be http(s) without query, credentials or spaces): {rpc}")
for u in urls:
    p = urllib.parse.urlparse(u)
    if p.scheme not in ("http", "https") or not p.netloc or any(c.isspace() for c in u):
        sys.exit(f"invalid --url: {u}")
PY
}

MANIFEST_NAME=""
MANIFEST_VAULT=""
MANIFEST_DEFAULT_URL=""

verify_pinned_manifest() {
  [[ -n "$MANIFEST" ]] || die "--manifest PATH is required (the manifest is never asked of the server)"
  [[ "$MANIFEST" != http://* && "$MANIFEST" != https://* ]] || die "refusing server URL for --manifest ($MANIFEST): pass a local file pinned by --manifest-sha256"
  [[ -r "$MANIFEST" ]] || die "cannot read manifest file: $MANIFEST"
  [[ -n "$MANIFEST_SHA256" ]] || die "--manifest-sha256 HEX64 is required to pin the manifest"
  [[ "$MANIFEST_SHA256" =~ ^[0-9a-fA-F]{64}$ && ! "$MANIFEST_SHA256" =~ ^0+$ ]] || die "--manifest-sha256 must be a nonzero 64-character hex SHA-256 digest"
  MANIFEST_SHA256="$(printf '%s' "$MANIFEST_SHA256" | tr '[:upper:]' '[:lower:]')"

  local parsed
  parsed="$(python3 -I - "$MANIFEST" "$MANIFEST_SHA256" <<'PY'
import hashlib, pathlib, sys, tomllib

ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58(hex_s):
    raw = bytes.fromhex(hex_s.strip())
    n = int.from_bytes(raw, "big")
    out = []
    while n > 0:
        n, r = divmod(n, 58)
        out.append(ALPHABET[r])
    pad = len(raw) - len(raw.lstrip(b"\x00"))
    return ("1" * pad) + "".join(reversed(out))

path, want = pathlib.Path(sys.argv[1]), sys.argv[2].lower()
raw = path.read_bytes()
got = hashlib.sha256(raw).hexdigest()
if got != want:
    sys.exit(f"manifest sha256 mismatch for {path}: got {got}, expected {want}")
m = tomllib.loads(raw.decode("utf-8"))
rpc = m.get("l1_rpc_url", "")
if "?" in rpc or "@" in rpc:
    sys.exit("manifest l1_rpc_url contains a query or credential; a follower manifest must hold no secret")
vault_hex = m.get("vault_address_hex")
if not isinstance(vault_hex, str) or len(vault_hex.strip()) != 64:
    sys.exit("manifest is missing a 64-hex vault_address_hex")
vault = b58(vault_hex)
name = m.get("name", "Solana²").replace("\n", " ").replace("\t", " ")
default_url = (m.get("public_url") or m.get("light_client_url") or "").strip()
print(f"{name}\t{vault}\t{default_url}")
PY
)"
  IFS=$'\t' read -r MANIFEST_NAME MANIFEST_VAULT MANIFEST_DEFAULT_URL <<< "$parsed"
  if (( ${#URLS[@]} == 0 )); then
    [[ -n "$MANIFEST_DEFAULT_URL" ]] || die "manifest has no public_url/light_client_url; pass --url"
    URLS=("$MANIFEST_DEFAULT_URL")
  fi
  note "verified manifest ${MANIFEST} (sha256=${MANIFEST_SHA256}, network=${MANIFEST_NAME}, vault=${MANIFEST_VAULT})"
}

ensure_no_keys() {
  if [[ "$EXECUTE" -eq 1 && -d "$DATA_DIR" ]]; then
    local stray
    stray="$(find "$DATA_DIR" -maxdepth 3 \( -name '*.key' -o -name 'funder.json' \) -print -quit 2>/dev/null || true)"
    [[ -z "$stray" ]] || die "refusing to run a keyless follower inside a directory containing key material: $stray"
  fi
}

somebody_is_told() {
  [[ -n "$TELL_CMD" || -n "$NTFY_TOPIC_FILE" || -s "$TELL_SCRIPT" ]]
}

say_who_is_told() {
  if somebody_is_told; then
    note "told when the follower falls behind or misses a frozen state: whoever ${TELL_SCRIPT} reaches"
  else
    note "NOBODY IS TOLD when this follower falls behind or misses a frozen vault: set SSQ_NTFY_TOPIC_FILE or SSQ_TELL_CMD"
  fi
}

write_push_file() {
  local topic=preview
  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -r "$NTFY_TOPIC_FILE" ]] || die "cannot read $NTFY_TOPIC_FILE"
    topic="$(tr -d ' \r\n' < "$NTFY_TOPIC_FILE")"
    [[ "$topic" =~ ^[A-Za-z0-9_-]{16,64}$ ]] || die "$NTFY_TOPIC_FILE has no valid topic: 16 to 64 letters, digits, _ or -"
    printf 'url = "%s/%s"\n' "${NTFY_SERVER%/}" "$topic" | write_file_or_preview "$DATA_DIR/push.curl" 600
  else
    printf '[dry-run] write %s/push.curl (mode 600) from %s\n' "$DATA_DIR" "$NTFY_TOPIC_FILE"
  fi
  write_file_or_preview "$TELL_SCRIPT" 700 <<EOF
#!/bin/sh
# What the watch says, to a phone: what broke and since when. Details name addresses and stay in the journal.
awk 'NR == 1 { sub(/^.* is in trouble\\./, "Trouble."); sub(/^.* is whole again/, "Whole again") } /In detail:/ || /runbook/ || !NF { next } { print }' | head -c 3000 \\
  | curl -fsS --max-time 20 --config "\$(dirname "\$0")/push.curl" -H "Title: ${NTFY_TITLE}" --data-binary @- > /dev/null
EOF
}

write_tell_file() {
  if [[ -z "$TELL_CMD" && -n "$NTFY_TOPIC_FILE" ]]; then
    write_push_file
    return
  fi
  [[ -n "$TELL_CMD" ]] || return 0
  if [[ "$EXECUTE" -eq 1 ]]; then
    printf '#!/bin/sh\n# SSQ_TELL_CMD, as follow-network.sh had it.\n%s\n' "$TELL_CMD" | write_file_or_preview "$TELL_SCRIPT" 700
  else
    printf '[dry-run] write %s (mode 700) with the command of SSQ_TELL_CMD\n' "$TELL_SCRIPT"
  fi
}

build_follow_args() {
  follow_args=(
    follow
    --manifest "$PINNED_MANIFEST"
    --manifest-sha256 "$MANIFEST_SHA256"
    --dir "$FOLLOWER_DATA"
    --bind-addr "$BIND_ADDR"
    --max-disk "$DISK_LIMIT"
  )
  local u
  for u in "${URLS[@]}"; do
    follow_args+=(--url "$u")
  done
  if [[ -n "$RPC_URL" ]]; then
    follow_args+=(--rpc-url "$RPC_URL")
  fi
}

build_watch_args() {
  watch_args=(
    watch
    --manifest "$PINNED_MANIFEST"
    --manifest-sha256 "$MANIFEST_SHA256"
    --only-nodes
    --node "follower-0=http://${BIND_ADDR}"
    --behind-s "$BEHIND_S"
    --go-on
    --every-ms "$WATCH_EVERY_MS"
  )
  if [[ -n "$RPC_URL" ]]; then
    watch_args+=(--rpc-url "$RPC_URL")
  fi
  if somebody_is_told; then
    watch_args+=(--tell "$TELL_SCRIPT" --told "$TOLD_FILE")
  fi
}

render_target() {
  if [[ "$SYSTEM_MODE" -eq 1 ]]; then printf 'multi-user.target'; else printf 'default.target'; fi
}

render_user_and_sandbox() {
  if [[ "$SYSTEM_MODE" -eq 1 ]]; then
    if [[ -n "$RUN_AS" ]]; then printf 'User=%s\n' "$RUN_AS"; fi
    printf 'ProtectSystem=strict\nReadWritePaths=%s\n' "$DATA_DIR"
  fi
}

render_follower_unit() {
  local follow_args=()
  build_follow_args
  cat <<EOF
[Unit]
Description=Solana² follower (${MANIFEST_NAME}, vault ${MANIFEST_VAULT})
Wants=network-online.target
After=network-online.target
StartLimitIntervalSec=0

[Service]
Type=exec
$(render_user_and_sandbox)ExecStart=${BIN} ${follow_args[*]}
Restart=always
RestartSec=2
TimeoutStopSec=30
LimitNOFILE=65536
MemoryMax=${MEMORY_MAX}
MemorySwapMax=0
UMask=0077
NoNewPrivileges=true
PrivateTmp=true
StandardOutput=journal
StandardError=journal

[Install]
WantedBy=$(render_target)
EOF
}

render_watch_unit() {
  local watch_args=() on_fail=""
  build_watch_args
  if somebody_is_told; then
    on_fail=$'\n'"OnFailure=${WATCH_DIED_UNIT}"
  fi
  cat <<EOF
[Unit]
Description=Solana² follower watch (${MANIFEST_NAME})
Wants=network-online.target ${FOLLOWER_UNIT}
After=network-online.target ${FOLLOWER_UNIT}
StartLimitIntervalSec=0${on_fail}

[Service]
Type=exec
$(render_user_and_sandbox)ExecStart=${BIN} ${watch_args[*]}
Restart=always
RestartSec=5
MemoryMax=${WATCH_MEMORY_MAX}
MemorySwapMax=0
UMask=0077
NoNewPrivileges=true
PrivateTmp=true
StandardOutput=journal
StandardError=journal

[Install]
WantedBy=$(render_target)
EOF
}

render_watch_died_unit() {
  local watch_args=()
  build_watch_args
  cat <<EOF
[Unit]
Description=Solana² follower: tell that the watch died
StartLimitIntervalSec=0

[Service]
Type=oneshot
$(render_user_and_sandbox)ExecStart=${BIN} ${watch_args[*]} --died
Restart=on-failure
RestartSec=60
MemoryMax=${WATCH_MEMORY_MAX}
UMask=0077
NoNewPrivileges=true
PrivateTmp=true
StandardOutput=journal
StandardError=journal
EOF
}

check_linger() {
  [[ "$SYSTEM_MODE" -eq 0 ]] || return 0
  if ! command -v loginctl >/dev/null 2>&1; then
    note "loginctl not found: verify systemd user lingering is enabled so units start after reboot"
    return 0
  fi
  local me linger
  me="$(id -un)"
  linger="$(loginctl show-user "$me" -p Linger --value 2>/dev/null || true)"
  if [[ "$linger" == "yes" ]]; then
    note "linger is enabled for $me: units will start automatically after a reboot"
    return 0
  fi
  if [[ "$EXECUTE" -eq 1 ]]; then
    if loginctl enable-linger "$me" 2>/dev/null; then
      note "enabled linger for $me: units will start automatically after a reboot"
    else
      note "WARNING: linger is '$linger' for $me. Run 'sudo loginctl enable-linger $me' so units start after a reboot without login"
    fi
  else
    printf '[dry-run] loginctl enable-linger %s (so user units start after a reboot)\n' "$me"
  fi
}

wait_health() {
  local deadline=$((SECONDS + READY_SECONDS))
  while true; do
    if curl -fsS --max-time 5 "http://${BIND_ADDR}/health" >/dev/null 2>&1; then
      return 0
    fi
    (( SECONDS < deadline )) || die "follower did not answer http://${BIND_ADDR}/health within ${READY_SECONDS}s"
    sleep 1
  done
}

cmd_plan_or_install() {
  verify_pinned_manifest
  validate_bind_and_urls
  ensure_no_keys

  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -x "$BIN" ]] || die "solana-squared binary not executable: $BIN"
    mkdir -p "$DATA_DIR" "$FOLLOWER_DATA"
    chmod 700 "$DATA_DIR" "$FOLLOWER_DATA"
    local tmp="${PINNED_MANIFEST}.tmp.$$"
    cp -- "$MANIFEST" "$tmp"
    chmod 444 "$tmp"
    mv -f -- "$tmp" "$PINNED_MANIFEST"
    note "installed pinned manifest at $PINNED_MANIFEST (mode 444, sha256=$MANIFEST_SHA256)"
  else
    printf '[dry-run] mkdir -p %s %s (mode 700)\n' "$DATA_DIR" "$FOLLOWER_DATA"
    printf '[dry-run] install -m 444 %s %s (sha256=%s)\n' "$MANIFEST" "$PINNED_MANIFEST" "$MANIFEST_SHA256"
  fi

  write_tell_file
  render_follower_unit | write_file_or_preview "$UNIT_DIR/$FOLLOWER_UNIT" 644
  render_watch_unit | write_file_or_preview "$UNIT_DIR/$WATCH_UNIT" 644
  if somebody_is_told; then
    render_watch_died_unit | write_file_or_preview "$UNIT_DIR/$WATCH_DIED_UNIT" 644
  fi

  run_cmd "${SYSTEMCTL[@]}" daemon-reload
  run_cmd "${SYSTEMCTL[@]}" enable "$FOLLOWER_UNIT" "$WATCH_UNIT"
  run_cmd "${SYSTEMCTL[@]}" restart "$FOLLOWER_UNIT" "$WATCH_UNIT"
  check_linger

  if [[ "$EXECUTE" -eq 1 ]]; then
    wait_health
    "${SYSTEMCTL[@]}" is-active --quiet "$FOLLOWER_UNIT" || die "inactive unit: $FOLLOWER_UNIT"
    "${SYSTEMCTL[@]}" is-active --quiet "$WATCH_UNIT" || die "inactive unit: $WATCH_UNIT"
    note "follower live at http://${BIND_ADDR} (pinned sha256=${MANIFEST_SHA256}, memory<=${MEMORY_MAX}, disk<=${DISK_LIMIT}, watch behind<=${BEHIND_S}s)"
  fi
  say_who_is_told
}

cmd_status() {
  say_who_is_told
  if [[ "$EXECUTE" -eq 0 ]]; then
    note "dry-run status preview: units=${FOLLOWER_UNIT},${WATCH_UNIT} endpoint=http://${BIND_ADDR} data=${FOLLOWER_DATA}"
    return 0
  fi
  if command -v systemctl >/dev/null 2>&1; then
    "${SYSTEMCTL[@]}" --no-pager --plain list-units "${UNIT_PREFIX}*" 2>/dev/null || true
  fi
  if [[ -d "$FOLLOWER_DATA" ]]; then
    du -sh "$FOLLOWER_DATA" 2>/dev/null || true
  fi
  if command -v curl >/dev/null 2>&1; then
    note "GET http://${BIND_ADDR}/ready:"
    curl -sS -w '\nHTTP %{http_code}\n' --max-time 5 "http://${BIND_ADDR}/ready" || true
    note "GET http://${BIND_ADDR}/status:"
    curl -fsS --max-time 5 "http://${BIND_ADDR}/status" | head -c 1200 || echo "<not reachable>"
    echo
  fi
}

cmd_stop() {
  # Stop the watch first so stopping the follower does not fire an alert.
  run_cmd "${SYSTEMCTL[@]}" stop "$WATCH_UNIT" "$WATCH_DIED_UNIT" "$FOLLOWER_UNIT"
}

cmd_remove() {
  run_cmd "${SYSTEMCTL[@]}" stop "$WATCH_UNIT" "$WATCH_DIED_UNIT" "$FOLLOWER_UNIT"
  run_cmd "${SYSTEMCTL[@]}" disable "$WATCH_UNIT" "$FOLLOWER_UNIT"
  if [[ "$EXECUTE" -eq 1 ]]; then
    rm -f -- "$UNIT_DIR/$WATCH_UNIT" "$UNIT_DIR/$WATCH_DIED_UNIT" "$UNIT_DIR/$FOLLOWER_UNIT"
    "${SYSTEMCTL[@]}" daemon-reload
    if [[ "$ERASE" -eq 1 ]]; then
      rm -rf -- "$DATA_DIR"
      note "removed units and erased $DATA_DIR"
    else
      note "removed units (kept data in $DATA_DIR; pass --erase to remove it)"
    fi
  else
    printf '[dry-run] rm -f %s/%s %s/%s %s/%s && %s daemon-reload\n' \
      "$UNIT_DIR" "$WATCH_UNIT" "$UNIT_DIR" "$WATCH_DIED_UNIT" "$UNIT_DIR" "$FOLLOWER_UNIT" "$(quote_cmd "${SYSTEMCTL[@]}")"
    if [[ "$ERASE" -eq 1 ]]; then
      printf '[dry-run] rm -rf %s\n' "$DATA_DIR"
    fi
  fi
}

case "$SUBCMD" in
  plan)    cmd_plan_or_install ;;
  install) [[ "$EXECUTE" -eq 1 ]] || die "install requires --execute (use 'plan' for dry-run)"; cmd_plan_or_install ;;
  status)  cmd_status ;;
  stop)    cmd_stop ;;
  remove)  cmd_remove ;;
  *)       die "unknown subcommand: $SUBCMD (try --help)" ;;
esac

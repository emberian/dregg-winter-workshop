#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Tracked, auditable staging and unified cutover script for Solana² on Solana Devnet.
#
# Defaults strictly to --dry-run. Staging steps never touch running production units
# (`solana2@*`, `solana2-front`, `solana2-faucet`, `solana2-explorer`, `solana2-play`)
# or the active `net-fi` symlink; they run isolated transient `ssqnew-*` user units
# with a local staged front at `127.0.0.1:18847`.
#
# Key upgrades over ad-hoc deployment scripts:
#   - Deploys Lean-emitted `vault_node.so` (23 opcodes) + stateless `trampoline.so`
#     (`SSQTRAMP`) + slab exit verifier `dsig_solana_sbf.so` (+ optional binary decider
#     `.so`); refuses legacy Rust `solana_squared_sbf*.so`.
#   - Provisions `--execution l1-proof` (`settledBy: "proof"`) WITH `DRGPOOL5` shielded
#     pool enabled (no `--no-pool`), single-use GGM ticket slabs (`--ticket-bits 12`,
#     `--tickets 4096`), multi-seat unequal-stake producers (`--producers 30,25,20,15,10`,
#     `--seats 16`, `--slot-orders`), and 2 seat-vouched `dregg-onion` HORNET relays.
#   - Persists Vulkan `VkPipelineCache` (`DSIG_VULKAN_CACHE_DIR`) so GPU provers open
#     warm in ~0.3s across restarts while keeping compiled pipeline caches off `/`.
#   - Unifies `/node` and `/play/node` onto the single proof-settled network and retires
#     legacy committee-settled `solana2-play.service` atomically on `swap` (reversible
#     via `back`).
#   - Requires `--execute-stage` to mutate staged resources, and BOTH `--execute-stage`
#     AND `--confirm-public-cutover` to execute `swap` or `back`.
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"

# --- Defaults (all overrideable via env, --env-file, or CLI flags) ---
EXECUTE=0
CONFIRM_PUBLIC_CUTOVER=0
SKIP_PLAYWRIGHT_STAMP=0

ENV_FILE="${SSQ_STAGE_ENV_FILE:-}"
DEPLOY_DIR="${SSQ_DEPLOY_DIR:-$HOME/solana-squared-devnet}"
REV="${SSQ_REV:-$(git -C "$REPO_ROOT" rev-parse --short=9 HEAD 2>/dev/null || echo dev)}"
BIN_TAG="${SSQ_BIN_TAG:-$REV}"
BIN="${SOLANA_SQUARED_BIN:-}"
WEB_TAG="${SSQ_WEB_TAG:-}"

# Lean & verifier SBF binaries (single source of truth for Devnet staging & cutover)
VAULT_NODE_SO="${VAULT_NODE_SO:-$REPO_ROOT/dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so}"
VAULT_NODE_OPCODES="${VAULT_NODE_OPCODES:-$REPO_ROOT/dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.opcodes}"
TRAMPOLINE_SO="${SOLANA_SQUARED_TRAMPOLINE_SO:-${TRAMPOLINE_SO:-$REPO_ROOT/dsig-v2/crates/crossing-counter-sbf/artifacts/trampoline.so}}"
EXIT_VERIFIER_SO="${DSIG_SOLANA_SBF_SO:-$REPO_ROOT/dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so}"
DECIDER_SO="${SOLANA_SQUARED_DECIDER_SO:-}"

# Solana CLI & RPC provider configuration (keys stay strictly in mode-0600 files)
SOLANA_BIN_DIR="${SOLANA_BIN_DIR:-}"
FUNDER_KEY="${SSQ_FUNDER_KEY:-}"
L1_RPC_PUBLIC="${SSQ_L1_RPC_PUBLIC:-https://api.devnet.solana.com}"
L1_RPC_NODES="${SOLANA_SQUARED_L1_RPC_URL:-https://devnet.helius-rpc.com}"
HELIUS_API_KEY_FILE="${HELIUS_API_KEY_FILE:-$HOME/.helius-key}"
PUBLIC_URL="${SSQ_PUBLIC_URL:-https://solsqrd.dregg.pro/node}"
PUBLIC_BIND_ADDR="${SSQ_PUBLIC_BIND_ADDR:-127.0.0.1:47931}"
BEHIND_PROXIES="${SSQ_BEHIND_PROXIES:-127.0.0.1}"
STAGE_BIND_ADDR="${SSQ_STAGE_BIND_ADDR:-127.0.0.1:18847}"
STAGE_FAUCET_ADDR="${SSQ_STAGE_FAUCET_ADDR:-127.0.0.1:18890}"
STAGE_EXPLORER_ADDR="${SSQ_STAGE_EXPLORER_ADDR:-127.0.0.1:18892}"
STAGE_ONION_GW_ADDR="${SSQ_STAGE_ONION_GW_ADDR:-127.0.0.1:18895}"
PUBLIC_FAUCET_ADDR="${SSQ_PUBLIC_FAUCET_ADDR:-127.0.0.1:19890}"
PUBLIC_EXPLORER_ADDR="${SSQ_PUBLIC_EXPLORER_ADDR:-127.0.0.1:19892}"

# Proof-settled multi-seat + pool + GGM tickets + HORNET relays topology
PRODUCERS="${SSQ_PRODUCERS:-30,25,20,15,10}"
SEATS="${SSQ_SEATS:-16}"
TICKET_BITS="${SSQ_TICKET_BITS:-12}"
TICKETS="${SSQ_TICKETS:-4096}"
RELAYS="${SSQ_RELAYS:-2}"
PROVERS="${SSQ_PROVERS:-1}"
BASE_PORT="${SSQ_BASE_PORT:-18800}"
POOL_LAMPORTS="${SSQ_POOL_LAMPORTS:-500000000}"
FAUCET_LAMPORTS="${SSQ_FAUCET_LAMPORTS:-0}"
LEASE_SLOTS="${SSQ_LEASE_SLOTS:-216000}"
UNBOND_SLOTS="${SSQ_UNBOND_SLOTS:-216000}"
WIND_SLOTS="${SSQ_WIND_SLOTS:-6480000}"
MAX_SEQS="${SSQ_MAX_SEQS:-16384}"
FIRST_EPOCH="${SSQ_FIRST_EPOCH:-64}"
GATHER_MS="${SSQ_GATHER_MS:-4000}"
USE_GPU="${SSQ_USE_GPU:-1}"
WITH_CREDENTIALS="${SSQ_WITH_CREDENTIALS:-0}"
UNIFY_PLAY_ALIAS="${SSQ_UNIFY_PLAY_ALIAS:-1}"
NETWORK_NAME="${SSQ_NETWORK_NAME:-Solana² Devnet}"

# GPU VkPipelineCache persistence (commit dd4ce2173: DSIG_VULKAN_CACHE_DIR)
VK_CACHE_DIR="${DSIG_VULKAN_CACHE_DIR:-}"
VK_DRIVER_FILES_VAL="${VK_DRIVER_FILES:-/usr/share/vulkan/icd.d/radeon_icd.x86_64.json}"
PROVER_THREADS="${DSIG_THREADS:-6}"
RAYON_THREADS="${RAYON_NUM_THREADS:-6}"
NODE_MEMORY_MAX="${SSQ_NODE_MEMORY_MAX:-8G}"
PROVER_MEMORY_MAX="${SSQ_PROVER_MEMORY_MAX:-16G}"

# Optional command wrapper (e.g. memory-capped launcher in operator.env), demo seeder & Playwright
EXEC_WRAPPER="${SSQ_EXEC_WRAPPER:-}"
STAGE_SEED_CMD="${STAGE_SEED_CMD:-}"
PLAYWRIGHT_NODE_MODULES="${PLAYWRIGHT_NODE_MODULES:-$HOME/tools/playwright/node_modules}"
PLAYWRIGHT_SHOTS="${PLAYWRIGHT_SHOTS:-}"

usage() {
  cat <<'EOF'
Usage:
  scripts/stage-helius-devnet.sh [OPTIONS] <subcommand> [args...]

Subcommands:
  program       Generate missing program keypairs (mode 0600) and deploy Lean
                vault_node.so + stateless trampoline.so + exit verifier
                dsig_solana_sbf.so (+ optional binary decider .so) on Devnet.
  network       Run `solana-squared keygen` for a proof-settled multi-seat
                network with DRGPOOL5 pool, GGM ticket slabs, 2 HORNET relays,
                GPU VkPipelineCache env, and unified /node + /play/node front.toml.
  bootstrap     Fund purses, create test bond token, seal L1 & shielded circuit
                keys, open/bond vault, deposit pool liquidity, and stake producers.
  up            Start all staged nodes + 2 HORNET relays + local onion-gateway
                as isolated transient systemd user units (`ssqnew-*`).
  down          Stop all staged `ssqnew-*` node & relay units.
  stage         Start staged faucet, explorer, and front on `--stage-bind`
                (default 127.0.0.1:18847) serving both /node and /play/node.
  unstage       Stop `ssqnew-front`, `ssqnew-faucet`, `ssqnew-explorer`.
  seed          Idempotently seed demo credentials, funded SovereignAgent, FlowCurve
                counterparty liquidity, and bounties (`solana-squared seed-demo`, or
                custom `STAGE_SEED_CMD`).
  journey       Run `solana-squared journey` against the staged network.
  playwright    Run `dreggference/web/scripts/demo-flow-e2e.mjs` in real Chromium
                with unpacked wallet-ext against the staged front & onion gateway.
  stranger      Run `dreggference/web/scripts/stranger-journey-e2e.mjs` in a blank
                incognito Chromium browser (zero extension) against the staged front.
  sync-manifest Export public `dreggference/web/ops/network/devnet.toml` and update
                `dreggference/web/ops/network/devnet.json` from `net-<rev>/network.toml`.
  swap          Cut over live `net-fi`, `bin/current`, `web/current`, units
                (including 2 HORNET relays), and retire legacy `solana2-play`.
                REFUSES unless BOTH `--execute-stage` AND `--confirm-public-cutover`.
  back          Reverse the last `swap` atomically from `swap-<rev>.was`.
                REFUSES unless BOTH `--execute-stage` AND `--confirm-public-cutover`.
  status        Read-only status of staged `ssqnew-*` units and `/network`.
  help          Show this help message.

Safety Flags:
  --dry-run                   Default. Print planned commands/configs; mutate nothing.
  --execute-stage             Allow executing staging commands (`program`..`playwright`).
  --confirm-public-cutover    Required with `--execute-stage` for `swap` and `back`.
  --skip-playwright-stamp     Allow `swap` even if `.playwright-ok` stamp is absent.

Options:
  --env-file PATH             Source operator env overrides (kept outside Git).
  --deploy-dir PATH           Deployment root (default: $SSQ_DEPLOY_DIR or ~/solana-squared-devnet).
  --rev SHA                   Release revision tag (default: git short HEAD).
  --bin PATH                  Path to `solana-squared` binary.
  --web TAG                   Web release directory tag under `<deploy-dir>/web/<TAG>`.
  --funder-key PATH           Devnet deployer/funder keypair JSON path.
  --solana-bin-dir PATH       Directory containing `solana` and `solana-keygen`.
  --producers CSV             Unequal producer stakes (4..7 entries; default: 30,25,20,15,10).
  --seats N                   Slot-encryption seats (default: 16).
  --ticket-bits N             Ticket bit width (must be > 0; default: 12).
  --tickets N                 GGM single-use ticket slab size (power of 2; default: 4096).
  --relays N                  Number of seat-vouched HORNET relays (default: 2).
  --provers N                 Number of prover daemons (default: 1).
  --base-port PORT            Base port for staged cluster (default: 18800).
  --pool-lamports N           Genesis DRGPOOL5 pool lamports (default: 500000000 = 0.5 SOL).
  --faucet-lamports N         Genesis shielded faucet lamports (default: 0).
  --stage-bind HOST:PORT      Staged front bind address (default: 127.0.0.1:18847).
  --vk-cache-dir PATH         Vulkan `DSIG_VULKAN_CACHE_DIR` (e.g. /tank/.../vk-cache).
  --no-gpu                    Disable GPU proving on prover nodes.
  --credentials               Enable genesis test credential issuer (`--credentials`).
  --no-play-alias             Do not mount unified `/play` alias in `front.toml`.
EOF
}

die() {
  printf 'error: %s\n' "$*" >&2
  exit 1
}

note() {
  printf '[stage-helius-devnet] %s\n' "$*"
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
      mv "$tmp" "$target"
    )
    note "wrote $target (mode $mode)"
  else
    printf '[dry-run] write %s (mode %s):\n' "$target" "$mode"
    printf '%s\n' "$content" | sed 's/^/  | /'
  fi
}

# --- Parse CLI flags ---
SUBCMD=""
EXTRA_ARGS=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run) EXECUTE=0; shift ;;
    --execute-stage) EXECUTE=1; shift ;;
    --confirm-public-cutover) CONFIRM_PUBLIC_CUTOVER=1; shift ;;
    --skip-playwright-stamp) SKIP_PLAYWRIGHT_STAMP=1; shift ;;
    --env-file) ENV_FILE="$2"; shift 2 ;;
    --deploy-dir) DEPLOY_DIR="$2"; shift 2 ;;
    --rev) REV="$2"; BIN_TAG="$2"; shift 2 ;;
    --bin) BIN="$2"; shift 2 ;;
    --web) WEB_TAG="$2"; shift 2 ;;
    --funder-key) FUNDER_KEY="$2"; shift 2 ;;
    --solana-bin-dir) SOLANA_BIN_DIR="$2"; shift 2 ;;
    --producers) PRODUCERS="$2"; shift 2 ;;
    --seats) SEATS="$2"; shift 2 ;;
    --ticket-bits) TICKET_BITS="$2"; shift 2 ;;
    --tickets) TICKETS="$2"; shift 2 ;;
    --relays) RELAYS="$2"; shift 2 ;;
    --provers) PROVERS="$2"; shift 2 ;;
    --base-port) BASE_PORT="$2"; shift 2 ;;
    --pool-lamports) POOL_LAMPORTS="$2"; shift 2 ;;
    --faucet-lamports) FAUCET_LAMPORTS="$2"; shift 2 ;;
    --stage-bind) STAGE_BIND_ADDR="$2"; shift 2 ;;
    --vk-cache-dir) VK_CACHE_DIR="$2"; shift 2 ;;
    --no-gpu) USE_GPU=0; shift ;;
    --credentials) WITH_CREDENTIALS=1; shift ;;
    --no-play-alias) UNIFY_PLAY_ALIAS=0; shift ;;
    -h|--help|help) usage; exit 0 ;;
    --) shift; EXTRA_ARGS+=("$@"); break ;;
    -*) die "unknown option: $1 (try --help)" ;;
    *)
      if [[ -z "$SUBCMD" ]]; then
        SUBCMD="$1"
        shift
      else
        EXTRA_ARGS+=("$1")
        shift
      fi
      ;;
  esac
done

[[ -n "$SUBCMD" ]] || { usage; exit 1; }

# Source optional operator env file (explicit or default `$DEPLOY_DIR/operator.env` if present)
if [[ -n "$ENV_FILE" ]]; then
  [[ -r "$ENV_FILE" ]] || die "cannot read --env-file: $ENV_FILE"
  # shellcheck disable=SC1090
  set -a; source "$ENV_FILE"; set +a
elif [[ -r "$DEPLOY_DIR/operator.env" ]]; then
  # shellcheck disable=SC1091
  set -a; source "$DEPLOY_DIR/operator.env"; set +a
fi

# Resolve derived paths after env overrides
DEPLOY_DIR="${SSQ_DEPLOY_DIR:-$DEPLOY_DIR}"
NET_DIR="$DEPLOY_DIR/net-$REV"
BIN="${BIN:-$DEPLOY_DIR/bin/$BIN_TAG/solana-squared}"
FUNDER_KEY="${FUNDER_KEY:-${SSQ_FUNDER_KEY:-$DEPLOY_DIR/keys/funder.json}}"
VK_CACHE_DIR="${VK_CACHE_DIR:-${DSIG_VULKAN_CACHE_DIR:-$DEPLOY_DIR/vk-cache}}"
L1_DIR="${SSQ_L1_DIR:-$DEPLOY_DIR/l1-$REV}"
FLOOR_DIR="${SSQ_FLOOR_DIR:-$DEPLOY_DIR/floors-$REV}"

PROGRAM_KEY="$DEPLOY_DIR/keys/devnet-program-$REV.json"
TRAMPOLINE_KEY="$DEPLOY_DIR/keys/devnet-trampoline-$REV.json"
VERIFIER_KEY="$DEPLOY_DIR/keys/devnet-verifier-$REV.json"
DECIDER_KEY="$DEPLOY_DIR/keys/devnet-decider-$REV.json"

if [[ -n "$SOLANA_BIN_DIR" ]]; then
  SOLANA_CMD="$SOLANA_BIN_DIR/solana"
  SOLANA_KEYGEN_CMD="$SOLANA_BIN_DIR/solana-keygen"
else
  SOLANA_CMD="$(command -v solana 2>/dev/null || echo solana)"
  SOLANA_KEYGEN_CMD="$(command -v solana-keygen 2>/dev/null || echo solana-keygen)"
fi

# --- Invariant checks (run in BOTH --dry-run and --execute-stage!) ---
validate_topology() {
  case "$(basename "$VAULT_NODE_SO")" in
    solana_squared_sbf*.so)
      die "refusing legacy Rust vault binary '$VAULT_NODE_SO': deploy Lean vault_node.so (scripts/emit-all solift/vault-node)"
      ;;
  esac
  [[ "$TICKET_BITS" =~ ^[0-9]+$ && "$TICKET_BITS" -ge 1 ]] || die "--ticket-bits must be >= 1 (got '$TICKET_BITS'; --ticket-bits 0 is prohibited)"
  [[ "$TICKETS" =~ ^[0-9]+$ && "$TICKETS" -ge 256 ]] || die "--tickets must be a power of two >= 256 (got '$TICKETS')"
  if (( (TICKETS & (TICKETS - 1)) != 0 )); then
    die "--tickets must be a power of two (got '$TICKETS')"
  fi
  [[ "$RELAYS" == "2" ]] || die "--relays must be 2 for HORNET two-hop relay privacy (got '$RELAYS')"
  [[ "$POOL_LAMPORTS" =~ ^[0-9]+$ && "$POOL_LAMPORTS" -ge 100000000 ]] || die "--pool-lamports must be >= 100000000 (0.1 SOL)"

  # Validate multi-seat unequal-stake producers (4..7 entries, non-zero, unequal)
  IFS=',' read -r -a stakes <<< "$PRODUCERS"
  local count="${#stakes[@]}"
  if (( count < 4 || count > 7 )); then
    die "--producers must specify 4..7 producer stakes (got $count: '$PRODUCERS')"
  fi
  local first="${stakes[0]}" all_equal=1 s
  for s in "${stakes[@]}"; do
    [[ "$s" =~ ^[1-9][0-9]*$ ]] || die "invalid producer stake '$s' in --producers '$PRODUCERS'"
    if [[ "$s" != "$first" ]]; then
      all_equal=0
    fi
  done
  if (( all_equal == 1 )); then
    die "--producers '$PRODUCERS' has equal stakes; use unequal stakes (e.g. 30,25,20,15,10)"
  fi
  if (( count > 5 )); then
    note "warning: $count producers (> 5) disables auto explorer port slot; verify explorer bind port"
  fi

  # Verify Seating::by_stake(SEATS, stakes) mathematically before touching anything
  python3 -I - "$SEATS" "$PRODUCERS" <<'PY'
import sys
of = int(sys.argv[1])
stakes = [int(x) for x in sys.argv[2].split(",")]
total = sum(stakes)
seats = [(st * of) // total for st in stakes]
n = sum(seats)
if n == 0 or any(c == 0 for c in seats):
    sys.exit(f"error: Seating::by_stake({of}, {stakes}) gives zero seats to a producer: {seats}")
least = [None] * (n + 1)
least[0] = 0
for sc, st in zip(seats, stakes):
    for k in range(n, -1, -1):
        prev = least[max(0, k - sc)]
        if prev is not None:
            cand = prev + st
            least[k] = cand if least[k] is None else min(least[k], cand)
chosen = None
for t in range(n, 0, -1):
    out = n - t
    opens = (out + 1 > n or least[out + 1] is None or 3 * least[out + 1] >= total)
    if opens:
        shut = (least[t] is None or 3 * least[t] > total)
        if shut:
            chosen = t
        break
if chosen is None:
    sys.exit(f"error: Seating::by_stake({of}, {stakes}) failed quorum/privacy check (seats={seats})")
PY
}

validate_sbf_artifacts() {
  local need_exists="$1"
  if [[ "$need_exists" -eq 1 ]]; then
    [[ -s "$VAULT_NODE_SO" ]] || die "missing Lean vault_node.so at $VAULT_NODE_SO (run: scripts/emit-all solift/vault-node)"
    [[ -s "$TRAMPOLINE_SO" ]] || die "missing Lean trampoline.so at $TRAMPOLINE_SO (run: scripts/emit-all solift/vault-trampoline)"
    [[ -s "$EXIT_VERIFIER_SO" ]] || die "missing exit verifier dsig_solana_sbf.so at $EXIT_VERIFIER_SO (build: cd dsig-v2/crates/dsig-solana-sbf && cargo build-sbf --arch v3 -- --locked)"
    if [[ -s "$VAULT_NODE_OPCODES" ]]; then
      local op_count
      op_count="$(wc -l < "$VAULT_NODE_OPCODES" | tr -d ' ')"
      note "verified Lean vault_node.so ($VAULT_NODE_SO, $op_count opcodes)"
    fi
    if [[ -n "$DECIDER_SO" ]]; then
      [[ -s "$DECIDER_SO" ]] || die "SOLANA_SQUARED_DECIDER_SO set but missing: $DECIDER_SO"
    fi
  else
    note "planned SBF programs:"
    note "  vault_node.so   = $VAULT_NODE_SO (Lean solift/vault-node)"
    note "  trampoline.so   = $TRAMPOLINE_SO (Lean solift/vault-trampoline)"
    note "  exit_verifier   = $EXIT_VERIFIER_SO (DRGPOOL5 slab verifier)"
    if [[ -n "$DECIDER_SO" ]]; then
      note "  decider.so      = $DECIDER_SO (binary proof decider)"
    else
      note "  decider.so      = <none set; set SOLANA_SQUARED_DECIDER_SO when deploying separate decider>"
    fi
  fi
}

# Build temporary Solana CLI config reading Helius API key from mode-0600 file (never on argv)
write_solana_cli_cfg() {
  local cli_cfg="$DEPLOY_DIR/keys/solana-cli.yml"
  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -r "$HELIUS_API_KEY_FILE" ]] || die "missing Helius API key file: $HELIUS_API_KEY_FILE"
    mkdir -p "$DEPLOY_DIR/keys"
    (
      umask 077
      local key
      key="$(tr -d '\r\n' < "$HELIUS_API_KEY_FILE")"
      printf 'json_rpc_url: "%s/?api-key=%s"\nwebsocket_url: ""\nkeypair_path: ""\naddress_labels: {}\ncommitment: confirmed\n' \
        "${L1_RPC_NODES%/}" "$key" > "$cli_cfg"
    )
  else
    printf '[dry-run] write mode-0600 Solana CLI config %s reading key from %s\n' "$cli_cfg" "$HELIUS_API_KEY_FILE" >&2
  fi
  printf '%s' "$cli_cfg"
}

ensure_program_key() {
  local key_path="$1" label="$2"
  if [[ "$EXECUTE" -eq 1 ]]; then
    mkdir -p "$(dirname "$key_path")"
    if [[ ! -e "$key_path" ]]; then
      (umask 077; "$SOLANA_KEYGEN_CMD" new -s --no-bip39-passphrase -o "$key_path" >/dev/null)
      note "generated new $label program keypair at $key_path (mode 0600)"
    fi
  else
    printf '[dry-run] ensure mode-0600 %s keypair at %s\n' "$label" "$key_path"
  fi
}

pubkey_of_or_placeholder() {
  local key_path="$1" placeholder="$2"
  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -r "$key_path" ]] || die "missing program keypair: $key_path (run 'program' first)"
    "$SOLANA_KEYGEN_CMD" pubkey "$key_path"
  else
    if [[ -r "$key_path" ]] && command -v "$SOLANA_KEYGEN_CMD" >/dev/null 2>&1; then
      "$SOLANA_KEYGEN_CMD" pubkey "$key_path"
    else
      printf '%s' "$placeholder"
    fi
  fi
}

deploy_sbf() {
  local cli_cfg="$1" key_path="$2" so_path="$3" label="$4"
  note "deploying $label: $so_path -> $(basename "$key_path")"
  if [[ "$EXECUTE" -eq 1 ]]; then
    "$SOLANA_CMD" -C "$cli_cfg" -k "$FUNDER_KEY" program deploy \
      --program-id "$key_path" \
      --upgrade-authority "$FUNDER_KEY" \
      --with-compute-unit-price 1000 \
      --max-sign-attempts 20 \
      "$so_path" 2>&1 | sed 's/api-key=[A-Za-z0-9-]*/api-key=<redacted>/g'
    local rc="${PIPESTATUS[0]}"
    [[ "$rc" -eq 0 ]] || die "$label deploy failed (rc=$rc)"
  else
    printf '[dry-run] %s -C %s -k %s program deploy --program-id %s --upgrade-authority %s --with-compute-unit-price 1000 --max-sign-attempts 20 %s\n' \
      "$SOLANA_CMD" "$cli_cfg" "$FUNDER_KEY" "$key_path" "$FUNDER_KEY" "$so_path"
  fi
}

# Read structured fields from network.toml via stdlib tomllib (zero fragile sed/awk)
read_manifest_field() {
  local manifest="$1" expr="$2" fallback="$3"
  if [[ -r "$manifest" ]]; then
    python3 -I - "$manifest" "$expr" <<'PY'
import sys, tomllib
with open(sys.argv[1], "rb") as f:
    data = tomllib.load(f)
cur = data
for part in sys.argv[2].split("."):
    if isinstance(cur, dict) and part in cur:
        cur = cur[part]
    else:
        sys.exit(1)
print(cur)
PY
  else
    printf '%s' "$fallback"
  fi
}

discover_node_names() {
  local dir="$1"
  if [[ -d "$dir" ]] && compgen -G "$dir/*.toml" >/dev/null 2>&1; then
    python3 -I - "$dir" <<'PY'
import glob, os, sys, tomllib
order = {"committee": 0, "sequencer": 1, "watchtower": 2, "light-client": 3, "prover": 4}
found = []
for p in sorted(glob.glob(os.path.join(sys.argv[1], "*.toml"))):
    base = os.path.basename(p)[:-5]
    if base in ("network", "cluster", "front", "front-stage", "front-public"):
        continue
    try:
        with open(p, "rb") as f:
            d = tomllib.load(f)
    except Exception:
        continue
    role = d.get("role")
    if isinstance(role, str):
        found.append((order.get(role, 9), base))
for _, name in sorted(found):
    print(name)
PY
  else
    IFS=',' read -r -a stakes <<< "$PRODUCERS"
    local i
    for ((i = 0; i < ${#stakes[@]}; i++)); do
      printf 'committee-%d\n' "$i"
    done
    printf 'sequencer\n'
    for ((i = 1; i < ${#stakes[@]}; i++)); do
      printf 'producer-%d\n' "$i"
    done
    printf 'watchtower\nlight-client\n'
    for ((i = 0; i < PROVERS; i++)); do
      printf 'prover-%d\n' "$i"
    done
  fi
}

render_node_env() {
  cat <<EOF
SOLANA_SQUARED_L1_RPC_URL=${L1_RPC_NODES}
HELIUS_API_KEY_FILE=${HELIUS_API_KEY_FILE}
SSQ_L1_DIR=${L1_DIR}
SSQ_FLOOR_DIR=${FLOOR_DIR}
SOLANA_SQUARED_TRAMPOLINE_SO=${TRAMPOLINE_SO}
DSIG_SOLANA_SBF_SO=${EXIT_VERIFIER_SO}
DSIG_VULKAN_CACHE_DIR=${VK_CACHE_DIR}
VK_DRIVER_FILES=${VK_DRIVER_FILES_VAL}
RAYON_NUM_THREADS=${RAYON_THREADS}
DSIG_THREADS=${PROVER_THREADS}
EOF
}

render_front_toml() {
  local bind_addr="$1" web_root="$2" node_url="$3" faucet_url="$4" explorer_url="$5" seq_url="$6"
  local behind_toml
  behind_toml="$(python3 -I - "$BEHIND_PROXIES" <<'PY'
import json, sys
items = [x.strip() for x in sys.argv[1].split(",") if x.strip()]
print(json.dumps(items))
PY
)"
  cat <<EOF
bind_addr = "${bind_addr}"
web_root = "${web_root}"
node = "${node_url}"
faucet = "${faucet_url}"
explorer = "${explorer_url}"
sequencer = "${seq_url}"
behind = ${behind_toml}
EOF
  if [[ "$UNIFY_PLAY_ALIAS" -eq 1 ]]; then
    cat <<EOF

# Unified proof-settled network mounted at /play as well as /node (retiring the legacy committee-settled playground).
[[also]]
at = "/play"
node = "${node_url}"
faucet = "${faucet_url}"
explorer = "${explorer_url}"
sequencer = "${seq_url}"
EOF
  fi
}

cmd_program() {
  validate_topology
  validate_sbf_artifacts "$EXECUTE"
  local cli_cfg
  cli_cfg="$(write_solana_cli_cfg)"
  ensure_program_key "$PROGRAM_KEY" "Lean vault_node.so"
  ensure_program_key "$TRAMPOLINE_KEY" "Lean trampoline.so"
  ensure_program_key "$VERIFIER_KEY" "DRGPOOL5 exit verifier dsig_solana_sbf.so"
  deploy_sbf "$cli_cfg" "$PROGRAM_KEY" "$VAULT_NODE_SO" "Lean vault_node.so"
  deploy_sbf "$cli_cfg" "$TRAMPOLINE_KEY" "$TRAMPOLINE_SO" "Lean trampoline.so"
  deploy_sbf "$cli_cfg" "$VERIFIER_KEY" "$EXIT_VERIFIER_SO" "DRGPOOL5 exit verifier"
  if [[ -n "$DECIDER_SO" ]]; then
    ensure_program_key "$DECIDER_KEY" "binary proof decider"
    deploy_sbf "$cli_cfg" "$DECIDER_KEY" "$DECIDER_SO" "binary proof decider"
  fi
}

cmd_network() {
  validate_topology
  validate_sbf_artifacts 0
  if [[ "$EXECUTE" -eq 1 && -e "$NET_DIR" ]]; then
    die "staged network directory already exists: $NET_DIR (refusing to overwrite keys)"
  fi

  local prog_id tramp_id verifier_id
  prog_id="$(pubkey_of_or_placeholder "$PROGRAM_KEY" "<DEVNET_VAULT_NODE_PROGRAM_ID>")"
  tramp_id="$(pubkey_of_or_placeholder "$TRAMPOLINE_KEY" "<DEVNET_TRAMPOLINE_PROGRAM_ID>")"
  verifier_id="$(pubkey_of_or_placeholder "$VERIFIER_KEY" "<DEVNET_EXIT_VERIFIER_PROGRAM_ID>")"

  run_cmd mkdir -p "$VK_CACHE_DIR"
  run_cmd chmod 700 "$VK_CACHE_DIR"

  local env_stage="$DEPLOY_DIR/node-$REV.env"
  render_node_env | write_file_or_preview "$env_stage" 600

  local keygen_args=(
    "$BIN" keygen
    --out-dir "$NET_DIR"
    --l1-rpc-url "$L1_RPC_PUBLIC"
    --execution l1-proof
    --program-id "$prog_id"
    --trampoline-program-id "$tramp_id"
    --exit-verifier "$verifier_id"
    --producers "$PRODUCERS"
    --seats "$SEATS"
    --slot-orders
    --ticket-bits "$TICKET_BITS"
    --tickets "$TICKETS"
    --relays "$RELAYS"
    --pool-lamports "$POOL_LAMPORTS"
    --faucet-lamports "$FAUCET_LAMPORTS"
    --lease-slots "$LEASE_SLOTS"
    --unbond-slots "$UNBOND_SLOTS"
    --wind-slots "$WIND_SLOTS"
    --max-seqs "$MAX_SEQS"
    --first-epoch "$FIRST_EPOCH"
    --base-port "$BASE_PORT"
    --provers "$PROVERS"
    --name "$NETWORK_NAME"
    --public-url "$PUBLIC_URL"
  )
  if [[ "$USE_GPU" -eq 1 ]]; then
    keygen_args+=(--gpu)
  fi
  if [[ "$WITH_CREDENTIALS" -eq 1 ]]; then
    keygen_args+=(--credentials --credentials-faucet "${SSQ_CREDENTIALS_FAUCET:-http://$STAGE_FAUCET_ADDR}")
  fi

  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -x "$BIN" ]] || die "solana-squared binary not executable: $BIN"
    # Verify binary supports new --trampoline-program-id / --tickets / --relays flags
    local help_out
    help_out="$("$BIN" keygen --help 2>&1 || true)"
    for req_flag in --trampoline-program-id --tickets --relays; do
      grep -q -- "$req_flag" <<<"$help_out" || die "$BIN keygen lacks $req_flag — rebuild solana-squared from current main"
    done
    (
      set -a
      # shellcheck disable=SC1090
      source "$env_stage"
      set +a
      if [[ -n "$EXEC_WRAPPER" ]]; then
        # shellcheck disable=SC2086
        $EXEC_WRAPPER "${keygen_args[@]}"
      else
        "${keygen_args[@]}"
      fi
    )
    mv "$env_stage" "$NET_DIR/node.env"
    # Preserve existing Devnet payer & faucet keys if present (read-only copy, never printed)
    if [[ -r "$DEPLOY_DIR/net-fi/keys/payer.key" && -r "$DEPLOY_DIR/net-fi/keys/faucet.key" ]]; then
      cp -p "$DEPLOY_DIR/net-fi/keys/payer.key" "$DEPLOY_DIR/net-fi/keys/faucet.key" "$NET_DIR/keys/"
      note "copied existing payer.key and faucet.key into $NET_DIR/keys/"
    fi
    # Tune gather_ms across sequencer & producers cleanly
    for cfg in "$NET_DIR"/sequencer.toml "$NET_DIR"/producer-*.toml; do
      [[ -f "$cfg" ]] || continue
      python3 -I - "$cfg" "$GATHER_MS" <<'PY'
import re, sys
path, ms = sys.argv[1], sys.argv[2]
with open(path, "r", encoding="utf-8") as f:
    text = f.read()
if re.search(r"^gather_ms\s*=", text, re.M):
    text = re.sub(r"^gather_ms\s*=.*$", f"gather_ms = {ms}", text, flags=re.M)
else:
    text += f"\ngather_ms = {ms}\n"
with open(path, "w", encoding="utf-8") as f:
    f.write(text)
PY
    done
    chmod 600 "$NET_DIR"/*.toml
    mkdir -p "$NET_DIR/logs"

    # Hard post-keygen audit: refuse any regression to committee mode, --no-pool, or missing tickets/relays/GPU
    python3 -I - "$NET_DIR" "$USE_GPU" <<'PY'
import os, sys, tomllib
net_dir, want_gpu = sys.argv[1], sys.argv[2] == "1"
with open(os.path.join(net_dir, "network.toml"), "rb") as f:
    m = tomllib.load(f)
assert m.get("execution", {}).get("mode") == "l1-zk-proof", "execution.mode must be l1-zk-proof"
assert "genesis_pool" in m and m["genesis_pool"] is not None, "genesis_pool missing (--no-pool forbidden)"
assert "ticket_slab" in m and m["ticket_slab"] is not None, "ticket_slab missing (GGM tickets required)"
assert "relays" in m and m["relays"] is not None, "relays missing (2 HORNET relays required)"
assert m["relays"]["first"]["seat"] != m["relays"]["second"]["seat"], "HORNET relays must be vouched by distinct seats"
assert "producers" in m and len(m["producers"].get("list", [])) >= 4, "multi-seat producers (>= 4) required"
assert m.get("trampoline_program_id_hex"), "trampoline_program_id_hex missing"
if want_gpu:
    p0 = os.path.join(net_dir, "prover-0.toml")
    with open(p0, "rb") as f:
        pc = tomllib.load(f)
    assert pc.get("gpu") is True, "prover-0.toml must have gpu = true"
print("[stage-helius-devnet] post-keygen manifest audit passed (l1-zk-proof + DRGPOOL5 + GGM ticket_slab + 2 HORNET relays + multi-seat producers + VkPipelineCache)")
PY
  else
    printf '[dry-run] %s\n' "$(quote_cmd "${keygen_args[@]}")"
    printf '[dry-run] mv %s %s/node.env\n' "$env_stage" "$NET_DIR"
    printf '[dry-run] cp -p %s/net-fi/keys/payer.key %s/net-fi/keys/faucet.key %s/keys/\n' "$DEPLOY_DIR" "$DEPLOY_DIR" "$NET_DIR"
    printf '[dry-run] set gather_ms = %s on sequencer.toml and producer-*.toml; chmod 600 %s/*.toml; mkdir -p %s/logs\n' "$GATHER_MS" "$NET_DIR" "$NET_DIR"
  fi

  local lc_url seq_url
  lc_url="$(read_manifest_field "$NET_DIR/network.toml" "light_client_url" "http://127.0.0.1:$((BASE_PORT + 2))")"
  seq_url="$(read_manifest_field "$NET_DIR/network.toml" "sequencer_url" "http://127.0.0.1:$((BASE_PORT + 1))")"
  render_front_toml "$PUBLIC_BIND_ADDR" "$DEPLOY_DIR/web/current" "$lc_url" "http://$PUBLIC_FAUCET_ADDR" "http://$PUBLIC_EXPLORER_ADDR" "$seq_url" \
    | write_file_or_preview "$NET_DIR/front.toml" 644
}

cmd_bootstrap() {
  validate_topology
  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -r "$NET_DIR/node.env" ]] || die "missing $NET_DIR/node.env (run 'network' first)"
    (
      set -a
      # shellcheck disable=SC1090
      source "$NET_DIR/node.env"
      set +a
      "$BIN" bootstrap --dir "$NET_DIR" --funder-key "$FUNDER_KEY" "${EXTRA_ARGS[@]}"
    )
  else
    printf '[dry-run] (set -a; source %s/node.env; set +a; %s)\n' \
      "$NET_DIR" "$(quote_cmd "$BIN" bootstrap --dir "$NET_DIR" --funder-key "$FUNDER_KEY" "${EXTRA_ARGS[@]}")"
  fi
}

cmd_up() {
  validate_topology
  local node_names=()
  while IFS= read -r n; do
    [[ -n "$n" ]] && node_names+=("$n")
  done < <(discover_node_names "$NET_DIR")

  local n mem
  for n in "${node_names[@]}"; do
    mem="$NODE_MEMORY_MAX"
    [[ "$n" == prover-* ]] && mem="$PROVER_MEMORY_MAX"
    local unit_args=(
      systemd-run --user -q "--unit=ssqnew-$n"
      -p "EnvironmentFile=$NET_DIR/node.env"
      -p "MemoryMax=$mem"
      -p "UMask=0077"
      -p "NoNewPrivileges=true"
      -p "StandardOutput=append:$NET_DIR/logs/$n.log"
      -p "StandardError=append:$NET_DIR/logs/$n.log"
      "$BIN" node --config "$NET_DIR/$n.toml"
    )
    run_cmd "${unit_args[@]}"
  done

  # Start the 2 seat-vouched dregg-onion HORNET relays (second before first) + local onion-gateway
  local r1_addr r1_key r2_addr door_addr
  r1_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.first.addr" "127.0.0.1:$((BASE_PORT + 76))")"
  r1_key="$(read_manifest_field "$NET_DIR/network.toml" "relays.first.key_hex" "<RELAY_FIRST_KEY_HEX>")"
  r2_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.second.addr" "127.0.0.1:$((BASE_PORT + 77))")"
  door_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.door.addr" "127.0.0.1:$((BASE_PORT + 78))")"

  run_cmd systemd-run --user -q --unit=ssqnew-relay-second \
    -p "MemoryMax=1G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/relay-second.log" \
    -p "StandardError=append:$NET_DIR/logs/relay-second.log" \
    "$BIN" onion-relay --key-file "$NET_DIR/keys/relay-second.key" \
      --bind-addr "$r2_addr" --next "$door_addr" --ingress-key "$r1_key"

  run_cmd systemd-run --user -q --unit=ssqnew-relay-first \
    -p "MemoryMax=1G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/relay-first.log" \
    -p "StandardError=append:$NET_DIR/logs/relay-first.log" \
    "$BIN" onion-relay --key-file "$NET_DIR/keys/relay-first.key" \
      --bind-addr "$r1_addr" --next "$r2_addr"

  run_cmd systemd-run --user -q --unit=ssqnew-onion-gateway \
    -p "MemoryMax=1G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/onion-gateway.log" \
    -p "StandardError=append:$NET_DIR/logs/onion-gateway.log" \
    "$BIN" onion-gateway --network "$NET_DIR/network.toml" --bind-addr "$STAGE_ONION_GW_ADDR"

  if [[ "$EXECUTE" -eq 1 ]]; then
    sleep 3
    systemctl --user --no-pager --plain list-units 'ssqnew-*' | cat
  fi
}

cmd_down() {
  local units=() n
  while IFS= read -r n; do
    [[ -n "$n" ]] && units+=("ssqnew-$n")
  done < <(discover_node_names "$NET_DIR")
  units+=(ssqnew-onion-gateway ssqnew-relay-first ssqnew-relay-second)
  if [[ "$EXECUTE" -eq 1 ]]; then
    systemctl --user stop "${units[@]}" 2>/dev/null || true
    systemctl --user reset-failed "${units[@]}" 2>/dev/null || true
  else
    printf '[dry-run] %s\n' "$(quote_cmd systemctl --user stop "${units[@]}")"
  fi
}

cmd_stage() {
  local web="${WEB_TAG:-${EXTRA_ARGS[0]:-}}"
  [[ -n "$web" ]] || die "stage requires --web <WEB_TAG> (or positional WEB_TAG under $DEPLOY_DIR/web/<TAG>)"
  local web_root="$DEPLOY_DIR/web/$web"
  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -s "$web_root/index.html" ]] || die "missing built web app: $web_root/index.html"
  fi

  local lc_url seq_url
  lc_url="$(read_manifest_field "$NET_DIR/network.toml" "light_client_url" "http://127.0.0.1:$((BASE_PORT + 2))")"
  seq_url="$(read_manifest_field "$NET_DIR/network.toml" "sequencer_url" "http://127.0.0.1:$((BASE_PORT + 1))")"

  render_front_toml "$STAGE_BIND_ADDR" "$web_root" "$lc_url" "http://$STAGE_FAUCET_ADDR" "http://$STAGE_EXPLORER_ADDR" "$seq_url" \
    | write_file_or_preview "$NET_DIR/front-stage.toml" 644

  run_cmd systemd-run --user -q --unit=ssqnew-faucet \
    -p "EnvironmentFile=$NET_DIR/node.env" -p "MemoryMax=2G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/faucet.log" \
    -p "StandardError=append:$NET_DIR/logs/faucet.log" \
    "$BIN" faucet --network "$NET_DIR/network.toml" --key-file "$NET_DIR/keys/faucet.key" \
      --ledger "$NET_DIR/faucet-paid.txt" --bind-addr "$STAGE_FAUCET_ADDR" \
      --here 20000000 --above 3000000 --daily 50

  run_cmd systemd-run --user -q --unit=ssqnew-explorer \
    -p "EnvironmentFile=$NET_DIR/node.env" -p "MemoryMax=2G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/explorer.log" \
    -p "StandardError=append:$NET_DIR/logs/explorer.log" \
    "$BIN" explorer --network "$NET_DIR/network.toml" --data "$NET_DIR/explorer" \
      --bind-addr "$STAGE_EXPLORER_ADDR"

  run_cmd systemd-run --user -q --unit=ssqnew-front \
    -p "MemoryMax=2G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/front.log" \
    -p "StandardError=append:$NET_DIR/logs/front.log" \
    "$BIN" front --config "$NET_DIR/front-stage.toml"

  if [[ "$EXECUTE" -eq 1 ]]; then
    sleep 2
    systemctl --user is-active ssqnew-faucet ssqnew-explorer ssqnew-front
    note "staged unified front live at http://$STAGE_BIND_ADDR (serving /node and /play/node)"
  fi
}

cmd_unstage() {
  local units=(ssqnew-front ssqnew-explorer ssqnew-faucet)
  if [[ "$EXECUTE" -eq 1 ]]; then
    systemctl --user stop "${units[@]}" 2>/dev/null || true
    systemctl --user reset-failed "${units[@]}" 2>/dev/null || true
  else
    printf '[dry-run] %s\n' "$(quote_cmd systemctl --user stop "${units[@]}")"
  fi
}

cmd_seed() {
  if [[ -n "$STAGE_SEED_CMD" ]]; then
    if [[ "$EXECUTE" -eq 1 ]]; then
      (
        set -a
        [[ -r "$NET_DIR/node.env" ]] && source "$NET_DIR/node.env"
        export NETWORK_DIR="$NET_DIR"
        export NETWORK_MANIFEST="$NET_DIR/network.toml"
        export SOLANA_SQUARED_BIN="$BIN"
        export PAYER_KEY="$NET_DIR/keys/payer.key"
        export STAGE_URL="http://$STAGE_BIND_ADDR"
        set +a
        bash -lc "$STAGE_SEED_CMD"
      )
    else
      printf '[dry-run] NETWORK_DIR=%s NETWORK_MANIFEST=%s/network.toml SOLANA_SQUARED_BIN=%s PAYER_KEY=%s/keys/payer.key STAGE_URL=http://%s bash -lc %q\n' \
        "$NET_DIR" "$NET_DIR" "$BIN" "$NET_DIR" "$STAGE_BIND_ADDR" "$STAGE_SEED_CMD"
    fi
    return
  fi

  local seed_args=("$BIN" seed-demo --dir "$NET_DIR" --manifest "$NET_DIR/network.toml" --payer-key "$NET_DIR/keys/payer.key" "${EXTRA_ARGS[@]}")
  if [[ "$EXECUTE" -eq 1 ]]; then
    (
      set -a
      [[ -r "$NET_DIR/node.env" ]] && source "$NET_DIR/node.env"
      set +a
      "${seed_args[@]}"
    )
  else
    printf '[dry-run] (set -a; source %s/node.env; set +a; %s)\n' "$NET_DIR" "$(quote_cmd "${seed_args[@]}")"
  fi
}

cmd_journey() {
  local args=("$BIN" journey --dir "$NET_DIR" --payer-key "$NET_DIR/keys/payer.key" "${EXTRA_ARGS[@]}")
  if [[ "$EXECUTE" -eq 1 ]]; then
    (
      set -a
      # shellcheck disable=SC1090
      source "$NET_DIR/node.env"
      set +a
      "${args[@]}"
    )
  else
    printf '[dry-run] (set -a; source %s/node.env; set +a; %s)\n' "$NET_DIR" "$(quote_cmd "${args[@]}")"
  fi
}

cmd_playwright() {
  local script="$REPO_ROOT/dreggference/web/scripts/demo-flow-e2e.mjs"
  local stage_url="http://$STAGE_BIND_ADDR"
  local onion_url="http://$STAGE_ONION_GW_ADDR"
  local pw_args=(node "$script" --stage-url "$stage_url" --onion-url "$onion_url")
  if [[ -n "$PLAYWRIGHT_SHOTS" ]]; then
    pw_args+=(--shots "$PLAYWRIGHT_SHOTS")
  fi
  pw_args+=("${EXTRA_ARGS[@]}")

  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -r "$script" ]] || die "missing Playwright gate script: $script"
    NODE_PATH="$PLAYWRIGHT_NODE_MODULES" STAGE_URL="$stage_url" ONION_URL="$onion_url" "${pw_args[@]}"
    date -u +%FT%TZ > "$NET_DIR/.playwright-ok"
    note "Playwright browser + wallet-ext gate passed (stamped $NET_DIR/.playwright-ok)"
  else
    printf '[dry-run] NODE_PATH=%s STAGE_URL=%s ONION_URL=%s %s\n' \
      "$PLAYWRIGHT_NODE_MODULES" "$stage_url" "$onion_url" "$(quote_cmd "${pw_args[@]}")"
  fi
}

cmd_stranger() {
  local script="$REPO_ROOT/dreggference/web/scripts/stranger-journey-e2e.mjs"
  local stage_url="http://$STAGE_BIND_ADDR"
  local sw_args=(node "$script" --site "$stage_url")
  if [[ -n "$PLAYWRIGHT_SHOTS" ]]; then
    sw_args+=(--shots "$PLAYWRIGHT_SHOTS")
  fi
  sw_args+=("${EXTRA_ARGS[@]}")

  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -r "$script" ]] || die "missing incognito stranger Playwright script: $script"
    NODE_PATH="$PLAYWRIGHT_NODE_MODULES" STAGE_URL="$stage_url" "${sw_args[@]}"
    note "Incognito zero-extension stranger journey passed against $stage_url"
  else
    printf '[dry-run] NODE_PATH=%s STAGE_URL=%s %s\n' \
      "$PLAYWRIGHT_NODE_MODULES" "$stage_url" "$(quote_cmd "${sw_args[@]}")"
  fi
}

render_relay_unit() {
  local which="$1" bind_addr="$2" next_addr="$3" ingress_key="${4:-}"
  local extra=""
  [[ -n "$ingress_key" ]] && extra=" --ingress-key $ingress_key"
  cat <<EOF
[Unit]
Description=Solana² Devnet HORNET relay (${which})
Wants=network-online.target
After=network-online.target
StartLimitIntervalSec=0

[Service]
Type=exec
ExecStart=${DEPLOY_DIR}/bin/current/solana-squared onion-relay --key-file ${DEPLOY_DIR}/net-fi/keys/relay-${which}.key --bind-addr ${bind_addr} --next ${next_addr}${extra}
Restart=always
RestartSec=2
LimitNOFILE=65536
MemoryMax=1G
UMask=0077
NoNewPrivileges=true
StandardOutput=append:${DEPLOY_DIR}/net-fi/logs/relay-${which}.log
StandardError=append:${DEPLOY_DIR}/net-fi/logs/relay-${which}.log

[Install]
WantedBy=default.target
EOF
}

cmd_sync_manifest() {
  local toml_out="$REPO_ROOT/dreggference/web/ops/network/devnet.toml"
  local json_out="$REPO_ROOT/dreggference/web/ops/network/devnet.json"
  local manifest_in="$NET_DIR/network.toml"

  if [[ "$EXECUTE" -eq 0 ]]; then
    printf '[dry-run] %s manifest --dir %s > %s\n' "$BIN" "$NET_DIR" "$toml_out"
    printf '[dry-run] update %s from %s (program_id, trampoline_program_id, exit_verifier, vault, token_mint, operator, committee, producers, execution, relays, anchor, node)\n' \
      "$json_out" "$manifest_in"
    return 0
  fi

  [[ -r "$manifest_in" ]] || die "missing staged manifest: $manifest_in"
  [[ -x "$BIN" ]] || die "solana-squared binary not executable: $BIN"

  "$BIN" manifest --dir "$NET_DIR" > "$toml_out"
  note "exported public manifest to $toml_out"

  python3 -I - "$manifest_in" "$json_out" "$PUBLIC_URL" <<'PY'
import json, sys, tomllib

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

manifest_path, json_path, public_url = sys.argv[1], sys.argv[2], sys.argv[3]
with open(manifest_path, "rb") as f:
    m = tomllib.load(f)
with open(json_path, "r", encoding="utf-8") as f:
    doc = json.load(f)

ex = m.get("execution", {})
room_raw = str(ex.get("room", "open"))
room_name, _, key_keccak = room_raw.partition(":")
ssq = doc.setdefault("solana_squared", {})
ssq["name"] = m.get("name", ssq.get("name", "Solana² Devnet"))
ssq["rpc"] = m.get("l1_rpc_url", "https://api.devnet.solana.com")
ssq["program_id"] = b58(m["program_id_hex"])
if m.get("trampoline_program_id_hex"):
    ssq["trampoline_program_id"] = b58(m["trampoline_program_id_hex"])
if m.get("genesis_pool", {}).get("exit_verifier_hex"):
    ssq["exit_verifier"] = b58(m["genesis_pool"]["exit_verifier_hex"])
ssq["vault"] = b58(m["vault_address_hex"])
ssq["token_mint"] = b58(m["dregg_mint_hex"])
ssq["operator"] = b58(m["operator_pubkey_hex"])
ssq["committee"] = [b58(mem["ed25519_pubkey_hex"]) for mem in m.get("members", [])]
if m.get("producers", {}).get("list"):
    ssq["producers"] = [
        {"pubkey": b58(p["ed25519_pubkey_hex"]), "stake": p["stake"]}
        for p in m["producers"]["list"]
    ]
ssq["execution"] = {
    "mode": ex.get("mode", "l1-zk-proof"),
    "room": room_name,
    **({"key_keccak256": key_keccak} if key_keccak else {}),
}
ssq["profile"] = m.get("profile", "everyday80")
ssq["lease_slots"] = m.get("lease_slots")
ssq["unbond_slots"] = m.get("unbond_slots")
ssq["wind_slots"] = m.get("wind_slots")
ssq["ticket_bits"] = m.get("ticket_bits")
ssq["chain"] = m.get("chain_digest_hex")
ssq["instance"] = m.get("step_instance_hex")
ssq["anchor"] = m.get("handoff_hex")
ssq["node"] = m.get("public_url") or public_url
ssq["first_epoch_batches"] = m.get("first_epoch_seqs")
ssq["epoch_batches"] = m.get("max_seqs_per_epoch")
if m.get("relays"):
    ssq["relays"] = {
        "first_seat": m["relays"]["first"]["seat"],
        "second_seat": m["relays"]["second"]["seat"],
    }

with open(json_path, "w", encoding="utf-8") as f:
    json.dump(doc, f, indent=2)
    f.write("\n")
PY
  note "updated $json_out from $manifest_in"
}

cmd_swap() {
  local web="${WEB_TAG:-${EXTRA_ARGS[0]:-}}"
  [[ -n "$web" ]] || die "swap requires --web <WEB_TAG> (or positional WEB_TAG under $DEPLOY_DIR/web/<TAG>)"
  validate_topology

  if [[ "$EXECUTE" -eq 1 && "$CONFIRM_PUBLIC_CUTOVER" -ne 1 ]]; then
    die "refusing public cutover 'swap' without BOTH --execute-stage AND --confirm-public-cutover"
  fi

  local node_names=() n new_units=()
  while IFS= read -r n; do
    [[ -n "$n" ]] && node_names+=("$n")
  done < <(discover_node_names "$NET_DIR")
  for n in "${node_names[@]}"; do
    new_units+=("solana2@$n")
  done
  new_units+=(solana2-relay-second solana2-relay-first solana2-faucet solana2-explorer solana2-front)

  local r1_addr r1_key r2_addr door_addr
  r1_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.first.addr" "127.0.0.1:$((BASE_PORT + 76))")"
  r1_key="$(read_manifest_field "$NET_DIR/network.toml" "relays.first.key_hex" "<RELAY_FIRST_KEY_HEX>")"
  r2_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.second.addr" "127.0.0.1:$((BASE_PORT + 77))")"
  door_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.door.addr" "127.0.0.1:$((BASE_PORT + 78))")"

  if [[ "$EXECUTE" -eq 0 ]]; then
    note "DRY-RUN public cutover plan (pass --execute-stage --confirm-public-cutover to execute):"
    note "  1. Verify $DEPLOY_DIR/web/$web/index.html, $NET_DIR/.playwright-ok, and non-existence of $DEPLOY_DIR/net-before-$REV"
    note "  2. Stop staged ssqnew-* units (down + unstage)"
    note "  3. Record rollback pointers (web/current, bin/current, bin/door, solana2-play active state) into $DEPLOY_DIR/swap-$REV.was"
    note "  4. Stop active live solana2@*, solana2-{faucet,explorer,front,relay-first,relay-second}, AND retire legacy committee-settled solana2-play.service"
    note "  5. Install updated relay units (solana2-relay-first.service, solana2-relay-second.service) and prover MemoryMax=$PROVER_MEMORY_MAX drop-in"
    note "  6. Flip symlinks: net-fi -> $NET_DIR, bin/current -> $BIN_TAG, bin/door -> current, web/current -> $web"
    note "  7. Start unified proof-settled units: ${new_units[*]}"
    note "  8. Export tracked dreggference/web/ops/network/devnet.{toml,json} via 'sync-manifest'"
    render_relay_unit "second" "$r2_addr" "$door_addr" "$r1_key" | write_file_or_preview "$HOME/.config/systemd/user/solana2-relay-second.service" 644
    render_relay_unit "first" "$r1_addr" "$r2_addr" "" | write_file_or_preview "$HOME/.config/systemd/user/solana2-relay-first.service" 644
    return 0
  fi

  [[ -s "$DEPLOY_DIR/web/$web/index.html" ]] || die "missing built web app: $DEPLOY_DIR/web/$web/index.html"
  [[ ! -e "$DEPLOY_DIR/net-before-$REV" ]] || die "backup symlink $DEPLOY_DIR/net-before-$REV already exists"
  if [[ "$SKIP_PLAYWRIGHT_STAMP" -ne 1 && ! -s "$NET_DIR/.playwright-ok" ]]; then
    die "missing $NET_DIR/.playwright-ok: run 'playwright --execute-stage' first (or pass --skip-playwright-stamp)"
  fi

  cmd_down
  cmd_unstage

  local was_file="$DEPLOY_DIR/swap-$REV.was"
  local play_was="inactive"
  if systemctl --user is-active --quiet solana2-play.service 2>/dev/null; then
    play_was="active"
  fi
  {
    readlink "$DEPLOY_DIR/web/current" || echo ""
    readlink "$DEPLOY_DIR/bin/current" || echo ""
    readlink "$DEPLOY_DIR/bin/door" || echo ""
    printf '%s\n' "$play_was"
    systemctl --user --no-pager --plain --state=active list-units 'solana2@*' | awk '{print $1}' | paste -sd' ' -
  } > "$was_file"

  # Stop all currently running solana2* services including legacy committee-settled solana2-play
  local running_units=()
  while IFS= read -r u; do
    [[ -n "$u" ]] && running_units+=("$u")
  done < <(systemctl --user --no-pager --plain --state=active list-units 'solana2*' | awk '{print $1}')
  if (( ${#running_units[@]} > 0 )); then
    systemctl --user stop "${running_units[@]}"
  fi

  # Install HORNET relay user units + prover memory drop-in
  render_relay_unit "second" "$r2_addr" "$door_addr" "$r1_key" | write_file_or_preview "$HOME/.config/systemd/user/solana2-relay-second.service" 644
  render_relay_unit "first" "$r1_addr" "$r2_addr" "" | write_file_or_preview "$HOME/.config/systemd/user/solana2-relay-first.service" 644
  printf '[Service]\nMemoryMax=%s\n' "$PROVER_MEMORY_MAX" \
    | write_file_or_preview "$HOME/.config/systemd/user/solana2@prover-0.service.d/memory.conf" 644
  systemctl --user daemon-reload

  mv "$DEPLOY_DIR/net-fi" "$DEPLOY_DIR/net-before-$REV"
  ln -sfn "$NET_DIR" "$DEPLOY_DIR/net-fi"
  ln -sfn "$BIN_TAG" "$DEPLOY_DIR/bin/current"
  ln -sfn current "$DEPLOY_DIR/bin/door"
  ln -sfn "$web" "$DEPLOY_DIR/web/current"

  systemctl --user start "${new_units[@]}"
  sleep 3
  systemctl --user --no-pager --plain list-units 'solana2*' | cat

  cmd_sync_manifest
}

cmd_back() {
  if [[ "$EXECUTE" -eq 1 && "$CONFIRM_PUBLIC_CUTOVER" -ne 1 ]]; then
    die "refusing public rollback 'back' without BOTH --execute-stage AND --confirm-public-cutover"
  fi

  local was_file="$DEPLOY_DIR/swap-$REV.was"
  if [[ "$EXECUTE" -eq 0 ]]; then
    note "DRY-RUN rollback plan (pass --execute-stage --confirm-public-cutover to execute):"
    note "  1. Stop all active solana2* units"
    note "  2. Restore net-fi from $DEPLOY_DIR/net-before-$REV"
    note "  3. Restore web/current, bin/current, bin/door, and prior solana2@* (+ solana2-play if active) from $was_file"
    return 0
  fi

  [[ -r "$was_file" ]] || die "missing rollback record: $was_file"
  [[ -L "$DEPLOY_DIR/net-fi" ]] || die "$DEPLOY_DIR/net-fi is not a symlink"
  [[ -e "$DEPLOY_DIR/net-before-$REV" ]] || die "missing backup target: $DEPLOY_DIR/net-before-$REV"

  local running_units=()
  while IFS= read -r u; do
    [[ -n "$u" ]] && running_units+=("$u")
  done < <(systemctl --user --no-pager --plain --state=active list-units 'solana2*' | awk '{print $1}')
  if (( ${#running_units[@]} > 0 )); then
    systemctl --user stop "${running_units[@]}"
  fi

  rm "$DEPLOY_DIR/net-fi"
  mv "$DEPLOY_DIR/net-before-$REV" "$DEPLOY_DIR/net-fi"
  local prev_web prev_bin prev_door prev_play prev_nodes
  prev_web="$(sed -n 1p "$was_file")"
  prev_bin="$(sed -n 2p "$was_file")"
  prev_door="$(sed -n 3p "$was_file")"
  prev_play="$(sed -n 4p "$was_file")"
  prev_nodes="$(sed -n 5p "$was_file")"
  [[ -n "$prev_web" ]] && ln -sfn "$prev_web" "$DEPLOY_DIR/web/current"
  [[ -n "$prev_bin" ]] && ln -sfn "$prev_bin" "$DEPLOY_DIR/bin/current"
  [[ -n "$prev_door" ]] && ln -sfn "$prev_door" "$DEPLOY_DIR/bin/door"

  local restore_units=(solana2-faucet solana2-explorer solana2-front)
  if [[ -n "$prev_nodes" ]]; then
    # shellcheck disable=SC2206
    restore_units=($prev_nodes "${restore_units[@]}")
  fi
  if [[ "$prev_play" == "active" ]]; then
    restore_units+=(solana2-play.service)
  fi
  systemctl --user start "${restore_units[@]}"
  sleep 3
  systemctl --user --no-pager --plain list-units 'solana2*' | cat
}

cmd_status() {
  note "mode=$([[ "$EXECUTE" -eq 1 ]] && echo execute || echo dry-run) rev=$REV deploy_dir=$DEPLOY_DIR net_dir=$NET_DIR"
  if command -v systemctl >/dev/null 2>&1; then
    systemctl --user --no-pager --plain list-units 'ssqnew-*' 2>/dev/null || true
  fi
  if command -v curl >/dev/null 2>&1; then
    local stage_url="http://$STAGE_BIND_ADDR"
    note "staged /node/network ($stage_url/node/network):"
    curl -fsS --max-time 5 "$stage_url/node/network" 2>/dev/null | head -c 800 || echo "<not reachable>"
    echo
  fi
}

case "$SUBCMD" in
  program)    cmd_program ;;
  network)    cmd_network ;;
  bootstrap)  cmd_bootstrap ;;
  up)         cmd_up ;;
  down)       cmd_down ;;
  stage)      cmd_stage ;;
  unstage)    cmd_unstage ;;
  seed)       cmd_seed ;;
  journey)    cmd_journey ;;
  playwright)    cmd_playwright ;;
  stranger)      cmd_stranger ;;
  sync-manifest) cmd_sync_manifest ;;
  swap)          cmd_swap ;;
  back)       cmd_back ;;
  status)     cmd_status ;;
  *)          die "unknown subcommand: $SUBCMD (try --help)" ;;
esac

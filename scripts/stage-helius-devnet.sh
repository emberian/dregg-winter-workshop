#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Tracked, auditable staging and unified cutover script for Solana² on Solana Devnet.
#
# Defaults strictly to --dry-run. Staging steps never touch running production units
# (`solana2@*`, `solana2-front`, `solana2-faucet`, `solana2-explorer`)
# or the active `net-fi` symlink; they run isolated transient `ssqnew-*` user units
# with a local staged front at `127.0.0.1:18847`.
#
# Run network before program. Keygen chooses the four identities and pins
# the two external verifier circuits. Only swap and back control public units.
set -euo pipefail
umask 077

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"

# Load trusted operator settings before defaults. CLI options win.
ENV_BUNDLE_PRE="${SSQ_BUNDLE:-${BUNDLE:-}}"
ENV_REV_PRE="${SSQ_REV:-}"
ENV_FILE="${SSQ_STAGE_ENV_FILE:-}"
env_root="${SSQ_DEPLOY_DIR:-$HOME/solana-squared-devnet}"
for ((i=1; i <= $#; i++)); do
  case "${!i}" in
    --) break ;;
    --env-file|--deploy-dir)
      opt="${!i}"
      i=$((i + 1))
      (( i <= $# )) || { echo "$opt requires a path" >&2; exit 2; }
      if [[ "$opt" == --env-file ]]; then ENV_FILE="${!i}"; else env_root="${!i}"; fi ;;
  esac
done
if [[ -z "$ENV_FILE" && -r "$env_root/operator.env" ]]; then ENV_FILE="$env_root/operator.env"; fi
if [[ -n "$ENV_FILE" ]]; then
  [[ -r "$ENV_FILE" ]] || { echo "cannot read $ENV_FILE" >&2; exit 2; }
  set -a
  # shellcheck disable=SC1090
  source "$ENV_FILE"
  set +a
fi
EXECUTE=0
CONFIRM_PUBLIC_CUTOVER=0
DEPLOY_DIR="${SSQ_DEPLOY_DIR:-$HOME/solana-squared-devnet}"
REV="${SSQ_REV:-$(git -C "$REPO_ROOT" rev-parse --short=9 HEAD 2>/dev/null || echo dev)}"
BIN_TAG="${SSQ_BIN_TAG:-$REV}"
BIN="${SOLANA_SQUARED_BIN:-}"
WEB_TAG="${SSQ_WEB_TAG:-}"

# Record which program/artifact env overrides were explicitly set (before $REPO_ROOT defaults) so `upgrade` without `--bundle` only compares explicit overrides.
EXPLICIT_CHECKS_SO="${SSQ_CHECKS_SO:-}"
EXPLICIT_NOTES_SO="${DSIG_SOLANA_SBF_SO:-}"
EXPLICIT_VAULT_NODE_SO="${VAULT_NODE_SO:-}"
EXPLICIT_VAULT_NODE_OPCODES="${VAULT_NODE_OPCODES:-}"
EXPLICIT_STAKE_SO="${SOLANA_SQUARED_STAKE_SO:-}"
EXPLICIT_STAKE_OPCODES="${STAKE_OPCODES:-}"
EXPLICIT_TRAMPOLINE_SO="${SOLANA_SQUARED_TRAMPOLINE_SO:-${TRAMPOLINE_SO:-}}"
EXPLICIT_LAST_PROOF_SO="${SOLANA_SQUARED_LAST_PROOF_SO:-}"
EXPLICIT_ESCAPE_SO="${SOLANA_SQUARED_ESCAPE_SO:-}"
EXPLICIT_L1_DIR="${SSQ_L1_DIR:-}"
EXPLICIT_FLOOR_DIR="${SSQ_FLOOR_DIR:-}"

# Which vault settles the batches. `custody`: Lean's vault_node.so beside a program that verifies the network's batches (last_proof.so) and one that
# writes the receipts by which accounts leave it frozen (escape_item.so), for a private note on the word of dsig_solana_sbf.so. An operator whose verifier writes those too names its circuit in
# SOLANA_SQUARED_ESCAPE_CIRCUIT.
# `checks`: solana_squared_sbf.so, which checks each batch's proof itself, with dsig_solana_sbf.so for private notes that leave a frozen vault.
VAULT_KIND="${SSQ_VAULT:-custody}"
CHECKS_SO="${SSQ_CHECKS_SO:-$REPO_ROOT/dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so}"
NOTES_SO="${DSIG_SOLANA_SBF_SO:-$REPO_ROOT/dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so}"

# Lean & verifier SBF binaries (single source of truth for Devnet staging & cutover)
VAULT_NODE_SO="${VAULT_NODE_SO:-$REPO_ROOT/dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so}"
VAULT_NODE_OPCODES="${VAULT_NODE_OPCODES:-${VAULT_NODE_SO%.so}.opcodes}"
STAKE_SO="${SOLANA_SQUARED_STAKE_SO:-$REPO_ROOT/dsig-v2/crates/crossing-counter-sbf/artifacts/stake.so}"
STAKE_OPCODES="${STAKE_OPCODES:-${STAKE_SO%.so}.opcodes}"
TRAMPOLINE_SO="${SOLANA_SQUARED_TRAMPOLINE_SO:-${TRAMPOLINE_SO:-$REPO_ROOT/dsig-v2/crates/crossing-counter-sbf/artifacts/trampoline.so}}"
LAST_PROOF_SO="${SOLANA_SQUARED_LAST_PROOF_SO:-$REPO_ROOT/dsig-v2/crates/dsig-lastproof/artifacts/last_proof.so}"
ESCAPE_SO="${SOLANA_SQUARED_ESCAPE_SO:-$REPO_ROOT/dsig-v2/crates/crossing-counter-sbf/artifacts/escape_item.so}"

# Solana CLI & RPC provider configuration (keys stay strictly in mode-0600 files)
SOLANA_BIN_DIR="${SOLANA_BIN_DIR:-}"
FUNDER_KEY="${SSQ_FUNDER_KEY:-}"
# Who may replace the network's programs, and close them for their rent: whoever can do that can take everything in the vault, so the key is on no machine that runs. Here is its address alone, and a
# signature that shows that somebody has the key, made where it is:  solana sign-offchain-message -k <its file> "the programs of <rev>"
# `program` hands every program over to that address. A network on a validator of this machine may do without, and then the funder's key keeps them.
PROGRAM_AUTHORITY="${SSQ_PROGRAM_AUTHORITY:-}"
PROGRAM_AUTHORITY_PROOF="${SSQ_PROGRAM_AUTHORITY_PROOF:-}"
# Its file, for a `teardown` on a machine that has it. Without it teardown says what to run there.
PROGRAM_AUTHORITY_KEY="${SSQ_PROGRAM_AUTHORITY_KEY:-}"
L1_RPC_PUBLIC="${SSQ_L1_RPC_PUBLIC:-https://api.devnet.solana.com}"
L1_RPC_NODES="${SOLANA_SQUARED_L1_RPC_URL:-https://devnet.helius-rpc.com}"
HELIUS_API_KEY_FILE="${HELIUS_API_KEY_FILE:-$HOME/.helius-key}"
PUBLIC_URL="${SSQ_PUBLIC_URL:-https://solsqrd.dregg.pro/node}"
PUBLIC_BIND_ADDR="${SSQ_PUBLIC_BIND_ADDR:-127.0.0.1:47931}"
BEHIND_PROXIES="${SSQ_BEHIND_PROXIES:-127.0.0.1}"
STAGE_BIND_ADDR="${SSQ_STAGE_BIND_ADDR:-127.0.0.1:18847}"
STAGE_FAUCET_ADDR="${SSQ_STAGE_FAUCET_ADDR:-127.0.0.1:18890}"
STAGE_FAUCET_A_DAY="${SSQ_STAGE_FAUCET_A_DAY:-100}"
STAGE_EXPLORER_ADDR="${SSQ_STAGE_EXPLORER_ADDR:-127.0.0.1:18892}"
STAGE_ONION_GW_ADDR="${SSQ_STAGE_ONION_GW_ADDR:-127.0.0.1:18895}"
PUBLIC_FAUCET_ADDR="${SSQ_PUBLIC_FAUCET_ADDR:-127.0.0.1:19890}"
PUBLIC_EXPLORER_ADDR="${SSQ_PUBLIC_EXPLORER_ADDR:-127.0.0.1:19892}"

# Proof-settled multi-seat + pool + GGM tickets + HORNET relays topology
PRODUCERS="${SSQ_PRODUCERS:-30,25,20,15,10}"
SEATS="${SSQ_SEATS:-16}"
# The normal proposer can speak each Solana slot. The outage lottery still needs
# a block and its proof to reach all producers within four ledger slots.
SLOT_LEN="${SSQ_SLOT_LEN:-}"
# 1: a network whose blocks come by the private lottery alone, one in forty of the ledger's slots, empty ones too. Fixed at `network`.
LOTTERY_ONLY="${SSQ_LOTTERY_ONLY:-0}"
TICKETS="${SSQ_TICKETS:-4096}"
RELAYS="${SSQ_RELAYS:-2}"
PROVERS="${SSQ_PROVERS:-1}"
BASE_PORT="${SSQ_BASE_PORT:-18800}"
POOL_LAMPORTS="${SSQ_POOL_LAMPORTS:-500000000}"
FAUCET_LAMPORTS="${SSQ_FAUCET_LAMPORTS:-0}"
# What the concentrated pool and the order book begin with together. The funder deposits it, and what is in a vault does not come back by itself.
MARKET_LAMPORTS="${SSQ_MARKET_LAMPORTS:-1000000000}"
PUBLIC_FAUCET_FUNDS="${SSQ_PUBLIC_FAUCET_FUNDS:-1250000000}"
READY_SECONDS="${SSQ_READY_SECONDS:-180}"
# A swap starts every node of the network at once. So many batches it has to have certified after that, within the same seconds, or the site before comes back.
SWAP_BATCHES="${SSQ_SWAP_BATCHES:-2}"
LEASE_SLOTS="${SSQ_LEASE_SLOTS:-216000}"
UNBOND_SLOTS="${SSQ_UNBOND_SLOTS:-216000}"
WIND_SLOTS="${SSQ_WIND_SLOTS:-6480000}"
MAX_SEQS="${SSQ_MAX_SEQS:-16384}"
# Members of unequal stakes have keys for private orders for the first epoch alone, and nobody renews them yet: this is how long the network takes such orders. Every batch counts.
# The keys of 4,096 take some two minutes to make, once, and 180 MB with all members; 64 took ten seconds, and a busy network was past them in six minutes.
FIRST_EPOCH="${SSQ_FIRST_EPOCH:-4096}"
GATHER_MS="${SSQ_GATHER_MS:-4000}"
USE_GPU="${SSQ_USE_GPU:-1}"
WITH_CREDENTIALS="${SSQ_WITH_CREDENTIALS:-0}"
NETWORK_NAME="${SSQ_NETWORK_NAME:-Solana² Devnet}"

# Where the release was unpacked: `deploy` takes the binary and the page from it where they are not in the deployment directory yet.
BUNDLE_DIR="${SSQ_BUNDLE:-${BUNDLE:-}}"
# `upgrade`: optional manifest to compare against the standing network's, whether to keep the current web page, and whether to go on when the old binary cannot read the disk afterwards.
UPGRADE_MANIFEST="${SSQ_UPGRADE_MANIFEST:-}"
UPGRADE_NO_WEB=0
# `swap`: the page, under web/, of the network that ran before, which then goes on at /before. Without it that network stops.
KEEP_BEFORE="${SSQ_KEEP_BEFORE:-}"
ALLOW_NO_WAY_BACK=0
# `teardown`: who gets what the network's keys, accounts and programs hold, whether that is done although its vault owes, and whether the release's files go too.
SWEEP_TO="${SSQ_SWEEP_TO:-}"
GIVE_UP_VAULT=0
ERASE=0

# GPU VkPipelineCache persistence (commit dd4ce2173: DSIG_VULKAN_CACHE_DIR)
VK_CACHE_DIR="${DSIG_VULKAN_CACHE_DIR:-}"
VK_DRIVER_FILES_VAL="${VK_DRIVER_FILES:-/usr/share/vulkan/icd.d/radeon_icd.x86_64.json}"
PROVER_THREADS="${DSIG_THREADS:-6}"
RAYON_THREADS="${RAYON_NUM_THREADS:-6}"
# The front copies answers of up to 7 MB on a thread for each processor. glibc gives each thread 64 MB of its own to keep, which on 48 threads is more than the unit's 2 GB.
FRONT_ENV="MALLOC_ARENA_MAX=4"
NODE_MEMORY_MAX="${SSQ_NODE_MEMORY_MAX:-8G}"
PROVER_MEMORY_MAX="${SSQ_PROVER_MEMORY_MAX:-16G}"

# Who is told when the network stops: a shell command that gets one plain message on its standard input (`solana-squared watch --tell`). Without it nobody is.
TELL_CMD="${SSQ_TELL_CMD:-}"
# In its place: a file with a topic of ntfy, 16 random letters or more that whoever subscribes has on a phone. A topic has no password but itself, so the file is its owner's alone. What goes there is
# what broke and since when, and none of the details, which name addresses.
NTFY_TOPIC_FILE="${SSQ_NTFY_TOPIC_FILE:-}"
NTFY_SERVER="${SSQ_NTFY_SERVER:-https://ntfy.sh}"
# What the watch holds the network to, in slots of Solana: some 20 minutes. The vault's own lease is a day.
WATCH_WITHIN="${SSQ_WATCH_WITHIN:-3000}"

# The maker that keeps a private order standing (`seed-demo --keep`): what one purchase of its may take, and what a day may, in lamports of the payer's and in orders.
MAKER_LAMPORTS="${SSQ_MAKER_LAMPORTS:-100000000}"
MAKER_LAMPORTS_A_DAY="${SSQ_MAKER_LAMPORTS_A_DAY:-300000000}"
MAKER_ORDERS_A_DAY="${SSQ_MAKER_ORDERS_A_DAY:-200}"

# Busy hours of fees that `bootstrap` gives each producer, and that `refill` brings its purse back to. Empty: the program's own number.
PRODUCER_HOURS="${SSQ_PRODUCER_HOURS:-}"
# `refill`: what may leave its key for the purses in any 24 hours, in lamports, and what stays there. The first has no default: whose money it is says it, and without it there is no refill.
REFILL_LAMPORTS_A_DAY="${SSQ_REFILL_LAMPORTS_A_DAY:-}"
REFILL_LEAVES="${SSQ_REFILL_LEAVES:-100000000}"
# The key that it pays from: one of its own, with no more on it than you would lose. Not the funder's, which may replace the network's programs and belongs on no machine that runs.
REFILL_KEY="${SSQ_REFILL_KEY:-}"

# Optional command wrapper (e.g. memory-capped launcher in operator.env), demo seeder & Playwright
EXEC_WRAPPER="${SSQ_EXEC_WRAPPER:-}"
STAGE_SEED_CMD="${STAGE_SEED_CMD:-}"
PLAYWRIGHT_NODE_MODULES="${PLAYWRIGHT_NODE_MODULES:-$HOME/tools/playwright/node_modules}"
PLAYWRIGHT_SHOTS="${PLAYWRIGHT_SHOTS:-}"
# The two browser gates import TypeScript and Vite 7: Node 22.18 or later, and `npm ci` done in dreggference/web beside the scripts.
NODE_BIN="${SSQ_NODE:-node}"

usage() {
  cat <<'EOF'
Usage:
  scripts/stage-helius-devnet.sh [OPTIONS] <subcommand> [args...]

Subcommands:
  plan          Preview network, program, bootstrap, up and stage (default).
  deploy        From nothing to a staged network that passed its gates: files of the release, network,
                bill (it ends here when the funder has less than all of it), program, bootstrap, up, stage, journey, maker, playwright and stranger. What is
                done is not done again, so after a break the same command goes on. It never swaps.
                What follows `--` goes to `bootstrap`.
  teardown      All of it down again: every staged unit of this release. With `--sweep-to ADDRESS` all SOL
                that can come back goes there: what the keys have, the rent of what they sealed and lent,
                and of the network's programs. It says what did not. With `--erase` the release's files go
                too, but never the keys of a network on a public cluster. Run it again after a break.
  program       (Each program is handed over to SSQ_PROGRAM_AUTHORITY, whose key is not on this machine.)
                After network, deploy vault_node.so, stake.so, trampoline.so,
                escape_item.so, dsig_solana_sbf.so (the proofs of private notes, for
                escape_item.so) and the external last_proof.so at the generated addresses. With
                `--vault checks`: solana_squared_sbf.so, trampoline.so, dsig_solana_sbf.so.
  network       Run `solana-squared keygen` for a proof-settled multi-seat
                network with DRGPOOL5 pool, GGM ticket slabs, 2 HORNET relays,
                GPU VkPipelineCache env, and unified /node + /play/node front.toml.
  bill          What the network takes of the funder, line by line, and whether it has that. Pays nobody.
  bootstrap     Check executable programs, fund purses and the public faucet,
                open the vault, deposit pool liquidity and bond producers.
  up            Start all staged nodes + 2 HORNET relays + local onion-gateway
                as isolated transient systemd user units (`ssqnew-*`), and then a watch over
                them, which sends a push message to the topic of SSQ_NTFY_TOPIC_FILE, or runs SSQ_TELL_CMD,
                when something breaks.
  down          Stop all staged `ssqnew-*` node & relay units.
  stage         Start staged faucet, explorer, and front on `--stage-bind`
                (default 127.0.0.1:18847) serving both /node and /play/node.
  unstage       Stop `ssqnew-front`, `ssqnew-faucet`, `ssqnew-explorer`.
  seed          Seed supported demo features. Inspect each result. Proof mode
                excludes agents and bounty contracts.
  maker         Start `ssqnew-maker`, which keeps a private order standing for visitors and
                places the next after each fill, within SSQ_MAKER_LAMPORTS_A_DAY.
  refill        Bring the purse of everybody who settles back to what `bootstrap` gave it, out of the key
                SSQ_REFILL_KEY, within SSQ_REFILL_LAMPORTS_A_DAY in any 24 hours. `swap` writes it down as a timer,
                `solana2-refill.timer`, and does not switch it on.
  journey       Check accounts and exits. Flow and tickets depend on the manifest.
  playwright    Run `dreggference/web/scripts/demo-flow-e2e.mjs` in real Chromium
                with unpacked wallet-ext against the staged front & onion gateway.
  stranger      Run `dreggference/web/scripts/stranger-journey-e2e.mjs` in a blank
                incognito Chromium browser (zero extension) against the staged front.
  sync-manifest Export public `dreggference/web/ops/network/devnet.toml` and update
                `dreggference/web/ops/network/devnet.json` from `net-<rev>/network.toml`.
  swap          Cut over live `net-fi`, `bin/current`, `web/current`, units
                (including 2 HORNET relays), and retire legacy services.
                REFUSES unless BOTH `--execute-stage` AND `--confirm-public-cutover`.
  upgrade       Roll a new release's node (and page) onto the standing `net-fi` network,
                under the same vault: refuses if the vault's programs, the step book,
                the rooms or the manifest differ; pins each unit's binary on disk so
                crashes or reboots mid-rollout start what was meant; rolls one host
                after another, moving on only when the last is ready and a batch has
                settled through it; checks that disk records stay readable to the old
                binary (or says before beginning that there is no way back); and rolls
                back automatically if a visitor does not get through.
                REFUSES unless BOTH `--execute-stage` AND `--confirm-public-cutover`.
  end-before    Stop the network that `swap --keep-before` left at /before, for good: its units and its place on the site go. Its
                keys, logs and page stay where they are. Needs the same two flags as `swap`.
  back          Restore links, services and publications from `swap-<rev>.was`, or
                roll an upgraded release back host by host from `upgrade-<rev>.was`.
                REFUSES unless BOTH `--execute-stage` AND `--confirm-public-cutover`.
  status        Read-only status of staged `ssqnew-*` units and `/network`, and whether
                anybody is told when the network stops.
  help          Show this help message.

Safety Flags:
  --dry-run                   Default. Print planned commands/configs; mutate nothing.
  --execute-stage             Allow executing staging commands (`program`..`playwright`).
  --confirm-public-cutover    Required with `--execute-stage` for `swap`, `upgrade` and `back`.

Options:
  --env-file PATH             Source operator env overrides (kept outside Git).
  --deploy-dir PATH           Deployment root (default: $SSQ_DEPLOY_DIR or ~/solana-squared-devnet).
  --rev SHA                   Release revision tag (default: git short HEAD).
  --bundle PATH               Unpacked release directory (overrides SSQ_BUNDLE / BUNDLE).
  --manifest PATH             With `upgrade`: manifest file to verify matches the standing network.
  --keep-before TAG           With `swap`: the network that ran goes on, at /before of the same address, with the page web/<TAG>, which is of its
                              commit and built for that place. Its faucet closes. People withdraw there as before.
  --no-web                    With `upgrade`: upgrade nodes and services only, leaving web/current as is.
  --allow-no-way-back         With `upgrade`: proceed even when the old binary will not read disk records afterwards.
  --bin PATH                  Path to `solana-squared` binary.
  --web TAG                   Web release directory tag under `<deploy-dir>/web/<TAG>`.
  --vault custody|checks      Lean's vault beside a verifier of the network's circuits (default), or the
                              vault that checks each batch's proof itself. Fixed at `network`.
  --funder-key PATH           Devnet deployer/funder keypair JSON path.
  --solana-bin-dir PATH       Directory containing `solana`.
  --producers CSV             Unequal producer stakes (4..7 entries; default: 30,25,20,15,10).
  --seats N                   Slot-encryption seats (default: 16).
  --slot-len N                Solana slots per ledger slot (default 1). On demand, then the
                              private lottery after a stall of 12 ledger slots.
  --lottery-only              Blocks by the private lottery alone, one in forty ledger slots, as the
                              networks before the on-demand clock. The default for --slot-len is 2 then.
  --tickets N                 GGM single-use ticket slab size (power of 2; default: 4096).
  --relays N                  Number of seat-vouched HORNET relays (default: 2).
  --provers N                 Number of prover daemons (default: 1).
  --base-port PORT            Base port for staged cluster (default: 18800).
  --pool-lamports N           Genesis DRGPOOL5 pool lamports (default: 500000000 = 0.5 SOL).
  --faucet-lamports N         Genesis shielded faucet lamports (default: 0).
  --public-faucet-funds N     Bootstrap funding for public accounts (default 1250000000).
  --producer-hours N          Busy hours of fees for each producer's purse (default: the program's).
  --stage-bind HOST:PORT      Staged front bind address (default: 127.0.0.1:18847).
  --vk-cache-dir PATH         Vulkan `DSIG_VULKAN_CACHE_DIR` (e.g. /tank/.../vk-cache).
  --no-gpu                    Disable GPU proving on prover nodes.
  --credentials               Enable genesis test credential issuer (`--credentials`).
  --sweep-to ADDRESS          With `teardown`: where the SOL goes that comes back.
  --give-up-vault             With `--sweep-to`: also where the vault still owes, the pool's own SOL for one. Nobody
                              can ever take that out again, for the vault's program is closed too.
  --erase                     With `teardown`: remove the release's files as well.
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
CLI_REV_SET=0
CLI_WEB_SET=0
CLI_BIN_SET=0
CLI_BUNDLE_SET=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run|--execute-stage|--confirm-public-cutover|--no-gpu|--credentials|--lottery-only|--erase|--give-up-vault|--no-web|--allow-no-way-back|--help|--) ;;
    --*) [[ $# -ge 2 && "$2" != --* ]] || die "$1 requires a value" ;;
  esac
  case "$1" in
    --dry-run) EXECUTE=0; shift ;;
    --execute-stage) EXECUTE=1; shift ;;
    --confirm-public-cutover) CONFIRM_PUBLIC_CUTOVER=1; shift ;;
    --env-file) shift 2 ;;
    --deploy-dir) DEPLOY_DIR="$2"; shift 2 ;;
    --rev) REV="$2"; BIN_TAG="$2"; CLI_REV_SET=1; shift 2 ;;
    --bundle) BUNDLE_DIR="$2"; CLI_BUNDLE_SET=1; shift 2 ;;
    --manifest) UPGRADE_MANIFEST="$2"; shift 2 ;;
    --no-web) UPGRADE_NO_WEB=1; shift ;;
    --allow-no-way-back) ALLOW_NO_WAY_BACK=1; shift ;;
    --bin) BIN="$2"; CLI_BIN_SET=1; shift 2 ;;
    --web) WEB_TAG="$2"; CLI_WEB_SET=1; shift 2 ;;
    --vault) VAULT_KIND="$2"; shift 2 ;;
    --keep-before) KEEP_BEFORE="$2"; shift 2 ;;
    --funder-key) FUNDER_KEY="$2"; shift 2 ;;
    --solana-bin-dir) SOLANA_BIN_DIR="$2"; shift 2 ;;
    --producers) PRODUCERS="$2"; shift 2 ;;
    --seats) SEATS="$2"; shift 2 ;;
    --slot-len) SLOT_LEN="$2"; shift 2 ;;
    --lottery-only) LOTTERY_ONLY=1; shift ;;
    --tickets) TICKETS="$2"; shift 2 ;;
    --relays) RELAYS="$2"; shift 2 ;;
    --provers) PROVERS="$2"; shift 2 ;;
    --base-port) BASE_PORT="$2"; shift 2 ;;
    --pool-lamports) POOL_LAMPORTS="$2"; shift 2 ;;
    --faucet-lamports) FAUCET_LAMPORTS="$2"; shift 2 ;;
    --public-faucet-funds) PUBLIC_FAUCET_FUNDS="$2"; shift 2 ;;
    --producer-hours) PRODUCER_HOURS="$2"; shift 2 ;;
    --stage-bind) STAGE_BIND_ADDR="$2"; shift 2 ;;
    --vk-cache-dir) VK_CACHE_DIR="$2"; shift 2 ;;
    --no-gpu) USE_GPU=0; shift ;;
    --credentials) WITH_CREDENTIALS=1; shift ;;
    --sweep-to) SWEEP_TO="$2"; shift 2 ;;
    --erase) ERASE=1; shift ;;
    --give-up-vault) GIVE_UP_VAULT=1; shift ;;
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

SUBCMD="${SUBCMD:-plan}"
SLOT_LEN="${SLOT_LEN:-$((LOTTERY_ONLY == 1 ? 2 : 1))}"
[[ "$SUBCMD" != plan || "$EXECUTE" == 0 ]] || die "select a staging subcommand for execution"
check_tag() {
  [[ "$1" =~ ^[A-Za-z0-9][A-Za-z0-9._-]*$ && "$1" != current && "$1" != door ]] || die "invalid release tag: $1"
}
check_tag "$REV"
check_tag "$BIN_TAG"
[[ -z "$WEB_TAG" ]] || check_tag "$WEB_TAG"
[[ -z "$KEEP_BEFORE" ]] || check_tag "$KEEP_BEFORE"
[[ "$REV" != "fi" && "$DEPLOY_DIR" == /* && "$DEPLOY_DIR" != / ]] || die "use an absolute deployment directory and a new revision"
NET_DIR="$DEPLOY_DIR/net-$REV"
BIN="${BIN:-$DEPLOY_DIR/bin/$BIN_TAG/solana-squared}"
FUNDER_KEY="${FUNDER_KEY:-${SSQ_FUNDER_KEY:-$DEPLOY_DIR/keys/funder.json}}"
VK_CACHE_DIR="${VK_CACHE_DIR:-${DSIG_VULKAN_CACHE_DIR:-$DEPLOY_DIR/vk-cache}}"
ARTIFACTS="$REPO_ROOT/panzk/crates/panzk-zkvm/artifacts"
L1_DIR="${SSQ_L1_DIR:-$ARTIFACTS/sem_vm/solana_squared_l1}"
FLOOR_DIR="${SSQ_FLOOR_DIR:-$ARTIFACTS}"
PUBLISH="$REPO_ROOT/dreggference/web/ops/network"
UNITS="$HOME/.config/systemd/user"
RUNTIME_UNITS="${XDG_RUNTIME_DIR:-/run/user/$(id -u)}/systemd/user"
BACKUP="$DEPLOY_DIR/swap-$REV.was"
DONE="$NET_DIR/.done"
if [[ "$EXECUTE" == 1 && "$SUBCMD" != back && "$SUBCMD" != end-before && "$SUBCMD" != refill && "$SUBCMD" != status && "$SUBCMD" != upgrade ]]; then
  [[ ! -L "$NET_DIR" ]] && python3 -I -c 'import os, sys
sys.exit(os.path.realpath(sys.argv[1]) == os.path.realpath(sys.argv[2]))' "$NET_DIR" "$DEPLOY_DIR/net-fi" || die "refusing to stage over an active or linked network"
fi

if [[ -n "$SOLANA_BIN_DIR" ]]; then
  SOLANA_CMD="$SOLANA_BIN_DIR/solana"
else
  SOLANA_CMD="$(command -v solana 2>/dev/null || echo solana)"
fi

# --- Invariant checks (run in BOTH --dry-run and --execute-stage!) ---
validate_topology() {
  case "$VAULT_KIND" in custody|checks) ;; *) die "--vault is custody or checks (got '$VAULT_KIND')" ;; esac
  case "$(basename "$VAULT_NODE_SO")" in
    solana_squared_sbf*.so)
      die "refusing legacy Rust vault binary '$VAULT_NODE_SO': deploy Lean vault_node.so (scripts/emit-all solift/vault-node)"
      ;;
  esac
  [[ "$TICKETS" =~ ^[1-9][0-9]{0,9}$ && "$TICKETS" -ge 256 && "$TICKETS" -le 2147483648 ]] || die "--tickets must be a power of two >= 256"
  [[ "$PUBLIC_FAUCET_FUNDS" =~ ^[1-9][0-9]*$ ]] || die "fund the public faucet"
  [[ "$STAGE_FAUCET_A_DAY" =~ ^[1-9][0-9]{0,5}$ ]] || die "SSQ_STAGE_FAUCET_A_DAY is a number of requests"
  [[ "$SWAP_BATCHES" =~ ^[0-9]{1,6}$ ]] || die "SSQ_SWAP_BATCHES is a number of batches"
  [[ "$MARKET_LAMPORTS" =~ ^[1-9][0-9]{8,17}$ ]] || die "SSQ_MARKET_LAMPORTS is 100000000 lamports or more"
  [[ -z "$PRODUCER_HOURS" || "$PRODUCER_HOURS" =~ ^[1-9][0-9]{0,4}$ ]] || die "--producer-hours is a number of hours"
  [[ -z "$REFILL_LAMPORTS_A_DAY" || "$REFILL_LAMPORTS_A_DAY" =~ ^[1-9][0-9]{0,18}$ ]] || die "SSQ_REFILL_LAMPORTS_A_DAY is a number of lamports"
  [[ "$REFILL_LEAVES" =~ ^[0-9]{1,19}$ ]] || die "SSQ_REFILL_LEAVES is a number of lamports"
  [[ "$PROVERS" =~ ^[1-9][0-9]{0,4}$ && "$BASE_PORT" =~ ^[1-9][0-9]{0,4}$ ]] || die "invalid prover count or base port"
  [[ "$READY_SECONDS" =~ ^[1-9][0-9]*$ && "$SEATS" =~ ^[1-9][0-9]{0,3}$ ]] || die "invalid timeout or seat count"
  [[ "$SLOT_LEN" =~ ^[1-9][0-9]{0,2}$ ]] || die "--slot-len must be 1..999"
  [[ "$LOTTERY_ONLY" =~ ^[01]$ ]] || die "SSQ_LOTTERY_ONLY is 0 or 1"
  [[ "$PRODUCERS" != *, ]] || die "trailing comma in --producers"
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
  [[ "$DEPLOY_DIR" != *[[:space:]]* ]] || die "unit files name the deployment directory: no spaces in it"
  python3 -I - "$SEATS" "$PRODUCERS" "$BASE_PORT" "$PROVERS" \
    "$STAGE_BIND_ADDR" "$STAGE_FAUCET_ADDR" "$STAGE_EXPLORER_ADDR" "$STAGE_ONION_GW_ADDR" \
    "$PUBLIC_BIND_ADDR" "$PUBLIC_FAUCET_ADDR" "$PUBLIC_EXPLORER_ADDR" "$BEHIND_PROXIES" <<'PY'
import ipaddress, sys
base, provers = map(int, sys.argv[3:5])
n = len(sys.argv[2].split(","))
used = {base + i for i in [*range(10 + n), *range(74, 74 + provers + 4)]}
if max(used) > 65535:
    sys.exit("cluster ports exceed 65535")
# The public front is where the TLS proxy reaches it, which is another interface of this machine when the proxy is another machine.
# Everything else is asked by the front alone and stays on loopback.
for i, addr in enumerate(sys.argv[5:12]):
    host, _, port = addr.rpartition(":")
    try:
        ip = ipaddress.IPv4Address(host)
    except ValueError:
        sys.exit(f"not an IPv4 address and a port: {addr}")
    if (i != 4 and host != "127.0.0.1") or ip.is_unspecified or not port.isdigit() or not 0 < int(port) <= 65535 or int(port) in used:
        sys.exit(f"invalid or overlapping {'public front' if i == 4 else 'loopback'} address: {addr}")
    used.add(int(port))
for proxy in [x.strip() for x in sys.argv[12].split(",") if x.strip()]:
    try:
        ipaddress.ip_address(proxy)
    except ValueError:
        sys.exit(f"SSQ_BEHIND_PROXIES lists addresses, and {proxy} is none")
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

# Whether the vault takes escape_item.so's receipts: keygen pins that program where no circuit is named for the way out.
own_way_out() { [[ "$VAULT_KIND" == custody && -z "${SOLANA_SQUARED_ESCAPE_CIRCUIT:-}" ]]; }

validate_sbf_artifacts() {
  local f
  if [[ "$VAULT_KIND" == checks ]]; then
    for f in "$CHECKS_SO" "$TRAMPOLINE_SO" "$NOTES_SO"; do
      note "program $f"
      if [[ "$EXECUTE" == 1 ]]; then [[ -s "$f" ]] || die "missing program $f"; fi
    done
    return
  fi
  local -a programs=("$VAULT_NODE_SO" "$STAKE_SO" "$TRAMPOLINE_SO" "$LAST_PROOF_SO")
  if own_way_out; then programs+=("$ESCAPE_SO" "$NOTES_SO"); fi
  for f in "${programs[@]}"; do
    note "program $f"
    if [[ "$EXECUTE" == 1 ]]; then [[ -s "$f" ]] || die "missing program $f"; fi
  done
  if [[ "$EXECUTE" == 1 ]]; then
    [[ "$(cat "$VAULT_NODE_OPCODES")" == $'1\n2\n3\n4\n5\n6\n7' ]] || die "expected vault instructions 1..7"
    [[ "$(cat "$STAKE_OPCODES")" == $'1\n2\n3\n4' ]] || die "expected stake instructions 1..4"
  fi
}

# Build temporary Solana CLI config reading Helius API key from mode-0600 file (never on argv)
write_solana_cli_cfg() {
  local cli_cfg="$1/solana-cli.yml"
  if [[ "$EXECUTE" -eq 1 && "$L1_RPC_NODES" =~ ^http://127\.0\.0\.1:[0-9]+/?$ ]]; then
    # A validator on this machine wants no key: a rehearsal of every step, the swap and the way back included, spends nothing.
    (
      umask 077
      printf 'json_rpc_url: "%s"\nwebsocket_url: ""\nkeypair_path: ""\naddress_labels: {}\ncommitment: confirmed\n' "${L1_RPC_NODES%/}" > "$cli_cfg"
    ) || return 1
  elif [[ "$EXECUTE" -eq 1 ]]; then
    [[ -r "$HELIUS_API_KEY_FILE" ]] || die "missing Helius API key file: $HELIUS_API_KEY_FILE"
    (
      umask 077
      local key
      key="$(tr -d '\r\n' < "$HELIUS_API_KEY_FILE")" || exit 1
      [[ "$L1_RPC_NODES" =~ ^https://[A-Za-z0-9.-]+\.helius-rpc\.com/?$ && "$key" =~ ^[A-Za-z0-9-]+$ ]] || die "expected a Helius HTTPS endpoint and key file"
      printf 'json_rpc_url: "%s/?api-key=%s"\nwebsocket_url: ""\nkeypair_path: ""\naddress_labels: {}\ncommitment: confirmed\n' \
        "${L1_RPC_NODES%/}" "$key" > "$cli_cfg"
    ) || return 1
  else
    printf '[dry-run] write mode-0600 Solana CLI config %s reading key from %s\n' "$cli_cfg" "$HELIUS_API_KEY_FILE" >&2
  fi
  printf '%s' "$cli_cfg"
}

# CLI_CFG ADDRESS: what is said of the program there; false where there is none. The command wants a signer for looking too, and a machine may have none by default. Anything but a clear no ends the script:
# a program that is taken for gone is paid for twice, or its rent is left behind.
program_show() {
  local said
  if said="$("$SOLANA_CMD" -C "$1" -k "$FUNDER_KEY" program show --output json "$2" 2>&1)"; then printf '%s\n' "$said"; return; fi
  [[ "$said" == *"Unable to find the account"* || "$said" == *"has been closed"* ]] && return 1
  die "looking at the program $2: $(sed 's/api-key=[A-Za-z0-9-]*/api-key=<redacted>/g' <<<"$said")"
}

# CLI_CFG ADDRESS: who may replace the program there, if there is one.
authority_at() {
  program_show "$1" "$2" > "$NET_DIR/.show.json" || return 1
  python3 -I -c 'import json, sys
print(json.load(open(sys.argv[1])).get("authority") or "nobody")' "$NET_DIR/.show.json"
}

# Before anything is paid for: that there is such an authority where the money is real, and that somebody has its key.
check_program_authority() {
  local funder
  [[ "$EXECUTE" == 1 ]] || return 0
  if [[ -z "$PROGRAM_AUTHORITY" ]]; then
    on_own_validator || die "SSQ_PROGRAM_AUTHORITY names nobody. Make a key where nothing of the network runs, keep it well, and give its address: with the key lost no program can be mended, and their rent does not come back"
    return 0
  fi
  funder="$("$SOLANA_CMD" address -k "$FUNDER_KEY")"
  [[ "$PROGRAM_AUTHORITY" =~ ^[1-9A-HJ-NP-Za-km-z]{32,44}$ && "$PROGRAM_AUTHORITY" != "$funder" ]] || die "SSQ_PROGRAM_AUTHORITY is the address of a key that is not the funder's"
  "$SOLANA_CMD" verify-offchain-signature --signer "$PROGRAM_AUTHORITY" "the programs of $REV" "$PROGRAM_AUTHORITY_PROOF" > /dev/null 2>&1 \
    || die "nobody has shown that they have the key of $PROGRAM_AUTHORITY. Where it is: solana sign-offchain-message -k <its file> \"the programs of $REV\", and the answer into SSQ_PROGRAM_AUTHORITY_PROOF. A program that is handed to a wrong address is nobody's for good"
}

# CLI_CFG ADDRESS LABEL: give the program there to PROGRAM_AUTHORITY, unless it has it.
hand_over() {
  local now
  [[ -n "$PROGRAM_AUTHORITY" ]] || return 0
  now="$(authority_at "$1" "$2")" || die "$3 is not there after its upload"
  if [[ "$now" == "$PROGRAM_AUTHORITY" ]]; then return 0; fi
  "$SOLANA_CMD" -C "$1" -k "$FUNDER_KEY" program set-upgrade-authority "$2" --upgrade-authority "$FUNDER_KEY" --new-upgrade-authority "$PROGRAM_AUTHORITY" \
    --skip-new-upgrade-authority-signer-check 2>&1 | sed 's/api-key=[A-Za-z0-9-]*/api-key=<redacted>/g' || die "$3 was not handed over: the same command goes on"
  now="$(authority_at "$1" "$2")" || die "$3 is gone"
  [[ "$now" == "$PROGRAM_AUTHORITY" ]] || die "$3 is still $now's and not $PROGRAM_AUTHORITY's"
  note "$3 is $PROGRAM_AUTHORITY's now, and no key of this machine can replace it"
}

# CLI_CFG KEY SO: whether exactly this program is at that key's address, by the funder's authority or by that of the network's programs. What follows the program in its account is empty room.
program_is_there() {
  local at funder tmp size
  tmp="$(dirname "$2")"
  at="$("$SOLANA_CMD" address -k "$2" 2>/dev/null)" && funder="$("$SOLANA_CMD" address -k "$FUNDER_KEY" 2>/dev/null)" || return 1
  program_show "$1" "$at" > "$tmp/show.json" || return 1
  python3 -I -c 'import json, sys
sys.exit(json.load(open(sys.argv[1])).get("authority") not in [a for a in sys.argv[2:] if a])' "$tmp/show.json" "$funder" "$PROGRAM_AUTHORITY" 2>/dev/null || return 1
  rm -f -- "$tmp/there.so"
  "$SOLANA_CMD" -C "$1" -k "$FUNDER_KEY" program dump "$at" "$tmp/there.so" > /dev/null 2>&1 || return 1
  size="$(wc -c < "$3")"
  cmp -s -n "$size" "$3" "$tmp/there.so" && [[ -z "$(tail -c "+$((size + 1))" "$tmp/there.so" | tr -d '\0' | head -c 1)" ]]
}

deploy_sbf() {
  local cli_cfg="$1" key_path="$2" so_path="$3" label="$4" buffer rc=0
  buffer="$NET_DIR/buffers/$(basename "$key_path")"
  if [[ "$EXECUTE" -eq 1 && ! -e "$key_path" ]]; then
    note "$label is another network's too: not deployed. bootstrap refuses to go on without it"
    return
  fi
  if [[ "$EXECUTE" -eq 1 ]] && program_is_there "$cli_cfg" "$key_path" "$so_path"; then
    rm -f -- "$buffer"
    note "$label is there already, byte for byte"
    hand_over "$cli_cfg" "$("$SOLANA_CMD" address -k "$key_path")" "$label"
    return
  fi
  note "deploying $label: $so_path -> $(basename "$key_path")"
  if [[ "$EXECUTE" -eq 1 ]]; then
    "$SOLANA_CMD" -C "$cli_cfg" -k "$FUNDER_KEY" program deploy \
      --program-id "$key_path" \
      --upgrade-authority "$FUNDER_KEY" \
      --buffer "$buffer" \
      --with-compute-unit-price 1000 \
      --max-sign-attempts 20 \
      "$so_path" 2>&1 | sed 's/api-key=[A-Za-z0-9-]*/api-key=<redacted>/g' || rc=$?
    [[ "$rc" -eq 0 ]] || die "$label deploy failed (rc=$rc). What was written is in the buffer of $buffer: the same command goes on from there"
    rm -f -- "$buffer"
    hand_over "$cli_cfg" "$("$SOLANA_CMD" address -k "$key_path")" "$label"
  else
    printf '[dry-run] %s -C %s -k %s program deploy --program-id %s --upgrade-authority %s --buffer %s --with-compute-unit-price 1000 --max-sign-attempts 20 %s\n' \
      "$SOLANA_CMD" "$cli_cfg" "$FUNDER_KEY" "$key_path" "$FUNDER_KEY" "$buffer" "$so_path"
  fi
}

# Read structured fields from network.toml via stdlib tomllib (zero fragile sed/awk)
read_manifest_field() {
  local manifest="$1" expr="$2" fallback="$3"
  if [[ "$EXECUTE" == 1 ]]; then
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
  if [[ "$EXECUTE" == 1 ]]; then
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
    except Exception as e:
        sys.exit(f"{p}: {e}")
    role = d.get("role")
    if isinstance(role, str):
        found.append((order.get(role, 9), base))
if not found:
    sys.exit("no node configurations")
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
  local vault="$VAULT_NODE_SO" batch="${SOLANA_SQUARED_BATCH_CIRCUIT:-}" escape="${SOLANA_SQUARED_ESCAPE_CIRCUIT:-}"
  # keygen makes the vault beside a verifier for a network that names its batches' circuit, and one that checks proofs itself for a network that names none.
  if [[ "$VAULT_KIND" == checks ]]; then vault="$CHECKS_SO" batch="" escape=""; fi
  cat <<EOF
SSQ_VAULT=${VAULT_KIND}
SSQ_CHECKS_SO=${CHECKS_SO}
DSIG_SOLANA_SBF_SO=${NOTES_SO}
SOLANA_SQUARED_L1_RPC_URL=${L1_RPC_NODES}
HELIUS_API_KEY_FILE=${HELIUS_API_KEY_FILE}
SSQ_L1_DIR=${L1_DIR}
SSQ_FLOOR_DIR=${FLOOR_DIR}
SOLANA_SQUARED_TRAMPOLINE_SO=${TRAMPOLINE_SO}
SOLANA_SQUARED_SBF_SO=${vault}
VAULT_NODE_OPCODES=${VAULT_NODE_OPCODES}
STAKE_OPCODES=${STAKE_OPCODES}
SOLANA_SQUARED_STAKE_SO=${STAKE_SO}
SOLANA_SQUARED_LAST_PROOF_SO=${LAST_PROOF_SO}
SOLANA_SQUARED_ESCAPE_SO=${ESCAPE_SO}
SOLANA_SQUARED_BATCH_CIRCUIT=${batch}
SOLANA_SQUARED_ESCAPE_CIRCUIT=${escape}
DSIG_VULKAN_CACHE_DIR=${VK_CACHE_DIR}
VK_DRIVER_FILES=${VK_DRIVER_FILES_VAL}
RAYON_NUM_THREADS=${RAYON_THREADS}
DSIG_THREADS=${PROVER_THREADS}
EOF
}

# The nodes that the front asks while the light client is away, as TOML writes a list: each producer, or the one sequencer.
front_others() {
  if [[ "$EXECUTE" == 0 ]]; then printf '["http://127.0.0.1:%s", "<each other producer>"]' "$((BASE_PORT + 1))"; return; fi
  python3 -I - "$NET_DIR/network.toml" <<'PY'
import json, sys, tomllib
with open(sys.argv[1], "rb") as f:
    m = tomllib.load(f)
urls = [p["endpoint"] for p in (m.get("producers") or {}).get("list", [])] or [m["sequencer_url"]]
print(json.dumps([u.rstrip("/") for u in dict.fromkeys(urls) if u.rstrip("/") != m["light_client_url"].rstrip("/")]), end="")
PY
}

render_front_toml() {
  local bind_addr="$1" web_root="$2" node_url="$3" faucet_url="$4" explorer_url="$5" seq_url="$6" faucet_a_day="${7:-}"
  local behind_toml others_toml
  others_toml="$(front_others)"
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
others = ${others_toml}
faucet = "${faucet_url}"
explorer = "${explorer_url}"
sequencer = "${seq_url}"
behind = ${behind_toml}
EOF
  if [[ -n "$faucet_a_day" ]]; then printf '\n[limits]\nfaucet = %s\n' "$faucet_a_day"; fi
  cat <<EOF

# Both routes serve the same proof-settled network.
[[also]]
at = "/play"
node = "${node_url}"
others = ${others_toml}
faucet = "${faucet_url}"
explorer = "${explorer_url}"
sequencer = "${seq_url}"
EOF
  if [[ -n "$faucet_a_day" ]]; then printf '\n[also.limits]\nfaucet = %s\n' "$faucet_a_day"; fi
}

# Convert keygen's 32-byte seeds to temporary Solana keypairs. Verify every
# public key before spending anything, even on a resumed deployment.
cmd_program() (
  if [[ -r "$NET_DIR/node.env" ]]; then load_node_env; fi
  validate_topology
  local tmp="$NET_DIR/deploy-preview" cli_cfg
  if [[ "$EXECUTE" == 1 ]]; then
    [[ -r "$NET_DIR/node.env" && -r "$FUNDER_KEY" ]] || die "run network first and provide --funder-key"
    check_program_authority
    tmp="$(mktemp -d "$NET_DIR/.deploy.XXXXXXXX")"
    trap 'rm -rf -- "$tmp"' EXIT
    python3 -I - "$NET_DIR" "$tmp" "$VAULT_KIND" <<'PY'
import json, os, pathlib, subprocess, sys, tomllib
net, out = map(pathlib.Path, sys.argv[1:3])
m = tomllib.loads((net / "network.toml").read_text())
ids = {"program": bytes.fromhex(m["program_id_hex"]), "trampoline": bytes.fromhex(m["trampoline_program_id_hex"])}
if (m.get("custody") is None) != (sys.argv[3] == "checks"):
    sys.exit(f"network.toml is not of a network with the vault that node.env names ({sys.argv[3]})")
if sys.argv[3] == "checks":
    ids["verifier"] = bytes.fromhex(m["genesis_pool"]["exit_verifier_hex"])
else:
    ids |= {"stake": bytes(m["custody"]["stake"]), "decider": bytes(m["custody"]["decider"])}
    if m["custody"].get("escape_verifier"):
        ids["escape"] = bytes(m["custody"]["escape_verifier"])
        # escape_item.so asks this one, at the address in the notes' key, whether the proof of a private note is good.
        ids["verifier"] = bytes.fromhex(m["genesis_pool"]["exit_verifier_hex"])
def public_of(seed):
    # RFC 8410 Ed25519 PKCS#8 prefix. No key material on argv or stdout.
    pkcs8 = bytes.fromhex("302e020100300506032b657004220420") + seed
    return subprocess.check_output(["openssl", "pkey", "-inform", "DER", "-pubout", "-outform", "DER"], input=pkcs8)[-32:]
if len(set(ids.values())) != len(ids):
    sys.exit("the programs need distinct keys")
for name, expected in ids.items():
    # keygen makes a key for each program whose address it was not given. One that was given is there.
    if not (net / "keys" / (name + ".key")).exists():
        continue
    seed = bytes.fromhex((net / "keys" / (name + ".key")).read_text())
    if len(seed) != 32 or len(expected) != 32 or public_of(seed) != expected:
        sys.exit(f"{name}.key differs from network.toml")
    (out / (name + ".json")).write_text(json.dumps(list(seed + expected)))
    # A program goes up through a buffer that has its whole rent. Under a key that is kept, whoever is broken off goes on with it, and leaves no SOL behind.
    buffer = net / "buffers" / (name + ".json")
    if not buffer.exists():
        buffer.parent.mkdir(mode=0o700, exist_ok=True)
        seed = os.urandom(32)
        new = buffer.with_suffix(".new")
        new.write_text(json.dumps(list(seed + public_of(seed))))
        new.replace(buffer)
PY
  fi
  validate_sbf_artifacts
  cli_cfg="$(write_solana_cli_cfg "$tmp")"
  if [[ "$VAULT_KIND" == checks ]]; then
    deploy_sbf "$cli_cfg" "$tmp/program.json" "$CHECKS_SO" solana_squared_sbf.so
    deploy_sbf "$cli_cfg" "$tmp/trampoline.json" "$TRAMPOLINE_SO" trampoline.so
    deploy_sbf "$cli_cfg" "$tmp/verifier.json" "$NOTES_SO" dsig_solana_sbf.so
    return
  fi
  deploy_sbf "$cli_cfg" "$tmp/program.json" "$VAULT_NODE_SO" vault_node.so
  deploy_sbf "$cli_cfg" "$tmp/stake.json" "$STAKE_SO" stake.so
  deploy_sbf "$cli_cfg" "$tmp/trampoline.json" "$TRAMPOLINE_SO" trampoline.so
  deploy_sbf "$cli_cfg" "$tmp/decider.json" "$LAST_PROOF_SO" last_proof.so
  if own_way_out; then
    deploy_sbf "$cli_cfg" "$tmp/escape.json" "$ESCAPE_SO" escape_item.so
    deploy_sbf "$cli_cfg" "$tmp/verifier.json" "$NOTES_SO" dsig_solana_sbf.so
  fi
)

load_node_env() {
  unset VAULT_NODE_OPCODES STAKE_OPCODES
  set -a
  # shellcheck disable=SC1090
  source "$NET_DIR/node.env"
  set +a
  VAULT_KIND="${SSQ_VAULT:-custody}"
  NOTES_SO="${DSIG_SOLANA_SBF_SO:-$NOTES_SO}"
  if [[ "$VAULT_KIND" == checks ]]; then
    CHECKS_SO="$SSQ_CHECKS_SO"
  else
    VAULT_NODE_SO="$SOLANA_SQUARED_SBF_SO"
  fi
  STAKE_SO="$SOLANA_SQUARED_STAKE_SO"
  TRAMPOLINE_SO="$SOLANA_SQUARED_TRAMPOLINE_SO"
  LAST_PROOF_SO="$SOLANA_SQUARED_LAST_PROOF_SO"
  ESCAPE_SO="${SOLANA_SQUARED_ESCAPE_SO:-$ESCAPE_SO}"
  L1_RPC_NODES="$SOLANA_SQUARED_L1_RPC_URL"
  VAULT_NODE_OPCODES="${VAULT_NODE_OPCODES:-${VAULT_NODE_SO%.so}.opcodes}"
  STAKE_OPCODES="${STAKE_OPCODES:-${STAKE_SO%.so}.opcodes}"
}

cmd_network() {
  validate_topology
  validate_sbf_artifacts
  if [[ "$EXECUTE" == 1 ]]; then
    [[ ! -e "$NET_DIR" ]] || die "refusing to overwrite existing network $NET_DIR"
    [[ -d "$L1_DIR" && -d "$L1_DIR/../verifier" && -s "$L1_DIR/../solana_squared_root.semstate" ]] || die "missing rooms, verifier or root beside $L1_DIR"
    local pin
    for pin in SOLANA_SQUARED_BATCH_CIRCUIT SOLANA_SQUARED_ESCAPE_CIRCUIT; do
      [[ "$VAULT_KIND" == custody ]] || break
      if [[ "$pin" == SOLANA_SQUARED_ESCAPE_CIRCUIT ]] && own_way_out; then continue; fi
      [[ "${!pin:-}" =~ ^[[:xdigit:]]{64}$ && ! "${!pin}" =~ ^0+$ ]] || die "set $pin to the nonzero 32-byte digest in hex"
    done
    # keygen writes these ports into every node's file and into the manifest. The network that runs listens from its own base port on
    # (18800 on the first public host), so a port that is taken is found out here and not when `up` starts nodes that cannot bind.
    python3 -I - "$BASE_PORT" "$PROVERS" "$PRODUCERS" "$STAGE_BIND_ADDR" "$STAGE_FAUCET_ADDR" "$STAGE_EXPLORER_ADDR" "$STAGE_ONION_GW_ADDR" <<'PY' || die "something listens where this network would: choose another --base-port or stage address"
import socket, sys
base, provers = int(sys.argv[1]), int(sys.argv[2])
n = len(sys.argv[3].split(","))
ports = {base + i for i in [*range(10 + n), *range(74, 74 + provers + 4)]} | {int(a.rpartition(":")[2]) for a in sys.argv[4:]}
busy = []
for port in sorted(ports):
    with socket.socket() as s:
        s.settimeout(2)
        if s.connect_ex(("127.0.0.1", port)) == 0:
            busy.append(port)
if busy:
    sys.exit("in use on 127.0.0.1: " + " ".join(map(str, busy)))
PY
  fi
  run_cmd mkdir -p "$VK_CACHE_DIR"
  run_cmd chmod 700 "$VK_CACHE_DIR"

  local env_stage="$DEPLOY_DIR/node-$REV.env"
  render_node_env | write_file_or_preview "$env_stage" 600

  local keygen_args=(
    "$BIN" keygen
    --out-dir "$NET_DIR"
    --l1-rpc-url "$L1_RPC_PUBLIC"
    --producers "$PRODUCERS"
    --seats "$SEATS"
    --slot-orders
    --slot-len "$SLOT_LEN"
    --tickets "$TICKETS"
    --relays "$RELAYS"
    --pool-lamports "$POOL_LAMPORTS"
    --market-lamports "$MARKET_LAMPORTS"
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
  if [[ "$LOTTERY_ONLY" -eq 1 ]]; then
    keygen_args+=(--lottery-only)
  fi
  if [[ "$USE_GPU" -eq 1 ]]; then
    keygen_args+=(--gpu)
  fi
  if [[ "$WITH_CREDENTIALS" -eq 1 ]]; then
    keygen_args+=(--credentials --credentials-faucet "${SSQ_CREDENTIALS_FAUCET:-http://$STAGE_FAUCET_ADDR}")
  fi
  # What networks before this one left on Solana, and this one goes by: their programs' addresses, and the key that sealed the circuits.
  [[ -z "${SSQ_SHARED_VAULT:-}" ]] || keygen_args+=(--program-id "$SSQ_SHARED_VAULT")
  [[ -z "${SSQ_SHARED_TRAMPOLINE:-}" ]] || keygen_args+=(--trampoline-program-id "$SSQ_SHARED_TRAMPOLINE")
  [[ -z "${SSQ_SHARED_VERIFIER:-}" ]] || keygen_args+=(--exit-verifier "$SSQ_SHARED_VERIFIER")
  [[ -z "${SSQ_SEALER:-}" ]] || keygen_args+=(--sealer "$SSQ_SEALER")

  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -x "$BIN" ]] || die "solana-squared binary not executable: $BIN"
    # A prover that cannot use the card answers /ready and proves nothing, so the network stands at its first batch. One proof on it now, before there are keys.
    if [[ "$USE_GPU" -eq 1 ]]; then
      (
        set -a
        # shellcheck disable=SC1090
        source "$env_stage"
        set +a
        # shellcheck disable=SC2086
        $EXEC_WRAPPER "$BIN" prove-bench --room venues --gpu --runs 1
      ) || die "this program makes no proof on a graphics card here. Build it with \`--features vulkan\`, or give --no-gpu"
    fi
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
    # Tune gather_ms across sequencer & producers cleanly
    for cfg in "$NET_DIR"/sequencer.toml "$NET_DIR"/producer-*.toml; do
      [[ -f "$cfg" ]] || continue
      python3 -I - "$cfg" "$GATHER_MS" <<'PY'
import re, sys
path, ms = sys.argv[1], int(sys.argv[2])
with open(path, "r", encoding="utf-8") as f:
    text = f.read()
if re.search(r"^gather_ms\s*=", text, re.M):
    text = re.sub(r"^gather_ms\s*=.*$", f"gather_ms = {ms}", text, flags=re.M)
else:
    text = f"gather_ms = {int(ms)}\n" + text
with open(path, "w", encoding="utf-8") as f:
    f.write(text)
PY
    done
    chmod 600 "$NET_DIR"/*.toml
    mkdir -p "$NET_DIR/logs"

    # Hard post-keygen audit: refuse any regression to committee mode, --no-pool, or missing tickets/relays/GPU
    python3 -I - "$NET_DIR" "$USE_GPU" "$TICKETS" "$PRODUCERS" "$VAULT_KIND" "$LOTTERY_ONLY" <<'PY'
import os, sys, tomllib
net_dir, want_gpu = sys.argv[1], sys.argv[2] == "1"
with open(os.path.join(net_dir, "network.toml"), "rb") as f:
    m = tomllib.load(f)
assert m.get("execution", {}).get("mode") == "l1-zk-proof", "execution.mode must be l1-zk-proof"
assert "genesis_pool" in m and m["genesis_pool"] is not None, "genesis_pool missing (--no-pool forbidden)"
assert m["ticket_slab"]["tickets"] == int(sys.argv[3]), "wrong GGM slab size"
clock = m.get("two_gear")
if sys.argv[6] == "1":
    assert clock is None, "--lottery-only, and the manifest has the on-demand clock"
else:
    assert clock == {"fast_timeout_ms": 1200, "stall_slots": 12}, "expected on-demand producer clock"
assert m["genesis_pool"]["flow_epoch_key_hex"], "Flow key missing"
assert len(m["producers"]["list"]) == len(sys.argv[4].split(",")), "producer count"
if sys.argv[5] == "checks":
    assert m.get("custody") is None, "a vault that checks proofs itself has no custody programs: this program made the other kind"
    assert any(bytes.fromhex(m["genesis_pool"]["exit_verifier_hex"])), "exit verifier missing"
for name in ("stake", "decider", "batch_circuit", "escape_circuit") if sys.argv[5] == "custody" else ():
    key = bytes(m["custody"][name])
    assert len(key) == 32 and any(key), f"missing custody.{name}"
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
    printf '[dry-run] set gather_ms = %s on sequencer.toml and producer-*.toml; chmod 600 %s/*.toml; mkdir -p %s/logs\n' "$GATHER_MS" "$NET_DIR" "$NET_DIR"
  fi

  write_public_front
}

write_public_front() {
  local lc_url seq_url
  lc_url="$(read_manifest_field "$NET_DIR/network.toml" "light_client_url" "http://127.0.0.1:$((BASE_PORT + 2))")"
  seq_url="$(read_manifest_field "$NET_DIR/network.toml" "sequencer_url" "http://127.0.0.1:$((BASE_PORT + 1))")"
  render_front_toml "$PUBLIC_BIND_ADDR" "$DEPLOY_DIR/web/current" "$lc_url" "http://$PUBLIC_FAUCET_ADDR" "http://$PUBLIC_EXPLORER_ADDR" "$seq_url" \
    | write_file_or_preview "$NET_DIR/front.toml" 644
}

cmd_bootstrap() {
  validate_topology
  local hours=()
  if [[ -n "$PRODUCER_HOURS" && " ${EXTRA_ARGS[*]-} " != *" --producer-hours"* ]]; then hours=(--producer-hours "$PRODUCER_HOURS"); fi
  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -r "$NET_DIR/node.env" ]] || die "missing $NET_DIR/node.env (run 'network' first)"
    (
      set -a
      # shellcheck disable=SC1090
      source "$NET_DIR/node.env"
      set +a
      "$BIN" bootstrap --dir "$NET_DIR" --funder-key "$FUNDER_KEY" --faucet-lamports "$PUBLIC_FAUCET_FUNDS" ${hours[@]+"${hours[@]}"} ${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"}
    ) || die "bootstrap did not end well. What it paid is where it says: the same command goes on"
    [[ " ${EXTRA_ARGS[*]-} " == *" --dry-run "* ]] || is_done bootstrap
  else
    printf '[dry-run] (set -a; source %s/node.env; set +a; %s)\n' \
      "$NET_DIR" "$(quote_cmd "$BIN" bootstrap --dir "$NET_DIR" --funder-key "$FUNDER_KEY" --faucet-lamports "$PUBLIC_FAUCET_FUNDS" ${hours[@]+"${hours[@]}"} ${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"})"
  fi
}

# What the network takes, line by line, before anybody pays for a program. It ends the script where the funder has less.
cmd_bill() {
  local hours=()
  if [[ -n "$PRODUCER_HOURS" && " ${EXTRA_ARGS[*]-} " != *" --producer-hours"* ]]; then hours=(--producer-hours "$PRODUCER_HOURS"); fi
  local args=("$BIN" bootstrap --dir "$NET_DIR" --dry-run --funder-key "$FUNDER_KEY" --faucet-lamports "$PUBLIC_FAUCET_FUNDS" ${hours[@]+"${hours[@]}"} ${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"})
  if [[ "$EXECUTE" == 0 ]]; then printf '[dry-run] (set -a; source %s/node.env; set +a; %s)\n' "$NET_DIR" "$(quote_cmd "${args[@]}")"; return; fi
  (
    set -a
    # shellcheck disable=SC1090
    source "$NET_DIR/node.env"
    set +a
    "${args[@]}"
  )
}

# STEP: written when a step that pays or that a gate stands on has ended well. `deploy` does not do it again.
is_done() { mkdir -p "$DONE" && touch "$DONE/$1"; }
was_done() { [[ "$EXECUTE" == 1 && -e "$DONE/$1" ]]; }

# UNIT: whether it is there, running or about to. One of another release under the same name is nobody's to pass over.
staged_unit_runs() {
  [[ "$EXECUTE" == 1 ]] || return 1
  case "$(systemctl --user show -p ActiveState --value "$1")" in active|activating|reloading) ;; *) return 1 ;; esac
  systemctl --user show -p ExecStart --value "$1" | grep -qF -e "$NET_DIR/" \
    || die "$1 runs for another network: stop that one first, with its own --rev"
}

# UNIT PROPERTIES AND COMMAND...: start it, unless it runs. One that ends is started again, as the public units are: a machine that is short of memory ends whichever process it likes, by a signal that systemd
# takes for a clean end.
start_staged() {
  local unit="$1" again=(-p Restart=always -p RestartSec=2 -p StartLimitIntervalSec=0)
  shift
  if [[ " $* " == *" Restart="* ]]; then again=(); fi
  if staged_unit_runs "$unit"; then note "$unit runs already"; return; fi
  if [[ "$EXECUTE" == 1 ]]; then systemctl --user reset-failed "$unit" 2>/dev/null || true; fi
  run_cmd systemd-run --user -q "--unit=$unit" ${again[@]+"${again[@]}"} "$@"
}

# UNITS...: stop those that are there, whether they run or wait to be started again.
stop_staged() {
  local unit
  for unit in "$@"; do
    if staged_unit_runs "$unit"; then systemctl --user stop "$unit"; fi
  done
  systemctl --user reset-failed "$@" 2>/dev/null || true
}

# Check each service independently. is-active with multiple names succeeds
# when just one is running. Only direct node endpoints expose /ready.
require_active() {
  local unit
  for unit in "$@"; do
    systemctl --user is-active --quiet "$unit" || die "inactive service: $unit"
  done
}

wait_http() {
  local url="$1" expected="${2:-}" deadline=$((SECONDS + READY_SECONDS)) response
  while true; do
    if response="$(curl -fsS --max-time 8 "$url")"; then
      if [[ -z "$expected" ]] || python3 -I -c '
import json,sys
v=json.load(sys.stdin)["ok"]
if sys.argv[1]=="ready": sys.exit(0 if v.get("ready") is True else 1)
sys.exit(0 if v.get("vault")==sys.argv[1] and v.get("settledBy")=="proof" else 1)' "$expected" <<<"$response"; then
        # Not a bare `return`: in the trap that restores after a failed swap that gives what failed before the trap, and `set -e` ends the restore there without a word.
        return 0
      fi
    fi
    (( SECONDS < deadline )) || die "timeout or wrong network at $url"
    sleep 1
  done
}

# The number of the last batch that the light client has certified, or nothing.
certified_now() {
  curl -fsS --max-time 8 "http://$(read_manifest_field "$NET_DIR/light-client.toml" bind_addr "")/status" 2>/dev/null \
    | python3 -I -c 'import json, sys
n = json.load(sys.stdin)["ok"]["certified_seq"]
print("" if n is None else n)' 2>/dev/null || true
}

# BATCHES: until so many are certified beyond what the light client has now. Nodes that all answer may still refuse each other the next batch for ever, and say so only minutes later.
goes_on() {
  local want="$1" from="" now deadline=$((SECONDS + READY_SECONDS))
  if (( want == 0 )); then return; fi
  if grep -q '^\[two_gear\]' "$NET_DIR/network.toml"; then
    # A batch is made there when somebody wants one. So somebody does: a visitor, by the public front, with a deposit, a payment and an exit that Solana pays.
    note "a visitor goes through http://$PUBLIC_BIND_ADDR/node, for this network makes no batch without one"
    if ! (
      set -a
      # shellcheck disable=SC1090
      source "$NET_DIR/node.env"
      set +a
      "$BIN" journey --dir "$NET_DIR/visitors/$(date -u +%Y%m%dT%H%M%SZ)" --manifest "http://$PUBLIC_BIND_ADDR/node" --payer-key "$NET_DIR/keys/payer.key" --no-private-orders --patience-s "$READY_SECONDS"
    ); then
      die "every node answers, and a visitor does not get through"
    fi
    return 0
  fi
  while true; do
    now="$(certified_now)"
    from="${from:-$now}"
    if [[ -n "$now" ]] && (( now >= from + want )); then note "it goes on: batch $now, and $from at the start"; return; fi
    (( SECONDS < deadline )) || die "every node answers, and the network does not go on: batch ${now:-none} after $READY_SECONDS s, and ${from:-none} at the start"
    sleep 2
  done
}

# URL: until something there answers, whatever it says.
wait_answer() {
  local deadline=$((SECONDS + READY_SECONDS))
  until curl -sS -o /dev/null --max-time 8 "$1"; do
    (( SECONDS < deadline )) || die "nothing answers at $1"
    sleep 1
  done
}

check_nodes() {
  local n addr
  for n in "$@"; do
    addr="$(read_manifest_field "$NET_DIR/$n.toml" bind_addr "")"
    wait_http "http://$addr/ready" ready
  done
}

check_front() {
  local vault
  vault="$(read_manifest_field "$NET_DIR/network.toml" vault_address_hex "")"
  wait_http "http://$2/ready"
  wait_http "http://$3/health"
  wait_http "http://$1/node/network" "$vault"
  wait_http "http://$1/play/node/network" "$vault"
}

# A config discovery error must stop the command, including before a swap.
node_list() {
  local names n
  names="$(discover_node_names "$NET_DIR")"
  [[ -n "$names" ]] || die "no nodes in $NET_DIR"
  node_names=()
  while IFS= read -r n; do
    [[ "$n" =~ ^(committee-[0-9]+|producer-[0-9]+|prover-[0-9]+|sequencer|watchtower|light-client)$ ]] || die "unexpected node $n"
    node_names+=("$n")
  done <<<"$names"
}

cmd_up() {
  validate_topology
  local node_names=()
  node_list

  local n mem
  for n in "${node_names[@]}"; do
    mem="$NODE_MEMORY_MAX"
    [[ "$n" == prover-* ]] && mem="$PROVER_MEMORY_MAX"
    local unit_args=(
      "ssqnew-$n"
      -p "EnvironmentFile=$NET_DIR/node.env"
      -p "MemoryMax=$mem"
      -p "UMask=0077"
      -p "NoNewPrivileges=true"
      -p "StandardOutput=append:$NET_DIR/logs/$n.log"
      -p "StandardError=append:$NET_DIR/logs/$n.log"
      "$BIN" node --config "$NET_DIR/$n.toml"
    )
    start_staged "${unit_args[@]}"
  done

  # Start the 2 seat-vouched dregg-onion HORNET relays (second before first) + local onion-gateway
  local r1_addr r1_key r2_addr door_addr
  r1_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.first.addr" "127.0.0.1:$((BASE_PORT + 75 + PROVERS))")"
  r1_key="$(read_manifest_field "$NET_DIR/network.toml" "relays.first.key_hex" "<RELAY_FIRST_KEY_HEX>")"
  r2_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.second.addr" "127.0.0.1:$((BASE_PORT + 76 + PROVERS))")"
  door_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.door.addr" "127.0.0.1:$((BASE_PORT + 77 + PROVERS))")"

  start_staged ssqnew-relay-second \
    -p "MemoryMax=1G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/relay-second.log" \
    -p "StandardError=append:$NET_DIR/logs/relay-second.log" \
    "$BIN" onion-relay --key-file "$NET_DIR/keys/relay-second.key" \
      --bind-addr "$r2_addr" --next "$door_addr" --ingress-key "$r1_key"

  start_staged ssqnew-relay-first \
    -p "MemoryMax=1G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/relay-first.log" \
    -p "StandardError=append:$NET_DIR/logs/relay-first.log" \
    "$BIN" onion-relay --key-file "$NET_DIR/keys/relay-first.key" \
      --bind-addr "$r1_addr" --next "$r2_addr"

  start_staged ssqnew-onion-gateway \
    -p "MemoryMax=1G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/onion-gateway.log" \
    -p "StandardError=append:$NET_DIR/logs/onion-gateway.log" \
    "$BIN" onion-gateway --network "$NET_DIR/network.toml" --bind-addr "$STAGE_ONION_GW_ADDR"

  if [[ "$EXECUTE" -eq 1 ]]; then
    local units=(ssqnew-relay-first ssqnew-relay-second ssqnew-onion-gateway)
    for n in "${node_names[@]}"; do units+=("ssqnew-$n"); done
    check_nodes "${node_names[@]}"
    wait_http "http://$STAGE_ONION_GW_ADDR/network" "$(read_manifest_field "$NET_DIR/network.toml" vault_address_hex "")"
    require_active "${units[@]}"
  fi
  start_staged_watch
}

# The watch over the network of a directory, and what tells of its own end. The command of SSQ_TELL_CMD may have a secret in it, so it is in a file
# that its owner alone reads, and on no command line and in no unit.
tell_file() { printf '%s/tell.sh' "$NET_DIR"; }

write_tell_file() {
  if [[ -z "$TELL_CMD" && -n "$NTFY_TOPIC_FILE" ]]; then
    write_push_file
    return
  fi
  [[ -n "$TELL_CMD" ]] || return 0
  if [[ "$EXECUTE" == 1 ]]; then
    printf '#!/bin/sh\n# SSQ_TELL_CMD, as the staging script had it.\n%s\n' "$TELL_CMD" | write_file_or_preview "$(tell_file)" 700
  else
    printf '[dry-run] write %s (mode 700) with the command of SSQ_TELL_CMD\n' "$(tell_file)"
  fi
}

# The command for a phone. The topic is in a file for curl, and on no command line, which every user of the machine can read.
write_push_file() {
  local topic=preview
  if [[ "$EXECUTE" == 1 ]]; then
    topic="$(tr -d ' \r\n' < "$NTFY_TOPIC_FILE")" || die "cannot read $NTFY_TOPIC_FILE"
    [[ "$topic" =~ ^[A-Za-z0-9_-]{16,64}$ ]] || die "$NTFY_TOPIC_FILE has no topic in it: 16 to 64 random letters and digits, as \`openssl rand -hex 16\` makes them"
    printf 'url = "%s/%s"\n' "$NTFY_SERVER" "$topic" | write_file_or_preview "$NET_DIR/push.curl" 600
  fi
  write_file_or_preview "$(tell_file)" 700 <<EOF
#!/bin/sh
# What the watch says, to a phone: what broke and since when. Its details name addresses and stay in the watch's log.
awk 'NR == 1 { sub(/^.* is in trouble\\./, "Trouble."); sub(/^.* is whole again/, "Whole again") } /In detail:/ || /runbook/ || !NF { next } { print }' | head -c 3000 \\
  | curl -fsS --max-time 20 --config "\$(dirname "\$0")/push.curl" -H "Title: Devnet" --data-binary @- > /dev/null
EOF
}

somebody_is_told() { [[ -n "$TELL_CMD" || -n "$NTFY_TOPIC_FILE" || -s "$(tell_file)" ]]; }

# NET: the arguments of the watch over the network in that directory, in `watch_args`. The provers are in no manifest.
watch_command() {
  local net="$1" i
  watch_args=(watch --manifest "$net/network.toml" --go-on --within "$WATCH_WITHIN" --every-ms 5000)
  for ((i = 0; i < PROVERS; i++)); do
    if [[ "$EXECUTE" == 1 && ! -e "$NET_DIR/prover-$i.toml" ]]; then break; fi
    watch_args+=(--node "prover-$i=http://$(read_manifest_field "$NET_DIR/prover-$i.toml" bind_addr "127.0.0.1:$((BASE_PORT + 74 + i))")")
  done
  # A purse is short at half of what it is filled with, and not at the watch's own 24 hours, which one of 18 never has.
  if [[ -n "$PRODUCER_HOURS" ]]; then watch_args+=(--purse-hours "$((PRODUCER_HOURS / 2 > 0 ? PRODUCER_HOURS / 2 : 1))"); fi
  if somebody_is_told; then watch_args+=(--tell "$net/tell.sh" --told "$net/told.json"); fi
}

# PROGRAM LOG ARGUMENTS...: the unit that systemd starts when the watch died. It goes on until somebody was told.
render_watch_died_unit() {
  local program="$1" log="$2"
  shift 2
  cat <<EOF
[Unit]
Description=Solana² Devnet: tell that the watch died
StartLimitIntervalSec=0

[Service]
Type=oneshot
ExecStart=${program} $* --died
Restart=on-failure
RestartSec=60
UMask=0077
NoNewPrivileges=true
StandardOutput=append:${log}
StandardError=append:${log}
EOF
}

start_staged_watch() {
  local watch_args=() died=()
  write_tell_file
  watch_command "$NET_DIR"
  if somebody_is_told; then
    render_watch_died_unit "$BIN" "$NET_DIR/logs/watch.log" "${watch_args[@]}" | write_file_or_preview "$RUNTIME_UNITS/ssqnew-watch-died.service" 644
    run_cmd systemctl --user daemon-reload
    died=(-p "OnFailure=ssqnew-watch-died.service")
  fi
  start_staged ssqnew-watch ${died[@]+"${died[@]}"} \
    -p "EnvironmentFile=$NET_DIR/node.env" -p "MemoryMax=2G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "Restart=always" -p "RestartSec=5" -p "StartLimitIntervalSec=0" \
    -p "StandardOutput=append:$NET_DIR/logs/watch.log" \
    -p "StandardError=append:$NET_DIR/logs/watch.log" \
    "$BIN" "${watch_args[@]}"
  if [[ "$EXECUTE" == 1 ]]; then require_active ssqnew-watch; fi
  say_who_is_told
}

say_who_is_told() {
  if somebody_is_told; then
    note "told when the network stops: whoever the command in $(tell_file) reaches"
  else
    note "NOBODY IS TOLD when this network stops: set SSQ_NTFY_TOPIC_FILE or SSQ_TELL_CMD in the env file and run 'up' or 'swap' with it"
  fi
}

cmd_down() {
  # The watch goes first: what is stopped after it is no news.
  local units=(ssqnew-watch ssqnew-watch-died ssqnew-maker) n node_names=()
  node_list
  for n in "${node_names[@]}"; do units+=("ssqnew-$n"); done
  units+=(ssqnew-onion-gateway ssqnew-relay-first ssqnew-relay-second)
  if [[ "$EXECUTE" -eq 1 ]]; then
    stop_staged "${units[@]}"
  else
    printf '[dry-run] %s\n' "$(quote_cmd systemctl --user stop "${units[@]}")"
  fi
}

cmd_stage() {
  local web="${WEB_TAG:-${EXTRA_ARGS[0]:-}}"
  [[ -n "$web" ]] || die "stage requires --web <WEB_TAG> (or positional WEB_TAG under $DEPLOY_DIR/web/<TAG>)"
  check_tag "$web"
  validate_topology
  local web_root="$DEPLOY_DIR/web/$web" identity
  if [[ "$EXECUTE" -eq 1 ]]; then
    [[ -s "$web_root/index.html" ]] || die "missing built web app: $web_root/index.html"
  fi

  local lc_url seq_url
  lc_url="$(read_manifest_field "$NET_DIR/network.toml" "light_client_url" "http://127.0.0.1:$((BASE_PORT + 2))")"
  seq_url="$(read_manifest_field "$NET_DIR/network.toml" "sequencer_url" "http://127.0.0.1:$((BASE_PORT + 1))")"

  # A front lets one address ask the faucet three times a day. Every gate and every run of it comes from this machine's one address, so the staged front,
  # which nobody else reaches, lets it ask more often. Its other limits are the public front's.
  render_front_toml "$STAGE_BIND_ADDR" "$web_root" "$lc_url" "http://$STAGE_FAUCET_ADDR" "http://$STAGE_EXPLORER_ADDR" "$seq_url" "$STAGE_FAUCET_A_DAY" \
    | write_file_or_preview "$NET_DIR/front-stage.toml" 644

  # The gate covers the staged and public fronts.
  write_public_front

  if [[ "$EXECUTE" == 1 ]]; then
    identity="$(gate_identity "$web")"
    if staged_unit_runs ssqnew-front && staged_unit_runs ssqnew-faucet && staged_unit_runs ssqnew-explorer \
      && printf '%s\n' "$identity" | cmp -s - "$NET_DIR/.stage-id"; then
      check_front "$STAGE_BIND_ADDR" "$STAGE_FAUCET_ADDR" "$STAGE_EXPLORER_ADDR"
      note "this release is staged already at http://$STAGE_BIND_ADDR"
      return
    fi
    # Whatever a gate said was of another front, page or binary.
    rm -f -- "$NET_DIR/.stage-id" "$NET_DIR/.playwright-ok" "$DONE/stranger"
    stop_staged ssqnew-front ssqnew-explorer ssqnew-faucet
  fi

  start_staged ssqnew-faucet \
    -p "EnvironmentFile=$NET_DIR/node.env" -p "MemoryMax=2G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/faucet.log" \
    -p "StandardError=append:$NET_DIR/logs/faucet.log" \
    "$BIN" faucet --network "$NET_DIR/network.toml" --key-file "$NET_DIR/keys/faucet.key" \
      --ledger "$NET_DIR/faucet-paid.txt" --bind-addr "$STAGE_FAUCET_ADDR" \
      --here 20000000 --above 3000000 --daily 50

  start_staged ssqnew-explorer \
    -p "EnvironmentFile=$NET_DIR/node.env" -p "MemoryMax=2G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/explorer.log" \
    -p "StandardError=append:$NET_DIR/logs/explorer.log" \
    "$BIN" explorer --network "$NET_DIR/network.toml" --data "$NET_DIR/explorer" \
      --bind-addr "$STAGE_EXPLORER_ADDR"

  start_staged ssqnew-front \
    -p "Environment=$FRONT_ENV" -p "MemoryMax=2G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "StandardOutput=append:$NET_DIR/logs/front.log" \
    -p "StandardError=append:$NET_DIR/logs/front.log" \
    "$BIN" front --config "$NET_DIR/front-stage.toml"

  if [[ "$EXECUTE" -eq 1 ]]; then
    check_front "$STAGE_BIND_ADDR" "$STAGE_FAUCET_ADDR" "$STAGE_EXPLORER_ADDR"
    require_active ssqnew-faucet ssqnew-explorer ssqnew-front
    gate_identity "$web" | cmp -s - <(printf '%s\n' "$identity") || die "release changed during startup"
    printf '%s\n' "$identity" | write_file_or_preview "$NET_DIR/.stage-id" 600
    note "staged unified front live at http://$STAGE_BIND_ADDR (serving /node and /play/node)"
  fi
}

cmd_unstage() {
  local units=(ssqnew-front ssqnew-explorer ssqnew-faucet)
  if [[ "$EXECUTE" -eq 1 ]]; then
    stop_staged "${units[@]}"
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

  local seed_args=("$BIN" seed-demo --dir "$NET_DIR" --manifest "$NET_DIR/network.toml" --payer-key "$NET_DIR/keys/payer.key" ${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"})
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

# NET: the arguments of the maker of the network in that directory, in `maker_args`.
maker_command() {
  maker_args=(seed-demo --keep --dir "$1" --manifest "$1/network.toml" --payer-key "$1/keys/payer.key"
    --maker-lamports "$MAKER_LAMPORTS" --most-lamports-a-day "$MAKER_LAMPORTS_A_DAY" --most-orders-a-day "$MAKER_ORDERS_A_DAY")
}

# A network that takes no private orders ends it well, and then nothing starts it again. A signal from elsewhere is no such end.
cmd_maker() {
  local maker_args=()
  maker_command "$NET_DIR"
  start_staged ssqnew-maker \
    -p "EnvironmentFile=$NET_DIR/node.env" -p "MemoryMax=4G" -p "UMask=0077" -p "NoNewPrivileges=true" \
    -p "Restart=on-failure" -p "RestartForceExitStatus=SIGTERM" -p "RestartSec=30" -p "StartLimitIntervalSec=0" \
    -p "StandardOutput=append:$NET_DIR/logs/maker.log" \
    -p "StandardError=append:$NET_DIR/logs/maker.log" \
    "$BIN" "${maker_args[@]}"
}

# NET: the arguments of `refill` for the network in that directory, in `refill_args`.
refill_command() {
  refill_args=(refill --dir "$1" --funder-key "$REFILL_KEY" --most-lamports-a-day "$REFILL_LAMPORTS_A_DAY" --leave-lamports "$REFILL_LEAVES" --execute)
  if [[ -n "$PRODUCER_HOURS" ]]; then refill_args+=(--producer-hours "$PRODUCER_HOURS"); fi
  if somebody_is_told; then refill_args+=(--tell "$1/tell.sh"); fi
}

cmd_refill() {
  local refill_args=()
  [[ -n "$REFILL_LAMPORTS_A_DAY" ]] || die "say in SSQ_REFILL_LAMPORTS_A_DAY how many lamports may leave its key in 24 hours"
  [[ -n "$REFILL_KEY" ]] || die "name in SSQ_REFILL_KEY a key of its own to pay from, and not the funder's"
  refill_command "$NET_DIR"
  if [[ "$EXECUTE" == 0 ]]; then printf '[dry-run] (set -a; source %s/node.env; set +a; %s)\n' "$NET_DIR" "$(quote_cmd "$BIN" "${refill_args[@]}")"; return; fi
  (
    set -a
    # shellcheck disable=SC1090
    source "$NET_DIR/node.env"
    set +a
    "$BIN" "${refill_args[@]}"
  )
}

# The refill of the public network as a timer. It is written down and left off: `systemctl --user enable --now solana2-refill.timer` is the word that lets money go by itself.
install_refill_units() {
  local net="$1" refill_args=()
  if [[ -z "$REFILL_LAMPORTS_A_DAY" || -z "$REFILL_KEY" ]]; then
    note "no refill is prepared: it wants SSQ_REFILL_LAMPORTS_A_DAY and SSQ_REFILL_KEY"
    return
  fi
  refill_command "$net"
  write_file_or_preview "$UNITS/solana2-refill.service" 644 <<EOF
[Unit]
Description=Solana² Devnet: the purses of those who settle, filled up again
After=network-online.target

[Service]
Type=oneshot
EnvironmentFile=${net}/node.env
ExecStart=${DEPLOY_DIR}/bin/current/solana-squared ${refill_args[*]}
TimeoutStartSec=600
MemoryMax=2G
UMask=0077
NoNewPrivileges=true
StandardOutput=append:${net}/logs/refill.log
StandardError=append:${net}/logs/refill.log
EOF
  write_file_or_preview "$UNITS/solana2-refill.timer" 644 <<EOF
[Unit]
Description=Solana² Devnet: look at the purses every half hour

[Timer]
OnActiveSec=5min
OnUnitActiveSec=30min

[Install]
WantedBy=timers.target
EOF
  note "prepared and OFF: at most $REFILL_LAMPORTS_A_DAY lamports in 24 hours. It goes on with \`systemctl --user enable --now solana2-refill.timer\`"
}

cmd_journey() {
  local args=("$BIN" journey --dir "$NET_DIR" --payer-key "$NET_DIR/keys/payer.key" ${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"})
  if [[ "$EXECUTE" -eq 1 ]]; then
    (
      set -a
      # shellcheck disable=SC1090
      source "$NET_DIR/node.env"
      set +a
      "${args[@]}"
    )
    is_done journey
  else
    printf '[dry-run] (set -a; source %s/node.env; set +a; %s)\n' "$NET_DIR" "$(quote_cmd "${args[@]}")"
  fi
}

# The state of the maker's order, as `seed-demo --keep` wrote it down: whether it waits in the window now, for a visitor to meet.
maker_rests() {
  curl -fsS --max-time 20 "http://$STAGE_BIND_ADDR/node/state" 2>/dev/null | python3 -I -c 'import json, sys
order = json.load(open(sys.argv[1])).get("order") or {}
window = json.load(sys.stdin)["ok"]["window"]
sys.exit(not any(o["intent"] == order.get("intent") and o.get("shut") is None for o in window))' "$NET_DIR/demo-maker.json" 2>/dev/null
}

# A browser gate needs an order to cross, and the gate before it may just have taken that one.
wait_for_maker() {
  [[ "$EXECUTE" == 1 ]] || return 0
  local deadline=$((SECONDS + READY_SECONDS))
  until maker_rests; do
    staged_unit_runs ssqnew-maker && [[ "$(systemctl --user show -p NRestarts --value ssqnew-maker)" -lt 3 ]] || die "the maker does not stay up: see $NET_DIR/logs/maker.log"
    (( SECONDS < deadline )) || die "the maker has no order standing after $READY_SECONDS s: see $NET_DIR/logs/maker.log"
    sleep 2
  done
}

gate_identity() {
  python3 -I - "$NET_DIR" "$BIN" "$DEPLOY_DIR/web/$1" "$STAGE_BIND_ADDR" "$REPO_ROOT/dreggference/web" <<'PY'
import hashlib, pathlib, sys, tomllib
net, binary, web, bind, app = sys.argv[1:]
net, binary, web, app = map(pathlib.Path, [net, binary, web, app])
front = tomllib.loads((net / "front-stage.toml").read_text())
if front["web_root"] != str(web) or front["bind_addr"] != bind or not (web / "index.html").is_file():
    sys.exit("the staged front must serve the selected web release")
files = [binary, net / "node.env", *net.glob("*.toml"), app / "scripts/demo-flow-e2e.mjs",
         app / "scripts/demo-checks.mjs", app / "wallet-ext/build.mjs"]
for root in [web, app / "wallet-ext/src", app / "src/wasm"]:
    files.extend(f for f in root.rglob("*") if f.is_file())
for path in sorted(files):
    with path.open("rb") as f:
        print(hashlib.file_digest(f, "sha256").hexdigest(), path)
PY
}

check_gate_tools() {
  "$NODE_BIN" -e 'const [a, b] = process.versions.node.split(".").map(Number); process.exit(a > 22 || (a === 22 && b >= 18) ? 0 : 1)' \
    || die "the browser gates need Node 22.18 or later: name it in SSQ_NODE"
  local d
  for d in vite esbuild; do
    [[ -d "$REPO_ROOT/dreggference/web/node_modules/$d" ]] || die "no $d in dreggference/web/node_modules: run npm ci there"
  done
  [[ -d "$PLAYWRIGHT_NODE_MODULES/playwright" ]] || die "no Playwright in $PLAYWRIGHT_NODE_MODULES: name its node_modules in PLAYWRIGHT_NODE_MODULES"
}

cmd_playwright() {
  local script="$REPO_ROOT/dreggference/web/scripts/demo-flow-e2e.mjs"
  local stage_url="http://$STAGE_BIND_ADDR" onion_url="http://$STAGE_ONION_GW_ADDR" identity
  local stamp="$NET_DIR/.playwright-ok"
  if [[ "$EXECUTE" == 1 ]]; then
    rm -f -- "$stamp"
    [[ -n "$WEB_TAG" ]] || die "playwright requires --web"
    check_gate_tools
    identity="$(gate_identity "$WEB_TAG")"
    printf '%s\n' "$identity" | cmp -s - "$NET_DIR/.stage-id" || die "restart stage with the selected release"
    check_front "$STAGE_BIND_ADDR" "$STAGE_FAUCET_ADDR" "$STAGE_EXPLORER_ADDR"
    require_active ssqnew-relay-first ssqnew-relay-second ssqnew-onion-gateway ssqnew-front
  fi
  (( ${#EXTRA_ARGS[@]} == 0 )) || die "release gate does not accept forwarded arguments"
  local pw_args=("$NODE_BIN" "$script" --stage-url "$stage_url" --node-url "$stage_url/node" --onion-url "$onion_url")
  if [[ -n "$PLAYWRIGHT_SHOTS" ]]; then pw_args+=(--shots "$PLAYWRIGHT_SHOTS"); fi
  if [[ "$EXECUTE" == 1 ]]; then
    NODE_PATH="$PLAYWRIGHT_NODE_MODULES" "${pw_args[@]}"
    gate_identity "$WEB_TAG" | cmp -s - <(printf '%s\n' "$identity") || die "release changed during gate"
    printf '%s\n' "$identity" | write_file_or_preview "$stamp" 600
  else
    printf '[dry-run] %s\n' "$(quote_cmd "${pw_args[@]}")"
  fi
}

cmd_stranger() {
  local script="$REPO_ROOT/dreggference/web/scripts/stranger-journey-e2e.mjs"
  local stage_url="http://$STAGE_BIND_ADDR"
  local sw_args=("$NODE_BIN" "$script" --site "$stage_url" --node "$stage_url/node" --require-flow)
  if [[ -n "$PLAYWRIGHT_SHOTS" ]]; then
    sw_args+=(--shots "$PLAYWRIGHT_SHOTS")
  fi
  sw_args+=(${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"})

  if [[ "$EXECUTE" -eq 1 ]]; then
    check_gate_tools
    [[ -r "$script" ]] || die "missing incognito stranger Playwright script: $script"
    NODE_PATH="$PLAYWRIGHT_NODE_MODULES" STAGE_URL="$stage_url" "${sw_args[@]}"
    is_done stranger
    note "Incognito zero-extension stranger journey passed against $stage_url"
  else
    printf '[dry-run] NODE_PATH=%s STAGE_URL=%s %s\n' \
      "$PLAYWRIGHT_NODE_MODULES" "$stage_url" "$(quote_cmd "${sw_args[@]}")"
  fi
}

# The units of the public network are this script's: every one that the swap starts is written by it, from `bin/current` and `net-fi`.
# A host that ran earlier releases has units and drop-ins that name other binaries (a front at `bin/door`, a faucet at `bin/faucet`,
# a sequencer held to one build by a drop-in), and a network started on those runs the old programs.
render_node_unit() {
  cat <<EOF
[Unit]
Description=Solana² Devnet node %i
Wants=network-online.target
After=network-online.target
StartLimitIntervalSec=0

[Service]
Type=exec
EnvironmentFile=${DEPLOY_DIR}/net-fi/node.env
ExecStart=${DEPLOY_DIR}/bin/current/solana-squared node --config ${DEPLOY_DIR}/net-fi/%i.toml
Restart=always
RestartSec=2
TimeoutStopSec=30
LimitNOFILE=65536
MemoryMax=${NODE_MEMORY_MAX}
UMask=0077
NoNewPrivileges=true
StandardOutput=append:${DEPLOY_DIR}/net-fi/logs/%i.log
StandardError=append:${DEPLOY_DIR}/net-fi/logs/%i.log

[Install]
WantedBy=default.target
EOF
}

# NAME DESCRIPTION WITH_NODE_ENV ARGUMENTS...: a service of the public network beside its nodes.
render_side_unit() {
  local name="$1" what="$2" env="$3"
  shift 3
  cat <<EOF
[Unit]
Description=Solana² Devnet: ${what}
After=network-online.target
StartLimitIntervalSec=0

[Service]
Type=exec
EOF
  if [[ "$env" == 1 ]]; then printf 'EnvironmentFile=%s/net-fi/node.env\n' "$DEPLOY_DIR"; fi
  if [[ "$name" == front ]]; then printf 'Environment=%s\n' "$FRONT_ENV"; fi
  cat <<EOF
ExecStart=${DEPLOY_DIR}/bin/current/solana-squared $*
Restart=always
RestartSec=2
LimitNOFILE=65536
MemoryMax=2G
UMask=0077
NoNewPrivileges=true
StandardOutput=append:${DEPLOY_DIR}/net-fi/logs/${name}.log
StandardError=append:${DEPLOY_DIR}/net-fi/logs/${name}.log

[Install]
WantedBy=default.target
EOF
}

# The explorer's index is the staged one, beside the network it is of: an index of the network before would answer for this one.
install_public_units() {
  local r1_addr="$1" r1_key="$2" r2_addr="$3" door_addr="$4" net="$DEPLOY_DIR/net-fi"
  render_node_unit | write_file_or_preview "$UNITS/solana2@.service" 644
  render_side_unit front "the site and the node's public door" 0 front --config "$net/front.toml" \
    | write_file_or_preview "$UNITS/solana2-front.service" 644
  render_side_unit faucet "test lamports for accounts that ask" 1 faucet --network "$net/network.toml" --key-file "$net/keys/faucet.key" \
    --ledger "$net/faucet-paid.txt" --bind-addr "$PUBLIC_FAUCET_ADDR" --here 20000000 --above 3000000 --daily 50 \
    | write_file_or_preview "$UNITS/solana2-faucet.service" 644
  render_side_unit explorer "the explorer's index" 1 explorer --network "$net/network.toml" --data "$net/explorer" --bind-addr "$PUBLIC_EXPLORER_ADDR" \
    | write_file_or_preview "$UNITS/solana2-explorer.service" 644
  render_relay_unit "second" "$r2_addr" "$door_addr" "$r1_key" | write_file_or_preview "$UNITS/solana2-relay-second.service" 644
  render_relay_unit "first" "$r1_addr" "$r2_addr" "" | write_file_or_preview "$UNITS/solana2-relay-first.service" 644
  local watch_args=() maker_args=()
  maker_command "$net"
  render_side_unit maker "a private order that stands for visitors" 1 "${maker_args[@]}" \
    | sed 's/^Restart=always$/Restart=on-failure\nRestartForceExitStatus=SIGTERM/; s/^RestartSec=2$/RestartSec=30/; s/^MemoryMax=2G$/MemoryMax=4G/' \
    | write_file_or_preview "$UNITS/solana2-maker.service" 644
  write_tell_file
  watch_command "$net"
  render_side_unit watch "a watch over the network" 1 "${watch_args[@]}" \
    | if somebody_is_told; then sed 's/^StartLimitIntervalSec=0$/&\nOnFailure=solana2-watch-died.service/'; else cat; fi \
    | write_file_or_preview "$UNITS/solana2-watch.service" 644
  if somebody_is_told; then
    render_watch_died_unit "$DEPLOY_DIR/bin/current/solana-squared" "$net/logs/watch.log" "${watch_args[@]}" \
      | write_file_or_preview "$UNITS/solana2-watch-died.service" 644
  fi
  install_refill_units "$net"
  printf '[Service]\nMemoryMax=%s\n' "$PROVER_MEMORY_MAX" \
    | write_file_or_preview "$UNITS/solana2@prover-0.service.d/memory.conf" 644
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

prepare_manifest() {
  local dir="$1"
  "$BIN" manifest --manifest "$NET_DIR/network.toml" --out "$dir/devnet.toml"
  cp "$PUBLISH/devnet.json" "$dir/devnet.json"
  python3 -I - "$dir/devnet.toml" "$dir/devnet.json" "$PUBLIC_URL" <<'PY'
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
if m["light_client_url"] != public_url or m["sequencer_url"] != public_url:
    sys.exit("manifest does not point at the public front")
ssq = doc.setdefault("solana_squared", {})
for stale in ("relays", "exit_verifier", "producers", "stake_program_id", "decider_program_id", "force_window"):
    ssq.pop(stale, None)
custody = m.get("custody")
if custody:
    ssq["stake_program_id"] = b58(bytes(custody["stake"]).hex())
    ssq["decider_program_id"] = b58(bytes(custody["decider"]).hex())
    ssq["force_window"] = custody["force_window"]
elif m.get("genesis_pool"):
    ssq["exit_verifier"] = b58(m["genesis_pool"]["exit_verifier_hex"])
ssq["tickets"] = m["ticket_slab"]["tickets"]
ssq["name"] = m.get("name", ssq.get("name", "Solana² Devnet"))
ssq["rpc"] = m.get("l1_rpc_url", "https://api.devnet.solana.com")
ssq["program_id"] = b58(m["program_id_hex"])
if m.get("trampoline_program_id_hex"):
    ssq["trampoline_program_id"] = b58(m["trampoline_program_id_hex"])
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
}

# Replace files and links by rename in the destination directory. The services
# are stopped across the set of pointer changes. Each original is kept for back.
replace_file() {
  local tmp
  tmp="$(mktemp "$2.next.XXXXXXXX")"
  cp -p -- "$1" "$tmp"
  mv -Tf -- "$tmp" "$2"
}

replace_link() {
  ln -s -- "$1" "$2.next.$$"
  mv -Tf -- "$2.next.$$" "$2"
}

publish_manifest() {
  replace_file "$1/devnet.toml" "$PUBLISH/devnet.toml"
  replace_file "$1/devnet.json" "$PUBLISH/devnet.json"
}

cmd_sync_manifest() (
  if [[ "$EXECUTE" == 0 ]]; then
    run_cmd "$BIN" manifest --manifest "$NET_DIR/network.toml" --out "$NET_DIR/export-preview/devnet.toml"
    note "validate both exports before publishing to $PUBLISH"
    return
  fi
  local dir
  dir="$(mktemp -d "$NET_DIR/.export.XXXXXXXX")"
  trap 'rm -rf -- "$dir"' EXIT
  prepare_manifest "$dir"
  cp -p "$PUBLISH/devnet.toml" "$dir/old.toml"
  trap 'replace_file "$dir/old.toml" "$PUBLISH/devnet.toml"; rm -rf -- "$dir"' EXIT
  publish_manifest "$dir"
  trap - EXIT
  rm -rf -- "$dir"
)

active_units() {
  systemctl --user --no-pager --plain --no-legend --type=service,timer --state=active list-units 'solana2*' | awk '{print $1}'
}

# The unit files and drop-in directories of the public network, and the links by which some of them start with the machine: services by one target, and the refill's timer by the other.
public_unit_paths() {
  [[ -d "$UNITS" ]] || return 0
  find "$UNITS" -mindepth 1 -maxdepth 1 -name 'solana2*' ! -name '*.tmp.*' ! -name '*.next.*' -printf '%f\n' | LC_ALL=C sort
}
public_wants() {
  [[ -d "$UNITS" ]] || return 0
  find "$UNITS" -mindepth 2 -maxdepth 2 -type l -path '*.target.wants/solana2*' -printf '%P\n' | LC_ALL=C sort
}

# Units and boot links of the release that is leaving go into the rollback directory, never away: `back` and a failed swap put the saved ones in their place.
set_aside_units() {
  local to file
  to="$(mktemp -d "$BACKUP/set-aside.XXXXXXXX")"
  mkdir "$to/units" "$to/wants"
  while IFS= read -r file; do
    mv -- "$UNITS/$file" "$to/units/$file"
  done < <(public_unit_paths)
  while IFS= read -r file; do
    mkdir -p "$to/wants/${file%/*}"
    mv -- "$UNITS/$file" "$to/wants/$file"
  done < <(public_wants)
}

snapshot() {
  local file
  for file in net-fi bin/current bin/door web/current; do
    [[ -L "$DEPLOY_DIR/$file" ]] || die "expected a symlink at $DEPLOY_DIR/$file"
  done
  mkdir -p "$BACKUP/bin" "$BACKUP/web"
  for file in net-fi bin/current bin/door web/current; do
    readlink "$DEPLOY_DIR/$file" > "$BACKUP/$file"
  done
  active_units > "$BACKUP/services"
  cp -p "$PUBLISH"/devnet.{toml,json} "$BACKUP/"
  cp -p "$NET_DIR/sequencer.toml" "$BACKUP/"
  mkdir -p "$BACKUP/units" "$BACKUP/wants"
  while IFS= read -r file; do
    [[ ! -L "$UNITS/$file" ]] || die "unexpected linked unit: $file"
    cp -a -- "$UNITS/$file" "$BACKUP/units/$file"
  done < <(public_unit_paths)
  while IFS= read -r file; do
    mkdir -p "$BACKUP/wants/${file%/*}"
    cp -a -- "$UNITS/$file" "$BACKUP/wants/$file"
  done < <(public_wants)
  touch "$BACKUP/ready"
}

# The network that ran before a swap, going on beside the new one. Its units have names of their own, so that nothing that goes over `solana2*` takes them for this network's,
# and name its directory and its binaries themselves, for `net-fi` and `bin/current` are the new network's. The same node must never run twice, for two of it would sign twice:
# its units under the old names are stopped before these start, and these before the old ones start again.
before_units() {
  systemctl --user --no-pager --plain --no-legend --all list-units 'ssqbefore*' | awk '{print $1}'
  if [[ -d "$UNITS/default.target.wants" ]]; then find "$UNITS/default.target.wants" -maxdepth 1 -name 'ssqbefore*' -printf '%f\n'; fi
}

stop_before() {
  local unit
  while IFS= read -r unit; do
    if [[ -n "$unit" ]]; then systemctl --user stop "$unit"; systemctl --user --quiet disable "$unit"; fi
  done < <(before_units | LC_ALL=C sort -u)
  if [[ -d "$UNITS" ]]; then find "$UNITS" -mindepth 1 -maxdepth 1 -name 'ssqbefore*' -exec rm -r -- {} +; fi
  systemctl --user daemon-reload
}

# Asked before anything is stopped: the old network's directory, and that nothing of it stands in the new one's way.
check_before() {
  local old
  [[ -z "$(before_units)" ]] || die "a network stands at /before already: \`end-before\` ends it"
  [[ -n "$KEEP_BEFORE" ]] || return 0
  old="$(realpath -e "$DEPLOY_DIR/net-fi")"
  [[ -s "$DEPLOY_DIR/web/$KEEP_BEFORE/index.html" ]] || die "no page $DEPLOY_DIR/web/$KEEP_BEFORE for the network at /before"
  [[ -f "$UNITS/solana2@.service" ]] || die "the network that runs has no unit solana2@.service to go on by"
  ! grep -lE '/(net-fi|bin/(current|door))/' "$old"/*.toml "$old/node.env" >&2 || die "these files of the old network name links that the swap changes"
  python3 -I - "$old" "$PUBLIC_FAUCET_ADDR" "$PUBLIC_EXPLORER_ADDR" "$NET_DIR" <<'PY'
import glob, sys, tomllib
old, *new, net = sys.argv[1:]
addr = lambda u: u.split("//")[-1].rstrip("/")
f = tomllib.load(open(old + "/front.toml", "rb"))
binds = lambda d: {t["bind_addr"] for t in (tomllib.load(open(p, "rb")) for p in glob.glob(d + "/*.toml") if not p.rsplit("/", 1)[1].startswith("front")) if "bind_addr" in t}
used = binds(old) | ({addr(f["explorer"])} if f.get("explorer") else set())
both = used & (set(new) | binds(net))
if both:
    sys.exit(f"the network that goes on at /before listens at {', '.join(sorted(both))}, and so would the new one: choose other addresses")
PY
}

# From the units that `set_aside_units` saved. Its faucet does not come along, and Solana's RPC is asked for its wallets by the new network's faucet, which is on the same cluster.
start_before() {
  local old="$1" vault file name to unit units=() n
  while IFS= read -r file; do
    case "$file" in solana2@.service|solana2@*.service.d|solana2-explorer.service|solana2-explorer.service.d|solana2-relay-*) ;; *) continue ;; esac
    to="$UNITS/ssqbefore${file#solana2}"
    cp -a -- "$BACKUP/units/$file" "$to"
    while IFS= read -r name; do
      python3 -I - "$name" "$old" "$DEPLOY_DIR" "$(cat "$BACKUP/bin/current")" "$(cat "$BACKUP/bin/door")" <<'PY'
import pathlib, re, sys
p, old, deploy, current, door = sys.argv[1:]
p = pathlib.Path(p)
t = p.read_text()
t = re.sub(r"[^\s=:]*/net-fi/", lambda _: old + "/", t)
t = re.sub(r"[^\s=:]*/bin/(current|door)/", lambda m: f"{deploy}/bin/{current if m[1] == 'current' else door}/", t)
p.write_text(re.sub(r"(?m)^(Description=)(.*)$", r"\1\2 (the network before, at /before)", t))
PY
    done < <(find "$to" -type f)
  done < <(ls "$BACKUP/units")
  systemctl --user daemon-reload
  while IFS= read -r unit; do
    case "$unit" in solana2@*.service|solana2-explorer.service|solana2-relay-*.service) units+=("ssqbefore${unit#solana2}") ;; esac
  done < "$BACKUP/services"
  systemctl --user --quiet enable "${units[@]}"
  systemctl --user start "${units[@]}"
  for unit in "${units[@]}"; do
    if [[ "$unit" == ssqbefore@* ]]; then n="${unit#ssqbefore@}"; wait_http "http://$(read_manifest_field "$old/${n%.service}.toml" bind_addr "")/ready" ready; fi
  done
}

# What the public front has of it, or, with no OLD, nothing any more.
front_before() {
  python3 -I - "$NET_DIR/front.toml" "${1:-}" "$DEPLOY_DIR/web/$KEEP_BEFORE" "http://$PUBLIC_FAUCET_ADDR" <<'PY'
import json, os, sys, tomllib
p, old, web, solana = sys.argv[1:]
mark = "\n# The network before this one goes on here, for those who have something in it.\n"
t = open(p).read().split(mark)[0].rstrip("\n") + "\n"
if old:
    f = tomllib.load(open(old + "/front.toml", "rb"))
    a = {"at": "/before", "web_root": web, "node": f["node"], "solana": solana, **{k: f[k] for k in ("others", "explorer", "follower", "sequencer") if f.get(k)}}
    t += mark + "[[also]]\n" + "".join(f"{k} = {json.dumps(v)}\n" for k, v in a.items())
tomllib.loads(t)
open(p + ".next", "w").write(t)
os.chmod(p + ".next", 0o644)
os.replace(p + ".next", p)
PY
}

cmd_end_before() {
  if [[ "$EXECUTE" == 0 ]]; then note "stop and disable: $(before_units | LC_ALL=C sort -u | tr '\n' ' ')and take /before out of $DEPLOY_DIR/net-fi/front.toml. Nothing is deleted but the units"; return; fi
  [[ "$CONFIRM_PUBLIC_CUTOVER" == 1 ]] || die "end-before requires --confirm-public-cutover"
  [[ "$DEPLOY_DIR/net-fi" -ef "$NET_DIR" ]] || die "revision is not current"
  stop_before
  front_before
  systemctl --user restart solana2-front
  check_front "$PUBLIC_BIND_ADDR" "$PUBLIC_FAUCET_ADDR" "$PUBLIC_EXPLORER_ADDR"
}

restore_release() {
  local file current unit restore=()
  [[ -f "$BACKUP/ready" ]] || die "missing complete snapshot at $BACKUP"
  stop_before
  front_before
  current="$(active_units)"
  while IFS= read -r unit; do
    if [[ -n "$unit" ]]; then systemctl --user stop "$unit"; fi
  done <<<"$current"
  for file in net-fi bin/current bin/door web/current; do
    replace_link "$(cat "$BACKUP/$file")" "$DEPLOY_DIR/$file"
  done
  set_aside_units
  mkdir -p "$UNITS"
  cp -a -- "$BACKUP/units/." "$UNITS/"
  cp -a -- "$BACKUP/wants/." "$UNITS/"
  replace_file "$BACKUP/sequencer.toml" "$NET_DIR/sequencer.toml"
  publish_manifest "$BACKUP"
  systemctl --user daemon-reload
  while IFS= read -r unit; do
    [[ -z "$unit" ]] || restore+=("$unit")
  done < "$BACKUP/services"
  if (( ${#restore[@]} )); then
    systemctl --user start "${restore[@]}"
    # The one that comes back answers where its own front has it, which need not be where this release has its services.
    upgrade_load_live_front "$DEPLOY_DIR/net-fi"
    for unit in "${restore[@]}"; do
      case "$unit" in
        solana2@*.service)
          file="${unit#solana2@}"
          wait_http "http://$(read_manifest_field "$DEPLOY_DIR/net-fi/${file%.service}.toml" bind_addr "")/ready" ready ;;
        solana2-front.service) wait_http "http://$PUBLIC_BIND_ADDR/node/network" ;;
        # What ran before may be older than these two paths, and then it says 404 there: it answers, which is all that is asked.
        solana2-faucet.service) wait_answer "http://$PUBLIC_FAUCET_ADDR/ready" ;;
        solana2-explorer.service) wait_answer "http://$PUBLIC_EXPLORER_ADDR/health" ;;
      esac
    done
    require_active "${restore[@]}"
  fi
  mv "$BACKUP/ready" "$BACKUP/restored"
}

cmd_swap() {
  local web="${WEB_TAG:-${EXTRA_ARGS[0]:-}}"
  [[ -n "$web" ]] || die "swap requires --web <WEB_TAG> (or positional WEB_TAG under $DEPLOY_DIR/web/<TAG>)"
  check_tag "$web"
  validate_topology

  if [[ "$EXECUTE" -eq 1 && "$CONFIRM_PUBLIC_CUTOVER" -ne 1 ]]; then
    die "refusing public cutover 'swap' without BOTH --execute-stage AND --confirm-public-cutover"
  fi

  local node_names=() n new_units=()
  node_list
  for n in "${node_names[@]}"; do
    new_units+=("solana2@$n")
  done
  new_units+=(solana2-relay-second solana2-relay-first solana2-faucet solana2-explorer solana2-front)

  local r1_addr r1_key r2_addr door_addr
  r1_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.first.addr" "127.0.0.1:$((BASE_PORT + 75 + PROVERS))")"
  r1_key="$(read_manifest_field "$NET_DIR/network.toml" "relays.first.key_hex" "<RELAY_FIRST_KEY_HEX>")"
  r2_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.second.addr" "127.0.0.1:$((BASE_PORT + 76 + PROVERS))")"
  door_addr="$(read_manifest_field "$NET_DIR/network.toml" "relays.door.addr" "127.0.0.1:$((BASE_PORT + 77 + PROVERS))")"

  if [[ "$EXECUTE" -eq 0 ]]; then
    note "DRY-RUN public cutover plan (pass --execute-stage --confirm-public-cutover to execute):"
    note "  1. Verify $DEPLOY_DIR/web/$web/index.html, $NET_DIR/.playwright-ok, and prepare public manifests"
    note "  2. Stop staged ssqnew-* units (down + unstage)"
    note "  3. Save links, manifests, unit files and all active services into $DEPLOY_DIR/swap-$REV.was"
    note "  4. Stop all active solana2 units, including any legacy services"
    note "  5. Set aside every solana2* unit file, drop-in and boot link of the release that ran, and write this release's: nodes, front, faucet, explorer, relays, prover MemoryMax=$PROVER_MEMORY_MAX"
    note "  6. Flip symlinks: net-fi -> $NET_DIR, bin/current -> $BIN_TAG, bin/door -> current, web/current -> $web"
    note "  7. Start unified proof-settled units, and have them (and no unit of the release before) start with the machine: ${new_units[*]}, and then solana2-maker and solana2-watch"
    [[ -z "$KEEP_BEFORE" ]] || note "     The network that ran goes on as ssqbefore* units, with the page web/$KEEP_BEFORE, at http://$PUBLIC_BIND_ADDR/before"
    note "  8. Verify all services, HTTP routes and $SWAP_BATCHES batches made after the restart (on demand: a visitor's deposit, payment and exit) before publishing, restore automatically on failure"
    install_public_units "$r1_addr" "$r1_key" "$r2_addr" "$door_addr"
    say_who_is_told
    return 0
  fi

  [[ -s "$DEPLOY_DIR/web/$web/index.html" ]] || die "missing built web app: $DEPLOY_DIR/web/$web/index.html"
  # A rollback directory that was used is kept under another name, and the release may be tried again.
  if [[ -f "$BACKUP/restored" ]]; then mv -T -- "$BACKUP" "$BACKUP.$(date -u +%Y%m%dT%H%M%SZ)"; fi
  # Without `ready` in it the swap that made it ended before it changed anything.
  if [[ -d "$BACKUP" && ! -e "$BACKUP/ready" ]]; then mv -T -- "$BACKUP" "$BACKUP.unused.$(date -u +%Y%m%dT%H%M%SZ)"; fi
  [[ ! -e "$BACKUP" ]] || die "a swap of this release stands, or was broken off: \`back\` puts back what $BACKUP has"
  [[ "$BIN" -ef "$DEPLOY_DIR/bin/$BIN_TAG/solana-squared" ]] || die "public binary differs from staged binary"
  gate_identity "$web" | cmp -s - "$NET_DIR/.playwright-ok" || die "missing or stale gate for $web"
  check_before
  local old_net=""
  [[ -z "$KEEP_BEFORE" ]] || old_net="$(realpath -e "$DEPLOY_DIR/net-fi")"
  mkdir -m 700 "$BACKUP"
  mkdir "$BACKUP/next"
  prepare_manifest "$BACKUP/next"
  snapshot
  cmd_unstage
  cmd_down
  trap 'rc=$?; trap - EXIT; note "cutover failed, restoring $BACKUP"; restore_release; exit "$rc"' EXIT
  local unit
  while IFS= read -r unit; do
    if [[ -n "$unit" ]]; then systemctl --user stop "$unit"; fi
  done < "$BACKUP/services"
  python3 -I - "$NET_DIR/sequencer.toml" "http://$STAGE_FAUCET_ADDR" "http://$PUBLIC_FAUCET_ADDR" <<'PY'
import json, pathlib, re, sys, tomllib
p, old, new = pathlib.Path(sys.argv[1]), sys.argv[2], sys.argv[3]
text = p.read_text()
if tomllib.loads(text).get("credentials", {}).get("faucet") == old:
    text = re.sub(r"(?m)^faucet\s*=.*$", "faucet = " + json.dumps(new), text)
    if tomllib.loads(text)["credentials"]["faucet"] != new:
        sys.exit("could not update the credential faucet")
    p.write_text(text)
PY
  # This release's units in place of every unit, drop-in and boot link of the one that ran.
  set_aside_units
  install_public_units "$r1_addr" "$r1_key" "$r2_addr" "$door_addr"
  systemctl --user daemon-reload

  replace_link "$NET_DIR" "$DEPLOY_DIR/net-fi"
  replace_link "$BIN_TAG" "$DEPLOY_DIR/bin/current"
  replace_link current "$DEPLOY_DIR/bin/door"
  replace_link "$web" "$DEPLOY_DIR/web/current"
  # After a reboot the machine starts this network whole, and nothing of the one before.
  systemctl --user --quiet enable "${new_units[@]}" solana2-maker solana2-watch
  front_before "$old_net"
  if [[ -n "$old_net" ]]; then start_before "$old_net"; fi
  systemctl --user start "${new_units[@]}"
  check_nodes "${node_names[@]}"
  check_front "$PUBLIC_BIND_ADDR" "$PUBLIC_FAUCET_ADDR" "$PUBLIC_EXPLORER_ADDR"
  if [[ -n "$old_net" ]]; then
    wait_http "http://$PUBLIC_BIND_ADDR/before/node/network"
    wait_http "http://$PUBLIC_BIND_ADDR/before/"
    [[ "$(curl -fsS --max-time 8 "http://$PUBLIC_BIND_ADDR/before/node/network" | python3 -I -c 'import json, sys; print(json.load(sys.stdin)["ok"]["vault"])')" == "$(read_manifest_field "$old_net/network.toml" vault_address_hex "")" ]] \
      || die "another network than the one before answers at /before"
  fi
  goes_on "$SWAP_BATCHES"
  # It looks from when all is there: before that it would tell somebody of nodes that are only starting.
  # That the maker stands is no condition of the release.
  systemctl --user start solana2-maker solana2-watch
  require_active "${new_units[@]}" solana2-watch
  say_who_is_told
  publish_manifest "$BACKUP/next"
  trap - EXIT
}

cmd_back() {
  local upgrade_dir="$DEPLOY_DIR/upgrade-$REV.was"
  if [[ -f "$upgrade_dir/status" ]]; then
    case "$(cat "$upgrade_dir/status")" in
      in-progress|done|rolling-back)
        cmd_upgrade_back "$upgrade_dir"
        return
        ;;
    esac
  fi
  if [[ "$EXECUTE" == 0 ]]; then
    note "restore links, unit files, manifests and exactly the previously active services from $BACKUP"
    return
  fi
  [[ "$CONFIRM_PUBLIC_CUTOVER" == 1 ]] || die "back requires --confirm-public-cutover"
  # A swap, or a way back, that was broken off before the links were changed has stopped services all the same.
  [[ -L "$DEPLOY_DIR/net-fi" ]] && { [[ "$DEPLOY_DIR/net-fi" -ef "$NET_DIR" ]] || [[ -f "$BACKUP/ready" && "$(readlink "$DEPLOY_DIR/net-fi")" == "$(cat "$BACKUP/net-fi")" ]]; } || die "revision is not current"
  restore_release
}

# --- Rolling in-place upgrade of the standing network under the same vault ---

realpath_py() {
  python3 -I -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$1"
}

upgrade_lock() {
  mkdir -p "$DEPLOY_DIR"
  exec 9> "$DEPLOY_DIR/.upgrade.lock"
  flock -n 9 || die "another upgrade or rollback is running in $DEPLOY_DIR"
}

unit_name_norm() {
  case "$1" in
    *.service) printf '%s' "$1" ;;
    *) printf '%s.service' "$1" ;;
  esac
}

# UNIT: print the arguments after the binary path from the base systemd unit file (never from release.conf).
base_unit_execstart() {
  local unit base inst=""
  unit="$(unit_name_norm "$1")"
  if [[ "$unit" == solana2@*.service ]]; then
    inst="${unit#solana2@}"
    inst="${inst%.service}"
    base="$UNITS/solana2@.service"
  else
    base="$UNITS/$unit"
  fi
  [[ -r "$base" ]] || die "missing unit file $base"
  python3 -I - "$base" "$inst" <<'PY'
import pathlib, sys
text = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
inst = sys.argv[2]
exec_line = None
for line in text.splitlines():
    s = line.strip()
    if s.startswith("ExecStart="):
        val = s[len("ExecStart="):].strip()
        if val:
            exec_line = val
if not exec_line:
    sys.exit(f"no ExecStart= in {sys.argv[1]}")
if inst:
    exec_line = exec_line.replace("%i", inst)
parts = exec_line.split(None, 1)
if len(parts) < 2:
    sys.exit(f"unexpected ExecStart= in {sys.argv[1]}: {exec_line}")
print(parts[1])
PY
}

# UNIT TARGET_BIN: pin this unit's own binary in a per-unit systemd drop-in on disk so a crash or reboot starts what was meant.
pin_unit_binary() {
  local unit target_bin args dropin
  unit="$(unit_name_norm "$1")"
  target_bin="$2"
  args="$(base_unit_execstart "$unit")"
  dropin="$UNITS/${unit}.d/release.conf"
  write_file_or_preview "$dropin" 644 <<EOF
[Service]
ExecStart=
ExecStart=${target_bin} ${args}
EOF
}

# UNIT: binary path pinned in release.conf, or empty if none.
unit_pinned_bin() {
  local unit dropin
  unit="$(unit_name_norm "$1")"
  dropin="$UNITS/${unit}.d/release.conf"
  [[ -r "$dropin" ]] || return 0
  python3 -I - "$dropin" <<'PY'
import pathlib, sys
for line in pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines():
    s = line.strip()
    if s.startswith("ExecStart="):
        val = s[len("ExecStart="):].strip()
        if val:
            print(val.split(None, 1)[0])
            break
PY
}

# Remove only our temporary release.conf drop-ins (never memory.conf or other drop-ins).
clear_release_dropins() {
  local f dir
  [[ -d "$UNITS" ]] || return 0
  for f in "$UNITS"/solana2*.service.d/release.conf; do
    [[ -e "$f" ]] || continue
    dir="$(dirname "$f")"
    rm -f -- "$f"
    rmdir "$dir" 2>/dev/null || true
  done
}

# UNIT TARGET_BIN: true iff UNIT is active, pinned (or linked) to TARGET_BIN, and its running executable matches TARGET_BIN.
unit_is_on() {
  local unit target_bin want pinned actual pid exe
  unit="$(unit_name_norm "$1")"
  target_bin="$2"
  systemctl --user is-active --quiet "$unit" || return 1
  want="$(realpath_py "$target_bin")"
  pinned="$(unit_pinned_bin "$unit")"
  if [[ -n "$pinned" ]]; then
    actual="$(realpath_py "$pinned")"
  else
    actual="$(realpath_py "$DEPLOY_DIR/bin/current/solana-squared")"
  fi
  [[ "$actual" == "$want" ]] || return 1
  pid="$(systemctl --user show -p MainPID --value "$unit" 2>/dev/null || true)"
  if [[ "$pid" =~ ^[1-9][0-9]*$ && -L "/proc/$pid/exe" ]]; then
    exe="$(realpath_py "/proc/$pid/exe" 2>/dev/null || true)"
    [[ -z "$exe" || "$exe" == "$want" ]] || return 1
  fi
  return 0
}

# BIN: print the commit label reported by `--version`, or empty if unlabelled.
binary_build_label() {
  local out label
  out="$("$1" --version 2>/dev/null || true)"
  label="${out#solana-squared }"
  if [[ -z "$label" || "$label" == "$out" || "$label" == *"names no commit"* ]]; then
    return 0
  fi
  printf '%s' "$label"
}

# LIVE_NET: load live front/faucet/explorer addresses from front.toml when present.
upgrade_load_live_front() {
  local live_net="$1"
  [[ -r "$live_net/front.toml" ]] || return 0
  eval "$(python3 -I - "$live_net/front.toml" <<'PY'
import shlex, sys, tomllib
d = tomllib.loads(open(sys.argv[1], encoding="utf-8").read())
def strip_http(u):
    if not isinstance(u, str): return ""
    for p in ("http://", "https://"):
        if u.startswith(p): return u[len(p):].rstrip("/")
    return u.rstrip("/")
if d.get("bind_addr"):
    print("PUBLIC_BIND_ADDR=" + shlex.quote(d["bind_addr"]))
if d.get("faucet"):
    print("PUBLIC_FAUCET_ADDR=" + shlex.quote(strip_http(d["faucet"])))
if d.get("explorer"):
    print("PUBLIC_EXPLORER_ADDR=" + shlex.quote(strip_http(d["explorer"])))
PY
)"
}

# LIVE_NET: print rolling host groups, one per line: "<host_label> <kind> <unit1> [unit2 ...]"
# Producers are grouped with their matching committee member, smallest stake first (canary) ending at host-0 (sequencer + committee-0).
discover_upgrade_hosts() {
  local live_net="$1"
  python3 -I - "$live_net" <<'PY'
import glob, os, sys, tomllib
live = sys.argv[1]
m = tomllib.loads(open(os.path.join(live, "network.toml"), encoding="utf-8").read())
nodes = {}
for p in sorted(glob.glob(os.path.join(live, "*.toml"))):
    base = os.path.basename(p)[:-5]
    if base in ("network", "cluster", "front", "front-stage", "front-public"):
        continue
    d = tomllib.loads(open(p, encoding="utf-8").read())
    role = d.get("role")
    if isinstance(role, str):
        nodes[base] = d

producers = (m.get("producers") or {}).get("list") or []
emitted = set()
if producers:
    # Order by ascending stake (smallest first as canary), breaking ties by higher index first (so host-0 is last).
    order = sorted(range(len(producers)), key=lambda i: (int(producers[i].get("stake", 0)), -i))
    for i in order:
        units = []
        c = f"committee-{i}"
        p = "sequencer" if i == 0 else f"producer-{i}"
        if c in nodes:
            units.append(f"solana2@{c}.service"); emitted.add(c)
        if p in nodes:
            units.append(f"solana2@{p}.service"); emitted.add(p)
        if units:
            print(f"host-{i} producer-host " + " ".join(units))
else:
    committees = sorted((int(k.split("-", 1)[1]), k) for k in nodes if k.startswith("committee-"))
    for idx, c in reversed(committees):
        print(f"committee-{idx} committee-host solana2@{c}.service")
        emitted.add(c)
    if "sequencer" in nodes:
        print("sequencer sequencer-host solana2@sequencer.service")
        emitted.add("sequencer")

provers = sorted((int(k.split("-", 1)[1]), k) for k in nodes if k.startswith("prover-"))
for _, pr in provers:
    print(f"{pr} prover-host solana2@{pr}.service")
    emitted.add(pr)
if "watchtower" in nodes:
    print("watchtower watchtower-host solana2@watchtower.service")
    emitted.add("watchtower")
if "light-client" in nodes:
    print("light-client light-client-host solana2@light-client.service")
    emitted.add("light-client")
for rest in sorted(set(nodes) - emitted):
    print(f"{rest} other-host solana2@{rest}.service")
PY
}

# Run all pre-flight upgrade compatibility checks (vault programs, step book, rooms, manifest, disk record readability).
# Prints NO_WAY_BACK reason into UPGRADE_NO_WAY_BACK_REASON when the old binary cannot read disk records afterwards.
upgrade_check_compat() {
  local live_net="$1" old_bin="$2" cand_bin="$3" tmp="$4"
  UPGRADE_NO_WAY_BACK_REASON=""

  # 1. Bundle integrity (SHA256SUMS), vault programs, rooms, step book / verifier / floor artifacts, and manifest files.
  local env_dump="$tmp/standing.env.json"
  (
    set -a
    # shellcheck disable=SC1090
    source "$live_net/node.env"
    set +a
    python3 -I -c 'import json, os; print(json.dumps(dict(os.environ)))' > "$env_dump"
  )
  local bundle_env_dump="$tmp/bundle.env.json"
  if [[ -n "$BUNDLE_DIR" && -r "$BUNDLE_DIR/operator.env" ]]; then
    env -i PATH="$PATH" HOME="$HOME" bash -c 'set -a; source "$1"; set +a; python3 -I -c "import json, os; print(json.dumps(dict(os.environ)))"' _ "$BUNDLE_DIR/operator.env" > "$bundle_env_dump"
  else
    printf '{}\n' > "$bundle_env_dump"
  fi

  local cli_env_dump="$tmp/cli.env.json"
  python3 -I - "$VAULT_KIND" "$EXPLICIT_CHECKS_SO" "$EXPLICIT_NOTES_SO" "$EXPLICIT_VAULT_NODE_SO" "$EXPLICIT_VAULT_NODE_OPCODES" "$EXPLICIT_STAKE_SO" "$EXPLICIT_STAKE_OPCODES" "$EXPLICIT_TRAMPOLINE_SO" "$EXPLICIT_LAST_PROOF_SO" "$EXPLICIT_ESCAPE_SO" "$EXPLICIT_L1_DIR" "$EXPLICIT_FLOOR_DIR" <<'PY' > "$cli_env_dump"
import json, sys
keys = ["SSQ_VAULT", "SSQ_CHECKS_SO", "DSIG_SOLANA_SBF_SO", "SOLANA_SQUARED_SBF_SO", "VAULT_NODE_OPCODES",
        "SOLANA_SQUARED_STAKE_SO", "STAKE_OPCODES", "SOLANA_SQUARED_TRAMPOLINE_SO", "SOLANA_SQUARED_LAST_PROOF_SO",
        "SOLANA_SQUARED_ESCAPE_SO", "SSQ_L1_DIR", "SSQ_FLOOR_DIR"]
print(json.dumps(dict(zip(keys, sys.argv[1:]))))
PY

  python3 -I - "$live_net" "$BUNDLE_DIR" "$UPGRADE_MANIFEST" "$env_dump" "$bundle_env_dump" "$cli_env_dump" "$tmp/new-paths.json" <<'PY'
import hashlib, json, os, pathlib, sys, tomllib

live_net = pathlib.Path(sys.argv[1])
bundle_dir = pathlib.Path(sys.argv[2]) if sys.argv[2] else None
explicit_manifest = pathlib.Path(sys.argv[3]) if sys.argv[3] else None
standing = json.loads(pathlib.Path(sys.argv[4]).read_text())
bundle_env = json.loads(pathlib.Path(sys.argv[5]).read_text())
cli_env = json.loads(pathlib.Path(sys.argv[6]).read_text())
out_paths = pathlib.Path(sys.argv[7])

def sha256(path: pathlib.Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def fail(msg: str):
    sys.stderr.write(f"error: refusing upgrade: {msg}\n")
    sys.exit(1)

# 1a. Bundle SHA256SUMS verification
if bundle_dir is not None:
    if not bundle_dir.is_dir():
        fail(f"bundle directory does not exist: {bundle_dir}")
    sums = bundle_dir / "SHA256SUMS"
    if sums.is_file():
        for lineno, raw in enumerate(sums.read_text(encoding="utf-8").splitlines(), 1):
            line = raw.strip()
            if not line:
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                fail(f"{sums}:{lineno}: malformed checksum line")
            want, rel = parts[0], parts[1].lstrip("*")
            target = (bundle_dir / rel).resolve()
            try:
                target.relative_to(bundle_dir.resolve())
            except ValueError:
                fail(f"{sums}:{lineno}: path escapes bundle: {rel}")
            if not target.is_file():
                fail(f"{sums}:{lineno}: missing file {rel}")
            got = sha256(target)
            if got != want:
                fail(f"{sums}:{lineno}: checksum mismatch for {rel}")

# 1b. Standing manifest
m = tomllib.loads((live_net / "network.toml").read_text(encoding="utf-8"))
vault_kind = "checks" if m.get("custody") is None else "custody"
if standing.get("SSQ_VAULT", "custody") != vault_kind:
    fail(f"standing node.env SSQ_VAULT={standing.get('SSQ_VAULT')} disagrees with network.toml ({vault_kind})")

# 1c. Explicit or bundle network.toml manifest comparison
for label, cand_m_path in [
    ("--manifest", explicit_manifest),
    ("bundle network.toml", (bundle_dir / "network.toml") if (bundle_dir and (bundle_dir / "network.toml").is_file()) else None),
]:
    if cand_m_path is None:
        continue
    if not cand_m_path.is_file():
        fail(f"{label} not found: {cand_m_path}")
    cand_m = tomllib.loads(cand_m_path.read_text(encoding="utf-8"))
    if cand_m != m:
        diff_keys = sorted({k for k in set(m) | set(cand_m) if m.get(k) != cand_m.get(k)})
        fail(f"manifest differs from standing network ({label}; keys: {', '.join(diff_keys)})")

# 1d. Bundle operator.env immutable network identity comparison
if bundle_env:
    if "SSQ_VAULT" in bundle_env and bundle_env["SSQ_VAULT"] != vault_kind:
        fail(f"manifest/vault kind differs: standing is {vault_kind}, bundle operator.env has SSQ_VAULT={bundle_env['SSQ_VAULT']}")
    if "SSQ_LOTTERY_ONLY" in bundle_env:
        standing_lottery = "1" if m.get("two_gear") is None else "0"
        if bundle_env["SSQ_LOTTERY_ONLY"] != standing_lottery:
            fail(f"manifest clock differs: standing lottery_only={standing_lottery}, bundle operator.env has SSQ_LOTTERY_ONLY={bundle_env['SSQ_LOTTERY_ONLY']}")
    if "SSQ_SLOT_LEN" in bundle_env and m.get("slot_len") is not None:
        if str(m["slot_len"]) != str(bundle_env["SSQ_SLOT_LEN"]):
            fail(f"manifest slot_len differs: standing={m['slot_len']}, bundle operator.env={bundle_env['SSQ_SLOT_LEN']}")
    if "SSQ_PRODUCERS" in bundle_env and m.get("producers", {}).get("list"):
        standing_stakes = ",".join(str(p["stake"]) for p in m["producers"]["list"])
        if standing_stakes != bundle_env["SSQ_PRODUCERS"]:
            fail(f"manifest producers differ: standing={standing_stakes}, bundle operator.env={bundle_env['SSQ_PRODUCERS']}")
    if "SSQ_TICKETS" in bundle_env and m.get("ticket_slab", {}).get("tickets") is not None:
        if str(m["ticket_slab"]["tickets"]) != str(bundle_env["SSQ_TICKETS"]):
            fail(f"manifest ticket_slab differs: standing={m['ticket_slab']['tickets']}, bundle operator.env={bundle_env['SSQ_TICKETS']}")
    if "SSQ_RELAYS" in bundle_env:
        has_relays = m.get("relays") is not None
        want_relays = str(bundle_env["SSQ_RELAYS"]) != "0"
        if has_relays != want_relays:
            fail(f"manifest relays differ: standing has_relays={has_relays}, bundle operator.env SSQ_RELAYS={bundle_env['SSQ_RELAYS']}")

# 1e. Vault programs byte-for-byte comparison
if vault_kind == "checks":
    prog_vars = [
        ("solana_squared_sbf.so", "SSQ_CHECKS_SO"),
        ("trampoline.so", "SOLANA_SQUARED_TRAMPOLINE_SO"),
        ("dsig_solana_sbf.so", "DSIG_SOLANA_SBF_SO"),
    ]
else:
    prog_vars = [
        ("vault_node.so", "SOLANA_SQUARED_SBF_SO"),
        ("vault_node.opcodes", "VAULT_NODE_OPCODES"),
        ("stake.so", "SOLANA_SQUARED_STAKE_SO"),
        ("stake.opcodes", "STAKE_OPCODES"),
        ("trampoline.so", "SOLANA_SQUARED_TRAMPOLINE_SO"),
        ("last_proof.so", "SOLANA_SQUARED_LAST_PROOF_SO"),
    ]
    c = m.get("custody") or {}
    if c.get("escape_verifier"):
        prog_vars.extend([
            ("escape_item.so", "SOLANA_SQUARED_ESCAPE_SO"),
            ("dsig_solana_sbf.so", "DSIG_SOLANA_SBF_SO"),
        ])
    if c.get("crossing"):
        prog_vars.append(("crossing.so", "SOLANA_SQUARED_CROSSING_SO"))

bundle_progs = (bundle_dir / "programs") if (bundle_dir and (bundle_dir / "programs").is_dir()) else None
for default_name, var in prog_vars:
    old_val = standing.get(var, "")
    if not old_val:
        continue
    old_p = pathlib.Path(old_val)
    if not old_p.is_file():
        fail(f"standing network program missing on disk: {var}={old_p}")
    new_p = None
    if bundle_progs is not None:
        base = old_p.name
        cand = bundle_progs / base
        if not cand.is_file() and (bundle_progs / "last-proof-samples" / base).is_file():
            cand = bundle_progs / "last-proof-samples" / base
        if not cand.is_file():
            fail(f"vault program {base} ({var}) is missing from new bundle {bundle_progs}")
        new_p = cand
    elif cli_env.get(var) and pathlib.Path(cli_env[var]).is_file() and os.path.realpath(cli_env[var]) != os.path.realpath(old_p):
        new_p = pathlib.Path(cli_env[var])
    if new_p is not None:
        h_old, h_new = sha256(old_p), sha256(new_p)
        if h_old != h_new:
            fail(f"vault program {old_p.name} differs (standing={h_old[:16]}, new={h_new[:16]})")

# 1f. Rooms and step book / verifier / floor artifacts byte-for-byte comparison
old_l1 = pathlib.Path(standing["SSQ_L1_DIR"]) if standing.get("SSQ_L1_DIR") else None
old_floor = pathlib.Path(standing["SSQ_FLOOR_DIR"]) if standing.get("SSQ_FLOOR_DIR") else None
new_l1 = None
new_floor = None
if bundle_dir is not None and (bundle_dir / "artifacts").is_dir():
    new_l1 = bundle_dir / "artifacts/sem_vm/solana_squared_l1"
    new_floor = bundle_dir / "artifacts"
else:
    if cli_env.get("SSQ_L1_DIR") and old_l1 and pathlib.Path(cli_env["SSQ_L1_DIR"]).is_dir() and os.path.realpath(cli_env["SSQ_L1_DIR"]) != os.path.realpath(old_l1):
        new_l1 = pathlib.Path(cli_env["SSQ_L1_DIR"])
    if cli_env.get("SSQ_FLOOR_DIR") and old_floor and pathlib.Path(cli_env["SSQ_FLOOR_DIR"]).is_dir() and os.path.realpath(cli_env["SSQ_FLOOR_DIR"]) != os.path.realpath(old_floor):
        new_floor = pathlib.Path(cli_env["SSQ_FLOOR_DIR"])

def tree_hashes(root: pathlib.Path, pred=None):
    out = {}
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(root).as_posix()
        if pred and not pred(rel):
            continue
        out[rel] = sha256(p)
    return out

def diff_trees(label: str, old_d: pathlib.Path, new_d: pathlib.Path, pred=None):
    if not old_d.is_dir():
        fail(f"standing {label} directory missing: {old_d}")
    if not new_d.is_dir():
        fail(f"new release lacks {label} directory: {new_d}")
    a, b = tree_hashes(old_d, pred), tree_hashes(new_d, pred)
    if a != b:
        changed = sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))
        shown = ", ".join(changed[:8]) + (f" (+{len(changed) - 8} more)" if len(changed) > 8 else "")
        fail(f"{label} differ between standing network and new release: {shown}")

if old_l1 and new_l1:
    diff_trees("rooms", old_l1, new_l1)
    old_ver, new_ver = old_l1.parent / "verifier", new_l1.parent / "verifier"
    if old_ver.is_dir() or new_ver.is_dir():
        diff_trees("step book verifier", old_ver, new_ver)
    old_root, new_root = old_l1.parent / "solana_squared_root.semstate", new_l1.parent / "solana_squared_root.semstate"
    if old_root.is_file() or new_root.is_file():
        if not (old_root.is_file() and new_root.is_file()) or sha256(old_root) != sha256(new_root):
            fail("step book root (solana_squared_root.semstate) differs between standing network and new release")

if old_floor and new_floor:
    floor_pred = lambda rel: "/" not in rel and (rel.endswith(".export") or ".zl" in rel)
    old_fl = tree_hashes(old_floor, floor_pred)
    new_fl = tree_hashes(new_floor, floor_pred)
    if old_fl != new_fl:
        changed = sorted(k for k in set(old_fl) | set(new_fl) if old_fl.get(k) != new_fl.get(k))
        shown = ", ".join(changed[:8]) + (f" (+{len(changed) - 8} more)" if len(changed) > 8 else "")
        fail(f"step book floor statements differ between standing network and new release: {shown}")

out_paths.write_text(json.dumps({
    "new_l1_dir": str(new_l1) if new_l1 else standing.get("SSQ_L1_DIR", ""),
    "new_floor_dir": str(new_floor) if new_floor else standing.get("SSQ_FLOOR_DIR", ""),
    "bundle_no_way_back": bundle_env.get("SSQ_NO_WAY_BACK", ""),
}))
PY

  local check_l1_dir check_floor_dir bundle_nwb
  check_l1_dir="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["new_l1_dir"])' "$tmp/new-paths.json")"
  check_floor_dir="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["new_floor_dir"])' "$tmp/new-paths.json")"
  bundle_nwb="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["bundle_no_way_back"])' "$tmp/new-paths.json")"

  # 2. Public manifest export parity between old binary and new binary on the standing network.
  if [[ "$EXECUTE" == 0 ]]; then
    note "checking manifest export parity: $(quote_cmd "$cand_bin" manifest --manifest "$live_net/network.toml" --out "$tmp/new-manifest.toml")"
  fi
  (
    set -a
    # shellcheck disable=SC1090
    source "$live_net/node.env"
    set +a
    "$old_bin" manifest --manifest "$live_net/network.toml" --out "$tmp/old-manifest.toml" > /dev/null
  ) || die "refusing upgrade: standing binary failed to export manifest for $live_net/network.toml"
  (
    set -a
    # shellcheck disable=SC1090
    source "$live_net/node.env"
    [[ -z "$check_l1_dir" ]] || export SSQ_L1_DIR="$check_l1_dir"
    [[ -z "$check_floor_dir" ]] || export SSQ_FLOOR_DIR="$check_floor_dir"
    set +a
    "$cand_bin" manifest --manifest "$live_net/network.toml" --out "$tmp/new-manifest.toml" > /dev/null
  ) || die "refusing upgrade: new binary failed to export manifest for $live_net/network.toml"
  python3 -I - "$tmp/old-manifest.toml" "$tmp/new-manifest.toml" <<'PY' || die "refusing upgrade: manifest exported by new binary differs from standing binary"
import sys, tomllib
a = tomllib.loads(open(sys.argv[1], encoding="utf-8").read())
b = tomllib.loads(open(sys.argv[2], encoding="utf-8").read())
if a != b:
    diff = sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))
    sys.stderr.write(f"manifest keys differ: {', '.join(diff)}\n")
    sys.exit(1)
PY

  # 3. Binary-level `check` on standing configs: step book, ledger name, room VK, on-chain program sources, keys, WALs.
  local node_names=() n check_out check_rc
  local saved_net_dir="$NET_DIR" saved_exec="$EXECUTE"
  NET_DIR="$live_net" EXECUTE=1
  node_list
  NET_DIR="$saved_net_dir" EXECUTE="$saved_exec"

  run_cand_check() {
    local cfg="$1" mode="$2"
    local args=(check --config "$cfg")
    [[ "$mode" == offline ]] && args+=(--offline)
    (
      set -a
      # shellcheck disable=SC1090
      source "$live_net/node.env"
      [[ -z "$check_l1_dir" ]] || export SSQ_L1_DIR="$check_l1_dir"
      [[ -z "$check_floor_dir" ]] || export SSQ_FLOOR_DIR="$check_floor_dir"
      set +a
      "$cand_bin" "${args[@]}" 2>&1
    )
  }

  for n in "${node_names[@]}"; do
    local mode=offline
    if [[ "$n" == sequencer || "$n" == prover-0 ]]; then mode=online; fi
    check_rc=0
    check_out="$(run_cand_check "$live_net/$n.toml" "$mode")" || check_rc=$?
    if [[ "$check_rc" != 0 ]]; then
      # On a healthy already-running network, a settler's purse can have spent below what a fresh start asks for;
      # warn instead of refusing when purse balance is the sole FAIL line, while still refusing any other FAIL.
      local purse_warn=""
      if [[ "$mode" == online ]] && purse_warn="$(python3 -I -c '
import sys
fails = [l for l in sys.stdin.read().splitlines() if l.startswith("FAIL ")]
if fails and all("pays for this node" in l and "it needs" in l for l in fails):
    print("; ".join(l[5:].strip() for l in fails))
    sys.exit(0)
sys.exit(1)
' <<<"$check_out")"; then
        note "warning: $n purse is below fresh-start threshold (continuing upgrade of running network): $purse_warn"
      else
        printf '%s\n' "$check_out" >&2
        die "refusing upgrade: $cand_bin check failed on $live_net/$n.toml"
      fi
    fi
    if grep -qE 'is built from the sources|does not say from which sources' <<<"$check_out"; then
      printf '%s\n' "$check_out" >&2
      die "refusing upgrade: vault program on Solana differs from new binary's sources ($n)"
    fi
  done

  # 4. Disk record readability & no-way-back check (before touching any live unit).
  local reasons=() wal_dir
  for n in "${node_names[@]}"; do
    wal_dir="$(python3 -I -c 'import sys, tomllib; print(tomllib.loads(open(sys.argv[1], encoding="utf-8").read()).get("wal_dir", ""))' "$live_net/$n.toml")"
    [[ -n "$wal_dir" && -f "$wal_dir/node.wal" ]] || continue
    if ! "$cand_bin" wal --dir "$wal_dir" > /dev/null 2>&1; then
      die "refusing upgrade: new binary cannot read existing WAL at $wal_dir"
    fi
    if ! "$old_bin" wal --dir "$wal_dir" > /dev/null 2>&1; then
      reasons+=("old binary already cannot read $wal_dir/node.wal")
    fi
  done

  # 4b. Unkeyed-to-SSQKEYED log migration probe (using exact BLAKE3 SSQKEYED header from durable.rs).
  local unkeyed_log
  unkeyed_log="$(python3 -I - "$live_net" "$tmp/keyed-probe" <<'PY'
import glob, os, pathlib, struct, sys

live = pathlib.Path(sys.argv[1])
probe = pathlib.Path(sys.argv[2])
unkeyed = []
for pat in ("wal/*/node.wal", "wal/*/made.log"):
    for p in sorted(live.glob(pat)):
        if p.is_file() and p.stat().st_size > 0:
            head = p.read_bytes()[:8]
            if head != b"SSQKEYED":
                unkeyed.append(str(p))
if not unkeyed:
    sys.exit(0)

# Pure-Python single-chunk BLAKE3 (len <= 1024) matching durable.rs Frames::head_sum.
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
M32 = 0xFFFFFFFF
def ror(x, n): return ((x >> n) | ((x << (32 - n)) & M32)) & M32
def g(s, a, b, c, d, mx, my):
    s[a] = (s[a] + s[b] + mx) & M32; s[d] = ror(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32;      s[b] = ror(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & M32; s[d] = ror(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32;      s[b] = ror(s[b] ^ s[c], 7)
def compress(cv, block, blen, flags):
    m = list(struct.unpack("<16I", block.ljust(64, b"\0")))
    s = list(cv) + IV[:4] + [0, 0, blen, flags]
    for _ in range(7):
        g(s,0,4,8,12,m[0],m[1]);  g(s,1,5,9,13,m[2],m[3])
        g(s,2,6,10,14,m[4],m[5]); g(s,3,7,11,15,m[6],m[7])
        g(s,0,5,10,15,m[8],m[9]); g(s,1,6,11,12,m[10],m[11])
        g(s,2,7,8,13,m[12],m[13]);g(s,3,4,9,14,m[14],m[15])
        m = [m[i] for i in PERM]
    return [(s[i] ^ s[i + 8]) & M32 for i in range(8)]
def blake3_short(data: bytes) -> bytes:
    cv = list(IV)
    blocks = [data[i:i+64] for i in range(0, len(data), 64)] or [b""]
    for i, b in enumerate(blocks):
        fl = (1 if i == 0 else 0) | ((2 | 8) if i == len(blocks) - 1 else 0)
        cv = compress(cv, b, len(b), fl)
    return struct.pack("<8I", *cv)

probe.mkdir(parents=True, exist_ok=True)
key = bytes(range(1, 33))
tag = blake3_short(b"solana-squared.wal.frame/v1" + b"SSQKEYED" + key)[:8]
(probe / "node.wal").write_bytes(b"SSQKEYED" + key + tag)
print(unkeyed[0])
PY
)"
  if [[ -n "$unkeyed_log" ]]; then
    if "$cand_bin" wal --dir "$tmp/keyed-probe" > /dev/null 2>&1 && ! "$old_bin" wal --dir "$tmp/keyed-probe" > /dev/null 2>&1; then
      reasons+=("existing log $unkeyed_log is unkeyed; the new binary rewrites it under SSQKEYED and the old binary cannot read keyed logs")
    fi
  fi

  # 4c. Explicit bundle / environment one-way markers or sample WAL check.
  if [[ "${SSQ_NO_WAY_BACK:-0}" == 1 || "$bundle_nwb" == 1 ]]; then
    reasons+=("SSQ_NO_WAY_BACK=1 declared for this release")
  fi
  if [[ -n "$BUNDLE_DIR" ]]; then
    local marker
    for marker in "$BUNDLE_DIR/NO_WAY_BACK" "$BUNDLE_DIR/ONE_WAY_UPGRADE"; do
      if [[ -e "$marker" ]]; then
        reasons+=("bundle marks one-way upgrade ($(head -n 1 "$marker" 2>/dev/null || basename "$marker"))")
      fi
    done
    if [[ -f "$BUNDLE_DIR/disk-format" ]]; then
      local old_fmt="" new_fmt
      new_fmt="$(tr -d ' \r\n' < "$BUNDLE_DIR/disk-format")"
      if [[ -f "$live_net/.disk-format" ]]; then
        old_fmt="$(tr -d ' \r\n' < "$live_net/.disk-format")"
      elif [[ -n "$check_l1_dir" ]]; then
        local old_bundle_fmt
        old_bundle_fmt="$(python3 -I -c 'import json, pathlib, sys; p = json.load(open(sys.argv[1])).get("SSQ_L1_DIR",""); print(pathlib.Path(p).parents[2] / "disk-format" if len(pathlib.Path(p).parents) > 2 else "")' "$env_dump")"
        [[ -f "$old_bundle_fmt" ]] && old_fmt="$(tr -d ' \r\n' < "$old_bundle_fmt")"
      fi
      if [[ -n "$old_fmt" && "$old_fmt" != "$new_fmt" ]]; then
        reasons+=("disk format changes from $old_fmt to $new_fmt")
      fi
    fi
    if [[ -f "$BUNDLE_DIR/wal-sample/node.wal" ]]; then
      if ! "$old_bin" wal --dir "$BUNDLE_DIR/wal-sample" > /dev/null 2>&1; then
        reasons+=("old binary cannot read records written by the new binary ($BUNDLE_DIR/wal-sample)")
      fi
    fi
  fi

  if (( ${#reasons[@]} > 0 )); then
    UPGRADE_NO_WAY_BACK_REASON="$(printf '%s; ' "${reasons[@]}")"
    UPGRADE_NO_WAY_BACK_REASON="${UPGRADE_NO_WAY_BACK_REASON%; }"
    note "NO WAY BACK: $UPGRADE_NO_WAY_BACK_REASON"
    if [[ "$ALLOW_NO_WAY_BACK" != 1 ]]; then
      die "NO WAY BACK: $UPGRADE_NO_WAY_BACK_REASON — the old binary will not read the disk afterwards. Pass --allow-no-way-back to proceed without rollback"
    fi
    note "proceeding with --allow-no-way-back (automatic and manual rollback disabled)"
  fi
}

# Copy the new binary (and web page, if requested) from BUNDLE_DIR or an external --bin into DEPLOY_DIR/bin/<tag> after compat checks pass.
upgrade_install_release() {
  local bin_tag="$1" web_tag="$2" src_bin="$3" tmp
  local bin_dir="$DEPLOY_DIR/bin/$bin_tag"
  local dest_bin="$bin_dir/solana-squared"
  if [[ ! -x "$dest_bin" || ( -x "$src_bin" && ! "$src_bin" -ef "$dest_bin" ) ]]; then
    local copy_from="$src_bin"
    if [[ ! -x "$copy_from" ]]; then
      [[ -n "$BUNDLE_DIR" && -x "$BUNDLE_DIR/bin/solana-squared" ]] || die "no executable binary at $src_bin or $BUNDLE_DIR/bin/solana-squared"
      copy_from="$BUNDLE_DIR/bin/solana-squared"
    fi
    mkdir -p "$bin_dir"
    cp -- "$copy_from" "$dest_bin.new"
    chmod 755 "$dest_bin.new"
    mv -T -- "$dest_bin.new" "$dest_bin"
    note "installed $dest_bin from $copy_from"
  fi
  if [[ -n "$web_tag" && ! -s "$DEPLOY_DIR/web/$web_tag/index.html" ]]; then
    [[ -n "$BUNDLE_DIR" && -s "$BUNDLE_DIR/web/index.html" ]] || die "missing built web app at $DEPLOY_DIR/web/$web_tag and $BUNDLE_DIR/web"
    mkdir -p "$DEPLOY_DIR/web"
    tmp="$DEPLOY_DIR/web/.$web_tag.new.$$"
    rm -rf -- "$tmp"
    cp -r -- "$BUNDLE_DIR/web" "$tmp"
    mv -T -- "$tmp" "$DEPLOY_DIR/web/$web_tag"
    note "installed $DEPLOY_DIR/web/$web_tag from $BUNDLE_DIR"
  fi
}

# LIVE_NET OLD_BIN UNITS...: verify OLD_BIN still reads every node WAL of these units.
upgrade_check_old_reads_wals() {
  local live_net="$1" old_bin="$2"
  shift 2
  local unit node wal_dir
  for unit in "$@"; do
    [[ "$unit" == solana2@*.service ]] || continue
    node="${unit#solana2@}"
    node="${node%.service}"
    [[ -r "$live_net/$node.toml" ]] || continue
    wal_dir="$(python3 -I -c 'import sys, tomllib; print(tomllib.loads(open(sys.argv[1], encoding="utf-8").read()).get("wal_dir", ""))' "$live_net/$node.toml")"
    [[ -n "$wal_dir" && -f "$wal_dir/node.wal" ]] || continue
    "$old_bin" wal --dir "$wal_dir" > /dev/null 2>&1 || return 1
  done
  return 0
}

# LIVE_NET: current settled batch count (l1_seq) from light-client or any responsive node.
upgrade_l1_seq_now() {
  local live_net="$1"
  python3 -I - "$live_net" <<'PY'
import glob, json, os, sys, tomllib, urllib.request
live = sys.argv[1]
candidates = []
for name in ("light-client", "sequencer", "producer-1", "committee-0", "committee-1"):
    p = os.path.join(live, f"{name}.toml")
    if os.path.isfile(p):
        candidates.append(p)
for p in sorted(glob.glob(os.path.join(live, "*.toml"))):
    if p not in candidates and os.path.basename(p)[:-5] not in ("network", "cluster", "front", "front-stage", "front-public"):
        candidates.append(p)
for p in candidates:
    try:
        addr = tomllib.loads(open(p, encoding="utf-8").read()).get("bind_addr", "")
        if not addr: continue
        with urllib.request.urlopen(f"http://{addr}/status", timeout=5) as r:
            ok = json.load(r).get("ok") or {}
        seq = ok.get("l1_seq")
        if isinstance(seq, int):
            print(seq)
            sys.exit(0)
    except Exception:
        continue
PY
}

# LIVE_NET HOST_LABEL HOST_KIND TARGET_BIN S_AFTER_READY VOTES_JSON LOG_OFFSETS_JSON UNITS...
# Wait until a batch seq >= S_AFTER_READY has settled on Solana THROUGH this host.
upgrade_wait_batch_through_host() {
  local live_net="$1" host_label="$2" host_kind="$3" target_bin="$4" s_after="$5" votes_json="$6" offsets_json="$7"
  shift 7
  local host_units=("$@")
  local deadline=$((SECONDS + READY_SECONDS)) last_nudge=0 nudge_n=0
  local started=$SECONDS

  while true; do
    local settled_seq=""
    settled_seq="$(python3 -I - "$live_net" "$host_label" "$host_kind" "$s_after" "$votes_json" "$offsets_json" "${host_units[@]}" <<'PY'
import json, os, re, sys, tomllib, urllib.request

live, host_label, host_kind = sys.argv[1], sys.argv[2], sys.argv[3]
s_after = int(sys.argv[4])
votes_before = json.loads(sys.argv[5])
offsets = json.loads(sys.argv[6])
units = sys.argv[7:]

def node_name(u):
    u = u[:-8] if u.endswith(".service") else u
    return u[len("solana2@"):] if u.startswith("solana2@") else u

def bind_addr(name):
    return tomllib.loads(open(os.path.join(live, f"{name}.toml"), encoding="utf-8").read())["bind_addr"]

def get_json(url):
    with urllib.request.urlopen(url, timeout=6) as r:
        return json.load(r).get("ok")

nodes = [node_name(u) for u in units]
statuses = {}
for n in nodes:
    try:
        statuses[n] = get_json(f"http://{bind_addr(n)}/status")
    except Exception:
        sys.exit(1)

# Determine settled batch count visible across the host and light-client.
l1_seqs = [st.get("l1_seq") for st in statuses.values() if isinstance(st, dict) and isinstance(st.get("l1_seq"), int)]
if len(l1_seqs) != len(nodes):
    sys.exit(1)
cur_l1 = min(l1_seqs)

lc_addr = None
if os.path.isfile(os.path.join(live, "light-client.toml")):
    lc_addr = bind_addr("light-client")
    try:
        lc_st = get_json(f"http://{lc_addr}/status")
        if isinstance(lc_st.get("l1_seq"), int):
            cur_l1 = min(cur_l1, lc_st["l1_seq"])
    except Exception:
        pass

if cur_l1 <= s_after:
    sys.exit(1)

def log_has(name, pattern):
    p = os.path.join(live, "logs", f"{name}.log")
    if not os.path.isfile(p):
        return None
    off = int(offsets.get(name, 0))
    with open(p, "rb") as f:
        size = os.fstat(f.fileno()).st_size
        f.seek(off if size >= off else 0)
        chunk = f.read().decode("utf-8", errors="replace")
    return bool(re.search(pattern, chunk))

def fetch_batches(seq):
    urls = []
    if lc_addr:
        urls.append(f"http://{lc_addr}/light/batch/{seq}")
    for n in nodes:
        if n.startswith("committee-") or n == "light-client":
            urls.append(f"http://{bind_addr(n)}/light/batch/{seq}")
    out = []
    for u in urls:
        try:
            b = get_json(u)
            if isinstance(b, dict):
                out.append(b)
        except Exception:
            continue
    return out

for seq in range(cur_l1 - 1, s_after - 1, -1):
    if host_kind == "producer-host":
        idx = int(host_label.split("-", 1)[1])
        c_name = f"committee-{idx}"
        p_name = "sequencer" if idx == 0 else f"producer-{idx}"
        ok = True
        if p_name in statuses:
            ps = statuses[p_name]
            if not (ps.get("l1_seq", 0) > seq and ps.get("shows_settled") is True and (ps.get("certified_seq") is not None and int(ps["certified_seq"]) >= seq)):
                ok = False
        if c_name in statuses:
            cs = statuses[c_name]
            if not (cs.get("l1_seq", 0) > seq and cs.get("shows_settled") is True and (cs.get("certified_seq") is not None and int(cs["certified_seq"]) >= seq) and int(cs.get("state_seq") or 0) > seq):
                ok = False
            voted = log_has(c_name, rf"amid the votes on batch {seq}\b")
            if voted is False:
                vb = votes_before.get(c_name) or {}
                if cs.get("votes") == vb.get("votes") and cs.get("headers_signed") == vb.get("headers_signed"):
                    ok = False
        if not ok:
            continue
        batches = fetch_batches(seq)
        if not any(b.get("settled") is True for b in batches):
            continue
        participated = False
        for b in batches:
            fin = b.get("final")
            blk = b.get("block")
            if isinstance(fin, dict) and isinstance(fin.get("signers"), list) and idx in fin["signers"]:
                participated = True
            if isinstance(blk, dict) and blk.get("producer") == idx:
                participated = True
        # Also check the producer's own status `producers.final` (every producer records its own signature there).
        if not participated and p_name in statuses:
            pf = (statuses[p_name].get("producers") or {}).get("final")
            if isinstance(pf, dict) and pf.get("seq") == seq and isinstance(pf.get("signers"), list) and idx in pf["signers"]:
                participated = True
        if participated:
            print(seq)
            sys.exit(0)
    elif host_kind == "committee-host":
        c_name = nodes[0]
        cs = statuses[c_name]
        if not (cs.get("l1_seq", 0) > seq and cs.get("shows_settled") is True and (cs.get("certified_seq") is not None and int(cs["certified_seq"]) >= seq) and int(cs.get("state_seq") or 0) > seq):
            continue
        voted = log_has(c_name, rf"amid the votes on batch {seq}\b")
        if voted is False:
            vb = votes_before.get(c_name) or {}
            if cs.get("votes") == vb.get("votes") and cs.get("headers_signed") == vb.get("headers_signed"):
                continue
        print(seq)
        sys.exit(0)
    elif host_kind == "sequencer-host":
        ps = statuses[nodes[0]]
        if not (ps.get("l1_seq", 0) > seq and ps.get("shows_settled") is True and (ps.get("certified_seq") is not None and int(ps["certified_seq"]) >= seq)):
            continue
        if any(b.get("settled") is True for b in fetch_batches(seq)):
            print(seq)
            sys.exit(0)
    elif host_kind == "prover-host":
        pr = nodes[0]
        if statuses[pr].get("l1_seq", 0) <= seq:
            continue
        proved = log_has(pr, rf"amid the (?:proofs|settlement) of batch {seq}\b")
        if proved is True or proved is None:
            print(seq)
            sys.exit(0)
    elif host_kind == "light-client-host":
        lc = statuses[nodes[0]]
        if not (lc.get("l1_seq", 0) > seq and int(lc.get("batches") or 0) > seq and (lc.get("certified_seq") is not None and int(lc["certified_seq"]) >= seq) and lc.get("shows_settled") is True):
            continue
        if any(b.get("settled") is True for b in fetch_batches(seq)):
            print(seq)
            sys.exit(0)
    else:
        st = statuses[nodes[0]]
        if st.get("l1_seq", 0) > seq and st.get("shows_settled") is True and (st.get("certified_seq") is not None and int(st["certified_seq"]) >= seq):
            print(seq)
            sys.exit(0)
sys.exit(1)
PY
)" && [[ -n "$settled_seq" ]] && {
      note "batch $settled_seq settled through $host_label"
      return 0
    }

    if (( SECONDS >= deadline )); then
      die "no batch settled through $host_label within $READY_SECONDS s (needed seq >= $s_after)"
    fi

    # On an idle network, trigger a real batch directly via the network manifest (preserving public front IP action limits).
    if (( SECONDS - started >= 8 && (last_nudge == 0 || SECONDS - last_nudge >= 25) )); then
      nudge_n=$((nudge_n + 1))
      last_nudge=$SECONDS
      note "network idle for $host_label: sending a direct visitor to settle a batch through it"
      (
        set -a
        # shellcheck disable=SC1090
        source "$live_net/node.env"
        set +a
        "$target_bin" journey --dir "$live_net/visitors/upgrade-${REV}-${host_label}-$(date -u +%Y%m%dT%H%M%SZ)-${nudge_n}" \
          --manifest "$live_net/network.toml" --payer-key "$live_net/keys/payer.key" \
          --no-private-orders --patience-s "$READY_SECONDS"
      ) || die "visitor did not get through while verifying $host_label"
      continue
    fi
    sleep 2
  done
}

# LIVE_NET BIN LABEL: send a real visitor through the public front.
upgrade_run_visitor() {
  local live_net="$1" bin="$2" label="$3"
  note "sending a visitor through http://$PUBLIC_BIND_ADDR/node ($label)"
  (
    set -a
    # shellcheck disable=SC1090
    source "$live_net/node.env"
    set +a
    "$bin" journey --dir "$live_net/visitors/upgrade-${REV}-${label}-$(date -u +%Y%m%dT%H%M%SZ)" \
      --manifest "http://$PUBLIC_BIND_ADDR/node" --payer-key "$live_net/keys/payer.key" \
      --no-private-orders --patience-s "$READY_SECONDS"
  ) || die "a visitor did not get through http://$PUBLIC_BIND_ADDR/node ($label)"
}

# HOST:PORT: wait for TCP connect within READY_SECONDS (for binary HORNET relays).
upgrade_wait_tcp() {
  local addr="$1" deadline=$((SECONDS + READY_SECONDS))
  while true; do
    if python3 -I - "$addr" <<'PY'
import socket, sys
h, _, p = sys.argv[1].rpartition(":")
with socket.create_connection((h, int(p)), timeout=4):
    pass
PY
    then
      return 0
    fi
    (( SECONDS < deadline )) || die "relay does not listen at $addr"
    sleep 1
  done
}

# LIVE_NET TARGET_BIN TARGET_WEB_TAG OTHER_BIN CHECK_WAL_WITH_OTHER REQUIRE_BATCHES MODE(forward|back|auto-rollback) UPGRADE_DIR
# Unified rolling engine: one host after another, per-unit release.conf pinning, zero all-at-once stop.
upgrade_roll_units() {
  local live_net="$1" target_bin="$2" target_web="$3" other_bin="$4" check_other_wal="$5" require_batches="$6" mode="$7" upgrade_dir="$8"
  local target_build=""
  target_build="$(binary_build_label "$target_bin")"

  # Snapshot of managed units from the upgrade state directory.
  local managed=() u
  while IFS= read -r u; do
    [[ -n "$u" ]] && managed+=("$(unit_name_norm "$u")")
  done < "$upgrade_dir/units"
  is_managed() {
    local want="$1" m
    for m in "${managed[@]}"; do [[ "$m" == "$want" ]] && return 0; done
    return 1
  }

  local host_lines=() line
  while IFS= read -r line; do
    [[ -n "$line" ]] && host_lines+=("$line")
  done < <(discover_upgrade_hosts "$live_net")

  # Reverse host order during auto-rollback so the last touched host rolls back first.
  if [[ "$mode" == auto-rollback ]]; then
    local rev_lines=() idx
    for ((idx = ${#host_lines[@]} - 1; idx >= 0; idx--)); do
      rev_lines+=("${host_lines[$idx]}")
    done
    host_lines=("${rev_lines[@]}")
  fi

  local canary_done=0
  local vault_hex
  vault_hex="$(read_manifest_field "$live_net/network.toml" vault_address_hex "")"

  # Helper: roll one side service if it is in the managed list and not yet on target_bin (and target_web for front).
  roll_side_service() {
    local unit="$1" check_kind="$2" check_arg="${3:-}"
    unit="$(unit_name_norm "$unit")"
    is_managed "$unit" || return 0
    if unit_is_on "$unit" "$target_bin" && [[ "$check_kind" != front || -z "$target_web" || "$(readlink "$DEPLOY_DIR/web/current" 2>/dev/null || true)" == "$target_web" ]]; then
      [[ "$mode" == auto-rollback ]] || note "$unit already runs target release; skipping"
      return 0
    fi
    note "== $mode: $unit"
    if [[ "$check_kind" == front && -n "$target_web" ]]; then
      replace_link "$target_web" "$DEPLOY_DIR/web/current"
    fi
    pin_unit_binary "$unit" "$target_bin"
    if [[ "$unit" == solana2-watch.service && -f "$UNITS/solana2-watch-died.service" ]]; then
      pin_unit_binary solana2-watch-died.service "$target_bin"
    fi
    systemctl --user daemon-reload
    systemctl --user restart "$unit"
    case "$check_kind" in
      tcp)
        [[ -z "$check_arg" ]] || upgrade_wait_tcp "$check_arg"
        require_active "$unit" ;;
      http-ready)
        wait_http "http://$check_arg/ready"
        require_active "$unit" ;;
      http-health)
        wait_http "http://$check_arg/health"
        require_active "$unit" ;;
      front)
        wait_http "http://$PUBLIC_BIND_ADDR/node/network" "$vault_hex"
        wait_http "http://$PUBLIC_BIND_ADDR/play/node/network" "$vault_hex"
        if [[ -n "$target_web" ]]; then
          curl -fsS --max-time 8 "http://$PUBLIC_BIND_ADDR/" | cmp -s - "$DEPLOY_DIR/web/$target_web/index.html" \
            || die "public front at http://$PUBLIC_BIND_ADDR/ is not serving web/$target_web/index.html"
        fi
        require_active "$unit" ;;
      active)
        sleep 1
        require_active "$unit" ;;
      maker)
        # Maker exits 0 on a network without Flow orders; only fail if it entered failed state.
        sleep 1
        [[ "$(systemctl --user show -p ActiveState --value "$unit")" != failed ]] || die "$unit failed after restart" ;;
    esac
    if [[ "$check_kind" != maker ]] || systemctl --user is-active --quiet "$unit"; then
      unit_is_on "$unit" "$target_bin" || die "$unit is not running $target_bin after restart"
    fi
  }

  local r1_addr r2_addr
  r1_addr="$(read_manifest_field "$live_net/network.toml" "relays.first.addr" "")"
  r2_addr="$(read_manifest_field "$live_net/network.toml" "relays.second.addr" "")"

  # During emergency auto-rollback, restore front/page and side services first if they were already flipped.
  if [[ "$mode" == auto-rollback ]]; then
    roll_side_service solana2-watch.service active
    roll_side_service solana2-maker.service maker
    roll_side_service solana2-front.service front
    roll_side_service solana2-explorer.service http-health "$PUBLIC_EXPLORER_ADDR"
    roll_side_service solana2-faucet.service http-ready "$PUBLIC_FAUCET_ADDR"
    roll_side_service solana2-relay-first.service tcp "$r1_addr"
    roll_side_service solana2-relay-second.service tcp "$r2_addr"
  fi

  # Roll node hosts one after another.
  local host_label host_kind
  for line in "${host_lines[@]}"; do
    local parts=()
    read -r -a parts <<<"$line"
    host_label="${parts[0]}"
    host_kind="${parts[1]}"
    local host_units=() hu
    for hu in "${parts[@]:2}"; do
      is_managed "$hu" && host_units+=("$hu")
    done
    (( ${#host_units[@]} > 0 )) || continue

    # Check if every unit of this host already runs target_bin (e.g. resuming after a reboot/kill).
    # If already running target_bin, wait for /ready rather than interrupting an in-progress boot.
    local all_on=1
    for hu in "${host_units[@]}"; do
      if ! unit_is_on "$hu" "$target_bin"; then all_on=0; break; fi
    done
    if [[ "$all_on" == 1 ]]; then
      local n addr
      for hu in "${host_units[@]}"; do
        n="${hu#solana2@}"; n="${n%.service}"
        addr="$(read_manifest_field "$live_net/$n.toml" bind_addr "")"
        wait_http "http://$addr/ready" ready
      done
      note "== $mode: $host_label already runs target binary and is ready; skipping"
      continue
    fi

    # Before rolling back a host onto the old binary, refuse if the old binary cannot read its WAL.
    if [[ "$mode" != forward ]]; then
      if ! upgrade_check_old_reads_wals "$live_net" "$target_bin" "${host_units[@]}"; then
        die "refusing to roll back $host_label: $target_bin cannot read WAL written by $other_bin"
      fi
    fi

    note "== $mode: $host_label (${host_units[*]})"

    # Snapshot pre-restart log offsets and l1_seq.
    local s_before offsets_json votes_json
    s_before="$(upgrade_l1_seq_now "$live_net")"
    s_before="${s_before:-0}"
    offsets_json="$(python3 -I - "$live_net" "${host_units[@]}" <<'PY'
import json, os, sys
live = sys.argv[1]
out = {}
for u in sys.argv[2:]:
    n = u[len("solana2@"):] if u.startswith("solana2@") else u
    n = n[:-8] if n.endswith(".service") else n
    p = os.path.join(live, "logs", f"{n}.log")
    out[n] = os.path.getsize(p) if os.path.isfile(p) else 0
print(json.dumps(out))
PY
)"

    for hu in "${host_units[@]}"; do
      pin_unit_binary "$hu" "$target_bin"
    done
    systemctl --user daemon-reload
    systemctl --user restart "${host_units[@]}"

    # Wait for every unit of this host to be active, on target_bin, matching build label (if any), and /ready.
    local n addr s_after="$s_before"
    for hu in "${host_units[@]}"; do
      n="${hu#solana2@}"; n="${n%.service}"
      addr="$(read_manifest_field "$live_net/$n.toml" bind_addr "")"
      wait_http "http://$addr/ready" ready
      require_active "$hu"
      unit_is_on "$hu" "$target_bin" || die "$hu is not running $target_bin after restart"
      if [[ -n "$target_build" ]]; then
        local status_json
        status_json="$(curl -fsS --max-time 8 "http://$addr/status")"
        python3 -I -c '
import json, sys
ok = json.loads(sys.argv[1]).get("ok") or {}
got, want, name = ok.get("build", ""), sys.argv[2], sys.argv[3]
if got != want:
    sys.exit(f"{name} reported build {got!r}, expected {want!r}")
' "$status_json" "$target_build" "$n"
      fi
    done

    if [[ "$require_batches" == 1 ]]; then
      # Record baseline l1_seq and committee vote counters right after becoming ready.
      local s_ready
      s_ready="$(upgrade_l1_seq_now "$live_net")"
      if [[ -n "$s_ready" ]] && (( s_ready > s_after )); then s_after="$s_ready"; fi
      votes_json="$(python3 -I - "$live_net" "${host_units[@]}" <<'PY'
import json, os, sys, tomllib, urllib.request
live = sys.argv[1]
out = {}
for u in sys.argv[2:]:
    n = u[len("solana2@"):] if u.startswith("solana2@") else u
    n = n[:-8] if n.endswith(".service") else n
    if not n.startswith("committee-"): continue
    try:
        addr = tomllib.loads(open(os.path.join(live, f"{n}.toml"), encoding="utf-8").read())["bind_addr"]
        with urllib.request.urlopen(f"http://{addr}/status", timeout=5) as r:
            ok = json.load(r).get("ok") or {}
        out[n] = {"votes": ok.get("votes"), "headers_signed": ok.get("headers_signed")}
    except Exception:
        pass
print(json.dumps(out))
PY
)"
      upgrade_wait_batch_through_host "$live_net" "$host_label" "$host_kind" "$target_bin" "$s_after" "$votes_json" "$offsets_json" "${host_units[@]}"

      # Verify records written by the new binary remain readable to the old binary (when reversible).
      if [[ "$mode" == forward && "$check_other_wal" == 1 ]]; then
        if ! upgrade_check_old_reads_wals "$live_net" "$other_bin" "${host_units[@]}"; then
          echo 1 > "$upgrade_dir/no_way_back"
          die "after settling a batch on $host_label, $other_bin cannot read the WAL written by $target_bin — stopping without rolling back this host"
        fi
      fi

      # After the first upgraded host in forward mode, send a canary visitor through the public front.
      if [[ "$mode" == forward && "$canary_done" == 0 ]]; then
        canary_done=1
        upgrade_run_visitor "$live_net" "$target_bin" "canary-$host_label"
      fi
    fi
  done

  # Roll side services after backend hosts (forward and planned rolling back).
  if [[ "$mode" != auto-rollback ]]; then
    roll_side_service solana2-relay-second.service tcp "$r2_addr"
    roll_side_service solana2-relay-first.service tcp "$r1_addr"
    roll_side_service solana2-faucet.service http-ready "$PUBLIC_FAUCET_ADDR"
    roll_side_service solana2-explorer.service http-health "$PUBLIC_EXPLORER_ADDR"
    roll_side_service solana2-front.service front
    roll_side_service solana2-maker.service maker
    roll_side_service solana2-watch.service active
  fi
  if [[ -f "$UNITS/solana2-refill.service" ]]; then
    pin_unit_binary solana2-refill.service "$target_bin"
    systemctl --user daemon-reload
  fi

  # Final public-front visitor gate (on forward, planned back, and post-auto-rollback verification).
  upgrade_run_visitor "$live_net" "$target_bin" "$mode-final"
}

cmd_upgrade() {
  # Standing operator.env often sets BUNDLE/SSQ_REV/SSQ_WEB_TAG for the already-running release.
  # Never treat standing operator.env's BUNDLE as a new release bundle unless passed via --bundle or outer env.
  if [[ "$CLI_BUNDLE_SET" == 0 && -z "$ENV_BUNDLE_PRE" ]]; then
    BUNDLE_DIR=""
  fi
  # When --bundle is given without --rev (and outer SSQ_REV was unset), derive REV from the new bundle's operator.env or SOURCE.
  if [[ "$CLI_BUNDLE_SET" == 1 && "$CLI_REV_SET" == 0 && -z "$ENV_REV_PRE" && -d "$BUNDLE_DIR" ]]; then
    local derived_rev=""
    derived_rev="$(python3 -I - "$BUNDLE_DIR" <<'PY'
import pathlib, re, sys
b = pathlib.Path(sys.argv[1])
op = b / "operator.env"
if op.is_file():
    m = re.search(r'^\s*SSQ_REV=([^\s#"\']+)', op.read_text(encoding="utf-8"), re.M)
    if m:
        print(m.group(1).strip())
        sys.exit(0)
src = b / "SOURCE"
if src.is_file():
    m = re.search(r'^\s*commit\s+([0-9a-fA-F]{9,40})\b', src.read_text(encoding="utf-8"), re.M)
    if m:
        print(m.group(1)[:9])
        sys.exit(0)
PY
)"
    if [[ -n "$derived_rev" ]]; then
      check_tag "$derived_rev"
      REV="$derived_rev"
      BIN_TAG="$derived_rev"
      if [[ "$CLI_BIN_SET" == 0 ]]; then
        BIN="$DEPLOY_DIR/bin/$BIN_TAG/solana-squared"
      fi
    fi
  fi

  local live_net="" upgrade_dir="$DEPLOY_DIR/upgrade-$REV.was"
  if [[ "$EXECUTE" == 1 && "$CONFIRM_PUBLIC_CUTOVER" != 1 ]]; then
    die "refusing public rollout 'upgrade' without BOTH --execute-stage AND --confirm-public-cutover"
  fi

  # In --dry-run without a standing live network yet (e.g., CLI dry-run validation on an empty directory), print the plan and exit cleanly.
  if [[ "$EXECUTE" == 0 && ! -s "$DEPLOY_DIR/net-fi/network.toml" ]]; then
    local web_plan="${WEB_TAG:-$REV}"
    [[ "$UPGRADE_NO_WEB" == 1 ]] && web_plan="(unchanged)"
    note "DRY-RUN rolling upgrade plan (pass --execute-stage --confirm-public-cutover to execute):"
    note "  standing network: $DEPLOY_DIR/net-fi (not present yet)"
    note "  target release:   bin tag $BIN_TAG, web $web_plan"
    note "  1. Check bundle SHA256SUMS, vault programs, step book, rooms, manifest, and disk record readability:"
    printf '[dry-run] %s\n' "$(quote_cmd "$BIN" manifest --manifest "$DEPLOY_DIR/net-fi/network.toml" --out "$DEPLOY_DIR/upgrade-$REV.was/manifest.toml")"
    printf '[dry-run] %s\n' "$(quote_cmd "$BIN" check --config "$DEPLOY_DIR/net-fi/sequencer.toml")"
    printf '[dry-run] %s\n' "$(quote_cmd "$BIN" check --config "$DEPLOY_DIR/net-fi/prover-0.toml")"
    printf '[dry-run] %s\n' "$(quote_cmd "$BIN" wal --dir "$DEPLOY_DIR/net-fi/wal/sequencer")"
    note "  2. Pin every active solana2* unit's own binary in \$UNITS/<unit>.d/release.conf before restarting any unit"
    note "  3. Roll one host after another (smallest-stake producer host first, ending at host-0, then provers, watchtower, light-client, relays, faucet, explorer, front+page, maker, watch)"
    note "  4. Move to the next host only after /ready, running binary check, a settled batch through the host, and WAL readability by the old binary"
    note "  5. Verify with a public-front visitor and automatically roll back to the old binary on failure:"
    printf '[dry-run] %s\n' "$(quote_cmd "$BIN" journey --dir "$DEPLOY_DIR/net-fi/visitors/upgrade-$REV" --manifest "http://$PUBLIC_BIND_ADDR/node" --payer-key "$DEPLOY_DIR/net-fi/keys/payer.key" --no-private-orders --patience-s "$READY_SECONDS")"
    return 0
  fi

  [[ -L "$DEPLOY_DIR/net-fi" && -s "$DEPLOY_DIR/net-fi/network.toml" && -r "$DEPLOY_DIR/net-fi/node.env" ]] \
    || die "no standing network at $DEPLOY_DIR/net-fi"
  live_net="$(realpath_py "$DEPLOY_DIR/net-fi")"
  upgrade_load_live_front "$live_net"

  # Check for another in-progress upgrade.
  local other other_rev other_st
  for other in "$DEPLOY_DIR"/upgrade-*.was; do
    [[ -d "$other" && -f "$other/status" ]] || continue
    other_rev="$(basename "$other")"
    other_rev="${other_rev#upgrade-}"; other_rev="${other_rev%.was}"
    other_st="$(cat "$other/status")"
    if [[ "$other_rev" != "$REV" && ( "$other_st" == in-progress || "$other_st" == rolling-back ) ]]; then
      die "another upgrade ($other_rev) is $other_st: finish with --rev $other_rev upgrade or --rev $other_rev back"
    fi
  done

  local resuming=0 from_bin_tag="" from_bin="" from_web_tag="" to_bin_tag="$BIN_TAG" to_bin="$BIN" to_web_tag="" cand_bin=""
  if [[ -f "$upgrade_dir/status" ]]; then
    case "$(cat "$upgrade_dir/status")" in
      in-progress)
        resuming=1
        from_bin_tag="$(cat "$upgrade_dir/from_bin_tag")"
        from_bin="$(cat "$upgrade_dir/from_bin")"
        from_web_tag="$(cat "$upgrade_dir/from_web_tag")"
        to_bin_tag="$(cat "$upgrade_dir/to_bin_tag")"
        to_bin="$(cat "$upgrade_dir/to_bin")"
        to_web_tag="$(cat "$upgrade_dir/to_web_tag")"
        [[ "$(cat "$upgrade_dir/net_dir")" == "$live_net" ]] || die "standing net-fi ($live_net) changed since upgrade $REV began"
        cand_bin="$to_bin"
        note "resuming interrupted upgrade to $REV (from $from_bin_tag to $to_bin_tag)"
        ;;
      rolling-back)
        die "upgrade to $REV is rolling back: finish it with --rev $REV back"
        ;;
      done)
        if [[ -L "$DEPLOY_DIR/bin/current" && "$(readlink "$DEPLOY_DIR/bin/current")" == "$(cat "$upgrade_dir/to_bin_tag")" ]]; then
          note "standing network is already upgraded to $REV"
          return 0
        fi
        ;;
      rolled-back)
        if [[ "$EXECUTE" == 1 ]]; then
          mv -T -- "$upgrade_dir" "$upgrade_dir.rolled-back.$(date -u +%Y%m%dT%H%M%SZ)"
        fi
        ;;
    esac
  fi

  if [[ "$resuming" == 0 ]]; then
    [[ -L "$DEPLOY_DIR/bin/current" ]] || die "expected a symlink at $DEPLOY_DIR/bin/current"
    from_bin_tag="$(readlink "$DEPLOY_DIR/bin/current")"
    from_bin="$(realpath_py "$DEPLOY_DIR/bin/current/solana-squared")"
    [[ -x "$from_bin" ]] || die "standing binary is not executable: $from_bin"
    [[ "$to_bin_tag" != "$from_bin_tag" ]] \
      || die "refusing upgrade: target --rev ($to_bin_tag) matches standing bin/current ($from_bin_tag); pass a new --rev so the standing binary stays intact for rollback"
    if [[ -L "$DEPLOY_DIR/web/current" ]]; then
      from_web_tag="$(readlink "$DEPLOY_DIR/web/current")"
    fi
    if [[ "$UPGRADE_NO_WEB" == 1 ]]; then
      to_web_tag=""
    elif [[ "$CLI_WEB_SET" == 1 ]]; then
      to_web_tag="$WEB_TAG"
    elif [[ -n "$BUNDLE_DIR" && -s "$BUNDLE_DIR/web/index.html" ]]; then
      to_web_tag="$REV"
    elif [[ -s "$DEPLOY_DIR/web/$REV/index.html" ]]; then
      to_web_tag="$REV"
    else
      to_web_tag=""
    fi
    if [[ -n "$to_web_tag" && "$to_web_tag" == "$from_web_tag" && -n "$BUNDLE_DIR" && -s "$BUNDLE_DIR/web/index.html" ]]; then
      cmp -s "$BUNDLE_DIR/web/index.html" "$DEPLOY_DIR/web/$from_web_tag/index.html" \
        || die "refusing upgrade: target --web ($to_web_tag) matches standing web/current ($from_web_tag) while bundle web differs; pass a new --web or --rev"
    fi
    if [[ "$CLI_BIN_SET" == 1 ]]; then
      [[ -x "$to_bin" ]] || die "no executable new binary at --bin $to_bin"
      cand_bin="$to_bin"
    elif [[ -n "$BUNDLE_DIR" && -x "$BUNDLE_DIR/bin/solana-squared" ]]; then
      cand_bin="$BUNDLE_DIR/bin/solana-squared"
    elif [[ -x "$to_bin" ]]; then
      cand_bin="$to_bin"
    else
      die "no executable new binary at $to_bin and no \$BUNDLE_DIR/bin/solana-squared"
    fi
  fi

  # Pre-flight compatibility checks (run in BOTH --dry-run and --execute-stage before mutating anything!).
  local tmp
  tmp="$(mktemp -d "$DEPLOY_DIR/.upgrade-check.XXXXXXXX")"
  trap 'rm -rf -- "$tmp"' EXIT
  upgrade_check_compat "$live_net" "$from_bin" "$cand_bin" "$tmp"
  rm -rf -- "$tmp"
  trap - EXIT

  if [[ "$EXECUTE" == 0 ]]; then
    note "DRY-RUN compatibility checks PASSED for upgrading $live_net from $from_bin_tag to $to_bin_tag (web: ${to_web_tag:-unchanged})"
    note "planned host order:"
    discover_upgrade_hosts "$live_net" | sed 's/^/  - /'
    if [[ -n "$UPGRADE_NO_WAY_BACK_REASON" ]]; then
      note "NO WAY BACK: $UPGRADE_NO_WAY_BACK_REASON"
    else
      note "disk records remain readable to $from_bin (way back available via \`back\`)"
    fi
    return 0
  fi

  upgrade_lock
  # Before starting a fresh rolling upgrade, require every configured node unit to be active so stopping one host cannot drop quorum.
  if [[ "$resuming" == 0 ]]; then
    local pre_nodes=() pn
    local saved_nd="$NET_DIR"
    NET_DIR="$live_net"
    node_list
    pre_nodes=("${node_names[@]}")
    NET_DIR="$saved_nd"
    for pn in "${pre_nodes[@]}"; do
      systemctl --user is-active --quiet "solana2@$pn.service" \
        || die "refusing to start rolling upgrade: solana2@$pn.service is not active (restore full quorum first)"
    done
  fi
  upgrade_install_release "$to_bin_tag" "$to_web_tag" "$cand_bin"
  to_bin="$DEPLOY_DIR/bin/$to_bin_tag/solana-squared"

  if [[ "$resuming" == 0 ]]; then
    mkdir -m 700 -p "$upgrade_dir"
    printf '%s\n' "$from_bin_tag" > "$upgrade_dir/from_bin_tag"
    printf '%s\n' "$from_bin" > "$upgrade_dir/from_bin"
    printf '%s\n' "$from_web_tag" > "$upgrade_dir/from_web_tag"
    printf '%s\n' "$to_bin_tag" > "$upgrade_dir/to_bin_tag"
    printf '%s\n' "$to_bin" > "$upgrade_dir/to_bin"
    printf '%s\n' "$to_web_tag" > "$upgrade_dir/to_web_tag"
    printf '%s\n' "$live_net" > "$upgrade_dir/net_dir"
    printf '%s\n' "$([[ -n "$UPGRADE_NO_WAY_BACK_REASON" ]] && echo 1 || echo 0)" > "$upgrade_dir/no_way_back"
    active_units > "$upgrade_dir/units"
    [[ -s "$upgrade_dir/units" ]] || die "no active solana2* units found"
    printf 'in-progress\n' > "$upgrade_dir/status"
  fi

  # Pin EVERY managed unit that does not yet have a release.conf to from_bin BEFORE restarting any unit.
  # Thus bin/current stays on from_bin_tag and a crash or reboot mid-rollout always starts each unit on its intended binary.
  local u
  while IFS= read -r u; do
    [[ -n "$u" ]] || continue
    u="$(unit_name_norm "$u")"
    [[ "$u" == *.service ]] || continue
    if [[ -z "$(unit_pinned_bin "$u")" ]]; then
      pin_unit_binary "$u" "$from_bin"
    fi
  done < "$upgrade_dir/units"
  for u in solana2-watch-died.service solana2-refill.service; do
    if [[ -f "$UNITS/$u" && -z "$(unit_pinned_bin "$u")" ]]; then
      pin_unit_binary "$u" "$from_bin"
    fi
  done
  systemctl --user daemon-reload

  local check_wal=1 rc=0
  [[ "$(cat "$upgrade_dir/no_way_back")" == 1 ]] && check_wal=0

  # Run the rolling upgrade in a subshell with `set -e` active (never left of `||`, which disables errexit in bash).
  set +e
  ( set -euo pipefail; upgrade_roll_units "$live_net" "$to_bin" "$to_web_tag" "$from_bin" "$check_wal" 1 forward "$upgrade_dir" )
  rc=$?
  set -e
  if [[ "$rc" != 0 ]]; then
    note "upgrade to $REV failed (rc=$rc)"
    if [[ "$(cat "$upgrade_dir/no_way_back" 2>/dev/null || echo 0)" == 1 ]]; then
      note "NO WAY BACK: leaving services as they stand; inspect $upgrade_dir and logs"
      exit "$rc"
    fi
    note "stopping rollout and rolling upgraded units back to $from_bin_tag ($from_bin)"
    printf 'rolling-back\n' > "$upgrade_dir/status"
    local rb_rc=0
    set +e
    ( set -euo pipefail; upgrade_roll_units "$live_net" "$from_bin" "$from_web_tag" "$to_bin" 0 0 auto-rollback "$upgrade_dir" )
    rb_rc=$?
    set -e
    if [[ "$rb_rc" == 0 ]]; then
      replace_link "$from_bin_tag" "$DEPLOY_DIR/bin/current"
      [[ -L "$DEPLOY_DIR/bin/door" ]] && replace_link current "$DEPLOY_DIR/bin/door"
      [[ -n "$from_web_tag" ]] && replace_link "$from_web_tag" "$DEPLOY_DIR/web/current"
      clear_release_dropins
      systemctl --user daemon-reload
      printf 'rolled-back\n' > "$upgrade_dir/status"
      note "automatic rollback to $from_bin_tag succeeded; standing network verified"
    else
      note "WARNING: automatic rollback failed (rc=$rb_rc); run --rev $REV back after inspecting logs"
    fi
    exit "$rc"
  fi

  # Every host, side service and final public visitor succeeded: flip bin/current and remove temporary per-unit drop-ins.
  replace_link "$to_bin_tag" "$DEPLOY_DIR/bin/current"
  [[ -L "$DEPLOY_DIR/bin/door" ]] && replace_link current "$DEPLOY_DIR/bin/door"
  clear_release_dropins
  systemctl --user daemon-reload
  if [[ -n "$BUNDLE_DIR" && -f "$BUNDLE_DIR/disk-format" ]]; then
    cp -- "$BUNDLE_DIR/disk-format" "$live_net/.disk-format"
  fi
  printf 'done\n' > "$upgrade_dir/status"
  note "upgrade to $REV complete (bin/current -> $to_bin_tag, web/current -> ${to_web_tag:-unchanged}; way back: \`--rev $REV back\`)"
  note "$live_net/node.env keeps its artifact and program paths from before the upgrade (verified identical): keep that directory on disk"
}

cmd_upgrade_back() {
  local upgrade_dir="$1"
  local live_net from_bin_tag from_bin from_web_tag to_bin_tag to_bin to_web_tag nwb
  from_bin_tag="$(cat "$upgrade_dir/from_bin_tag")"
  from_bin="$(cat "$upgrade_dir/from_bin")"
  from_web_tag="$(cat "$upgrade_dir/from_web_tag")"
  to_bin_tag="$(cat "$upgrade_dir/to_bin_tag")"
  to_bin="$(cat "$upgrade_dir/to_bin")"
  to_web_tag="$(cat "$upgrade_dir/to_web_tag")"
  live_net="$(cat "$upgrade_dir/net_dir")"
  nwb="$(cat "$upgrade_dir/no_way_back" 2>/dev/null || echo 0)"

  if [[ "$nwb" == 1 ]]; then
    die "NO WAY BACK: upgrade $REV was marked irreversible (or wrote records unreadable to $from_bin)"
  fi
  [[ -x "$from_bin" ]] || die "previous binary is gone: $from_bin"
  [[ -z "$from_web_tag" || -s "$DEPLOY_DIR/web/$from_web_tag/index.html" ]] || die "previous web release is gone: $DEPLOY_DIR/web/$from_web_tag"

  upgrade_load_live_front "$live_net"

  # Check every existing WAL is still readable by the old binary before touching any unit.
  local node_names=() n wal_dir
  local saved_net_dir="$NET_DIR" saved_exec="$EXECUTE"
  NET_DIR="$live_net" EXECUTE=1
  node_list
  NET_DIR="$saved_net_dir" EXECUTE="$saved_exec"
  for n in "${node_names[@]}"; do
    wal_dir="$(python3 -I -c 'import sys, tomllib; print(tomllib.loads(open(sys.argv[1], encoding="utf-8").read()).get("wal_dir", ""))' "$live_net/$n.toml")"
    [[ -n "$wal_dir" && -f "$wal_dir/node.wal" ]] || continue
    "$from_bin" wal --dir "$wal_dir" > /dev/null 2>&1 || die "NO WAY BACK: $from_bin cannot read $wal_dir/node.wal written since the upgrade"
  done

  if [[ "$EXECUTE" == 0 ]]; then
    note "DRY-RUN rolling rollback of upgrade $REV: back from $to_bin_tag to $from_bin_tag (web: ${from_web_tag:-unchanged}) one host after another; all WALs verified readable by $from_bin"
    discover_upgrade_hosts "$live_net" | sed 's/^/  - /'
    return 0
  fi
  [[ "$CONFIRM_PUBLIC_CUTOVER" == 1 ]] || die "back requires --confirm-public-cutover"

  upgrade_lock
  # Pin every unpinned managed unit to to_bin before rolling back so crashes/reboots mid-rollback never cross versions.
  local u
  while IFS= read -r u; do
    [[ -n "$u" ]] || continue
    u="$(unit_name_norm "$u")"
    [[ "$u" == *.service ]] || continue
    if [[ -z "$(unit_pinned_bin "$u")" ]]; then
      pin_unit_binary "$u" "$to_bin"
    fi
  done < "$upgrade_dir/units"
  for u in solana2-watch-died.service solana2-refill.service; do
    if [[ -f "$UNITS/$u" && -z "$(unit_pinned_bin "$u")" ]]; then
      pin_unit_binary "$u" "$to_bin"
    fi
  done
  systemctl --user daemon-reload
  printf 'rolling-back\n' > "$upgrade_dir/status"

  upgrade_roll_units "$live_net" "$from_bin" "$from_web_tag" "$to_bin" 0 1 back "$upgrade_dir"

  replace_link "$from_bin_tag" "$DEPLOY_DIR/bin/current"
  [[ -L "$DEPLOY_DIR/bin/door" ]] && replace_link current "$DEPLOY_DIR/bin/door"
  [[ -n "$from_web_tag" ]] && replace_link "$from_web_tag" "$DEPLOY_DIR/web/current"
  clear_release_dropins
  systemctl --user daemon-reload
  printf 'rolled-back\n' > "$upgrade_dir/status"
  note "rolling rollback of $REV complete (bin/current -> $from_bin_tag, web/current -> ${from_web_tag:-unchanged})"
}

# The binary and the page of the release, from where it was unpacked to where the units name them.
install_release() {
  local web="${WEB_TAG:-$REV}" bin_dir="$DEPLOY_DIR/bin/$BIN_TAG" tmp
  if [[ "$EXECUTE" == 0 ]]; then note "would take $bin_dir and $DEPLOY_DIR/web/$web from ${BUNDLE_DIR:-<SSQ_BUNDLE>}, where they are not there"; return; fi
  if [[ ! -x "$BIN" || ! -s "$DEPLOY_DIR/web/$web/index.html" ]]; then
    [[ -d "$BUNDLE_DIR" ]] || die "no $BIN or no page $DEPLOY_DIR/web/$web, and SSQ_BUNDLE names no unpacked release to take them from"
    (cd "$BUNDLE_DIR" && sha256sum -c --quiet SHA256SUMS) || die "$BUNDLE_DIR is not whole"
  fi
  if [[ ! -x "$BIN" ]]; then
    [[ "$BIN" == "$bin_dir/solana-squared" ]] || die "no program at $BIN"
    mkdir -p "$bin_dir"
    cp -- "$BUNDLE_DIR/bin/solana-squared" "$bin_dir/solana-squared.new"
    mv -T -- "$bin_dir/solana-squared.new" "$bin_dir/solana-squared"
  fi
  if [[ ! -s "$DEPLOY_DIR/web/$web/index.html" ]]; then
    mkdir -p "$DEPLOY_DIR/web"
    tmp="$DEPLOY_DIR/web/.$web.new"
    rm -rf -- "$tmp"
    cp -r -- "$BUNDLE_DIR/web" "$tmp"
    mv -T -- "$tmp" "$DEPLOY_DIR/web/$web"
  fi
}

sol() { python3 -I -c 'import sys; print(f"{int(sys.argv[1]) / 1e9:.5f}")' "$1"; }

# KEY_FILE|ADDRESS: its lamports on the network's Solana.
lamports_of() (
  tmp="$(mktemp -d "$DEPLOY_DIR/.look.XXXXXXXX")"
  trap 'rm -rf -- "$tmp"' EXIT
  cfg="$(write_solana_cli_cfg "$tmp")"
  at="$1"
  if [[ -f "$at" ]]; then at="$("$SOLANA_CMD" address -k "$at")"; fi
  "$SOLANA_CMD" -C "$cfg" balance --lamports "$at" | awk '{print $1}'
)

alone_here() {
  mkdir -p "$DEPLOY_DIR"
  exec 9> "$DEPLOY_DIR/.stage-$REV.lock"
  flock -n 9 || die "another deploy or teardown of $REV runs"
}

# NAME COMMAND...: a step of `deploy`, by name and time, so that whoever reads the log sees where it was broken off.
step() {
  local name="$1" began=$SECONDS
  shift
  note "== $name"
  # The step's own children do not hold the lock when this ends.
  "$@" 9>&-
  note "== $name: done in $((SECONDS - began)) s"
}

cmd_deploy() {
  local for_bootstrap=(${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"})
  EXTRA_ARGS=()
  WEB_TAG="${WEB_TAG:-$REV}"
  validate_topology
  if [[ "$EXECUTE" == 1 ]]; then
    alone_here
    # What the end needs is asked for at the beginning, and not when the network has been paid for.
    check_gate_tools
    [[ -r "$FUNDER_KEY" ]] || die "no funder key at $FUNDER_KEY"
    check_program_authority
  fi
  step release install_release
  if [[ "$EXECUTE" == 1 && -e "$NET_DIR" && ! ( -s "$NET_DIR/node.env" && -s "$NET_DIR/front.toml" ) ]]; then
    # Its keys were broken off while they were made. Nobody has paid them anything: `program` and `bootstrap` ask for node.env.
    note "$NET_DIR is half a network, which nothing was paid to: set aside"
    mv -T -- "$NET_DIR" "$NET_DIR.unfinished.$(date -u +%Y%m%dT%H%M%SZ)"
  fi
  if [[ "$EXECUTE" == 1 && -e "$NET_DIR" ]]; then note "== network: $NET_DIR is there"; else step network cmd_network; fi
  if [[ "$EXECUTE" == 1 && ! -e "$DONE/funder-had" ]]; then
    mkdir -p "$DONE"
    lamports_of "$FUNDER_KEY" > "$DONE/funder-had.new"
    mv -- "$DONE/funder-had.new" "$DONE/funder-had"
  fi
  if was_done bootstrap; then
    note "== program, bootstrap: done before"
  else
    EXTRA_ARGS=(${for_bootstrap[@]+"${for_bootstrap[@]}"})
    step bill cmd_bill
    EXTRA_ARGS=()
    step program cmd_program
    EXTRA_ARGS=(${for_bootstrap[@]+"${for_bootstrap[@]}"})
    step bootstrap cmd_bootstrap
    EXTRA_ARGS=()
    if [[ "$EXECUTE" == 1 ]]; then
      echo $(($(cat "$DONE/funder-had") - $(lamports_of "$FUNDER_KEY"))) > "$DONE/funder-paid"
      note "the network took $(sol "$(cat "$DONE/funder-paid")") SOL of the funder's"
    fi
  fi
  step up cmd_up
  step stage cmd_stage
  # Before the maker stands: the journey's two orders are each other's, and a third would be summed with them.
  if was_done journey; then note "== journey: done before"; else step journey cmd_journey; fi
  step maker cmd_maker
  if [[ "$EXECUTE" == 1 ]] && cmp -s "$NET_DIR/.stage-id" "$NET_DIR/.playwright-ok"; then
    note "== playwright: this release passed before"
  else
    step maker-stands wait_for_maker
    step playwright cmd_playwright
  fi
  if was_done stranger; then
    note "== stranger: done before"
  else
    step maker-stands wait_for_maker
    step stranger cmd_stranger
  fi
  note "staged and through its gates: $NET_DIR at http://$STAGE_BIND_ADDR. The public site is as it was. \`swap\` changes it, and \`teardown\` takes this away"
}

# Whether the network's Solana is a validator of this machine, whose SOL is nobody's.
on_own_validator() { [[ "$L1_RPC_NODES" =~ ^http://127\.0\.0\.1:[0-9]+/?$ ]]; }

cmd_teardown() {
  (( ${#EXTRA_ARGS[@]} == 0 )) || die "teardown takes --sweep-to and --erase alone"
  local kept="$DEPLOY_DIR/ended-$REV"
  if [[ "$EXECUTE" == 1 ]]; then
    alone_here
    # `net-fi` was looked at above. A swap that was taken back leaves these files to `teardown`; one that stands is the public site.
    [[ ! -f "$BACKUP/ready" ]] || die "$BACKUP is the way back from a swap of this release: \`back\` first"
  fi
  if [[ "$EXECUTE" == 0 || -s "$NET_DIR/network.toml" ]]; then
    step unstage cmd_unstage
    step down cmd_down
    if [[ -r "$NET_DIR/node.env" ]]; then load_node_env; fi
    if [[ "$EXECUTE" == 0 || -r "$NET_DIR/node.env" ]]; then step sweep sweep_keys; fi
  elif [[ -e "$NET_DIR" ]]; then
    note "$NET_DIR has no manifest, so nothing of it ever ran"
  fi
  if [[ "$ERASE" == 0 ]]; then note "stopped. The files stay: $NET_DIR"; return; fi
  if [[ "$EXECUTE" == 0 ]]; then note "would remove bin/$BIN_TAG, web/${WEB_TAG:-$REV} and net-$REV under $DEPLOY_DIR, and keep the keys of a network on a public cluster in $kept"; return; fi
  if [[ -d "$NET_DIR" ]] && ! on_own_validator && [[ ! -e "$kept" ]]; then
    # A vault that still holds something is wound out by these keys, and rent of programs and circuits comes back to them.
    rm -rf -- "$kept.new"
    mkdir -m 700 "$kept.new"
    cp -rp -- "$NET_DIR/keys" "$NET_DIR/network.toml" "$NET_DIR/node.env" "$kept.new/"
    if [[ -d "$NET_DIR/buffers" ]]; then cp -rp -- "$NET_DIR/buffers" "$kept.new/"; fi
    mv -T -- "$kept.new" "$kept"
    note "the keys and the manifest are kept in $kept"
  fi
  local path
  for path in "$DEPLOY_DIR/bin/$BIN_TAG" "$DEPLOY_DIR/web/${WEB_TAG:-$REV}" "$NET_DIR"; do
    if [[ -L "$path" ]] || { [[ "$path" != "$NET_DIR" ]] && release_link_names "$path"; }; then note "$path is in use by the public site: left"; continue; fi
    rm -rf -- "$path"
  done
  # What `deploy` set aside. Where `program` was in one after all, a buffer's key is there, and its programs' keys are worth their rent.
  for path in "$NET_DIR".unfinished.*; do
    if [[ -d "$path/buffers" ]]; then note "$path has keys of programs: left"; elif [[ -d "$path" ]]; then rm -rf -- "$path"; fi
  done
  rm -f -- "$DEPLOY_DIR/node-$REV.env" "$RUNTIME_UNITS/ssqnew-watch-died.service"
  systemctl --user daemon-reload
  note "gone: the staged units and the files of $REV"
}

# PATH: whether one of the public site's links leads there.
release_link_names() {
  local link
  for link in bin/current bin/door web/current; do
    if [[ -e "$DEPLOY_DIR/$link" && "$DEPLOY_DIR/$link" -ef "$1" ]]; then return 0; fi
  done
  return 1
}

# What there is, is said in any case. It is sent where somebody named an address, and then `sweep` itself refuses while the vault owes anybody or a node answers.
sweep_keys() {
  local to="${SWEEP_TO:-}" args had
  if [[ -z "$to" ]]; then
    if [[ "$EXECUTE" == 0 ]]; then note "would say what the keys of $NET_DIR have; --sweep-to ADDRESS sends it there"; return; fi
    to="$("$SOLANA_CMD" address -k "$FUNDER_KEY")"
  fi
  args=("$BIN" sweep --dir "$NET_DIR" --to "$to")
  if [[ -n "$SWEEP_TO" ]]; then args+=(--execute); fi
  if [[ -n "$SWEEP_TO" && "$GIVE_UP_VAULT" == 1 ]]; then args+=(--although-the-vault-owes); fi
  if [[ "$EXECUTE" == 0 ]]; then
    printf '[dry-run] (set -a; source %s/node.env; set +a; %s)\n' "$NET_DIR" "$(quote_cmd "${args[@]}")"
    if [[ -n "$SWEEP_TO" ]]; then note "would close the network's own programs then, and say what of the SOL that it took is back with $SWEEP_TO"; fi
    return
  fi
  if [[ -z "$SWEEP_TO" ]]; then
    "${args[@]}" || note "what the keys have could not be read"
    return
  fi
  if [[ ! -e "$DONE/swept-from" ]]; then
    mkdir -p "$DONE"
    lamports_of "$SWEEP_TO" > "$DONE/swept-from.new"
    mv -- "$DONE/swept-from.new" "$DONE/swept-from"
  fi
  "${args[@]}" || die "not all of it was sent: no program was closed and nothing erased. Where the vault owes the pool's own SOL alone, --give-up-vault goes on"
  close_programs
  had="$(($(lamports_of "$SWEEP_TO") - $(cat "$DONE/swept-from")))"
  if [[ -e "$DONE/funder-paid" ]]; then
    note "back with $SWEEP_TO: $(sol "$had") SOL, of $(sol "$(cat "$DONE/funder-paid")") that the network took. $(sol "$(($(cat "$DONE/funder-paid") - had))") are not: fees, what is in the vault, and the rent of accounts that nobody can close"
  else
    note "back with $SWEEP_TO: $(sol "$had") SOL"
  fi
}

# The programs that `program` deployed for this network, whose rent goes to whoever may replace them. One that another network goes by too is left: a vault that is not this one's stands under it, or
# something that somebody else sealed. A closed program is gone for good, and its address with it.
close_programs() (
  tmp="$(mktemp -d "$NET_DIR/.close.XXXXXXXX")"
  trap 'rm -rf -- "$tmp"' EXIT
  cfg="$(write_solana_cli_cfg "$tmp")"
  local whose key
  python3 -I - "$NET_DIR" "$cfg" > "$tmp/programs" <<'PY'
import base64, json, pathlib, re, sys, tomllib, urllib.request
net = pathlib.Path(sys.argv[1])
url = json.loads(re.search(r"^json_rpc_url: (.*)$", pathlib.Path(sys.argv[2]).read_text(), re.M).group(1))
m = tomllib.loads((net / "network.toml").read_text())
ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58(raw):
    n, out = int.from_bytes(raw, "big"), ""
    while n:
        n, r = divmod(n, 58)
        out = ALPHABET[r] + out
    return "1" * (len(raw) - len(raw.lstrip(b"\0"))) + out
def rpc(method, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    try:
        with urllib.request.urlopen(urllib.request.Request(url, body, {"content-type": "application/json"}), timeout=60) as r:
            return json.load(r)["result"]
    except Exception as e:
        sys.exit(f"Solana's RPC did not answer {method}: {type(e).__name__}")
ids = {"program": bytes.fromhex(m["program_id_hex"]), "trampoline": bytes.fromhex(m["trampoline_program_id_hex"])}
if m.get("genesis_pool"):
    ids["verifier"] = bytes.fromhex(m["genesis_pool"]["exit_verifier_hex"])
c = m.get("custody") or {}
for name, field in (("stake", "stake"), ("decider", "decider"), ("escape", "escape_verifier")):
    if c.get(field):
        ids[name] = bytes(c[field])
ours = b58(bytes.fromhex(m["vault_address_hex"]))
for name, key in ids.items():
    at = b58(key)
    if not (net / "keys" / (name + ".key")).exists():
        print("left", at, name, "another network's: its key is not here")
        continue
    under = rpc("getProgramAccounts", [at, {"encoding": "base64", "dataSlice": {"offset": 0, "length": 8}}])
    heads = [(a["pubkey"], base64.b64decode(a["account"]["data"][0])) for a in under]
    others = sum(1 for k, h in heads if k != ours and h in (b"SSQVAULT", b"WPRGVK01"))
    print("left" if others else "close", at, name, f"{others} accounts of others stand under it" if others else "")
PY
  while read -r what at name why; do
    if [[ "$what" == left ]]; then note "the program $name at $at stays: $why"; continue; fi
    if ! whose="$(authority_at "$cfg" "$at")"; then note "the program $name at $at is not there"; continue; fi
    key="$FUNDER_KEY"
    if [[ "$whose" != "$("$SOLANA_CMD" address -k "$key")" ]]; then
      key="$PROGRAM_AUTHORITY_KEY"
      if [[ -z "$key" || "$whose" != "$("$SOLANA_CMD" address -k "$key")" ]]; then
        note "the program $name at $at stays, and its rent with it: it is $whose's. Where that key is:"
        note "  solana -u ${L1_RPC_PUBLIC%/} -k <its file> program close $at --recipient $SWEEP_TO --bypass-warning"
        continue
      fi
    fi
    "$SOLANA_CMD" -C "$cfg" -k "$FUNDER_KEY" program close "$at" --authority "$key" --recipient "$SWEEP_TO" --bypass-warning 2>&1 | sed 's/api-key=[A-Za-z0-9-]*/api-key=<redacted>/g' \
      || die "the program $name at $at was not closed"
  done < "$tmp/programs"
  # An upload that broke off has a program's whole rent in its buffer.
  for buffer in "$NET_DIR"/buffers/*.json; do
    [[ -e "$buffer" ]] || continue
    at="$("$SOLANA_CMD" address -k "$buffer")"
    if "$SOLANA_CMD" -C "$cfg" account "$at" > /dev/null 2>&1; then
      "$SOLANA_CMD" -C "$cfg" -k "$FUNDER_KEY" program close "$at" --authority "$FUNDER_KEY" --recipient "$SWEEP_TO" 2>&1 | sed 's/api-key=[A-Za-z0-9-]*/api-key=<redacted>/g' || die "the buffer $at was not closed"
    fi
    rm -f -- "$buffer"
  done
)

cmd_status() {
  say_who_is_told
  if [[ "$EXECUTE" == 0 ]]; then note "would inspect ssqnew-* and http://$STAGE_BIND_ADDR/node/network"; return; fi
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
  plan) WEB_TAG="${WEB_TAG:-$REV}"; cmd_network; cmd_program; cmd_bootstrap; cmd_up; cmd_stage ;;
  deploy)     cmd_deploy ;;
  teardown)   cmd_teardown ;;
  program)    cmd_program ;;
  network)    cmd_network ;;
  bill)       cmd_bill ;;
  bootstrap)  cmd_bootstrap ;;
  up)         cmd_up ;;
  down)       cmd_down ;;
  stage)      cmd_stage ;;
  unstage)    cmd_unstage ;;
  seed)       cmd_seed ;;
  maker)      cmd_maker ;;
  refill)     cmd_refill ;;
  journey)    cmd_journey ;;
  playwright)    cmd_playwright ;;
  stranger)      cmd_stranger ;;
  sync-manifest) cmd_sync_manifest ;;
  swap)          cmd_swap ;;
  end-before)    cmd_end_before ;;
  upgrade)       cmd_upgrade ;;
  back)       cmd_back ;;
  status)     cmd_status ;;
  *)          die "unknown subcommand: $SUBCMD (try --help)" ;;
esac

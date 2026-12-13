#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Live Solana Devnet end-to-end smoke script for dreggference:
# 1. Initializes ProtocolConfig (DRGCONF5, 174 B) + 2-layer ModelManifest ModelRecord (206 B PDA).
# 2. Bonds operators in Token-2022 $DREGG (DRGOPBD4), completes single-seed Ed448 + ML-DSA-44
#    operator onboarding (DRGNDID1 PoP), and runs the 4-phase `preflight` gate across RPC/genesis,
#    dreggference-program + dreggference-col-dispute + dsig-solana-sbf, DRGCONF5, and operator keys.
# 3. Exercises dynamic UserVault (DRGUVLT1) + PayChannel (DRGPCHN1) 1-tx Merkle PayWord settlement
#    with cooperative channel close and immediate vault close (100% worker / 0% protocol cut in $DREGG).
# 4. Opens a post-quantum DRGTAB01 PayWord escrow in $DREGG, streams Everyday80 DRGBIN01 b*-only
#    confidential queries (Tier M mobile, DRGSKT04 --dsketch-cache, 0 B raw weights) paid in DTIK0001
#    ticks, verifies exact X*W recovery, and has the worker claim its voucher on chain.
# 5. Exercises a live 1-trit cheat on layer 1 of the multi-layer ModelManifest: the client's
#    pre-decrypt check rejects it with no secret read and no tick released.
# 6. Waits out both DRGTAB01 escrows' expiry windows, refunds unclaimed deposits and rent with
#    expire-tab, closes all temporary token accounts, and sweeps ephemeral SOL back to the deployer.
#
# Security:
#   - Pass DEPLOYER_KEYPAIR via environment variable (never hardcoded, never logged/copied/chmodded).
#   - Strictly refuses Solana Mainnet-Beta by both URL and getGenesisHash checks.

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORKSPACE_DIR="$(cd "${ROOT_DIR}/.." && pwd)"
TARGET_DIR="${CARGO_TARGET_DIR:-${WORKSPACE_DIR}/target}"
export PATH="${HOME}/.local/share/solana/install/active_release/bin:${PATH}"

RPC_URL="${RPC_URL:-https://api.devnet.solana.com}"
CORE_PROGRAM_ID="${CORE_PROGRAM_ID:-}"
COURT_PROGRAM_ID="${COURT_PROGRAM_ID:-}"
ZK_VERIFIER_PROGRAM_ID="${ZK_VERIFIER_PROGRAM_ID:-}"
DEPLOYER_KEYPAIR="${DEPLOYER_KEYPAIR:-}"
WORK_DIR=""
SKIP_BUILD=0
MODEL_ID="${MODEL_ID:-1}"

usage() {
    cat <<'EOF'
Usage: DEPLOYER_KEYPAIR=/path/to/deployer.json scripts/devnet_smoke.sh [OPTIONS]

Required env or flags:
  DEPLOYER_KEYPAIR / --deployer <FILE>           Funded Devnet deployer keypair (never printed or copied)
  CORE_PROGRAM_ID  / --core-program <ID>         Deployed dreggference-program Devnet Program ID
  COURT_PROGRAM_ID / --court-program <ID>        Deployed dreggference-col-dispute Devnet Program ID

Recommended env or flags:
  ZK_VERIFIER_PROGRAM_ID / --zk-verifier-program <ID>  Deployed dsig-solana-sbf Devnet Program ID

Options:
  --rpc-url <URL>     Solana JSON-RPC URL (default: https://api.devnet.solana.com; mainnet blocked)
  --model-id <U64>    Model ID to register (default: 1)
  --work-dir <DIR>    Working directory for ephemeral keys, weights, and logs
  --skip-build        Reuse existing release dreggference-node binary
  -h, --help          Show this help
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --rpc-url) RPC_URL="$2"; shift 2 ;;
        --deployer) DEPLOYER_KEYPAIR="$2"; shift 2 ;;
        --core-program) CORE_PROGRAM_ID="$2"; shift 2 ;;
        --court-program) COURT_PROGRAM_ID="$2"; shift 2 ;;
        --zk-verifier-program) ZK_VERIFIER_PROGRAM_ID="$2"; shift 2 ;;
        --model-id) MODEL_ID="$2"; shift 2 ;;
        --work-dir) WORK_DIR="$2"; shift 2 ;;
        --skip-build) SKIP_BUILD=1; shift ;;
        -h|--help) usage; exit 0 ;;
        *) echo "Unknown option: $1" >&2; usage; exit 2 ;;
    esac
done

if [[ -z "${DEPLOYER_KEYPAIR}" || ! -f "${DEPLOYER_KEYPAIR}" ]]; then
    echo "ERROR: Set DEPLOYER_KEYPAIR (or --deployer) to an existing Devnet keypair file." >&2
    exit 1
fi
if [[ -z "${CORE_PROGRAM_ID}" || -z "${COURT_PROGRAM_ID}" ]]; then
    echo "ERROR: Set CORE_PROGRAM_ID and COURT_PROGRAM_ID (or --core-program / --court-program)." >&2
    exit 1
fi

RPC_LOWER="$(printf '%s' "${RPC_URL}" | tr '[:upper:]' '[:lower:]')"
if [[ "${RPC_LOWER}" == *mainnet* ]]; then
    echo "ERROR: Refusing to target Solana Mainnet-Beta RPC URL: ${RPC_URL}" >&2
    exit 1
fi

for bin in solana solana-keygen spl-token cargo curl python3; do
    if ! command -v "${bin}" >/dev/null 2>&1; then
        echo "ERROR: Required tool '${bin}' not found in PATH." >&2
        exit 1
    fi
done

if [[ -z "${WORK_DIR}" ]]; then
    WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/dreggference-devnet.XXXXXX")"
fi
mkdir -p "${WORK_DIR}/keys" "${WORK_DIR}/pids" "${WORK_DIR}/logs"
chmod 700 "${WORK_DIR}/keys"

DEPLOYER_PK="$(solana-keygen pubkey "${DEPLOYER_KEYPAIR}")"
SOLANA_CFG="${WORK_DIR}/solana-cli-config.yml"
solana -C "${SOLANA_CFG}" config set \
    --url "${RPC_URL}" \
    --keypair "${DEPLOYER_KEYPAIR}" \
    --commitment confirmed >/dev/null

GENESIS_HASH="$(solana -C "${SOLANA_CFG}" --url "${RPC_URL}" genesis-hash)"
if [[ "${GENESIS_HASH}" == "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d" ]]; then
    echo "ERROR: Refusing to run against Solana Mainnet-Beta genesis hash!" >&2
    exit 1
fi

TOKEN_2022_ID="TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
EPHEMERAL_KPS=()
EPHEMERAL_ATAS=()
TREASURY_ATA=""
DREGG_MINT=""

stop_pid_file() {
    local pf="$1"
    [[ -f "${pf}" ]] || return 0
    local pid
    pid="$(cat "${pf}" 2>/dev/null || true)"
    if [[ -n "${pid}" && "${pid}" =~ ^[0-9]+$ ]] && kill -0 "${pid}" 2>/dev/null; then
        kill "${pid}" 2>/dev/null || true
        for _ in $(seq 1 25); do
            kill -0 "${pid}" 2>/dev/null || break
            sleep 0.2
        done
        if kill -0 "${pid}" 2>/dev/null; then
            kill -9 "${pid}" 2>/dev/null || true
        fi
    fi
    rm -f "${pf}"
}

close_ephemeral_token_accounts() {
    [[ -n "${DREGG_MINT}" && -n "${TREASURY_ATA}" ]] || return 0
    local entry kp ata bal
    for entry in "${EPHEMERAL_ATAS[@]+"${EPHEMERAL_ATAS[@]}"}"; do
        kp="${entry%%|*}"
        ata="${entry##*|}"
        [[ -f "${kp}" && -n "${ata}" ]] || continue
        bal="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" \
            balance --address "${ata}" 2>/dev/null || echo "0")"
        if python3 -c 'from decimal import Decimal; import sys; raise SystemExit(0 if Decimal(sys.argv[1]) > 0 else 1)' "${bal}" 2>/dev/null; then
            spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" \
                --fee-payer "${DEPLOYER_KEYPAIR}" \
                transfer "${DREGG_MINT}" ALL "${DEPLOYER_PK}" \
                --from "${ata}" --owner "${kp}" --allow-unfunded-recipient >/dev/null 2>&1 || true
        fi
        spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" \
            --fee-payer "${DEPLOYER_KEYPAIR}" \
            close --address "${ata}" --close-authority "${kp}" --recipient "${DEPLOYER_PK}" >/dev/null 2>&1 || true
    done
}

sweep_ephemeral_sol() {
    local kp pk
    for kp in "${EPHEMERAL_KPS[@]+"${EPHEMERAL_KPS[@]}"}"; do
        [[ -f "${kp}" ]] || continue
        pk="$(solana-keygen pubkey "${kp}")"
        local lamports
        lamports="$(solana -C "${SOLANA_CFG}" --url "${RPC_URL}" balance --lamports "${pk}" 2>/dev/null | awk '{print $1}' || echo "0")"
        if [[ "${lamports}" =~ ^[0-9]+$ && "${lamports}" -gt 5000 ]]; then
            solana -C "${SOLANA_CFG}" --url "${RPC_URL}" -k "${kp}" \
                transfer "${DEPLOYER_PK}" ALL \
                --allow-unfunded-recipient --commitment confirmed >/dev/null 2>&1 || true
        fi
    done
}

cleanup() {
    stop_pid_file "${WORK_DIR}/pids/worker-honest.pid"
    stop_pid_file "${WORK_DIR}/pids/worker-cheat.pid"
    close_ephemeral_token_accounts
    sweep_ephemeral_sol
}
trap cleanup EXIT

if [[ "${SKIP_BUILD}" -eq 0 ]]; then
    echo "[devnet] Building dreggference-node release binary (--features fault-injection for live cheat test)..."
    (cd "${WORKSPACE_DIR}" && cargo build --release -p dreggference-node --bin dreggference-node --features fault-injection)
fi
NODE_BIN="${TARGET_DIR}/release/dreggference-node"
if [[ ! -x "${NODE_BIN}" ]]; then
    echo "ERROR: dreggference-node binary missing at ${NODE_BIN}" >&2
    exit 1
fi

BAL_BEFORE="$(solana -C "${SOLANA_CFG}" --url "${RPC_URL}" balance "${DEPLOYER_PK}")"
echo "[devnet] Cluster ready | rpc=${RPC_URL} | genesis=${GENESIS_HASH}"
echo "[devnet] Deployer=${DEPLOYER_PK} | balance_before=${BAL_BEFORE}"
echo "[devnet] Core=${CORE_PROGRAM_ID} | Court=${COURT_PROGRAM_ID} | ZkVerifier=${ZK_VERIFIER_PROGRAM_ID:-unset}"

gen_kp() {
    local dst="$1"
    rm -f "${dst}"
    solana-keygen new --no-bip39-passphrase --silent --outfile "${dst}"
    chmod 600 "${dst}"
    EPHEMERAL_KPS+=("${dst}")
}

fund_kp() {
    local pk
    pk="$(solana-keygen pubkey "$1")"
    solana -C "${SOLANA_CFG}" --url "${RPC_URL}" -k "${DEPLOYER_KEYPAIR}" \
        transfer "${pk}" "$2" --allow-unfunded-recipient --commitment confirmed >/dev/null
}

USER_KP="${WORK_DIR}/keys/user.json"
WORKER_KP="${WORK_DIR}/keys/worker-honest.json"
CHEAT_KP="${WORK_DIR}/keys/worker-cheat.json"
MINT_KP="${WORK_DIR}/keys/dregg-mint.json"
for kp in "${USER_KP}" "${WORKER_KP}" "${CHEAT_KP}"; do
    gen_kp "${kp}"
done
solana-keygen new --no-bip39-passphrase --silent --outfile "${MINT_KP}"
chmod 600 "${MINT_KP}"

WORKER_PK="$(solana-keygen pubkey "${WORKER_KP}")"
CHEAT_PK="$(solana-keygen pubkey "${CHEAT_KP}")"

echo "[devnet] Funding ephemeral test accounts (100% swept back on exit)..."
fund_kp "${USER_KP}" 0.05
fund_kp "${WORKER_KP}" 0.05
fund_kp "${CHEAT_KP}" 0.05

echo "[devnet] Creating Devnet Token-2022 \$DREGG test mint (6 decimals, freeze_authority=None)..."
spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${DEPLOYER_KEYPAIR}" \
    --program-id "${TOKEN_2022_ID}" \
    create-token --decimals 6 --mint-authority "${DEPLOYER_PK}" "${MINT_KP}" >/dev/null
DREGG_MINT="$(solana-keygen pubkey "${MINT_KP}")"
echo "[devnet] Token-2022 \$DREGG Devnet mint: ${DREGG_MINT}"

create_and_mint_ata() {
    local kp="$1"
    local amount="$2"
    local track="$3"
    local owner_pk
    owner_pk="$(solana-keygen pubkey "${kp}")"
    spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${DEPLOYER_KEYPAIR}" \
        --program-id "${TOKEN_2022_ID}" \
        create-account "${DREGG_MINT}" --owner "${owner_pk}" >/dev/null
    local ata
    ata="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" \
        address --verbose --token "${DREGG_MINT}" --owner "${owner_pk}" | awk '/Associated token address:/{print $4}')"
    if [[ "${amount}" -gt 0 ]]; then
        spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${DEPLOYER_KEYPAIR}" \
            --program-id "${TOKEN_2022_ID}" \
            mint "${DREGG_MINT}" "${amount}" "${ata}" --mint-authority "${DEPLOYER_KEYPAIR}" >/dev/null
    fi
    if [[ "${track}" == "ephemeral" ]]; then
        EPHEMERAL_ATAS+=("${kp}|${ata}")
    fi
    echo "${ata}"
}

TREASURY_ATA="$(create_and_mint_ata "${DEPLOYER_KEYPAIR}" 0 treasury)"
USER_ATA="$(create_and_mint_ata "${USER_KP}" 1000 ephemeral)"
WORKER_ATA="$(create_and_mint_ata "${WORKER_KP}" 50000 ephemeral)"
CHEAT_ATA="$(create_and_mint_ata "${CHEAT_KP}" 50000 ephemeral)"

echo "[devnet] Initializing ProtocolConfig PDA (DRGCONF5, 174 B)..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" init-config \
    --keypair "${DEPLOYER_KEYPAIR}" \
    --dregg-mint "${DREGG_MINT}" \
    --treasury "${DEPLOYER_PK}" \
    --col-dispute-program "${COURT_PROGRAM_ID}" \
    --challenge-window-slots 8 --unsafe-dev-short-window \
    --min-bond 1000000000 \
    --max-bond-cap 100000000000

echo "[devnet] Preparing 2-layer Bonsai-27B PTQ1_0 ModelManifest (2 x 5120x128) & exporting DRGSKT04 direct cache..."
source "${ROOT_DIR}/scripts/bonsai-demo.sh"
prepare_demo_matrix
LAYER0_WEIGHTS="${MATRIX_WEIGHTS}"
LAYER1_WEIGHTS="${WORK_DIR}/weights-layer1.ptq1"
python3 - "${LAYER0_WEIGHTS}" "${LAYER1_WEIGHTS}" <<'PY'
import sys
from pathlib import Path
raw = Path(sys.argv[1]).read_bytes()
assert len(raw) == 40 * 3712
# Rotate tile groups by 1 so layer 1 is a distinct valid PTQ1_0 5120x128 matrix.
Path(sys.argv[2]).write_bytes(raw[3712:] + raw[:3712])
PY

SKETCH_OUT="$("${NODE_BIN}" export-sketch \
    --weights "${LAYER0_WEIGHTS}" --dim-k 5120 --dim-n 128 \
    --matrix "5120:128:${LAYER1_WEIGHTS}" \
    --model-id "${MODEL_ID}" --security 80 \
    --out "${WORK_DIR}/model.dsketch")"
echo "${SKETCH_OUT}"
MANIFEST_ROOT="$(printf '%s' "${SKETCH_OUT}" | sed -n 's/.*manifest_root=\([0-9a-f]*\).*/\1/p')"
W_MAT_ROOT="$(printf '%s' "${SKETCH_OUT}" | sed -n 's/.*w_mat_root=\([0-9a-f]*\).*/\1/p')"
if [[ "${#MANIFEST_ROOT}" -ne 64 || "${#W_MAT_ROOT}" -ne 64 ]]; then
    echo "ERROR: Failed to parse 64-hex manifest_root/w_mat_root from export-sketch output" >&2
    exit 1
fi

echo "[devnet] Registering 2-layer ModelManifest ModelRecord PDA (model_id=${MODEL_ID}, num_layers=2)..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" register-model \
    --keypair "${DEPLOYER_KEYPAIR}" \
    --model-id "${MODEL_ID}" \
    --num-layers 2 \
    --merkle-root-hex "${MANIFEST_ROOT}" \
    --w-mat-root-hex "${W_MAT_ROOT}" \
    --dim-m "${MATRIX_ROWS}" --dim-k 5120 --dim-n 128 \
    --creator "${DEPLOYER_PK}" \
    --royalty-bps 0

echo "[devnet] Bonding honest worker and adversarial worker with 50,000 \$DREGG each (DRGOPBD4)..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" bond \
    --keypair "${WORKER_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${WORKER_ATA}" --amount 50000000000
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" bond \
    --keypair "${CHEAT_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${CHEAT_ATA}" --amount 50000000000

echo "[devnet] Registering both operators' single-seed Ed448 + ML-DSA-44 identities (DRGNDID1 PoP)..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" register-node-id \
    --keypair "${WORKER_KP}"
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" register-node-id \
    --keypair "${CHEAT_KP}"

echo "[devnet] Running 4-phase preflight check for honest operator..."
PREFLIGHT_ARGS=(
    --rpc-url "${RPC_URL}"
    --program-id "${CORE_PROGRAM_ID}"
    --court-id "${COURT_PROGRAM_ID}"
    --keypair "${WORKER_KP}"
)
if [[ -n "${ZK_VERIFIER_PROGRAM_ID}" ]]; then
    PREFLIGHT_ARGS+=(--zk-verifier-id "${ZK_VERIFIER_PROGRAM_ID}")
fi
"${NODE_BIN}" preflight "${PREFLIGHT_ARGS[@]}"

# Part 1: Dynamic UserVault (DRGUVLT1) + PayChannel (DRGPCHN1) 1-tx Merkle PayWord settlement.
field_of() { printf '%s' "$1" | sed -n "s/.*$2=\\([^ ]*\\).*/\\1/p"; }

echo "[devnet] Opening Token-2022 \$DREGG UserVault (1.0 \$DREGG) & PayChannel (10 ticks x 0.1 \$DREGG)..."
VAULT_OUT="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-vault \
    --keypair "${USER_KP}" --deposit 1000000 --mint "${DREGG_MINT}" --owner-token "${USER_ATA}" --decimals 6)"
echo "${VAULT_OUT}"
USER_VAULT="$(field_of "${VAULT_OUT}" vault)"

CHAN_OUT="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-channel \
    --keypair "${USER_KP}" --vault "${USER_VAULT}" --payee "${WORKER_PK}" \
    --cap-ticks 10 --unit-price 100000 \
    --session-out "${WORK_DIR}/pchan-honest.session")"
echo "${CHAN_OUT}"

echo "[devnet] Settling 3 Merkle PayWord ticks on PayChannel with cooperative release, then closing UserVault..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" settle-channel \
    --keypair "${WORKER_KP}" --channel-session "${WORK_DIR}/pchan-honest.session" --ticks 3 --release
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" close-vault \
    --keypair "${USER_KP}" --vault "${USER_VAULT}" --owner-token "${USER_ATA}"

WORKER_BAL="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${WORKER_ATA}")"
TREAS_BAL="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${TREASURY_ATA}")"
echo "[devnet] Post-PayChannel balances: worker=${WORKER_BAL} \$DREGG (expected 0.3), treasury=${TREAS_BAL} \$DREGG (expected 0)"
python3 -c 'from decimal import Decimal; import sys; assert Decimal(sys.argv[1]) == Decimal("0.3") and Decimal(sys.argv[2]) == Decimal("0")' "${WORKER_BAL}" "${TREAS_BAL}"

# Slots until a DRGTAB01 escrow stops accepting new work. The refund becomes available
# TAB_EXPIRY_SLOTS + 150 (claim grace) + 150 (public finalize window) slots after the open.
TAB_EXPIRY_SLOTS=400

WORKER_PORT=19301
CHEAT_PORT=19303

# On-demand claims spend the worker's fees, so the worker accepts them only with its operator token.
( umask 077 && od -An -N32 -tx1 /dev/urandom | tr -d ' \n' > "${WORK_DIR}/worker-admin.token" )
echo "[devnet] Starting honest GPU worker (single-seed Ed448/ML-DSA-44 + Everyday80 DRGBIN01 + 2-layer manifest) on 127.0.0.1:${WORKER_PORT}..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" serve \
    --listen "127.0.0.1:${WORKER_PORT}" \
    --weights "${LAYER0_WEIGHTS}" --dim-k 5120 --dim-n 128 \
    --matrix "5120:128:${LAYER1_WEIGHTS}" \
    --keypair "${WORKER_KP}" \
    --derive-operator-keys --ed448-journal "${WORK_DIR}/worker-honest.journal" \
    --admin-token-file "${WORK_DIR}/worker-admin.token" \
    --model-id "${MODEL_ID}" --max-rows 1 \
    --security 80 --fee 100000 >"${WORK_DIR}/logs/worker-honest.log" 2>&1 &
echo $! > "${WORK_DIR}/pids/worker-honest.pid"

for _ in $(seq 1 60); do
    if curl -sf "http://127.0.0.1:${WORKER_PORT}/health" >/dev/null 2>&1; then
        break
    fi
    sleep 0.25
done
curl -sf "http://127.0.0.1:${WORKER_PORT}/health" >/dev/null

# Part 2: Open a DRGTAB01 PayWord escrow in $DREGG, stream 3 Everyday80 DRGBIN01 b*-only queries
# paid in DTIK0001 ticks using DRGSKT04 (--dsketch-cache), verify exact X*W output, and claim on chain.
echo "[devnet] Opening DRGTAB01 \$DREGG escrow (10 ticks x 0.1 \$DREGG)..."
OPEN_OUT="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-tab \
    --keypair "${USER_KP}" --worker "${WORKER_PK}" --model-id "${MODEL_ID}" \
    --max-ticks 10 --unit-price 100000 --expiry-slots "${TAB_EXPIRY_SLOTS}" \
    --mint "${DREGG_MINT}" --payer-token "${USER_ATA}" --decimals 6 \
    --session-out "${WORK_DIR}/tab-honest.session")"
echo "${OPEN_OUT}"
TAB_HONEST="$(field_of "${OPEN_OUT}" tab)"

echo "[devnet] Streaming 3 Everyday80 DRGBIN01 b*-only queries (Tier M mobile, --dsketch-cache, 0 B raw weights), paying 1 tick per verified answer, then claiming..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" query \
    --worker "http://127.0.0.1:${WORKER_PORT}" \
    --tab-session "${WORK_DIR}/tab-honest.session" \
    --keypair "${USER_KP}" \
    --client-tier mobile --spec-batch \
    --security 80 \
    --matrix-idx 0 \
    --dsketch-cache "${WORK_DIR}/model.dsketch" \
    --input "${MATRIX_INPUT}" \
    --prompts 3 --max-fee 100000 \
    --out "${WORK_DIR}/output.i64" \
    --claim --worker-admin-token-file "${WORK_DIR}/worker-admin.token"

python3 - "${MATRIX_INPUT}" "${LAYER0_WEIGHTS}" "${WORK_DIR}/output.i64" <<'PYTHON'
import struct, sys
from pathlib import Path

inputs, tiles, output = (Path(p).read_bytes() for p in sys.argv[1:])
weights = [[] for _ in range(128)]
for group in range(40):
    tile = tiles[group * 3712:(group + 1) * 3712]
    for col, column in enumerate(weights):
        packed = tile[col * 28:(col + 1) * 28]
        scale = struct.unpack_from("b", tile, 3584 + col)[0]
        for strip, planes in ((packed[:16], 5), (packed[16:24], 5), (packed[24:26], 4)):
            for power in range(planes):
                column.extend(((((b * 3**power) % 256) * 3 // 256) - 1) * scale for b in strip)
row = list(struct.unpack_from("<5120b", inputs, 0))
expected = bytearray()
for col in weights:
    expected.extend(struct.pack("<q", sum(a * b for a, b in zip(row, col, strict=True))))
if output != expected:
    raise SystemExit("recovered StreamReinsPIRe Everyday80 output differs from exact reference X * W")
print(f"[devnet] Verified all {len(output) // 8} exact integer X*W cells under Everyday80 StreamReinsPIRe!")
PYTHON

WORKER_BAL="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${WORKER_ATA}")"
TREAS_BAL="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${TREASURY_ATA}")"
echo "[devnet] Post-claim balances: worker=${WORKER_BAL} \$DREGG (expected 0.6), treasury=${TREAS_BAL} \$DREGG (expected 0)"
python3 -c 'from decimal import Decimal; import sys; assert Decimal(sys.argv[1]) == Decimal("0.6") and Decimal(sys.argv[2]) == Decimal("0")' "${WORKER_BAL}" "${TREAS_BAL}"

# Part 3: a live 1-trit cheat on layer 1 of the 2-layer ModelManifest is rejected pre-decrypt.
echo "[devnet] Starting cheating worker (--cheat-cell 0:17, 2-layer manifest) on 127.0.0.1:${CHEAT_PORT}..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" serve \
    --listen "127.0.0.1:${CHEAT_PORT}" \
    --weights "${LAYER0_WEIGHTS}" --dim-k 5120 --dim-n 128 \
    --matrix "5120:128:${LAYER1_WEIGHTS}" \
    --keypair "${CHEAT_KP}" \
    --derive-operator-keys --ed448-journal "${WORK_DIR}/worker-cheat.journal" \
    --model-id "${MODEL_ID}" --max-rows 1 \
    --security 80 --fee 100000 --cheat-cell 0:17 >"${WORK_DIR}/logs/worker-cheat.log" 2>&1 &
echo $! > "${WORK_DIR}/pids/worker-cheat.pid"
for _ in $(seq 1 60); do
    if curl -sf "http://127.0.0.1:${CHEAT_PORT}/health" >/dev/null 2>&1; then
        break
    fi
    sleep 0.25
done
curl -sf "http://127.0.0.1:${CHEAT_PORT}/health" >/dev/null

CHEAT_OPEN="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-tab \
    --keypair "${USER_KP}" --worker "${CHEAT_PK}" --model-id "${MODEL_ID}" \
    --max-ticks 10 --unit-price 100000 --expiry-slots "${TAB_EXPIRY_SLOTS}" \
    --session-out "${WORK_DIR}/tab-cheat.session")"
echo "${CHEAT_OPEN}"
TAB_CHEAT="$(field_of "${CHEAT_OPEN}" tab)"

echo "[devnet] Querying cheating worker on matrix_idx=1 as Tier P browser (--dsketch-cache only, 0 B raw weights) -> asserts 0 sk reads & 0 ticks released..."
if "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" query \
    --worker "http://127.0.0.1:${CHEAT_PORT}" \
    --tab-session "${WORK_DIR}/tab-cheat.session" \
    --keypair "${USER_KP}" \
    --client-tier browser \
    --security 80 \
    --matrix-idx 1 \
    --dsketch-cache "${WORK_DIR}/model.dsketch" \
    --input "${MATRIX_INPUT}" \
    --prompts 1 --max-fee 100000 >"${WORK_DIR}/logs/stream-reject.log" 2>&1; then
    echo "[devnet] ERROR: cheating stream response was not rejected!" >&2
    exit 1
fi
grep -q "0 sk reads, 0 ticks released, sketch retired" "${WORK_DIR}/logs/stream-reject.log"
echo "[devnet] Verified pre-decrypt rejection (0 sk reads, 0 ticks released, sketch retired)."
echo "[devnet] On-chain 10/90 bond slashing (OPEN_BOND_DISPUTE -> Dispute58 / INSTANT_SCAN_COLUMN_SLASH)"
echo "[devnet] is covered by dreggference-sdk LiteSVM tests and is not driven by this script."

# Part 4: refund both DRGTAB01 escrows. Nothing can move the unclaimed deposit before
# expiry + claim grace + the public finalize window, so wait them out (about 700 slots).
expire_tab() {
    local tab="$1"; shift
    for _ in $(seq 1 60); do
        if "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" expire-tab \
            --keypair "${USER_KP}" --tab "${tab}" "$@" 2>"${WORK_DIR}/logs/expire.err" | tee "${WORK_DIR}/logs/expire.out" \
            | grep -q "expire-tab OK"; then
            cat "${WORK_DIR}/logs/expire.out"
            return 0
        fi
        sleep 15
    done
    echo "[devnet] ERROR: escrow ${tab} was not refunded in time" >&2
    cat "${WORK_DIR}/logs/expire.out" "${WORK_DIR}/logs/expire.err" >&2
    return 1
}
echo "[devnet] Waiting for the escrow expiry windows, then refunding unclaimed deposits and rent..."
expire_tab "${TAB_HONEST}" --payer-token "${USER_ATA}"
expire_tab "${TAB_CHEAT}"

"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" status

# Explicit cleanup before final balance check so reported delta reflects full rent recovery.
close_ephemeral_token_accounts
sweep_ephemeral_sol
EPHEMERAL_ATAS=()
EPHEMERAL_KPS=()

BAL_AFTER="$(solana -C "${SOLANA_CFG}" --url "${RPC_URL}" balance "${DEPLOYER_PK}")"
echo "[devnet] COMPLETE | deployer=${DEPLOYER_PK} | balance_before=${BAL_BEFORE} | balance_after=${BAL_AFTER}"

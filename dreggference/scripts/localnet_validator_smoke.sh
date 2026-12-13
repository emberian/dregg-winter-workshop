#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
#
# Build and deploy all three zero-alloc Solana SBF programs (dreggference_program.so +
# dreggference_col_dispute.so + dsig_solana_sbf.so) to an isolated local solana-test-validator,
# initialize ProtocolConfig (DRGCONF5, 174 B), bond $DREGG (DRGOPBD4), complete single-seed
# Ed448 + ML-DSA-44 operator onboarding (DRGNDID1 PoP), run the 4-phase `preflight` check,
# exercise dynamic UserVault (DRGUVLT1) + PayChannel (DRGPCHN1) 1-tx Merkle PayWord settlement,
# open a post-quantum DRGTAB01 PayWord escrow in $DREGG, stream multi-prompt Everyday80 queries
# verified with DRGSKT04 (--dsketch-cache) and claimed on chain (100% worker / 0% protocol cut),
# and verify a live 1-trit worker cheat is rejected pre-decrypt with 0 sk reads and 0 ticks released.

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORKSPACE_DIR="$(cd "${ROOT_DIR}/.." && pwd)"
TARGET_DIR="${CARGO_TARGET_DIR:-${WORKSPACE_DIR}/target}"
export PATH="${HOME}/.local/share/solana/install/active_release/bin:${PATH}"

RPC_PORT=8899
RPC_URL="http://127.0.0.1:${RPC_PORT}"
LEDGER_DIR=""
VALIDATOR_PID_FILE=""
WORK_DIR=""
SKIP_BUILD=0
RUN_NODE_E2E=1

usage() {
    cat <<'EOF'
Usage: scripts/localnet_validator_smoke.sh [OPTIONS]

Options:
  --rpc-port <PORT>      Local validator RPC port (default: 8899)
  --ledger <DIR>         Validator ledger directory (default: fresh directory)
  --pid-file <FILE>      Validator PID file (default: private run directory)
  --work-dir <DIR>       Working directory for ephemeral keys and logs (default: fresh directory)
  --skip-build           Skip `cargo-build-sbf` and `cargo build` if binaries already exist
  --deploy-only          Deploy and verify all three SBF programs without running live E2E
  -h, --help             Show this help
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --rpc-port) RPC_PORT="$2"; RPC_URL="http://127.0.0.1:${RPC_PORT}"; shift 2 ;;
        --ledger) LEDGER_DIR="$2"; shift 2 ;;
        --pid-file) VALIDATOR_PID_FILE="$2"; shift 2 ;;
        --work-dir) WORK_DIR="$2"; shift 2 ;;
        --skip-build) SKIP_BUILD=1; shift ;;
        --deploy-only) RUN_NODE_E2E=0; shift ;;
        -h|--help) usage; exit 0 ;;
        *) echo "Unknown option: $1" >&2; usage; exit 2 ;;
    esac
done

RPC_LOWER="$(printf '%s' "${RPC_URL}" | tr '[:upper:]' '[:lower:]')"
if [[ "${RPC_LOWER}" == *mainnet* ]]; then
    echo "ERROR: Refusing to target mainnet RPC URL: ${RPC_URL}" >&2
    exit 1
fi

for bin in solana solana-keygen solana-test-validator spl-token cargo-build-sbf cargo curl python3; do
    if ! command -v "${bin}" >/dev/null 2>&1; then
        echo "ERROR: Required tool '${bin}' not found in PATH." >&2
        exit 1
    fi
done

if [[ -z "${LEDGER_DIR}" || -z "${WORK_DIR}" || -z "${VALIDATOR_PID_FILE}" ]]; then
    run_dir="$(mktemp -d "${TMPDIR:-/tmp}/dreggference-validator.XXXXXX")"
    LEDGER_DIR="${LEDGER_DIR:-${run_dir}/ledger}"
    WORK_DIR="${WORK_DIR:-${run_dir}/work}"
    VALIDATOR_PID_FILE="${VALIDATOR_PID_FILE:-${run_dir}/validator.pid}"
fi
for dir in "${LEDGER_DIR}" "${WORK_DIR}"; do
    if [[ -e "${dir}" && -n "$(ls -A "${dir}")" ]]; then
        echo "Existing run data at ${dir}. Use a fresh directory." >&2
        exit 1
    fi
done
if [[ -e "${VALIDATOR_PID_FILE}" ]]; then
    echo "Existing validator PID file at ${VALIDATOR_PID_FILE}. Use a fresh run directory." >&2
    exit 1
fi
mkdir -p "${WORK_DIR}/keys" "${WORK_DIR}/pids" "${WORK_DIR}/logs"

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

cleanup() {
    stop_pid_file "${WORK_DIR}/pids/worker-honest.pid"
    stop_pid_file "${WORK_DIR}/pids/worker-cheat.pid"
    stop_pid_file "${VALIDATOR_PID_FILE}"
}
trap cleanup EXIT

DEPLOY_DIR="${ROOT_DIR}/target/deploy"
mkdir -p "${DEPLOY_DIR}"

# Format: label|manifest_path|so_filename
PROGRAMS=(
    "dreggference-program|${ROOT_DIR}/crates/dreggference-program/Cargo.toml|dreggference_program.so"
    "dreggference-col-dispute|${ROOT_DIR}/crates/dreggference-col-dispute/Cargo.toml|dreggference_col_dispute.so"
    "dsig-solana-sbf|${WORKSPACE_DIR}/dsig-v2/crates/dsig-solana-sbf/Cargo.toml|dsig_solana_sbf.so"
)

if [[ "${SKIP_BUILD}" -eq 0 ]]; then
    echo "[smoke] Building all three zero-alloc Solana SBF programs with cargo-build-sbf..."
    for entry in "${PROGRAMS[@]}"; do
        IFS='|' read -r crate manifest so <<< "${entry}"
        echo "[smoke]   -> cargo-build-sbf ${manifest}"
        cargo-build-sbf \
            --manifest-path "${manifest}" \
            --sbf-out-dir "${DEPLOY_DIR}"
    done
    if [[ "${RUN_NODE_E2E}" -eq 1 ]]; then
        echo "[smoke] Building dreggference-node release binary (--features fault-injection for live cheat test)..."
        (cd "${WORKSPACE_DIR}" && cargo build --release -p dreggference-node --bin dreggference-node --features fault-injection)
    fi
fi

for entry in "${PROGRAMS[@]}"; do
    IFS='|' read -r crate manifest so <<< "${entry}"
    if [[ ! -f "${DEPLOY_DIR}/${so}" ]]; then
        echo "ERROR: Missing compiled SBF binary: ${DEPLOY_DIR}/${so}" >&2
        exit 1
    fi
done

echo "[smoke] Compiled SBF Binary Inventory (3 zero-alloc programs):"
for entry in "${PROGRAMS[@]}"; do
    IFS='|' read -r crate manifest so <<< "${entry}"
    path="${DEPLOY_DIR}/${so}"
    sz="$(wc -c < "${path}" | tr -d ' ')"
    sha="$(shasum -a 256 "${path}" | awk '{print $1}')"
    printf "  %-30s  %8s B  sha256=%s\n" "${so}" "${sz}" "${sha}"
done

gen_kp() {
    local dst="$1"
    rm -f "${dst}"
    solana-keygen new --no-bip39-passphrase --silent --outfile "${dst}"
}

AUTH_KP="${WORK_DIR}/keys/authority.json"
gen_kp "${AUTH_KP}"
AUTH_PK="$(solana-keygen pubkey "${AUTH_KP}")"

SOLANA_CFG="${WORK_DIR}/solana-cli-config.yml"
solana -C "${SOLANA_CFG}" config set \
    --url "${RPC_URL}" \
    --keypair "${AUTH_KP}" \
    --commitment confirmed >/dev/null

FAUCET_PORT=$((RPC_PORT + 1001))
echo "[smoke] Booting solana-test-validator (--ticks-per-slot 8) on ${RPC_URL}..."
solana-test-validator \
    --ledger "${LEDGER_DIR}" \
    --rpc-port "${RPC_PORT}" \
    --faucet-port "${FAUCET_PORT}" \
    --ticks-per-slot 8 \
    --quiet >"${WORK_DIR}/logs/validator.log" 2>&1 &
VAL_PID=$!
echo "${VAL_PID}" > "${VALIDATOR_PID_FILE}"

READY=0
for _ in $(seq 1 80); do
    if ! kill -0 "${VAL_PID}" 2>/dev/null; then
        echo "ERROR: solana-test-validator exited prematurely. Tail of log:" >&2
        tail -n 30 "${WORK_DIR}/logs/validator.log" >&2 || true
        exit 1
    fi
    SLOT_RAW="$(solana -C "${SOLANA_CFG}" --url "${RPC_URL}" slot 2>/dev/null || true)"
    if [[ "${SLOT_RAW}" =~ ^[0-9]+$ && "${SLOT_RAW}" -ge 2 ]]; then
        READY=1
        break
    fi
    sleep 0.4
done
if [[ "${READY}" -ne 1 ]]; then
    echo "ERROR: Timed out waiting for solana-test-validator on ${RPC_URL}" >&2
    exit 1
fi

GENESIS_HASH="$(solana -C "${SOLANA_CFG}" --url "${RPC_URL}" genesis-hash)"
if [[ "${GENESIS_HASH}" == "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d" ]]; then
    echo "ERROR: Refusing to run against Solana Mainnet-Beta genesis hash!" >&2
    exit 1
fi
echo "[smoke] Validator ready | rpc=${RPC_URL} | slot=${SLOT_RAW} | genesis=${GENESIS_HASH}"

for attempt in 1 2 3 4 5; do
    if solana -C "${SOLANA_CFG}" --url "${RPC_URL}" airdrop 100 "${AUTH_PK}" --commitment confirmed >/dev/null 2>&1; then
        break
    fi
    if [[ "${attempt}" -eq 5 ]]; then
        echo "ERROR: Localnet airdrop failed" >&2
        exit 1
    fi
    sleep 1
done

CORE_PROGRAM_ID=""
COURT_PROGRAM_ID=""
ZK_VERIFIER_PROGRAM_ID=""
echo "[smoke] Deploying all three SBF programs over live JSON-RPC..."
for entry in "${PROGRAMS[@]}"; do
    IFS='|' read -r crate manifest so <<< "${entry}"
    kp="${WORK_DIR}/keys/${crate}-program.json"
    gen_kp "${kp}"
    pid="$(solana-keygen pubkey "${kp}")"
    case "${crate}" in
        dreggference-program) CORE_PROGRAM_ID="${pid}" ;;
        dreggference-col-dispute) COURT_PROGRAM_ID="${pid}" ;;
        dsig-solana-sbf) ZK_VERIFIER_PROGRAM_ID="${pid}" ;;
    esac
    solana -C "${SOLANA_CFG}" --url "${RPC_URL}" -k "${AUTH_KP}" \
        program deploy "${DEPLOY_DIR}/${so}" \
        --program-id "${kp}" \
        --commitment confirmed
    solana -C "${SOLANA_CFG}" --url "${RPC_URL}" program show "${pid}"
done

if [[ "${RUN_NODE_E2E}" -eq 1 ]]; then
    NODE_BIN="${TARGET_DIR}/release/dreggference-node"
    if [[ ! -x "${NODE_BIN}" ]]; then
        echo "ERROR: dreggference-node binary not found at ${NODE_BIN}; re-run without --skip-build" >&2
        exit 1
    fi

    TREASURY_KP="${WORK_DIR}/keys/treasury.json"
    USER_KP="${WORK_DIR}/keys/user.json"
    WORKER_KP="${WORK_DIR}/keys/worker-honest.json"
    CHEAT_KP="${WORK_DIR}/keys/worker-cheat.json"
    MINT_KP="${WORK_DIR}/keys/dregg-mint.json"
    for kp in "${TREASURY_KP}" "${USER_KP}" "${WORKER_KP}" "${CHEAT_KP}" "${MINT_KP}"; do
        gen_kp "${kp}"
    done

    fund_kp() {
        local pk
        pk="$(solana-keygen pubkey "$1")"
        solana -C "${SOLANA_CFG}" --url "${RPC_URL}" -k "${AUTH_KP}" transfer "${pk}" "$2" \
            --allow-unfunded-recipient --commitment confirmed >/dev/null
    }
    fund_kp "${TREASURY_KP}" 1
    fund_kp "${USER_KP}" 5
    fund_kp "${WORKER_KP}" 5
    fund_kp "${CHEAT_KP}" 5

    TOKEN_2022_ID="TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
    TREASURY_PK="$(solana-keygen pubkey "${TREASURY_KP}")"
    WORKER_PK="$(solana-keygen pubkey "${WORKER_KP}")"
    CHEAT_PK="$(solana-keygen pubkey "${CHEAT_KP}")"
    spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${AUTH_KP}" --program-id "${TOKEN_2022_ID}" \
        create-token --decimals 6 "${MINT_KP}" >/dev/null
    DREGG_MINT="$(solana-keygen pubkey "${MINT_KP}")"
    echo "[smoke] Token-2022 \$DREGG mint: ${DREGG_MINT}"

    mint_ata() {
        local owner_pk
        owner_pk="$(solana-keygen pubkey "$1")"
        spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${AUTH_KP}" --program-id "${TOKEN_2022_ID}" \
            create-account "${DREGG_MINT}" --owner "${owner_pk}" >/dev/null
        local ata
        ata="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" \
            address --verbose --token "${DREGG_MINT}" --owner "${owner_pk}" | awk '/Associated token address:/{print $4}')"
        if [[ "$2" -gt 0 ]]; then
            spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${AUTH_KP}" --program-id "${TOKEN_2022_ID}" \
                mint "${DREGG_MINT}" "$2" "${ata}" --mint-authority "${AUTH_KP}" >/dev/null
        fi
        echo "${ata}"
    }

    TREASURY_ATA="$(mint_ata "${TREASURY_KP}" 0)"
    USER_ATA="$(mint_ata "${USER_KP}" 1000)"
    WORKER_ATA="$(mint_ata "${WORKER_KP}" 50000)"
    CHEAT_ATA="$(mint_ata "${CHEAT_KP}" 50000)"

    echo "[smoke] Initializing ProtocolConfig PDA (DRGCONF5, 174 B)..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" init-config \
        --keypair "${AUTH_KP}" \
        --dregg-mint "${DREGG_MINT}" \
        --treasury "${TREASURY_PK}" \
        --col-dispute-program "${COURT_PROGRAM_ID}" \
        --challenge-window-slots 8 --unsafe-dev-short-window \
        --min-bond 1000000000 \
        --max-bond-cap 100000000000

    source "${ROOT_DIR}/scripts/bonsai-demo.sh"
    prepare_demo_matrix

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" register-model \
        --keypair "${AUTH_KP}" \
        --model-id 1 \
        --merkle-root-hex "${MATRIX_ROOT}" \
        --weights "${MATRIX_WEIGHTS}" \
        --dim-m "${MATRIX_ROWS}" --dim-k 5120 --dim-n 128 \
        --creator "${TREASURY_PK}" \
        --royalty-bps 0

    echo "[smoke] Bonding honest worker and adversarial worker with 50,000 \$DREGG each (DRGOPBD4)..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" bond \
        --keypair "${WORKER_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${WORKER_ATA}" --amount 50000000000
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" bond \
        --keypair "${CHEAT_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${CHEAT_ATA}" --amount 50000000000

    echo "[smoke] Registering both operators' single-seed Ed448 + ML-DSA-44 identities (DRGNDID1 PoP)..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" register-node-id \
        --keypair "${WORKER_KP}"
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" register-node-id \
        --keypair "${CHEAT_KP}"

    echo "[smoke] Running 4-phase preflight check across all three deployed SBF programs and operator keys..."
    "${NODE_BIN}" preflight \
        --rpc-url "${RPC_URL}" \
        --program-id "${CORE_PROGRAM_ID}" \
        --court-id "${COURT_PROGRAM_ID}" \
        --zk-verifier-id "${ZK_VERIFIER_PROGRAM_ID}" \
        --keypair "${WORKER_KP}"

    # Part 1: Dynamic UserVault (DRGUVLT1) + PayChannel (DRGPCHN1) 1-tx Merkle PayWord settlement.
    field_of() { printf '%s' "$1" | sed -n "s/.*$2=\\([^ ]*\\).*/\\1/p"; }

    echo "[smoke] Opening Token-2022 \$DREGG UserVault (1.0 \$DREGG) & PayChannel (10 ticks x 0.1 \$DREGG)..."
    VAULT_OUT="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-vault \
        --keypair "${USER_KP}" --deposit 1000000 --mint "${DREGG_MINT}" --owner-token "${USER_ATA}" --decimals 6)"
    echo "${VAULT_OUT}"
    USER_VAULT="$(field_of "${VAULT_OUT}" vault)"

    CHAN_OUT="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-channel \
        --keypair "${USER_KP}" --vault "${USER_VAULT}" --payee "${WORKER_PK}" \
        --cap-ticks 10 --unit-price 100000 \
        --session-out "${WORK_DIR}/pchan-honest.session")"
    echo "${CHAN_OUT}"

    echo "[smoke] Settling 3 Merkle PayWord ticks on PayChannel with cooperative release, then closing UserVault..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" settle-channel \
        --keypair "${WORKER_KP}" --channel-session "${WORK_DIR}/pchan-honest.session" --ticks 3 --release
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" close-vault \
        --keypair "${USER_KP}" --vault "${USER_VAULT}" --owner-token "${USER_ATA}"

    WORKER_BAL="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${WORKER_ATA}")"
    TREAS_BAL="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${TREASURY_ATA}")"
    echo "[smoke] Post-PayChannel balances: worker=${WORKER_BAL} \$DREGG (expected 0.3), treasury=${TREAS_BAL} \$DREGG (expected 0)"
    python3 -c 'from decimal import Decimal; import sys; assert Decimal(sys.argv[1]) == Decimal("0.3") and Decimal(sys.argv[2]) == Decimal("0")' "${WORKER_BAL}" "${TREAS_BAL}"

    WORKER_PORT=$((RPC_PORT + 10301))
    CHEAT_PORT=$((RPC_PORT + 10303))

    # On-demand claims spend the worker's fees, so the worker accepts them only with its operator token.
    ( umask 077 && od -An -N32 -tx1 /dev/urandom | tr -d ' \n' > "${WORK_DIR}/worker-admin.token" )
    echo "[smoke] Starting honest HTTP worker (single-seed Ed448/ML-DSA-44 + Everyday80 StreamReinsPIRe) on 127.0.0.1:${WORKER_PORT}..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" serve \
        --listen "127.0.0.1:${WORKER_PORT}" \
        --weights "${MATRIX_WEIGHTS}" \
        --keypair "${WORKER_KP}" \
        --derive-operator-keys --ed448-journal "${WORK_DIR}/worker-honest.journal" \
        --admin-token-file "${WORK_DIR}/worker-admin.token" \
        --model-id 1 --dim-k 5120 --dim-n 128 --max-rows 1 \
        --security 80 --fee 100000 >"${WORK_DIR}/logs/worker-honest.log" 2>&1 &
    echo $! > "${WORK_DIR}/pids/worker-honest.pid"

    for _ in $(seq 1 40); do
        if curl -sf "http://127.0.0.1:${WORKER_PORT}/health" >/dev/null 2>&1; then
            break
        fi
        sleep 0.25
    done
    curl -sf "http://127.0.0.1:${WORKER_PORT}/health" >/dev/null

    # Part 2: open a post-quantum DRGTAB01 PayWord escrow in $DREGG, stream 3 Everyday80 queries paid
    # in DTIK0001 ticks using DRGSKT04 (--dsketch-cache), and let the worker claim its voucher on chain.
    echo "[smoke] Opening DRGTAB01 \$DREGG escrow (10 ticks x 0.1 \$DREGG)..."
    OPEN_OUT="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-tab \
        --keypair "${USER_KP}" --worker "${WORKER_PK}" --model-id 1 \
        --max-ticks 10 --unit-price 100000 --expiry-slots 100000 \
        --mint "${DREGG_MINT}" --payer-token "${USER_ATA}" --decimals 6 \
        --session-out "${WORK_DIR}/tab-honest.session")"
    echo "${OPEN_OUT}"

    echo "[smoke] Exporting Everyday80 DRGSKT04 zero-weight direct cache..."
    "${NODE_BIN}" export-sketch \
        --weights "${MATRIX_WEIGHTS}" --dim-k 5120 --dim-n 128 \
        --model-id 1 --security 80 \
        --out "${WORK_DIR}/model.dsketch"

    echo "[smoke] Streaming 3 Everyday80 DRGBIN01 b*-only queries (Tier M mobile, --dsketch-cache, 0 B weights on client), paying 1 tick per verified answer, then claiming..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" query \
        --worker "http://127.0.0.1:${WORKER_PORT}" \
        --tab-session "${WORK_DIR}/tab-honest.session" \
        --keypair "${USER_KP}" \
        --client-tier mobile --spec-batch \
        --security 80 \
        --dsketch-cache "${WORK_DIR}/model.dsketch" \
        --input "${MATRIX_INPUT}" \
        --prompts 3 --max-fee 100000 \
        --out "${WORK_DIR}/output.i64" \
        --claim --worker-admin-token-file "${WORK_DIR}/worker-admin.token"

    python3 - "${MATRIX_INPUT}" "${MATRIX_WEIGHTS}" "${WORK_DIR}/output.i64" <<'PYTHON'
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
print(f"[smoke] Verified all {len(output) // 8} exact integer X*W cells under Everyday80 StreamReinsPIRe!")
PYTHON

    WORKER_BAL="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${WORKER_ATA}")"
    TREAS_BAL="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${TREASURY_ATA}")"
    echo "[smoke] Post-claim balances: worker=${WORKER_BAL} \$DREGG (expected 0.6), treasury=${TREAS_BAL} \$DREGG (expected 0)"
    python3 -c 'from decimal import Decimal; import sys; assert Decimal(sys.argv[1]) == Decimal("0.6") and Decimal(sys.argv[2]) == Decimal("0")' "${WORKER_BAL}" "${TREAS_BAL}"

    # Part 3: a 1-trit worker cheat is caught by the pre-decrypt check; the client reads no secret
    # and releases no tick.
    echo "[smoke] Starting cheating HTTP worker (--cheat-cell 0:17) on 127.0.0.1:${CHEAT_PORT}..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" serve \
        --listen "127.0.0.1:${CHEAT_PORT}" \
        --weights "${MATRIX_WEIGHTS}" \
        --keypair "${CHEAT_KP}" \
        --derive-operator-keys --ed448-journal "${WORK_DIR}/worker-cheat.journal" \
        --model-id 1 --dim-k 5120 --dim-n 128 --max-rows 1 \
        --security 80 --fee 100000 --cheat-cell 0:17 >"${WORK_DIR}/logs/worker-cheat.log" 2>&1 &
    echo $! > "${WORK_DIR}/pids/worker-cheat.pid"
    for _ in $(seq 1 40); do
        if curl -sf "http://127.0.0.1:${CHEAT_PORT}/health" >/dev/null 2>&1; then
            break
        fi
        sleep 0.25
    done
    curl -sf "http://127.0.0.1:${CHEAT_PORT}/health" >/dev/null

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-tab \
        --keypair "${USER_KP}" --worker "${CHEAT_PK}" --model-id 1 \
        --max-ticks 10 --unit-price 100000 --expiry-slots 100000 \
        --session-out "${WORK_DIR}/tab-cheat.session"

    echo "[smoke] Querying cheating worker as Tier P browser (--dsketch-cache only, 0 B weights, DRGBIN01 b*-only) -> asserts 0 sk reads & 0 ticks released..."
    if "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" query \
        --worker "http://127.0.0.1:${CHEAT_PORT}" \
        --tab-session "${WORK_DIR}/tab-cheat.session" \
        --keypair "${USER_KP}" \
        --client-tier browser \
        --security 80 \
        --dsketch-cache "${WORK_DIR}/model.dsketch" \
        --input "${MATRIX_INPUT}" \
        --prompts 1 --max-fee 100000 >"${WORK_DIR}/logs/stream-reject.log" 2>&1; then
        echo "[smoke] ERROR: cheating stream response was not rejected!" >&2
        exit 1
    fi
    grep -q "0 sk reads, 0 ticks released, sketch retired" "${WORK_DIR}/logs/stream-reject.log"
    echo "[smoke] Verified StreamReinsPIRe pre-decrypt rejection (0 sk reads, 0 ticks released, sketch retired)."
    echo "[smoke] The unspent SOL escrow refunds to the payer through expire-tab once slot > expiry + grace;"
    echo "[smoke] on-chain 10/90 bond slashing (OPEN_BOND_DISPUTE -> Dispute58 / INSTANT_SCAN_COLUMN_SLASH)"
    echo "[smoke] is covered by dreggference-sdk LiteSVM tests and is not driven by this script."

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" status
fi

echo "[smoke] ALL THREE ZERO-ALLOC SBF PROGRAMS DEPLOYED, PREFLIGHT PASSED, USERVAULT/PAYCHANNEL & DRGTAB01 \$DREGG SETTLED, AND LIVE 1-TRIT CHEAT REJECTED PRE-DECRYPT."

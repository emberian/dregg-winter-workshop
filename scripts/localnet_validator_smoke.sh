#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Deploy the four SBF programs to an isolated validator and settle a paid,
# masked PTQ1 matrix job with three custodians and an erasure challenge.

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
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
  --deploy-only          Deploy and verify all 4 SBF programs without running `dreggference-node` E2E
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

for bin in solana solana-keygen solana-test-validator spl-token cargo-build-sbf cargo curl; do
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
mkdir -p "${WORK_DIR}/keys" "${WORK_DIR}/pids" "${WORK_DIR}/logs" "${WORK_DIR}/peer-bus"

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
    # Stop child daemons before validator, strictly by their PID files.
    stop_pid_file "${WORK_DIR}/pids/worker.pid"
    for idx in 0 1 2; do
        stop_pid_file "${WORK_DIR}/pids/custodian-${idx}.pid"
    done
    stop_pid_file "${VALIDATOR_PID_FILE}"
}
trap cleanup EXIT

DEPLOY_DIR="${ROOT_DIR}/target/deploy"
mkdir -p "${DEPLOY_DIR}"

PROGRAMS=(
    "dreggference-batch-sumcheck:dreggference_batch_sumcheck.so"
    "dreggference-program:dreggference_program.so"
    "dreggference-darkfba:dreggference_darkfba.so"
    "dreggference-col-dispute:dreggference_col_dispute.so"
)

if [[ "${SKIP_BUILD}" -eq 0 ]]; then
    echo "[smoke] Building all 4 Solana SBF programs with cargo-build-sbf..."
    for entry in "${PROGRAMS[@]}"; do
        crate="${entry%%:*}"
        echo "[smoke]   -> cargo-build-sbf crates/${crate}/Cargo.toml"
        (cd "${ROOT_DIR}" && cargo-build-sbf \
            --manifest-path "crates/${crate}/Cargo.toml" \
            --sbf-out-dir "${DEPLOY_DIR}")
    done
    if [[ "${RUN_NODE_E2E}" -eq 1 ]]; then
        echo "[smoke] Building dreggference-node binary..."
        (cd "${ROOT_DIR}" && cargo build --release -p dreggference-node --bin dreggference-node)
    fi
fi

for entry in "${PROGRAMS[@]}"; do
    so="${entry##*:}"
    if [[ ! -f "${DEPLOY_DIR}/${so}" ]]; then
        echo "ERROR: Missing compiled SBF binary: ${DEPLOY_DIR}/${so}" >&2
        exit 1
    fi
done

echo "[smoke] Compiled SBF Binary Inventory:"
for entry in "${PROGRAMS[@]}"; do
    so="${entry##*:}"
    path="${DEPLOY_DIR}/${so}"
    sz="$(wc -c < "${path}" | tr -d ' ')"
    sha="$(shasum -a 256 "${path}" | awk '{print $1}')"
    printf "  %-30s  %8s B  sha256=%s\n" "${so}" "${sz}" "${sha}"
done

# Generate fresh localnet keypairs for this smoke run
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
echo "[smoke] Booting solana-test-validator --ledger ${LEDGER_DIR} on ${RPC_URL} (faucet=${FAUCET_PORT})..."
solana-test-validator \
    --ledger "${LEDGER_DIR}" \
    --rpc-port "${RPC_PORT}" \
    --faucet-port "${FAUCET_PORT}" \
    --quiet >"${WORK_DIR}/logs/validator.log" 2>&1 &
VAL_PID=$!
echo "${VAL_PID}" > "${VALIDATOR_PID_FILE}"
echo "[smoke] Validator PID=${VAL_PID} recorded in ${VALIDATOR_PID_FILE}"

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
    sleep 0.5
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

echo "[smoke] Airdropping 100 SOL to localnet authority ${AUTH_PK}..."
for attempt in 1 2 3 4 5; do
    if solana -C "${SOLANA_CFG}" --url "${RPC_URL}" airdrop 100 "${AUTH_PK}" --commitment confirmed >/dev/null 2>&1; then
        break
    fi
    if [[ "${attempt}" -eq 5 ]]; then
        echo "ERROR: Localnet airdrop failed after 5 attempts" >&2
        exit 1
    fi
    sleep 1
done

CORE_PROGRAM_ID=""
COURT_PROGRAM_ID=""
BATCH_PROGRAM_ID=""
DARKFBA_PROGRAM_ID=""
echo "[smoke] Deploying all 4 SBF programs over live JSON-RPC..."
for entry in "${PROGRAMS[@]}"; do
    crate="${entry%%:*}"
    so="${entry##*:}"
    kp="${WORK_DIR}/keys/${crate}-program.json"
    gen_kp "${kp}"
    pid="$(solana-keygen pubkey "${kp}")"
    if [[ "${crate}" == "dreggference-program" ]]; then
        CORE_PROGRAM_ID="${pid}"
    elif [[ "${crate}" == "dreggference-col-dispute" ]]; then
        COURT_PROGRAM_ID="${pid}"
    elif [[ "${crate}" == "dreggference-batch-sumcheck" ]]; then
        BATCH_PROGRAM_ID="${pid}"
    elif [[ "${crate}" == "dreggference-darkfba" ]]; then
        DARKFBA_PROGRAM_ID="${pid}"
    fi
    echo "[smoke] Deploying ${so} -> ${pid}"
    DEPLOY_OUT="$(solana -C "${SOLANA_CFG}" --url "${RPC_URL}" -k "${AUTH_KP}" \
        program deploy "${DEPLOY_DIR}/${so}" \
        --program-id "${kp}" \
        --commitment confirmed 2>&1)"
    echo "${DEPLOY_OUT}"
    echo "[smoke] Verifying via 'solana program show ${pid}':"
    solana -C "${SOLANA_CFG}" --url "${RPC_URL}" program show "${pid}"
done

if [[ "${RUN_NODE_E2E}" -eq 1 ]]; then
    NODE_BIN="${ROOT_DIR}/target/release/dreggference-node"
    if [[ ! -x "${NODE_BIN}" ]]; then
        NODE_BIN="${ROOT_DIR}/target/debug/dreggference-node"
    fi
    if [[ ! -x "${NODE_BIN}" ]]; then
        echo "ERROR: dreggference-node binary not found; re-run without --skip-build" >&2
        exit 1
    fi

    echo "[smoke] Running live multi-process dreggference-node confidential AI flow against ${CORE_PROGRAM_ID}..."
    TREASURY_KP="${WORK_DIR}/keys/treasury.json"
    USER_KP="${WORK_DIR}/keys/user.json"
    WORKER_KP="${WORK_DIR}/keys/worker.json"
    MINT_KP="${WORK_DIR}/keys/dregg-mint.json"
    C0_KP="${WORK_DIR}/keys/custodian-0.json"
    C1_KP="${WORK_DIR}/keys/custodian-1.json"
    C2_KP="${WORK_DIR}/keys/custodian-2.json"
    for kp in "${TREASURY_KP}" "${USER_KP}" "${WORKER_KP}" "${MINT_KP}" "${C0_KP}" "${C1_KP}" "${C2_KP}"; do
        gen_kp "${kp}"
    done

    fund_kp() {
        local kp="$1"
        local sol="$2"
        local pk
        pk="$(solana-keygen pubkey "${kp}")"
        solana -C "${SOLANA_CFG}" --url "${RPC_URL}" -k "${AUTH_KP}" transfer "${pk}" "${sol}" \
            --allow-unfunded-recipient --commitment confirmed >/dev/null
    }
    fund_kp "${TREASURY_KP}" 1
    fund_kp "${USER_KP}" 5
    fund_kp "${WORKER_KP}" 5
    fund_kp "${C0_KP}" 2
    fund_kp "${C1_KP}" 2
    fund_kp "${C2_KP}" 2

    TOKEN_2022_ID="TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
    TREASURY_PK="$(solana-keygen pubkey "${TREASURY_KP}")"
    spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${AUTH_KP}" --program-id "${TOKEN_2022_ID}" \
        create-token --decimals 6 "${MINT_KP}" >/dev/null
    DREGG_MINT="$(solana-keygen pubkey "${MINT_KP}")"
    echo "[smoke] Test Token-2022 \$DREGG mint: ${DREGG_MINT}"

    mint_ata() {
        local owner_kp="$1"
        local tokens="$2"
        local owner_pk
        owner_pk="$(solana-keygen pubkey "${owner_kp}")"
        spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${AUTH_KP}" --program-id "${TOKEN_2022_ID}" \
            create-account "${DREGG_MINT}" --owner "${owner_pk}" >/dev/null
        local ata
        ata="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" \
            address --verbose --token "${DREGG_MINT}" --owner "${owner_pk}" | awk '/Associated token address:/{print $4}')"
        if [[ "${tokens}" -gt 0 ]]; then
            spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${AUTH_KP}" --program-id "${TOKEN_2022_ID}" \
                mint "${DREGG_MINT}" "${tokens}" "${ata}" --mint-authority "${AUTH_KP}" >/dev/null
        fi
        echo "${ata}"
    }

    TREASURY_ATA="$(mint_ata "${TREASURY_KP}" 0)"
    USER_ATA="$(mint_ata "${USER_KP}" 1000)"
    WORKER_ATA="$(mint_ata "${WORKER_KP}" 0)"
    C0_ATA="$(mint_ata "${C0_KP}" 100000)"
    C1_ATA="$(mint_ata "${C1_KP}" 100000)"
    C2_ATA="$(mint_ata "${C2_KP}" 100000)"

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" init-config \
        --keypair "${AUTH_KP}" \
        --dregg-mint "${DREGG_MINT}" \
        --treasury "${TREASURY_PK}" \
        --col-dispute-program "${COURT_PROGRAM_ID}" \
        --batch-sumcheck-program "${BATCH_PROGRAM_ID}" \
        --darkfba-program "${DARKFBA_PROGRAM_ID}" \
        --challenge-window-slots 8 \
        --erasure-window-slots 20 \
        --unbond-slots 100 \
        --min-bond 1000000000 \
        --max-bond-cap 100000000000

    source "${ROOT_DIR}/scripts/bonsai-demo.sh"
    prepare_demo_matrix
    MODEL_ROOT_HEX="${MATRIX_ROOT}"
    echo "[smoke] Registering verified PTQ1_0 model #1 (root=${MODEL_ROOT_HEX})..."

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" register-model \
        --keypair "${AUTH_KP}" \
        --model-id 1 \
        --merkle-root-hex "${MODEL_ROOT_HEX}" \
        --dim-m "${MATRIX_ROWS}" --dim-k 5120 --dim-n 128 --dim-r 128 \
        --creator "${TREASURY_PK}" \
        --royalty-bps 0

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" bond \
        --keypair "${C0_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${C0_ATA}" --amount 50000000000
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" bond \
        --keypair "${C1_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${C1_ATA}" --amount 50000000000
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" bond \
        --keypair "${C2_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${C2_ATA}" --amount 50000000000

    PEER_URLS="http://127.0.0.1:19100,http://127.0.0.1:19101,http://127.0.0.1:19102,http://127.0.0.1:19103"
    echo "[smoke] Precomputing reusable 0-weight Freivalds custodian probes (CPV1, TAU=17) & thin-client hint (TCH1, U=S*W)..."
    for idx in 0 1 2; do
        "${NODE_BIN}" prepare-custodian-probes "${MATRIX_WEIGHTS}" "${MATRIX_ROWS}" 128 "${WORK_DIR}/custodian-${idx}.cpv1"
    done
    "${NODE_BIN}" prepare-matrix-hint "${MATRIX_WEIGHTS}" 128 "${WORK_DIR}/owner.tch1" --lwe-dim 256

    echo "[smoke] Starting 3 zero-weight custodian + 1 worker daemons over HTTP/TCP peer mesh (${PEER_URLS})..."
    for idx in 0 1 2; do
        kp_var="C${idx}_KP"
        port=$((19100 + idx))
        "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" custodian \
            --custodian-probes "${WORK_DIR}/custodian-${idx}.cpv1" \
            --matrix-dir "${MATRIX_PUBLIC}" \
            --state-dir "${WORK_DIR}/custody-${idx}" \
            --keypair "${!kp_var}" \
            --listen "127.0.0.1:${port}" \
            --peer-urls "${PEER_URLS}" \
            --allow-model "1:${MODEL_ROOT_HEX}" \
            --poll-ms 300 >"${WORK_DIR}/logs/custodian-${idx}.log" 2>&1 &
        echo $! > "${WORK_DIR}/pids/custodian-${idx}.pid"
    done

    WORKER_BACKEND_ARGS=(--backend ptq1-matrix "${MATRIX_ARGS[@]}")
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" worker \
        --keypair "${WORKER_KP}" \
        --listen "127.0.0.1:19103" \
        --peer-urls "${PEER_URLS}" \
        --allow-model "1:${MODEL_ROOT_HEX}" \
        "${WORKER_BACKEND_ARGS[@]}" \
        --poll-ms 300 >"${WORK_DIR}/logs/worker.log" 2>&1 &
    echo $! > "${WORK_DIR}/pids/worker.pid"
    sleep 1

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" user submit \
        --keypair "${USER_KP}" \
        --model-id 1 \
        --mode optimistic \
        --known-worker "$(solana-keygen pubkey "${WORKER_KP}")" --masked-matrix-hint "${WORK_DIR}/owner.tch1" "${MATRIX_PUBLIC}" "${WORK_DIR}/output.i64" \
        --prompt-file "${MATRIX_INPUT}" --peer-urls "${PEER_URLS}" --challenge-erasure \
        --payment-mint "${DREGG_MINT}" \
        --payment-ata "${USER_ATA}" \
        --token-program "${TOKEN_2022_ID}" \
        --amount 1000000 \
        --decimals 6 \
        --wait \
        --settle \
        --poll-ms 300 \
        --timeout-secs 90
    python3 - "${MATRIX_INPUT}" "${MATRIX_WEIGHTS}" "${WORK_DIR}/output.i64" <<'PYTHON'
import struct
import sys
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
expected = bytearray()
for start in range(0, len(inputs), 5120):
    row = list(struct.unpack_from("<5120b", inputs, start))
    for col in weights:
        expected.extend(struct.pack("<q", sum(a * b for a, b in zip(row, col, strict=True))))
if output != expected:
    raise SystemExit("recovered thin-client output differs from exact reference integer X * W")
print(f"[smoke] Verified all {len(output) // 8} exact integer X*W cells recovered with 0 B owner/custodian weights!")
PYTHON

    echo "[smoke] Live on-chain protocol status:"
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" status | tee "${WORK_DIR}/logs/final-status.log"
    grep -q "status=Some(Settled).*erasure_resolved=1" "${WORK_DIR}/logs/final-status.log"

    echo "[smoke] Live JSON-RPC getProgramAccounts check on ${CORE_PROGRAM_ID}:"
    RPC_JSON="$(curl -sS "${RPC_URL}" -H 'Content-Type: application/json' \
        -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getProgramAccounts\",\"params\":[\"${CORE_PROGRAM_ID}\",{\"encoding\":\"base64\",\"commitment\":\"confirmed\"}]}")"
    ACCOUNT_COUNT="$(printf '%s' "${RPC_JSON}" | grep -o '"pubkey"' | wc -l | tr -d ' ')"
    echo "[smoke] Confirmed live program-owned PDAs on localhost: ${ACCOUNT_COUNT}"

    echo "[smoke] Final \$DREGG balances (1.000000 escrow -> 0.85 worker / 0.15 custodians / 0 treasury):"
    for label in WORKER TREASURY C0 C1 C2; do
        account_var="${label}_ATA"
        amount="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${!account_var}")"
        case "${label}" in
            WORKER) expected=0.85 ;;
            TREASURY) expected=0 ;;
            *) expected=50000.05 ;;
        esac
        python3 -c 'from decimal import Decimal; import sys; assert Decimal(sys.argv[1]) == Decimal(sys.argv[2]), sys.argv[1:]' "${amount}" "${expected}"
        echo "  ${label}: ${amount}"
    done

fi

echo "[smoke] ALL 4 PROGRAMS DEPLOYED AND LIVE LOCALNET VALIDATOR SMOKE PASSED!"

#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Build and deploy the two zero-alloc SBF programs (dreggference_program.so +
# dreggference_col_dispute.so) to an isolated local solana-test-validator, bond $DREGG,
# open a DRGCHN01 channel, stream multi-prompt Everyday80 HTTP/TCP queries settled in
# 2 Solana txs (100% worker payout / 0% protocol cut in $DREGG), and exercise a live
# 1-trit worker cheat caught pre-decrypt by the HTTP Bounty Watcher & slashed 50/50 via PTJ1.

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
  --deploy-only          Deploy and verify both SBF programs without running live E2E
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
    stop_pid_file "${WORK_DIR}/pids/watcher.pid"
    stop_pid_file "${VALIDATOR_PID_FILE}"
}
trap cleanup EXIT

DEPLOY_DIR="${ROOT_DIR}/target/deploy"
mkdir -p "${DEPLOY_DIR}"

PROGRAMS=(
    "dreggference-program:dreggference_program.so"
    "dreggference-col-dispute:dreggference_col_dispute.so"
)

if [[ "${SKIP_BUILD}" -eq 0 ]]; then
    echo "[smoke] Building both zero-alloc Solana SBF programs with cargo-build-sbf..."
    for entry in "${PROGRAMS[@]}"; do
        crate="${entry%%:*}"
        echo "[smoke]   -> cargo-build-sbf crates/${crate}/Cargo.toml"
        (cd "${ROOT_DIR}" && cargo-build-sbf \
            --manifest-path "crates/${crate}/Cargo.toml" \
            --sbf-out-dir "${DEPLOY_DIR}")
    done
    if [[ "${RUN_NODE_E2E}" -eq 1 ]]; then
        echo "[smoke] Building dreggference-node release binary..."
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

echo "[smoke] Compiled SBF Binary Inventory (2 zero-alloc programs):"
for entry in "${PROGRAMS[@]}"; do
    so="${entry##*:}"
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
echo "[smoke] Deploying both SBF programs over live JSON-RPC..."
for entry in "${PROGRAMS[@]}"; do
    crate="${entry%%:*}"
    so="${entry##*:}"
    kp="${WORK_DIR}/keys/${crate}-program.json"
    gen_kp "${kp}"
    pid="$(solana-keygen pubkey "${kp}")"
    if [[ "${crate}" == "dreggference-program" ]]; then
        CORE_PROGRAM_ID="${pid}"
    else
        COURT_PROGRAM_ID="${pid}"
    fi
    solana -C "${SOLANA_CFG}" --url "${RPC_URL}" -k "${AUTH_KP}" \
        program deploy "${DEPLOY_DIR}/${so}" \
        --program-id "${kp}" \
        --commitment confirmed
    solana -C "${SOLANA_CFG}" --url "${RPC_URL}" program show "${pid}"
done

if [[ "${RUN_NODE_E2E}" -eq 1 ]]; then
    NODE_BIN="${ROOT_DIR}/target/release/dreggference-node"
    if [[ ! -x "${NODE_BIN}" ]]; then
        echo "ERROR: dreggference-node binary not found; re-run without --skip-build" >&2
        exit 1
    fi

    TREASURY_KP="${WORK_DIR}/keys/treasury.json"
    USER_KP="${WORK_DIR}/keys/user.json"
    WORKER_KP="${WORK_DIR}/keys/worker-honest.json"
    CHEAT_KP="${WORK_DIR}/keys/worker-cheat.json"
    WATCHER_KP="${WORK_DIR}/keys/watcher.json"
    MINT_KP="${WORK_DIR}/keys/dregg-mint.json"
    for kp in "${TREASURY_KP}" "${USER_KP}" "${WORKER_KP}" "${CHEAT_KP}" "${WATCHER_KP}" "${MINT_KP}"; do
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
    fund_kp "${WATCHER_KP}" 10

    TOKEN_2022_ID="TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
    TREASURY_PK="$(solana-keygen pubkey "${TREASURY_KP}")"
    WORKER_PK="$(solana-keygen pubkey "${WORKER_KP}")"
    CHEAT_PK="$(solana-keygen pubkey "${CHEAT_KP}")"
    USER_PK="$(solana-keygen pubkey "${USER_KP}")"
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
    WATCHER_ATA="$(mint_ata "${WATCHER_KP}" 0)"

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" init-config \
        --keypair "${AUTH_KP}" \
        --dregg-mint "${DREGG_MINT}" \
        --treasury "${TREASURY_PK}" \
        --col-dispute-program "${COURT_PROGRAM_ID}" \
        --challenge-window-slots 8 \
        --unbond-slots 100 \
        --min-bond 1000000000 \
        --max-bond-cap 100000000000

    source "${ROOT_DIR}/scripts/bonsai-demo.sh"
    prepare_demo_matrix

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" register-model \
        --keypair "${AUTH_KP}" \
        --model-id 1 \
        --merkle-root-hex "${MATRIX_ROOT}" \
        --dim-m "${MATRIX_ROWS}" --dim-k 5120 --dim-n 128 \
        --creator "${TREASURY_PK}" \
        --royalty-bps 0

    echo "[smoke] Bonding honest worker and adversarial worker with 50,000 \$DREGG each..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" bond \
        --keypair "${WORKER_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${WORKER_ATA}" --amount 50000000000
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" bond \
        --keypair "${CHEAT_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${CHEAT_ATA}" --amount 50000000000

    WORKER_PORT=$((RPC_PORT + 10301))
    WATCHER_PORT=$((RPC_PORT + 10302))
    CHEAT_PORT=$((RPC_PORT + 10303))

    echo "[smoke] Starting honest HTTP worker (Everyday80 StreamReinsPIRe default) on 127.0.0.1:${WORKER_PORT}..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" serve \
        --listen "127.0.0.1:${WORKER_PORT}" \
        --weights "${MATRIX_WEIGHTS}" \
        --keypair "${WORKER_KP}" \
        --model-id 1 --dim-k 5120 --dim-n 128 --max-rows 1 \
        --security 80 --fee 100000 >"${WORK_DIR}/logs/worker-honest.log" 2>&1 &
    echo $! > "${WORK_DIR}/pids/worker-honest.pid"

    echo "[smoke] Starting HTTP Bounty Watcher on 127.0.0.1:${WATCHER_PORT}..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" watcher \
        --listen "127.0.0.1:${WATCHER_PORT}" \
        --weights "${MATRIX_WEIGHTS}" \
        --keypair "${WATCHER_KP}" \
        --col-dispute-program "${COURT_PROGRAM_ID}" \
        --model-id 1 --dim-k 5120 --dim-n 128 \
        --watcher-dregg "${WATCHER_ATA}" \
        --treasury-dregg "${TREASURY_ATA}" >"${WORK_DIR}/logs/watcher.log" 2>&1 &
    echo $! > "${WORK_DIR}/pids/watcher.pid"

    for port in "${WORKER_PORT}" "${WATCHER_PORT}"; do
        for _ in $(seq 1 40); do
            if curl -sf "http://127.0.0.1:${port}/health" >/dev/null 2>&1; then
                break
            fi
            sleep 0.25
        done
        curl -sf "http://127.0.0.1:${port}/health" >/dev/null
    done

    # Part 1: Open DRGCHN01 channel in $DREGG (tx #1), stream 3 Everyday80 HTTP queries, close (tx #2).
    echo "[smoke] Opening DRGCHN01 \$DREGG channel (tx #1 of 2)..."
    OPEN_OUT="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-channel \
        --keypair "${USER_KP}" --worker "${WORKER_PK}" --model-id 1 \
        --deposit 1000000 --payment-mint "${DREGG_MINT}" --owner-ata "${USER_ATA}" \
        --token-program "${TOKEN_2022_ID}" --decimals 6)"
    echo "${OPEN_OUT}"
    CH_PDA="$(printf '%s' "${OPEN_OUT}" | sed -n 's/.*channel=\([^ ]*\).*/\1/p')"
    CH_NONCE="$(printf '%s' "${OPEN_OUT}" | sed -n 's/.*nonce=\([^ ]*\).*/\1/p')"

    echo "[smoke] Exporting signed Everyday80 DRGSKT02 zero-weight sketch bundle..."
    "${NODE_BIN}" export-sketch \
        --weights "${MATRIX_WEIGHTS}" --dim-k 5120 --dim-n 128 \
        --model-id 1 --security 80 --sign-keypair "${AUTH_KP}" \
        --out "${WORK_DIR}/model.sketch"

    echo "[smoke] Streaming 3 Everyday80 DRGBIN01 b*-only queries (Tier M mobile, --sketch, 0 B weights on client!) & closing channel (tx #2 of 2)..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" query \
        --worker "http://127.0.0.1:${WORKER_PORT}" \
        --watcher "http://127.0.0.1:${WATCHER_PORT}" \
        --channel "${CH_PDA}" \
        --owner "${USER_PK}" \
        --keypair "${USER_KP}" \
        --client-tier mobile --transport bin --spec-batch \
        --mode stream --security 80 \
        --sketch "${WORK_DIR}/model.sketch" \
        --input "${MATRIX_INPUT}" \
        --prompts 3 --max-fee 100000 \
        --out "${WORK_DIR}/output.i64" \
        --close-nonce "${CH_NONCE}"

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
    echo "[smoke] Post-channel balances: worker=${WORKER_BAL} \$DREGG (expected 0.3), treasury=${TREAS_BAL} \$DREGG (expected 0)"
    python3 -c 'from decimal import Decimal; import sys; assert Decimal(sys.argv[1]) == Decimal("0.3") and Decimal(sys.argv[2]) == Decimal("0")' "${WORKER_BAL}" "${TREAS_BAL}"

    # Part 2: Live 1-trit worker cheat caught pre-decrypt & slashed 50/50 by HTTP Bounty Watcher via PTJ1!
    echo "[smoke] Starting cheating HTTP worker (--cheat-cell 0:17) on 127.0.0.1:${CHEAT_PORT}..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" serve \
        --listen "127.0.0.1:${CHEAT_PORT}" \
        --weights "${MATRIX_WEIGHTS}" \
        --keypair "${CHEAT_KP}" \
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

    CHEAT_OPEN="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-channel \
        --keypair "${USER_KP}" --worker "${CHEAT_PK}" --model-id 1 --deposit 1000000)"
    echo "${CHEAT_OPEN}"
    CHEAT_CH="$(printf '%s' "${CHEAT_OPEN}" | sed -n 's/.*channel=\([^ ]*\).*/\1/p')"

    echo "[smoke] Part 2a: Querying cheating worker as Tier P browser (--sketch only, 0 B weights, DRGBIN01 b*-only) -> asserts 0 sk reads & 0 payment signed..."
    if "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" query \
        --worker "http://127.0.0.1:${CHEAT_PORT}" \
        --channel "${CHEAT_CH}" \
        --keypair "${USER_KP}" \
        --client-tier browser --transport bin \
        --mode stream --security 80 \
        --sketch "${WORK_DIR}/model.sketch" \
        --input "${MATRIX_INPUT}" \
        --prompts 1 --max-fee 100000 >"${WORK_DIR}/logs/stream-reject.log" 2>&1; then
        echo "[smoke] ERROR: cheating stream response was not rejected!" >&2
        exit 1
    fi
    grep -q "0 sk reads, 0 payment signed, sketch retired" "${WORK_DIR}/logs/stream-reject.log"
    echo "[smoke] Verified StreamReinsPIRe pre-decrypt rejection (0 sk reads, 0 payment signed, sketch retired)!"

    CHEAT_OPEN_TCH1="$("${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" open-channel \
        --keypair "${USER_KP}" --worker "${CHEAT_PK}" --model-id 1 --deposit 1000000)"
    CHEAT_CH_TCH1="$(printf '%s' "${CHEAT_OPEN_TCH1}" | sed -n 's/.*channel=\([^ ]*\).*/\1/p')"

    echo "[smoke] Part 2b: Querying cheating worker in --mode tch1 -> pre-decrypt Unsettled -> HTTP Watcher slashes 50/50 via PTJ1..."
    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" query \
        --worker "http://127.0.0.1:${CHEAT_PORT}" \
        --watcher "http://127.0.0.1:${WATCHER_PORT}" \
        --channel "${CHEAT_CH_TCH1}" \
        --keypair "${USER_KP}" \
        --transport bin \
        --mode tch1 --security 80 \
        --weights "${MATRIX_WEIGHTS}" \
        --input "${MATRIX_INPUT}" \
        --prompts 1 --max-fee 100000

    WATCHER_BAL="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${WATCHER_ATA}")"
    TREAS_POST="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${TREASURY_ATA}")"
    echo "[smoke] Post-slash \$DREGG balances: watcher_bounty=${WATCHER_BAL} (expected 12500), treasury=${TREAS_POST} (expected 12500)"
    python3 -c 'from decimal import Decimal; import sys; assert Decimal(sys.argv[1]) == Decimal("12500") and Decimal(sys.argv[2]) == Decimal("12500")' "${WATCHER_BAL}" "${TREAS_POST}"

    "${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${CORE_PROGRAM_ID}" status
fi

echo "[smoke] BOTH ZERO-ALLOC SBF PROGRAMS DEPLOYED, 2-TX DRGCHN01 CHANNEL SETTLED, AND LIVE 1-TRIT CHEAT SLASHED 50/50!"

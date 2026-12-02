#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# End-to-end bootstrap & live confidential inference demo for `dreggference` on:
#   - localnet (`solana-test-validator` @ http://127.0.0.1:8899)
#   - Solana devnet (`https://api.devnet.solana.com`)
#
# Strictly forbids Solana mainnet-beta. All background processes are tracked by PID file
# and stopped cleanly by PID file on exit.

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${HOME}/.local/share/solana/install/active_release/bin:${PATH}"

CLUSTER="localnet"
RPC_URL=""
WORK_DIR=""
PROMPT_TEXT="Confidential prompt: summarize confidential risk posture without exposing inputs."
MODE="optimistic"
CHALLENGE_ERASURE=0
KEEP_RUNNING=0
START_VALIDATOR=1
AUTHORITY_KEYPAIR=""

usage() {
    cat <<'EOF'
Usage: scripts/devnet-bootstrap.sh [OPTIONS]

Options:
  --cluster <localnet|devnet>   Target cluster (default: localnet; mainnet strictly forbidden)
  --rpc-url <URL>               Override RPC URL (default: http://127.0.0.1:8899 or https://api.devnet.solana.com)
  --work-dir <DIR>              Directory for generated keypairs, logs, PID files, and peer bus
  --authority <KEYPAIR.json>    Use an existing funded authority keypair (recommended for devnet)
  --prompt <TEXT>               Confidential prompt plaintext to encrypt and submit
  --mode <optimistic|eager-pq-vfhe>
                                Job mode (default: optimistic)
  --challenge-erasure           Issue a live ErasureChallenge and verify the 1,072 B 3-custodian
                                Ed25519-attested ErasureReceipt on-chain before settlement
  --no-start-validator          On localnet, connect to an already-running solana-test-validator
  --keep-running                Leave daemons (and local validator) running after demo completes
  -h, --help                    Show this help
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --cluster) CLUSTER="$2"; shift 2 ;;
        --rpc-url) RPC_URL="$2"; shift 2 ;;
        --work-dir) WORK_DIR="$2"; shift 2 ;;
        --authority) AUTHORITY_KEYPAIR="$2"; shift 2 ;;
        --prompt) PROMPT_TEXT="$2"; shift 2 ;;
        --mode) MODE="$2"; shift 2 ;;
        --challenge-erasure) CHALLENGE_ERASURE=1; shift ;;
        --no-start-validator) START_VALIDATOR=0; shift ;;
        --keep-running) KEEP_RUNNING=1; shift ;;
        -h|--help) usage; exit 0 ;;
        *) echo "Unknown argument: $1" >&2; usage; exit 2 ;;
    esac
done

case "${CLUSTER}" in
    localnet)
        RPC_URL="${RPC_URL:-http://127.0.0.1:8899}"
        ;;
    devnet)
        RPC_URL="${RPC_URL:-https://api.devnet.solana.com}"
        START_VALIDATOR=0
        ;;
    *)
        echo "ERROR: Unsupported cluster '${CLUSTER}'. Only 'localnet' and 'devnet' are allowed (mainnet is strictly forbidden)." >&2
        exit 1
        ;;
esac

RPC_LOWER="$(printf '%s' "${RPC_URL}" | tr '[:upper:]' '[:lower:]')"
if [[ "${RPC_LOWER}" == *mainnet* ]]; then
    echo "ERROR: Refusing to target mainnet RPC URL: ${RPC_URL}" >&2
    exit 1
fi

for bin in solana solana-keygen spl-token; do
    if ! command -v "${bin}" >/dev/null 2>&1; then
        echo "ERROR: Required CLI '${bin}' not found in PATH." >&2
        exit 1
    fi
done

if [[ -z "${WORK_DIR}" ]]; then
    WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/dreggference-${CLUSTER}.XXXXXX")"
else
    mkdir -p "${WORK_DIR}"
fi
mkdir -p "${WORK_DIR}/keys" "${WORK_DIR}/pids" "${WORK_DIR}/logs" "${WORK_DIR}/peer-bus"

cleanup() {
    if [[ "${KEEP_RUNNING}" -eq 1 ]]; then
        echo "[bootstrap] --keep-running set; PID files retained in ${WORK_DIR}/pids"
        return
    fi
    # Stop daemons before stopping the local validator so RPC shutdown is spotless.
    for pf in "${WORK_DIR}"/pids/worker.pid "${WORK_DIR}"/pids/custodian-*.pid "${WORK_DIR}"/pids/validator.pid; do
        [[ -f "${pf}" ]] || continue
        pid="$(cat "${pf}")"
        if [[ -n "${pid}" ]] && kill -0 "${pid}" 2>/dev/null; then
            kill "${pid}" 2>/dev/null || true
            for _ in 1 2 3 4 5; do
                kill -0 "${pid}" 2>/dev/null || break
                sleep 0.2
            done
        fi
        rm -f "${pf}"
    done
}
trap cleanup EXIT

SO_PATH="${ROOT_DIR}/target/deploy/dreggference_program.so"
if [[ ! -f "${SO_PATH}" ]]; then
    echo "[bootstrap] Building SBF program (${SO_PATH})..."
    (cd "${ROOT_DIR}" && cargo-build-sbf --manifest-path crates/dreggference-program/Cargo.toml --sbf-out-dir target/deploy)
fi

NODE_BIN="${ROOT_DIR}/target/release/dreggference-node"
if [[ ! -x "${NODE_BIN}" ]]; then
    NODE_BIN="${ROOT_DIR}/target/debug/dreggference-node"
fi
if [[ ! -x "${NODE_BIN}" ]]; then
    echo "[bootstrap] Building dreggference-node binary..."
    (cd "${ROOT_DIR}" && cargo build -p dreggference-node --bin dreggference-node)
    NODE_BIN="${ROOT_DIR}/target/debug/dreggference-node"
fi

gen_kp() {
    local dst="$1"
    if [[ ! -f "${dst}" ]]; then
        solana-keygen new --no-bip39-passphrase --silent --outfile "${dst}"
    fi
}

if [[ -n "${AUTHORITY_KEYPAIR}" ]]; then
    AUTH_KP="${AUTHORITY_KEYPAIR}"
else
    AUTH_KP="${WORK_DIR}/keys/authority.json"
    gen_kp "${AUTH_KP}"
fi
PROG_KP="${WORK_DIR}/keys/program.json"
TREASURY_KP="${WORK_DIR}/keys/treasury.json"
USER_KP="${WORK_DIR}/keys/user.json"
WORKER_KP="${WORK_DIR}/keys/worker.json"
MINT_KP="${WORK_DIR}/keys/dregg-mint.json"
C0_KP="${WORK_DIR}/keys/custodian-0.json"
C1_KP="${WORK_DIR}/keys/custodian-1.json"
C2_KP="${WORK_DIR}/keys/custodian-2.json"

for kp in "${PROG_KP}" "${TREASURY_KP}" "${USER_KP}" "${WORKER_KP}" "${MINT_KP}" "${C0_KP}" "${C1_KP}" "${C2_KP}"; do
    gen_kp "${kp}"
done

SOLANA_CFG="${WORK_DIR}/solana-cli-config.yml"
solana -C "${SOLANA_CFG}" config set \
    --url "${RPC_URL}" \
    --keypair "${AUTH_KP}" \
    --commitment confirmed >/dev/null

AUTH_PK="$(solana-keygen pubkey "${AUTH_KP}")"

if [[ "${CLUSTER}" == "localnet" && "${START_VALIDATOR}" -eq 1 ]]; then
    echo "[bootstrap] Starting solana-test-validator (ledger: ${WORK_DIR}/ledger)..."
    solana-test-validator \
        --reset \
        --ledger "${WORK_DIR}/ledger" \
        --rpc-port 8899 \
        --quiet >"${WORK_DIR}/logs/validator.log" 2>&1 &
    echo $! > "${WORK_DIR}/pids/validator.pid"
    for _ in $(seq 1 60); do
        SLOT_RAW="$(solana -C "${SOLANA_CFG}" --url "${RPC_URL}" slot 2>/dev/null || true)"
        if [[ "${SLOT_RAW}" =~ ^[0-9]+$ && "${SLOT_RAW}" -ge 2 ]]; then
            break
        fi
        sleep 0.5
    done
    solana -C "${SOLANA_CFG}" --url "${RPC_URL}" slot >/dev/null
fi

if [[ "${CLUSTER}" == "localnet" ]]; then
    for attempt in 1 2 3 4 5; do
        if solana -C "${SOLANA_CFG}" --url "${RPC_URL}" airdrop 50 "${AUTH_PK}" --commitment confirmed >/dev/null 2>&1; then
            break
        fi
        if [[ "${attempt}" -eq 5 ]]; then
            echo "ERROR: localnet airdrop to authority failed after 5 attempts" >&2
            exit 1
        fi
        sleep 1
    done
fi

fund_keypair() {
    local kp="$1"
    local sol="$2"
    local pk
    pk="$(solana-keygen pubkey "${kp}")"
    solana -C "${SOLANA_CFG}" --url "${RPC_URL}" -k "${AUTH_KP}" transfer "${pk}" "${sol}" \
        --allow-unfunded-recipient --commitment confirmed >/dev/null
}

fund_keypair "${TREASURY_KP}" 1
fund_keypair "${USER_KP}" 5
fund_keypair "${WORKER_KP}" 5
fund_keypair "${C0_KP}" 2
fund_keypair "${C1_KP}" 2
fund_keypair "${C2_KP}" 2

echo "[bootstrap] Deploying dreggference_program.so to ${CLUSTER} (${RPC_URL})..."
solana -C "${SOLANA_CFG}" --url "${RPC_URL}" -k "${AUTH_KP}" program deploy "${SO_PATH}" \
    --program-id "${PROG_KP}" \
    --commitment confirmed

PROGRAM_ID="$(solana-keygen pubkey "${PROG_KP}")"
TREASURY_PK="$(solana-keygen pubkey "${TREASURY_KP}")"
TOKEN_2022_ID="TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"

echo "[bootstrap] Creating Token-2022 test \$DREGG mint..."
spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${AUTH_KP}" --program-id "${TOKEN_2022_ID}" \
    create-token --decimals 6 "${MINT_KP}" >/dev/null
DREGG_MINT="$(solana-keygen pubkey "${MINT_KP}")"

mint_and_ata() {
    local owner_kp="$1"
    local tokens="$2"
    local owner_pk
    owner_pk="$(solana-keygen pubkey "${owner_kp}")"
    spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${AUTH_KP}" --program-id "${TOKEN_2022_ID}" \
        create-account "${DREGG_MINT}" --owner "${owner_pk}" >/dev/null
    local ata
    ata="$(spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" \
        address --verbose --token "${DREGG_MINT}" --owner "${owner_pk}" | awk '/Associated token address:/{print $4}')"
    if [[ -z "${ata}" ]]; then
        echo "ERROR: failed to derive ATA for ${owner_pk}" >&2
        exit 1
    fi
    if [[ "${tokens}" -gt 0 ]]; then
        spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --fee-payer "${AUTH_KP}" --program-id "${TOKEN_2022_ID}" \
            mint "${DREGG_MINT}" "${tokens}" "${ata}" --mint-authority "${AUTH_KP}" >/dev/null
    fi
    echo "${ata}"
}

TREASURY_ATA="$(mint_and_ata "${TREASURY_KP}" 0)"
USER_ATA="$(mint_and_ata "${USER_KP}" 1000)"
WORKER_ATA="$(mint_and_ata "${WORKER_KP}" 0)"
C0_ATA="$(mint_and_ata "${C0_KP}" 100000)"
C1_ATA="$(mint_and_ata "${C1_KP}" 100000)"
C2_ATA="$(mint_and_ata "${C2_KP}" 100000)"

echo "[bootstrap] Program ID: ${PROGRAM_ID}"
echo "[bootstrap] Test \$DREGG Mint (Token-2022): ${DREGG_MINT}"

echo "[bootstrap] Initializing ProtocolConfig & Model #1..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" init-config \
    --keypair "${AUTH_KP}" \
    --dregg-mint "${DREGG_MINT}" \
    --treasury "${TREASURY_PK}" \
    --challenge-window-slots 16 \
    --erasure-window-slots 30 \
    --unbond-slots 100 \
    --min-bond 1000000000 \
    --max-bond-cap 100000000000

"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" register-model \
    --keypair "${AUTH_KP}" \
    --model-id 1 \
    --creator "${TREASURY_PK}" \
    --royalty-bps 0

echo "[bootstrap] Bonding 3 Token-2022 \$DREGG custodians..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" bond \
    --keypair "${C0_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${C0_ATA}" --amount 50000000000
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" bond \
    --keypair "${C1_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${C1_ATA}" --amount 50000000000
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" bond \
    --keypair "${C2_KP}" --dregg-mint "${DREGG_MINT}" --operator-ata "${C2_ATA}" --amount 50000000000

echo "[bootstrap] Starting 3 custodian daemons + 1 permissionless worker daemon over HTTP peer mesh (127.0.0.1:9100..9102)..."
MODEL1_ROOT_HEX="abababababababababababababababababababababababababababababababab"
PEER_BASE_PORT="${DREGG_PEER_BASE_PORT:-9100}"
P0="http://127.0.0.1:${PEER_BASE_PORT}"
P1="http://127.0.0.1:$((PEER_BASE_PORT + 1))"
P2="http://127.0.0.1:$((PEER_BASE_PORT + 2))"

"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" custodian \
    --keypair "${C0_KP}" \
    --listen "127.0.0.1:${PEER_BASE_PORT}" \
    --peer-urls "${P1},${P2}" \
    --allow-model "1:${MODEL1_ROOT_HEX}" \
    --poll-ms 300 >"${WORK_DIR}/logs/custodian-0.log" 2>&1 &
echo $! > "${WORK_DIR}/pids/custodian-0.pid"

"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" custodian \
    --keypair "${C1_KP}" \
    --listen "127.0.0.1:$((PEER_BASE_PORT + 1))" \
    --peer-urls "${P0},${P2}" \
    --allow-model "1:${MODEL1_ROOT_HEX}" \
    --poll-ms 300 >"${WORK_DIR}/logs/custodian-1.log" 2>&1 &
echo $! > "${WORK_DIR}/pids/custodian-1.pid"

"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" custodian \
    --keypair "${C2_KP}" \
    --listen "127.0.0.1:$((PEER_BASE_PORT + 2))" \
    --peer-urls "${P0},${P1}" \
    --allow-model "1:${MODEL1_ROOT_HEX}" \
    --poll-ms 300 >"${WORK_DIR}/logs/custodian-2.log" 2>&1 &
echo $! > "${WORK_DIR}/pids/custodian-2.pid"

WORKER_EXTRA=()
if [[ -n "${DREGG_LLAMA_BIN:-}" && -n "${DREGG_LLAMA_MODEL:-}" ]]; then
    WORKER_EXTRA+=(--backend llama-dark-pouw --backend-cmd "${DREGG_LLAMA_BIN}" --model-path "${DREGG_LLAMA_MODEL}")
    if [[ -n "${DREGG_DARK_POUW_HOOK:-}" ]]; then
        WORKER_EXTRA+=(--dark-pouw-hook "${DREGG_DARK_POUW_HOOK}")
    fi
else
    echo "[bootstrap] NOTE: DREGG_LLAMA_BIN/DREGG_LLAMA_MODEL unset; launching non-LLM CI harness (--backend mock-echo --allow-mock-echo)"
    WORKER_EXTRA+=(--backend mock-echo --allow-mock-echo)
fi
if [[ "${MODE}" == "eager-pq-vfhe" ]]; then
    WORKER_EXTRA+=(--vfhe-proof "${ROOT_DIR}/tests/fixtures/ring71_outer_lab_r1.bin")
fi

"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" worker \
    --keypair "${WORKER_KP}" \
    --peer-urls "${P0},${P1},${P2}" \
    --allow-model "1:${MODEL1_ROOT_HEX}" \
    --poll-ms 300 \
    "${WORKER_EXTRA[@]}" >"${WORK_DIR}/logs/worker.log" 2>&1 &
echo $! > "${WORK_DIR}/pids/worker.pid"

USER_EXTRA=()
if [[ "${CHALLENGE_ERASURE}" -eq 1 && "${MODE}" == "optimistic" ]]; then
    USER_EXTRA+=(--challenge-erasure --erasure-realm 42 --erasure-episode 0)
fi

echo "[bootstrap] Submitting live encrypted prompt (mode=${MODE}, challenge_erasure=${CHALLENGE_ERASURE}) and awaiting decrypted response + settlement..."
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" user submit \
    --keypair "${USER_KP}" \
    --model-id 1 \
    --mode "${MODE}" \
    --prompt "${PROMPT_TEXT}" \
    --payment-mint "${DREGG_MINT}" \
    --payment-ata "${USER_ATA}" \
    --token-program "${TOKEN_2022_ID}" \
    --amount 1000000 \
    --decimals 6 \
    --wait \
    "${USER_EXTRA[@]}" \
    --settle \
    --poll-ms 300 \
    --timeout-secs 90

echo "[bootstrap] Final on-chain status:"
"${NODE_BIN}" --rpc-url "${RPC_URL}" --program-id "${PROGRAM_ID}" status

echo "[bootstrap] Worker ATA balance (received 85% in \$DREGG, 0% treasury surcharge):"
spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${WORKER_ATA}"
echo "[bootstrap] Treasury ATA balance (0 in \$DREGG payment mode):"
spl-token -C "${SOLANA_CFG}" --url "${RPC_URL}" --program-id "${TOKEN_2022_ID}" balance --address "${TREASURY_ATA}"
echo "[bootstrap] Logs stored in: ${WORK_DIR}/logs"

# SPDX-License-Identifier: Apache-2.0 OR MIT
# Sourced by the local validator smoke and bootstrap scripts.
prepare_demo_matrix() {
    local fixtures="${ROOT_DIR}/crates/dreggference-col-dispute/tests/fixtures"
    MATRIX_WEIGHTS="${WORK_DIR}/weights.ptq1"
    MATRIX_PUBLIC="${WORK_DIR}/matrix-public"
    MATRIX_INPUT="${PROMPT_FILE:-${fixtures}/bonsai_rows.i40}"
    MATRIX_ROOT=a206e2111db5a7d80d4079f1a390ab488615d92bd3765a6a3bb655b586190dc8
    mkdir -p "${MATRIX_PUBLIC}"
    python3 - "${fixtures}/bonsai_tiles.bin" "${MATRIX_WEIGHTS}" <<'PY'
import sys
from pathlib import Path

records = Path(sys.argv[1]).read_bytes()
assert len(records) == 40 * 4160
Path(sys.argv[2]).write_bytes(b"".join(records[i:i + 3712] for i in range(0, len(records), 4160)))
PY
    local size
    size="$(wc -c < "${MATRIX_INPUT}")"
    if (( size == 0 || size % 25600 != 0 )); then
        echo "Masked-matrix input requires complete rows of 5120 signed little-endian i40 values." >&2
        return 1
    fi
    MATRIX_ROWS=$((size / 25600))
    MATRIX_ARGS=(--model-path "${MATRIX_WEIGHTS}" --matrix-dir "${MATRIX_PUBLIC}" --matrix-rows "${MATRIX_ROWS}" --matrix-cols 128)
}

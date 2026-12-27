#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Execute the same registrations and encoders used for the paper tables.
set -euo pipefail
exec python3 -B "$(dirname "$0")/check.py" --lean-only "$@"

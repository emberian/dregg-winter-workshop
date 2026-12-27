#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Install from the workshop checkout on one lb host. Re-run after the pool's daily restart.
set -eu
cd "$(dirname "$0")"
host=${1:?give one lb host}
case "$host" in dregg-burst-[12357]) ;; *) echo "expected an lb pool host" >&2; exit 2;; esac
COPYFILE_DISABLE=1 tar -cf - rust_look{,_pool}.py | ssh -o BatchMode=yes "$host" '
  set -eu
  export HOME=/root PATH=/root/.cargo/bin:$PATH
  cd /srv/ws/dww/current
  test "$(df --output=avail -B1 . | tail -1)" -ge 50000000000
  rustup component add rust-analyzer rust-src
  install -d -m 700 /usr/local/lib/dww-look
  cd /usr/local/lib/dww-look
  install -d -m 700 next
  tar -C next -xf -
  mv next/rust_look*.py .
  systemctl set-property --runtime lblook.slice CPUWeight=500 MemoryMax=7600M MemorySwapMax=0
  if systemctl is-active -q dww-look.service; then
    echo "Already running. Query code updates live, supervisor on next start."
    exit 0
  fi
  systemd-run --collect --unit=dww-look --slice=lblook.slice --property=RuntimeDirectory=dww-look \
    --property=RuntimeDirectoryMode=0700 --property=RuntimeMaxSec=16h --property=CPUQuota=600% \
    --property=Restart=on-failure --property=RestartSec=20s --property=UMask=0077 \
    --setenv=HOME=/root --setenv=PATH="$PATH" /usr/bin/python3 -B /usr/local/lib/dww-look/rust_look_pool.py serve
'

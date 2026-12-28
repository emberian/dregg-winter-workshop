#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# From dreggference/web in the retained batch. The gates share one build.
set -euo pipefail
: "${BROWSER_STAGE:?}" "${BROWSER_TOOLS:?}" "${CARGO_TARGET_DIR:?}" "${SOURCE_REPO:?}" "${SOURCE_COMMIT:?}"
[[ "$SOURCE_COMMIT" =~ ^[0-9a-f]{40}$ ]]
root=$(cd ../.. && pwd)
tools=$(realpath "$BROWSER_TOOLS")
export NODE_PATH="$tools/node_modules" PLAYWRIGHT="$tools/node_modules/playwright/index.mjs"
if [[ -d "$tools/browsers" ]]; then export PLAYWRIGHT_BROWSERS_PATH="$tools/browsers"; fi
if [[ -f "$tools/fonts.conf" ]]; then export FONTCONFIG_FILE="$tools/fonts.conf"; fi
export LD_LIBRARY_PATH="$tools/host/usr/lib/x86_64-linux-gnu:$tools/host/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export WEB_BUILD_TOOLS=1 BINARYEN_CORES=4 CARGO_BUILD_JOBS=4
mkdir -p "$CARGO_TARGET_DIR" "$BROWSER_STAGE"
# Both the Rust toolchains and Cargo's outputs are shared across batches. Only the
# staging directory is per snapshot. Never write through its source hard links.
page="$BROWSER_STAGE/site/dreggference/web"
(
  flock 9
  if [[ ! -f "$page/dist/index.html" ]]; then
    stage=$(mktemp -d "$BROWSER_STAGE/build.XXXXXXXX")
    VITE_SOLANA2_NODE=node node scripts/check-build.mjs --stage "$stage"
    mv -T "$stage" "$BROWSER_STAGE/site"
  fi
) 9>"$CARGO_TARGET_DIR/page.lock"
cd "$page"
# A shallow batch repository may lack origin/main. A changed file or an
# unresolvable revision is always fatal, even when the build itself succeeded.
for stamp in "$(node scripts/commit.mjs)" "$(cat src/wasm/COMMIT)"; do
  echo "browser build $stamp"
  [[ "$stamp" == "$SOURCE_COMMIT" || "$stamp" == "$SOURCE_COMMIT, which is not on the public main" ]] || exit 1
done
case "$1" in
  scripts/visitor.mjs|scripts/demo-journeys.test.mjs|scripts/stranger-proof-trade-walk.mjs|scripts/portfolio-walk.mjs|scripts/launch-walk.mjs)
    : "${SOLANA_SQUARED_SBF_SO:?}"
    test -s "$SOLANA_SQUARED_SBF_SO"
    export SOLANA_SQUARED_BIN="$BROWSER_STAGE/solana-squared"
    (
      flock 9
      cd "$root"
      node dreggference/web/scripts/cargo-cache.mjs "$CARGO_TARGET_DIR"
      SSQ_COMMIT="$SOURCE_COMMIT" CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
        cargo build --locked --release -p solana-squared-node --bin solana-squared
      # The other gate of this stage may be running the copy, which a write cannot open ("Text file busy"): a new one takes its name.
      if ! cmp -s "$CARGO_TARGET_DIR/release/solana-squared" "$SOLANA_SQUARED_BIN"; then
        cp "$CARGO_TARGET_DIR/release/solana-squared" "$SOLANA_SQUARED_BIN.new"
        mv -f "$SOLANA_SQUARED_BIN.new" "$SOLANA_SQUARED_BIN"
      fi
    ) 9>"$CARGO_TARGET_DIR/node.lock"
    if [[ "$1" == scripts/portfolio-walk.mjs ]]; then
      # The portfolio row installs its own bearer feed before genesis.
      # It cannot use the already running demo network.
      export DEMO_ONLY=portfolio
      exec node --test --test-reporter=spec --test-name-pattern='^portfolio:' scripts/demo-journeys.test.mjs
    fi
    if [[ "$1" == scripts/stranger-proof-trade-walk.mjs ]]; then
      exec node "$root/scripts/browser-network.mjs" --markets --faulty-l1 node "$1"
    fi
    # One prover, as a small network has it: nobody may wait for the proof of another's name.
    if [[ "$1" == scripts/visitor.mjs ]]; then exec node "$root/scripts/browser-network.mjs" --bounty node "$1"; fi
    if [[ "$1" == scripts/launch-walk.mjs ]]; then exec node "$root/scripts/browser-network.mjs" node "$1"; fi
    if [[ "${DEMO_ONLY:-}" == shared_book ]]; then
      # The walk prices against the initial pool and creates the first offer.
      # A background maker would add unrelated orders and change the quote.
      exec node "$root/scripts/browser-network.mjs" --no-maker node --test --test-reporter=spec --test-name-pattern='^shared_book:' "$1"
    fi
    # The row of the bounty takes the treasury that a network begins with.
    if [[ ",${DEMO_ONLY:-}," == *,bounty,* ]]; then exec node "$root/scripts/browser-network.mjs" --bounty node --test --test-reporter=spec "$1"; fi
    exec node "$root/scripts/browser-network.mjs" node --test --test-reporter=spec "$1" ;;
  scripts/ledger-payment-check.mjs)
    (
      flock 9
      cd "$root"
      node dreggference/web/scripts/cargo-cache.mjs "$CARGO_TARGET_DIR"
      export SSQ_COMMIT="$SOURCE_COMMIT" LEDGER_WEB="$page"
      export CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
      cargo test --locked --release -p solana-squared-node --test ledger_payment \
        child_payment_in_chromium -- --ignored --exact --nocapture \
        | tee "$BROWSER_STAGE/ledger-payment.log"
    ) 9>"$CARGO_TARGET_DIR/node.lock"
    grep -q '^test result: ok. 1 passed;' "$BROWSER_STAGE/ledger-payment.log"
    echo 'ledger-payment pass 1' ;;
  scripts/frozen-network.mjs)
    : "${SOLANA_SQUARED_SBF_SO:?}" "${DSIG_SOLANA_SBF_SO:?}"
    test -s "$SOLANA_SQUARED_SBF_SO"
    test -s "$DSIG_SOLANA_SBF_SO"
    (
      flock 9
      cd "$root"
      node dreggference/web/scripts/cargo-cache.mjs "$CARGO_TARGET_DIR"
      export SSQ_COMMIT="$SOURCE_COMMIT" FROZEN_WEB="$page"
      export CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
      cargo test --locked --release -p solana-squared-node --test multi_node_e2e \
        frozen_browser::passkey_leaves_the_proved_network -- --ignored --exact --nocapture \
        | tee "$BROWSER_STAGE/frozen-network.log"
    ) 9>"$CARGO_TARGET_DIR/node.lock"
    grep -q '^test result: ok. 1 passed;' "$BROWSER_STAGE/frozen-network.log"
    echo 'frozen-network pass 1' ;;
  scripts/frozen-escape-journey.mjs)
    # A passkey takes SOL, a bridged token and private notes out of a frozen vault, first with one light client left and then with no node.
    : "${DSIG_SOLANA_SBF_SO:?}"
    test -s "$DSIG_SOLANA_SBF_SO"
    (
      flock 9
      cd "$root"
      node dreggference/web/scripts/cargo-cache.mjs "$CARGO_TARGET_DIR"
      SSQ_COMMIT="$SOURCE_COMMIT" CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
        cargo build --locked --release -p solana-squared-node --bin solana-squared --example frozen_escape_stage
      cp "$CARGO_TARGET_DIR/release/solana-squared" "$BROWSER_STAGE/solana-squared-escape"
      cp "$CARGO_TARGET_DIR/release/examples/frozen_escape_stage" "$BROWSER_STAGE/"
    ) 9>"$CARGO_TARGET_DIR/node.lock"
    node "$1" --stage-bin "$BROWSER_STAGE/frozen_escape_stage" --cli-bin "$BROWSER_STAGE/solana-squared-escape"
    echo 'frozen-escape pass 1' ;;
  scripts/name-editor-check.mjs|scripts/name-comparison-check.mjs|scripts/named-agent-check.mjs|scripts/private-order-form-check.mjs)
    exec node --test --test-reporter=spec "$1" ;;
  scripts/frozen-port.mjs)
    # Isolated Chromium contexts use the staged modules. LiteSVM reads the
    # receipt and vault images emitted for the same source snapshot.
    PORT_REPO="$root" node "$1" ;;
  wallet-ext/passkey-check.mjs)
    node "$1" --wasm src/wasm
    echo 'passkey pass 1' ;;
  scripts/flagship-desks-check.mjs|scripts/order-integrity-check.mjs|scripts/portfolio-check.mjs|scripts/reflex-check.mjs|scripts/shell-check.mjs)
    exec node --test --test-reporter=spec "$1" ;;
  *) echo "Unknown browser gate $1" >&2; exit 2 ;;
esac

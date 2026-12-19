/*
 * SPDX-License-Identifier: AGPL-3.0-or-later
 */
//! CLI for the registered service, its funding observer and buyer wallets.

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();
#[cfg(unix)]
#[path = "../market/encrypted.rs"]
mod encrypted;
#[cfg(unix)]
#[path = "../market/mod.rs"]
mod market;
#[cfg(unix)]
#[path = "../market/r1_web.rs"]
mod r1_web;

#[cfg(unix)]
const HELP: &str = r#"market-node COMMAND [ARGUMENTS]

Private registered inference and local D12 settlement. No live transactions.
For fast non-confidential purchases set DREGG_INFERENCE_PROFILE=signed-replay
on the operator, buyer and funding host, including retries. Both compute the
full registered step. The buyer retains an ML-DSA signed .step-N.receipt
beside its outbox. Receipt verification requires local weights. No OuterLab71
opening. Default DREGG_INFERENCE_PROFILE=stapled keeps the original proof.

Open-weight prefill audit for trusted participants
  audit-prove MODEL REQUESTS_JSON NEW_ARCHIVE
  audit-verify MODEL REQUESTS_JSON ARCHIVE
  audit-verify-many MODEL REQUESTS_JSON ARCHIVE [REQUESTS_JSON ARCHIVE ...]
  Verify 1–4 independent archives. Print the ordered JSON array only if all pass.
  audit-identity READER_STATE
  audit-serve LISTEN_IP:PORT STATE ARCHIVE ALLOWLIST
  audit-fetch STATE PROVIDER PIN NEW_ARCHIVE

  REQUESTS_JSON lists 1–4 nonempty arrays, up to 8 token IDs total.
  Archives disclose activations. Share only with consenting auditors.
  Fetch authenticates bytes. Verify separately with your model and prompts.
  Each result reports argmax and digests. No VRF draw, approval or charge.

Funding host
  funding-peer LISTEN_IP:PORT STATE
  retain-host LISTEN_IP:PORT STATE
  Accept signed claim-only payments on a separate compact endpoint.
  compact-payout-host LISTEN_IP:PORT STATE
  Send bounded D12 paths. Trust the pinned host for the opaque ledger pin.
  payout-host LISTEN_IP:PORT STATE
  Payout shares private ledger snapshots with funded operators. Run only on
  a ledger whose operators are trusted to read them. Pin STATE/provider.
  Set DREGG_MARKET_ROOT to the ordered local ledger. Give each operator
  a trusted copy of STATE/provider. Use an independent source for key pins.

Local D12 circulation, existing ordered market, no public outflow
  DREGG_R1_RETAIN=1 buy-encrypted ORDER
  note-wallet NEW_PRIVATE_DIR
  r1-pay MARKET PRIMARY_WORKER DESCRIPTOR AMOUNT CAP
  note-open MARKET WALLET PAYMENT_PIN SLOT
  note-pay MARKET WALLET PAYMENT_PIN SLOT DESCRIPTOR AMOUNT CAP
  Use ORDER/market and ORDER/initial/worker for the primary workshop job.
  Only share the recipient descriptor file and the returned checkpoint pin.
  Slot 0 is the payment, slot 1 is change. Supply amounts in quote base units.
  Local test wallets persist private credentials. Keep JSON reports private.

Operator
  operator MODEL STATE - PRICE CAPACITY JOBS
  resume-operator MODEL STATE - PRICE CAPACITY JOBS
  encrypted-payout SIGNER_STATE HEX_LEAF EXPECTED_TICK PAYOUT_PROVIDER > terminal.bin
  Requires the operator's own R1 signer records and exact confirmed voucher.
  compact-retain STATE BASE58_LEAF EXPECTED_TICK RETAIN_PROVIDER > terminal.bin
  encrypted-retain SIGNER_STATE HEX_LEAF EXPECTED_TICK RETAIN_PROVIDER > terminal.bin
  Leave proceeds shielded and save the encrypted note in the worker job.
  compact-redeem STATE BASE58_LEAF EXPECTED_TICK RETAIN_PROVIDER > exit.bin
  encrypted-redeem SIGNER_STATE HEX_LEAF EXPECTED_TICK RETAIN_PROVIDER > exit.bin
  Withdraw a retained payment to the fixed workshop destination.
  compact-payout STATE BASE58_LEAF EXPECTED_TICK PAYOUT_PROVIDER > terminal.bin
  Stop serving before payout. The compact wallet runs inside the operator.
  payout STATE BASE58_LEAF EXPECTED_TICK PAYOUT_PROVIDER > terminal.bin
  For full replay, set EARNED_EXIT to the operator wallet binary.
  export-payment STATE BASE58_LEAF EXPECTED_TICK > payment.bin

  Set DREGG_LISTEN to a private IP:PORT and DREGG_FUNDING_PEER to the
  pinned funding descriptor. Set DREGG_LOCAL_WORKER to 43 or 45. Publish
  only the provider entry from STATE. Keep identity and journals private.
  For Unix sockets, omit both network variables, replace - with the orders
  directory and set DREGG_MARKET_ROOT on the same trusted host.

Discovery from a trusted directory
  quotes CAPACITY MAX_PRICE BUDGET DIRECTORY [OUTPUT.bids]
  Read signed prices without reserving capacity. Keep the SHA-256 separately
  for the browser. Set DREGG_OPERATOR_PIN to one quoted operator key hash
  to restrict subsequent discovery or purchase to that operator.

Encrypted local buyer (private workshop, one Bonsai continuation)
  fi-r1 DIST PRIVATE_DIR
  Serve the built fi-demo on loopback for one local D12 order. Reuse
  PRIVATE_DIR to reopen. Only serve a trusted build, on a private host.
  r1-receipt ORDER SIGNING_KEY_FILE
  Recheck and sign the public payment summary. Creates a private key if absent.

  buy-encrypted ORDER [--prompt FILE | --ids FILE | --prompt-stdin | --ids-stdin]
  DREGG_COMPACT_ORDER=1 requires independent signers and compact payout.
  Exit 75 while waiting for operators. Repeat to verify delivery.
  Exit 76 with a refund bill when an idle local R1 order expires.
  Reopen without input to recover from owner state after controller loss.
  Supply local UTF-8 text or exact JSON token IDs. Omit on replay.
  Without input a new order uses the workshop sample.
  A private order directory identifies one purchase. Repeat the same command
  to finish settlement or replay the result. The node owns the local ledger
  inside ORDER. Set DREGG_BONSAI_2B_GGUF, PRIVATE_SKETCH_DIR,
  DPW_LIVE_WORKER_BIN, PRIVATE_PURCHASE, PRIVATE_BUYER and EARNED_EXIT.
  One automatic replacement after a verified paid prefix. Fixture keys only.

On a Pool5 network (market.ledger = {"solana_pool5": {}})
  The buyer deposits each channel from its own account: set DREGG_BUYER_PRF
  (owner-only 32-byte wallet secret) and DREGG_BUYER_PAYER (Solana keypair).
  Operators listen on iroh and read the pool; there is no funding peer.
  retain STATE LEAF
  Collect the paid ticks of channel LEAF into the pool under a retained exit
  ticket (118). Needs DREGG_WORKER_PRF, DREGG_OPERATOR_PAYER (the enrolled
  operator account, which pays fees) and DREGG_OPERATOR_OFFER (its receipt key).
  release STATE LEAF withdraw RECIPIENT AMOUNT
  release STATE LEAF onward PURCHASE_JSON
  Spend retained earnings through the ticket's release (119): withdraw lamports
  to RECIPIENT, or pay a seller once the buyer's grant admits the purchase.
  refund ORDER
  After its channel expires unspent, return an order's reservation to the
  buyer's wallet as a shielded note (102 refund), paid from DREGG_BUYER_PAYER.
  owner
  Print the owner root of the wallet DREGG_BUYER_PRF, which a payer names.
  deposit OWNER AMOUNT OUT
  Put a note of AMOUNT lamports for the wallet OWNER into the pool (97) from
  DREGG_BUYER_PAYER and write the held note to OUT.
  pay NOTE OWNER AMOUNT OUT CHANGE
  Pay AMOUNT of the held NOTE privately (98) to the wallet OWNER. OUT is the
  payee's note, a file to hand over; CHANGE is this wallet's change.
  With DREGG_BUYER_NOTE set to a held note, buy funds the channel by spending
  that note (98) and keeps the change in ORDER/change.note.

Buyer on the funding host
  buy MODEL ORDER PROMPT_CSV STEPS CAPACITY MAX_PRICE BUDGET DIRECTORY
  prepare-buy MODEL ORDER PROMPT_CSV STEPS CAPACITY MAX_PRICE BUDGET DIRECTORY
  export-notice ORDER CAPACITY PRICE TICKS FUNDED_PIN NEW_FILE.notice
  Export a signed-replay withdrawal for local verification in Activity → Check a receipt.
  Give the recipient the printed SHA-256 by a separate trusted channel.
  check-reserve ORDER
  Verify the funded mandate against buyer and market heads. No model or operator required.
  recover-reserve ORDER
  Restore the funding acknowledgement for a selected, live order before inference.
  resume-buy MODEL ORDER
  recover-result MODEL ORDER
  archive-result MODEL ORDER NEW_RESCUE_KEY SHARD_A SHARD_B SHARD_C
  recover-archive MODEL RESCUE_KEY SHARD_A SHARD_B

  Set DREGG_MARKET_ROOT and keep DREGG_BUYER_HEAD and its adjacent job key
  separately. DREGG_LOCAL_BUYER selects wallet 42 or 44. PROMPT_CSV holds
  token IDs. Each trusted DIRECTORY line lists endpoint, signing key hash
  and payee root. Retain the funding pin and acknowledged tick independently.

Settlement on the funding host
  collect ORDER CAPACITY PRICE TICK FUNDED_PIN > authority.bin
  timeout ORDER CAPACITY PRICE SLOT FUNDED_PIN > terminal.bin
  SLOT is the slot you observed at or after the order's expiry. It moves a
  manual network clock. A chain clock takes it once the cluster reached it.
  recover-balance ORDER CAPACITY PRICE TICK FUNDED_PIN
  recover-retained-balance ORDER CAPACITY PRICE TICK FUNDED_PIN
  retained-balance ORDER CAPACITY PRICE TICK FUNDED_PIN < terminal.bin
  encrypted-retained-balance DIR EXIT_AUTHORITY < terminal.bin
  balance ORDER CAPACITY PRICE TICK FUNDED_PIN < terminal.bin
  encrypted-balance DIR EXIT_AUTHORITY < terminal.bin

  For remote collection set DREGG_OPERATOR_PAYMENT to payment.bin and
  select the awarded DREGG_LOCAL_WORKER. Withdraw the verified claim with
  earned_exit --withdraw ORDER/exit < authority.bin > terminal.bin
  Keep the binary records private. Use tick 0 for a timeout balance.

Network roles use typed irpc calls over direct iroh QUIC. Descriptors
pin the transport ID, private address and application signing key. No public
relays or external address discovery. Copy only the public provider entry.
The registered operator sees the prompt after both parties authenticate.

DREGG_NETWORK names the network description (scope, asset, clock, schedule,
roster, ledger). Unset, every role runs the built-in local workshop network
and takes the ledger from DREGG_MARKET_ROOT. The selection is printed on
stderr at startup.

DREGG_AUCTION_TIER selects Everyday80 (default) or Standard128.
See docs/notes/market-network.md for the local ledger trust assumptions."#;

#[cfg(unix)]
fn main() {
    let mut args: Vec<_> = std::env::args().skip(1).collect();
    if args.is_empty()
        || matches!(args[0].as_str(), "help" | "-h" | "--help")
        || matches!(args.get(1).map(String::as_str), Some("-h" | "--help"))
    {
        println!("{HELP}");
        return;
    }
    // One network for every command of this process. An invalid description
    // stops here, before any role reads a clock, a roster or the ledger.
    if let Err(e) = dreggference_node::market_network::select() {
        eprintln!("market-node: {e}");
        std::process::exit(1);
    }
    if matches!(args[0].as_str(), "fi-r1" | "r1-receipt") {
        if let Err(e) = r1_web::run(&args) {
            eprintln!("market-node: {e}");
            std::process::exit(1);
        }
        return;
    }
    if args[0] == "buy-encrypted" {
        match encrypted::run(&args[1..]) {
            Ok(encrypted::Outcome::Delivered) => return,
            Ok(encrypted::Outcome::Refunded) => std::process::exit(76),
            Ok(encrypted::Outcome::AwaitingPayout) => {
                eprintln!(
                    "market-node: awaiting operator payout. Reopen this order after collection."
                );
                std::process::exit(75);
            }
            Err(e) => {
                eprintln!("market-node: {e}");
                std::process::exit(1);
            }
        }
    }
    // The purchase dispatcher owns command validation for both entry points.
    // Accept its existing spellings so the same integration harness can run here.
    if !args[0].starts_with('-') {
        args[0].insert_str(0, "--");
    }
    if let Err(e) = market::run_args(args) {
        eprintln!("market-node: {e}");
        std::process::exit(1);
    }
}

#[cfg(not(unix))]
fn main() {
    eprintln!("market-node currently requires a Unix host.");
    std::process::exit(1);
}

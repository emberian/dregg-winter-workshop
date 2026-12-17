import type { Flow, Step } from "./model";

const buyer = 0,
  worker = 1,
  supervisor = 2,
  ledger = 3;

// The four private_purchase modes use the same terms. Timings belong only
// to the run that measured them. In particular, full is final-full.log.
const fund: Step = {
  from: buyer,
  to: ledger,
  label: "Funding reserve",
  body: "The buyer sets aside 10 of the 140 quote units left after a local auction. Each group of 24 checked calculations pays 2 units.",
  facts: [
    ["Immediate change", "130"],
    ["Maximum payout", "8"],
    ["Groups", "4 × 24"],
  ],
};

const firstGroup: Step = {
  from: buyer,
  to: worker,
  label: "First voucher",
  body: "The worker runs matrix calculations on encrypted inputs. The buyer checks each signed receipt and answer before decryption, then sends a voucher authorizing payment.",
  facts: [
    ["Answers checked", "24"],
    ["Voucher total", "2 units"],
  ],
};

export const inference: Flow = {
  id: "inference",
  title: "Paid inference",
  platform: "Bonsai 2B, local fixture",
  method: "PayWord",
  chapter: [21, "ch-purchase"],
  links: [["Buy inference", "buy"], ["Projection", "lab/roles/projection"], ["Auction proceeds", "protocol/market/fill"]],
  environment: "Recorded 15 Dec 2026 on a local ledger fixture: Bonsai 2B on a Vulkan worker, with Everyday80 parameters.",
  actors: ["Buyer", "Worker", "Supervisor", "Ledger"],
  runs: [
    {
      id: "full",
      name: "Completed job",
      outcome:
        "Bonsai 2B produced “Paris.” Four vouchers paid the worker 8 units despite eight lost replies.",
      metrics: [
        ["Worker earns", "8 units"],
        ["Buyer keeps", "132 units"],
        ["Total time", "56.71 s"],
      ],
      steps: [
        fund,
        {
          from: buyer,
          to: buyer,
          label: "Local prompt",
          body: "The buyer checks the model file and runs “The capital of France is” locally. The model selects “Paris” before the worker answers a single request.",
          facts: [
            ["Prompt", "5 tokens"],
            ["First token ID", "11751"],
            ["Local prompt", "635 ms"],
          ],
        },
        {
          from: buyer,
          to: worker,
          label: "Encrypted requests",
          body: "The buyer and worker prepare 96 matrices for the next token. The worker sees the model weights, request sizes and timing while the inputs to each calculation stay encrypted.",
          facts: [
            ["Setup with cache", "40.390 s"],
            ["Queries", "2,171,424 B"],
            ["Replies", "4,146,432 B"],
          ],
        },
        {
          from: buyer,
          to: worker,
          label: "Four voucher groups",
          body: "The buyer verifies each signed receipt and tests the encrypted answer against the model weights before decryption. Every 24 answers, a voucher authorizes the total earned so far.",
          facts: [
            ["Receipts checked", "96"],
            ["Decrypted", "96"],
            ["Voucher totals", "2, 4, 6, 8"],
          ],
        },
        {
          from: supervisor,
          to: buyer,
          label: "Voucher acknowledgments",
          body: "The test drops two replies to each voucher after the worker saves it. The buyer retries with identical copies until the supervisor confirms delivery, so the total stays the same.",
          facts: [
            ["Lost replies", "8"],
            ["Sends", "12"],
            ["Confirmed", "4"],
          ],
        },
        {
          from: buyer,
          to: buyer,
          label: "Token selection",
          body: "The buyer selects the period locally. Both tokens and the calculation history match a separate run on the buyer’s CPU.",
          facts: [
            ["Token ID", "13"],
            ["Encrypted step", "10.727 s"],
            ["Local step", "133 ms"],
          ],
        },
        {
          from: worker,
          to: ledger,
          label: "Worker claim",
          body: "A fresh worker process proves the split using its last voucher. The ledger rejects a second claim and the buyer’s wallet shows the unused 2 units alongside the 130 in change.",
          facts: [
            ["Claim package", "270,697 B"],
            ["Prove", "1.140 s"],
            ["Apply and reopen", "13.6 ms"],
          ],
        },
      ],
      retained:
        "The worker keeps the private funding record (opening), latest voucher (earned) and its wallet key. It can submit claim.bin without the buyer’s key.",
      limit:
        "With a fixed public prompt, the buyer checks the computation and the ledger checks payment. Total time includes test controls and excludes 249.31 seconds of advance preparation.",
    },
    {
      id: "resume",
      name: "Restart after 48 checks",
      outcome: "Both processes restart after a lost reply. The worker finishes the job and earns 8 units once.",
      metrics: [
        ["Worker earns", "8 units"],
        ["Buyer keeps", "132 units"],
        ["Total time", "78.24 s"],
      ],
      steps: [
        fund,
        firstGroup,
        {
          from: worker,
          to: buyer,
          label: "Lost reply on voucher 2",
          body: "The worker saves the second voucher, but the buyer disconnects before it hears back. The buyer and worker processes both stop.",
          facts: [
            ["Answers checked", "48"],
            ["Authorized", "4 units"],
            ["Reply", "Lost"],
          ],
        },
        {
          from: supervisor,
          to: worker,
          label: "Voucher reconciliation",
          body: "The supervisor stays online and verifies that the funds are still reserved. The worker’s voucher matches the buyer’s copy byte for byte, so work can resume at request 49.",
          facts: [
            ["Matching record", "108 B"],
            ["Next request", "49 of 96"],
          ],
        },
        {
          from: buyer,
          to: buyer,
          label: "Local replay",
          body: "The restarted buyer registers only the remaining matrices with the worker. It uses the same prompt and model to rebuild the first 48 results locally without paying twice.",
          facts: [
            ["Second setup", "20.60 s"],
            ["Rebuilt locally", "48"],
            ["Repeat payments", "0"],
          ],
        },
        {
          from: buyer,
          to: worker,
          label: "Remaining requests",
          body: "The buyer sends fresh encrypted requests, checks the last 48 answers and sends two more vouchers. The final token and calculation history match the local run.",
          facts: [
            ["Resumed step", "4.72 s"],
            ["Requests", "49–96"],
          ],
        },
        {
          from: worker,
          to: ledger,
          label: "Worker claim",
          body: "The worker’s last voucher covers both sessions. The ledger closes the original reservation once and returns the remaining 2 units to the buyer.",
          facts: [
            ["Voucher total", "8 units"],
            ["Buyer balance", "130 + 2"],
          ],
        },
      ],
      retained:
        "The supervisor keeps the payment authority and live ledger. The buyer and worker need matching vouchers, and the buyer needs the same model and prompt.",
      limit:
        "This restart happened exactly after two complete groups. The supervisor survived, and the test did not interrupt an individual calculation.",
    },
    {
      id: "endwithhold",
      name: "Final voucher withheld",
      outcome:
        "The buyer recovered the final token. The worker completed all 96 calculations and collected 6 units.",
      metrics: [
        ["Worker earns", "6 units"],
        ["Buyer keeps", "134 units"],
        ["Unpaid answers", "24"],
      ],
      steps: [
        fund,
        firstGroup,
        {
          from: supervisor,
          to: worker,
          label: "Final group authorization",
          body: "The buyer sends two more vouchers. Once the worker saves the third, the supervisor allows it to answer the final 24 requests.",
          facts: [
            ["Answers checked", "72"],
            ["Voucher total", "6 units"],
          ],
        },
        {
          from: worker,
          to: buyer,
          label: "Last 24 responses",
          body: "The buyer checks all 96 answers, withholds voucher four and selects the period locally. The worker has no further requests to refuse.",
          facts: [
            ["Token ID", "13"],
            ["Vouchers sent", "3 of 4"],
          ],
        },
        {
          from: worker,
          to: ledger,
          label: "Partial payout",
          body: "The ledger accepts the worker’s claim for 6 units and returns 4 to the buyer. The signed calculation receipts cannot authorize the missing payment.",
          facts: [
            ["Last voucher", "3"],
            ["Buyer balance", "130 + 4"],
          ],
        },
      ],
      retained:
        "The worker can claim with its funding record, third voucher and wallet key. The buyer already has the output and never issued a fourth voucher.",
      limit:
        "The worker risks one group of 24 answers plus setup costs under this single supervisor. The 10-unit reserve alone cannot force the buyer to pay for the last group.",
    },
    {
      id: "stranded",
      name: "Buyer disconnect",
      outcome:
        "Only the first voucher reached the worker. The second remained in the buyer’s outbox.",
      metrics: [
        ["Worker earns", "2 units"],
        ["Buyer keeps", "138 units"],
        ["Answers checked", "48"],
      ],
      steps: [
        fund,
        firstGroup,
        {
          from: buyer,
          to: buyer,
          label: "Buyer disconnect",
          body: "After 48 checked answers the buyer writes a second voucher to its outbox. The buyer process exits before it sends those bytes to the worker.",
          facts: [
            ["Saved by buyer", "4 units"],
            ["Held by worker", "2 units"],
          ],
        },
        {
          from: supervisor,
          to: worker,
          label: "Delivered vouchers",
          body: "The supervisor cannot use the buyer’s outbox in this test. It verifies the first voucher in the worker’s mailbox and ends the session.",
          facts: [
            ["Last delivery", "Voucher 1"],
            ["Token completed", "No"],
          ],
        },
        {
          from: worker,
          to: ledger,
          label: "Worker claim",
          body: "A new worker process proves its claim from the first voucher. The worker receives 2 units and the buyer recovers the other 8 from the reserve.",
          facts: [
            ["Proof", "261,578 B"],
            ["Buyer balance", "130 + 8"],
          ],
        },
      ],
      retained:
        "The worker still has its funding record, first voucher and wallet key. The second voucher exists only in the buyer’s private outbox.",
      limit:
        "This run deliberately leaves the outbox unread. In the restart run the second voucher had already reached the worker before the connection failed.",
    },
  ],
  sources: [
    ["Measurements for all four runs", "docs/notes/compute-log.md"],
    ["Purchase modes and restart", "dreggference/crates/dreggference-sdk/examples/private_purchase.rs"],
    ["Buyer checks and voucher release", "dreggference/crates/dreggference-node/examples/private_step.rs"],
    ["Worker request limits", "dark-pouw/dark-pouw-worker.cpp"],
    ["Worker claim", "dreggference/crates/dreggference-sdk/examples/private_purchase/cold.rs"],
    ["Funding and wallet balances", "dreggference/crates/dreggference-sdk/examples/funded_inference/escrow.rs"],
    ["Prompt and token text", "dreggference/crates/dreggference-sdk/examples/funded_inference/model.rs"],
  ],
};

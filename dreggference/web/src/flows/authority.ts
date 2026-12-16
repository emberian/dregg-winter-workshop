import type { Flow } from "./model";

const payer = 0,
  payee = 1,
  bushel = 2,
  auditor = 3;

export const authority: Flow = {
  id: "authority",
  title: "Limit what a payee can do",
  intro:
    "A payer opens a 1,000-unit tab and lets the payee settle up to 500. Three separate tests show how Bushel checks that limit, what stays private and how to find a receipt after the payer disconnects.",
  environment:
    "15 Dec 2026 · Local test keys · Standard128 grant delivery · Everyday80 quote and restart on localhost",
  actors: ["Payer", "Payee", "Bushel", "Auditor"],
  runs: [
    {
      id: "grant",
      name: "Share a grant",
      outcome: "The auditor could read the grant. Only the named payee could settle 350.",
      metrics: [
        ["Readers", "2"],
        ["Allowed to act", "Payee"],
        ["Tab total", "350"],
      ],
      steps: [
        {
          from: payer,
          to: auditor,
          label: "Share the terms",
          body: "The payer signs permission for the payee to settle one tab. The auditor opens the encrypted copy and reads the proposed total of 350.",
          facts: [
            ["Tab", "42"],
            ["Limit", "500 units"],
            ["Valid through", "Era 50"],
          ],
        },
        {
          from: auditor,
          to: bushel,
          label: "Try the auditor’s signature",
          body: "Bushel keeps the tab and checks who signed. It refuses the auditor’s request because the payer named the payee.",
          facts: [
            ["Can read", "Yes"],
            ["Can settle", "No"],
          ],
        },
        {
          from: payer,
          to: payee,
          label: "Open the payee’s copy",
          body: "The payee needs help from two of three key holders to open the same draft. One share alone fails, and the opened draft still needs the payee’s signature.",
          facts: [
            ["Key shares", "2 of 3"],
            ["Unsigned draft", "Refused"],
          ],
        },
        {
          from: payee,
          to: bushel,
          label: "Check the spending limit",
          body: "The payee signs for 501. Bushel refuses even though the tab has room, then accepts the signed request for 350.",
          facts: [
            ["Tab budget", "1,000"],
            ["501", "Over limit"],
            ["350", "Accepted"],
          ],
        },
        {
          from: payee,
          to: bushel,
          label: "Try again after expiry",
          body: "The payee can still read the terms after the grant expires. Bushel refuses a new total of 400 even though it falls below 500.",
          facts: [
            ["Current era", "51"],
            ["Grant", "Expired"],
            ["Tab total", "350"],
          ],
        },
      ],
      retained:
        "The payee needs the payer’s signed grant and their own signing key. The auditor’s copy remains readable after expiry.",
      limit:
        "This AuthMesh test fixed the encrypted message and recipient in advance. It used a direct grant and required no price quote.",
    },
    {
      id: "quote",
      name: "Hide the trade direction",
      outcome:
        "Bushel accepted 350 once. The proof hid the trade direction and the person who passed on the grant.",
      metrics: [
        ["Tab total", "350"],
        ["Approvals used", "1"],
        ["Proofs", "562,880 B"],
      ],
      steps: [
        {
          from: payer,
          to: payee,
          label: "Narrow the permission",
          body: "An intermediary passes on part of the payer’s permission. The payee can prove the right to settle up to 500 without naming the intermediary to Bushel.",
          facts: [
            ["Tab", "1"],
            ["Intermediary’s limit", "800"],
            ["Payee’s limit", "500"],
          ],
        },
        {
          from: payee,
          to: bushel,
          label: "Try without a quote",
          body: "The payee proves they have a valid credential and permission to settle 350. Bushel refuses the request because it also requires proof of a specific price quote for SOL.",
          facts: [
            ["Grant proof", "Valid"],
            ["Quote", "Missing"],
            ["Request", "Refused"],
          ],
        },
        {
          from: payee,
          to: bushel,
          label: "Check the private request",
          body: "Two local notaries confirm the exchange. The proof lets Bushel check the asset and the quoted price while keeping the three letters indicating the trade direction hidden.",
          facts: [
            ["Asset", "SOL"],
            ["Raw price", "187,420,000"],
            ["Hidden field", "Trade direction"],
          ],
        },
        {
          from: payee,
          to: bushel,
          label: "Change the total by one",
          body: "Bushel refuses an approval that leaves the action unspecified. It also refuses a request for 351 with approval for 350.",
          facts: [
            ["Tab total", "0"],
            ["Approval 73", "Unused"],
          ],
        },
        {
          from: payee,
          to: bushel,
          label: "Use the approval once",
          body: "The payee signs the approved request for 350. Bushel records the amount and refuses a fresh request for 351 that reuses the same approval number.",
          facts: [
            ["350", "Accepted"],
            ["Approval 73", "Used"],
            ["351", "Refused"],
          ],
        },
      ],
      retained:
        "Bushel keeps the quote rules and a record of used approvals. The payee needs fresh approval for the next action.",
      limit:
        "A local test service supplied the quote as a condition for settlement. The payee chose 350 independently, and the byte count covers only the three proofs in this run.",
    },
    {
      id: "restart",
      name: "Recover a receipt",
      outcome:
        "Two retries failed. The auditor recovered the original receipt for 350, with zero in the payee’s vault.",
      metrics: [
        ["Tab total", "350"],
        ["Budget left", "650"],
        ["Payee vault", "0"],
      ],
      steps: [
        {
          from: payer,
          to: bushel,
          label: "Hand off the open tab",
          body: "The payer leaves a verified copy of the open tab. The payee already has a signed request with proof of the grant, a price quote and a one-use approval.",
          facts: [
            ["Tab", "1"],
            ["Budget", "1,000"],
            ["Saved state", "1,451 B"],
          ],
        },
        {
          from: payee,
          to: bushel,
          label: "Submit after disconnect",
          body: "The payer, issuer, intermediary and approval service are offline. Bushel verifies the prepared request, records 350 and marks approval 73 as used.",
          facts: [
            ["Signed request", "593,744 B"],
            ["Tab total", "350"],
            ["Next sequence", "2"],
          ],
        },
        {
          from: payee,
          to: bushel,
          label: "Retry after restart",
          body: "The original request carries an old sequence number. A second request for 351 has the right sequence, but Bushel remembers that approval 73 was already used.",
          facts: [
            ["Original request", "Out of sequence"],
            ["New request", "Approval used"],
            ["Tab total", "350"],
          ],
        },
        {
          from: auditor,
          to: bushel,
          label: "Look up the first answer",
          body: "With access to a private copy of the log, the auditor finds the original receipt by request ID. The ID alone grants no access.",
          facts: [
            ["Request ID", "50 B"],
            ["Receipt index", "5"],
            ["Log after retries", "1,779,981 B"],
          ],
        },
        {
          from: bushel,
          to: auditor,
          label: "Compare tab and vault",
          body: "The receipt records 350 against the tab. That leaves 650 in the budget and 150 below the payee’s limit, while the payee’s spendable balance is still zero.",
          facts: [
            ["Tab total", "350"],
            ["Payee limit", "500"],
            ["Vault credit", "0"],
          ],
        },
        {
          from: payer,
          to: bushel,
          label: "Extend the tab",
          body: "The payee’s signature cannot extend the tab. When the payer returns and signs, Bushel extends the deadline without changing the total.",
          facts: [
            ["Expiry", "100 → 200"],
            ["Sequence", "3"],
            ["Tab total", "350"],
          ],
        },
      ],
      retained:
        "Save the exact request ID before sending. Recovery also needs the private log, starting state, trusted rules and an independent record of the latest log entry.",
      limit:
        "Four local processes used a fixed clock and a prepared request. The test stops at the receipt, before any payout.",
    },
  ],
  sources: [
    ["AuthMesh grants and proof sizes", "docs/notes/authmesh-journeys.md"],
    ["Auditor and payee test", "dreggference/crates/dreggference-sdk/tests/mesh_release.rs"],
    ["Private quote terms", "panzk/crates/panzk-zkvm/src/zktls_oracle.rs"],
    ["Grant and approval checks", "panzk/crates/panzk-zkvm/src/bushel_cap_fold.rs"],
    ["Restart results and test command", "docs/notes/personal-log.md"],
    ["Four-process recovery test", "panzk/crates/panzk-zkvm/src/bushel_cap_fold/tests/cold.rs"],
    ["Request ID and receipt lookup", "panzk/crates/panzk-zkvm/src/spined/delegation.rs"],
  ],
};

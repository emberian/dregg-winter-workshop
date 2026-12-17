import type { Flow, Step } from "./model";

const seller = 0,
  pool = 1,
  buyer = 2,
  workers = 3;

// The SDK runs both outcomes from the same deposits and debit proofs.
const orders: Step[] = [
  {
    from: seller,
    to: pool,
    label: "One-lot offer",
    body: "The seller deposits 10 goods and agrees to sell the whole lot for at least 110 quote.",
    facts: [
      ["For sale", "10 goods"],
      ["Minimum", "110 quote"],
      ["Expiry", "Slot 8"],
    ],
  },
  {
    from: buyer,
    to: pool,
    label: "Two-lot bid",
    body: "The buyer puts up 125 quote per lot. At slot 6 the pool locks both deposits together and creates a private refund record for each owner.",
    facts: [
      ["Bid", "2 × 125 quote"],
      ["Locked", "250 quote"],
      ["Public", "Assets and amounts"],
    ],
  },
];

export const market: Flow = {
  id: "market",
  title: "Sealed auction",
  platform: "Pool5, local fixture",
  method: "Settlement rules",
  chapter: [8.5, "sec-batch-auction"],
  links: [["Operator offers", "lab/roles/market"], ["Funded inference", "protocol/inference/full"]],
  environment: "A local fixture: Pool5 on an in-memory ledger, with simulated passkeys.",
  actors: ["Seller", "Pool5", "Buyer", "Workers"],
  runs: [
    {
      id: "fill",
      name: "Partial fill",
      outcome: "The buyer withdraws 10 goods and 140 quote. The seller returns later to collect 110 quote.",
      metrics: [
        ["Buyer", "10 goods"],
        ["Change", "140 quote"],
        ["Seller", "110 quote"],
      ],
      steps: [
        ...orders,
        {
          from: pool,
          to: pool,
          label: "Clearing price",
          body: "The auction committee certifies one sale at 110 quote. The host publishes two encrypted messages per wallet, one for each asset.",
          facts: [
            ["Cleared", "Slot 7"],
            ["Filled", "1 of 2 lots"],
            ["Change", "250 − 110 = 140"],
          ],
        },
        {
          from: pool,
          to: buyer,
          label: "Goods withdrawal",
          body: "With the committee offline, the buyer reopens the wallet, finds both notes and spends the one for 10 goods. The seller’s wallet cannot read the buyer’s messages.",
          facts: [
            ["Buyer finds", "2 notes"],
            ["Seller finds", "0 buyer notes"],
            ["Taken out", "10 goods"],
          ],
        },
        {
          from: pool,
          to: buyer,
          label: "Change withdrawal",
          body: "The buyer opens the wallet again and still sees both messages. The pool’s public record marks the goods as spent, so the buyer withdraws only the change.",
          facts: [
            ["Change", "140 quote"],
            ["Left in pool", "110 quote"],
          ],
        },
        {
          from: pool,
          to: seller,
          label: "Seller collection",
          body: "The seller reopens the wallet alone and withdraws the sale proceeds. A second attempt to spend the same note fails.",
          facts: [
            ["Proceeds", "110 quote"],
            ["Left in pool", "0"],
            ["Everyday80 proofs", "1,319,408 B total"],
          ],
        },
      ],
      retained:
        "Each trader needs their wallet key and the public delivery record. The pool supplies the encrypted messages, current proofs of inclusion and record of spent notes.",
      limit:
        "The local host sees the orders and creates the payout notes. The test uses a trusted ledger and moves no live tokens.",
    },
    {
      id: "expiry",
      name: "Expired auction",
      outcome:
        "After the order book disappears, each trader recovers the full deposit without the other wallet.",
      metrics: [
        ["Buyer", "250 quote"],
        ["Seller", "10 goods"],
        ["Still locked", "0"],
      ],
      steps: [
        ...orders,
        {
          from: buyer,
          to: pool,
          label: "Early refund rejected",
          body: "The buyer requests a refund while the auction can still clear. The pool rejects it and leaves both deposits locked.",
          facts: [
            ["Request", "Slot 7"],
            ["Earliest refund", "Slot 8"],
            ["Notes issued", "0"],
          ],
        },
        {
          from: pool,
          to: pool,
          label: "Expired orders",
          body: "At slot 8 the pool rejects the late sale. The test discards the order book and auction certificate while the host keeps the outstanding reservations.",
          facts: [
            ["Late sale", "Rejected"],
            ["Reservations", "2"],
          ],
        },
        {
          from: pool,
          to: buyer,
          label: "Bid refund",
          body: "The buyer uses the private refund record to reclaim the full 250 quote. The same record cannot claim a second refund.",
          facts: [
            ["Returned", "250 quote"],
            ["Second claim", "Rejected"],
          ],
        },
        {
          from: pool,
          to: seller,
          label: "Goods returned",
          body: "The seller can still claim the goods after the buyer has left. The seller withdraws all 10 using a separate refund record.",
          facts: [
            ["Returned", "10 goods"],
            ["Left in pool", "0"],
            ["Everyday80 proofs", "1,054,440 B total"],
          ],
        },
      ],
      retained:
        "Keep the wallet key and the 120-byte private refund record with the reservation ID, owner, amounts, expiry and salt. The host must keep the shared digest and each live reservation.",
      limit:
        "The local host sees the deposits and supplies the clock. The refund test keeps its ledger in memory throughout.",
    },
    {
      id: "workers",
      name: "Two worker leases",
      outcome:
        "In a separate test, six verified tokens cost 12 quote. The buyer keeps 128 of the original 140.",
      metrics: [
        ["Worker A", "4 quote"],
        ["Worker B", "8 quote"],
        ["Buyer keeps", "128 quote"],
      ],
      steps: [
        {
          from: pool,
          to: buyer,
          label: "Auction proceeds",
          body: "This test trusts external reserves for the same orders. The buyer finds 10 goods and 140 quote in a fresh pool.",
          facts: [
            ["Sale", "110 quote"],
            ["Change", "140 quote"],
          ],
        },
        {
          from: buyer,
          to: pool,
          label: "Worker budgets",
          body: "The buyer splits the change into two independent payment channels and keeps 120 quote aside. Each worker can earn up to 10 quote.",
          facts: [
            ["Reserved", "2 × 10 quote"],
            ["Untouched", "120 quote"],
            ["Per token", "2 quote"],
          ],
        },
        {
          from: workers,
          to: buyer,
          label: "Six verified tokens",
          body: "Two workers answer different prompts using a small synthetic model. The buyer checks each full model step before authorizing payment.",
          facts: [
            ["Worker A", "2 tokens"],
            ["Worker B", "4 tokens"],
            ["Responses", "6,082,207 bytes"],
          ],
        },
        {
          from: workers,
          to: pool,
          label: "Worker collection",
          body: "Each worker reopens its payment record after the buyer disconnects. The workers collect and withdraw what they earned.",
          facts: [
            ["A earns", "2 × 2 = 4 quote"],
            ["B earns", "4 × 2 = 8 quote"],
          ],
        },
        {
          from: pool,
          to: buyer,
          label: "Refund recovery",
          body: "Worker B’s refund message is unreadable. The buyer uses the original channel details and the pool’s settlement history to recover both refunds and withdraw the untouched change.",
          facts: [
            ["A returns", "6 quote"],
            ["B returns", "2 quote"],
            ["Total", "120 + 6 + 2 = 128"],
          ],
        },
        {
          from: pool,
          to: seller,
          label: "Final withdrawals",
          body: "The buyer withdraws the goods and closes the wallet. The seller returns independently to withdraw 110 quote.",
          facts: [
            ["Buyer", "10 goods"],
            ["Seller", "110 quote"],
            ["Left in pool", "0"],
          ],
        },
      ],
      retained:
        "The buyer needs the private details of each funded channel and the pool’s settlement history. Each worker needs its wallet, channel details, latest payment voucher and current proof that the channel is unspent.",
      limit:
        "The workers see their prompts and use a synthetic model. Only the other two runs verify that the auction debited both wallets.",
    },
  ],
  sources: [
    ["Auction and refund results", "docs/notes/participant-flows.md"],
    ["Order sizes and prices", "dreggference/crates/dreggference-sdk/tests/support/auction.rs"],
    ["Deposit and expiry tests", "dreggference/crates/dreggference-sdk/tests/support/auction_funding.rs"],
    ["Wallet and worker withdrawals", "dreggference/crates/dreggference-sdk/tests/funded_pool5.rs"],
    ["Two-worker measurements", "docs/notes/funded-inference.md"],
  ],
};

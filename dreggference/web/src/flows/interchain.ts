import type { Flow, Step } from "./model";

const payer = 0,
  escrow = 1,
  solver = 2,
  recipient = 3;

// Both forward histories start from copies of the same funded bank.
const reserve: Step = {
  from: payer,
  to: escrow,
  label: "SOL reservation",
  body: "The payer checked the named recipient, ETH vault and minimum payment. The recipient’s browser checked the funded order and closed before delivery.",
  facts: [
    ["Reserved", "5 SOL"],
    ["Minimum", "99 wei"],
    ["Order", "596 bytes"],
  ],
};

// Test quote for the ETH-funded SOL invoice. Does not include funding gas.
export function deliveryQuote(net: bigint) {
  const gross = net + 2_000_000n;
  return { gross, cost: gross * 20_000_000n + 250_000_000_000_000n };
}

export const interchain: Flow = {
  id: "interchain",
  title: "Cross-chain payment",
  platform: "LiteSVM + Osaka, local fixture",
  method: "History verifier",
  chapter: [20, "ch-foreign"],
  links: [["Ethereum invoices", "ethereum"]],
  environment: "Recorded 15 Dec 2026 on a local fixture: Osaka Anvil, signed LiteSVM transactions and Chrome with test credentials.",
  actors: ["Payer", "Escrow", "Solver", "Recipient"],
  runs: [
    {
      id: "sol-eth-paid",
      name: "SOL → ETH · Paid",
      outcome: "The solver received 5 SOL. The recipient reopened the wallet and withdrew all 100 wei.",
      metrics: [
        ["Withdrawn", "100 wei"],
        ["SOL transactions", "6"],
        ["SOL fees", "60,000 lamports"],
      ],
      steps: [
        reserve,
        {
          from: solver,
          to: recipient,
          label: "Recipient deposit",
          body: "The solver deposited 100 wei for the recipient in an ETH vault alongside five earlier deposits. The next block published a record of the updated vault.",
          facts: [
            ["Order minimum", "99 wei"],
            ["Delivered", "100 wei"],
            ["Earlier deposits", "15 wei"],
          ],
        },
        {
          from: escrow,
          to: escrow,
          label: "Payment verification",
          body: "Starting from a trusted Ethereum checkpoint, the Solana program traced 64 blocks back to publication. It checked the deposit and publication receipts for this order.",
          facts: [
            ["Blocks traced", "64"],
            ["History transactions", "3"],
            ["Deposit index", "5"],
          ],
        },
        {
          from: escrow,
          to: solver,
          label: "Solver payout",
          body: "The reservation paid the solver once and kept the data needed to recover the ETH deposit. Resubmitting all the evidence could not move the money again.",
          facts: [
            ["Solver received", "5 SOL"],
            ["Second payout", "0 SOL"],
            ["Total SOL compute units", "249,233"],
          ],
        },
        {
          from: escrow,
          to: recipient,
          label: "Wallet recovery",
          body: "A fresh browser used the original wallet key and order to check the recovery data from Solana. It found the recipient’s deposit without reading Ethereum history.",
          facts: [
            ["Recovery data", "1,588 bytes"],
            ["Owner", "Matched"],
            ["Deposit", "100 wei"],
          ],
        },
        {
          from: recipient,
          to: recipient,
          label: "ETH withdrawal",
          body: "The recipient proved ownership and withdrew the full deposit from the original vault. The five unrelated deposits stayed in place.",
          facts: [
            ["Vault before", "115 wei"],
            ["Recipient gained", "100 wei"],
            ["Vault after", "15 wei"],
          ],
        },
      ],
      retained:
        "Keep the wallet key and the 596-byte order. A fresh read of the settled Solana reservation supplied the 1,588 bytes needed to locate and verify the deposit.",
      limit:
        "The test simulated the wallet key, supplied the Ethereum checkpoint and trusted the local Solana bank. Totals cover successful Solana transactions through payout, excluding Ethereum costs and rent.",
    },
    {
      id: "sol-eth-refund",
      name: "SOL → ETH · Refunded",
      outcome: "The payer recovered the 5 SOL principal after proving the expired order had no ETH payment.",
      metrics: [
        ["Returned", "5 SOL"],
        ["SOL transactions", "5"],
        ["SOL fees", "50,000 lamports"],
      ],
      steps: [
        reserve,
        {
          from: escrow,
          to: escrow,
          label: "Order expiry",
          body: "In this separate history the order expired without a deposit. Passing the deadline on Solana left the money locked.",
          facts: [
            ["Still reserved", "5 SOL"],
            ["Solver received", "0 SOL"],
          ],
        },
        {
          from: escrow,
          to: escrow,
          label: "Proof of absence",
          body: "The program followed 64 blocks back from this history’s trusted checkpoint. It checked the ETH vault’s records after expiry and proved the entry for this order was absent.",
          facts: [
            ["Blocks traced", "64"],
            ["History transactions", "3"],
            ["Payment entry", "Absent"],
          ],
        },
        {
          from: escrow,
          to: payer,
          label: "Principal returned",
          body: "Solana returned the full reserved amount to the payer. The reservation kept its account rent and could pay no one else.",
          facts: [
            ["Payer received", "5 SOL"],
            ["Solver received", "0 SOL"],
            ["Total SOL compute units", "216,361"],
          ],
        },
      ],
      retained:
        "Keep the approved order and read its reservation again after a lost reply. To finish a pending refund the relay still needs the checkpoint, remaining block headers and proof of absence.",
      limit:
        "A missing archive or trusted checkpoint can leave the payment pending indefinitely. Totals cover successful Solana transactions through refund and exclude rent and Ethereum costs.",
    },
    {
      id: "eth-sol-paid",
      name: "ETH → SOL · Paid",
      outcome:
        "The standby solver received 0.00125 ETH. The recipient withdrew 0.048 SOL and sent 0.001 SOL onward.",
      metrics: [
        ["Solver received", "0.00125 ETH"],
        ["Withdrawn", "0.048 SOL"],
        ["Sent onward", "0.001 SOL"],
      ],
      steps: [
        {
          from: recipient,
          to: payer,
          label: "SOL invoice",
          body: "The recipient created a 169-byte invoice in Chrome. A separate billing service signed it and sent it encrypted to the payer.",
          facts: [
            ["Deposit", "0.05 SOL"],
            ["Withdrawal fee", "0.002 SOL"],
            ["Net", "0.048 SOL"],
          ],
        },
        {
          from: payer,
          to: escrow,
          label: "ETH escrow funding",
          body: "The payer approved the destination and price, then closed the wallet before the funding receipt arrived. A fresh process checked the encrypted order, deadline and adapter pin against the escrow.",
          facts: [
            ["Escrow", "0.00125 ETH"],
            ["Service fee included", "0.00025 ETH"],
            ["Cap with gas", "0.003 ETH"],
          ],
        },
        {
          from: solver,
          to: recipient,
          label: "Standby solver",
          body: "The first solver disappeared. A standby checked the funded order, derived the outcome address itself and paid the recipient’s invoice on Solana, also covering account rent and a signature.",
          facts: [
            ["Deposit", "50M lamports"],
            ["Total solver debit", "61,328,320 lamports"],
          ],
        },
        {
          from: escrow,
          to: solver,
          label: "Solver payout",
          body: "A relay showed the Solana payment under a trusted bank checkpoint. Ethereum released the escrow to the standby named in that payment.",
          facts: [
            ["Standby", "0.00125 ETH"],
            ["First solver", "0 ETH"],
          ],
        },
        {
          from: recipient,
          to: recipient,
          label: "Withdrawal and transfer",
          body: "After browser storage was cleared, Chrome found the same virtual passkey. The recipient withdrew 48 million lamports after fees and signed a separate transfer.",
          facts: [
            ["Withdrawal fee", "2M lamports"],
            ["Net withdrawal", "48M lamports"],
            ["Sent onward", "1M lamports"],
          ],
        },
      ],
      retained:
        "The recipient needed the same virtual authenticator and Solana records. The payer reopened an encrypted payment book with its separate unlock and invoice identifier.",
      limit:
        "This first purchase used a test price and a trusted Solana checkpoint. Clearing browser storage left the virtual authenticator attached, so recovery after device loss remains untested.",
    },
    {
      id: "eth-sol-refund",
      name: "ETH → SOL · Refunded",
      outcome:
        "Finalization left the ETH in a contract. A separate collection returned 0.00125 ETH to the payer.",
      metrics: [
        ["Collected", "0.00125 ETH"],
        ["SOL delivered", "0 SOL"],
        ["Solver received", "0 ETH"],
      ],
      steps: [
        {
          from: payer,
          to: escrow,
          label: "Invoice funding",
          body: "The payer locked ETH for a different SOL invoice. The wallet closed without the funding receipt and recovered the order from its encrypted records.",
          facts: [
            ["Escrow", "0.00125 ETH"],
            ["Requested net", "0.048 SOL"],
          ],
        },
        {
          from: escrow,
          to: escrow,
          label: "Refund request",
          body: "A caller paid to record expiry on Solana. A relay proved that outcome to the ETH contract, which started a waiting period.",
          facts: [
            ["Expiry caller paid", "1,168,320 lamports"],
            ["Payer received", "0 ETH"],
          ],
        },
        {
          from: escrow,
          to: escrow,
          label: "Finalization",
          body: "After the waiting period the vault released the ETH to an intermediate contract. The payer’s balance had still not changed.",
          facts: [
            ["Awaiting collection", "0.00125 ETH"],
            ["Payer received", "0 ETH"],
          ],
        },
        {
          from: escrow,
          to: payer,
          label: "Refund collection",
          body: "The reopened wallet identified the uncollected refund and prepared the exact call. A relay submitted it and the payer received the escrow amount.",
          facts: [
            ["Payer received", "0.00125 ETH"],
            ["Still held", "0 ETH"],
          ],
        },
        {
          from: payer,
          to: escrow,
          label: "Lost reply recovery",
          body: "The final reply was dropped. A fresh process read the same order and confirmed the refund without issuing another payment.",
          facts: [
            ["Recovered status", "Refunded"],
            ["Second collection", "Rejected"],
          ],
        },
      ],
      retained:
        "Keep the encrypted payment book, its backup, the separate unlock and the invoice identifier. The wallet also needs a fresh read of the vault and collection contract.",
      limit:
        "The test trusted the Solana checkpoint and stored the payment book and backup on one filesystem. The payer recovered the escrow amount and still paid gas for funding.",
    },
  ],
  sources: [
    ["Solana payout and refund measurements", "docs/notes/solana-history.md"],
    ["ETH withdrawal after closing Chrome", "docs/notes/solana-exit.md"],
    ["Fill evidence on local Osaka", "dreggference/crates/dreggference-sdk/tests/support/fill_evidence.rs"],
    ["Reverse payments and costs", "docs/notes/solana/HANDOFF.md"],
    ["The payer’s book as it is now", "dreggference/crates/dreggference-sdk/src/payment_intent.rs"],
    ["The escrow as it is now, with no collection", "dreggference/lean/Dreggference/Evm/OrderEscrow.lean"],
  ],
};

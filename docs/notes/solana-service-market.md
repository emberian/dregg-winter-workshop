# A market for proof submission

Use a fixed all-in service quote. A liquidity provider makes temporary
SOL available under a [bounded rent lease](solana-rent-lease.md).
An uploader pays ingress fees and puts up a small completion bond.
A finishing operator funds the remaining cranks, output publication and
nullifiers. A keeper can instead recover abandoned capital. One firm
can supply several roles. Their cash costs differ enough to price
each separately.

## What the local implementation pays

In one signed Everyday80 run, 100,000,000 shielded lamports funded
70,000,000 to the recipient, 26,500,000 in change and 3,500,000 to a
public service address. The wallet proved this conservation equation
using the existing JSP2 withdrawal field. A fresh browser independently
withdrew each private output. The principal left in the pool was zero.
The service quote covers the transfer only. The two exit proofs had
their own subsidized execution.

| Role | Gross lamports | Measured successful-path cash requirement | Remainder |
|---|---:|---:|---:|
| Reserve provider | 70,000 | 5,000 one-time setup fee | 65,000 |
| Uploader | 210,000 | 105,000 for 21 signed packets | 105,000 |
| Finishing operator | 3,220,000 | 145,000 for 29 packets and 2,926,080 locked in permanent state | 148,920 |

These are fixture prices, not an equilibrium. The last column excludes
capital costs, private routing, retries, rejected attempts, priority
fees and operating expenses. The provider can amortize setup. The
liquidity advance of 1,129,329,720 lamports and writer bond of 25,000
came back in full. The reserve contained 1.5 SOL and was reused across
the three spends. The two operators each began with 0.01 SOL. Neither
wallet needed gas money. The 3.5 million quote is 3.5% of the input and
5% of the intended payment in this small fixture. It would be expensive
as a fixed percentage of larger transfers.

The [SDK quote](../../dreggference/crates/dreggference-sdk/src/pool_tab/row.rs)
derives a system PDA from the verifier, domain ROWFEE01, sponsor, writer
and two little-endian basis-point rates. The browser binds its full
32-byte address and the total amount. The relay compares the quote
against the authenticated stage before accepting the work. The
[splitter](../../dsig-v2/crates/dsig-solana-sbf/src/vault.rs) floors the
first two shares and sends the remainder to the distribution signer.
The split uses the entire balance of that address. The address is reusable
for the same terms. Include the distribution in the final transaction
to avoid leaving unclaimed revenue there.

The final crank, vault spend, rent repayment, bond return and fee split
fit in one transaction. The full paid transfer used 50 signed v1
packets, 89,598 bytes and 34,495,547 CU. The peak was 1,315,517 CU.
On the same proof, the final transaction used 1,090,183 CU with lease
and distribution versus 1,081,721 CU without either. A substituted
capital recipient failed in the third instruction and rolled back both
earlier instructions. The reserve and private inputs were unchanged.
The test also checked the amounts credited to all three parties and
rejected a second claim after the address emptied.

An ordinary bare spend can still credit the fee address. Its named
shares remain fixed. In that case anyone signing the later distribution
can take the remainder. The program rewards the distribution signer,
not an authenticated history of everyone who submitted cranks. The
working flow combines spend and distribution. The quote does not
guarantee reimbursement to someone whose transaction loses a race.
Use existing rent-exempt operating accounts for small payouts. In a
control a tiny share sent to a new account failed the rent check.

## Paying for failure

The writer posts 25,000 lamports separately from the sponsor's advance.
Successful settlement returns this bond only to the recorded writer.
If the lease expires, the proof can no longer spend. A signed cleanup
pays 15,000 to the sweeper and leaves 10,000 with the reserve in addition
to the recovered principal. Self-sweeping cannot retrieve the entire
bond. One combined cleanup and reserve return cost 3,498 CU and one
5,000-lamport signature in the local test. That leaves 10,000 before
other costs. A congested market could require more. This demo uses
fixed amounts. Neither the clock nor the bounty can guarantee inclusion.

## What to make competitive next

The [Lean models and SDK policy](solana-service-proofs.md) now check
selection from a supplied offer book, admission under a hard loss cap
and bounded local scheduling. The signed test reproduces the paid
last-signer race. The following integrations remain open.

* Providers offer time-limited SOL capacity to named operators. A Lair
  can pin the verifier, amount, writer and deadline. Keep independent
  lines and limits before considering pooled deposits. A compromised
  writer can keep its allowance busy until expiry.
* Let operators quote privately against proof size, required landing
  window, account reserve and the user's fee ceiling. Return a firm
  total, recipients and split. Accept one quote before proving. Bind
  the quote acceptance to an Anchorcall and use narrowly scoped
  Powercalls for continuing work. This auction and policy integration
  remain proposals.
* Price capital by the amount and duration reserved, plus an availability
  premium. Price successful execution by the cash requirement for the
  actual accounts, bid, failure risk and a service margin. A useful
  starting model is the expected cost of all attempts divided by the
  chance of getting paid. A short-lived loan's time value alone misses
  most of the expense. The [network snapshot](solana-terminal.md) and
  LiteSVM differ materially on the permanent-state bill.
* For a multi-operator handoff, reserve most compensation for a named
  executor while it holds a short lease. Allow takeover on objective
  progress deadlines. Pay verified cursor intervals at most once,
  preferably via one cumulative voucher per operator. Leave a separate
  bounty for the final state write. Per-crank on-chain receipts would
  create more rent obligations. The current test has one writer and
  one finishing operator.
* The public quote links service accounts, time and fee to the spend.
  A third private output can hide fee details but needs encrypted
  delivery, an opening and later redemption. Compare those costs before
  selecting that mode. No protocol token, pooled yield promise or
  token-price oracle is needed for the current SOL path.

Run `scripts/check-solana-rows --paid` with the [browser prerequisites](solana-rows.md).
The local simulation uses test PRFs, fixed quotes and known private
openings. No network transaction or deployment is part of this check.

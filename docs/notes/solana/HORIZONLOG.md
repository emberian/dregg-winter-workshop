# Horizonlog · A wallet that can finish without its original operator

[Forelog](FORELOG.md) · [Aftlog](AFTLOG.md) · [Backlog](BACKLOG.md)

[Current handoff results and prices](HANDOFF.md) supersede the earlier local controls.

## 15 December 2026 · The durable unit is a right to an outcome

A route can change. A payer's authorization, a recipient's entitlement
and a completed debit must keep their identities. Today's experiments
provide a narrow instance of that principle. The following are design
hypotheses with explicit tests for abandoning them.

### One intent, several fulfillment paths

The user should be able to specify a recipient, a minimum **net** result,
a maximum source debit, permitted assets and chains, a privacy policy and
an expiry. A Lair can choose among authorized plans. The current example
orders 50M lamports into a note and separately approves a 2M exit fee.
That is different from promising 50M spendable in an ordinary SOL account.

Try multiple candidate routes against one enforceable reservation. Each
Anchorcall must name the same consumable right. If independently funded
routes can pay twice after the local journal is lost, restrict failover to
the original escrow. Concurrent orders in unrelated wallets need a shared
authority before they can promise global single use.

### Names as entrances to capabilities

A local alias names a relationship. A directory can locate a current
delivery key and a way to contact a role. An issuer grants a particular
operation. A signed invoice specifies the effect. The user's approval
selects a price and policy. Preserve these distinctions even if one
wallet screen presents all five.

Try a merchant changing billing devices while its original key is offline,
and a solver losing a service grant while one of its invoices is funded.
The right outcome can be to refuse a new solicitation while continuing
to honor a paid order. Measure what the directory, each relay, every
solicited solver and both public ledgers can correlate.

### Authentic symmetry

A direction is mature when either terminal state can be established by
an independent observer from durable data. We currently use a modeled
Osaka header in one direction and a modeled Solana account-tree signer
in the other. Neither follows consensus. A remote-finality adapter must
bind chain identity, code version, canonical history, account ownership
and freshness to each observation. Test conflicting histories and
finality stalls before assigning it authority.

Prefer an immutable target outcome if the alternative requires a relayer
to remain online continuously. An authenticated post-expiry negative
protects a timely solver. It also makes the maker depend on availability
of that negative. Preserve a separately priced challenge-window route
where users knowingly accept its different risk.

### Private service without a proof in the expiry race

The [public short close](../solana-short-close.md) demonstrated that a
worker can collect with an exact tick authorization and one packet.
A private successor could commit to a menu of splits before funding,
close to a joint entitlement, then prove each party's amount at its next
spend. Each role needs a distinct spend marker and a unilateral opening.
Measure both exits. Abandon the approach if the peer must reappear, if
colluding owners can overdraw, or if linking public funding to the close
violates the user's policy.

### Choose proofs and storage together

The direct P3 browser exit changed the economics of an actual recovered
note. Its privacy and QROM analysis are still open. A cheap component
cannot justify changing the default. Price the device's memory, latency,
chain execution, extra data publication and recovery costs together.

For Solana, compare packed exact marker pages, the present per-note
accounts and authenticated spent-set commitments. Make the first
resident and the last exiting resident explicit in the cost model. A
shared page is attractive only with a bounded lookup and a credible
answer for who pays to open it. Require a complete solo path before
crediting batch amortization.

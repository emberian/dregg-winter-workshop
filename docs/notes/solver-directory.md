# Choosing a named solver

A maker wants an invoice paid on Solana. Two solvers can fill it for
100 units of principal plus a fee of at most two units on EVM. The maker
can choose the one-unit offer, or the two-unit offer if the first solver
never answers. After the maker reserves the payment, losing contact is a
reason to recover that order. Changing the solver would create another
opportunity to pay the same invoice.

[The SDK](../../dreggference/crates/dreggference-sdk/src/capability_directory.rs)
uses the existing scoped-secret directory, local contacts, onion
introductions and Bushel capability table. It does not enumerate solvers.
The wallet starts with independently approved contacts and service policy.
A participant supplies a proposed profile and fee. A directory hit alone
grants no rights.

## From a contact to a payment

1. The solver's scoped-secret name resolves to its Authmesh principal: the
   record's `owner_cap_commit` is the principal pin of its ML-DSA-44 key
   (`oblivious_naming::principal_pin`), and the first eight bytes are the
   holder id. The `SolverProfile` (service, slot, EVM payout address and
   introduction tick) is a proposal; the solver signs its commitment, with
   the holder id, in every reply.
2. The issuer delegates `ENDORSE_ORDER` on the service object to the
   holder, with zero spend budget. The wallet asks Authmesh whether the
   holder's slot grant acts for the issuer on that object at its era
   (`AuthCtx::of_grant`, `acts_for`). A reply counts only when signed by
   the key the name pins. That key and the contact's ML-KEM key serve
   different purposes.
3. The maker pins the service, principal, invoice and order template. The
   template's sell amount caps the total. `RoutePolicy::solicit` resolves
   the [pinned wallet](../../dreggference/crates/dreggference-sdk/src/named_recipient.rs)
   through EpochPIR and checks the profile and the live credential. Save the
   advanced petname book. Each solver receives a DRGDISC2 envelope containing
   its exact proposed order, fee, profile digest, capability derivation
   digest and a fresh challenge. Every solicited solver learns the proposed
   terms. No wallet spending material travels.
4. `Solicitation::introduce` seals the envelope through the record's one-use
   onion reply block. Supply an atomic, durable ticket reservation before
   sending. Other readers can exhaust that ticket. Use an established
   channel for later encrypted requests, or obtain a fresh introduction.
   `Endorsement::open` checks the solver's current grant and expected terms.
   The solver reviews the fee and signs the returned message. This signature
   is no proof of available liquidity or completed service.
5. `RoutePolicy::select` checks responses against the current authenticated
   checkpoint, contact book, keys, exact grant derivation and clocks. It
   chooses the lowest eligible fee, using input order to break ties. A
   changed checkpoint requires another lookup. A reused slot cannot
   validate an earlier reply. If no eligible response arrives, stop
   before funding.
6. Give `route.terms()` and the route to
   [PaymentBook::authorize](../../dreggference/crates/dreggference-sdk/src/payment_intent.rs)
   with the independently approved invoice and maker limits. Retain the
   resulting payment and use its payout address. New challenges for
   identical credentials and terms preserve the local route pin. A
   changed grant, quote or recipient requires a new decision. Once reserved,
   use the original payment record for recovery.

## Local checks

[The integration test](../../dreggference/crates/dreggference-sdk/tests/capability_directory.rs)
uses two synthetic contacts, Everyday80 EpochPIR, three in-process onion
relays, ML-DSA-44 signatures and an embedded Spined genesis. It checks
selection, silence, replay, changed service, domain, owner, key, deadline,
revocation and re-granting the same slot. The
[reverse payment fixture](../../dreggference/crates/dreggference-sdk/tests/support/row_reverse_order.rs)
uses this route in a wallet authorization before the target fill.

```sh
DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-sdk --test capability_directory
```

Provisioning the accepted roots, service policy, signing keys and clocks
remains the deployment's responsibility. The fixture tracks spent
introductions in memory. It uses no public relay or production operator.
The endorsement guides the local wallet. The chain settles under its own
order and proof rules.

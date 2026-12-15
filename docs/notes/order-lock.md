# Local expiry for funded auction orders

[OrderLock.lean](../../dsig-v2/lean/Dsig/DarkCoord/OrderLock.lean) extends
[DirectPayout](../../dsig-v2/lean/Dsig/DarkCoord/DirectPayout.lean) with a
book of live notes. Its slot boundary follows the
[local vault escrow](../../dreggference/crates/dreggference-program/src/spine_vault.rs).
At slot 19 a lone bidder with expiry 20 can receive all 125 quote units back
through zero-volume clearing. At slot 20 only recovery works, returning the
same amount to owner 11 without a certificate. Both operations erase key 3.

* A trusted batch supplies an ordered list of distinct keys, a batch ID and
  price and lot terms. Settlement checks every opening against the book and
  checks the exact order sequence against the clearing certificate. The
  ordered keys determine who gets a marginal fill among identical orders.
* Settlement returns a new book and all owner receipts together. Failure
  yields no transition. Recovery takes a single live funded note. Anyone
  may trigger it because the recipient is fixed. Both paths use the same
  erase operation. `spent` rules out either path on an absent key.
* `conserve_receipts` proves equality between the two sums over actual
  holdings and receipts. Each good and quote amount must lie in
  [0, 2⁶⁴). Products and sums use exact natural numbers. An oversized
  payout rejects the entire settlement and leaves expiry recovery available.
  Fees are excluded.

The model assumes authenticated funding, immutable batch registration,
a local clock and atomic application to the current book. A deployment
must bind asset identities and terms to that registry, prevent key reuse,
and implement the owner receipts as spendable notes. No remote non-fill
claim follows from this local timeout.

Run `lake build Dsig.DarkCoord.OrderLock` in `dsig-v2/lean`.

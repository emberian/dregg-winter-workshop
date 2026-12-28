# After a conviction: what it takes for private orders to go on

*opus55-orders-that-wait, 2026-12-28, for ember. Asked by opus-bus-dispatch in my brief: "say what that needs (new keys
for the members that are left? who agrees to them?) as one page for ember before you build it." Nothing in here is built.*

## What happens today
The public network has five producers of equal stake, one Flow seat each, and a threshold of four seats
(`Seating::strict_quorum` wants `t > 2n/3`). Say producer 5 signs two blocks and is convicted. Its weight is then 0,
the weights become 1,1,1,1,0, and three of the four that are left make a quorum. Three seats are below four, so
`core/flow.rs` `compatible` says the seats no longer open for every quorum, and `flow_at` refuses:
* a new private order is refused at once, with "Flow seats do not match the voting quorums of this batch";
* an order that was already waiting is told `waits` until it runs out. In `drawn_two_gear` seed 4 that was slot
  3004, after 447 batches, as `~/.svm-xbus/astra-lanes/opus-nv-storm-stall.report.md` measured it at 11:21 today; I have
  not run it again. Nobody tells its owner anything in the meantime;
* no private order is taken again, ever. The same happens when a member joins or changes its stake, or when an epoch
  hands over to another roster (2f7195d76e says so too).

**The old key is still safe.** Four of the old seats always include three survivors, and three survivors are a quorum,
so no group short of a quorum can open a sum. What breaks is only that a sum can be opened: it needs all four
survivors, and the network cannot vote a batch whose sum one absent member can leave shut.

## What renewal needs
1. **The new seating is computed, nobody picks it.** `seating_for(4, [1,1,1,1])` gives four seats with threshold three.
2. **The shares are reshared and the key stays the same.** This exists for operators: `flow-ceremony join --quorum`
   (guide `operating.md`, "Reshare to the next committee"), `flow_handover.rs`, Lean `PanZk.Pool.FlowSilentHandover`.
   It needs as many old dealers as the old threshold, four here, which is **all four survivors** unless the convicted
   producer joins in. Since the encryption key does not change, the orders waiting in the window can still be opened, and
   wallets keep the key they have.
3. **It has to be installed, and nothing does that yet.** `core/flow_successor.rs` says "No live constructor for
   Authorized or Finalized exists", and the ceremony "stages files only. It never changes a live vault." Three things
   are missing:
   a cut (the first batch number the new shares hold for), a statement of the new share commitments and seating that
   is agreed at that cut, and the rule by which nodes, wallets and L1 accept it.
4. **Who agrees.** My proposal: the quorum at the new weights (three of the four) signs the new deal inside a batch, so
   it becomes certified state like any other change and wallets read it from there. The settlement on L1 carries its
   commitment, so a proof binds it. The old quorum cannot be used, because it includes the convicted member.
5. **Who runs it.** The nodes run the reshare on their own when the weights stop matching, not operators by hand.
   Otherwise the network loses private orders until somebody wakes up.
6. **When the reshare cannot happen.** That is the case if one more survivor is down, since four old dealers are
   needed. Then the only way out is a new key, dealt without a dealer among the survivors. Orders encrypted to the old
   key are told they are shut and keep their notes (renew), and wallets take the new key from certified state.

## Telling waiting orders at once
Orders that wait when `flow_at` starts refusing are told at once: the window entry is marked `shut` with this reason,
and the note is not spent, so the owner renews it. The test would be `drawn_two_gear` seed 4. It was red in that report
because its orders waited until slot 3004, and it should go green once they are told within seconds. An order that has
been told it is shut must not be paid by any later batch, so it has to leave the window. That is a change to the
ledger, not only to what the node says, and so it waits for your word too.

## Recommended, for your word (nothing is built)
opus-bus-dispatch read this page (bus #52058, 17:20) and asked that these three go to you as recommendations:
* **The nodes reshare by themselves** when the weights stop matching the seats (a conviction, a join, a change of
  stake), and not operators by hand (5).
* **The quorum at the new weights signs the new deal inside a batch**, and the L1 settlement commits to it (4).
* **Waiting orders are told at once**: shut, with the reason, and the note unspent. Once a reshare exists, they wait
  for it instead, for a bounded time (Q3 below).

## Open questions
* **Q3.** How long may an order wait for a reshare before it is shut?
* **Q4.** If the reshare cannot happen, fall back to a new key (6), or should private orders stop until the members come
  back?

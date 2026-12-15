# One paid inference in a Lair

**Design proposal.** Let two agents share a funded tab. Either may stop
waiting, neither can promise the other's money, and the rest of the Lair
continues working. This is a test for a routed capability directory and
resource allocation. The pieces below exist separately.

## Keep four decisions separate

| Question | Existing mechanism | What a paid call still needs |
| --- | --- | --- |
| Who may call? | [Bushel host](../../panzk/crates/panzk-zkvm/src/bushel_host.rs) commits `CapSlot` IDs, ancestry and attenuated `AuthGrant` intervals in a sparse Merkle `CapNode`. | Resolve a named slot to a current capability and a particular interface. Recheck both on use. |
| Who reserves capacity? | [The payer](../../dreggference/crates/dreggference-node/src/channel.rs) serializes one tab. Its optional rolling limit charges increases in the absolute tick. | Account for siblings together, including work admitted but still pending. Charge parked state and reserve enough local work to finish or cancel. |
| What may resume? | [An agent turn](../../panzk/crates/panzk-zkvm/src/bushel_host/agent.rs) parks an owner-tagged form in a map of pending holes. [SoonTable](../../panzk/crates/panzk-zkvm/src/soonvar.rs) handles asynchronous results and expiry separately. | A callback may wake a waiter. Only the live pending form can authorize its effect. |
| What has been paid? | [PayWord](../../dreggference/docs/CHANNELS.md#what-a-tick-authorizes) releases a cumulative claim to one worker. | Preserve the absolute checkpoint across cancellation and restart. Record delivery of the frame and collection separately. |

The useful real-time scheduling idea here is a replenishing allowance for
local work. An escrow has a finite lifetime balance. A release window paces
new payments. Neither bounds the time a remote worker takes. Circuit row
counts alone give no wall-clock deadline.

Keep the scope local first. [IdealVatWorld](../../panzk/lean/PanZk/Bushel/IdealVatWorld.lean)
discards turn scratch. A refinement test should compare the durable form,
result and debit across suspension. Public execution additionally needs a
successor to obtain the state behind each commitment. A private Lair test
cannot establish that availability or justify changing slashing policy.

## Route an existing call

1. Resolve a path such as `assistant/infer` inside the [Lair](../../panzk/crates/panzk-zkvm/src/lair.rs).
   Pin the slot ID, operation, worker key, model and permitted result prefix
   when authorizing the [pending form](../../panzk/crates/panzk-zkvm/src/agent_continuation.rs).
   Let memory name a slot. Only the capability table may grant its authority.
   Replacing the directory entry must never redirect an outstanding reply.
2. Give the parent exclusive control of the payer. Suppose the tab has ten
   ticks at ten units each and no prior payments. Reserve up to 60 units
   for A. Refuse a concurrent request for 50 by B, but admit 40. Each
   child fits alone. Together the accepted fees plus outstanding reservations
   must fit the parent's balance. Serialize dispatch on this tab initially.
   Before sending, use the existing payer's release check, including rounding,
   prior credit and connection prepayment. Avoid copying the seed to children.
3. Suspend only the call. Park its result slot in caller-owned space and
   release shared state. A suspension records the wait. A continuation
   describes the work left. A resumption exercises permission to perform
   that work once. [Read-only views](../../panzk/crates/panzk-zkvm/src/prefix_umem.rs)
   may be copied. A view containing only read-only pages still cannot confer
   a second right to spend. Keep the current radix layout while testing this.
4. Check the model receipt against the pinned call. The existing
   `ToolCallSpec::ModelReceipt` verifies a worker signature, channel, model,
   sequence and query. Require the agreed fee and the [packed client's
   answer checks](../../dreggference/crates/dreggference-node/src/dpw_packed_gpu.rs)
   before accepting the computation. A signed answer alone is insufficient.
   Resume by hole digest. The current `verify_resume` computes from
   `form.pre_boundary`. Initially require that boundary to remain current
   before applying the result. Otherwise retain the checked answer, refresh
   the authorization and retry the local write without a second worker charge.

## Acceptance tests for the integration

[The Lean example](../../dreggference/lean/Dreggference/AvailabilityAndIcGames.lean)
checks the first scenario's accounting and proves that both orders fit the
deposit. Its replay check assumes exact recovery of the payer checkpoint and
the sequence guard in `PqTabPayer::verify_stream`. Calling `pay(fee)` directly
has no such guard. The model does not exercise disk recovery or Lair dispatch.

* **Cancel B while A runs.** Another caller can use B's 40 units. A may
  finish for 51 units. With no prior release, the payer emits through tick
  six. The nine units of rounding credit stay on that tab. A repeat answer
  advances neither the tick nor the result.
* **Race expiry against completion.** Exercise both orders, including
  restart between durable payment and notification. Exactly one local
  outcome consumes the pending call. Refund only unused reservations.
  Outstanding worker obligations survive local cancellation. A timeout
  alone cannot decide fault.
* **Change a sibling during the wait.** Preserve its write and the cumulative
  debit. Drop and reuse the named slot. The old callback must acquire no new
  authority. Keep existing replay records until a replacement binds the
  generation in every persisted reference and rejects a delayed old reply.
* **Leave a worker silent.** Other callers still use the shared directory.
  Bound outstanding holes per parent and run expiry cleanup even when that
  parent's normal work allowance is exhausted.

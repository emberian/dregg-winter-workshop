# Leave an expression blank while the world answers

A sketch of Bushel programming with Live Image ML. The interesting place
to edit is inside a computation that has received an answer it does not
yet understand. The answer and the captured variables are already there.

## Try the running sketch

Use a built Live Image ML checkout (tested with `30353fd`, CakeML v3400).
The [runner](run) expects `$DWW_RES_ROOT/build/ressim` and
`$DWW_RES_ROOT/programs/system.res`. It defaults to
`~/dev/live-image-ml/res`. From the DWW root on a workshop build host:

```sh
swarm-build activities/res-bushel/run --live
```

At the prompt, enter `"many"`, including the quotes. The live checker
refuses it. Now enter `n + n`. The same waiting expression accepts it.
A blank line takes the default, `copies * n`. The other useful controls are

```sh
swarm-build activities/res-bushel/run --trace
swarm-build activities/res-bushel/run 'copies * n + 1'
```

The trace includes the listener commands, the saved frame and locals,
the edits, capture sizes and both proposed pairs. Edit [amount.res](amount.res)
to change the default without rebuilding. Use a trusted, terminating,
single-line Res integer expression yielding 1 through 300. This is a
local test interpreter. It does not sandbox user code or meter evaluation.
Each run starts a new fixture and makes no network requests.

## What the programmer does

The [desk](desk.res) initially knows one case of an open answer type.

```sml
on review key =
  let copies = 2 in
    case ask mail.read(key) of
      Waiting => proposal := (key, 0)
```

The inbox changes. A matching key now gets `Ready 15`. The old desk parks
the answer. Inspect the suspended computation with `ask d.meta.strand(w.id)`.
The [listener session](session.txt) forks the image twice at this point.
One edit proposes the unit amount. In the other branch the programmer
adds an arm with a hole, in the actual Res syntax:

```sml
ask good.meta.install([<| datatype answer += Ready of int |>,
                       <| arm review#1 Ready n = proposal := (key, (?price : int)) |>])
```

The branch can be captured and restored **while the expression is blank**.
The inspector shows `n = 15`, `copies = 2` and the ticket. Now try

```sml
ask good.meta.fill("price", <| copies * n |>)
```

Adding just the constructor fails. Another edit makes `copies` a string
in the new handler and uses it as the first component of the proposal.
That makes sense for future requests but fails against the old captured
integer. The original strand survives both branch experiments.

## The surprising edit

The last experiment inserts a second, same-typed request before the
existing one. Its action is to propose a price for a different form.
The new first arm is called `review#1`. The old first arm has moved to
`review#2`. The old suspended expression still goes to arm 1.

| Invocation of the edited program | Proposal target | Amount |
|---|---|---:|
| Already waiting on the original reply | Sibling form | 30 |
| Fresh request with the original key | Original form | 30 |

The output types, amount and local typing checks all agree. The request
identity differs. This is an explicit edit which assigns different roles
to those two arms. It illustrates what the checker allows. The Res lexer
numbers asks within a member in `res/hol/resTextScript.sml`. Its ordinal
works for finding a frame in one source revision.

## What runs on the other side

The [Rust host exercise](../../panzk/crates/panzk-zkvm/src/agent_continuation/res_bushel.rs)
uses the real Bushel pending-form, checkpoint, kernel receipt and membrane
APIs with the existing test keyring and floor checker. The fixture reserves
selector 7 for one form and parks two independently proved Catena replies.
A proof for one fails against the other. The two computations return the
same words. The owner approves a specific resume of the first form before
the Res process starts. The host refuses delivery until the reserved method
is available.

The 247,438-byte Bushel checkpoint is restored against its pin. The fourth
output word of the retained receipt supplies the integer to the inbox.
The choice to use it as a unit price is a fixture convention. Res sees
the form digest as a string. The host accepts a proposal only for one of
the two known IDs. It reconstructs a membrane action and uses the original
owner tag through `resume_parked_agent`. The caller cannot obtain a fresh
signature by editing the amount.

On persvati, 15 and 31 failed with an unchanged checkpoint. The shifted
arm's 30 failed on the sibling. The authorized 30 succeeded on the original
once, with debit 90 at the fixture's multiplier of three and grant
headroom 410. The sibling stayed parked. Removing the capability, replaying
after restore and restoring old bytes under the latest pin each failed.
The host uses the Everyday80 Uniform test settings. No funds move.

Res is a live **proposal editor** here. The native upgrade is a separate
fixture operation. The host does not compile Res to the method circuit,
prove that the program computes a particular function, or authenticate
the console transcript. A constant 30 and `copies * n` have the same effect
on this input. Two native restores of the same checkpoint could still
fork without a shared publication service. The simulator runs the
rendered CakeML implementation, without an end-to-end HOL theorem.
See also the [earlier counter experiment](../../docs/notes/live-image-cut.md).

## A language direction

Give a waiting expression three separately inspectable identities.

| Question | Representation |
|---|---|
| Which place in the program is this? | A named site carried across edits, with an explicit migration when it splits |
| Which particular call was made? | The authenticated pending form, including request, tool, result cell and bounds |
| What can happen now? | The current host's live grant, handler, cell, expiry and consumption checks |

I would try this syntax next. It is a proposal, not implemented Res:

```sml
on review order =
  let copies = order.copies
      quote = await price from supplier.quote(order.item)
  in case quote of
       Ready n => propose order.reserve (?amount : Units)
     | Refused why => explain why
```

An inspector at `price` would show every outstanding call, the locals
each would bring to the new code, and the answer evidence. An edit could
be applied to future calls, one waiting call, or a selected set. A compiler
should ask for a migration when one source site becomes two. A branch
can demonstrate a proposal without owning the power to enact it.

There is already a second useful language here.
[Lean's protocol_class](../../panzk/lean/PanZk/Bushel/ProtocolClassElab.lean)
specifies the small state transition. Its escrow example returns one word
for both a new packed state and an exit quantity. A live interface should
make the difference visible. Reading how much I could withdraw, changing
a local draft and exercising the withdrawal are distinct operations.
Start by giving one such operation a typed interface to a resident and
testing it against the existing native checker. Keep the resident free
to change its mind.

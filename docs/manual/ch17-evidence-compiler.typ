#import "_style.typ": *

= Compiling evidence for an application <ch-compiler>

== Start with a decision

Bob's wallet has a proposed withdrawal and a root under which his note
was published. He wants to know whether the vault recognizes the root
and whether its publication is recent enough for his policy. The wallet
can ask two questions of the Ethereum contract. Does the proof system
have to reproduce the execution of both calls?

The answer depends on what the receiver already knows. In one recorded
fill, all the bytes needed to check the two answers were already present
in another proof or could be derived from it. In a different setting the
timestamp is a private input and the receiver wants only an interval
test. The same decision leads to different computations.

A compiler for this problem needs a description of the intended
observation. For fixed policy $P$, write $R_P(s, x, e)$ when a computation
from state $s$ on request $x$ can produce committed effect $e$. Let
$pi$ select the observations the consumer cares about. A replacement
relation $Q$ has the following obligation for every admitted state,
request and proposed answer $y$.

$ Q_P(s, x, y) <==> exists e. R_P(s, x, e) and pi(e) = y $

The forward implication protects the consumer against accepting a
spurious answer. The reverse implication protects a participant whose
legitimate claim would otherwise have no proof. When the promise extends
to finding a witness after a producer leaves, existence alone is too
weak. The departing producer must leave a construction for the required
witness, or an independently usable way to retrieve it.

#figure(
  block(width: 100%, inset: 12pt, fill: rgb("#f4f7f8"), radius: 3pt)[
    #set par(justify: false, leading: 0.4em)
    #set text(size: 9.2pt)
    #let panel(name, body, col) = block(width: 100%, fill: col, radius: 3pt, inset: 8pt)[
      *#name* #linebreak() #body
    ]
    #let blue = rgb("#e0ebf5")
    #let mint = rgb("#dceee6")
    #let warm = rgb("#f5e9d5")
    #grid(columns: (1fr, 1fr), gutter: 8pt,
      panel([Deployed code], [Specialize the bytecode under explicit entry and environment conditions.], blue),
      panel([An authored method], [Specify admissible requests, committed state changes and the failure rule.], blue))
    #align(center)[↓ #h(43%) ↓]
    #panel([Logical effect], [Fix the contract, state identity and interpretation. Select what a receiver can observe and prove that the transformation preserves it.], mint)
    #align(center)[↓ #h(30%) ↓ #h(30%) ↓]
    #grid(columns: (1fr, 1fr, 1fr), gutter: 8pt,
      panel([Local decision], [Read authenticated public state and evaluate the predicate.], warm),
      panel([Proof relation], [Expose a result while keeping the designated inputs private.], warm),
      panel([Recovery], [Retain the smallest available opening that preserves the promised actions.], warm))
  ],
  caption: [Two ways to obtain an application relation. Each arrow is a separate correspondence or availability obligation. The examples below implement particular parts of this design.],
) <fig-compiler-observation>

== Two selectors, one storage word <sec-lift-read>

The workshop's vault is authored in Lean using `EvmDsl`. Its compiler has
a refinement theorem against the Jaune EVM semantics. That theorem
equates the settled results of the emitted program and its source
evaluator from an empty stack. We have a different task when the
input is already deployed bytecode and the
desired output is a predicate over storage.

The experimental reader takes runtime bytes and an ABI selector. It
specializes to a zero-value call with 36 bytes of calldata. The argument
word and persistent storage remain symbolic. Execution starts at program
counter zero. The first calldata load overlaps 28 argument bytes. A
right shift of 224 bits removes precisely those bytes and leaves the
selector. Constant comparisons then select the route. The reader follows
opcode boundaries, tracks aligned memory words and preserves the arguments
to hashing and storage reads. It refuses unsupported instructions,
storage writes, unknown branches and unresolved destinations.

On the 24,193-byte runtime recorded in `read-jaune.md` the following
expressions survived. The offsets below belong to that version. Let
$H$ be Ethereum Keccak-256, $B(i)$ the 32-byte big-endian encoding of
$i$, $k$ the 32-byte argument and $S$ the storage of the recipient
account in this execution context. Define $L_i(k) = S[H(k || B(i))]$.

#manual-table(
  (1.4fr, 1fr, 56pt, 52pt, 1fr),
  [*View*], [*Selector*], [*Hash PC*], [*Return PC*], [*Word returned*],
  [`knownRoots`], [`4e73da7d`], [15,697], [15,710], [$1$ if $L_100(k) != 0$, else $0$],
  [`rootTimestamp`], [`f63f7d8b`], [15,862], [15,873], [$L_100(k)$],
  [`targetChainFilled`], [`ed5944f2`], [16,351], [16,362], [$L_103(k)$],
)

The first two paths took 281 and 286 steps. Both leave the same
mapping address. Matching the function names, the shape of the
calldata or even the key alone would be insufficient. The third
selector illustrates the danger. It reads the same argument in a
different mapping.

=== What is proved about the lift?

The `checkedRead` recognizer takes the inferred expression and identifies
the expected instruction suffix. The Jaune proof starts with a specified
stack and a 64-byte memory preimage at the hash instruction. It follows
the hash and storage load, the optional comparison, the memory store
and the return. Its conclusions include the exact output bytes, the
cost under the stated gas assumptions and preservation of the world.
The recipient's storage matters even if another address supplies code.

To use `fuse_checked` at call entry one still owes a `Frame.Run.Prefix`
witness for each route, the stack, memory and gas premises at the
cut, and agreement about the slot observed. For the compiled vault,
`VaultViewCall.fresh_of_returns` starts at `pc = 0` with empty stacks.
Give it the two zero-value calls on the same key and equal stored words
at entry. If both return successfully, the answers pass the policy
exactly when that word passes the interval test. No prefix witnesses
are needed. The theorem leaves gas sufficiency open.

On the recorded runtime, ninety differential executions under Jaune
checked five views, with decoy slots and words up to
$2^256 - 1$. A change of return-buffer address preserved the lifted word
but failed the suffix recognizer. That is a useful refusal. A word-level
equality cannot stand in for an unproved memory-layout assumption.

=== The consumer's rewrite

For Bob, let $t$ be the unsigned value of the timestamp, $n$ the
reader's time and $a$ the maximum permitted age. Use natural arithmetic.

$ (t != 0) and (t <= n) and (n <= t + a)
  quad <==> quad max(1, n - a) <= t <= n $

Here subtraction saturates at zero. The lower bound of one carries
the entire membership test. This is Bob's policy. The contract itself
does not impose this freshness window. The `specialize_iff` theorem
applies the equivalence to the expressions recovered from one runtime.
The `opened_iff` theorem moves the address calculation to a reader who
has already checked the corresponding slot and its contents.

#counterexample-box("The missing unit at genesis")[
  Set the clock to 20 and maximum age to 30. The interval from 0 through
  20 accepts the sentinel for an unknown root. An actual proof for that
  interval verified in the SemVM experiment. Reconstruct the intended
  statement with lower bound 1 and the same digest. The proof now fails. Both verifications did
  exactly what their callers asked. The difference is in the question.
]

The reader in that experiment checked the full storage word before
narrowing it to the width of its 64-bit clock. At $n = 7$, age zero, a word
$2^64 + 7$ would pass an unchecked truncation. In the direct slab
experiment the reader must check that the slot holds the zero extension
of the timestamp. Given this opening, `read_iff` equates satisfiability
to the policy or a different in-range timestamp opening the same
salted commitment. Excluding the latter is a cryptographic premise.
The recorded circuit had 341 words and 334 AND rows. Its serialized
description occupied 73,704 bytes. Proof traffic was not measured.

== Where the evidence belongs

A recipient can check public state directly, ask for a proof, or
reuse evidence obtained for another reason. A sound implementation
prices each route with the same observation, prior trust and output.

=== The omitted 40-byte leaf

In one local Osaka payment the reader already had a successful
publication receipt for a particular vault and an authenticated storage
branch for that vault's pool scope. The execution header commits to
separate state and receipt roots. First check the account path, runtime
hash, scope, publication event, emitting address and exact order. The
publication names a root and its stored timestamp. The reader used the
publication header’s clock and a 30-second window.

To open the timestamp for that root, derive the mapping address at base
100, then hash the address again for the storage trie key. Follow
the authenticated branch until it names a missing child. In this
capture that child is a leaf. Its path suffix follows from the remaining
key nibbles, and its proposed value is in the publication. This determines
a candidate encoding.

#pseudocode("Recover an omitted leaf from another authenticated observation")[
  location = Keccak256(root || BE256(100))
  path = nibbles(Keccak256(location))
  suffix = path after consuming the authenticated branch
  leaf = RLP([compactLeaf(suffix), RLP(publicationTime)])
  require Keccak256(leaf) == expectedChild
  reopen location under the original storage root with this leaf
]

The reconstructed 40 bytes matched the missing node. Decrementing the
time by one second still satisfied the interval test, but the leaf hash
no longer matched. This control separates an acceptable answer from
the answer that the committed state actually contains.

#manual-table(
  (2fr, 1fr, 1fr, 1fr),
  [*Already held by the reader*], [*Freshness*], [*Other key absent*], [*Both*],
  [Publication header], [1,006 B], [1,035 B], [1,075 B],
  [Fill evidence including scope path], [40 B], [69 B], [109 B],
  [Same fill with local reconstruction], [0 B], [69 B], [69 B],
)

These are additional raw trie node bytes in the measured node dictionary.
The other key is a control in mapping 100. A refund checks a separate
mapping. A reader starting with only a block hash also needs the 613-byte
header. Buying the entire 4,356-byte fill bundle solely to avoid the
1,006-byte witness would be a poor choice. On a different branch the
missing item might be an extension or another branch. Fetch the missing
nodes or report that the question remains unresolved.

=== When a proof is required

The SemVM experiment, since retired, bound the request context $C$
and an opened location $l$ to a value. The expected result was

$ H(C || H(l || "LE64"(t) || 0^192)) . $

The context covered the domain, chain, vault, runtime hash, block hash,
requested root, mapping base, clock and age. The inner encoding uses a
little-endian timestamp and 24 zero bytes. It is a protocol record,
distinct from a big-endian EVM word. The reader pinned the program,
success, entry, bounds, fuel, returned pointer and digest. A proof
over a different heap with the very same failure fallback verified
against its own statement and failed against the receiver's statement.

#manual-table(
  (1.8fr, 1fr, 1fr, 0.9fr, 0.9fr),
  [*Where work occurs*], [*Proof*], [*Opening*], [*Prove*], [*Decode and check*],
  [Two separate proofs], [297,040 B], [247,376 B], [102.72 ms], [12.09 ms],
  [One shared interval], [148,800 B], [123,968 B], [42.43 ms], [5.92 ms],
  [Reader supplies opened location], [148,368 B], [123,856 B], [42.14 ms], [6.16 ms],
)

The table reports medians over five two-thread Everyday80 runs with
warm debug libraries on hbox. Each separate observation sums the two proofs in
one run. Costs exclude storage authentication, book loading and setup. The
first book always ran first. The last two size ranges overlap. Avoiding
the second independent seal explains the large saving. The experiment
does not establish a speedup over an arbitrary EVM proof system.

== Writes that disappear on failure

A write trace introduces another choice of observation. For a fixed
516-byte native ETH call to the recorded 24,193-byte vault, a solver declares
99 wei and actually pays 100. The note must credit 100. Specialization
fixes the selector, order terms, initialized pool, top-level call and
absence of a required proceeds commitment. The minimum in this fixture
is 90. Other examples in the book use different orders.

Let $d$ be the declaration, $p$ the actual payment, $b$ the old liability
and $i$ the next leaf index. With $b < 2^128$, the ten ordered guards
reduce to seven comparisons for the observation of committed effects.

#manual-table(
  (1fr, 1.65fr),
  [*Condition*], [*Reason*],
  [Nonzero payout key], [There must be a designated claimant.],
  [Time at or before 1,797,339,501], [This order has an inclusive delivery deadline.],
  [Replay word equals zero], [The intent has not already filled.],
  [$90 <= d$ and $d <= p$], [The declaration covers the minimum and actual payment covers the declaration.],
  [$b + p < 2^128$], [The new liability fits. Nonnegativity also bounds each amount.],
  [$i < 2^32$], [There is space for the note.],
)

On success the vault marks the fill key in mapping 103, increases the
asset liability in mapping 102, updates one frontier word and advances
the count. It logs the insertion and fill. Root publication is a separate
operation. If the liability overflows, the bytecode has already attempted
one write. If the call reaches the tree limit check and fails it, the
vault has attempted two. Both paths commit
zero writes. A rule that paid on the first observed store would be
wrong on both histories.

The Lean reduction preserves the committed result, including the
successful journal. A debugger seeking exact revert reasons needs the
original ordered guards. The test compared 28 mined local transactions
across all 17 carry depths. Some boundary states were injected to exercise
the frame. Their reachability remains a separate question. The proof
starts at the recovered guards. The symbolic extractor, hash recognizer
and regression driver survive in Git history.

== One path through three computations <sec-quad-fusion>

Consider a depth-$D$ quaternary tree. Write $i$ in base four, least
significant digit first. Let $t$ count the initial run of digits equal
to three. Insertion combines the new node with three occupied siblings
for each of those $t$ rows. If $t < D$, it writes the resulting node
into the next frontier row. Publication at the new count reads that
word and continues up the tree. At capacity it reads the overflow slot.
A receiver checking the insertion independently folds a path from the
original leaf to the root. The shared computation requires those
siblings to be the occupied frontier words in order.

At $i = 255$, the low four digits are all three. Insertion reads frontier
slots 30 through 41, then writes slot 42. The publication uses that write.
At $i = 5$, the first digit is one. The new word goes to slot 31.
Publication first needs slot 30, then the forwarded slot 31, then slot
33 at the next row. Moving the forwarded word before all sibling reads
would change their order.

#figure(
  block(width: 100%, inset: 11pt, fill: rgb("#f4f7f8"), radius: 3pt)[
    #set text(size: 9pt)
    #set par(justify: false, leading: 0.4em)
    #let cell(i, active) = box(width: 100%, fill: if active { rgb("#22547b") } else { rgb("#197367") }, inset: (y: 4pt), align(center, text(fill: white, str(i))))
    #grid(columns: (96pt,) + (1fr,) * 16, gutter: 1.5pt, align: horizon,
      [Path level], ..range(16).map(i => cell(i, i < 4)),
      [Insertion], ..range(16).map(i => if i < 4 { cell(i, true) } else { [] }),
      [Publication], ..range(16).map(i => if i < 4 { [] } else { cell(i, false) }),
      [Receipt check], ..range(16).map(i => cell(i, i < 4)),
    )
    #v(5pt)
    *At the cut* #h(6pt) The digest after level 3 is the word written to slot 42.
    The final digest is the published root.
  ],
  caption: [The shared path at insertion 255. Matching colors and numbers denote the same ordered hash input. Constant empty subtrees are precomputed.],
)

Each hash input is the seven-byte domain `DRGQN5K` and four ordered
32-byte children. The 135-byte message fits one Keccak rate block.
The padding byte is `0x81`. The capacity bits start at zero. Linking just
a set of sibling digests would lose their positions. The wiring relation connects
each intermediate result to the proper child position in the next hash,
including the seven-byte displacement.

#manual-table(
  (1.7fr, 0.65fr, 0.65fr, 1fr, 1fr, 1fr),
  [*Program at index 255*], [*Calls*], [*Slots*], [*Table*], [*Proof*], [*Prove*],
  [All three computations], [68], [128], [64 KiB], [157,064 B], [50.31 ms],
  [Reuse empty subtrees], [32], [32], [16 KiB], [124,048 B], [40.08 ms],
  [One shared path], [16], [16], [8 KiB], [107,592 B], [27.91 ms],
)

These transparent proofs all bind the same 493-byte public statement.
The table gives medians from five two-worker release runs with
`Classical128`. The experiment now uses `Everyday80`.
The full computation uses $4D + t$ quad hashes, including two empty
chains. A precomputed empty table and shared path reduce this to $D$.
At full capacity, the final root itself becomes the overflow-slot write.
Two sets of five runs gave similar proving improvements and no consistent
verification speedup. The eightfold table reduction did not translate
into an eightfold reduction in proof bytes.

#counterexample-box("All the permutations can be right and the computation wrong")[
  Alter the carried child at the last level and recompute the final
  permutation and the advertised root. Every individual permutation
  still checks. The wiring proof fails because the changed child no
  longer equals the preceding output.
]

This proof starts with public sibling words. A complete execution proof
would have to establish their origin in the authenticated prestate,
which writes occur, which calls commit, and whether intervening calls
preserve the needed frontier. A separate local trace compared the
observed storage and hash inputs. It does not supply those constraints
to the slab.

== What should the program leave behind?

The question can travel in the opposite direction. If a future wallet
must distinguish a timeout from a worker collection, choose a durable
representation that preserves that distinction. If it must locate two
outputs as well, the final tick alone may be insufficient. The typed
lease record in #link(<ch-pool5>)[Chapter 23] preserves the first
output position too. Whether either output remains unspent is a later
observation of the ledger.

A useful compiler asks these questions in order.

+ Which answers must be available, and to whom?
+ Which facts are already authenticated for that reader?
+ Which intermediate observations can be eliminated while preserving
  every answer, including refusals and rollback?
+ Who will still hold the witness when the next question is asked?
+ Which effects consume scarce authority and therefore need a unique decision?

#link(<ch-recursion>)[Chapter 18] considers the cost of carrying an
answer forward. #link(<ch-operations>)[Chapter 22] returns to the
participant who has to use it.

#spec-card("Evidence for the three transformations",
  tag: "local",
  purpose: [Compare the same consumer question before and after specialization.],
  inputs: [Emitted vault binary, reader-selected policy, test ledger and independent expected root.],
  outputs: [A checked read, a committed journal and an ordered path. Each has its own acceptance test.],
  refusals: [Change a mapping, use an earlier state, supply an unrelated heap or sever a path edge.],
  proof: [See `docs/notes/evm-logic.md`, `read-jaune.md`, `evm-write.md`, `carry-fusion.md` and `evm-quad.md`. The notes record the runs. The read books and several fixture and trace drivers are now in Git history.],
)

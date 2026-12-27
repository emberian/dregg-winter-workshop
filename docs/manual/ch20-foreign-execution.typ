#import "_style.typ": *

= Foreign programs and foreign facts <ch-foreign>

A program was compiled years ago for another machine. A fact was decided on another chain. What can a receiver check for itself, and whose word does it still need?

The first half takes compiled programs. Three lifters read a Solana program, an Ethereum contract or a RISC-V binary. Their proofs relate the pieces they can lift to an interpreter for each machine. The second half takes a payment on one chain and has a contract on another believe it.

== Three lifters, one idea <sec-lifters>

The obvious way to prove a run of a foreign program is to build its machine as a circuit: fetch, decode, execute, once a step. Every step then pays for every instruction that the machine might have run.

A lifter does the decoding *before* the proof. The code is public. So cut the run where it branches, run each straight piece on symbols, and keep the formula of what the piece does to registers and memory. The circuit has the formulas, and the links between pieces.

#manual-table(
  (70pt, 1fr, 1fr, 1fr),
  [], [*Solana*], [*Ethereum*], [*RISC-V*],
  [Reads], [An sBPF `.so`], [Contract bytecode], [An RV64IM ELF, with compressed instructions],
  [Meaning], [`Svm`, a model of Solana's runtime], [`Jaune.Frame.run`], [A machine tied to the official Sail model],
  [Piece], [From cut point to cut point], [A region past guards and forks, or a whole path], [A region, with loop bodies unrolled],
  [Theorem], [`bpfExecute_of_liftPlan`], [`Sym.lift_cont`, `Seg.seg_cut`, `Seg.seg_ends`], [`whole_received`, `registered_received`, `hiding_received`],
  [Where], [`solana-lift/lean`], [`Dreggference/Evm`], [`rvlift/lean`],
)

Where does the proof start? For sBPF it starts with a linked plan whose instances meet their conditions. For the EVM it starts with a successful lift under a configuration and decoder that agree with the code. For RISC-V the receiver's theorem starts farther back, at a key derived from the ELF and plan and evidence checked under that key.

=== Solana: the program that is deployed

`Svm` is an executable model of the runtime. Its replay matched the bank hashes of two mainnet blocks from Firedancer dumps (`solana-lift/census/README.md`). The lifter reasons in a second model of the machine and `Refine` relates the two instruction by instruction. `bpfExecute_of_liftPlan` gives the result of `Svm.bpfExecute` under the runtime certificate, serialization, memory layout, syscall and compute-budget hypotheses.

This is how an account can live on a ledger below Solana and still be the same program's. A transfer by the deployed Token program is a run of deployed bytecode. For a certified SPL Token transfer with the deployed ELF, matching accounts, transfer rules and runtime conditions, `paid_is_execution` says that `Svm.executeInstrN` succeeds, the two token accounts match the batch's output words and the authority account stays unchanged.

On 18 December 2026 the segment census of mainnet slot 482,658,242 reported that 99.49% of the 7.2 million instructions it counted lay in segments that lifted and lowered. Only 934 of its 1,296 runs made whole plans, covering 22% of those instructions (`docs/map/map.html`). The full recording is external. This counts coverage, with no proof of the whole slot or automatic fallback for a refused segment. For one 508-instruction run the four circuits in `SolanaLift/Path/Runs/Tx14Run0.lean` use 20, 9, 14 and 59 words, 102 in all.

=== Ethereum: a contract as a tree

An EVM contract keeps values on a stack and in a memory of its own, and neither has names. `exec` runs the bytecode on symbols. What comes out is a tree: branches on conditions, reads and writes of storage, and an outcome at each leaf. For WETH9, `transfer`, `transferFrom`, `approve`, `balanceOf` and `allowance` lift from the deployed bytes, for every caller and world with an empty entry stack and memory and the corresponding selector and exact argument length (`Weth9Lift`).

Some code will not become a tree. `name()` copies a string whose length is in storage, so an offset depends on data. There `trace` follows one execution. Where it needs a literal offset it takes the observed value and guards the path with an equality to the symbolic expression.

A compiler puts a branch on every checked addition, and most of them have one side that only reverts. A piece goes past such a branch, and its circuit checks the condition. Where the two sides of a short branch meet again, both are lifted and the condition selects each word (`fork_sound`). On mainnet block 26,651,203, guards, forks and dispatcher cuts took 91,105 basic-block instances to 18,693 pieces. Proofs for the satisfied instances with work to prove fell from 92 MB to 38 MB at `Everyday80`. Only 559 of 1,642 frames chained with every witness valid (`docs/notes/evm-superblock-forks.md`).

The same machinery goes the other way. A contract can be written in Lean in a small language, compiled to EVM bytes, and proved from the bytes. `OrderEscrow` in #link(<ch10-reverse>)[Chapter 10] is one.

=== RISC-V: a private run of a Rust program <sec-rvlift>

Here the program is ours and the *input* is the secret. An artist runs a generative program on a secret seed and secret settings. A buyer wants evidence that this program made the picture without seeing the seed.

#example-box("From a crate to a key")[
  The guest `gen_art_bloom` is a `no_std` Rust binary. It reads five words of private input and writes five digests: the picture, the process, the traits, the picture encrypted, and the content key.

  + `rv-arx whole` runs it once and writes a *plan*: where the run is cut and which loop turns are one piece. No byte of the input is in it.
  + `rv-key` makes the program's key from the ELF and the plan, once. The receiver keeps its digest.
  + `rv-wit` computes the private words for one input.
  + The prover makes a hiding proof. The receiver checks it with the agreed profile, destination, context, key and five public digests.

  Given the recomputed registration and the arithmetic and memory relations, `registered_received` gives a run on some private input that halts with code 0 and writes those bytes, unless the proof system errs or keys collide under the digest. `hiding_received` assumes sound operations, openings, plan coverage and replay, and names the receiver, fold and product checks that can miss.
]

The plan exposes a *path*. A run that takes another arm of a recorded branch cannot use that path. Bloom expresses the choice of rules by arithmetic so that different settings can use one plan. Where the lifter can follow both arms of a short branch, it computes both and selects where they meet (`liftFork_lifts`), and the program may branch on its secret.

Working on words has a cost of its own: a condition checked in a word may occupy just one bit. `ProgOpt` checks widths and packs fields. In `PlanOpt`, `optimizeWith_sound` recovers the original accesses and outputs from a satisfying assignment of the rewritten plan.

#counterexample-box(
  "The right proof of the wrong program",
  [A receiver keeps the digest of a key and has never seen the ELF. The theorem is about the program that the key was made from. A key of a guest that writes any five digests its input asks for would verify as well. Build the guest from its source, derive the key, and compare the digests before you register one.],
)

=== What the three do not cover

A lifted program is only as right as the model it was lifted against. Each of the three was compared with real runs, and none is proved equal to silicon or to a client's source. System calls are taken by their specification. Gas and compute units are charged where the model charges them. And a program that is proved to have run may still be a bad program.

== Believing a payment on another chain <sec-foreign-facts>

A maker locks $10^15$ wei in an Ethereum vault. A solver pays 13,000,000 lamports into a Solana pool against the maker's invoice. The solver fails to save a witness to the deposit. Can someone else recover the evidence and get the solver paid, even after the order expires?

In the workshop's Run10 experiment, a later transaction transferred *one lamport* to the account that recorded the outcome. That made an old fact visible in a new block. The receiver could check the original time and recipient there. Why would the vault accept that evidence for a payment thirteen million times as large?

#link(<ch-interchain>)[Chapter 10] gives the policy for racing a fill against a refund. Here the question is how an origin contract can learn which event occurred on a foreign chain. *Finality* selects a block under an authority and fork policy. *Inclusion* locates particular bytes under a commitment in that block. *Execution* gives those bytes their meaning as a committed change to the right accounts. Each judgment needs its own evidence. The final step spends a particular right at the origin.

Run10 used private Agave 4.5.0 and an actual Solana program compiled to SBF. The subsequent gate experiment funded three fresh escrows on a private Osaka Anvil chain with the same historical terms, test nonces and local scope. It replayed the captured outcomes against those escrows. This establishes a local settlement result. A live bridge would also have to acquire the evidence, maintain both chains' authority through time and survive interruptions.

The gate was a prototype of 15 December 2026, and no bridge of the workshop uses it. Its nine Solidity contracts, among them `BankGate`, `FastCert`, `BankFooter` and `ImageBook`, and the courier that fed them have been removed since. They can be read at revision `fe6d9a543` (`dreggference/scripts/bank_gate`), and what this section says of them describes that text. The Lean lemmas, the offline encoder `code_path.rs` and the receipts remain there.

=== What the solver left behind

Start with the maker's terms, packed into 376 bytes. They bind the scopes, amounts, invoice commitment, maker, target proceeds commitment, expiry and nonce. Hash them with Keccak-256 under `DRGXC/TERMS/v1` to get the intent ID. For that ID the approved Solana program has a deterministic program-derived address (PDA) seeded by `JSP2REV1` and the ID. The origin stores a pin for the hash of the program, genesis and PDA together. The receiving gate independently derives both the outcome address and the Everyday80 pool scope.

The program has been removed since and can be read at revision `236aa1b64` (`dsig-solana-sbf/src/vault.rs`). Its `settle_order` takes the same uninitialized PDA for either outcome. A fill checks the invoice, transfers the lamports from the Solana payer to the pool and publishes the deposit leaf. An expiry skips that deposit. Both write a 101-byte marker. In order it contains the eight-byte tag, 32-byte intent, one-byte kind, eight-byte big-endian time, 32-byte Solana payer and 20-byte EVM payee. A courier can submit this evidence without either party's key.

The capture prefunded the address and ran a settlement instruction followed by a failing transfer in the same transaction. The fee survived. The deposit and marker creation rolled back. A reader that found the settlement instruction in the block and stopped there would pay for a failed delivery. A second transaction committed the fill.

#example-box("Reading the old time")[
  In slot 10 the marker balance rose from 1,593,840 to 1,593,841 lamports. Both images carried the same 101 bytes. The time in them was 1,797,380,934, two seconds before the execution clock of the credit. The order expired at 1,797,381,534. The solver had filled with 600 seconds to spare. Replacing that original time with the time of a later observation would make the answer depend on when a courier happened to arrive.
]

=== Which block did the validators sign?

A Solana bank is the state resulting from processing a block. Freezing the bank fixes a hash that appears in the block's footer. A certificate *carried by* slot 13 in the captured sequence finalizes slot 12. To read the two expiry markers, take the certified block ID for slot 12 and open the footer of *12*. Using the bank hash from 13 would answer a different question. The fill uses target 10 and carrier 11.

In the Votor fast path, signers representing at least four fifths of the stake sign a notarization message. Its 43 bytes consist of tag 1, little-endian slot, block ID and little-endian shred version. The slow path requires two separate checks of at least three fifths each, a notarization naming the block and a finalization naming the slot. The latter omits the block ID. The verifier needs the ranked keys and weights for the *target* epoch, even if the carrier has crossed an epoch boundary. The signatures cannot bootstrap the weights used to count them.

The native replay in `consensus/research/votor` checked nine archived mainnet fast certificates under supplied historical tables. It reached the footer at slot 473,100,911. Slow-path tests used synthetic inputs. The settlement gate has a narrower policy. It admits fast certificates for slots 1 through 127 under one enrolled genesis validator holding all stake, with possession of the key assumed at registration. `FastCert` forms the signed message, maps it to the BLS signature group and checks the pairing on the EVM. The fixture depends on classical BLS and an honest local validator. Refusing a second admission for a slot cannot decide between two histories signed by a dishonest validator.

`BankFooter` opens five fragments of the block, called shreds, under the certified ID. They locate the preceding component boundary, the footer and the last tick of the proof of history. The tree commits to the ordered groups of shreds and to the parent slot, parent ID and group count. Internal hashes use 20-byte child prefixes. The opening relies on prefix binding and valid block construction, with one forward error correction group each for the footer and the last tick. It yields the frozen bank hash, timestamp and last tick needed below.

=== How a whole bank reveals one changed account

The captured bank commits to an additive lattice hash over accounts. To open the marker, a courier supplies one complete table of net changes between the parent and the frozen child, including fees and system variables. Slot 10 needed eleven rows. Slot 12 needed twelve. The EVM profile permits at most 32.

For a live account concatenate the eight-byte little-endian lamport balance, data, executable byte, owner and public key. Let $L$ expand that string with BLAKE3 to 2,048 bytes, interpreted as 1,024 little-endian 16-bit words. A zero-lamport account denotes absence and contributes the zero vector. Use SHA-256 for $H$. With concatenation written `||`, the ordinary bank formula in this profile is

```
parent = H(parentInner || parentVector)
childVector = parentVector + sum(L(new) - L(old))
inner = H(parent || LE64(signatureCount) || lastTick)
child = H(inner || childVector)
```

Each coordinate wraps independently modulo 65,536. The opening supplies the opaque parent inner digest, raw parent vector and child signature count, 2,088 bytes together. The verifier checks the reconstructed child against the footer. Under hash binding this fixes the immediate parent hash and hence its vector. A checksum alone cannot participate in the addition. The gate uses contiguous Clock slots and excludes bank formulas with a hard-fork suffix.

Why trust a particular row when the check compares only sums? A courier could put a desired marker on both sides of an unchanged row and its contributions would cancel exactly. The gate requires strictly increasing keys, distinct old and new images, and a checked vector for each present image under that key. An arbitrary remainder for “all other accounts” could explain any child.

#invariant-box("What a false observation would cost")[
  Subtract the actual table's signed indicator on complete account encodings from the submitted table's indicator. If a submitted live postimage is spurious, its coefficient is positive. Every coefficient lies between $-2$ and $2$. If both tables give the same child from the same parent, the resulting nonzero relation sums to zero in all 1,024 coordinates. For $m$ submitted and $n$ actual rows it involves at most $2m + 2n$ distinct encodings.
]

The theorem `publication_or_relation` in `Projection.lean` gives this implication for decoded rows and common endpoints. Finding such a bounded signed relation must be computationally hard even with adversarial choices. That remains a cryptographic assumption. The decoder, hash implementations and Solidity execution lie outside the theorem.

An unchanged key can disappear from the table entirely. So can a write undone before freeze. This explains the one-lamport recovery technique. A later included credit exposes both live images of a persistent marker. Recovering that evidence still costs a transfer and fees and requires access to the rest of that bank's changes.

=== Turning the marker into a claim

Which program gave the marker its meaning? On a separate test fork a loader upgrade replaced the program. A later credit still exposed the old marker under a valid certificate and bank difference. Attaching the original executable's name to this evidence could not establish its history.

Run10 credited the executable Program account and its ProgramData account alongside the marker. The gate checks the loader, the pointer to the derived ProgramData address, the deployment header and the approved executable in that same bank. The receiver pins a slot-zero deployment with the captured zero public key as authority. Upgrades would require authenticated history covering creation. The receiver still assumes the SBF code writes a fill exactly when the invoice deposit commits.

For creation, the marker time must equal the timestamp available during execution. Agave advances the Clock slot before execution and updates the timestamp at freeze. Thus the check uses the *parent* Clock timestamp for creation and the child's timestamp for agreement with the footer. For a credit the gate verifies an increase of exactly one lamport, identical marker contents under the same owner and key, and a historical time no later than execution.

Prepending program, genesis and PDA to the marker gives the 197-byte record. `BankGate.publish` verifies the live escrow pin and submits a domain-separated hash of this record as a singleton root. In this run the escrow's side was an adapter contract, since retired, whose immutable publication authority was the gate contract. The former publisher's direct transaction failed. This change applies to the historical gate replay. The separate WebAuthn order demonstration used a trusted publisher.

The origin recomputes the intent from the terms, checks the leaf and requires a nonzero payer. Kind 1 accepts a timestamp at or before expiry and a nonzero payee. For the present escrow, which asks `known` of the tagged hash of the same 197 bytes and has no challenge period, see #link(<ch10-reverse>)[Chapter 10]. In the run, the adapter built the outbox claim for that payee. Its verifier callback accepted an empty proof only from the bridge for the exact Spine statement authorized during that call. The runner advanced the private EVM clock to at least a day past expiry before relaying the claim. The vault consumed the escrow and the solver gained $10^15$ test wei.

Kind 2 requires a strictly later timestamp and a zero payee. Both slot 12 records had time 1,797,380,936 against expiry 1,797,380,874. They shared one checked bank and had separate intent IDs and pins. Requesting a refund moved no principal. After the challenge deadline, finalization moved principal into the adapter. Collection cleared each pin and returned $10^15$ test wei to each of two makers. The measured deltas cover settlement after funding. Each maker had originally paid principal plus the funding fee. The replay refused altered payees, repeated claims and duplicate collections. Missing evidence leaves the order pending.

=== What an independent executor adds

The offline experiment in `consensus/research/lean-client` performed two different checks. Starting from a retained slot 9 pin, its certificate reader checked leader signatures, parent links, proof of history and successor certificates for slots 10 through 12. Slot 13 supplied the last certificate. The Rust host (`consensus/src/bin/lean-replay.rs`) compares the three tips with Agave evidence and checks the outcome openings against the funded requests.

Separately, the Lean client fork loaded a slot 3 snapshot with 352 live accounts and executed slots 4 through 13. The interpreter and JIT both matched all ten frozen bank hashes, including the failed transaction, SBF fill and recovery credits. An initial mismatch at 13 came from vote timing. Using a fixed 200 ms slot in place of the genesis duration of 300 ms advanced a vote timestamp by one second. The bank comparison detected a discrepancy far from the payment code.

A second private ledger matched 36 of 36 banks from slots 31 through 66 across two epoch boundaries with stake activation and rewards. That interval contained no user transactions. The integer inflation calculation covers the tested genesis and slot schedules. Independent execution from retained snapshots supplies a useful differential test. It leaves snapshot trust, general feature activation histories and authenticated multivalidator succession open. Agreement of executable clients supplies no end-to-end Lean proof of their behavior.

=== Paying for the program image

The ProgramData account contributes 2,382,462 bytes per encoded image, including a 2,382,344-byte ELF executable. Only the first eight bytes, the balance, change across these observations. The full control hashes the whole image on the EVM and saves verified subtrees. A shorter route enrolls the BLAKE3 digest of the approved encoding with the balance bytes zeroed. This string exists only for enrollment. Treating it as a live account would violate the absence convention.

The courier supplies the first 1,024-byte chunk and twelve right siblings. The gate reconstructs the zeroed root against the receiver's independent pin, restores the positive balance and recomputes all 2,048 output bytes along the same path. Reuse depends on exactly the same remaining first-chunk bytes and siblings. Both implementations produced identical digests for all 44 distinct vectors and identical intent IDs, roots and balance changes.

#figure(
  manual-table(
    (1fr, auto, auto, auto, auto),
    [*ProgramData check*], [*Slot 10*], [*Slot 12*], [*Entire replay*], [*Transactions*],
    [Full image], [403,565,616], [17,298,080], [446,964,026], [382],
    [First chunk and path], [39,439,707], [17,104,834], [82,644,906], [88],
    [Path and zero spans], [18,491,888], [17,104,834], [62,358,379], [67],
  ),
  kind: table,
  caption: [Gas from successful private Osaka transactions of the gate that has been removed since. Slot columns include image preparation and bank admission. The entire replay also includes deployment, funding, publication, claims and collection.],
) <tab-foreign-run10>

The first bank starts cold. The second reuses checked work and answers two orders. The path saved 294 submissions on the first bank. Its total includes 22,683,193 gas to deploy eight contracts, 56,544,541 for the two banks and 3,417,172 for the orders. The receipts in `dreggference/scripts/bank_gate/measured` exclude failed controls, Solana execution, acquisition of account data and independent enrollment work. Unrelated writes in another block can change this bill.

Even the unrelated data has structure. The last row uses 21 aligned all-zero spans compiled into `ImageBook`. Each match requires the SHA-256 digest, offset and length. A different byte sends the computation through the ordinary evaluator. Deployment cost rose by 661,292 gas. The first bank saved 20,947,819 gas and the second cost the same. These savings depend on the contents of these banks. See `measured/zero.json` alongside the first two runs.

==== Where PanZK enters

The separate PanZK fragment reader checks compression, wiring and signed sums while allowing the prover to omit much of the account data from the reader's inputs. Its transparent proofs make no confidentiality guarantee. The reader still needs an authenticated certificate and footer, deployment policy, funded request and interpretation of the record. The EVM gate above computed the vectors directly.

Two fragment proofs with manifests took 714,895 bytes. Importing ten checked subtrees reduced the warm cost to 578,955 bytes. Paying for their certificate raised the cold cost to 923,611 bytes. The proof system partitions chunks differently from the EVM. Its ten shared subtrees contain only zeros.

Sending packets to an empty Osaka account measured data floors of 28,545,460 gas for the ordinary pair, 23,124,660 warm and 36,884,170 cold. These calls performed zero verification.

A joint proof derives the zero subtrees locally and shares one final opening. A native verifier checked the 298,796-byte proof with 25,570 bytes of metadata. The combined calldata floor of about 12.96 million gas excludes EVM proof verification.

A separate sixteen-step recursive receipt supplied one BLAKE3 chunk result to both banks under explicit `Classical128` admission. The default `Qrom128` reader refused it. The recursive claim ends at that chunk's chaining value. See #link(<ch-compiler>)[Chapter 17] for input binding and #link(<ch-recursion>)[Chapter 18] for recursion.

=== How could the solver check Ethereum in return?

Run10 read private receipts. For Ethereum finality a separate offline example starts at a pinned mainnet beacon block root at slot 15,867,904. An update signed by 512 of 512 positions authenticates the next sync committee. An update signed by 511 positions of that committee reaches finalized execution block 26,635,692. In its authenticated parent, the transaction trie at index 2 gives a value of 180,971,000,000,000,000 wei. The receipt trie at that index gives success. This unrelated public example establishes neither a workshop payment nor a recipient's net balance change.

A separate host probe timed a different captured update. Validating 512 keys and checking their sum took 25.74 ms. With that sum cached, subtracting the missing keys and checking paths and signature took 0.786 ms together. These are native medians on decoded inputs. The estimate of 4,249,920 word AND rows for the two-period example counts SHA-256 work before BLS, ancestry or trie checks. It predicts no proving time.

The wallet in #link(<ch-browser>)[Chapter 19] needs a consistent history. Once a receiver accepts an execution tip, it can share the parent walk. In a separate local Chrome test, a tip at height 74 covered a publication at 10 and a different order's post-expiry storage gap at 26. Reading the first fact twice and the second once took 64 links and 46,137 selected bytes. Independent walks took 112 links and 75,368 bytes. The reader in `consensus/src/query.rs` requires positive evidence even for the gap. A lost archive answers neither question.

=== Repeating the check

The gate's transactions cannot be repeated without its contracts. What can be repeated is the native check of the same evidence. The two banks in `consensus/agave/code-opening.json.gz` use receiver policy from `consensus/research/deployment/pins.json`. In a private checkout with the Cargo dependencies cached, build the certificate reader and run from the workshop root.

```sh
cargo build --locked --manifest-path consensus/agave/Cargo.toml --bin frozen-cert
FROZEN_CERT=$PWD/consensus/agave/target/debug/frozen-cert scripts/check-consensus-wave bank
```

`scripts/check-consensus-wave eth` checks another record, the Ethereum light-client update above.

For the recovery exercise in #link(<ch-operations>)[Chapter 22], take the sender offline. Retain the funded terms, independent chain and program pins, evidence for the selected history and each escrow's status. Restart and recover the observations. After refund finalization, check whether the maker still needs to collect. If the vault paid the solver, a second successful read should still leave the solver with exactly one payment.

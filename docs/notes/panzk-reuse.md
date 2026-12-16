# An opaque subtree certificate reused by two bank producers

15 December 2026 · [experiment](../../panzk/research/bank/reuse_demo.py)
· [certificate implementation](../../panzk/research/bank/src/reuse.rs)

A fragment is now a separately verified relation with explicit output
ports. A fresh reader checks the fragment certificate and the bank
receipt. A continuing reader may retain the checked ports locally and
reuse them across independent bank receipts. No subtree witness or original
bank proof is needed for that continuing check.

The Run10 credit and expiry banks share ten complete interior BLAKE3
subtrees in their opaque account bodies. The certificate fixes each
subtree's byte length, original offset and 32-byte chaining value. It
proves all compression rounds with witness input bytes, and exports all
256 CV bits. The ordered port list and a separate relation domain bind
the transcript. Non-root and root semantics remain distinct. Full
subtree lengths are aligned powers of two from 1024 to 131072 bytes.

The consumer derives a canonical cover of complete interior chunks,
excluding the first chunk and partial payload tail. It requires every
import's exact offset and length in that cover and requires its CV in
the checked set. It plugs the CV into the corresponding parent call.
The bank receipt still proves all remaining inputs, payload difference,
32 root counters and 1024 signed coordinates through the accepted bank.
An imported CV can only stand for a subtree with an authenticated
existential preimage at that location and length.

## Measurements

hbox, transparent Qrom128, two threads, separate processes. Times below
are individual runs except the isolated receiver medians.

| Artifact | Calls | Proof B | Manifest B | Prove s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Shared ten-subtree certificate | 2251 | 343628 | 1028 | 1.54 | 239056 |
| Credit bank importing certificate | 998 | 251548 | 15912 | 0.54 | 98004 |
| Expiry bank importing certificate | 1066 | 294836 | 16659 | 0.85 | 141708 |

The two new bank packages total 578955 B. Adding the shared certificate
gives 923611 B for a cold two-bank reader. The previous monolithic
fragment receipts total 714895 B. Reuse therefore loses on total cold
bytes for these two observations. Per additional analogous bank the
savings are 86258 B for credit or 49682 B for expiry. These extrapolations
only apply while the same ten ports remain valid. About six alternating
observations would amortize the 344656 B certificate. They are algebraic
estimates, not measurements of six distinct banks.

The receiver's retained checked state is 1171 B. It contains the port
list, relation version and original certificate digest. Admission verifies
the proof before publishing this file with a same-directory hard link,
which cannot overwrite existing state. Identical retries succeed,
conflicting state is refused, and the directory is synchronized. Restoration trusts that
the file is receiver-controlled, just as deployment enrollment trusts
the receiver's own pin. The digest records provenance. It does not
authenticate a file supplied by a stranger.

An isolated directory contained the two bank packets, this checked
state, the deployment registration and the independent anchor/orders.
It contained neither subtree certificate nor witness. Fresh processes
checked five repetitions of each receipt. Medians were 46.66 ms credit
and 49.47 ms expiry, including the local fast certificate and footer.
Rechecking the subtree certificate each time took about 59 ms per bank
in another paired run. Both paths reproduced the earlier fragment
receipts' roots and exact three funded outcome records.

## Reproduce and retain only what is needed

From panzk/research/bank on hbox in a private source tree, with the
Consensus fixture and certificate checker available. Use a fresh directory.

    export DSIG_THREADS=2 RAYON_NUM_THREADS=2 SWARM_MEM_MAX=1G
    swarm-build cargo build --release --locked --offline -j2
    swarm-build cargo test --release --locked --offline -j2
    swarm-build python3 -B reuse_demo.py produce /tmp/reuse-example
    swarm-build python3 -B reuse_demo.py admit /tmp/reuse-example
    swarm-build python3 -B reuse_demo.py receive /tmp/reuse-example --compare

produce runs independent CLI processes for the shared certificate and
each bank. admit verifies the certificate and writes
ordinary/trusted/checked-subtrees.json. receive exercises both cold and
continuing modes. It compares with monolithic receipts only when
--compare is supplied. Keep the trusted directory under receiver control.
A sender supplies certificate/, credit/ and expire/, never trusted/.

The CLI supports subtrees to produce a batch, admit-subtrees to check it,
reuse-export to produce an importing bank receipt, and cached-export
for a producer with its own locally checked state. Both production
paths produced identical bank bytes. The receiver's reuse schedule
requires the full certificate; cached requires locally trusted state.
The schedule is selected by the receiver. There is no untrusted hit flag
or automatic fallback when evidence is missing.

## What was checked and what remains

Eleven Rust tests cover port proof construction, independent offset changes,
a freshly generated false-CV proof, body mask boundaries, signed outputs
and earlier cut attacks. A corrupted certificate or changed offset failed
without creating checked state. Altered or missing consumer imports
failed. The existing 27 CLI refusal checks passed. All earlier packed,
single and columns bank receipts still regenerated byte for byte.

The certificate is reusable mathematical evidence. It conveys no payment
authority, freshness or permission to spend. Those still come from the
certified bank, route and settlement checks. A lost local cache can be
reconstructed from the original certificate. Losing both leaves the
reader unable to import the ports until another valid certificate is
provided. General-purpose crash recovery and network storage are outside
this bounded local experiment.

The remaining privacy and finality boundaries in panzk-fragments.md
continue to apply. This transparent certificate is not a hiding proof.
The compiler currently batches the ports requested by the first bank.
Independent batches can now be combined as described below.
Choosing batch boundaries for a long workload, cold byte cost, remain planning work. The new
[recursive chunk format](panzk-recursive-fragment.md) can supply an
imported port alongside native certificates.

Independent GLM review led to explicit checked call budgeting and altered
port-set controls. Its suggestion to cover the full encoded image was
rejected. The omitted tail includes executable, owner and key fields,
which the bank must pin directly. Keeping the 65-byte suffix outside
fragment certificates preserves that obligation.

Kimi review led to crash-safe cache publication and an interrupted-write
retry test. Fragment sizes now cap at the same bound during scheduling
and verification. The demo compares both roots and records across cold
and continuing modes. The independent batch-union implementation below subsequently closed
that gap.

## Independent batch union

The consumer now accepts a bundle of independently issued batches.
Each filename is derived from a hash of its descriptor and proof. The
index accepts only lowercase hexadecimal identifiers and no paths.
Every indexed batch must verify before a combined checked state is
published. The total input is bounded to 32 MiB while reading, with
at most 32 batches. Single legacy batches retain their existing format.

Run10's ten ports were split into two disjoint sets of five. Separate
prover processes issued 175988 and 344772 byte certificates. The port
lists were 512 and 517 B, and the bundle index 135 B. The extra opening
makes this split more expensive than the original single batch. It
demonstrates independent production and incremental admission, not a
compression improvement.

Cold admission of both and warm extension from either first batch
produced byte-identical 1241-byte checked state. Both bank receipts
verified against that state and against the cold bundle, reproducing
all three funded records. A first-batch-only state failed to cover each
bank. A valid first batch followed by a corrupt second batch produced
no combined state and left the first one intact. Retrying the valid
extension at its already-published destination succeeded unchanged.

    swarm-build python3 -B union_demo.py /tmp/reuse-example

The output directory must be fresh for the demo. The CLI commands are
bundle-subtrees OUTPUT INPUT_DIR..., admit-bundle BUNDLE OUTPUT_STATE,
and extend-subtrees TRUSTED_STATE NEW_BUNDLE OUTPUT_STATE. The original
state remains usable. The output is a new immutable value. Selecting
which locally checked value a reader retains remains its own policy.
A stale checked set can lack needed ports but cannot make a formerly
valid mathematical port false.

The relation currently pins Qrom128 for native Slab certificates.
The optional recursive backend has a separate Classical128 acceptance
path. The default reader refuses that format. Mixed checked state is
explicitly labeled Classical128, and the default cached reader refuses
to restore it. See the recursive experiment log for its measurements.

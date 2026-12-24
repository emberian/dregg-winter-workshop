# What a Pool5 wallet needs after a merge

Run `node docs/notes/provenance-retention.mjs` from the checkout with the
web dependencies installed. Add `--prove` to run the existing local two-input
depth-2 Standard128 discovery and spend test with the shipped Wasm vault and
Foundry's cast. No network service or build is required.

## Current wallet

The script calls the browser's actual [note and prover encoders](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/vault.ts)
and [association witness parser](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/sync.ts). It intercepts
the argument arrays just before Wasm. The path fixtures are synthetic and the
same input is serialized twice to measure its width. Only the optional discovery
test produces a real spend proof. Neither experiment proves a historical origin
claim.

| Per real input, bytes | Test 2/2 | Devnet 12/6 |
|---|---:|---:|
| Standard note plus u64 leaf index | 143 | 143 |
| Pool membership path | 194 | 1,164 |
| Spend subtotal | 337 | 1,307 |
| Clean index and path | 202 | 590 |
| Gap endpoints, slot and path | 218 | 606 |
| Spend plus both association witnesses | 757 | 2,503 |

Each quad step encodes one position and three 32-byte siblings. The table
counts distinct payload fields needed at one snapshot, without deduplicating
paths across inputs. The current note commitment is recomputable. A fresh
bus salt links each pair of proofs and fresh entropy is chosen at proving
time. Neither is historical wallet state for a new spend. The table excludes
the wallet credential, shared scope, three 32-byte roots, tree selection,
framing, JavaScript object overhead and ephemeral proof outputs. The browser
currently retains association records as objects. The example devnet record
alone encodes to 2,951 bytes of compact JSON, with length depending on its
indices. The binary subtotal is not a heap measurement.

The retired daemon (`dreggfi-devnetd.rs` at revision `30062aeaf`)
inserts each mirrored leaf into its clean tree. Its JoinSplit relay checks
two linked proofs in Both mode at the **current** association roots of
the input tree. A still-accepted pool root cannot make a stale association
path current. For example, after spending A and B into C, excluding A's
index later need not exclude C's index. The current statement asks about
C. The daemon's default depth-6 association tree also caps this mirror at
4,096 leaves even though the pool tree has depth 12.

## Which information must survive?

* With an unlocked owner credential, fixed standard note format, owner,
  asset and pool, the script reconstructs the exact 135-byte preimage from
  amount and salt. Add a u64 index and that is a **40-byte sufficient**
  private record. An index can itself be recovered by searching available
  commitments. A complete durable discovery feed plus its decryption key
  can replace a local record. Both alternatives require data availability.
* A wallet holding 2,503 bytes per real input still needs accepted roots,
  spend authority and an unspent note. For future roots it needs authenticated
  witness updates, reconstructible tree data or access to a path provider.
  Static paths do not support arbitrary future refresh. Retaining one earlier
  JoinSplit for a later association proof also requires its linking salt
  or a way to reconstruct it. The table assumes a fresh spend.
* If future questions concern a single fixed policy, an authenticated
  eligibility result can suffice for that question given a verifier that
  accepts the result. If arbitrary future singleton exclusions are allowed,
  [Provenance.arbitrary_exclusions_iff](Provenance.lean) requires identifying
  the source set from retained **and** available public data. For N origins
  with all subsets feasible and identical public side information, that is
  at least N bits in a fixed-width exact summary. For fixed cardinality k
  the bound is ceil(log2(binomial(N,k))). The script checks all 256 sets
  for N = 8. This is a bound on exact answers, not proof size.

## Cost of an additional historical policy

These are modeled **incremental** bytes for a descendant with k distinct
older origins, all in one scope and tree. A merge takes a set union, so
joining {0,1} with {1,2} costs three handles, even after splitting and rejoining.
An index-only encoding assumes an available index-to-commitment mapping.
Each handle adds a 32-byte commitment. Each independent witness adds the
same 590 + 606 bytes as above. The last column applies only if all origins
share one exclusion interval and the application stores its opening once.

| Origins | u64 indices | Handles | Handles and paths | One shared gap |
|---:|---:|---:|---:|---:|
| 3 | 24 | 120 | 3,708 | 2,496 |
| 32 | 256 | 1,280 | 39,552 | 20,766 |
| 256 | 2,048 | 10,240 | 316,416 | 161,886 |

A list supplied by the holder cannot prove completeness. An issuance rule
must authenticate the source set, bind its union to each descendant and
make the required witness data available to the successor. Those costs
remain unpriced. Multiple trees require scoped origin identifiers. The
current browser protocol supplies neither an authenticated lineage nor
a receipt for arbitrary exclusions. A wallet retaining only its own current
leaf paths needs a separate recovery source before offering that feature.

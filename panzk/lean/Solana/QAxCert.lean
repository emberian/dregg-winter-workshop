-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAx

/-!
# A qAx certificate as wired sponge calls, and what its proof must establish

A certificate proof (`dsig_agg::qax::prove_certificate`) does not run `Solana.QAx.verify`. It
proves that a table of permutations, laid out as a list of sponge calls (`Call`), satisfies the
wiring relation: each call's message is public bytes, the truncated digest of an earlier call, or
free bytes, and some calls' digests are fixed. `qaxCalls` is that layout for one vote
(`dsig_agg::qax::calls::append`): the message digest (fixed to the vote's 32-byte hint), each
chain's steps, the leaf, and the path to the voter's root (fixed to the key's root).

`CallsHold H cs o f` is what the wiring and the sponge give a receiver: outputs `o` of every call
and free bytes `f` (call, segment) of the declared lengths, every output `H` of its call's
message, every fixed digest a prefix of its output. `qaxCalls_sound` proves that calls holding
under the scheme's own sponge give the signature `voteSig` (read from the free bytes), which
`verify` accepts; `certCalls_sound` does the same for every included voter of a certificate
(`certSigs`), and `proved_safe_of_calls` instantiates `Solana.QAx.proved_safe` with it, the votes
extracted from a receipt being those signatures (`certVotes`).

What remains for the circuit is `CertCircuitSound`: a receipt shown, at a statement it is
accepted at, has calls that hold under the sponge with the witness an extractor finds in it. `Solana.QAxWiring` discharges it (`certCircuitSound_of_table`) from what the
proof establishes about its table (`CertTableSound`): every committed output row is the
permutation of its input row (the Keccak-GKR), and the table satisfies the equations
`blockInfo` that the wiring sumcheck reads off the calls (`callsHold_of_table`, the
correspondence with `segsMsg`).
-/

namespace Solana.QAx

open Solana.Consensus (Scheme Regime signed HonestSigners Votes)
open Votor (Voter Schedule weight select ranks)

set_option autoImplicit false

/-! ## Calls and what it means for them to hold -/

/-- A segment of a sponge call's message: public bytes, the first `bytes` bytes of call `call`'s
digest, or `len` free bytes. -/
inductive Seg where
  | const (b : Bytes)
  | digest (call bytes : Nat)
  | free (len : Nat)
  deriving DecidableEq, Repr

/-- One sponge call: its message segments and, optionally, the prefix its digest must have. -/
structure Call where
  data : List Seg
  expect : Option Bytes
  deriving DecidableEq, Repr

/-- A segment's bytes, given every call's output `o` and this segment's free bytes `x`. -/
def Seg.val (o : Nat → Bytes) (x : Bytes) : Seg → Bytes
  | .const b => b
  | .digest i n => (o i).take n
  | .free _ => x

/-- The message of a call's segments; `g k` fills segment `k`. -/
def segsMsg (o : Nat → Bytes) : List Seg → (Nat → Bytes) → Bytes
  | [], _ => []
  | s :: ss, g => s.val o (g 0) ++ segsMsg o ss (fun k => g (k + 1))

/-- Free segments get bytes of their declared length. -/
def FreeLengths : List Seg → (Nat → Bytes) → Prop
  | [], _ => True
  | .free len :: ss, g => (g 0).length = len ∧ FreeLengths ss (fun k => g (k + 1))
  | _ :: ss, g => FreeLengths ss (fun k => g (k + 1))

/-- Call `c` at index `i` holds: its output is `H` of its message, its free segments have their
lengths, and its fixed digest is a prefix of its output. -/
def Holds (H : Bytes → Bytes) (o : Nat → Bytes) (f : Nat → Nat → Bytes) (c : Call) (i : Nat) : Prop :=
  o i = H (segsMsg o c.data (f i)) ∧ FreeLengths c.data (f i) ∧
    ∀ e, c.expect = some e → (o i).take e.length = e

/-- The calls `cs`, at indices `start ..`, hold. -/
def HoldsFrom (H : Bytes → Bytes) (o : Nat → Bytes) (f : Nat → Nat → Bytes) : List Call → Nat → Prop
  | [], _ => True
  | c :: cs, i => Holds H o f c i ∧ HoldsFrom H o f cs (i + 1)

/-- **What the wiring gives a receiver**: outputs and free bytes under which every call holds. -/
def CallsHold (H : Bytes → Bytes) (cs : List Call) : Prop :=
  ∃ o f, HoldsFrom H o f cs 0

theorem holdsFrom_append {H : Bytes → Bytes} {o : Nat → Bytes} {f : Nat → Nat → Bytes} :
    ∀ (a b : List Call) (i : Nat), HoldsFrom H o f (a ++ b) i ↔ HoldsFrom H o f a i ∧ HoldsFrom H o f b (i + a.length)
  | [], b, i => by simp [HoldsFrom]
  | c :: a, b, i => by
    simp only [List.cons_append, HoldsFrom, List.length_cons, holdsFrom_append a b (i + 1)]
    rw [show i + 1 + a.length = i + (a.length + 1) by omega]
    exact ⟨fun ⟨h, h1, h2⟩ => ⟨⟨h, h1⟩, h2⟩, fun ⟨⟨h, h1⟩, h2⟩ => ⟨h, h1, h2⟩⟩

/-! ## One vote's layout (`dsig_agg::qax::calls::append`) -/

/-- The steps of chain `j` of `leaf`, calls `idx ..` from position `pos`, the first reading `x`. -/
def chainCalls (p : Params) (seed : Bytes) (leaf j : Nat) : Nat → Nat → Nat → Seg → List Call
  | _, _, 0, _ => []
  | idx, pos, k + 1, x =>
    ⟨[.const (seed ++ adrs 1 leaf j pos), x], none⟩ :: chainCalls p seed leaf j (idx + 1) (pos + 1) k (.digest idx p.n)

/-- What the leaf call reads for a chain of `k` steps at calls `idx ..` started from `x`. -/
def chainEnd (p : Params) (idx k : Nat) (x : Seg) : Seg :=
  if k = 0 then x else .digest (idx + k - 1) p.n

theorem chainCalls_length (p : Params) (seed : Bytes) (leaf j : Nat) :
    ∀ idx pos k x, (chainCalls p seed leaf j idx pos k x).length = k
  | _, _, 0, _ => rfl
  | idx, pos, k + 1, x => by simp [chainCalls, chainCalls_length p seed leaf j (idx + 1) (pos + 1) k]

/-- The chains of a full vote with digits `ds`, chain `j` first at call `start`: their calls and
the leaf call's segments. -/
def chainsFrom (p : Params) (seed : Bytes) (leaf : Nat) : Nat → Nat → List Nat → List Call × List Seg
  | _, _, [] => ([], [])
  | j, start, x :: xs =>
    let rest := chainsFrom p seed leaf (j + 1) (start + (p.w - 1 - x)) xs
    (chainCalls p seed leaf j start x (p.w - 1 - x) (.free p.n) ++ rest.1,
      chainEnd p start (p.w - 1 - x) (.free p.n) :: rest.2)

/-- The path from the node at call `cur` (level `lvl`, index `idx`), `k` levels up; the last call's
digest is fixed to `root`. -/
def pathCalls (p : Params) (seed root : Bytes) : Nat → Nat → Nat → Nat → List Call
  | _, _, _, 0 => []
  | lvl, idx, cur, k + 1 =>
    ⟨.const (seed ++ adrs 3 lvl (idx / 2) 0) ::
        (if idx % 2 = 0 then [.digest cur p.n, .free p.n] else [.free p.n, .digest cur p.n]),
      if k = 0 then some root else none⟩ :: pathCalls p seed root (lvl + 1) (idx / 2) (cur + 1) k

theorem pathCalls_length (p : Params) (seed root : Bytes) :
    ∀ lvl idx cur k, (pathCalls p seed root lvl idx cur k).length = k
  | _, _, _, 0 => rfl
  | lvl, idx, cur, k + 1 => by simp [pathCalls, pathCalls_length p seed root (lvl + 1) (idx / 2) (cur + 1) k]

/-- A segment's encoding in the statement the wiring binds (`dsig_agg::wiring::Call::encode`):
tag `0` with the length and bytes, `1` with the call and width, `2` with the length. -/
def Seg.encode : Seg → Bytes
  | .const b => [0] ++ le64 b.length ++ b
  | .digest c n => [1] ++ le64 c ++ le64 n
  | .free n => [2] ++ le64 n

/-- A call's encoding: the segment count, the segments, then `0`, or `1` with the fixed digest's
length and bytes. -/
def Call.encode (c : Call) : Bytes :=
  le64 c.data.length ++ (c.data.map Seg.encode).flatten ++
    match c.expect with
    | none => [0]
    | some d => [1] ++ le64 d.length ++ d

/-- A call list's encoding (`dsig_agg::wiring::encode_calls`). -/
def encodeCalls (cs : List Call) : Bytes := (cs.map Call.encode).flatten

/-- The leaf a vote message's slot and kind name. -/
def voteLeaf (p : Params) (msg : Bytes) : Nat := leafOf p (readLe ((msg.drop 1).take 8)) (msg.headD 0).toNat

/-- The fixed digest of the top call: the root, on the node call itself when the tree has no levels. -/
def topExpect (p : Params) (key : Bytes) : Option Bytes := if p.height = 0 then some (key.drop p.n) else none

/-- A zero-bit vote's calls from `base`: the leaf opens a free secret, then the path. -/
def zeroCalls (p : Params) (msg key : Bytes) (base : Nat) : List Call :=
  ⟨[.const (key.take p.n ++ adrs 4 (voteLeaf p msg) 0 0), .free p.n], topExpect p key⟩ ::
    pathCalls p (key.take p.n) (key.drop p.n) 0 (voteLeaf p msg) base p.height

/-- A full vote's chains, from call `base + 1`, for the digest `d`. -/
def fullChains (p : Params) (msg key d : Bytes) (base : Nat) : List Call × List Seg :=
  chainsFrom p (key.take p.n) (voteLeaf p msg) 0 (base + 1) (digits p d)

/-- A full vote's calls from `base`: the message digest (fixed to `d`), the chains, the leaf, the
path. -/
def fullCalls (p : Params) (msg key d : Bytes) (base : Nat) : List Call :=
  let seed := key.take p.n
  let ch := fullChains p msg key d base
  ⟨[.const ([0x44] ++ seed ++ key.drop p.n), .free 4, .const msg], some d⟩ :: ch.1 ++
    [⟨.const (seed ++ adrs 2 (voteLeaf p msg) 0 0) :: ch.2, topExpect p key⟩] ++
    pathCalls p seed (key.drop p.n) 0 (voteLeaf p msg) (base + 1 + ch.1.length) p.height

/-- **One vote's calls**, the first at index `base`: `hint` is the full vote's message digest
(`none` for a zero-bit kind). `none` when the message, key or hint cannot describe an accepted
vote, as `dsig_agg::qax::calls::append` refuses them. -/
def qaxCalls (p : Params) (ks : Kinds) (msg key : Bytes) (hint : Option Bytes) (base : Nat) :
    Option (List Call) :=
  if key.length = 2 * p.n ∧ msg.length ≥ 9 ∧ (msg.headD 0).toNat < p.keysPerSlot ∧
      voteLeaf p msg < 2 ^ p.height ∧ voteLeaf p msg < 2 ^ 32 then
    match ks.zeroBit (msg.headD 0).toNat, hint with
    | true, none => if msg.length = 9 then some (zeroCalls p msg key base) else none
    | false, some d =>
      if d.length = 32 ∧ (digits p d).sum = p.target then some (fullCalls p msg key d base) else none
    | _, _ => none
  else none

/-! ## Calls that hold give a signature -/

theorem squeezeWith_length (q : Dsig.Emit.KeccakState → Dsig.Emit.KeccakState) :
    ∀ k pos st, (Dsig.Emit.Duplex.squeezeWith q k pos st).length = k
  | 0, _, _ => rfl
  | k + 1, pos, st => by
    unfold Dsig.Emit.Duplex.squeezeWith
    dsimp only
    split <;> simp [squeezeWith_length q k]

theorem squeezeByteList_length : ∀ k pos st, (Dsig.Emit.squeezeByteList k pos st).length = k
  | 0, _, _ => rfl
  | k + 1, pos, st => by
    unfold Dsig.Emit.squeezeByteList
    dsimp only
    split <;> simp [squeezeByteList_length k]

/-- Both sponges answer 32 bytes. -/
theorem Hash.eval_length (h : Hash) (b : Bytes) : (h.eval b).length = 32 := by
  cases h
  · exact squeezeWith_length _ _ _ _
  · exact squeezeByteList_length _ _ _

theorem segsMsg_pair (o : Nat → Bytes) (a : Bytes) (x : Seg) (g : Nat → Bytes) :
    segsMsg o [.const a, x] g = a ++ x.val o (g 1) := by
  simp [segsMsg, Seg.val]

theorem th_eq (p : Params) (seed adr x : Bytes) : th p seed adr x = (p.hash.eval (seed ++ adr ++ x)).take p.n := rfl

/-- A chain of `k + 1` steps whose calls hold computes what its last call outputs. -/
theorem chain_of_holds (p : Params) (seed : Bytes) (leaf j : Nat) (o : Nat → Bytes) (f : Nat → Nat → Bytes) :
    ∀ k idx pos (x : Seg) (X : Bytes), HoldsFrom p.hash.eval o f (chainCalls p seed leaf j idx pos (k + 1) x) idx →
      x.val o (f idx 1) = X → chain p seed leaf j pos (k + 1) X = (o (idx + k)).take p.n
  | 0, idx, pos, x, X, h, hx => by
    obtain ⟨⟨ho, -, -⟩, -⟩ := h
    simp only [chain, th_eq, Nat.add_zero]
    rw [ho, segsMsg_pair, hx, List.append_assoc]
  | k + 1, idx, pos, x, X, h, hx => by
    obtain ⟨⟨ho, -, -⟩, hr⟩ := h
    have e := chain_of_holds p seed leaf j o f k (idx + 1) (pos + 1) (.digest idx p.n) ((o idx).take p.n) hr rfl
    rw [show idx + (k + 1) = idx + 1 + k by omega, ← e]
    simp only [chain, th_eq]
    rw [ho, segsMsg_pair, hx, List.append_assoc]

/-- The chain values a full vote's signature carries: a chain of no steps is read by the leaf call
(its fill `g`), any other one is its first call's free bytes. -/
def valsFrom (p : Params) (f : Nat → Nat → Bytes) : Nat → List Nat → (Nat → Bytes) → List Bytes
  | _, [], _ => []
  | start, x :: xs, g => (if p.w - 1 - x = 0 then g 0 else f start 1) ::
      valsFrom p f (start + (p.w - 1 - x)) xs (fun k => g (k + 1))

theorem chainsFrom_spec (p : Params) (seed : Bytes) (leaf : Nat) (o : Nat → Bytes) (f : Nat → Nat → Bytes) :
    ∀ (ds : List Nat) (j start : Nat) (g : Nat → Bytes),
      HoldsFrom p.hash.eval o f (chainsFrom p seed leaf j start ds).1 start →
      (((ds.zip (valsFrom p f start ds g)).zipIdx j).map fun ((x, val), i) => chain p seed leaf i x (p.w - 1 - x) val).flatten =
        segsMsg o (chainsFrom p seed leaf j start ds).2 g
  | [], _, _, _, _ => by simp [chainsFrom, valsFrom, segsMsg]
  | x :: xs, j, start, g, h => by
    simp only [chainsFrom] at h ⊢
    rw [holdsFrom_append, chainCalls_length] at h
    simp only [valsFrom, List.zip_cons_cons, List.zipIdx_cons, List.map_cons, List.flatten_cons, segsMsg]
    rw [chainsFrom_spec p seed leaf o f xs (j + 1) (start + (p.w - 1 - x)) (fun k => g (k + 1)) h.2]
    congr 1
    unfold chainEnd
    by_cases hz : p.w - 1 - x = 0
    · simp only [hz, ↓reduceIte]
      rfl
    · simp only [hz, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, p.w - 1 - x = k + 1 := ⟨p.w - 1 - x - 1, by omega⟩
      have h1 := h.1
      rw [hk] at h1 ⊢
      rw [chain_of_holds p seed leaf j o f k start x (.free p.n) (f start 1) h1 rfl]
      simp [Seg.val, show start + (k + 1) - 1 = start + k by omega]

/-- The siblings a path's calls read: the free half of each. -/
def sibsFrom (f : Nat → Nat → Bytes) : Nat → Nat → Nat → List Bytes
  | _, _, 0 => []
  | idx, cur, k + 1 => f (cur + 1) (if idx % 2 = 0 then 2 else 1) :: sibsFrom f (idx / 2) (cur + 1) k

theorem path_spec (p : Params) (seed root : Bytes) (o : Nat → Bytes) (f : Nat → Nat → Bytes) :
    ∀ k lvl idx cur (node : Bytes), HoldsFrom p.hash.eval o f (pathCalls p seed root lvl idx cur k) (cur + 1) →
      node = (o cur).take p.n → climb p seed lvl idx node (sibsFrom f idx cur k) = (o (cur + k)).take p.n
  | 0, _, _, cur, node, _, hn => by simp [climb, sibsFrom, hn]
  | k + 1, lvl, idx, cur, node, h, hn => by
    obtain ⟨⟨ho, -, -⟩, hr⟩ := h
    simp only [sibsFrom, climb]
    rw [show cur + (k + 1) = cur + 1 + k by omega]
    apply path_spec p seed root o f k (lvl + 1) (idx / 2) (cur + 1) _ hr
    rw [ho, th_eq, th_eq]
    by_cases he : idx % 2 = 0
    · simp [he, segsMsg, Seg.val, hn, List.append_assoc]
    · simp [he, segsMsg, Seg.val, hn, List.append_assoc]

theorem path_expect (p : Params) (seed root : Bytes) (o : Nat → Bytes) (f : Nat → Nat → Bytes) :
    ∀ k lvl idx cur, HoldsFrom p.hash.eval o f (pathCalls p seed root lvl idx cur (k + 1)) (cur + 1) →
      (o (cur + (k + 1))).take root.length = root
  | 0, lvl, idx, cur, h => h.1.2.2 root (by simp [pathCalls])
  | k + 1, lvl, idx, cur, h => by
    rw [show cur + (k + 1 + 1) = cur + 1 + (k + 1) by omega]
    exact path_expect p seed root o f k (lvl + 1) (idx / 2) (cur + 1) h.2

theorem readLe_le32 (x : Nat) (hx : x < 2 ^ 32) : readLe (le32 x) = x := by
  simp only [le32, readLe, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

theorem le32_readLe (b : Bytes) (hb : b.length = 4) : le32 (readLe b) = b := by
  match b, hb with
  | [a, b, c, d], _ =>
    simp only [le32, readLe, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
      simp only [Nat.toUInt8, UInt8.toNat_ofNat'] <;> have := a.toNat_lt <;> have := b.toNat_lt <;>
      have := c.toNat_lt <;> have := d.toNat_lt <;> omega

theorem chunks_flatten (n : Nat) : ∀ (l : List Bytes) (r : Bytes), (∀ x ∈ l, x.length = n) →
    chunks n l.length (l.flatten ++ r) = l
  | [], _, _ => rfl
  | x :: xs, r, h => by
    have hx := h x (by simp)
    simp only [List.length_cons, chunks, List.flatten_cons, List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
      chunks_flatten n xs r (fun y hy => h y (by simp [hy]))]

theorem length_flatten_of (n : Nat) : ∀ (l : List Bytes), (∀ x ∈ l, x.length = n) → l.flatten.length = l.length * n
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      length_flatten_of n xs (fun y hy => h y (by simp [hy])), h x (by simp)]
    rw [Nat.succ_mul]; omega

theorem valsFrom_length (p : Params) (f : Nat → Nat → Bytes) :
    ∀ (ds : List Nat) start g, (valsFrom p f start ds g).length = ds.length
  | [], _, _ => rfl
  | x :: xs, start, g => by simp [valsFrom, valsFrom_length p f xs]

/-- Every chain value of the signature has `n` bytes. -/
theorem valsFrom_lengths (p : Params) (seed : Bytes) (leaf : Nat) (o : Nat → Bytes) (f : Nat → Nat → Bytes) :
    ∀ (ds : List Nat) (j start : Nat) (g : Nat → Bytes),
      HoldsFrom p.hash.eval o f (chainsFrom p seed leaf j start ds).1 start →
      FreeLengths (chainsFrom p seed leaf j start ds).2 g → ∀ x ∈ valsFrom p f start ds g, x.length = p.n
  | [], _, _, _, _, _ => by simp [valsFrom]
  | x :: xs, j, start, g, h, hl => by
    simp only [chainsFrom] at h hl
    rw [holdsFrom_append, chainCalls_length] at h
    intro y hy
    simp only [valsFrom, List.mem_cons] at hy
    rcases hy with rfl | hy
    · unfold chainEnd at hl
      by_cases hz : p.w - 1 - x = 0
      · simp only [hz, ↓reduceIte, FreeLengths] at hl ⊢
        exact hl.1
      · obtain ⟨k, hk⟩ : ∃ k, p.w - 1 - x = k + 1 := ⟨p.w - 1 - x - 1, by omega⟩
        have h1 := h.1
        rw [hk] at h1
        simp only [hz, ↓reduceIte]
        have := h1.1.2.1
        simp [FreeLengths] at this
        exact this
    · have hl' : FreeLengths (chainsFrom p seed leaf (j + 1) (start + (p.w - 1 - x)) xs).2 (fun k => g (k + 1)) := by
        unfold chainEnd at hl
        split at hl
        · exact hl.2
        · exact hl
      exact valsFrom_lengths p seed leaf o f xs (j + 1) _ _ h.2 hl' y hy

theorem sibsFrom_length (f : Nat → Nat → Bytes) : ∀ idx cur k, (sibsFrom f idx cur k).length = k
  | _, _, 0 => rfl
  | idx, cur, k + 1 => by simp [sibsFrom, sibsFrom_length f (idx / 2) (cur + 1) k]

theorem sibsFrom_lengths (p : Params) (seed root : Bytes) (o : Nat → Bytes) (f : Nat → Nat → Bytes) :
    ∀ k lvl idx cur, HoldsFrom p.hash.eval o f (pathCalls p seed root lvl idx cur k) (cur + 1) →
      ∀ x ∈ sibsFrom f idx cur k, x.length = p.n
  | 0, _, _, _, _ => by simp [sibsFrom]
  | k + 1, lvl, idx, cur, h => by
    intro y hy
    simp only [sibsFrom, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have := h.1.2.1
      by_cases he : idx % 2 = 0 <;> simp [he, FreeLengths] at this ⊢ <;> exact this
    · exact sibsFrom_lengths p seed root o f k (lvl + 1) (idx / 2) (cur + 1) h.2 y hy

/-- The signature calls that hold for a full vote stand for. -/
def fullSig (p : Params) (msg key d : Bytes) (base : Nat) (f : Nat → Nat → Bytes) : Bytes :=
  let L := base + 1 + (fullChains p msg key d base).1.length
  le32 (voteLeaf p msg) ++ (f base 1 ++
    ((valsFrom p f (base + 1) (digits p d) (fun k => f L (k + 1))).flatten ++ (sibsFrom f (voteLeaf p msg) L p.height).flatten))

/-- The signature calls that hold for a zero-bit vote stand for. -/
def zeroSig (p : Params) (msg : Bytes) (base : Nat) (f : Nat → Nat → Bytes) : Bytes :=
  le32 (voteLeaf p msg) ++ (le32 0 ++ (f base 1 ++ (sibsFrom f (voteLeaf p msg) base p.height).flatten))

theorem root_of_path (p : Params) (key : Bytes) (o : Nat → Bytes) (f : Nat → Nat → Bytes) (leaf cur : Nat)
    (hkey : key.length = 2 * p.n)
    (htop : ∀ e, topExpect p key = some e → (o cur).take e.length = e)
    (hp : HoldsFrom p.hash.eval o f (pathCalls p (key.take p.n) (key.drop p.n) 0 leaf cur p.height) (cur + 1)) :
    (o (cur + p.height)).take p.n = key.drop p.n := by
  have hr : (key.drop p.n).length = p.n := by simp [hkey]; omega
  cases hh : p.height with
  | zero =>
    have := htop (key.drop p.n) (by simp [topExpect, hh])
    rw [hr] at this
    simpa using this
  | succ k =>
    rw [hh] at hp
    have := path_expect p (key.take p.n) (key.drop p.n) o f k 0 leaf cur hp
    rwa [hr] at this

/-- **Calls that hold give a zero-bit vote.** -/
theorem zero_vote_sound (p : Params) (ks : Kinds) (msg key : Bytes) (base : Nat) (o : Nat → Bytes)
    (f : Nat → Nat → Bytes) (hkey : key.length = 2 * p.n) (hmsg : msg.length = 9)
    (hkind : (msg.headD 0).toNat < p.keysPerSlot) (hleaf : voteLeaf p msg < 2 ^ p.height)
    (hleaf32 : voteLeaf p msg < 2 ^ 32) (hz : ks.zeroBit (msg.headD 0).toNat = true)
    (h : HoldsFrom p.hash.eval o f (zeroCalls p msg key base) base) :
    verify p ks msg key (zeroSig p msg base f) = true := by
  obtain ⟨⟨ho, hfl, he⟩, hp⟩ := h
  have hs : (f base 1).length = p.n := by simpa [FreeLengths] using hfl
  have hsib := sibsFrom_lengths p _ _ o f p.height 0 (voteLeaf p msg) base hp
  have hroot := root_of_path p key o f (voteLeaf p msg) base hkey he hp
  have hnode : zeroLeaf p (key.take p.n) (voteLeaf p msg) (f base 1) = (o base).take p.n := by
    rw [zeroLeaf, th_eq, ho]
    simp [segsMsg, Seg.val, List.append_assoc]
  have hclimb := path_spec p (key.take p.n) (key.drop p.n) o f p.height 0 (voteLeaf p msg) base _ hp hnode
  have h4 : (le32 (voteLeaf p msg)).length = 4 := by simp [le32]
  have h0 : (le32 0).length = 4 := by simp [le32]
  have hs1 : (zeroSig p msg base f).take 4 = le32 (voteLeaf p msg) := List.take_left' h4
  have hs2 : ((zeroSig p msg base f).drop 4).take 4 = le32 0 := by
    rw [zeroSig, List.drop_left' h4, List.take_left' h0]
  have hs3 : (zeroSig p msg base f).drop 8 = f base 1 ++ (sibsFrom f (voteLeaf p msg) base p.height).flatten := by
    rw [zeroSig, ← List.append_assoc, List.drop_left' (by simp [le32])]
  unfold verify
  simp only [hz, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  rw [hs1, hs2, hs3, readLe_le32 _ hleaf32, show readLe (le32 0) = 0 by decide, List.take_left' hs, List.drop_left' hs]
  have hc := chunks_flatten p.n (sibsFrom f (voteLeaf p msg) base p.height) [] hsib
  rw [sibsFrom_length, List.append_nil] at hc
  rw [hc, hclimb, hroot]
  refine ⟨⟨hkey, by omega, hkind, rfl, hleaf⟩, hmsg, rfl, ?_, rfl⟩
  simp only [zeroSig, List.length_append, h4, h0, hs, length_flatten_of p.n _ hsib, sibsFrom_length]
  rw [Nat.add_mul]; omega

/-- **Calls that hold give a full vote.** -/
theorem full_vote_sound (p : Params) (ks : Kinds) (msg key d : Bytes) (base : Nat) (o : Nat → Bytes)
    (f : Nat → Nat → Bytes) (hkey : key.length = 2 * p.n) (hmsg : msg.length ≥ 9)
    (hkind : (msg.headD 0).toNat < p.keysPerSlot) (hleaf : voteLeaf p msg < 2 ^ p.height)
    (hleaf32 : voteLeaf p msg < 2 ^ 32) (hz : ks.zeroBit (msg.headD 0).toNat = false)
    (hd : d.length = 32) (hsum : (digits p d).sum = p.target)
    (h : HoldsFrom p.hash.eval o f (fullCalls p msg key d base) base) :
    verify p ks msg key (fullSig p msg key d base f) = true := by
  -- the parts of the layout
  let ch := fullChains p msg key d base
  let L := base + 1 + ch.1.length
  let g : Nat → Bytes := fun k => f L (k + 1)
  let vals := valsFrom p f (base + 1) (digits p d) g
  let sibs := sibsFrom f (voteLeaf p msg) L p.height
  unfold fullCalls at h
  rw [holdsFrom_append, holdsFrom_append] at h
  obtain ⟨⟨⟨⟨hod, hfd, hed⟩, hch⟩, ⟨hol, hfl, hel⟩, -⟩, hp⟩ := h
  rw [show base + (_ :: (fullChains p msg key d base).1).length = L by simp [L, ch]; omega] at hol hfl hel
  rw [List.length_append, List.length_cons, List.length_singleton,
    show base + ((fullChains p msg key d base).1.length + 1 + 1) = L + 1 by simp [L, ch]; omega] at hp
  -- the message digest
  have hc4 : (f base 1).length = 4 := by simpa [FreeLengths] using hfd
  have hob : o base = d := by
    have e := hed d rfl
    have hl : (o base).length = 32 := by rw [hod]; exact Hash.eval_length _ _
    rw [hd, List.take_of_length_le (by omega)] at e
    exact e
  have hdig : digest p (key.take p.n) (key.drop p.n) msg (readLe (f base 1)) = d := by
    rw [← hob, hod, digest, le32_readLe _ hc4]
    simp [segsMsg, Seg.val, List.append_assoc]
  -- the chains and the leaf
  have hfl' : FreeLengths ch.2 g := by simpa [FreeLengths] using hfl
  have hvl := valsFrom_lengths p (key.take p.n) (voteLeaf p msg) o f (digits p d) 0 (base + 1) g hch hfl'
  have hvn : vals.length = p.v := by simp [vals, valsFrom_length, digits_length]
  have hends := chainsFrom_spec p (key.take p.n) (voteLeaf p msg) o f (digits p d) 0 (base + 1) g hch
  have hleafv : fullLeaf p (key.take p.n) (voteLeaf p msg) (digits p d) vals = (o L).take p.n := by
    rw [fullLeaf, th_eq, hol]
    simp only [segsMsg, Seg.val, List.append_assoc]
    exact congrArg (fun t => List.take p.n (p.hash.eval (key.take p.n ++ (adrs 2 (voteLeaf p msg) 0 0 ++ t)))) hends
  -- the path
  have hsl := sibsFrom_lengths p _ _ o f p.height 0 (voteLeaf p msg) L hp
  have hroot := root_of_path p key o f (voteLeaf p msg) L hkey hel hp
  have hclimb := path_spec p (key.take p.n) (key.drop p.n) o f p.height 0 (voteLeaf p msg) L _ hp hleafv
  -- the signature's fields
  have h4 : (le32 (voteLeaf p msg)).length = 4 := by simp [le32]
  have hfv : vals.flatten.length = p.v * p.n := by rw [length_flatten_of p.n _ hvl, hvn]
  have hs1 : (fullSig p msg key d base f).take 4 = le32 (voteLeaf p msg) := List.take_left' h4
  have hs2 : ((fullSig p msg key d base f).drop 4).take 4 = f base 1 := by
    rw [fullSig, List.drop_left' h4, List.take_left' hc4]
  have hs3 : (fullSig p msg key d base f).drop 8 = vals.flatten ++ sibs.flatten := by
    rw [fullSig, ← List.append_assoc, List.drop_left' (by simp [h4, hc4])]
  have hcv : chunks p.n p.v (vals.flatten ++ sibs.flatten) = vals := by
    have := chunks_flatten p.n vals sibs.flatten hvl
    rwa [hvn] at this
  have hcs : chunks p.n p.height sibs.flatten = sibs := by
    have := chunks_flatten p.n sibs [] hsl
    rwa [sibsFrom_length, List.append_nil] at this
  unfold verify
  simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  rw [hs1, hs2, hs3, readLe_le32 _ hleaf32, hdig, hcv, List.drop_left' hfv, hcs]
  refine ⟨⟨hkey, hmsg, hkind, rfl, hleaf⟩, ?_, hsum, ?_⟩
  · have hfv' : (valsFrom p f (base + 1) (digits p d) fun k =>
        f (base + 1 + (fullChains p msg key d base).fst.length) (k + 1)).flatten.length = p.v * p.n := hfv
    have hsf : (sibsFrom f (voteLeaf p msg) (base + 1 + (fullChains p msg key d base).fst.length)
        p.height).flatten.length = p.height * p.n := by
      have := length_flatten_of p.n _ hsl
      rw [sibsFrom_length] at this
      exact this
    simp only [fullSig, List.length_append, h4, hc4, hfv', hsf, Params.pathBytes]
    rw [Nat.add_mul]; omega
  · rw [hclimb, hroot]

/-- The signature the calls of a vote carry in their free bytes `f`, as `qaxCalls` lays them out. -/
def voteSig (p : Params) (ks : Kinds) (msg key : Bytes) (hint : Option Bytes) (base : Nat)
    (f : Nat → Nat → Bytes) : Bytes :=
  match ks.zeroBit (msg.headD 0).toNat, hint with
  | true, none => zeroSig p msg base f
  | false, some d => fullSig p msg key d base f
  | _, _ => []

/-- **Calls laid out for a vote, holding under the scheme's sponge, carry a signature `verify`
accepts** for that message under that key (`voteSig`). -/
theorem qaxCalls_sound (p : Params) (ks : Kinds) (msg key : Bytes) (hint : Option Bytes) (base : Nat)
    (cs : List Call) (hcs : qaxCalls p ks msg key hint base = some cs) (o : Nat → Bytes) (f : Nat → Nat → Bytes)
    (h : HoldsFrom p.hash.eval o f cs base) : verify p ks msg key (voteSig p ks msg key hint base f) = true := by
  unfold qaxCalls at hcs
  split at hcs
  · next hg =>
    obtain ⟨hkey, hmsg, hkind, hleaf, hleaf32⟩ := hg
    rcases hb : ks.zeroBit (msg.headD 0).toNat with _ | _ <;> rcases hint with _ | d <;> simp only [hb] at hcs
    · simp at hcs
    · split at hcs
      · next hd =>
        cases hcs
        simp only [voteSig, hb]
        exact full_vote_sound p ks msg key d base o f hkey hmsg hkind hleaf hleaf32 hb hd.1 hd.2 h
      · simp at hcs
    · split at hcs
      · next hm =>
        cases hcs
        simp only [voteSig, hb]
        exact zero_vote_sound p ks msg key base o f hkey hm hkind hleaf hleaf32 hb h
      · simp at hcs
    · simp at hcs
  · simp at hcs

/-! ## The certificate -/

/-- A certificate's calls: the votes of `keys` (the included voters' keys in rank order) on `msg`,
laid out one after another from call `base` with their hints (`dsig_agg::qax::CertStatement::calls`). -/
def certCalls (p : Params) (ks : Kinds) (msg : Bytes) : List Bytes → List (Option Bytes) → Nat → Option (List Call)
  | [], [], _ => some []
  | key :: keys, h :: hs, base =>
    match qaxCalls p ks msg key h base with
    | none => none
    | some cs =>
      match certCalls p ks msg keys hs (base + cs.length) with
      | none => none
      | some rest => some (cs ++ rest)
  | _, _, _ => none

/-- The signatures the calls of a certificate carry in their free bytes `f`, one per key, in order. -/
def certSigs (p : Params) (ks : Kinds) (msg : Bytes) (f : Nat → Nat → Bytes) :
    List Bytes → List (Option Bytes) → Nat → List Bytes
  | [], _, _ => []
  | _ :: _, [], _ => []
  | key :: keys, h :: hs, base =>
    match qaxCalls p ks msg key h base with
    | none => []
    | some cs => voteSig p ks msg key h base f :: certSigs p ks msg f keys hs (base + cs.length)

/-- Calls laid out for a certificate and holding give every included voter the signature they
carry (`certSigs`), which `verify` accepts, in order. -/
theorem certCalls_sound (p : Params) (ks : Kinds) (msg : Bytes) (o : Nat → Bytes) (f : Nat → Nat → Bytes) :
    ∀ (keys : List Bytes) (hints : List (Option Bytes)) (base : Nat) (cs : List Call),
      certCalls p ks msg keys hints base = some cs → HoldsFrom p.hash.eval o f cs base →
      (certSigs p ks msg f keys hints base).length = keys.length ∧
        ∀ q ∈ keys.zip (certSigs p ks msg f keys hints base), verify p ks msg q.1 q.2 = true
  | [], [], _, _, _, _ => ⟨by simp [certSigs], by simp⟩
  | key :: keys, h :: hs, base, cs, hc, hh => by
    simp only [certCalls] at hc
    split at hc
    · simp at hc
    · next one hone =>
      split at hc
      · simp at hc
      · next rest hrest =>
        cases hc
        rw [holdsFrom_append] at hh
        have hsig := qaxCalls_sound p ks msg key h base one hone o f hh.1
        obtain ⟨hl, hv⟩ := certCalls_sound p ks msg o f keys hs _ rest hrest hh.2
        simp only [certSigs, hone]
        refine ⟨by simp [hl], ?_⟩
        intro q hq
        simp only [List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hsig
        · exact hv q hq
  | [], _ :: _, _, _, hc, _ => by simp [certCalls] at hc
  | _ :: _, [], _, _, hc, _ => by simp [certCalls] at hc

/-- A vote message votes for `hash` at `slot` when it is the kind-`kind` message on them. -/
def votesAs (kind : Nat) : Bytes → Nat → Bytes → Prop := fun m slot hash => m = message kind slot hash

theorem mem_zip_map {vs : List Voter} {key : Voter → Bytes} {msg : Bytes} :
    ∀ {sigs : List Bytes} {v : Voter} {m sg : Bytes}, (v, (m, sg)) ∈ vs.zip (sigs.map fun sg => (msg, sg)) →
      m = msg ∧ (key v, sg) ∈ (vs.map key).zip sigs := by
  induction vs with
  | nil => intro sigs v m sg h; simp at h
  | cons w ws ih =>
    intro sigs v m sg h
    cases sigs with
    | nil => simp at h
    | cons s ss =>
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact (ih h).imp id Or.inr

/-- The votes that the calls of a certificate for `(slot, hash, bits)` carry with the hints `hints` and
the free bytes `f`: the included voters' signatures `certSigs` on the kind-`kind` message. -/
def certVotes (p : Params) (ks : Kinds) (key : Voter → Bytes) (kind : Nat) (s : Schedule) (slot : Nat)
    (hash : Bytes) (bits : List Bool) (hints : List (Option Bytes)) (f : Nat → Nat → Bytes) : Votes :=
  ⟨bits, (certSigs p ks (message kind slot hash) f ((select (ranks s) bits).map key) hints 0).map
    fun sg => (message kind slot hash, sg)⟩

/-- **A certificate from calls**: the public checks of the threshold and calls laid out for the
included voters that hold under the sponge with the free bytes `f` give the votes they carry
(`certVotes`), which finalize under `certificate`. -/
theorem certificate_of_calls {p : Params} {ks : Kinds} {key : Voter → Bytes} {num den kind : Nat}
    {s : Schedule} (slot : Nat) (hash : Bytes) (bits : List Bool) (hints : List (Option Bytes))
    (cs : List Call) (hlen : bits.length ≤ (ranks s).length) (hpos : 0 < weight (ranks s))
    (hq : num * weight (ranks s) ≤ den * weight (select (ranks s) bits))
    (hcs : certCalls p ks (message kind slot hash) ((select (ranks s) bits).map key) hints 0 = some cs)
    {o : Nat → Bytes} {f : Nat → Nat → Bytes} (hh : HoldsFrom p.hash.eval o f cs 0) :
    (certificate p ks key (votesAs kind) num den).Finalizes s (certVotes p ks key kind s slot hash bits hints f) slot hash := by
  obtain ⟨hl, hv⟩ := certCalls_sound p ks _ o f _ hints 0 cs hcs hh
  show (certificate p ks key (votesAs kind) num den).Finalizes s
    ⟨bits, (certSigs p ks (message kind slot hash) f ((select (ranks s) bits).map key) hints 0).map
      fun sg => (message kind slot hash, sg)⟩ slot hash
  generalize certSigs p ks (message kind slot hash) f ((select (ranks s) bits).map key) hints 0 = sigs at hl hv ⊢
  unfold certificate signed
  refine ⟨hlen, hpos, hq, ?_, ?_⟩
  · rw [List.length_map, hl, List.length_map]
  rintro ⟨v, m, sg⟩ hm
  obtain ⟨hm', hk⟩ := mem_zip_map (key := key) hm
  subst hm'
  have hvk : verify p ks (message kind slot hash) (key v) sg = true := hv (key v, sg) hk
  exact ⟨hvk, rfl⟩

/-- What an extractor finds in a certificate proof at a statement: the hints, and the outputs and
free bytes of the calls. -/
structure CertWit where
  hints : List (Option Bytes)
  out : Nat → Bytes
  free : Nat → Nat → Bytes

/-- **What a certificate proof must establish**, of the receipt `r` with the bitmap `bits` and
the witness `w slot hash` an extractor finds in it: accepted for `(slot, hash, bits)`, it gives
Votor's threshold over the schedule's stakes (`bits` no longer than the ranks, positive total,
`num * total <= den * signed`; the verifier checks these on the public roster) and calls laid out
for the included voters' keys, with the witness's hints, that hold under the scheme's sponge with
the witness's outputs and free bytes.

It is said of a receipt shown. Of every receipt the verifier would accept it is false of any proof
shorter than its witness, which accepts proofs of false statements that nobody finds.

Who discharges it: the threshold is `dsig_agg::qax::CertStatement::check`; the calls holding is
`Solana.QAx.certCircuitSound_of_table` from the table obligations `CertTableSound` (the
Keccak-GKR rows and the wiring sumcheck over the calls' block equations, its point drawn after
the transcript absorbed the statement digest and the hints). -/
def CertCircuitSound (p : Params) (ks : Kinds) (key : Voter → Bytes) (kind num den : Nat) (s : Schedule)
    (accepts : Bytes → Nat → Bytes → List Bool → Prop) (r : Bytes) (bits : List Bool)
    (w : Nat → Bytes → CertWit) : Prop :=
  ∀ slot hash, accepts r slot hash bits →
    bits.length ≤ (ranks s).length ∧ 0 < weight (ranks s) ∧
      num * weight (ranks s) ≤ den * weight (select (ranks s) bits) ∧
      ∃ cs, certCalls p ks (message kind slot hash) ((select (ranks s) bits).map key) (w slot hash).hints 0 = some cs ∧
        HoldsFrom p.hash.eval (w slot hash).out (w slot hash).free cs 0

/-- The votes a receipt with the bitmap `bits` stands for, with the witness `w` extracted from it. -/
def witVotes (p : Params) (ks : Kinds) (key : Voter → Bytes) (kind : Nat) (s : Schedule) (bits : List Bool)
    (w : Nat → Bytes → CertWit) (slot : Nat) (hash : Bytes) : Votes :=
  certVotes p ks key kind s slot hash bits (w slot hash).hints (w slot hash).free

/-- **Two qAx certificate proofs are as safe as the votes they stand for**, given what their
circuit must establish of each (`CertCircuitSound`): `proved_safe` with its `sound` hypotheses
discharged by `certificate_of_calls`, the votes extracted being the signatures the calls carry. -/
theorem proved_safe_of_calls {p : Params} {ks : Kinds} {key : Voter → Bytes} {kind num den : Nat}
    {s : Schedule} {accepts : Bytes → Nat → Bytes → List Bool → Prop} {e e' : Bytes × List Bool}
    {w w' : Nat → Bytes → CertWit}
    (circuit : CertCircuitSound p ks key kind num den s accepts e.1 e.2 w)
    (circuit' : CertCircuitSound p ks key kind num den s accepts e'.1 e'.2 w') (bad : Voter → Bool)
    (faults : den * weight ((ranks s).filter bad) + den * weight (ranks s) < 2 * num * weight (ranks s))
    (honest : ∀ slot x y, HonestSigners (scheme p ks) key (votesAs kind) s bad
      ((witVotes p ks key kind s e.2 w slot x).signed ++ (witVotes p ks key kind s e'.2 w' slot y).signed)) :
    (proved accepts).Agree s e e' :=
  proved_safe (ext := witVotes p ks key kind s e.2 w) (ext' := witVotes p ks key kind s e'.2 w')
    (fun slot hash h => by
      obtain ⟨hlen, hpos, hq, cs, hcs, hold⟩ := circuit slot hash h
      exact certificate_of_calls slot hash e.2 _ cs hlen hpos hq hcs hold)
    (fun slot hash h => by
      obtain ⟨hlen, hpos, hq, cs, hcs, hold⟩ := circuit' slot hash h
      exact certificate_of_calls slot hash e'.2 _ cs hlen hpos hq hcs hold) bad faults honest

end Solana.QAx

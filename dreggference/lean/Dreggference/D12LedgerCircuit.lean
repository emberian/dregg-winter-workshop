-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12Ledger
import PanZk.Pool.Pool5SpendSlabEmit
import PanZk.Pool.Pool5PayWordSlabEmit

/-!
# What the spend and PayWord circuits' soundness gives the ordered ledger

`D12Ledger.Exact` is the premise under which the ledger's appends keep every
vault exactly equal to what unspent notes claim (`D12Ledger.conserved`).
It is derived here from the conclusions of
`PanZk.Pool.Pool5Spend.pool5SpendCircuit_sat_implies_traced` (a spend, `spend_exact`)
and `PanZk.Pool.Pool5PayWord.pool5PayWordSettleCircuit_sound` (a PayWord
collection, `collect_exact`), for a ledger whose positions are the openings
the wallets hold (`Honest`) and whose new positions open to the outputs'
commitments, or else one of the events `Broken` names: two distinct messages
with one digest, an authenticated path whose every version repeats a node
digest, or a commitment with the all-zero digest of the empty leaf.

A spend burns its real inputs' nullifiers and, for a dummy input, the
nullifier of a leaf index with bit 63 set (`ValidInput5.hdummyIdx`). A
position's nullifier hashes its own index, below `2 ^ 63`, so a burned
nullifier is a position's only when that position is the real input it
names (`leaf_nf_index`). `D12Ledger.Fresh`, that new positions bring
nullifiers of their own, follows the same way from the openings
(`step_fresh`). `conserved_of_verified` assembles these along any sequence
of appends whose proofs satisfy the circuits (`AllVerified`): from the empty
ledger, every asset's vault is exactly what its unspent notes claim, or a
`Broken` event occurred.

The finite log `Q` covers the wallet calls in `Opens` and the messages read from
each admitted trace (`spendQueries`, `collectQueries`). The caller fixes it before
the conclusion. Path collisions name a recorded nullifier's slot and supply the
path's own calls together with their tree counterparts. The log is proof data
and need never be published to the host.

A ledger value is the little-endian number of the words the circuit uses
(`enc`): a commitment, an asset or a nullifier is four words.
-/
namespace Dreggference.D12LedgerCircuit
open D12Ledger PanZk.Pool.Pool5Spend PanZk.Pool.PoolSpend PanZk.Pool.Pool5PayWord
set_option autoImplicit false

/-- Words as one little-endian number. -/
def enc : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * enc xs

theorem enc_inj : ∀ {a b : List (BitVec 64)}, a.length = b.length → enc a = enc b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, len, e => by
    simp only [enc] at e
    have hx := x.isLt
    have hy := y.isLt
    have lo : x.toNat = y.toNat := by omega
    have hi : enc xs = enc ys := by omega
    rw [BitVec.toNat_inj.mp lo, enc_inj (by simpa using len) hi]

theorem hash32Lo_length (tag : List UInt8) (ws : List (BitVec 64)) : (hash32Lo tag ws).length = 4 :=
  rfl

theorem pkPrf5_length (sk : List (BitVec 64)) : (pkPrf5 sk).length = 4 := rfl

theorem payWordChanKey_length (a b : List (BitVec 64)) : (payWordChanKey a b).length = 4 := rfl

/-- The nullifier call whose leaf position is being compared. -/
def NfQuery (sk cm : List (BitVec 64)) (i : BitVec 64) (scope : List (BitVec 64)) : SpongeQuery :=
  (nf5Tag, sk ++ cm ++ [i] ++ scope)

/-- A commitment and index named by a recorded nullifier. The fixed lengths pin the
split into key, commitment, index and scope. -/
def RecordedSlot (Q : List SpongeQuery) (cm : List (BitVec 64)) (idx : Nat) : Prop :=
  ∃ (sk : List (BitVec 64)) (i : BitVec 64) (sc : List (BitVec 64)),
    sk.length = 4 ∧ cm.length = 4 ∧ sc.length = 4 ∧ NfQuery sk cm i sc ∈ Q ∧ i.toNat = idx

/-- The exceptions to ledger exactness, relative to a fixed finite log. A path exception
must name a recorded slot and supply a real collision on a path to this tree. The zero
sentinel is separate because the empty leaf is a constant. -/
def Broken (d : Nat) (pool : Pool) (Q : List SpongeQuery) : Prop :=
  TraceCollision Q ∨
    (∃ cm idx, RecordedSlot Q cm idx ∧ PathsCollide d pool cm idx) ∨
    (∃ ws, (note5Tag, ws) ∈ Q ∧ hash32Lo note5Tag ws = emptyLeaf)

variable {Q : List SpongeQuery}

theorem TraceCollision.broken {d : Nat} {pool : Pool} (h : TraceCollision Q) : Broken d pool Q :=
  .inl h

/-- A break yields a pair of distinct one-block preimages from the log or a witnessed
authentication path, or a logged note hitting the reserved empty digest. -/
theorem Broken.evidence {d : Nat} {p : Pool} (h : Broken d p Q) :
    TraceCollision Q ∨
    (∃ cm idx, RecordedSlot Q cm idx ∧ idx < 4 ^ d ∧
      ∃ ps : List QuadStep, ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧
        pathRoot ps cm = pool5Root d p ∧ pathIdx ps 0 = idx ∧
        TraceCollision (pathQueries (poolLeaf p) ps cm 0)) ∨
    (∃ ws, (note5Tag, ws) ∈ Q ∧ hash32Lo note5Tag ws = emptyLeaf) := by
  rcases h with c | ⟨cm, idx, recSlot, paths⟩ | z
  · exact .inl c
  · exact .inr (.inl ⟨cm, idx, recSlot, paths.lt, paths.witness⟩)
  · exact .inr (.inr z)

/-- Local injectivity suffices. For a recorded slot that authenticates, it suffices to
check one opening (for instance the trace's own), since PathsCollide covers every one. -/
theorem not_broken_of_injOn {d : Nat} {p : Pool}
    (inj : ∀ tag a b, (tag, a) ∈ Q → (tag, b) ∈ Q → hash32Lo tag a = hash32Lo tag b → a = b)
    (nonzero : ∀ ws, (note5Tag, ws) ∈ Q → hash32Lo note5Tag ws ≠ emptyLeaf)
    (clean : ∀ cm idx, RecordedSlot Q cm idx → QuadMemberAt d (pool5Root d p) cm idx →
      ∃ ps : List QuadStep, ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧
        pathRoot ps cm = pool5Root d p ∧ pathIdx ps 0 = idx ∧
        ¬ TraceCollision (pathQueries (poolLeaf p) ps cm 0)) : ¬ Broken d p Q := by
  rintro (⟨tag, a, b, ha, hb, _, _, ne, eq⟩ | ⟨cm, idx, r, c⟩ | ⟨ws, hw, z⟩)
  · exact ne (inj tag a b ha hb eq)
  · obtain ⟨ps, len, wf, root, pos, _⟩ := c.witness
    obtain ⟨qs, l, w, e, i, ok⟩ := clean cm idx r ⟨ps, len, wf, root, pos⟩
    exact ok (c.onPath qs l w e i)
  · exact nonzero ws hw z

/-- Unconditional non-vacuity for the concrete hash, at every depth and every pool. -/
theorem not_broken_nil (d : Nat) (p : Pool) : ¬ Broken d p [] := by
  rintro (c | ⟨_, _, ⟨_, _, _, _, _, _, m, _⟩, _⟩ | ⟨_, m, _⟩)
  · exact not_traceCollision_nil c
  · exact List.not_mem_nil m
  · exact List.not_mem_nil m

/-- The opening of one position: a note and the key its nullifier is made with. -/
structure Opening where
  key : List (BitVec 64)
  guard : List (BitVec 64)
  asset : List (BitVec 64)
  amt : BitVec 64
  owner : List (BitVec 64)
  app : List (BitVec 64)
  salt : List (BitVec 64)

def Opening.cm (o : Opening) : List (BitVec 64) := note5Commit o.asset o.amt o.owner o.app o.salt

/-- Ledger note `n` at position `j` of a pool with scope `scope` is the opening
`o`: its commitment, asset and amount are the opening's, its nullifier is the
opening key's at `j`, an ordinary note (zero application tag) is owned by
its key, and any other note is a PayWord channel note of its key. -/
def Opens (Q : List SpongeQuery) (scope : List (BitVec 64)) (j : Nat) (n : Note) (o : Opening) : Prop :=
  o.key.length = 4 ∧ o.guard.length = 4 ∧ o.asset.length = 4 ∧ o.owner.length = 4 ∧
    o.app.length = 4 ∧ o.salt.length = 3 ∧
    n.cm = enc o.cm ∧ n.asset = enc o.asset ∧ n.amount = o.amt.toNat ∧
    n.nf = enc (note5Nullifier o.key o.cm (BitVec.ofNat 64 j) scope) ∧
    (note5Tag, note5Words o.asset o.amt o.owner o.app o.salt) ∈ Q ∧
    NfQuery o.key o.cm (BitVec.ofNat 64 j) scope ∈ Q ∧
    (o.app = List.replicate 4 0#64 → o.owner = ownerRoot5 (pkPrf5 o.key) o.guard ∧
      (pk5Tag, o.key) ∈ Q ∧ (own5Tag, pkPrf5 o.key ++ o.guard) ∈ Q) ∧
    (o.app ≠ List.replicate 4 0#64 →
      ∃ r : List (BitVec 64), r.length = 4 ∧ o.owner = payWordNoteOwnerRoot o.key r ∧
        (payWordNoteOwnerTag, o.key ++ r) ∈ Q)

/-- Every position of the ledger is the opening of the same index. -/
def Honest (Q : List SpongeQuery) (scope : List (BitVec 64)) (s : State) (os : List Opening) : Prop :=
  ∃ len : os.length = s.leaves.length,
    ∀ j (h : j < os.length), Opens Q scope j (s.leaves[j]'(len ▸ h)) os[j]

/-- The commitment tree of the first positions' openings. -/
def pool (os : List Opening) : Pool := fun j => (os[j]?).map Opening.cm

theorem pool_length (os : List Opening) : ∀ j leaf, pool os j = some leaf → leaf.length = 4 := by
  intro j leaf h
  simp only [pool, Option.map_eq_some_iff] at h
  obtain ⟨o, -, rfl⟩ := h
  exact hash32Lo_length _ _

/-- Two openings of one commitment are one opening, or the commitment
function collides. -/
private theorem commit_same {a1 o1 t1 s1 a2 o2 t2 s2 : List (BitVec 64)} {v1 v2 : BitVec 64}
    (ha1 : a1.length = 4) (ho1 : o1.length = 4) (ht1 : t1.length = 4) (hs1 : s1.length = 3)
    (ha2 : a2.length = 4) (ho2 : o2.length = 4) (ht2 : t2.length = 4) (hs2 : s2.length = 3)
    (q1 : (note5Tag, note5Words a1 v1 o1 t1 s1) ∈ Q)
    (q2 : (note5Tag, note5Words a2 v2 o2 t2 s2) ∈ Q)
    (hcm : note5Commit a1 v1 o1 t1 s1 = note5Commit a2 v2 o2 t2 s2) {d : Nat} {p : Pool} :
    ((a1, v1, o1, t1, s1) = (a2, v2, o2, t2, s2)) ∨ Broken d p Q := by
  by_cases e : (a1, v1, o1, t1, s1) = (a2, v2, o2, t2, s2)
  · exact Or.inl e
  · have col := pool5_distinct_note_openings_collision a1 o1 t1 s1 a2 o2 t2 s2 v1 v2
      ha1 ho1 ht1 hs1 ha2 ho2 ht2 hs2 hcm e
    exact .inr (TraceCollision.broken (col.mono (by
      simpa only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        using And.intro q1 q2)))

/-- One hash under one tag: equal digests of short messages are equal
messages, or a collision. -/
private theorem digest_same {tag : List UInt8} {a b : List (BitVec 64)}
    (la : tag.length + 8 * a.length ≤ 135) (lb : tag.length + 8 * b.length ≤ 135)
    (qa : (tag, a) ∈ Q) (qb : (tag, b) ∈ Q)
    (h : hash32Lo tag a = hash32Lo tag b) {d : Nat} {p : Pool} : a = b ∨ Broken d p Q := by
  by_cases e : a = b
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨tag, a, b, qa, qb, la, lb, e, h⟩)

/-! ## Nullifiers of positions -/

private theorem nf_bytes {sk cm sc : List (BitVec 64)} {idx : BitVec 64} (hsk : sk.length = 4)
    (hcm : cm.length = 4) (hsc : sc.length = 4) :
    nf5Tag.length + 8 * (sk ++ cm ++ [idx] ++ sc).length ≤ 135 := by
  have := pool5Nullifier_msg_bytes sk cm sc idx hsk hcm hsc
  omega

/-- The nullifier of position `j` hashes the index `j`. -/
theorem leaf_nf {scope : List (BitVec 64)} {s : State} {os : List Opening}
    (honest : Honest Q scope s os) {j : Nat} (hj : j < s.leaves.length) :
    ∃ (key cm : List (BitVec 64)), key.length = 4 ∧ cm.length = 4 ∧
      NfQuery key cm (BitVec.ofNat 64 j) scope ∈ Q ∧
      (s.leaves[j]).nf = enc (note5Nullifier key cm (BitVec.ofNat 64 j) scope) := by
  obtain ⟨len, opens⟩ := honest
  obtain ⟨hk4, -, -, -, -, -, -, -, -, nnf, -, query, -, -⟩ := opens j (len ▸ hj)
  exact ⟨_, _, hk4, hash32Lo_length _ _, query, nnf⟩

/-- A position's nullifier is the nullifier of a message only when that message's index word is
the position, or two distinct nullifier messages share a digest. -/
theorem leaf_nf_index {d : Nat} {p : Pool} {scope : List (BitVec 64)} (hscope : scope.length = 4)
    {s : State} {os : List Opening} (honest : Honest Q scope s os) {j : Nat}
    (hj : j < s.leaves.length) {sk cm sc : List (BitVec 64)} {idx : BitVec 64}
    (hsk : sk.length = 4) (hcm : cm.length = 4) (hsc : sc.length = 4)
    (q : NfQuery sk cm idx sc ∈ Q)
    (e : (s.leaves[j]).nf = enc (note5Nullifier sk cm idx sc)) :
    idx = BitVec.ofNat 64 j ∨ Broken d p Q := by
  obtain ⟨key, cm', hk4, hc4, qj, nnf⟩ := leaf_nf honest hj
  have h : note5Nullifier key cm' (BitVec.ofNat 64 j) scope = note5Nullifier sk cm idx sc :=
    enc_inj ((hash32Lo_length _ _).trans (hash32Lo_length _ _).symm) (nnf.symm.trans e)
  have h' : hash32Lo nf5Tag (key ++ cm' ++ [BitVec.ofNat 64 j] ++ scope) =
      hash32Lo nf5Tag (sk ++ cm ++ [idx] ++ sc) := h
  refine (digest_same (d := d) (p := p) (nf_bytes hk4 hc4 hscope) (nf_bytes hsk hcm hsc) qj q h').imp
    (fun m => ?_) id
  obtain ⟨pre, -⟩ := List.append_inj m (by simp [hk4, hc4, hsk, hcm])
  obtain ⟨-, i⟩ := List.append_inj pre (by simp [hk4, hc4, hsk, hcm])
  exact (List.cons.inj i).1.symm

/-- A position below `2 ^ 63` whose nullifier is that of a message with index word `idx` sits at
`idx`, or something is `Broken`. -/
theorem leaf_nf_at {d : Nat} {p : Pool} {scope : List (BitVec 64)} (hscope : scope.length = 4)
    {s : State} {os : List Opening} (honest : Honest Q scope s os) (hcap : s.leaves.length ≤ 2 ^ 63)
    {j : Nat} (hj : j < s.leaves.length) {sk cm sc : List (BitVec 64)} {idx : BitVec 64}
    (hsk : sk.length = 4) (hcm : cm.length = 4) (hsc : sc.length = 4)
    (q : NfQuery sk cm idx sc ∈ Q)
    (e : (s.leaves[j]).nf = enc (note5Nullifier sk cm idx sc)) :
    j = idx.toNat ∨ Broken d p Q :=
  (leaf_nf_index (d := d) (p := p) hscope honest hj hsk hcm hsc q e).imp
    (fun h => by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) id

/-- The four tracked calls for an input, including a dummy's high-index nullifier. -/
def inputQueries (scope sk guard asset : List (BitVec 64))
    (amt : BitVec 64) (app salt : List (BitVec 64)) (idx : BitVec 64) : List SpongeQuery :=
  let owner := ownerRoot5 (pkPrf5 sk) guard
  [(pk5Tag, sk), (own5Tag, pkPrf5 sk ++ guard),
   (note5Tag, note5Words asset amt owner app salt),
   NfQuery sk (note5Commit asset amt owner app salt) idx scope]

/-- A real input of a satisfying trace is the ledger's note at its index, with
the input's nullifier, asset and amount, or something is `Broken`. -/
theorem input_is_leaf {d : Nat} {scope : List (BitVec 64)} {s : State}
    {os : List Opening} (honest : Honest Q scope s os) {k : Nat} (hk : k ≤ os.length)
    {nf tx : List (BitVec 64)} {eff : BitVec 64}
    (v : ValidInput5 d (pool5Root d (pool (os.take k))) scope nf tx eff)
    (hscope : scope.length = 4)
    (logged : ∀ q ∈ inputQueries scope v.skSpend v.guardRoot v.asset v.amt v.appTag v.salt
      v.leafIdx, q ∈ Q)
    (real : v.isDummy = false)
    (slot : SlotResolved d (pool (os.take k))
      (note5Commit v.asset v.amt (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.appTag v.salt)
      v.leafIdx.toNat) :
    (∃ (j : Nat) (h : j < s.leaves.length), j = v.leafIdx.toNat ∧ (s.leaves[j]).nf = enc nf ∧
        (s.leaves[j]).asset = enc tx ∧ (s.leaves[j]).amount = eff.toNat) ∨
      Broken d (pool (os.take k)) Q := by
  obtain ⟨len, opens⟩ := honest
  simp only [inputQueries, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at logged
  obtain ⟨pkCall, ownCall, noteCall, nfCall⟩ := logged
  rcases slot with paths | empty | held
  · exact .inr (.inr (.inl ⟨_, _, ⟨_, _, _, v.hsk, rfl, hscope, nfCall, rfl⟩, paths⟩))
  · exact .inr (.inr (.inr ⟨_, noteCall, empty⟩))
  simp only [pool, Option.map_eq_some_iff] at held
  obtain ⟨o, mem, cmEq⟩ := held
  have idx : v.leafIdx.toNat < k ∧ v.leafIdx.toNat < os.length := by
    have := List.getElem?_eq_some_iff.mp mem
    obtain ⟨h, _⟩ := this
    simp only [List.length_take] at h
    omega
  have oEq : o = os[v.leafIdx.toNat]'idx.2 := by
    rw [List.getElem?_take_of_lt idx.1] at mem
    exact (Option.some.inj ((List.getElem?_eq_getElem idx.2).symm.trans mem)).symm
  subst oEq
  obtain ⟨hk4, hg4, ha4, ho4, happ4, hs3, ncm, nasset, namt, nnf, qcm, -, owns, -⟩ :=
    opens v.leafIdx.toNat idx.2
  have hpk : (pkPrf5 v.skSpend).length = 4 := hash32Lo_length _ _
  refine (commit_same (d := d) (p := pool (os.take k)) (o2 := os[v.leafIdx.toNat].owner)
      v.hasset (hash32Lo_length _ _) v.happ v.hsalt ha4 ho4 happ4 hs3 noteCall qcm cmEq.symm).elim
    (fun same => ?_) (fun broken => Or.inr broken)
  simp only [Prod.mk.injEq] at same
  obtain ⟨sa, sv, so, st, ss⟩ := same
  have app0 := v.hrealStandard real
  obtain ⟨owner, qpk, qown⟩ := owns (st ▸ app0)
  -- The owner root: one key and guard, or a collision of `ownerRoot5`.
  have own_bytes : own5Tag.length + 8 * (pkPrf5 v.skSpend ++ v.guardRoot).length ≤ 135 := by
    rw [List.length_append, hpk, v.hguard]; decide
  have own_bytes' : own5Tag.length + 8 * (pkPrf5 os[v.leafIdx.toNat].key ++ os[v.leafIdx.toNat].guard).length ≤ 135 := by
    rw [List.length_append, pkPrf5_length, hg4]; decide
  refine (digest_same (d := d) (p := pool (os.take k)) own_bytes own_bytes' ownCall qown
      (so.trans owner)).elim
    (fun own => ?_) (fun broken => Or.inr broken)
  obtain ⟨pk, -⟩ := List.append_inj own (by rw [hpk, pkPrf5_length])
  have pk_bytes : ∀ x : List (BitVec 64), x.length = 4 → pk5Tag.length + 8 * x.length ≤ 135 :=
    fun x hx => by rw [hx]; decide
  refine (digest_same (d := d) (p := pool (os.take k)) (pk_bytes _ v.hsk) (pk_bytes _ hk4) pkCall qpk pk).elim
    (fun key => ?_) (fun broken => Or.inr broken)
  refine Or.inl ⟨v.leafIdx.toNat, len ▸ idx.2, rfl, ?_, ?_, ?_⟩
  · rw [nnf]
    refine congrArg enc (Eq.trans ?_ v.hnf.symm)
    rw [← key, cmEq]
    simp
  · rw [nasset, ← sa, v.hrealAsset real]
  · have e := v.heff
    simp only [real, Bool.false_eq_true, ↓reduceIte] at e
    rw [namt, ← sv]
    exact congrArg BitVec.toNat e.symm

/-- A ledger note shows an opening: its commitment, asset and amount. -/
def Shows (Q : List SpongeQuery) (n : Note) (o : Opening) : Prop :=
  o.asset.length = 4 ∧ o.owner.length = 4 ∧ o.app.length = 4 ∧ o.salt.length = 3 ∧
    n.cm = enc o.cm ∧ n.asset = enc o.asset ∧ n.amount = o.amt.toNat ∧
    (note5Tag, note5Words o.asset o.amt o.owner o.app o.salt) ∈ Q

/-- A position of an honest ledger shows its opening. -/
theorem shows_of_honest {scope : List (BitVec 64)} {s : State} {os : List Opening}
    (honest : Honest Q scope s os) {j : Nat} (hj : j < s.leaves.length) :
    ∃ o, Shows Q (s.leaves[j]) o := by
  obtain ⟨len, opens⟩ := honest
  obtain ⟨-, -, ha4, ho4, happ4, hs3, ncm, nasset, namt, -, qcm, _, _, _⟩ := opens j (len ▸ hj)
  exact ⟨_, ha4, ho4, happ4, hs3, ncm, nasset, namt, qcm⟩

/-- A note showing an opening whose commitment is that of `asset` and `amt`
has that asset and amount, or something is `Broken`. -/
theorem shows_commit {d : Nat} {p : Pool} {asset owner app salt : List (BitVec 64)}
    {amt : BitVec 64} (ha : asset.length = 4) (ho : owner.length = 4) (hp : app.length = 4)
    (hs : salt.length = 3) {n : Note} {o : Opening} (shows : Shows Q n o)
    (q : (note5Tag, note5Words asset amt owner app salt) ∈ Q)
    (hcm : n.cm = enc (note5Commit asset amt owner app salt)) :
    (n.asset = enc asset ∧ n.amount = amt.toNat) ∨ Broken d p Q := by
  obtain ⟨ha', ho', hp', hs', ncm, nasset, namt, qcm⟩ := shows
  have e : o.cm = note5Commit asset amt owner app salt :=
    enc_inj (by simp only [Opening.cm, note5Commit, hash32Lo_length]) (ncm.symm.trans hcm)
  refine (commit_same ha' ho' hp' hs' ha ho hp hs qcm q e).elim (fun same => ?_) (fun b => Or.inr b)
  simp only [Prod.mk.injEq] at same
  exact Or.inl ⟨by rw [nasset, same.1], by rw [namt, same.2.1]⟩

/-- An output of a satisfying trace that the ledger appends as a note showing
some opening has the trace's asset and amount, or something is `Broken`. -/
theorem output_is_note {d : Nat} {p : Pool} {tx cmOut : List (BitVec 64)} {amt : BitVec 64}
    (htx : tx.length = 4) (vo : ValidOutput5 tx cmOut amt) {n : Note} {o : Opening}
    (q : (note5Tag, note5Words tx amt vo.owner vo.appTag vo.salt) ∈ Q)
    (shows : Shows Q n o) (hcm : n.cm = enc cmOut) :
    (n.asset = enc tx ∧ n.amount = amt.toNat) ∨ Broken d p Q :=
  shows_commit htx vo.howner vo.happ vo.hsalt shows q (vo.hcm ▸ hcm)

private theorem pair_sublist {α : Type} : ∀ (l : List α) (i j : Nat) (hij : i < j)
    (hj : j < l.length), [l[i], l[j]].Sublist l
  | x :: xs, 0, j + 1, _, hj => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact List.Sublist.cons_cons x (List.singleton_sublist.mpr (List.getElem_mem _))
  | x :: xs, i + 1, j + 1, h, hj => by
    simp only [List.getElem_cons_succ]
    exact List.Sublist.cons x (pair_sublist xs i j (by omega) (by simpa using hj))

/-- `x` is the nullifier of a message whose index word is below `len` (a position of a ledger of
`len` positions) or has bit 63 set (a dummy input's). -/
def NfAt (Q : List SpongeQuery) (len x : Nat) : Prop :=
  ∃ (sk cm sc : List (BitVec 64)) (idx : BitVec 64), sk.length = 4 ∧ cm.length = 4 ∧
    sc.length = 4 ∧ NfQuery sk cm idx sc ∈ Q ∧
    x = enc (note5Nullifier sk cm idx sc) ∧ (idx.toNat < len ∨ 2 ^ 63 ≤ idx.toNat)

theorem NfAt.mono {len len' x : Nat} (h : NfAt Q len x) (le : len ≤ len') : NfAt Q len' x := by
  obtain ⟨sk, cm, sc, idx, h1, h2, h3, q, e, i⟩ := h
  exact ⟨sk, cm, sc, idx, h1, h2, h3, q, e, i.imp (fun l => by omega) id⟩

/-- What one input of a trace contributes to the ledger's inputs: nothing for a dummy, whose
nullifier is no position's; its own note for a real input, the only position with its nullifier.
Either way the nullifier it burns hashes an index below the ledger's length or with bit 63 set. -/
private theorem contribution {d : Nat} {scope : List (BitVec 64)} (hscope : scope.length = 4)
    {s : State} {os : List Opening} (honest : Honest Q scope s os)
    (hcap : s.leaves.length ≤ 2 ^ 63) {k : Nat} (hk : k ≤ os.length)
    {nf tx : List (BitVec 64)} {eff : BitVec 64}
    (v : ValidInput5 d (pool5Root d (pool (os.take k))) scope nf tx eff)
    (logged : ∀ q ∈ inputQueries scope v.skSpend v.guardRoot v.asset v.amt v.appTag v.salt
      v.leafIdx, q ∈ Q)
    (slot : v.isDummy = false → SlotResolved d (pool (os.take k))
      (note5Commit v.asset v.amt (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.appTag v.salt)
      v.leafIdx.toNat) :
    (((v.isDummy = true ∧ eff.toNat = 0 ∧ ∀ n ∈ s.leaves, n.nf ≠ enc nf) ∨
      (∃ (j : Nat) (h : j < s.leaves.length), (s.leaves[j]).nf = enc nf ∧
        (s.leaves[j]).asset = enc tx ∧ (s.leaves[j]).amount = eff.toNat ∧
        ∀ n ∈ s.leaves, n.nf = enc nf → n = s.leaves[j])) ∧ NfAt Q s.leaves.length (enc nf)) ∨
      Broken d (pool (os.take k)) Q := by
  by_cases b : Broken d (pool (os.take k)) Q
  · exact Or.inr b
  have nfCall : NfQuery v.skSpend v.cm v.leafIdx scope ∈ Q := by
    simp only [inputQueries, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at logged
    exact logged.2.2.2
  have hnf : nf = note5Nullifier v.skSpend v.cm v.leafIdx scope := v.hnf
  have at_ : ∀ n ∈ s.leaves, n.nf = enc nf →
      ∃ (j : Nat) (h : j < s.leaves.length), s.leaves[j] = n ∧ j = v.leafIdx.toNat := by
    intro n m e
    obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp m
    replace e : (s.leaves[j]).nf = enc (note5Nullifier v.skSpend v.cm v.leafIdx scope) :=
      e.trans (congrArg enc hnf)
    exact ⟨j, h, rfl, (leaf_nf_at (d := d) (p := pool (os.take k)) hscope honest hcap h v.hsk
      (hash32Lo_length _ _) hscope nfCall e).resolve_right b⟩
  have nfAt : ∀ i : BitVec 64, i = v.leafIdx → (i.toNat < s.leaves.length ∨ 2 ^ 63 ≤ i.toNat) →
      NfAt Q s.leaves.length (enc nf) := fun i e h =>
    ⟨v.skSpend, v.cm, scope, i, v.hsk, hash32Lo_length _ _, hscope,
      by rw [e]; exact nfCall, by rw [e]; exact congrArg enc hnf, h⟩
  cases real : v.isDummy
  · rcases input_is_leaf honest hk v hscope logged real (slot real) with ⟨j, h, ji, f, a, m⟩ | b'
    · refine Or.inl ⟨Or.inr ⟨j, h, f, a, m, fun n mem e => ?_⟩,
        nfAt _ rfl (Or.inl (ji ▸ h))⟩
      obtain ⟨j', h', rfl, e'⟩ := at_ n mem e
      have : j' = j := e'.trans ji.symm
      subst this
      rfl
    · exact Or.inr b'
  · have e := v.heff
    simp only [real, ↓reduceIte] at e
    have big := v.hdummyIdx real
    refine Or.inl ⟨Or.inl ⟨rfl, by rw [e]; rfl, fun n mem en => ?_⟩, nfAt _ rfl (Or.inr big)⟩
    obtain ⟨j', h', -, e'⟩ := at_ n mem en
    omega

/-- Eleven calls, read directly from the two input slots and three output slots. -/
def spendQueries (d : Nat) (scope : List (BitVec 64)) (w : Nat → BitVec 64) : List SpongeQuery :=
  ((List.range 2).flatMap fun i =>
    let b := inB d i
    inputQueries scope (w4 w (b + 1)) (w4 w (b + 5)) (w4 w (b + 9)) (w (b + 13))
      (w4 w (b + 14)) (w3 w (b + 18)) (w (b + 21))) ++
  (List.range 3).map fun j => (note5Tag, outputWords5 w d j)

private theorem input_logged {d i : Nat} {root scope nf tx : List (BitVec 64)} {eff : BitVec 64}
    {v : ValidInput5 d root scope nf tx eff} {w : Nat → BitVec 64}
    (logged : spendQueries d scope w ⊆ Q) (hi : i < 2)
    (idx : v.leafIdx = w (inB d i + 21)) (atW : v.AtWords w i) :
    ∀ q ∈ inputQueries scope v.skSpend v.guardRoot v.asset v.amt v.appTag v.salt
      v.leafIdx, q ∈ Q := by
  rw [atW.sk, atW.guard, atW.token, atW.value, atW.tag, atW.salt, idx]
  intro q hq
  exact logged (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hq⟩))

/-- **The spend proof states `Exact`.** For a ledger of fewer than `2 ^ 63` positions that are
the openings the wallets hold, a satisfying trace of the spend circuit against the tree of its
first `k` positions (a root the pool still knows), whose outputs the ledger appends as notes
showing openings, states what `D12Ledger.Exact` requires of the spend that burns its two
nullifiers and pays `pubOut` of `pubAsset`: the real inputs are distinct positions, each burning
its own nullifier, they and the outputs share one asset, value is conserved, and every position
whose nullifier the spend burns is one of its real inputs. Each burned nullifier hashes an index
below the ledger's length or with bit 63 set (`NfAt`). Unless one of the events `Broken` names
occurred. `Honest` and the outputs' openings are the wallets' (each holds the opening of its
notes); the trace is the one whose proof the host verified; the bound on positions is the
checkpoint's (`D12Room.leaves`). -/
theorem spend_exact {d : Nat} (hd : 2 * d < 64) {scope : List (BitVec 64)}
    (hscope : scope.length = 4) {s : State} {os : List Opening} (honest : Honest Q scope s os)
    (hcap : s.leaves.length ≤ 2 ^ 63) {k : Nat} (hk : k ≤ os.length)
    {nf0 nf1 cm0 cm1 cm2 pubAsset binding : List (BitVec 64)} {pubOut : BitVec 64}
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4) (hCm0 : cm0.length = 4)
    (hCm1 : cm1.length = 4) (hCm2 : cm2.length = 4) (hPubA : pubAsset.length = 4)
    (hBind : binding.length = 4) {w : Nat → BitVec 64}
    (sat : (pool5SpendCircuit d).Sat
      (pool5Root d (pool (os.take k)) ++ scope ++ nf0 ++ nf1 ++ cm0 ++ cm1 ++ cm2 ++
        pubAsset ++ [pubOut] ++ binding) w)
    (logged : spendQueries d scope w ⊆ Q)
    {n0 n1 n2 : Note} (shows : ∀ n ∈ [n0, n1, n2], ∃ o, Shows Q n o)
    (c0 : n0.cm = enc cm0) (c1 : n1.cm = enc cm1) (c2 : n2.cm = enc cm2)
    (sc rt : Bool) (frames : Nat) (release : Option Nat) :
    (Exact s (.spend sc rt [enc nf0, enc nf1] (enc pubAsset) pubOut.toNat [n0, n1, n2] frames
        release) ∧ ∀ x ∈ [enc nf0, enc nf1], NfAt Q s.leaves.length x) ∨
      Broken d (pool (os.take k)) Q := by
  have rootLen := treeNode_length (poolLeaf (pool (os.take k)))
    (poolLeaf_length _ (pool_length _)) d 0
  obtain ⟨tx, eff0, eff1, o0, o1, o2, htx, ⟨v0, _, i0, a0⟩, ⟨v1, _, i1, a1⟩,
      ⟨vo0, e0⟩, ⟨vo1, e1⟩, ⟨vo2, e2⟩, bal, pub, neq, _⟩ :=
    pool5SpendCircuit_sat_implies_traced d hd (pool5Root d (pool (os.take k))) scope nf0 nf1
      cm0 cm1 cm2 pubAsset binding pubOut rootLen hscope hNf0 hNf1 hCm0 hCm1 hCm2 hPubA hBind w sat
  have slot0 := validInput5_extract_slot d _ (pool_length _) v0
  have slot1 := validInput5_extract_slot d _ (pool_length _) v1
  have q0 := input_logged logged (by decide : 0 < 2) i0 a0
  have q1 := input_logged logged (by decide : 1 < 2) i1 a1
  have output : ∀ j, j < 3 → (note5Tag, outputWords5 w d j) ∈ Q :=
    fun j hj => logged (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  obtain ⟨p0, s0⟩ := shows n0 (by simp)
  obtain ⟨p1, s1⟩ := shows n1 (by simp)
  obtain ⟨p2, s2⟩ := shows n2 (by simp)
  refine (output_is_note htx vo0 (by rw [e0]; exact output 0 (by decide)) s0 c0).elim
    (fun out0 => ?_) (fun b => Or.inr b)
  refine (output_is_note htx vo1 (by rw [e1]; exact output 1 (by decide)) s1 c1).elim
    (fun out1 => ?_) (fun b => Or.inr b)
  refine (output_is_note htx vo2 (by rw [e2]; exact output 2 (by decide)) s2 c2).elim
    (fun out2 => ?_) (fun b => Or.inr b)
  have outsA : ∀ o ∈ [n0, n1, n2], o.asset = enc tx := by
    intro o m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact out0.1
    · exact out1.1
    · exact out2.1
  have outsT : total [n0, n1, n2] = o0.toNat + o1.toNat + o2.toNat := by
    simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out0.2, out1.2,
      out2.2]
    omega
  have which : pubOut.toNat ≠ 0 → enc pubAsset = enc tx := fun nz => by
    rw [pub (fun z => nz (by rw [z]; rfl))]
  have nfNe : enc nf0 ≠ enc nf1 := fun e => neq (enc_inj (hNf0.trans hNf1.symm) e)
  have burnIn : ∀ {n : Note}, n.nf ∈ [enc nf0, enc nf1] → n.nf = enc nf0 ∨ n.nf = enc nf1 := by
    intro n m
    simpa using m
  rcases contribution hscope honest hcap hk v0 q0 slot0 with
    ⟨⟨-, z0, none0⟩ | ⟨j0, h0, f0, a0, m0, only0⟩, at0⟩ | b
  · -- the first input is a dummy
    rcases contribution hscope honest hcap hk v1 q1 slot1 with
      ⟨⟨-, z1, none1⟩ | ⟨j1, h1, f1, a1, m1, only1⟩, at1⟩ | b
    · refine Or.inl ⟨⟨[], enc tx, List.nil_sublist _, by simp, outsA, ?_, which,
        fun n m hb => ?_⟩, by simp [at0, at1]⟩
      · rw [outsT]
        simp only [total, List.map_nil, List.sum_nil]
        omega
      · rcases burnIn hb with e | e
        · exact absurd e (none0 n m)
        · exact absurd e (none1 n m)
    · refine Or.inl ⟨⟨[s.leaves[j1]], enc tx, List.singleton_sublist.mpr (List.getElem_mem _),
        by simp [f1, a1], outsA, ?_, which, fun n m hb => ?_⟩, by simp [at0, at1]⟩
      · rw [outsT]
        simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m1]
        omega
      · rcases burnIn hb with e | e
        · exact absurd e (none0 n m)
        · simp [only1 n m e]
    · exact Or.inr b
  · rcases contribution hscope honest hcap hk v1 q1 slot1 with
      ⟨⟨-, z1, none1⟩ | ⟨j1, h1, f1, a1, m1, only1⟩, at1⟩ | b
    · refine Or.inl ⟨⟨[s.leaves[j0]], enc tx, List.singleton_sublist.mpr (List.getElem_mem _),
        by simp [f0, a0], outsA, ?_, which, fun n m hb => ?_⟩, by simp [at0, at1]⟩
      · rw [outsT]
        simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m0]
        omega
      · rcases burnIn hb with e | e
        · simp [only0 n m e]
        · exact absurd e (none1 n m)
    · have each : ∀ n ∈ [s.leaves[j0], s.leaves[j1]],
          n.nf ∈ [enc nf0, enc nf1] ∧ n.asset = enc tx := by
        intro n m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl
        · exact ⟨by simp [f0], a0⟩
        · exact ⟨by simp [f1], a1⟩
      have sum : total [s.leaves[j0], s.leaves[j1]] = total [n0, n1, n2] + pubOut.toNat := by
        rw [outsT]
        simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m0, m1]
        omega
      have only : ∀ n ∈ s.leaves, n.nf ∈ [enc nf0, enc nf1] →
          n ∈ [s.leaves[j0], s.leaves[j1]] := fun n m hb => by
        rcases burnIn hb with e | e
        · simp [only0 n m e]
        · simp [only1 n m e]
      have burned : ∀ x ∈ [enc nf0, enc nf1], NfAt Q s.leaves.length x := by simp [at0, at1]
      rcases Nat.lt_trichotomy j0 j1 with lt | eq | gt
      · exact Or.inl ⟨⟨_, enc tx, pair_sublist _ _ _ lt h1, each, outsA, sum, which, only⟩,
          burned⟩
      · subst eq
        exact absurd (f0.symm.trans f1) nfNe
      · refine Or.inl ⟨⟨[s.leaves[j1], s.leaves[j0]], enc tx, pair_sublist _ _ _ gt h0,
          fun n m => each n (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
            exact m.symm), outsA, ?_, which, fun n m hb => ?_⟩, burned⟩
        · rw [← sum]
          simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
        · have := only n m hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
          exact this.symm
    · exact Or.inr b
  · exact Or.inr b

/-- The all-zero words of an absent PayWord output. -/
def zero4 : List (BitVec 64) := List.replicate 4 0#64

/-- The channel opening, its nullifier and both output commitments. -/
def channelQueries (scope asset : List (BitVec 64)) (dep : BitVec 64)
    (salt : List (BitVec 64)) (idx : BitVec 64) (secret root : List (BitVec 64))
    (ticks price expiry : BitVec 64) (payee payer : List (BitVec 64)) (paid refund : BitVec 64)
    (payeeSalt : List (BitVec 64)) : List SpongeQuery :=
  let tag := payWordAppTag root ticks price expiry payee payer
  let key := payWordChanKey tag secret
  let owner := payWordNoteOwnerRoot key payer
  [(payWordNoteOwnerTag, key ++ payer),
   (note5Tag, note5Words asset dep owner tag salt),
   NfQuery key (note5Commit asset dep owner tag salt) idx scope,
   (note5Tag, note5Words asset paid payee zero4 payeeSalt),
   (note5Tag, note5Words asset refund payer zero4 salt)]

open PanZk.Pool.Pool5Spend.SlabAt (wordsAt)

/-- The settlement's opening begins after its 26 public words. The paid amount is the
product of the recorded tick count and unit price, checked without overflow. -/
def collectQueries (scope : List (BitVec 64)) (expiry : BitVec 64)
    (w : Nat → BitVec 64) : List SpongeQuery :=
  channelQueries scope (wordsAt w 26 4) (w 30) (wordsAt w 31 3) (w 34) (wordsAt w 35 4)
    (wordsAt w 39 4) (w 43) (w 44) expiry (wordsAt w 45 4) (wordsAt w 49 4)
    (w 53 * w 44) (w 58) (wordsAt w 59 3)

private theorem channel_logged {d maxSteps : Nat} {root scope nf payee refund : List (BitVec 64)}
    {expiry mode : BitVec 64} {w : Nat → BitVec 64}
    {v : ValidPayWordSettle d maxSteps root scope nf payee refund expiry mode}
    (logged : collectQueries scope expiry w ⊆ Q) (atW : PayWordOpeningAt w 26 v) :
    ∀ q ∈ channelQueries scope v.asset v.depositAmt v.saltIn v.leafIdx v.chanSecret v.payRoot
      v.maxTicks v.unitPrice expiry v.payeeOwner v.payerRefundOwner v.paid v.refund v.payeeSalt, q ∈ Q := by
  obtain ⟨a, dep, salt, idx, secret, pr, ticks, price, po, ro, k, _, ref, ps, _⟩ := atW
  have paid : v.paid = v.k * v.unitPrice := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, ← v.hpaidMul, Nat.mod_eq_of_lt v.paid.isLt]
  rw [a, dep, salt, idx, secret, pr, ticks, paid, price, po, ro, k, ref, ps]
  exact fun _ h => logged h

/-- The ledger's channel note of a PayWord settlement: the note at the
settlement's index, with its nullifier, asset and deposit, or something is
`Broken`. -/
private theorem channel_is_leaf {d maxSteps : Nat} {scope : List (BitVec 64)} {s : State}
    {os : List Opening} (honest : Honest Q scope s os) {k : Nat}
    {nf payee refund : List (BitVec 64)} {expiry mode : BitVec 64}
    (v : ValidPayWordSettle d maxSteps (pool5Root d (pool (os.take k))) scope nf payee refund
      expiry mode)
    (hscope : scope.length = 4)
    (logged : ∀ q ∈ channelQueries scope v.asset v.depositAmt v.saltIn v.leafIdx v.chanSecret v.payRoot
      v.maxTicks v.unitPrice expiry v.payeeOwner v.payerRefundOwner v.paid v.refund v.payeeSalt, q ∈ Q)
    (slot : SlotResolved d (pool (os.take k))
      (note5Commit v.asset v.depositAmt
        (payWordNoteOwnerRoot
          (payWordChanKey
            (payWordAppTag v.payRoot v.maxTicks v.unitPrice expiry v.payeeOwner
              v.payerRefundOwner)
            v.chanSecret)
          v.payerRefundOwner)
        (payWordAppTag v.payRoot v.maxTicks v.unitPrice expiry v.payeeOwner v.payerRefundOwner)
        v.saltIn)
      v.leafIdx.toNat) :
    (∃ c ∈ s.leaves, c.nf = enc nf ∧ c.asset = enc v.asset ∧ c.amount = v.depositAmt.toNat) ∨
      Broken d (pool (os.take k)) Q := by
  obtain ⟨len, opens⟩ := honest
  simp only [channelQueries, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at logged
  obtain ⟨ownCall, noteCall, nfCall, _⟩ := logged
  rcases slot with paths | empty | held
  · exact .inr (.inr (.inl ⟨_, _, ⟨_, _, _, payWordChanKey_length _ _, rfl, hscope, nfCall, rfl⟩, paths⟩))
  · exact .inr (.inr (.inr ⟨_, noteCall, empty⟩))
  simp only [pool, Option.map_eq_some_iff] at held
  obtain ⟨o, mem, cmEq⟩ := held
  have idx : v.leafIdx.toNat < k ∧ v.leafIdx.toNat < os.length := by
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp mem
    simp only [List.length_take] at h
    omega
  have oEq : o = os[v.leafIdx.toNat]'idx.2 := by
    rw [List.getElem?_take_of_lt idx.1] at mem
    exact (Option.some.inj ((List.getElem?_eq_getElem idx.2).symm.trans mem)).symm
  subst oEq
  obtain ⟨hk4, -, ha4, ho4, happ4, hs3, -, nasset, namt, nnf, qcm, _, _, chan⟩ :=
    opens v.leafIdx.toNat idx.2
  refine (commit_same (d := d) (p := pool (os.take k)) ha4 ho4 happ4 hs3 v.hasset
      (hash32Lo_length _ _) (hash32Lo_length _ _) v.hsaltIn qcm noteCall cmEq).elim
    (fun same => ?_) (fun broken => Or.inr broken)
  simp only [Prod.mk.injEq] at same
  obtain ⟨sa, sv, so, st, ss⟩ := same
  obtain ⟨r, hr, owner, qown⟩ := chan (st ▸ v.happNonZero)
  have bytes : ∀ x : List (BitVec 64), x.length = 8 →
      payWordNoteOwnerTag.length + 8 * x.length ≤ 135 := fun x hx => by rw [hx]; decide
  refine (digest_same (d := d) (p := pool (os.take k))
      (bytes _ (by rw [List.length_append, hk4, hr]))
      (bytes _ (by rw [List.length_append, payWordChanKey_length, v.hpayerOwn])) qown ownCall
      (owner.symm.trans so)).elim
    (fun own => ?_) (fun broken => Or.inr broken)
  obtain ⟨key, -⟩ := List.append_inj own (by rw [hk4, payWordChanKey_length])
  refine Or.inl ⟨s.leaves[v.leafIdx.toNat]'(len ▸ idx.2), List.getElem_mem _, ?_, ?_, ?_⟩
  · rw [nnf]
    refine congrArg enc (Eq.trans ?_ v.hnf.symm)
    rw [key, cmEq]
    simp
  · rw [nasset, sa]
  · rw [namt, sv]

/-- An output a PayWord settlement appends: present exactly when its words are
not all zero, with the settlement's asset and the amount it names. -/
private theorem payword_output {d : Nat} {p : Pool} {cm asset owner salt : List (BitVec 64)}
    {amt : BitVec 64} {present : Prop} [Decidable present]
    (ha : asset.length = 4) (ho : owner.length = 4) (hs : salt.length = 3)
    (q : (note5Tag, note5Words asset amt owner zero4 salt) ∈ Q)
    (pos : present → cm = note5Commit asset amt owner zero4 salt) (absent : ¬present → cm = zero4)
    (absentAmt : ¬present → amt = 0#64) {n : Note} (shows : cm ≠ zero4 → ∃ o, Shows Q n o)
    (hcm : n.cm = enc cm) :
    (total (if cm = zero4 then [] else [n]) = amt.toNat ∧
        ∀ x ∈ (if cm = zero4 then [] else [n]), x.asset = enc asset) ∨ Broken d p Q := by
  by_cases z : cm = zero4
  · simp only [z, ↓reduceIte, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    by_cases pr : present
    · -- a present output whose commitment is all zero
      exact Or.inr (Or.inr (Or.inr ⟨_, q, (pos pr).symm.trans z⟩))
    · rw [absentAmt pr]; exact Or.inl rfl
  · by_cases pr : present
    · obtain ⟨o, shows⟩ := shows z
      refine (shows_commit ha ho (by rfl) hs shows q (pos pr ▸ hcm)).elim
        (fun e => Or.inl ?_) (fun b => Or.inr b)
      simp only [z, ↓reduceIte, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq, e.1, e.2, Nat.add_zero]
      first | trivial | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩
    · exact absurd (absent pr) z

/-- **The PayWord proof states `Exact`.** For a ledger of fewer than `2 ^ 63` positions that
are the openings the wallets hold, a satisfying trace of the PayWord settlement circuit against
the tree of its first `k` positions, whose nonzero outputs the ledger appends (payee first, refund
last) as notes showing openings, states what `D12Ledger.Exact` (here `Proved`) requires of the
collection of its channel, and the channel's nullifier hashes the channel's position (`NfAt`),
unless one of the events `Broken` names occurred. -/
theorem collect_exact {d maxSteps : Nat} (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    {scope : List (BitVec 64)} (hscope : scope.length = 4) {s : State} {os : List Opening}
    (honest : Honest Q scope s os) (hcap : s.leaves.length ≤ 2 ^ 63) {k : Nat}
    {nf payee refund binding : List (BitVec 64)} {expiry mode : BitVec 64}
    (hNf : nf.length = 4) (hPayee : payee.length = 4) (hRefund : refund.length = 4)
    (hBind : binding.length = 4) {w : Nat → BitVec 64}
    (sat : (pool5PayWordSettleCircuit d maxSteps).Sat
      (pool5Root d (pool (os.take k)) ++ scope ++ nf ++ payee ++ refund ++ [expiry, mode] ++
        binding) w)
    (logged : collectQueries scope expiry w ⊆ Q)
    {np nr : Note}
    (shows : ∀ n ∈ (if payee = zero4 then [] else [np]) ++ (if refund = zero4 then [] else [nr]),
      ∃ o, Shows Q n o)
    (cp : np.cm = enc payee) (cr : nr.cm = enc refund) (sc rt keep : Bool) :
    (Exact s (.collect sc rt (enc nf)
        ((if payee = zero4 then [] else [np]) ++ (if refund = zero4 then [] else [nr])) keep) ∧
      ∀ x ∈ [enc nf], NfAt Q s.leaves.length x) ∨
      Broken d (pool (os.take k)) Q := by
  obtain ⟨v, atW, slot⟩ := pool5PayWordSettleCircuit_sound d maxSteps hd hSteps (pool (os.take k))
    (pool_length _) scope nf payee refund binding expiry mode hscope hNf hPayee hRefund hBind w sat
  have q := channel_logged logged atW
  refine (channel_is_leaf honest v hscope q slot).elim (fun chan => ?_) (fun b => Or.inr b)
  simp only [channelQueries, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at q
  obtain ⟨_, _, _, payeeCall, refundCall⟩ := q
  obtain ⟨c, mem, cnf, casset, camt⟩ := chan
  have burned : ∀ x ∈ [enc nf], NfAt Q s.leaves.length x := by
    obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨key, cm, hk4, hc4, qj, e⟩ := leaf_nf honest h
    simp only [List.mem_singleton, forall_eq]
    refine ⟨key, cm, scope, BitVec.ofNat 64 j, hk4, hc4, hscope, qj, cnf.symm.trans e, Or.inl ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact h
  have sp : payee ≠ zero4 → ∃ o, Shows Q np o := fun z => shows np (by simp [z])
  have sr : refund ≠ zero4 → ∃ o, Shows Q nr o := fun z => shows nr (by simp [z])
  have paidZero : ¬(v.k ≠ 0#64) → v.paid = 0#64 := fun h => by
    have hk : v.k = 0#64 := by simpa using h
    have := v.hpaidMul
    rw [hk] at this
    exact BitVec.eq_of_toNat_eq (by simpa using this)
  refine (payword_output (present := v.k ≠ 0#64) v.hasset v.hpayeeOwn v.hpayeeSalt payeeCall
      v.hpayeeCm (fun h => v.hpayeeZero (by simpa using h)) paidZero sp cp).elim
    (fun pay => ?_) (fun b => Or.inr b)
  refine (payword_output (present := v.refund ≠ 0#64) v.hasset v.hpayerOwn v.hsaltIn
      refundCall v.hrefundPos (fun h => v.hrefundZero (by simpa using h)) (fun h => by simpa using h) sr
      cr).elim (fun ref => ?_) (fun b => Or.inr b)
  refine Or.inl ⟨⟨c, mem, cnf, fun o m => ?_, ?_⟩, burned⟩
  · rcases List.mem_append.mp m with m | m
    · rw [pay.2 o m, casset]
    · rw [ref.2 o m, casset]
  · have := v.hconserve
    simp only [total, List.map_append, List.sum_append] at pay ref ⊢
    rw [pay.1, ref.1, camt]
    exact this

/-! ## Along a sequence of appends -/

/-- A position's opening shows it. -/
theorem shows_of_mem {scope : List (BitVec 64)} {s : State} {os : List Opening}
    (honest : Honest Q scope s os) {n : Note} (m : n ∈ s.leaves) : ∃ o, Shows Q n o := by
  obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp m
  exact shows_of_honest honest h

/-- The positions of a ledger of at most `2 ^ 63` positions that are the openings the wallets hold
have distinct nullifiers, or something is `Broken`. -/
theorem distinct_of_honest {d : Nat} {p : Pool} {scope : List (BitVec 64)}
    (hscope : scope.length = 4) {s : State} {os : List Opening} (honest : Honest Q scope s os)
    (hcap : s.leaves.length ≤ 2 ^ 63) : Distinct s ∨ Broken d p Q := by
  by_cases b : Broken d p Q
  · exact Or.inr b
  refine Or.inl (List.nodup_iff_pairwise_ne.mpr (List.pairwise_iff_getElem.mpr ?_))
  intro i j hi hj hij e
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at e
  obtain ⟨key, cm, hk4, hc4, qj, ej⟩ := leaf_nf honest hj
  have := (leaf_nf_at (d := d) (p := p) hscope honest hcap hi hk4 hc4 hscope qj (e.trans ej)).resolve_right b
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- Every nullifier the ledger has spent hashes an index below its length or with bit 63 set. -/
def SpentAt (Q : List SpongeQuery) (s : State) : Prop := ∀ x ∈ s.spent, NfAt Q s.leaves.length x

/-- **New positions bring nullifiers of their own.** When the ledger after an append is honest and
holds at most `2 ^ 63` positions, and every nullifier the append burns or the ledger had spent
hashes an index below the earlier length or with bit 63 set, `D12Ledger.Fresh` holds of the
append, or something is `Broken`. -/
theorem step_fresh {d : Nat} {p : Pool} {scope : List (BitVec 64)} (hscope : scope.length = 4)
    {s t : State} {op : Op} {os : List Opening} (honest : Honest Q scope t os)
    (hcap : t.leaves.length ≤ 2 ^ 63) (h : t.leaves = s.leaves ++ op.outs)
    (burned : ∀ x ∈ op.burn ++ s.spent, NfAt Q s.leaves.length x) : Fresh s op ∨ Broken d p Q := by
  by_cases b : Broken d p Q
  · exact Or.inr b
  refine Or.inl ⟨?_, fun o m hin => ?_⟩
  · rw [← h]
    exact (distinct_of_honest (d := d) (p := p) hscope honest hcap).resolve_right b
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp m
  have hj : s.leaves.length + i < t.leaves.length := by
    rw [h, List.length_append]
    omega
  have at_ : t.leaves[s.leaves.length + i] = op.outs[i] := by
    simp only [h]
    rw [List.getElem_append_right (by omega)]
    simp
  obtain ⟨sk, cm, sc, idx, hsk, hcm, hsc, q, e, lt⟩ := burned _ hin
  have := (leaf_nf_at (d := d) (p := p) hscope honest hcap hj hsk hcm hsc q
    ((congrArg Note.nf at_).trans e)).resolve_right b
  omega

theorem step_leaves {s t : State} {op : Op} (h : step s op = .ok t) :
    t.leaves = s.leaves ++ op.outs ∧ t.leaves.length ≤ D12Room.leaves ∧
      t.spent = op.burn ++ s.spent := by
  obtain ⟨-, st⟩ := step_admit h
  obtain ⟨rfl, r, -⟩ := settle_ok st
  refine ⟨by cases op <;> rfl, r.1, (step_ok h).1⟩

theorem run_prefix (s : State) (ops : List Op) : s.leaves <+: (run s ops).leaves := by
  induction ops generalizing s with
  | nil => exact List.prefix_refl _
  | cons op ops ih =>
    simp only [run]
    split
    · rename_i t h
      exact ((step_leaves h).1 ▸ List.prefix_append _ _).trans (ih t)
    · exact ih s

/-- The positions of an earlier ledger, a prefix of a later honest one, are the first openings. -/
theorem Honest.prefix {scope : List (BitVec 64)} {s t : State} {os : List Opening}
    (h : Honest Q scope t os) (p : s.leaves <+: t.leaves) :
    Honest Q scope s (os.take s.leaves.length) := by
  obtain ⟨len, opens⟩ := h
  have le := p.length_le
  refine ⟨by rw [List.length_take, len]; exact Nat.min_eq_left le, fun j hj => ?_⟩
  have hj' : j < s.leaves.length := by
    rw [List.length_take] at hj
    omega
  have o := opens j (by omega)
  rw [List.getElem_take]
  have e : s.leaves[j] = t.leaves[j] := p.getElem hj'
  rw [e]
  exact o

/-- What the host verified with an admitted append, against the ledger `s` before it whose
positions open to the first openings of `os`. A spend's proof is a satisfying trace of the spend
circuit at depth `d` against the tree of the first `k` positions, the nullifiers it burns, the
asset and amount it debits and its three outputs' commitments are the trace's public words. A
collection's proof is a satisfying trace of the PayWord settlement circuit, the channel it burns
and its outputs likewise. The log covers the calls compared for those same traces.
Credits and auctions carry no proof. -/
def Verified (Q : List SpongeQuery) (d : Nat) (scope : List (BitVec 64)) (os : List Opening)
    (s : State) : Op → Prop
  | .credit .. => True
  | .auction .. => True
  | .spend _ _ burn asset debit outs _ _ =>
    ∃ (k : Nat) (nf0 nf1 cm0 cm1 cm2 pubAsset binding : List (BitVec 64)) (pubOut : BitVec 64)
      (w : Nat → BitVec 64) (n0 n1 n2 : Note),
      k ≤ s.leaves.length ∧ nf0.length = 4 ∧ nf1.length = 4 ∧ cm0.length = 4 ∧
      cm1.length = 4 ∧ cm2.length = 4 ∧ pubAsset.length = 4 ∧ binding.length = 4 ∧
      (pool5SpendCircuit d).Sat (pool5Root d (pool (os.take k)) ++ scope ++ nf0 ++ nf1 ++ cm0 ++
        cm1 ++ cm2 ++ pubAsset ++ [pubOut] ++ binding) w ∧
      spendQueries d scope w ⊆ Q ∧
      burn = [enc nf0, enc nf1] ∧ asset = enc pubAsset ∧ debit = pubOut.toNat ∧
      outs = [n0, n1, n2] ∧ n0.cm = enc cm0 ∧ n1.cm = enc cm1 ∧ n2.cm = enc cm2
  | .collect _ _ channel outs _ =>
    ∃ (maxSteps k : Nat) (nf payee refund binding : List (BitVec 64)) (expiry mode : BitVec 64)
      (w : Nat → BitVec 64) (np nr : Note),
      maxSteps < 2 ^ 64 ∧ k ≤ s.leaves.length ∧ nf.length = 4 ∧ payee.length = 4 ∧
      refund.length = 4 ∧ binding.length = 4 ∧
      (pool5PayWordSettleCircuit d maxSteps).Sat (pool5Root d (pool (os.take k)) ++ scope ++ nf ++
        payee ++ refund ++ [expiry, mode] ++ binding) w ∧
      collectQueries scope expiry w ⊆ Q ∧
      channel = enc nf ∧ np.cm = enc payee ∧ nr.cm = enc refund ∧
      outs = (if payee = zero4 then [] else [np]) ++ (if refund = zero4 then [] else [nr])

/-- A sequence of appends, each admitted one with what the host verified of it. -/
def AllVerified (Q : List SpongeQuery) (d : Nat) (scope : List (BitVec 64)) (os : List Opening) (s : State) :
    List Op → Prop
  | [] => True
  | op :: ops => match step s op with
    | .ok t => Verified Q d scope os s op ∧ AllVerified Q d scope os t ops
    | .error _ => AllVerified Q d scope os s ops

private theorem take_pool {os : List Opening} {n k : Nat} (hk : k ≤ n) :
    pool ((os.take n).take k) = pool (os.take k) := by
  rw [List.take_take, Nat.min_eq_left hk]

/-- An admitted, verified append states `Exact`, and burns nullifiers that hash an index below the
ledger's length or with bit 63 set, or something is `Broken`. -/
theorem verified_exact {d : Nat} (hd : 2 * d < 64) {scope : List (BitVec 64)}
    (hscope : scope.length = 4) {s t : State} {op : Op} {os : List Opening}
    (hs : Honest Q scope s (os.take s.leaves.length)) {ot : List Opening} (ht : Honest Q scope t ot)
    (hcap : s.leaves.length ≤ 2 ^ 63) (tl : t.leaves = s.leaves ++ op.outs)
    (ver : Verified Q d scope os s op) :
    (Exact s op ∧ ∀ x ∈ op.burn, NfAt Q s.leaves.length x) ∨ ∃ k, Broken d (pool (os.take k)) Q := by
  have outShows : ∀ n ∈ op.outs, ∃ o, Shows Q n o := fun n m =>
    shows_of_mem ht (by rw [tl]; exact List.mem_append_right _ m)
  have hlen : (os.take s.leaves.length).length = s.leaves.length := hs.1
  cases op with
  | credit => exact Or.inl ⟨trivial, by simp [Op.burn]⟩
  | auction => exact Or.inl ⟨trivial, by simp [Op.burn]⟩
  | spend sc rt burn asset debit outs frames release =>
    obtain ⟨k, nf0, nf1, cm0, cm1, cm2, pubAsset, binding, pubOut, w, n0, n1, n2, hk, l0, l1, l2,
      l3, l4, l5, l6, sat, logged, rfl, rfl, rfl, rfl, c0, c1, c2⟩ := ver
    rw [← take_pool (os := os) hk] at sat
    exact (spend_exact hd hscope hs hcap (by rw [hlen]; exact hk) l0 l1 l2 l3 l4 l5 l6 sat
      logged outShows c0 c1 c2 sc rt frames release).imp id (fun b => ⟨k, take_pool (os := os) hk ▸ b⟩)
  | collect sc rt channel outs keep =>
    obtain ⟨maxSteps, k, nf, payee, refund, binding, expiry, mode, w, np, nr, hSteps, hk, l0, l1,
      l2, l3, sat, logged, rfl, cp, cr, rfl⟩ := ver
    rw [← take_pool (os := os) hk] at sat
    exact (collect_exact hd hSteps hscope hs hcap l0 l1 l2 l3 sat logged outShows cp cr sc rt
      keep).imp id (fun b => ⟨k, take_pool (os := os) hk ▸ b⟩)

private theorem cap_le : D12Room.leaves ≤ 2 ^ 63 := by decide

/-- No sequence of appends takes the ledger past the checkpoint's bound on positions. -/
theorem run_leaves_le : ∀ (ops : List Op) (s : State), s.leaves.length ≤ D12Room.leaves →
    (run s ops).leaves.length ≤ D12Room.leaves
  | [], _, h => h
  | op :: ops, s, h => by
    simp only [run]
    split
    · rename_i t e
      exact run_leaves_le ops t (step_leaves e).2.1
    · exact run_leaves_le ops s h

/-- What the host verified of a sequence and one more append is what it verified of the sequence,
and of the last append against the ledger the sequence left, when that append is admitted. -/
theorem AllVerified.snoc_inv {d : Nat} {scope : List (BitVec 64)} {os : List Opening} {s : State}
    {ops : List Op} {op : Op} (h : AllVerified Q d scope os s (ops ++ [op])) :
    AllVerified Q d scope os s ops ∧
      ∀ t, step (run s ops) op = .ok t → Verified Q d scope os (run s ops) op := by
  induction ops generalizing s with
  | nil =>
    simp only [List.nil_append, AllVerified] at h
    refine ⟨trivial, fun t e => ?_⟩
    simp only [run] at e ⊢
    simp only [e] at h
    exact h.1
  | cons o ops ih =>
    simp only [List.cons_append, AllVerified] at h ⊢
    simp only [run]
    cases e : step s o with
    | ok t =>
      simp only [e] at h ⊢
      exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
    | error c =>
      simp only [e] at h ⊢
      exact ih h

/-- The induction behind `allExact_of_verified`, over the appends in the order they were made: every
ledger reached from the empty one by verified appends was reached by exact proofs with fresh new
positions, and every nullifier it has spent hashes one of its positions' indices or one with bit 63
set (`SpentAt`), or something is `Broken`. The positions of each ledger reached are the first
openings the wallets hold. -/
private theorem allExact_reached {d : Nat} (hd : 2 * d < 64) {scope : List (BitVec 64)}
    (hscope : scope.length = 4) (os : List Opening) : ∀ rs : List Op,
    Honest Q scope (run init rs.reverse) (os.take (run init rs.reverse).leaves.length) →
    AllVerified Q d scope os init rs.reverse →
    (AllExact init rs.reverse ∧ SpentAt Q (run init rs.reverse)) ∨ ∃ k, Broken d (pool (os.take k)) Q
  | [], _, _ => Or.inl ⟨trivial, fun x m => by simp [run, init] at m⟩
  | op :: rs, honest, proofs => by
    simp only [List.reverse_cons] at honest proofs ⊢
    obtain ⟨pv, lv⟩ := proofs.snoc_inv
    have scap : (run init rs.reverse).leaves.length ≤ 2 ^ 63 :=
      Nat.le_trans (run_leaves_le _ init (by simp [init])) cap_le
    rw [run_snoc] at honest ⊢
    cases h : step (run init rs.reverse) op with
    | ok t =>
      simp only [h] at honest ⊢
      obtain ⟨tl, tcap, tsp⟩ := step_leaves h
      have pre : (run init rs.reverse).leaves <+: t.leaves := tl ▸ List.prefix_append _ _
      have hs : Honest Q scope (run init rs.reverse) (os.take (run init rs.reverse).leaves.length) := by
        have := honest.prefix pre
        rwa [List.take_take, Nat.min_eq_left pre.length_le] at this
      rcases allExact_reached hd hscope os rs hs pv with ⟨ae, sp⟩ | b
      · rcases verified_exact hd hscope hs honest scap tl (lv t h) with ⟨ex, burned⟩ | b
        · have all : ∀ x ∈ op.burn ++ (run init rs.reverse).spent,
              NfAt Q (run init rs.reverse).leaves.length x :=
            fun x m => (List.mem_append.mp m).elim (burned x) (sp x)
          rcases step_fresh (d := d) (p := pool (os.take 0)) hscope honest
              (Nat.le_trans tcap cap_le) tl all with fresh | b
          · refine Or.inl ⟨ae.snoc fun _ _ => ⟨ex, fresh⟩, fun x m => ?_⟩
            rw [tsp] at m
            exact (all x m).mono (by rw [tl, List.length_append]; omega)
          · exact Or.inr ⟨0, b⟩
        · exact Or.inr b
      · exact Or.inr b
    | error c =>
      simp only [h] at honest ⊢
      rcases allExact_reached hd hscope os rs honest pv with ⟨ae, sp⟩ | b
      · refine Or.inl ⟨ae.snoc fun t' h' => ?_, sp⟩
        rw [h] at h'
        cases h'
      · exact Or.inr b

/-- **The proofs the host verified are exact.** From the empty ledger, for any sequence of appends
each admitted one of which the host verified with a satisfying trace of the spend circuit
(`.spend`) or the PayWord settlement circuit (`.collect`) at depth `d` against a tree the ledger
held (`AllVerified`), and whose positions are the openings the wallets hold (`Honest`), every
admitted append's proof states `Exact` and its new positions are `Fresh` (`AllExact`), unless one of
the exceptions in `Broken` holds for this log and some prefix tree. This requires two distinct
logged messages with one digest, colliding node calls for an authenticated recorded slot, or a
logged commitment with the empty digest. -/
theorem allExact_of_verified {d : Nat} (hd : 2 * d < 64) {scope : List (BitVec 64)}
    (hscope : scope.length = 4) (ops : List Op) (os : List Opening)
    (honest : Honest Q scope (run init ops) os) (proofs : AllVerified Q d scope os init ops) :
    AllExact init ops ∨ ∃ k, Broken d (pool (os.take k)) Q := by
  have h := allExact_reached (Q := Q) hd hscope os ops.reverse
  simp only [List.reverse_reverse, ← honest.1, List.take_length] at h
  exact (h honest proofs).imp And.left id

/-- **Exact conservation of the deployed ledger.** `D12Ledger.conserved` for the appends the host
verified: from the empty ledger, every asset's vault is exactly what its unspent notes claim, unless
one of the exceptions in `Broken` holds (`allExact_of_verified`). The same log covers the wallet
openings and the admitted traces throughout the run. -/
theorem conserved_of_verified {d : Nat} (hd : 2 * d < 64) {scope : List (BitVec 64)}
    (hscope : scope.length = 4) (ops : List Op) (os : List Opening)
    (honest : Honest Q scope (run init ops) os) (proofs : AllVerified Q d scope os init ops) :
    (∀ asset, live (run init ops) asset = (run init ops).vault asset) ∨
      ∃ k, Broken d (pool (os.take k)) Q := by
  exact (allExact_of_verified hd hscope ops os honest proofs).imp (conserved ops) id

/-- `D12Ledger.solvent` for the appends the host verified, unless one of the events `Broken` names
occurred. -/
theorem solvent_of_verified {d : Nat} (hd : 2 * d < 64) {scope : List (BitVec 64)}
    (hscope : scope.length = 4) (ops : List Op) (os : List Opening)
    (honest : Honest Q scope (run init ops) os) (proofs : AllVerified Q d scope os init ops) :
    (∀ asset, live (run init ops) asset ≤ (run init ops).vault asset) ∨
      ∃ k, Broken d (pool (os.take k)) Q := by
  exact (allExact_of_verified hd hscope ops os honest proofs).imp
    (fun exacts => solvent ops exacts.proved) id

#assert_std_axioms spend_exact input_is_leaf output_is_note collect_exact leaf_nf_index step_fresh
  distinct_of_honest verified_exact allExact_of_verified conserved_of_verified solvent_of_verified

#assert_std_axioms enc_inj hash32Lo_length pkPrf5_length payWordChanKey_length Broken.evidence
  not_broken_of_injOn not_broken_nil pool_length commit_same digest_same nf_bytes leaf_nf leaf_nf_at
  shows_of_honest shows_commit pair_sublist NfAt.mono contribution input_logged channel_logged
  channel_is_leaf payword_output shows_of_mem step_leaves run_prefix Honest.prefix take_pool cap_le
  run_leaves_le AllVerified.snoc_inv allExact_reached TraceCollision.broken

end Dreggference.D12LedgerCircuit

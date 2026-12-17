-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12Ledger
import PanZk.Pool.Pool5SpendSlabEmit
import PanZk.Pool.Pool5PayWordSlabEmit

/-!
# What the spend and PayWord circuits' soundness gives the ordered ledger

`D12Ledger.Proved` is the premise under which the ledger's appends keep
every vault at or above what unspent notes claim (`D12Ledger.solvent`).
It is derived here from the conclusions of
`PanZk.Pool.Pool5Spend.pool5SpendCircuit_sound` (a spend, `spend_proved`)
and `PanZk.Pool.Pool5PayWord.pool5PayWordSettleCircuit_sound` (a PayWord
collection, `collect_proved`), for a ledger whose
positions are the openings the wallets hold (`Honest`) and whose new
positions open to the outputs' commitments, or else one of the events
`Broken` names: two distinct messages with one digest, an authenticated path
whose every version repeats a node digest, or a commitment with the all-zero
digest of the empty leaf.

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

/-- The events up to which a verified spend states what the ledger relies on. -/
def Broken (d : Nat) (pool : Pool) : Prop :=
  (∃ (tag : List UInt8) (a b : List (BitVec 64)),
      tag.length + 8 * a.length ≤ 135 ∧ tag.length + 8 * b.length ≤ 135 ∧ a ≠ b ∧
        hash32Lo tag a = hash32Lo tag b) ∨
    (∃ cm idx, PathsCollide d pool cm idx) ∨
    (∃ ws, hash32Lo note5Tag ws = emptyLeaf)

theorem TraceCollision.broken {d : Nat} {pool : Pool} {qs : List SpongeQuery}
    (h : TraceCollision qs) : Broken d pool := by
  obtain ⟨tag, a, b, -, -, la, lb, ne, eq⟩ := h
  exact Or.inl ⟨tag, a, b, la, lb, ne, eq⟩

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
def Opens (scope : List (BitVec 64)) (j : Nat) (n : Note) (o : Opening) : Prop :=
  o.key.length = 4 ∧ o.guard.length = 4 ∧ o.asset.length = 4 ∧ o.owner.length = 4 ∧
    o.app.length = 4 ∧ o.salt.length = 3 ∧
    n.cm = enc o.cm ∧ n.asset = enc o.asset ∧ n.amount = o.amt.toNat ∧
    n.nf = enc (note5Nullifier o.key o.cm (BitVec.ofNat 64 j) scope) ∧
    (o.app = List.replicate 4 0#64 → o.owner = ownerRoot5 (pkPrf5 o.key) o.guard) ∧
    (o.app ≠ List.replicate 4 0#64 →
      ∃ r : List (BitVec 64), r.length = 4 ∧ o.owner = payWordNoteOwnerRoot o.key r)

/-- Every position of the ledger is the opening of the same index. -/
def Honest (scope : List (BitVec 64)) (s : State) (os : List Opening) : Prop :=
  ∃ len : os.length = s.leaves.length,
    ∀ j (h : j < os.length), Opens scope j (s.leaves[j]'(len ▸ h)) os[j]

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
    (hcm : note5Commit a1 v1 o1 t1 s1 = note5Commit a2 v2 o2 t2 s2) {d : Nat} {p : Pool} :
    ((a1, v1, o1, t1, s1) = (a2, v2, o2, t2, s2)) ∨ Broken d p := by
  by_cases e : (a1, v1, o1, t1, s1) = (a2, v2, o2, t2, s2)
  · exact Or.inl e
  · exact Or.inr (TraceCollision.broken
      (pool5_distinct_note_openings_collision a1 o1 t1 s1 a2 o2 t2 s2 v1 v2
        ha1 ho1 ht1 hs1 ha2 ho2 ht2 hs2 hcm e))

/-- One hash under one tag: equal digests of short messages are equal
messages, or a collision. -/
private theorem digest_same {tag : List UInt8} {a b : List (BitVec 64)}
    (la : tag.length + 8 * a.length ≤ 135) (lb : tag.length + 8 * b.length ≤ 135)
    (h : hash32Lo tag a = hash32Lo tag b) {d : Nat} {p : Pool} : a = b ∨ Broken d p := by
  by_cases e : a = b
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨tag, a, b, la, lb, e, h⟩)

/-- A real input of a satisfying trace is the ledger's note at its index, with
the input's nullifier, asset and amount, or something is `Broken`. -/
theorem input_is_leaf {d : Nat} {scope : List (BitVec 64)} {s : State}
    {os : List Opening} (honest : Honest scope s os) {k : Nat} (hk : k ≤ os.length)
    {nf tx : List (BitVec 64)} {eff : BitVec 64}
    (v : ValidInput5 d (pool5Root d (pool (os.take k))) scope nf tx eff)
    (real : v.isDummy = false)
    (slot : SlotResolved d (pool (os.take k))
      (note5Commit v.asset v.amt (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.appTag v.salt)
      v.leafIdx.toNat) :
    (∃ (j : Nat) (h : j < s.leaves.length), j = v.leafIdx.toNat ∧ (s.leaves[j]).nf = enc nf ∧
        (s.leaves[j]).asset = enc tx ∧ (s.leaves[j]).amount = eff.toNat) ∨
      Broken d (pool (os.take k)) := by
  obtain ⟨len, opens⟩ := honest
  rcases slot with ⟨_, paths⟩ | empty | held
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, paths⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, empty⟩))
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
  obtain ⟨hk4, hg4, ha4, ho4, happ4, hs3, ncm, nasset, namt, nnf, owns, -⟩ :=
    opens v.leafIdx.toNat idx.2
  have hpk : (pkPrf5 v.skSpend).length = 4 := hash32Lo_length _ _
  refine (commit_same (d := d) (p := pool (os.take k)) (o2 := os[v.leafIdx.toNat].owner)
      v.hasset (hash32Lo_length _ _) v.happ v.hsalt ha4 ho4 happ4 hs3 cmEq.symm).elim
    (fun same => ?_) (fun broken => Or.inr broken)
  simp only [Prod.mk.injEq] at same
  obtain ⟨sa, sv, so, st, ss⟩ := same
  have app0 := v.hrealStandard real
  have owner := owns (st ▸ app0)
  -- The owner root: one key and guard, or a collision of `ownerRoot5`.
  have own_bytes : own5Tag.length + 8 * (pkPrf5 v.skSpend ++ v.guardRoot).length ≤ 135 := by
    rw [List.length_append, hpk, v.hguard]; decide
  have own_bytes' : own5Tag.length + 8 * (pkPrf5 os[v.leafIdx.toNat].key ++ os[v.leafIdx.toNat].guard).length ≤ 135 := by
    rw [List.length_append, pkPrf5_length, hg4]; decide
  refine (digest_same (d := d) (p := pool (os.take k)) own_bytes own_bytes' (so.trans owner)).elim
    (fun own => ?_) (fun broken => Or.inr broken)
  obtain ⟨pk, -⟩ := List.append_inj own (by rw [hpk, pkPrf5_length])
  have pk_bytes : ∀ x : List (BitVec 64), x.length = 4 → pk5Tag.length + 8 * x.length ≤ 135 :=
    fun x hx => by rw [hx]; decide
  refine (digest_same (d := d) (p := pool (os.take k)) (pk_bytes _ v.hsk) (pk_bytes _ hk4) pk).elim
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
def Shows (n : Note) (o : Opening) : Prop :=
  o.asset.length = 4 ∧ o.owner.length = 4 ∧ o.app.length = 4 ∧ o.salt.length = 3 ∧
    n.cm = enc o.cm ∧ n.asset = enc o.asset ∧ n.amount = o.amt.toNat

/-- A note showing an opening whose commitment is that of `asset` and `amt`
has that asset and amount, or something is `Broken`. -/
theorem shows_commit {d : Nat} {p : Pool} {asset owner app salt : List (BitVec 64)}
    {amt : BitVec 64} (ha : asset.length = 4) (ho : owner.length = 4) (hp : app.length = 4)
    (hs : salt.length = 3) {n : Note} {o : Opening} (shows : Shows n o)
    (hcm : n.cm = enc (note5Commit asset amt owner app salt)) :
    (n.asset = enc asset ∧ n.amount = amt.toNat) ∨ Broken d p := by
  obtain ⟨ha', ho', hp', hs', ncm, nasset, namt⟩ := shows
  have e : o.cm = note5Commit asset amt owner app salt :=
    enc_inj (by simp only [Opening.cm, note5Commit, hash32Lo_length]) (ncm.symm.trans hcm)
  refine (commit_same ha' ho' hp' hs' ha ho hp hs e).elim (fun same => ?_) (fun b => Or.inr b)
  simp only [Prod.mk.injEq] at same
  exact Or.inl ⟨by rw [nasset, same.1], by rw [namt, same.2.1]⟩

/-- An output of a satisfying trace that the ledger appends as a note showing
some opening has the trace's asset and amount, or something is `Broken`. -/
theorem output_is_note {d : Nat} {p : Pool} {tx cmOut : List (BitVec 64)} {amt : BitVec 64}
    (htx : tx.length = 4) (vo : ValidOutput5 tx cmOut amt) {n : Note} {o : Opening}
    (shows : Shows n o) (hcm : n.cm = enc cmOut) :
    (n.asset = enc tx ∧ n.amount = amt.toNat) ∨ Broken d p :=
  shows_commit htx vo.howner vo.happ vo.hsalt shows (vo.hcm ▸ hcm)

private theorem pair_sublist {α : Type} : ∀ (l : List α) (i j : Nat) (hij : i < j)
    (hj : j < l.length), [l[i], l[j]].Sublist l
  | x :: xs, 0, j + 1, _, hj => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact List.Sublist.cons_cons x (List.singleton_sublist.mpr (List.getElem_mem _))
  | x :: xs, i + 1, j + 1, h, hj => by
    simp only [List.getElem_cons_succ]
    exact List.Sublist.cons x (pair_sublist xs i j (by omega) (by simpa using hj))

/-- What one input of a trace contributes to the ledger's inputs: nothing for
a dummy, its note for a real input. -/
private theorem contribution {d : Nat} {scope : List (BitVec 64)}
    {s : State} {os : List Opening} (honest : Honest scope s os) {k : Nat} (hk : k ≤ os.length)
    {nf tx : List (BitVec 64)} {eff : BitVec 64}
    (v : ValidInput5 d (pool5Root d (pool (os.take k))) scope nf tx eff)
    (slot : v.isDummy = false → SlotResolved d (pool (os.take k))
      (note5Commit v.asset v.amt (ownerRoot5 (pkPrf5 v.skSpend) v.guardRoot) v.appTag v.salt)
      v.leafIdx.toNat) :
    (v.isDummy = true ∧ eff.toNat = 0) ∨
      (∃ (j : Nat) (h : j < s.leaves.length), (s.leaves[j]).nf = enc nf ∧
        (s.leaves[j]).asset = enc tx ∧ (s.leaves[j]).amount = eff.toNat) ∨
      Broken d (pool (os.take k)) := by
  cases real : v.isDummy
  · rcases input_is_leaf honest hk v real (slot real) with ⟨j, h, -, rest⟩ | b
    · exact Or.inr (Or.inl ⟨j, h, rest⟩)
    · exact Or.inr (Or.inr b)
  · have e := v.heff
    simp only [real, ↓reduceIte] at e
    exact Or.inl ⟨rfl, by rw [e]; rfl⟩

/-- **The spend proof states `Proved`.** For a ledger whose positions are the
openings the wallets hold, a satisfying trace of the spend circuit against
the tree of its first `k` positions (a root the pool still knows), whose
outputs the ledger appends as notes showing openings, states what
`D12Ledger.Proved` requires of the spend that burns its two nullifiers and
pays `pubOut` of `pubAsset` — unless one of the events `Broken` names
occurred. `Honest` and the outputs' openings are the wallets' (each holds
the opening of its notes); the trace is the one whose proof the host
verified. -/
theorem spend_proved {d : Nat} (hd : 2 * d < 64) {scope : List (BitVec 64)}
    (hscope : scope.length = 4) {s : State} {os : List Opening} (honest : Honest scope s os)
    {k : Nat} (hk : k ≤ os.length)
    {nf0 nf1 cm0 cm1 cm2 pubAsset binding : List (BitVec 64)} {pubOut : BitVec 64}
    (hNf0 : nf0.length = 4) (hNf1 : nf1.length = 4) (hCm0 : cm0.length = 4)
    (hCm1 : cm1.length = 4) (hCm2 : cm2.length = 4) (hPubA : pubAsset.length = 4)
    (hBind : binding.length = 4) {w : Nat → BitVec 64}
    (sat : (pool5SpendCircuit d).Sat
      (pool5Root d (pool (os.take k)) ++ scope ++ nf0 ++ nf1 ++ cm0 ++ cm1 ++ cm2 ++
        pubAsset ++ [pubOut] ++ binding) w)
    {n0 n1 n2 : Note} {p0 p1 p2 : Opening} (s0 : Shows n0 p0) (s1 : Shows n1 p1)
    (s2 : Shows n2 p2) (c0 : n0.cm = enc cm0) (c1 : n1.cm = enc cm1) (c2 : n2.cm = enc cm2)
    (sc rt : Bool) (frames : Nat) (release : Option Nat) :
    Proved s (.spend sc rt [enc nf0, enc nf1] (enc pubAsset) pubOut.toNat [n0, n1, n2] frames
        release) ∨
      Broken d (pool (os.take k)) := by
  obtain ⟨tx, eff0, eff1, o0, o1, o2, v0, v1, htx, -, -, -, -, slot0, slot1, ⟨vo0⟩, ⟨vo1⟩,
      ⟨vo2⟩, bal, pub, neq⟩ :=
    pool5SpendCircuit_sound d hd (pool (os.take k)) (pool_length _) scope nf0 nf1 cm0 cm1 cm2
      pubAsset binding pubOut hscope hNf0 hNf1 hCm0 hCm1 hCm2 hPubA hBind w sat
  refine (output_is_note htx vo0 s0 c0).elim (fun out0 => ?_) (fun b => Or.inr b)
  refine (output_is_note htx vo1 s1 c1).elim (fun out1 => ?_) (fun b => Or.inr b)
  refine (output_is_note htx vo2 s2 c2).elim (fun out2 => ?_) (fun b => Or.inr b)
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
  rcases contribution honest hk v0 slot0 with ⟨-, z0⟩ | ⟨j0, h0, f0, a0, m0⟩ | b
  · -- the first input is a dummy
    rcases contribution honest hk v1 slot1 with ⟨-, z1⟩ | ⟨j1, h1, f1, a1, m1⟩ | b
    · refine Or.inl ⟨[], enc tx, List.nil_sublist _, by simp, outsA, ?_, which⟩
      rw [outsT]
      simp only [total, List.map_nil, List.sum_nil]
      omega
    · refine Or.inl ⟨[s.leaves[j1]], enc tx, List.singleton_sublist.mpr (List.getElem_mem _),
        by simp [f1, a1], outsA, ?_, which⟩
      rw [outsT]
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m1]
      omega
    · exact Or.inr b
  · rcases contribution honest hk v1 slot1 with ⟨-, z1⟩ | ⟨j1, h1, f1, a1, m1⟩ | b
    · refine Or.inl ⟨[s.leaves[j0]], enc tx, List.singleton_sublist.mpr (List.getElem_mem _),
        by simp [f0, a0], outsA, ?_, which⟩
      rw [outsT]
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m0]
      omega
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
      rcases Nat.lt_trichotomy j0 j1 with lt | eq | gt
      · exact Or.inl ⟨_, enc tx, pair_sublist _ _ _ lt h1, each, outsA, sum, which⟩
      · subst eq
        exact absurd (f0.symm.trans f1) nfNe
      · refine Or.inl ⟨[s.leaves[j1], s.leaves[j0]], enc tx, pair_sublist _ _ _ gt h0,
          fun n m => each n (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
            exact m.symm), outsA, ?_, which⟩
        rw [← sum]
        simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
    · exact Or.inr b
  · exact Or.inr b

/-- The all-zero words of an absent PayWord output. -/
def zero4 : List (BitVec 64) := List.replicate 4 0#64

/-- The ledger's channel note of a PayWord settlement: the note at the
settlement's index, with its nullifier, asset and deposit, or something is
`Broken`. -/
private theorem channel_is_leaf {d maxSteps : Nat} {scope : List (BitVec 64)} {s : State}
    {os : List Opening} (honest : Honest scope s os) {k : Nat}
    {nf payee refund : List (BitVec 64)} {expiry mode : BitVec 64}
    (v : ValidPayWordSettle d maxSteps (pool5Root d (pool (os.take k))) scope nf payee refund
      expiry mode)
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
      Broken d (pool (os.take k)) := by
  obtain ⟨len, opens⟩ := honest
  rcases slot with ⟨_, paths⟩ | empty | held
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, paths⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, empty⟩))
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
  obtain ⟨hk4, -, ha4, ho4, happ4, hs3, -, nasset, namt, nnf, -, chan⟩ :=
    opens v.leafIdx.toNat idx.2
  refine (commit_same (d := d) (p := pool (os.take k)) ha4 ho4 happ4 hs3 v.hasset
      (hash32Lo_length _ _) (hash32Lo_length _ _) v.hsaltIn cmEq).elim
    (fun same => ?_) (fun broken => Or.inr broken)
  simp only [Prod.mk.injEq] at same
  obtain ⟨sa, sv, so, st, ss⟩ := same
  obtain ⟨r, hr, owner⟩ := chan (st ▸ v.happNonZero)
  have bytes : ∀ x : List (BitVec 64), x.length = 8 →
      payWordNoteOwnerTag.length + 8 * x.length ≤ 135 := fun x hx => by rw [hx]; decide
  refine (digest_same (d := d) (p := pool (os.take k))
      (bytes _ (by rw [List.length_append, hk4, hr]))
      (bytes _ (by rw [List.length_append, payWordChanKey_length, v.hpayerOwn])) (owner.symm.trans so)).elim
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
    (pos : present → cm = note5Commit asset amt owner zero4 salt) (absent : ¬present → cm = zero4)
    (absentAmt : ¬present → amt = 0#64) {n : Note} {o : Opening} (shows : Shows n o)
    (hcm : n.cm = enc cm) :
    (total (if cm = zero4 then [] else [n]) = amt.toNat ∧
        ∀ x ∈ (if cm = zero4 then [] else [n]), x.asset = enc asset) ∨ Broken d p := by
  by_cases z : cm = zero4
  · simp only [z, ↓reduceIte, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    by_cases pr : present
    · -- a present output whose commitment is all zero
      exact Or.inr (Or.inr (Or.inr ⟨_, (pos pr).symm.trans z⟩))
    · rw [absentAmt pr]; exact Or.inl rfl
  · by_cases pr : present
    · refine (shows_commit ha ho (by rfl) hs shows (pos pr ▸ hcm)).elim
        (fun e => Or.inl ?_) (fun b => Or.inr b)
      simp only [z, ↓reduceIte, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq, e.1, e.2, Nat.add_zero]
      first | trivial | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩
    · exact absurd (absent pr) z

/-- **The PayWord proof states `Proved`.** For a ledger whose positions are the
openings the wallets hold, a satisfying trace of the PayWord settlement
circuit against the tree of its first `k` positions, whose nonzero outputs
the ledger appends (payee first, refund last) as notes showing openings,
states what `D12Ledger.Proved` requires of the collection of its channel,
unless one of the events `Broken` names occurred. -/
theorem collect_proved {d maxSteps : Nat} (hd : 2 * d < 64) (hSteps : maxSteps < 2 ^ 64)
    {scope : List (BitVec 64)} (hscope : scope.length = 4) {s : State} {os : List Opening}
    (honest : Honest scope s os) {k : Nat}
    {nf payee refund binding : List (BitVec 64)} {expiry mode : BitVec 64}
    (hNf : nf.length = 4) (hPayee : payee.length = 4) (hRefund : refund.length = 4)
    (hBind : binding.length = 4) {w : Nat → BitVec 64}
    (sat : (pool5PayWordSettleCircuit d maxSteps).Sat
      (pool5Root d (pool (os.take k)) ++ scope ++ nf ++ payee ++ refund ++ [expiry, mode] ++
        binding) w)
    {np nr : Note} {op or : Opening} (sp : Shows np op) (sr : Shows nr or)
    (cp : np.cm = enc payee) (cr : nr.cm = enc refund) (sc rt keep : Bool) :
    Proved s (.collect sc rt (enc nf)
        ((if payee = zero4 then [] else [np]) ++ (if refund = zero4 then [] else [nr])) keep) ∨
      Broken d (pool (os.take k)) := by
  obtain ⟨v, -, slot⟩ := pool5PayWordSettleCircuit_sound d maxSteps hd hSteps (pool (os.take k))
    (pool_length _) scope nf payee refund binding expiry mode hscope hNf hPayee hRefund hBind w sat
  refine (channel_is_leaf honest v slot).elim (fun chan => ?_) (fun b => Or.inr b)
  obtain ⟨c, mem, cnf, casset, camt⟩ := chan
  have paidZero : ¬(v.k ≠ 0#64) → v.paid = 0#64 := fun h => by
    have hk : v.k = 0#64 := by simpa using h
    have := v.hpaidMul
    rw [hk] at this
    exact BitVec.eq_of_toNat_eq (by simpa using this)
  refine (payword_output (present := v.k ≠ 0#64) v.hasset v.hpayeeOwn v.hpayeeSalt v.hpayeeCm
      (fun h => v.hpayeeZero (by simpa using h)) paidZero sp cp).elim
    (fun pay => ?_) (fun b => Or.inr b)
  refine (payword_output (present := v.refund ≠ 0#64) v.hasset v.hpayerOwn v.hsaltIn
      v.hrefundPos (fun h => v.hrefundZero (by simpa using h)) (fun h => by simpa using h) sr
      cr).elim (fun ref => ?_) (fun b => Or.inr b)
  refine Or.inl ⟨c, mem, cnf, fun o m => ?_, ?_⟩
  · rcases List.mem_append.mp m with m | m
    · rw [pay.2 o m, casset]
    · rw [ref.2 o m, casset]
  · have := v.hconserve
    simp only [total, List.map_append, List.sum_append] at pay ref ⊢
    rw [pay.1, ref.1, camt]
    exact this

#assert_std_axioms spend_proved input_is_leaf output_is_note collect_proved

end Dreggference.D12LedgerCircuit

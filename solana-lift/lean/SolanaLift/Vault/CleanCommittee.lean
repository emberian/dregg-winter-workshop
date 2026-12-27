-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanVk
import PanZk.Zkvm.QAxAnchorQuorum

/-!
# The committee of a settlement in the seven-instruction vault

What `settle` asks of the committee that a receipt names, and what it does to the vault's
committee, its epoch key and its epoch.

A receipt names a committee at bytes 312 to 344 of its data and a successor at 232 to 264.
`settled_committee`: of every successful run of the handler,

* the named committee is the one the vault holds, or it is zero (the branch of the force window);
* where the receipt carries no successor, the instruction prefix is one byte and the vault keeps its
  committee, its key and its epoch;
* where it carries one, the receipt names a committee, so the vault's (a settlement of the force
  window hands nothing over), the instruction prefix is 65 bytes, its bytes 1 to 33 are not zero, the receipt's
  32 bytes are the hash of `SSQROT01` and the 64 bytes of the instruction, the vault's committee
  and key are those 64 bytes after the run, and its epoch is one more and did not wrap.

The checks before the successor leave the input as it was, so they are read of what the handler
was given. The successor is installed before the outbox is created: every way the four accounts
can coincide is run on symbols to the end of the handler, as for the state root.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit OrderFill RootProof

set_option autoImplicit false
set_option maxRecDepth 6000

/-- The four words at `a + o` are zero. -/
def Zero32 (g : GuestMem) (a o : Nat) : Prop := ∀ j, j < 4 → wd g (a + (o + 8 * j)) = some 0

/-- One of the four words at `a + o` is not zero. -/
def Some32 (g : GuestMem) (a o : Nat) : Prop := ∃ j, j < 4 ∧ ∃ x, wd g (a + (o + 8 * j)) = some x ∧ x ≠ 0

/-- The four words at `a + o` of `g` are those at `b + p` of `m`. -/
def Same32 (g : GuestMem) (a o : Nat) (m : GuestMem) (b p : Nat) : Prop :=
  ∀ j, j < 4 → ∃ x, wd g (a + (o + 8 * j)) = some x ∧ wd m (b + (p + 8 * j)) = some x

theorem Zero32.not_some {g : GuestMem} {a o : Nat} (z : Zero32 g a o) : ¬ Some32 g a o :=
  fun ⟨j, hj, _, hx, ne⟩ => ne (Option.some.inj (hx.symm.trans (z j hj)))

/-- What `SSQROT01` commits to: the 64 bytes after the instruction's first. -/
def rotationBytes (g : GuestMem) (D : Nat) : List UInt8 :=
  leB 8 (Kit.word "SSQROT01") ++ bytesAt g (.ofNat (D + 1)) 32 ++ bytesAt g (.ofNat (D + 33)) 32

/-- The receipt carries no successor: the vault keeps what it has. -/
structure Stays (g m : GuestMem) (A : Nat → Nat) (l : Nat) : Prop where
  silent : Zero32 g (A 2) (aData + 232)
  short : l = 1 ∨ l = 1 + vkPathLen
  committee : Same32 g (A 1) (aData + v3CommitteeRoot) m (A 1) (aData + v3CommitteeRoot)
  key : Same32 g (A 1) (aData + v3EpochEncKey) m (A 1) (aData + v3EpochEncKey)
  epoch : ∃ e, wd g (A 1 + (aData + v3Epoch)) = some e ∧ wd m (A 1 + (aData + v3Epoch)) = some e

/-- The receipt carries a successor: the instruction opens it, and the vault has both halves and the next epoch. -/
structure Rotates (K : List UInt8 → Nat → UInt64) (g m : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop where
  named : Some32 g (A 2) (aData + 232)
  /-- The receipt names a committee: it is not one of the force window. -/
  seated : Some32 g (A 2) (aData + 312)
  long : l = settleRotIxLen ∨ l = settleRotIxLen + vkPathLen
  committee : Same32 g D 1 m (A 1) (aData + v3CommitteeRoot)
  key : Same32 g D 33 m (A 1) (aData + v3EpochEncKey)
  nonzero : Some32 g D 1
  epoch : ∃ e, wd g (A 1 + (aData + v3Epoch)) = some e ∧ e ≠ 0xffffffffffffffff ∧
    wd m (A 1 + (aData + v3Epoch)) = some (e + 1)
  opens : ∀ j, j < 4 → wd g (A 2 + (aData + 232 + 8 * j)) = some (K (rotationBytes g D) j)

/-- The committee path of a settlement, from the memory `g` that the handler began with to the memory `m` it left. -/
structure Committee (K : List UInt8 → Nat → UInt64) (g m : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop where
  authorized : Zero32 g (A 2) (aData + 312) ∨
    Same32 g (A 2) (aData + 312) g (A 1) (aData + v3CommitteeRoot)
  handover : Stays g m A l ∨ Rotates K g m A D l

namespace Handover

/-- The receipt's successor is zero. -/
def silent : Test := eq (any32 (acct 2) (aData + 232)) 0

def keep : Stm := settleLength 327 1

def slicesRot : List (E × E) := [(lit (nameAt 0), 8), (ixd + lit 1, 32), (ixd + lit 33, 32)]

def sliceWords (D : Nat) : List (UInt64 × UInt64) :=
  [(.ofNat (nameAt 0), 8), (.ofNat (D + 1), 32), (.ofNat (D + 33), 32)]

/-- The branch that installs a successor. -/
def install : Stm := .all [
  must 338 (ne (any32 (acct 2) (aData + 312)) 0),
  settleLength 328 settleRotIxLen,
  must 329 (ne (vf (acct 1) v3Epoch) (.lit 0xffffffffffffffff)),
  nonzero 330 32 ixd 1,
  putName 0 "SSQROT01",
  hash (lit cDigest2) slicesRot,
  same 331 32 (lit cDigest2) (acct 2) 0 (aData + 232),
  copy 32 (acct 1) ixd (aData + v3CommitteeRoot) 1,
  copy 32 (acct 1) ixd (aData + v3EpochEncKey) 33,
  .st .b8 (acct 1) (aData + v3Epoch) (vf (acct 1) v3Epoch + 1)]

/-- What follows the successor: the outbox and the vault's cursors. -/
def remaining : List Stm := settle.list.drop 33

theorem writes_eq : writes = Stm.all (.ite silent keep install :: remaining) := by decide +kernel

/-! ## Words -/

theorem or_zero {a b : UInt64} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  have split : (a ||| b).toNat = a.toNat ||| b.toNat := by rw [UInt64.toNat_or]
  have h' : a.toNat ||| b.toNat = 0 := split.symm.trans (congrArg UInt64.toNat h)
  have bits : ∀ i, (a.toNat.testBit i || b.toNat.testBit i) = false := fun i => by
    rw [← Nat.testBit_or, h', Nat.zero_testBit]
  have ha : a.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.zero_testBit]; exact (Bool.or_eq_false_iff.mp (bits i)).1
  have hb : b.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.zero_testBit]; exact (Bool.or_eq_false_iff.mp (bits i)).2
  exact ⟨UInt64.toNat_inj.mp ha, UInt64.toNat_inj.mp hb⟩

section
variable {g : GuestMem} {p a o : Nat}

theorem any32_sees (P : Points g p (.ofNat a)) (ho : o + 32 ≤ 32768) : Sees g (any32 (at_ p) o) :=
  ⟨⟨⟨P.sees_ld .b8 (by omega), P.sees_ld .b8 (by omega)⟩, P.sees_ld .b8 (by omega)⟩, P.sees_ld .b8 (by omega)⟩

theorem any32_parts (P : Points g p (.ofNat a)) (ho : o + 32 ≤ 32768) {v : UInt64}
    (h : (any32 (at_ p) o).val g = some v) :
    ∃ x0 x1 x2 x3, wd g (a + (o + 8 * 0)) = some x0 ∧ wd g (a + (o + 8 * 1)) = some x1 ∧
      wd g (a + (o + 8 * 2)) = some x2 ∧ wd g (a + (o + 8 * 3)) = some x3 ∧ v = x0 ||| x1 ||| x2 ||| x3 := by
  obtain ⟨x012, x3, h012, h3, rfl⟩ := E.bin_some h
  obtain ⟨x01, x2, h01, h2, rfl⟩ := E.bin_some h012
  obtain ⟨x0, x1, h0, h1, rfl⟩ := E.bin_some h01
  have rd : ∀ k, k < 32768 → ∀ y, (w8 (at_ p) k).val g = some y → wd g (a + k) = some y := by
    intro k hk y hy
    rw [w8, P.ld, ofNat_off _ hk] at hy
    exact hy
  exact ⟨x0, x1, x2, x3, rd _ (by omega) _ h0, rd _ (by omega) _ h1, rd _ (by omega) _ h2, rd _ (by omega) _ h3, rfl⟩

theorem any32_zero (P : Points g p (.ofNat a)) (ho : o + 32 ≤ 32768)
    (h : (any32 (at_ p) o).val g = some 0) : Zero32 g a o := by
  obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, e⟩ := any32_parts P ho h
  obtain ⟨e012, z3⟩ := or_zero e.symm
  obtain ⟨e01, z2⟩ := or_zero e012
  obtain ⟨z0, z1⟩ := or_zero e01
  intro j hj
  match j, hj with
  | 0, _ => rw [h0, z0]
  | 1, _ => rw [h1, z1]
  | 2, _ => rw [h2, z2]
  | 3, _ => rw [h3, z3]
  | j + 4, hj => omega

theorem any32_some (P : Points g p (.ofNat a)) (ho : o + 32 ≤ 32768) {v : UInt64}
    (h : (any32 (at_ p) o).val g = some v) (nz : v ≠ 0) : Some32 g a o := by
  obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, e⟩ := any32_parts P ho h
  by_cases z0 : x0 = 0
  · by_cases z1 : x1 = 0
    · by_cases z2 : x2 = 0
      · refine ⟨3, by decide, x3, h3, fun z3 => nz ?_⟩
        subst z0 z1 z2 z3
        exact e.trans (by decide)
      · exact ⟨2, by decide, x2, h2, z2⟩
    · exact ⟨1, by decide, x1, h1, z1⟩
  · exact ⟨0, by decide, x0, h0, z0⟩

end

/-! ## The checks before the successor -/

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g u m : GuestMem} {A L : Nat → Nat} {n d D l : Nat}

theorem found_checks (T : Tidy S) (F : Flat g) (h : checks.eval S statements (n + 1) d g = .ok u) : Found g u := by
  have q := checks_quiet
  unfold Stm.quiet at q
  split at q
  · rename_i W hW
    refine ⟨W, fun w hw => ?_, foot_keeps T _ _ _ _ hW _ _ F h⟩
    have := List.all_eq_true.mp q w hw
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  · cases q

/-- The receipt's committee is zero, or it is the vault's. -/
theorem gate_held (T : Tidy S) (B : Began g0 g 7 A L D l) (h : checks.eval S statements (n + 1) d g = .ok u) :
    Zero32 g (A 2) (aData + 312) ∨ Same32 g (A 2) (aData + 312) g (A 1) (aData + v3CommitteeRoot) := by
  have mem : CleanClosedWorld.settleCommitteeGate (acct 1) (acct 2) ∈ checks.atoms := by decide +kernel
  obtain ⟨m, m', f, -, e⟩ := atoms_held T checks_quiet B.flat h mem
  have v := B.walked.acct_points (i := 1) (by decide)
  have p := B.walked.acct_points (i := 2) (by decide)
  change (match (eq (any32 (acct 2) (aData + 312)) 0).val m with
    | none => Res.no
    | some true => _
    | some false => (same 319 32 (acct 2) (acct 1) (aData + 312) (aData + v3CommitteeRoot)).eval S statements (n + 1) d m) = _ at e
  split at e
  · cases e
  · rename_i zero
    obtain ⟨x, hx, h0⟩ := eq_held zero
    cases h0
    exact .inl (any32_zero p (by decide) ((sees_val f B.flat (any32_sees p (by decide))).symm.trans hx))
  · refine .inr fun j hj => ?_
    obtain ⟨x, h1, h2⟩ := (same_words e).2 j hj
    have o1 : aData + 312 + 8 * j < 32768 := by simp only [aData]; omega
    have o2 : aData + v3CommitteeRoot + 8 * j < 32768 := by simp only [aData, v3CommitteeRoot]; omega
    rw [w8, acct, sees_val f B.flat (p.sees_ld .b8 o1), p.ld, ofNat_off _ o1] at h1
    rw [w8, acct, sees_val f B.flat (v.sees_ld .b8 o2), v.ld, ofNat_off _ o2] at h2
    exact ⟨x, h1, h2⟩

/-- The vault's words up to its batch number are there to read. -/
theorem vault_reads (T : Tidy S) (B : Began g0 g 7 A L D l) (h : checks.eval S statements (n + 1) d g = .ok u) :
    ∀ o, o + 8 ≤ aData + v3BatchSeq + 8 → ∃ x, wd g (A 1 + o) = some x := by
  have v := B.walked.acct_points (i := 1) (by decide)
  have t := OrderFill.must_given T checks_quiet B.flat h
    (r := 304) (t := ne (vf (acct 1) v3BatchSeq) (.lit 0xffffffffffffffff))
    (v.sees_ld .b8 (by decide)) trivial (by decide +kernel)
  obtain ⟨x, y, hx, -, -⟩ := ne_held t
  rw [vf, w8, acct, v.ld, ofNat_off _ (by decide)] at hx
  intro o ho
  have := B.walked.walk.top 1 (by decide)
  have := B.walked.high
  have := B.walked.walk.low 1 (by decide)
  have ad : aData = 88 := rfl
  have bs : v3BatchSeq = 304 := rfl
  exact load_below B.flat (q := A 1 + (aData + v3BatchSeq)) hx (by omega) (by simp only [size]; omega) (.inl (by omega))

/-- The instruction's data is there to read, to the program's address after it. -/
theorem ix_reads (T : Tidy S) (B : Began g0 g 7 A L D l) (h : checks.eval S statements (n + 1) d g = .ok u) :
    ∀ o, o + 8 ≤ l + 32 → ∃ x, wd g (D + o) = some x := by
  have mem : same 10 32 (at_ (table + 8 * 1)) (at_ idAt) aOwner 0 ∈ checks.atoms := by decide +kernel
  obtain ⟨x, -, hx⟩ := OrderFill.same_given T checks_quiet B.flat h
    (B.walked.acct_points (i := 1) (by decide)) B.walked.prog_points (by decide) (by decide) mem 3 (by decide)
  rw [OrderFill.at8, ofNat_off _ (by decide)] at hx
  intro o ho
  have := B.walked.low
  have := B.walked.high
  exact load_below B.flat (q := D + l + (0 + 8 * 3)) hx (by omega) (by simp only [size]; omega) (.inl (by omega))

theorem len_is {c N : Nat} (W : Walked u c A L D l) (h : ixl.val u = some (.ofNat N)) (hN : N < 2 ^ 64) : l = N := by
  have e : wd u lenAt = some (.ofNat N) := (at_val u lenAt).symm.trans h
  rw [W.long] at e
  have e' := congrArg UInt64.toNat (Option.some.inj e)
  have most := W.most
  simp only [maxLen] at most
  rw [lit_toNat (n := l) (by omega), lit_toNat (n := N) hN] at e'
  exact e'

/-! ## Which branch ran -/

theorem all_cons {fs : List Stm} {a : Stm} {k : List Stm} {x y z : GuestMem} (hk : k ≠ [])
    (h1 : a.eval S fs (n + 1) d x = .ok y) (h2 : (Stm.all k).eval S fs (n + 1) d y = .ok z) :
    (Stm.all (a :: k)).eval S fs (n + 1) d x = .ok z := by
  cases k with
  | nil => exact absurd rfl hk
  | cons b k =>
    show (a.eval S fs (n + 1) d x).bind _ = _
    rw [h1]
    exact h2

theorem remaining_some : remaining ≠ [] := by decide +kernel

theorem need_same {fs : List Stm} {r : Nat} : ∀ {ts : List Test} {x y : GuestMem},
    (need r ts).eval S fs (n + 1) d x = .ok y → y = x
  | [], _, _, h => by cases h
  | t :: ts, x, y, h => by
    change (match t.val x with | none => Res.no | some true => .ok x | some false => (need r ts).eval S fs (n + 1) d x) = _ at h
    split at h
    · cases h
    · cases h; rfl
    · exact need_same h

theorem length_ok {code base : Nat} {x y : GuestMem}
    (h : (settleLength code base).eval S statements (n + 1) d x = .ok y) :
    (ixl.val x = some (.ofNat base) ∨ ixl.val x = some (.ofNat (base + vkPathLen))) ∧ y = x := by
  refine ⟨?_, need_same h⟩
  obtain ⟨t, ht, v⟩ := need_held h
  rcases List.mem_cons.mp ht with rfl | ht
  · obtain ⟨_, a, b⟩ := eq_held v
    cases b
    exact .inl a
  · cases List.mem_singleton.mp ht
    obtain ⟨_, a, b⟩ := eq_held v
    cases b
    exact .inr a

theorem branch (r : writes.eval S statements (n + 1) d u = .ok m) :
    (silent.val u = some true ∧ (ixl.val u = some (.ofNat 1) ∨ ixl.val u = some (.ofNat (1 + vkPathLen))) ∧ (Stm.all remaining).eval S statements (n + 1) d u = .ok m) ∨
    (silent.val u = some false ∧ (Stm.all (install :: remaining)).eval S statements (n + 1) d u = .ok m) := by
  rw [writes_eq] at r
  obtain ⟨y, hx, hr⟩ := all_cut (a := Stm.ite silent keep install) (l := remaining) remaining_some r
  change (match silent.val u with
    | none => Res.no
    | some true => keep.eval S statements (n + 1) d u
    | some false => install.eval S statements (n + 1) d u) = _ at hx
  split at hx
  · cases hx
  · rename_i t
    obtain ⟨one, back⟩ := length_ok hx
    rw [back] at hr
    exact .inl ⟨t, one, hr⟩
  · rename_i t
    exact .inr ⟨t, all_cons remaining_some hx hr⟩

/-! ## The successor is opened -/

theorem must_next {fs : List Stm} {r : Nat} {t : Test} {b : Stm} {k : List Stm} {x z : GuestMem}
    (h : (Stm.all (must r t :: b :: k)).eval S fs (n + 1) d x = .ok z) :
    t.val x = some true ∧ (Stm.all (b :: k)).eval S fs (n + 1) d x = .ok z := by
  obtain ⟨y, h1, h2⟩ := all_ok h
  obtain ⟨held, back⟩ := must_ok h1
  rw [back] at h2
  exact ⟨held, h2⟩



theorem slice_words {w : GuestMem} (P : Points u dataAt (.ofNat D)) (F : Flat u) (f : Found u w)
    (j : Nat) (x : E × E) (y : UInt64 × UInt64)
    (hx : slicesRot[j]? = some x) (hy : (sliceWords D)[j]? = some y) :
    x.1.val w = some y.1 ∧ x.2.val w = some y.2 := by
  have addr : ∀ o, (ixd + lit o).val w = some (.ofNat (D + o)) := by
    intro o
    show ((at_ dataAt).val w).bind (fun a => some (a + .ofNat o)) = _
    rw [sees_val f F P.sees, P.val, Option.bind_some, ofNat_add]
  match j, hx, hy with
  | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
  | 1, hx, hy => cases hx; cases hy; exact ⟨addr 1, rfl⟩
  | 2, hx, hy => cases hx; cases hy; exact ⟨addr 33, rfl⟩
  | j + 3, hx, _ => simp [slicesRot] at hx

/-- The checks of the installing branch, of the memory it began with. -/
theorem installed (T : Tidy S) (H : Hashes S K) (B : Began u u 7 A L D l)
    (e : install.eval S statements (n + 1) d u = .ok m) :
    Some32 u (A 2) (aData + 312) ∧
    (l = settleRotIxLen ∨ l = settleRotIxLen + vkPathLen) ∧
    (∃ x, wd u (A 1 + (aData + v3Epoch)) = some x ∧ x ≠ 0xffffffffffffffff) ∧
    Some32 u D 1 ∧
    ∀ j, j < 4 → wd u (A 2 + (aData + 232 + 8 * j)) = some (K (rotationBytes u D) j) := by
  have F := B.flat
  have v := B.walked.acct_points (i := 1) (by decide)
  have p := B.walked.acct_points (i := 2) (by decide)
  have dp := B.walked.data_points
  have lo := B.walked.low
  have hi := B.walked.high
  unfold install at e
  obtain ⟨seated, e⟩ := must_next e
  obtain ⟨_, lenCheck, e⟩ := all_ok e
  obtain ⟨len, back⟩ := length_ok lenCheck
  rw [back] at e
  obtain ⟨below, e⟩ := must_next e
  obtain ⟨m₃, e₃, e⟩ := all_ok e
  have nz := nonzero_held e₃
  rw [need_same e₃] at e
  obtain ⟨m₄, e₄, e⟩ := all_ok e
  obtain ⟨m₅, e₅, e⟩ := all_ok e
  obtain ⟨m₆, e₆, -⟩ := all_ok e
  -- The name, then the hash of it and the two halves.
  obtain ⟨x, hx, tag, k₁⟩ := put_word (p := nameAt 0) (by decide) F e₄
  cases hx
  have f₁ : Found u m₄ := ⟨_, by decide +kernel, k₁⟩
  have k₂ := foot_keeps T _ _ _ _ (show (hash (lit cDigest2) slicesRot).foot = some _ from rfl) _ _ k₁.flat e₅
  have f₂ := Found.trans f₁ (show Found m₄ m₅ from ⟨_, by decide +kernel, k₂⟩)
  obtain ⟨m₇, k₃, digest⟩ := hash_ok H k₁.flat (V := sliceWords D) rfl (by decide)
    (fun j x y hx hy w kw => slice_words dp F (Found.trans f₁ (slices_found kw)) j x y hx hy) e₅
  have tag' := (k₃.wd k₁.flat (p := nameAt 0) (by decide) (by decide)).trans tag
  have bytes : ((sliceWords D).flatMap fun x => bytesAt m₇ x.1 x.2.toNat) = rotationBytes u D := by
    have f₇ := Found.trans f₁ (slices_found k₃)
    have read : ∀ o, o < 32768 → bytesAt m₇ (.ofNat (D + o)) 32 = bytesAt u (.ofNat (D + o)) 32 := by
      intro o ho
      apply Found.bytes f₇
      rw [lit_toNat (by omega)]
      omega
    have domain : bytesAt m₇ (.ofNat (nameAt 0)) 8 = leB 8 (Kit.word "SSQROT01") := by
      rw [bytes_word, wAt_load k₃.flat tag']
    simp only [sliceWords, List.flatMap_cons, List.flatMap_nil, List.append_nil, UInt64.reduceToNat,
      domain, rotationBytes, List.append_assoc]
    rw [read 1 (by decide), read 33 (by decide)]
  refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · obtain ⟨x, y, hx, hy, ne⟩ := ne_held seated
    cases hy
    exact any32_some p (by decide) hx ne
  · exact len.imp (fun h => len_is B.walked h (by decide)) (fun h => len_is B.walked h (by decide))
  · obtain ⟨x, y, hx, hy, ne⟩ := ne_held below
    cases hy
    rw [vf, w8, acct, v.ld, ofNat_off _ (by decide)] at hx
    exact ⟨x, hx, ne⟩
  · obtain ⟨w, o, x, hp, hx, ne⟩ := nz
    obtain ⟨j, hj, he⟩ : ∃ j, j < 4 ∧ (w, o) = (MemWidth.b8, 8 * j) := by
      rw [show pieces 32 = (List.range 4).map (fun j => (MemWidth.b8, 8 * j)) from rfl] at hp
      obtain ⟨j, hj, he⟩ := List.mem_map.1 hp
      exact ⟨j, List.mem_range.1 hj, he.symm⟩
    cases he
    rw [ixd, dp.ld, ofNat_off _ (by omega)] at hx
    exact ⟨j, hj, x, hx, ne⟩
  · obtain ⟨y, dy, ry⟩ := (same_words e₆).2 j hj
    change m₅.load .b8 (.ofNat cDigest2 + off (.ofNat (0 + 8 * j))) = some y at dy
    rw [Nat.zero_add, off_nat (by omega), digest j hj, bytes] at dy
    have off' : aData + 232 + 8 * j < 32768 := by simp only [aData]; omega
    rw [w8, acct, sees_val f₂ F (p.sees_ld .b8 off'), p.ld, ofNat_off _ off'] at ry
    exact ry.trans dy.symm

/-! ## What the vault has after the run -/

theorem path_of {s : Stm} (inl : s.inl (fun f => f == fCreate) statements 0 = some s)
    (h : s.eval S statements (n + 1) d u = .ok m) : ∃ ss ∈ paths s, Runs S Vault.statements ss u m := by
  have sh : Shares (fun f => f == fCreate) statements Vault.statements := by
    intro f hf b hb
    have h : f = fCreate := beq_iff_eq.mp hf
    subst f
    have e : b = createF := Option.some.inj (hb.symm.trans rfl)
    subst b
    exact ⟨rfl, by decide +kernel⟩
  exact path_taken (inl_ok sh (n + 1) 0 s inl (Nat.le_refl d) h)

end

/-- What the run on symbols says of a word of the vault. -/
def vaultWord (who : Nat → Nat) (s : Sym) (o : Nat) : Option V := Sym.look .b8 (who 1 + 1) o s.cells

/-- Committee, key and epoch are as the handler found them. -/
def held (who : Nat → Nat) (s : Sym) : Bool :=
  ((List.range 4).all fun j =>
    decide (vaultWord who s (aData + v3CommitteeRoot + 8 * j) = some (.old .b8 (who 1 + 1) (aData + v3CommitteeRoot + 8 * j))) &&
    decide (vaultWord who s (aData + v3EpochEncKey + 8 * j) = some (.old .b8 (who 1 + 1) (aData + v3EpochEncKey + 8 * j)))) &&
  decide (vaultWord who s (aData + v3Epoch) = some (.old .b8 (who 1 + 1) (aData + v3Epoch)))

/-- Committee and key are the instruction's, and the epoch is one more. -/
def moved (who : Nat → Nat) (s : Sym) : Bool :=
  ((List.range 4).all fun j =>
    decide (vaultWord who s (aData + v3CommitteeRoot + 8 * j) = some (.old .b8 rData (1 + 8 * j))) &&
    decide (vaultWord who s (aData + v3EpochEncKey + 8 * j) = some (.old .b8 rData (33 + 8 * j)))) &&
  decide (vaultWord who s (aData + v3Epoch) = some (.bin .add (.old .b8 (who 1 + 1) (aData + v3Epoch)) (.lit 1)))

/-- Each state that a run of `s` comes to is as `ok` says, but for those that cannot be. -/
def walks (s : Stm) (ok : (Nat → Nat) → Sym → Bool) (who : Nat → Nat) : Bool :=
  decide (who 1 = who 2) || (paths s).all fun ss =>
    match sweep (regionsOf accountsUsed who) [] 400 ⟨⟨begins accountsUsed who, [], ss⟩, []⟩ with
    | some outs => outs.all fun o => absurd_ o.at_.sym || ok who o.at_.sym
    | none => false

theorem remaining_inl : (Stm.all remaining).inl (fun f => f == fCreate) statements 0 = some (Stm.all remaining) := by
  decide +kernel

theorem install_inl : (Stm.all (install :: remaining)).inl (fun f => f == fCreate) statements 0 =
    some (Stm.all (install :: remaining)) := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem held_everywhere : (shapes accountsUsed.length).all
    (fun w => walks (Stm.all remaining) held (whoAt accountsUsed w)) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem moved_everywhere : (shapes accountsUsed.length).all
    (fun w => walks (Stm.all (install :: remaining)) moved (whoAt accountsUsed w)) = true := by decide +kernel

section
variable {S : Runtime} {u m : GuestMem} {A L : Nat → Nat} {n d D l : Nat}

theorem ran {s : Stm} {ok : (Nat → Nat) → Sym → Bool}
    (inl : s.inl (fun f => f == fCreate) statements 0 = some s)
    (all : (shapes accountsUsed.length).all (fun w => walks s ok (whoAt accountsUsed w)) = true)
    (T : Tidy' S) (Y : SystemDoes S) (B : Began u u 7 A L D l) (ne : A 1 ≠ A 2)
    (r : s.eval S statements (n + 1) d u = .ok m) :
    ∃ who σ ε, SameOf accountsUsed A who ∧ ε.base = baseOf A D l ∧ ε.g0 = u ∧
      Holds ε (regionsOf accountsUsed who) σ m ∧ ok who σ = true := by
  obtain ⟨w, hw, q⟩ := shapedOf A (K := accountsUsed) (by decide)
  obtain ⟨ss, hs, rs⟩ := path_of inl r
  have all := List.all_eq_true.mp all w hw
  rw [walks, Bool.or_eq_true, decide_eq_true_eq] at all
  rcases all with eqn | all
  · have a := (q.first 1 (by decide)).2.2
    rw [eqn] at a
    exact absurd (a.trans (q.first 2 (by decide)).2.2.symm) ne
  have ev := List.all_eq_true.mp all ss hs
  split at ev
  · rename_i outs h
    have lt : ∀ i ∈ accountsUsed, i < 7 := by decide
    obtain ⟨o, ho, ε, eb, -, e0, H, -, -⟩ := sweepOf_ran T Y B lt q h rs
    have k := List.all_eq_true.mp ev o ho
    rw [not_absurd H, Bool.false_or] at k
    exact ⟨_, _, ε, q, eb, e0, H, k⟩
  · cases ev

variable {who : Nat → Nat} {ε : Env} {σ : Sym} {o : Nat} {x : UInt64}

theorem vault_word {v : V} (q : SameOf accountsUsed A who) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = u)
    (H : Holds ε (regionsOf accountsUsed who) σ m) (ho : o + 8 ≤ aData + growth)
    (seen : vaultWord who σ o = some v) (there : wd u (A 1 + o) = some x) :
    wd m (A 1 + o) = some (v.val ε) := by
  obtain ⟨bv, hv, lv⟩ := region_eq q eb (i := 1) (by decide)
  have fits : o + size .b8 ≤ room (who 1 + 1) := by
    unfold room
    rw [if_neg (by omega), if_pos (by omega)]
    exact ho
  have write := H.field hv fits seen (y := x) (by rw [Env.at_, bv, e0]; exact there)
  rw [Env.at_, bv] at write
  exact write

theorem same_word (q : SameOf accountsUsed A who) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = u)
    (H : Holds ε (regionsOf accountsUsed who) σ m) (ho : o + 8 ≤ aData + growth)
    (seen : vaultWord who σ o = some (.old .b8 (who 1 + 1) o)) (there : wd u (A 1 + o) = some x) :
    wd m (A 1 + o) = some x := by
  obtain ⟨bv, -, -⟩ := region_eq q eb (i := 1) (by decide)
  rw [vault_word q eb e0 H ho seen there]
  show some ((ε.g0.load .b8 (ε.at_ (who 1 + 1) o)).getD 0) = some x
  rw [Env.at_, bv, e0]
  unfold wd at there
  simp only [there, Option.getD_some]

theorem ix_word {k : Nat} {y : UInt64} (q : SameOf accountsUsed A who) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = u)
    (H : Holds ε (regionsOf accountsUsed who) σ m) (ho : o + 8 ≤ aData + growth)
    (seen : vaultWord who σ o = some (.old .b8 rData k)) (there : wd u (A 1 + o) = some x)
    (src : wd u (D + k) = some y) : wd m (A 1 + o) = some y := by
  have bd : ε.base rData = D := by
    rw [eb]
    show (if rData = 0 then heap else if rData = rData then D else if rData = rProg then D + l else A (rData - 1)) = D
    rw [if_neg (by decide), if_pos rfl]
  rw [vault_word q eb e0 H ho seen there]
  show some ((ε.g0.load .b8 (ε.at_ rData k)).getD 0) = some y
  rw [Env.at_, bd, e0]
  unfold wd at src
  simp only [src, Option.getD_some]

theorem next_word (q : SameOf accountsUsed A who) (eb : ε.base = baseOf A D l) (e0 : ε.g0 = u)
    (H : Holds ε (regionsOf accountsUsed who) σ m) (ho : o + 8 ≤ aData + growth)
    (seen : vaultWord who σ o = some (.bin .add (.old .b8 (who 1 + 1) o) (.lit 1)))
    (there : wd u (A 1 + o) = some x) : wd m (A 1 + o) = some (x + 1) := by
  obtain ⟨bv, -, -⟩ := region_eq q eb (i := 1) (by decide)
  rw [vault_word q eb e0 H ho seen there]
  show some ((ε.g0.load .b8 (ε.at_ (who 1 + 1) o)).getD 0 + 1) = some (x + 1)
  rw [Env.at_, bv, e0]
  unfold wd at there
  simp only [there, Option.getD_some]

end
end Handover

open Handover in
/-- **The committee path of a settlement.** The runtime hypotheses are the bounds on what its
functions write, the System program's contract and that `sol_keccak256` is `K`. Nothing is asked
of the accounts: they may coincide in any way. -/
theorem settled_committee {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g m : GuestMem}
    {A L : Nat → Nat} {n d c D l : Nat}
    (T : Tidy' S) (Y : SystemDoes S) (H : Hashes S K) (B : Began g0 g c A L D l)
    (r : settle.eval S statements (n + 1) d g = .ok m) :
    c = 7 ∧ Committee K g m A D l := by
  obtain ⟨u, h, r⟩ := splitAtChecks r
  have count := counted (r := 300) (N := 7) T.tidy checks_quiet B h (by decide) (by decide +kernel)
  subst c
  obtain ⟨vl, rl⟩ := lengths T.tidy B.flat B.walked h
  have ne : A 1 ≠ A 2 := by
    intro alias
    rw [alias] at vl
    rw [vl] at rl
    exact absurd rl (by decide)
  obtain ⟨Bu, -, k⟩ := kept T.tidy B.flat B.walked h
  have f := found_checks T.tidy B.flat h
  have vault := vault_reads T.tidy B h
  have ad : aData = 88 := rfl
  have lo := B.walked.low
  have hi := B.walked.high
  have ixw : ∀ o, o < 32768 → wd u (D + o) = wd g (D + o) := fun o ho =>
    f.load B.flat (.inl (by rw [lit_toNat (by omega)]; omega))
  refine ⟨rfl, gate_held T.tidy B h, ?_⟩
  have p := Bu.walked.acct_points (i := 2) (by decide)
  have vw : ∀ o, o + 8 ≤ aData + v3BatchSeq + 8 → ∃ x, wd g (A 1 + o) = some x ∧ wd u (A 1 + o) = some x := by
    intro o ho
    obtain ⟨x, hx⟩ := vault o ho
    exact ⟨x, hx, (k 1 (by decide) o (by simp only [aData, v3BatchSeq] at ho; omega)).trans hx⟩
  rcases branch r with ⟨t, one, r⟩ | ⟨t, r⟩
  · left
    obtain ⟨x, hx, h0⟩ := eq_held t
    cases h0
    have z := any32_zero p (by decide) hx
    obtain ⟨who, σ, ε, q, eb, e0, Hm, ok⟩ := ran remaining_inl held_everywhere T Y Bu ne r
    obtain ⟨words, epoch⟩ := Bool.and_eq_true_iff.mp ok
    have word := fun j (hj : j < 4) =>
      Bool.and_eq_true_iff.mp (List.all_eq_true.mp words j (List.mem_range.2 hj))
    refine ⟨fun j hj => ?_, one.imp (fun h => len_is Bu.walked h (by decide)) (fun h => len_is Bu.walked h (by decide)), fun j hj => ?_, fun j hj => ?_, ?_⟩
    · rw [← k 2 (by decide) _ (by omega)]
      exact z j hj
    · obtain ⟨x, hg, hu⟩ := vw (aData + v3CommitteeRoot + 8 * j) (by simp only [aData, v3CommitteeRoot, v3BatchSeq]; omega)
      exact ⟨x, hg, same_word q eb e0 Hm (by simp only [aData, v3CommitteeRoot, growth]; omega)
        (of_decide_eq_true (word j hj).1) hu⟩
    · obtain ⟨x, hg, hu⟩ := vw (aData + v3EpochEncKey + 8 * j) (by simp only [aData, v3EpochEncKey, v3BatchSeq]; omega)
      exact ⟨x, hg, same_word q eb e0 Hm (by simp only [aData, v3EpochEncKey, growth]; omega)
        (of_decide_eq_true (word j hj).2) hu⟩
    · obtain ⟨x, hg, hu⟩ := vw (aData + v3Epoch) (by decide)
      exact ⟨x, hg, same_word q eb e0 Hm (by decide) (of_decide_eq_true epoch) hu⟩
  · right
    obtain ⟨x, y, hx, hy, nz⟩ := SolanaLift.Vault.eq_false t
    cases hy
    obtain ⟨jn, hjn, xn, hxn, nzn⟩ := any32_some p (by decide) hx nz
    obtain ⟨u', ei, -⟩ := all_cut (a := install) (l := remaining) remaining_some r
    obtain ⟨⟨js, hjs, xs, hxs, nzs⟩, long, ⟨e, he, notMax⟩, ⟨ji, hji, xi, hxi, nzi⟩, opens⟩ := installed T.tidy H Bu ei
    obtain ⟨who, σ, ε, q, eb, e0, Hm, ok⟩ := ran install_inl moved_everywhere T Y Bu ne r
    obtain ⟨words, epoch⟩ := Bool.and_eq_true_iff.mp ok
    have word := fun j (hj : j < 4) =>
      Bool.and_eq_true_iff.mp (List.all_eq_true.mp words j (List.mem_range.2 hj))
    have ix := ix_reads T.tidy B h
    have l65 : 65 ≤ l := by unfold settleRotIxLen at long; omega
    have pre : rotationBytes u D = rotationBytes g D := by
      unfold rotationBytes
      rw [Found.bytes f (a := .ofNat (D + 1)) (n := 32) ⟨by rw [lit_toNat (by omega)]; omega, by rw [lit_toNat (by omega)]; omega⟩,
        Found.bytes f (a := .ofNat (D + 33)) (n := 32) ⟨by rw [lit_toNat (by omega)]; omega, by rw [lit_toNat (by omega)]; omega⟩]
    refine ⟨⟨jn, hjn, xn, ?_, nzn⟩, ⟨js, hjs, xs, ?_, nzs⟩, long, fun j hj => ?_, fun j hj => ?_, ⟨ji, hji, xi, ?_, nzi⟩, ?_, fun j hj => ?_⟩
    · rw [← k 2 (by decide) _ (by omega)]
      exact hxn
    · rw [← k 2 (by decide) _ (by omega)]
      exact hxs
    · obtain ⟨y, hy⟩ := ix (1 + 8 * j) (by omega)
      obtain ⟨x, -, hu⟩ := vw (aData + v3CommitteeRoot + 8 * j) (by simp only [aData, v3CommitteeRoot, v3BatchSeq]; omega)
      exact ⟨y, hy, ix_word q eb e0 Hm (by simp only [aData, v3CommitteeRoot, growth]; omega)
        (of_decide_eq_true (word j hj).1) hu ((ixw _ (by omega)).trans hy)⟩
    · obtain ⟨y, hy⟩ := ix (33 + 8 * j) (by omega)
      obtain ⟨x, -, hu⟩ := vw (aData + v3EpochEncKey + 8 * j) (by simp only [aData, v3EpochEncKey, v3BatchSeq]; omega)
      exact ⟨y, hy, ix_word q eb e0 Hm (by simp only [aData, v3EpochEncKey, growth]; omega)
        (of_decide_eq_true (word j hj).2) hu ((ixw _ (by omega)).trans hy)⟩
    · rw [← ixw _ (by omega)]
      exact hxi
    · refine ⟨e, ?_, notMax, next_word q eb e0 Hm (by decide) (of_decide_eq_true epoch) he⟩
      rw [← k 1 (by decide) _ (by decide)]
      exact he
    · rw [← pre, ← k 2 (by decide) _ (by omega)]
      exact opens j hj

/-- **A settlement that the deployed program accepts.** Of a successful run of the assembled
image whose instruction begins with 3: the handler began with seven accounts at `A` and the
instruction at `D`, as the runtime wrote them, and the memory the program ends with is as
`Committee` says. -/
theorem accepted_committee {out : Assembled} {h : SyscallHandler}
    {S : Runtime} {K : List UInt8 → Nat → UInt64} {vm v : VmState} {k : Nat}
    (b : build = .ok out) (hs : Answers h S) (V : Entry vm) (F : Flat vm.mem)
    (T : Tidy' S) (Y : SystemDoes S) (H : Hashes S K)
    (run : Accepts out.prog h k vm v) :
    ∃ g c A L D l, Began vm.mem g c A L D l ∧ Walks S vm.mem g ∧
      (vm.mem.load .b1 (.ofNat D) = some 3 → c = 7 ∧ Committee K g v.mem A D l) := by
  obtain ⟨g, c, A, L, D, l, op, m, B, w, t, act, finish⟩ :=
    main_dispatched F (clean_accepted b hs V run)
  refine ⟨g, c, A, L, D, l, B, w, fun code => ?_⟩
  have tag : UInt64.ofNat op = 3 :=
    Option.some.inj (t.symm.trans ((input_tag F B w).symm.trans code))
  cases act with
  | settle r =>
    obtain ⟨-, roots⟩ := settled_roots T Y B r
    rw [finish (roots.tag.trans t)]
    exact settled_committee T Y H B r
  | _ => exact absurd tag (by decide)

/-! ## What follows -/

/-- A receipt that names a committee names the vault's. -/
theorem Committee.named {K : List UInt8 → Nat → UInt64} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (h : Committee K g m A D l) (some_ : ¬ Zero32 g (A 2) (aData + 312)) :
    Same32 g (A 2) (aData + 312) g (A 1) (aData + v3CommitteeRoot) :=
  h.authorized.resolve_left some_

/-- A receipt that carries a successor installs it. -/
theorem Committee.rotates {K : List UInt8 → Nat → UInt64} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (h : Committee K g m A D l) (some_ : ¬ Zero32 g (A 2) (aData + 232)) : Rotates K g m A D l :=
  h.handover.resolve_left fun s => some_ s.silent

/-- **A rotation is the vault's committee's.** A settlement that installs a successor names the committee
the vault holds: after the force window anybody may settle, and nobody may hand the vault over. -/
theorem Committee.handed_by {K : List UInt8 → Nat → UInt64} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (h : Committee K g m A D l) (some_ : ¬ Zero32 g (A 2) (aData + 232)) :
    Same32 g (A 2) (aData + 312) g (A 1) (aData + v3CommitteeRoot) :=
  h.named fun z => z.not_some (h.rotates some_).seated

/-- A settlement that names no committee leaves the vault's committee, key and epoch as they were. -/
theorem Committee.forced_stays {K : List UInt8 → Nat → UInt64} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (h : Committee K g m A D l) (forced : Zero32 g (A 2) (aData + 312)) : Stays g m A l :=
  h.handover.resolve_right fun r => forced.not_some r.seated

/-- The epoch after a rotation is the next one, as a number: it did not wrap. -/
theorem Rotates.advances {K : List UInt8 → Nat → UInt64} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (h : Rotates K g m A D l) :
    ∃ e e', wd g (A 1 + (aData + v3Epoch)) = some e ∧ wd m (A 1 + (aData + v3Epoch)) = some e' ∧
      e'.toNat = e.toNat + 1 := by
  obtain ⟨e, he, below, hm⟩ := h.epoch
  refine ⟨e, e + 1, he, hm, ?_⟩
  have bound : e.toNat < 18446744073709551616 := e.toNat_lt
  have notMax : e.toNat ≠ 18446744073709551615 := fun h => below (UInt64.toNat_inj.mp h)
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

/-- **After a rotation a stale committee is refused.** A later settlement of the vault as the
rotation left it, whose receipt names a committee, names the installed successor: the bytes of
the instruction that rotated. The outgoing committee's root no longer settles. -/
theorem Rotates.then_named {K : List UInt8 → Nat → UInt64} {g m g' m' : GuestMem}
    {A A' : Nat → Nat} {D l D' l' : Nat}
    (first : Rotates K g m A D l) (second : Committee K g' m' A' D' l')
    (carry : Same32 m (A 1) (aData + v3CommitteeRoot) g' (A' 1) (aData + v3CommitteeRoot))
    (some_ : ¬ Zero32 g' (A' 2) (aData + 312)) :
    Same32 g' (A' 2) (aData + 312) g D 1 := by
  intro j hj
  obtain ⟨x, r, v⟩ := second.named some_ j hj
  obtain ⟨y, mv, gv⟩ := carry j hj
  obtain ⟨z, ix, mv'⟩ := first.committee j hj
  have xy : x = y := Option.some.inj (v.symm.trans gv)
  have yz : y = z := Option.some.inj (mv.symm.trans mv')
  exact ⟨x, r, by rw [xy, yz]; exact ix⟩

open PanZk.Zkvm.QAxAnchorQuorum PanZk.Zkvm.Samasika.Finality in
/-- **A vault of a QAx roster.** Let the vault's committee be the commitment of the roster `T`
with the epoch keys `key`, as the runtime's Keccak gives it. A settlement whose receipt carries a
successor names that commitment, with no signature in the transaction; the 65 bytes of the
instruction open the successor, the vault holds both halves after the run and its epoch is the next. -/
theorem qax_clean_settle_atomic_rotation_sound {ι : Type} {T : Table ι} {key : ι → List UInt8}
    {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g m : GuestMem}
    {A L : Nat → Nat} {n d c D l : Nat}
    (T' : Tidy' S) (Y : SystemDoes S) (H : Hashes S K) (B : Began g0 g c A L D l)
    (r : settle.eval S statements (n + 1) d g = .ok m)
    (pinned : ∀ j, j < 4 → wd g (A 1 + (aData + v3CommitteeRoot + 8 * j)) = some (K (qaxRosterBytes T key) j))
    (next : ¬ Zero32 g (A 2) (aData + 232)) :
    (∀ j, j < 4 → wd g (A 2 + (aData + 312 + 8 * j)) = some (K (qaxRosterBytes T key) j)) ∧
    Rotates K g m A D l ∧
    ∃ e e', wd g (A 1 + (aData + v3Epoch)) = some e ∧ wd m (A 1 + (aData + v3Epoch)) = some e' ∧
      e'.toNat = e.toNat + 1 := by
  obtain ⟨-, C⟩ := settled_committee T' Y H B r
  refine ⟨fun j hj => ?_, C.rotates next, (C.rotates next).advances⟩
  obtain ⟨x, hr, hv⟩ := C.handed_by next j hj
  rw [hr, ← pinned j hj, hv]

#assert_std_axioms settled_committee accepted_committee Committee.named Committee.rotates Committee.handed_by Committee.forced_stays
  Rotates.advances Rotates.then_named
  qax_clean_settle_atomic_rotation_sound
end SolanaLift.Vault.Clean

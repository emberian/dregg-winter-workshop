import RvLift.Arx.Port

/-!
# Twist's trace as the memory port's accesses

Twist's memory (`Dsig.Piop.Twist.Shared`) is `2^κ` words at the indices `0 … 2^κ - 1`; the port's
keys are addresses. A `KeyMap` places the index `k` at the address `c ⊕ ⊕_t k_t v_t`, `k_t` the bits
of `k`: one aligned range of cells is the vectors `8 · 2^t`, and one more vector is the difference of
two ranges (the data segment and the stack). Every bit of an address is an affine function of the
index's bits over `GF(2)`, so that a key word is the address of the index Twist holds is one linear
claim on the key's bits.

`portValid_of_reads`: when each access of a trace reads its index's state from the image's cells
(`MemTwist.Reads`, what `Dsig.Piop.Twist.Shared.twist_shared_reads_field` gives of an accepted proof),
the accesses at those addresses meet the port's contract `PortValid`; the trace may go on after the
accesses (the cycles that fill it to a power of two). The receiver checks the map (`KeyMap.ok`): each
vector has a bit no other vector has, so the map is injective, and every address is a key the port
holds.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Piop.MemTwist

set_option autoImplicit false

/-- Where the indices of a memory lie: index `k` at `base ⊕ ⊕_t k_t dirs[t]`. -/
structure KeyMap where
  base : Word
  dirs : List Word
  deriving Repr, DecidableEq

/-- The XOR of the vectors at the set bits of `k`, the first at bit `0`. -/
def xorDirs : List Word → Nat → Word
  | [], _ => 0
  | v :: vs, k => (if k % 2 = 1 then v else 0) ^^^ xorDirs vs (k / 2)

def KeyMap.addr (m : KeyMap) (k : Nat) : Word := m.base ^^^ xorDirs m.dirs k

/-- Bit `ps[t]` is in the `t`-th vector and in no other. -/
def pivots : List Word → List Nat → Bool
  | [], [] => true
  | v :: vs, p :: ps => v.getLsbD p && vs.all (fun x => !x.getLsbD p) && ps.all (fun q => !v.getLsbD q) && pivots vs ps
  | _, _ => false

/-- The receiver's check of a map with the pivot bits `ps`: injective, and every address a key the
port holds. -/
def KeyMap.ok (e : Elf) (m : KeyMap) (ps : List Nat) : Bool :=
  pivots m.dirs ps && (List.range (2 ^ m.dirs.length)).all fun k => e.portKey (m.addr k)

theorem xorDirs_clear {p : Nat} : ∀ (vs : List Word) (k : Nat), (∀ x ∈ vs, x.getLsbD p = false) →
    (xorDirs vs k).getLsbD p = false
  | [], _, _ => by simp [xorDirs]
  | v :: vs, k, h => by
    have h1 := h v (List.mem_cons_self ..)
    have h2 := xorDirs_clear vs (k / 2) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [xorDirs, BitVec.getLsbD_xor, h2]
    split <;> simp [h1]

theorem xorDirs_inj : ∀ (vs : List Word) (ps : List Nat), pivots vs ps = true → ∀ a b : Nat,
    a < 2 ^ vs.length → b < 2 ^ vs.length → xorDirs vs a = xorDirs vs b → a = b
  | [], _, _, a, b, ha, hb, _ => by simp at ha hb; omega
  | v :: vs, [], h, _, _, _, _, _ => by simp [pivots] at h
  | v :: vs, p :: ps, h, a, b, ha, hb, he => by
    simp only [pivots, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    simp only [List.length_cons, Nat.pow_succ] at ha hb
    have hp := congrArg (·.getLsbD p) he
    simp only [xorDirs, BitVec.getLsbD_xor, xorDirs_clear vs _ h2, Bool.xor_false] at hp
    have hbit : a % 2 = b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with x | x <;> rcases Nat.mod_two_eq_zero_or_one b with y | y <;>
        simp_all
    have hrest : xorDirs vs (a / 2) = xorDirs vs (b / 2) := by
      simp only [xorDirs, hbit] at he
      have := congrArg ((if b % 2 = 1 then v else 0) ^^^ ·) he
      simpa [← BitVec.xor_assoc] using this
    have := xorDirs_inj vs ps h4 (a / 2) (b / 2) (by omega) (by omega) hrest
    omega

theorem KeyMap.addr_inj {m : KeyMap} {ps : List Nat} (h : pivots m.dirs ps = true) {a b : Nat}
    (ha : a < 2 ^ m.dirs.length) (hb : b < 2 ^ m.dirs.length) (he : m.addr a = m.addr b) : a = b := by
  refine xorDirs_inj m.dirs ps h a b ha hb ?_
  have := congrArg (m.base ^^^ ·) he
  simpa [KeyMap.addr, ← BitVec.xor_assoc] using this

/-- An access at an index as the port's access at the index's address. -/
def KeyMap.pw (m : KeyMap) (o : TOp Nat 64) : PW := ⟨m.addr o.key, o.rd, o.wr⟩

/-- The memory at an index's address is the index's memory. -/
theorem val_addr {m : KeyMap} {ps : List Nat} (hp : pivots m.dirs ps = true) (f : Word → Word) {k : Nat}
    (hk : k < 2 ^ m.dirs.length) : ∀ (ops : List (TOp Nat 64)), (∀ o ∈ ops, o.key < 2 ^ m.dirs.length) →
      ∀ x : Word, ops.foldl (fun v o => if o.key = k then v ^^^ o.inc else v) x =
        ((ops.map m.pw).map PW.top).foldl (fun v o => if o.key = m.addr k then v ^^^ o.inc else v) x
  | [], _, _ => rfl
  | o :: t, h, x => by
    have ho := h o (List.mem_cons_self ..)
    have e1 : (m.addr o.key = m.addr k) = (o.key = k) :=
      propext ⟨fun h => m.addr_inj hp ho hk h, fun h => by rw [h]⟩
    simp only [List.map_cons, List.foldl_cons, KeyMap.pw, PW.top, TOp.inc, e1]
    exact val_addr hp f hk t (fun o' h' => h o' (List.mem_cons_of_mem _ h')) _

/-- Reads by index are reads by address. -/
theorem reads_addr {m : KeyMap} {ps : List Nat} (hp : pivots m.dirs ps = true) (f : Word → Word) :
    ∀ (rest pre : List (TOp Nat 64)), (∀ o ∈ pre ++ rest, o.key < 2 ^ m.dirs.length) →
      Reads (fun k => f (m.addr k)) pre rest →
      Reads f ((pre.map m.pw).map PW.top) ((rest.map m.pw).map PW.top)
  | [], _, _, _ => trivial
  | o :: t, pre, h, hr => by
    obtain ⟨h1, h2⟩ := hr
    have ho : o.key < 2 ^ m.dirs.length := h o (by simp)
    refine ⟨?_, ?_⟩
    · show o.rd = _
      rw [h1]
      exact val_addr hp f ho pre (fun o' h' => h o' (List.mem_append_left _ h')) _
    · have := reads_addr hp f t (pre ++ [o]) (by simpa using h) h2
      simpa using this

theorem reads_append {K : Type} [DecidableEq K] {w : Nat} (f : K → BitVec w) :
    ∀ (a b pre : List (TOp K w)), Reads f pre (a ++ b) → Reads f pre a
  | [], _, _, _ => trivial
  | _ :: a, b, _, h => ⟨h.1, reads_append f a b _ h.2⟩

/-- **An accepted Twist trace meets the port's contract.** If every access of `tr` reads its index's
state from the image's cells (`hr`) at an index the map has (`hk`), the map is checked (`hm`), and
`ops` are the first accesses of `tr` at their addresses (`ht`; `pad` fills the trace), then `ops` are
`PortValid`. Who discharges the hypotheses: `hr` and `hk` are `twist_shared_reads_field`; `hm` the
receiver runs; `ht` is the claim that ties the trace's columns to the access words. -/
theorem portValid_of_reads {e : Elf} {m : KeyMap} {ps : List Nat} (hm : m.ok e ps = true)
    {tr pad : List (TOp Nat 64)} {ops : List PW} (hr : Reads (fun k => e.cell (m.addr k)) [] (tr ++ pad))
    (hk : ∀ o ∈ tr ++ pad, o.key < 2 ^ m.dirs.length) (ht : ops = tr.map m.pw) : PortValid e ops := by
  simp only [KeyMap.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hm
  obtain ⟨hp, hok⟩ := hm
  subst ht
  have hk' : ∀ o ∈ tr, o.key < 2 ^ m.dirs.length := fun o ho => hk o (List.mem_append_left _ ho)
  refine ⟨(List.range (2 ^ m.dirs.length)).map m.addr, _, ?_, valid_of_reads e.cell _ _ 0
    (reads_addr hp e.cell tr [] (by simpa using hk') (reads_append _ tr pad [] hr)) ?_⟩
  · intro k h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact hok i (List.mem_range.1 hi)
  · intro o ho
    simp only [List.map_map, List.mem_map] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    exact List.mem_map.2 ⟨x.key, List.mem_range.2 (hk' x hx), rfl⟩

#assert_std_axioms xorDirs_inj KeyMap.addr_inj reads_addr reads_append portValid_of_reads

end RvLift.Arx

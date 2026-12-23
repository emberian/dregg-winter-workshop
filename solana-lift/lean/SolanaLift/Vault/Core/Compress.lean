-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Slots
import PanZk.Zkvm.SemVmHiddenSponge

/-!
# The ledger's compression, as sBPF

`PanZk.Zkvm.SolanaSquared`'s digests, of its accounts, its deposits and its exits, are all made with one function of two blocks of four words,
`turbo`: Keccak-p[1600] at 12 rounds on the two blocks, the domain byte and the last bit of the rate. `compressF` is that function as a program
on a block of 60 words at `r9`: the first eight hold the two blocks, and the first four then hold the digest (`compress_eval`).

The words of the block: the state, 0 to 24; the columns' parities, 25 to 29; what theta adds, 30 to 34; the state before chi, 35 to 59.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.HiddenSponge
open Dsig.Compiler.SlabKeccak (keccakRoundBV keccakRoundBV_congr rhoPiLimb thetaLimb colParity rhoOff)
open Dsig.Emit.MlDsa (piSrc)

set_option autoImplicit false

def x2 (a b : SEx) : SEx := .bin .xor a b

/-- To the left by `k` places, round. -/
def rot (e : SEx) (k : Nat) : SEx := if k = 0 then e else .bin .or (.imm .lsh e (.ofNat k)) (.imm .rsh e (.ofNat (64 - k)))

def parities : List Asg := (List.range 5).map fun x => (25 + x, x2 (x2 (x2 (x2 (.slot x) (.slot (x + 5))) (.slot (x + 10))) (.slot (x + 15))) (.slot (x + 20)))
def thetas : List Asg := (List.range 5).map fun x => (30 + x, x2 (.slot (25 + (x + 4) % 5)) (rot (.slot (25 + (x + 1) % 5)) 1))
def moved : List Asg := (List.range 25).map fun i => (35 + i, rot (x2 (.slot (piSrc i)) (.slot (30 + piSrc i % 5))) (rhoOff (piSrc i)))
def chis : List Asg := (List.range 25).map fun i =>
  let e := x2 (.slot (35 + i)) (.bin .and (.imm .xor (.slot (35 + ((i + 1) % 5 + 5 * (i / 5)))) (-1)) (.slot (35 + ((i + 2) % 5 + 5 * (i / 5)))))
  (i, if i = 0 then x2 e .r7 else e)

/-- One round, whose constant is in `r7`. -/
def roundF : Act := .all ((parities ++ thetas ++ moved ++ chis).map Asg.act)

theorem rot_val (c : UInt64) (f : Nat → UInt64) (e : SEx) {k : Nat} (hk : k < 64) :
    ((rot e k).val c f).toBitVec = (e.val c f).toBitVec.rotateLeft k := by
  unfold rot
  by_cases h : k = 0
  · subst h; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · rw [ite_eq_right h]
    have sx : ∀ k : Fin 64, (sext32To64 (.ofNat k.val) &&& 63) = UInt64.ofNat k.val := by decide +kernel
    have s1 := sx ⟨k, hk⟩
    have s2 := sx ⟨64 - k, by omega⟩
    simp only [SEx.val, Bin.val, Imm.val] at s1 s2 ⊢
    rw [s1, s2]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have n1 : (UInt64.ofNat k).toBitVec.toNat = k := by show (UInt64.ofNat k).toNat = k; rw [UInt64.toNat_ofNat']; omega
    have n2 : (UInt64.ofNat (64 - k)).toBitVec.toNat = 64 - k := by show (UInt64.ofNat (64 - k)).toNat = _; rw [UInt64.toNat_ofNat']; omega
    rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, BitVec.toNat_umod, n1, n2, show (64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show 64 - k < 64 by omega), BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hk]
    by_cases hi' : i < k
    · rw [ite_eq_left hi']; simp [hi']
    · rw [ite_eq_right hi', BitVec.getLsbD_of_ge _ (64 - k + i) (by omega)]; simp [hi, hi']

/-- The state of 25 words. -/
def bv (f : Nat → UInt64) (i : Nat) : BitVec 64 := (f i).toBitVec

theorem mem_range_map {α : Type} (g : Nat → α) {n i : Nat} (h : i < n) : g i ∈ (List.range n).map g :=
  List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩

theorem rho_lt : ∀ i : Fin 25, rhoOff (piSrc i.val) < 64 := by decide +kernel
theorem pi_lt : ∀ i : Fin 25, piSrc i.val < 25 := by decide +kernel

/-- The assignments of a round are the round. -/
theorem round_is (c : UInt64) (f : Nat → UInt64) (i : Nat) (hi : i < 25) :
    ((parities ++ thetas ++ moved ++ chis).foldl (upd c) f i).toBitVec = keccakRoundBV c.toBitVec (bv f) i := by
  simp only [List.foldl_append]
  obtain ⟨p1, p2⟩ := stage c (fun j => decide (25 ≤ j ∧ j < 30)) parities f (by decide +kernel) (by decide +kernel)
  generalize parities.foldl (upd c) f = f1 at *
  obtain ⟨t1, t2⟩ := stage c (fun j => decide (30 ≤ j ∧ j < 35)) thetas f1 (by decide +kernel) (by decide +kernel)
  generalize thetas.foldl (upd c) f1 = f2 at *
  obtain ⟨m1, m2⟩ := stage c (fun j => decide (35 ≤ j ∧ j < 60)) moved f2 (by decide +kernel) (by decide +kernel)
  generalize moved.foldl (upd c) f2 = f3 at *
  obtain ⟨c1, -⟩ := stage c (fun j => decide (j < 25)) chis f3 (by decide +kernel) (by decide +kernel)
  generalize chis.foldl (upd c) f3 = f4 at *
  have low1 : ∀ j, j < 25 → f1 j = f j := fun j h => p2 j (by simp; omega)
  have low2 : ∀ j, j < 25 → f2 j = f j := fun j h => (t2 j (by simp; omega)).trans (low1 j h)
  have par : ∀ x, x < 5 → (f1 (25 + x)).toBitVec = colParity (bv f) x := fun x h => by
    rw [p1 _ (mem_range_map _ h)]; rfl
  have th : ∀ x, x < 5 → (f2 (30 + x)).toBitVec = colParity (bv f) ((x + 4) % 5) ^^^ (colParity (bv f) ((x + 1) % 5)).rotateLeft 1 := fun x h => by
    rw [t1 _ (mem_range_map _ h)]
    show ((SEx.slot _).val c f1 ^^^ (rot _ 1).val c f1).toBitVec = _
    rw [UInt64.toBitVec_xor, rot_val _ _ _ (by decide)]
    show (f1 _).toBitVec ^^^ (f1 _).toBitVec.rotateLeft 1 = _
    rw [par _ (Nat.mod_lt _ (by decide)), par _ (Nat.mod_lt _ (by decide))]
  have mv : ∀ i, i < 25 → (f3 (35 + i)).toBitVec = rhoPiLimb (bv f) i := fun i h => by
    have hp := pi_lt ⟨i, h⟩
    rw [m1 _ (mem_range_map _ h)]
    show ((rot _ _).val c f2).toBitVec = _
    rw [rot_val _ _ _ (rho_lt ⟨i, h⟩)]
    show (f2 (piSrc i) ^^^ f2 (30 + piSrc i % 5)).toBitVec.rotateLeft _ = (thetaLimb (bv f) (piSrc i)).rotateLeft _
    rw [UInt64.toBitVec_xor, th _ (Nat.mod_lt _ (by decide)), low2 _ hp]
    rfl
  rw [c1 _ (mem_range_map _ hi)]
  have a1 := mv i hi
  have a2 := mv ((i + 1) % 5 + 5 * (i / 5)) (by omega)
  have a3 := mv ((i + 2) % 5 + 5 * (i / 5)) (by omega)
  have ones : ∀ x : UInt64, (x ^^^ sext32To64 (-1)).toBitVec = ~~~ x.toBitVec := fun x => by
    rw [UInt64.toBitVec_xor, show (sext32To64 (-1)).toBitVec = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]
  have core : ((x2 (.slot (35 + i)) (.bin .and (.imm .xor (.slot (35 + ((i + 1) % 5 + 5 * (i / 5)))) (-1)) (.slot (35 + ((i + 2) % 5 + 5 * (i / 5)))))).val c f3).toBitVec =
      rhoPiLimb (bv f) i ^^^ (~~~ rhoPiLimb (bv f) ((i + 1) % 5 + 5 * (i / 5)) &&& rhoPiLimb (bv f) ((i + 2) % 5 + 5 * (i / 5))) := by
    show (f3 _ ^^^ ((f3 _ ^^^ sext32To64 (-1)) &&& f3 _)).toBitVec = _
    rw [UInt64.toBitVec_xor, UInt64.toBitVec_and, ones, a1, a2, a3]
  unfold keccakRoundBV
  by_cases h : i = 0
  · simp only [h, ite_true] at core ⊢
    show (SEx.val c f3 _ ^^^ c).toBitVec = _
    rw [UInt64.toBitVec_xor]; exact congrArg (· ^^^ c.toBitVec) core
  · simp only [h, ite_false, BitVec.xor_zero]; exact core


/-! ## The function -/

def rc (k : Nat) : UInt64 := .ofBitVec (keccakPRc 12 k)

/-- Its twelve rounds call function `round`. -/
def compressF (round : Nat) : Act := .seq
  (.all (((List.range 17).map fun k => ((8 + k, .lit (.ofBitVec (sponge64PadLimb 0x1f (8 + k)))) : Asg)).map Asg.act))
  (.all ((List.range 12).map fun k => .seq (.set 7 (.lit (rc k))) (.call round)))

/-- Four words of a block as a digest. -/
def dgIn (m : UInt64 → UInt8) (b : UInt64) (i : Nat) : Dg :=
  ⟨(lanes m b i).toBitVec, (lanes m b (i + 1)).toBitVec, (lanes m b (i + 2)).toBitVec, (lanes m b (i + 3)).toBitVec⟩

/-- What a function leaves of the memory it does not own, the 60 words at `b`, and of the registers. -/
structure Apart (s t : St) (b : UInt64) (n : Nat) : Prop where
  reg : ∀ r, 6 ≤ r → r < 11 → t.reg (rg r) = s.reg (rg r)
  rd : t.mem.rd = s.mem.rd
  wr : t.mem.wr = s.mem.wr
  rest : ∀ x, Outside b n x → t.mem.byte x = s.mem.byte x

theorem rg_enter {s : St} {r : Nat} (h : r < 10) : s.enter.reg (rg r) = s.reg (rg r) :=
  enter_reg _ _ (rg_ne (b := 10) (by omega) (by omega) (by omega))

theorem leave_rg (s t : St) {r : Nat} (h6 : 6 ≤ r) (h11 : r < 11) : (s.leave t).reg (rg r) = s.reg (rg r) :=
  leave_hi s t _ (by constructor <;> rw [UInt8.le_iff_toNat_le] <;> simp [rg, Nat.mod_eq_of_lt (show r < 256 by omega)] <;> omega)

/-- A call of the round. -/
theorem round_call {fs : List Act} {d f : Nat} (hf : fs[f]? = some roundF) {s : St} {b : UInt64} (B : Block s.mem b 60) (h9 : s.reg (rg 9) = b) :
    ∃ t, calls fs (d + 1) f s = some t ∧ Apart s t b 60 ∧
      ∀ i, i < 25 → bv (lanes t.mem.byte b) i = keccakRoundBV (s.reg (rg 7)).toBitVec (bv (lanes s.mem.byte b)) i := by
  obtain ⟨t, e, L⟩ := asgs_eval (calls fs d) (parities ++ thetas ++ moved ++ chis) (s := s.enter) B ((rg_enter (by omega)).trans h9) (by decide +kernel)
  refine ⟨s.leave t, by simp only [calls, hf, Option.bind_some]; exact (congrArg (Option.map s.leave) e),
    ⟨fun r h6 h11 => leave_rg s t h6 h11, L.rd, L.wr, L.rest⟩, fun i hi => ?_⟩
  show (lanes t.mem.byte b i).toBitVec = _
  rw [L.lanes i (by omega), round_is _ _ _ hi, rg_enter (by omega)]
  rfl

theorem all_eval (callee : Nat → St → Option St) : ∀ (as bs : List Act) (s : St), (Act.all (as ++ bs)).evalWith callee s =
    ((Act.all as).evalWith callee s).bind ((Act.all bs).evalWith callee)
  | [], _, _ => rfl
  | [a], [], s => by
    show a.evalWith callee s = (a.evalWith callee s).bind some
    simp
  | [a], b :: bs, s => rfl
  | a :: a' :: as, bs, s => by
    have := all_eval callee (a' :: as) bs
    simp only [List.cons_append, Act.all, Act.evalWith] at this ⊢
    cases a.evalWith callee s with
    | none => rfl
    | some u => exact this u

theorem dgAt_four (g : Nat → BitVec 64) : dgAt ((List.range 4).map g) 0 = ⟨g 0, g 1, g 2, g 3⟩ := rfl

/-- **A call of the compression**: the first four words become the digest of the eight. -/
theorem compress_call {fs : List Act} {d f g : Nat} (hf : fs[f]? = some (compressF g)) (hg : fs[g]? = some roundF) {s : St} {b : UInt64}
    (B : Block s.mem b 60) (h9 : s.reg (rg 9) = b) :
    ∃ t, calls fs (d + 2) f s = some t ∧ Apart s t b 60 ∧ dgIn t.mem.byte b 0 = turbo (dgIn s.mem.byte b 0) (dgIn s.mem.byte b 4) := by
  obtain ⟨u, eu, U⟩ := asgs_eval (calls fs (d + 1)) ((List.range 17).map fun k => ((8 + k, .lit (.ofBitVec (sponge64PadLimb 0x1f (8 + k)))) : Asg))
    (s := s.enter) B ((rg_enter (by omega)).trans h9) (by decide +kernel)
  let inp := (dgIn s.mem.byte b 0).words ++ (dgIn s.mem.byte b 4).words
  let start := sponge64InitState 0x1f fun i => inp.getD i 0#64
  have h0 : ∀ i, i < 25 → bv (lanes u.mem.byte b) i = start i := fun i hi => by
    obtain ⟨w1, w2⟩ := stage (s.enter.reg (rg 7)) (fun j => decide (8 ≤ j ∧ j < 25))
      ((List.range 17).map fun k => ((8 + k, .lit (.ofBitVec (sponge64PadLimb 0x1f (8 + k)))) : Asg)) (lanes s.enter.mem.byte b) (by decide +kernel) (by decide +kernel)
    show (lanes u.mem.byte b i).toBitVec = _
    rw [U.lanes i (by omega)]
    by_cases h : i < 8
    · rw [w2 i (by simp; omega)]
      simp only [start, sponge64InitState, h, ite_true, inp]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have := w1 _ (mem_range_map _ (show i - 8 < 17 by omega))
      simp only [show 8 + (i - 8) = i by omega] at this
      rw [this]
      simp only [start, sponge64InitState, h, ite_false]; rfl
  have steps : ∀ n, n ≤ 12 → ∃ t, (Act.all ((List.range n).map fun k => .seq (.set 7 (.lit (rc k))) (.call g))).evalWith (calls fs (d + 1)) u = some t ∧
      t.reg (rg 9) = b ∧ t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧ (∀ x, Outside b 60 x → t.mem.byte x = s.mem.byte x) ∧
      ∀ i, i < 25 → bv (lanes t.mem.byte b) i = keccakPRounds 12 n start i := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨u, rfl, by rw [U.reg]; exact (rg_enter (by omega)).trans h9, U.rd, U.wr, U.rest, h0⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, e, r9, rd, wr, rest, ht⟩ := ih (by omega)
      have B' : Block t.mem b 60 := B.of_eq rd wr
      obtain ⟨v, ev, A, hv⟩ := round_call (d := d) hg (s := t.set (rg 7) (rc n)) B' (by
        rw [St.set_reg, Regs.set_ne _ _ (rg_ne (by omega) (by omega) (by omega))]; exact r9)
      refine ⟨v, ?_, ?_, A.rd.trans rd, A.wr.trans wr, fun x hx => (A.rest x hx).trans (rest x hx), fun i hi => ?_⟩
      · rw [List.range_succ, List.map_append, all_eval, e]
        simpa only [Option.bind_some, List.map_cons, List.map_nil, Act.all, Act.evalWith, Ex.val, Option.map_some] using ev
      · rw [A.reg 9 (by omega) (by omega), St.set_reg, Regs.set_ne _ _ (rg_ne (by omega) (by omega) (by omega))]; exact r9
      · rw [hv i hi, keccakPRounds_succ, show ((t.set (rg 7) (rc n)).reg (rg 7)).toBitVec = keccakPRc 12 n by simp [rc]]
        exact keccakRoundBV_congr _ ht i
  obtain ⟨t, e, r9, rd, wr, rest, ht⟩ := steps 12 (by omega)
  refine ⟨s.leave t, ?_, ⟨fun r h6 h11 => leave_rg s t h6 h11, rd, wr, rest⟩, ?_⟩
  · rw [calls_at hf]
    show Option.map _ (((Act.all _).evalWith (calls fs (d + 1)) _).bind ((Act.all _).evalWith (calls fs (d + 1)))) = _
    rw [eu, Option.bind_some, e]; rfl
  · have k := fun i hi => ht i hi
    simp only [bv] at k
    show dgIn t.mem.byte b 0 = _
    unfold dgIn
    rw [k 0 (by omega), k (0 + 1) (by omega), k (0 + 2) (by omega), k (0 + 3) (by omega)]
    exact (dgAt_four _).symm

#assert_std_axioms round_is compress_call

end SolanaLift.Vault.Core

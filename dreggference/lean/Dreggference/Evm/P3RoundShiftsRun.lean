-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3RoundShifts
import Dreggference.Evm.P3EqTable

/-!
# The shift correlation table on the EVM

`P3EqTable.shifts u v scratch corr` builds the table `corrC U V s` (`P3RoundShifts`) of the six
bit coordinates `U` at `u` and `V` at `v`, from the top coordinate down: two words for coordinate
5, then five stages, each reading the table of the coordinates above from one area and writing
the doubled table to the other (`scratch` and `corr` alternate, the last stage writes `corr`).

* `sstep_spec`: one pass of a stage's loop writes entries `2 j` and `2 j + 1` (`evenV`, `oddV`
  of entries `j` and `j + 1 mod 2^(k+1)` of the old table);
* `stage_spec`: a stage turns the old table at `src` into the doubled one at `dst`;
* `shifts_spec`: from memory holding the packed coordinates, `shifts` leaves
  `rep (corrC U V s)` at `corr + 32 s` for every `s < 64`, and keeps every byte from 96 on
  outside the scratch slots `0xc00 ..< 0xce0` and the two tables; or halts exceptionally.
-/

namespace Dreggference.Evm.P3RoundShifts
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add)
open Dreggference.Evm.P3OrdinaryNibble (ldS incS incS_run bump up_apart)
open Dreggference.Evm.P3WideRead (hp hq)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3WideLine
open Dsig.Piop CommRingOps
open scoped Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false

/-! ## The values a stage writes -/

/-- Entry `2 j`: `C_j + C_j (x + y)`. -/
def evenV (o x y : F) : F := add o (mul o (add x y))

/-- Entry `2 j + 1`: `C_j (x + y) + y (1 + x) (C_j + C_{j+1})`. -/
def oddV (o o' x y : F) : F := add (mul o (add x y)) (mul (mul y (add one x)) (add o o'))

theorem two_F (x : F) : add x x = zero :=
  Dreggference.Evm.P3WideField.rep_inj (by rw [rep_add, Nat.xor_self, Dreggference.Evm.P3OrdinaryFront.rep_zero])

theorem evenV_corr (x y : F) (U V : List F) (j : Nat) :
    evenV (corrC U V j) x y = corrC (x :: U) (y :: V) (2 * j) := by
  rw [corr_even two_F, evenV, LawfulCommRing.right_distrib, LawfulCommRing.one_mul,
    LawfulCommRing.mul_comm (add x y)]

theorem oddV_corr (x y : F) (U V : List F) (j : Nat) :
    oddV (corrC U V j) (corrC U V ((j + 1) % 2 ^ U.length)) x y = corrC (x :: U) (y :: V) (2 * j + 1) := by
  rw [corr_odd, corrC_mod, oddV]
  generalize corrC U V j = a
  generalize corrC U V (j + 1) = b
  have hY : ∀ c : F, mul (mul y (add one x)) c = add (mul y c) (mul (mul x y) c) := fun c => by
    rw [LawfulCommRing.left_distrib, LawfulCommRing.mul_one, LawfulCommRing.right_distrib,
      LawfulCommRing.mul_comm y x]
  have hX : mul (mul x (add one y)) a = add (mul x a) (mul (mul x y) a) := by
    rw [LawfulCommRing.left_distrib, LawfulCommRing.mul_one, LawfulCommRing.right_distrib]
  have hA : mul a (add x y) = add (mul x a) (mul y a) := by
    rw [LawfulCommRing.left_distrib, LawfulCommRing.mul_comm a x, LawfulCommRing.mul_comm a y]
  rw [hA, show mul (mul y (add one x)) (add a b) = add (mul (mul y (add one x)) a) (mul (mul y (add one x)) b) from
    LawfulCommRing.left_distrib _ _ _, hY a, hY b, hX]
  generalize mul x a = P
  generalize mul y a = Q
  generalize mul (mul x y) a = S
  generalize add (mul y b) (mul (mul x y) b) = T
  rw [show add (add P Q) (add (add Q S) T) = add (add P S) (add T (add Q Q)) by ac_rfl, two_F,
    LawfulCommRing.add_zero]

/-! ## One pass of a stage's loop -/

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- The loop body of stage `k`, reading `src` and writing `dst`. -/
def sbody (src k : Nat) : EvmStmt :=
  let t := fun i => Fx.ld (0xc00 + 32 * i)
  let step := 64 * 2 ^ k
  EvmDsl.seqList [
    EvmDsl.mstore (EvmDsl.pushNat 0xc80) (EvmDsl.eMload (EvmDsl.eAdd (EvmDsl.pushNat src) (t 0).stmt)),
    EvmDsl.mstore (EvmDsl.pushNat 0xca0) (EvmDsl.eMload (EvmDsl.eAdd (EvmDsl.pushNat src)
      (EvmDsl.eAnd (EvmDsl.eAdd (t 0).stmt (EvmDsl.pushNat 32)) (EvmDsl.pushNat (step - 1))))),
    (Ln.put 0xcc0 (.mul (t 4) (t 3))).stmt,
    EvmDsl.mstore (t 1).stmt (Fx.xor (t 4) (t 6)).stmt,
    EvmDsl.mstore (EvmDsl.eAdd (t 1).stmt (EvmDsl.pushNat 32))
      (Fx.xor (t 6) (.mul (t 2) (.xor (t 4) (t 5)))).stmt,
    EvmDsl.mstore (EvmDsl.pushNat 0xc00) (EvmDsl.eAdd (t 0).stmt (EvmDsl.pushNat 32)),
    EvmDsl.mstore (EvmDsl.pushNat 0xc20) (EvmDsl.eAdd (t 1).stmt (EvmDsl.pushNat 64))]

variable (src dst k : Nat) (old : Nat → F) (x y : F) (M : Nat → UInt8)

/-- Where a stage's tables sit, and the old table in memory `M`. -/
structure SFit : Prop where
  hs : 0xce0 ≤ src
  hd : 0xce0 ≤ dst
  apart : src + 32 * 2 ^ (k + 1) ≤ dst ∨ dst + 64 * 2 ^ (k + 1) ≤ src
  room : src + 32 * 2 ^ (k + 1) < 2 ^ 64 ∧ dst + 64 * 2 ^ (k + 1) < 2 ^ 64
  hold : ∀ a, a < 2 ^ (k + 1) → val M (src + 32 * a) = rep (old a)

/-- Every byte from 96 on outside the slots and the new table is that of `M`. -/
def SKept (G : Nat → UInt8) : Prop :=
  ∀ q, 96 ≤ q → (q < 0xc00 ∨ 0xce0 ≤ q) → (q < dst ∨ dst + 64 * 2 ^ (k + 1) ≤ q) → G q = M q

/-- Inside stage `k`, after `j` passes. -/
structure SIn (G : Nat → UInt8) (j : Nat) : Prop where
  le : j ≤ 2 ^ (k + 1)
  c00 : val G 0xc00 = 32 * j
  c20 : val G 0xc20 = dst + 64 * j
  c40 : val G 0xc40 = rep (mul y (add one x))
  c60 : val G 0xc60 = rep (add x y)
  ev : ∀ a, a < j → val G (dst + 64 * a) = rep (evenV (old a) x y)
  od : ∀ a, a < j → val G (dst + 64 * a + 32) = rep (oddV (old a) (old ((a + 1) % 2 ^ (k + 1))) x y)
  kept : SKept dst k M G

theorem pstep_add' (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x01) (G, a :: b :: st) = some (G, (a + b) % 2 ^ 256 :: st) := rfl

theorem pstep_and' (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x16) (G, a :: b :: st) = some (G, (a &&& b) :: st) := rfl

theorem load_src_run (cd : Bytes) (G : Nat → UInt8) (hsrc : src < 2 ^ 256) :
    prun cd (EvmDsl.mstore (EvmDsl.pushNat 0xc80) (EvmDsl.eMload (EvmDsl.eAdd (EvmDsl.pushNat src)
      (EvmDsl.eMload (EvmDsl.pushNat 0xc00))))) (G, []) =
      some (upd G 0xc80 (word (val G ((src + val G 0xc00) % 2 ^ 256))), []) := by
  simp only [EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.eMload, EvmDsl.unOp, EvmDsl.seqList, prun,
    prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload, P3OrdinaryProg.pstep_mstore, pstep_add',
    Nat.mod_eq_of_lt hsrc]

theorem load_next_run (cd : Bytes) (G : Nat → UInt8) (hsrc : src < 2 ^ 256) (m : Nat) (hm : m < 2 ^ 256) :
    prun cd (EvmDsl.mstore (EvmDsl.pushNat 0xca0) (EvmDsl.eMload (EvmDsl.eAdd (EvmDsl.pushNat src)
      (EvmDsl.eAnd (EvmDsl.eAdd (EvmDsl.eMload (EvmDsl.pushNat 0xc00)) (EvmDsl.pushNat 32)) (EvmDsl.pushNat m)))))
      (G, []) =
      some (upd G 0xca0 (word (val G ((src + ((val G 0xc00 + 32) % 2 ^ 256 &&& m)) % 2 ^ 256))), []) := by
  simp only [EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.eAnd, EvmDsl.binOp, EvmDsl.eMload, EvmDsl.unOp, EvmDsl.seqList,
    prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload, P3OrdinaryProg.pstep_mstore, pstep_add',
    pstep_and', Nat.mod_eq_of_lt hsrc, Nat.mod_eq_of_lt hm]

theorem store_at_run (cd : Bytes) (G : Nat → UInt8) (v : Nat) :
    prun cd (.seq (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (.prim (.coreOp 0x52))) (G, [v]) =
      some (upd G (val G 0xc20) (word v), []) := by
  simp only [EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore]

theorem store_next_run (cd : Bytes) (G : Nat → UInt8) (v : Nat) :
    prun cd (.seq (EvmDsl.eAdd (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (EvmDsl.pushNat 32)) (.prim (.coreOp 0x52)))
      (G, [v]) = some (upd G ((val G 0xc20 + 32) % 2 ^ 256) (word v), []) := by
  simp only [EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.eMload, EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat,
    Option.bind_some, P3OrdinaryProg.pstep_mload, P3OrdinaryProg.pstep_mstore, pstep_add']

theorem and_mask (j k : Nat) : (32 * j + 32) &&& (64 * 2 ^ k - 1) = 32 * ((j + 1) % 2 ^ (k + 1)) := by
  rw [show 64 * 2 ^ k = 2 ^ (k + 6) by rw [Nat.pow_add]; omega, Nat.and_two_pow_sub_one_eq_mod,
    show 32 * j + 32 = 32 * (j + 1) by omega, show 2 ^ (k + 6) = 32 * 2 ^ (k + 1) by rw [Nat.pow_add, Nat.pow_add]; omega,
    Nat.mul_mod_mul_left]

/-- A store of an expression's value at an address an EVM expression computes from the words
from 96 on. -/
theorem mstore_fx (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {S : List Nat} (hS : ∀ a ∈ S, Good a = true) {ρ : Nat → F} (x : Fx) (hx : ∀ a ∈ x.reads, a ∈ S)
    (hk : x.consts.all Fits = true) {G : Nat → UInt8} (hA : Agree G ρ S) (A : EvmStmt) (a : Nat)
    (hAddr : ∀ (G' : Nat → UInt8) (v : Nat), (∀ q, 96 ≤ q → G' q = G q) →
      prun ctx.calldata (.seq A (.prim (.coreOp 0x52))) (G', [v]) = some (upd G' a (word v), [])) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w (upd G' a (word (rep (x.eval ρ)))) [] s ∧ ∀ q, 96 ≤ q → G' q = G q) R
      (EvmDsl.mstore A x.stmt) := by
  show EvmHoare _ _ _ _ _ _ _ (.seq x.stmt (.seq A (.prim (.coreOp 0x52))))
  refine hoare_seq (fx_spec hR hfn hrank hS x hx hk (st := []) hA) (P3OrdinaryRun.hoare_ex fun G' => ?_)
  refine hoare_and' fun hG => ?_
  exact hoare_weaken (fun _ h => h) (fun t ht => ⟨G', ht, hG⟩) (fun _ h => h)
    (prun_sound hR _ (hAddr G' _ hG))

/-- The slots a pass reads, as field values. -/
def slots (c40 c60 c80 ca0 : F) : Nat → F := fun a =>
  if a = 0xc40 then c40 else if a = 0xc60 then c60 else if a = 0xc80 then c80 else ca0

theorem slots_good : ∀ a ∈ [0xc40, 0xc60, 0xc80, 0xca0], Good a = true := by decide

/-- **One pass** writes entries `2 j` and `2 j + 1`. -/
theorem sstep_spec (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (hf : SFit src dst k old M) {G : Nat → UInt8} {j : Nat} (h : SIn dst k old x y M G j) (hj : j < 2 ^ (k + 1)) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ SIn dst k old x y M G' (j + 1)) R (sbody src k) := by
  have hs := hf.hs; have hd := hf.hd; have hap := hf.apart; have ⟨hr1, hr2⟩ := hf.room
  have hp2 : 2 ≤ 2 ^ (k + 1) := by
    have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
  let o := old j
  let o' := old ((j + 1) % 2 ^ (k + 1))
  have hlt := Nat.mod_lt (j + 1) (show 0 < 2 ^ (k + 1) by omega)
  -- a word of the old table, read through the stage's own changes
  have vsrc : ∀ (H : Nat → UInt8) (a : Nat), a < 2 ^ (k + 1) → SKept dst k M H → val H (src + 32 * a) = rep (old a) :=
    fun H a ha hk => by
      rw [val_congr fun q q1 q2 => hk q (by omega) (by omega) (by omega)]
      exact hf.hold a ha
  -- the two loads
  have e1 := load_src_run src ctx.calldata G (by omega)
  rw [h.c00, Nat.mod_eq_of_lt (by omega)] at e1
  have m1 : (64 * 2 ^ k - 1) < 2 ^ 256 := by
    have : 2 ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show k ≤ k + 1 by omega)) (by omega)
    omega
  have e2 := load_next_run src ctx.calldata (upd G 0xc80 (word (val G (src + 32 * j)))) (by omega) _ m1
  rw [ap32 G 0xc80 0xc00 _ (by decide), h.c00, Nat.mod_eq_of_lt (show 32 * j + 32 < 2 ^ 256 by omega), and_mask,
    Nat.mod_eq_of_lt (show src + 32 * ((j + 1) % 2 ^ (k + 1)) < 2 ^ 256 by omega)] at e2
  let G2 := upd (upd G 0xc80 (word (val G (src + 32 * j)))) 0xca0
    (word (val (upd G 0xc80 (word (val G (src + 32 * j)))) (src + 32 * ((j + 1) % 2 ^ (k + 1)))))
  have g2keep : ∀ q, (q < 0xc80 ∨ 0xcc0 ≤ q) → G2 q = G q := fun q hq => by
    show upd (upd _ _ _) _ _ q = _
    rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
  have v80 : val G2 0xc80 = rep o := by
    show val (upd _ _ _) _ = _
    rw [ap32 _ _ _ _ (by omega), val_word _ _ (val_lt _ _), vsrc G j hj h.kept]
  have va0 : val G2 0xca0 = rep o' := by
    show val (upd _ _ _) _ = _
    rw [val_word _ _ (val_lt _ _), ap32 _ _ _ _ (by omega), vsrc G _ hlt h.kept]
  have v40 : val G2 0xc40 = rep (mul y (add one x)) := by
    rw [val_congr fun q q1 q2 => g2keep q (by omega)]; exact h.c40
  have v60 : val G2 0xc60 = rep (add x y) := by
    rw [val_congr fun q q1 q2 => g2keep q (by omega)]; exact h.c60
  let ρ := slots (mul y (add one x)) (add x y) o o'
  have hA : Agree G2 ρ [0xc40, 0xc60, 0xc80, 0xca0] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact v40
    · exact v60
    · exact v80
    · exact va0
  show EvmHoare _ _ _ _ _ _ _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ _))))))
  refine hp hR e1 (hp hR e2 ?_)
  -- the product slot
  have hok : (Ln.put 0xcc0 (.mul (.ld (0xc00 + 32 * 4)) (.ld (0xc00 + 32 * 3)))).ok [0xc40, 0xc60, 0xc80, 0xca0] = true := by
    decide
  refine hoare_seq (ln_spec hR hfn hrank _ _ slots_good hok hA) (P3OrdinaryRun.hoare_ex fun G3 => ?_)
  intro s ⟨hs3, hA3, hF3⟩
  have hS3 : ∀ a ∈ (Ln.put 0xcc0 (.mul (.ld (0xc00 + 32 * 4)) (.ld (0xc00 + 32 * 3)))).out [0xc40, 0xc60, 0xc80, 0xca0],
      Good a = true := by decide
  let ρ3 := (Ln.put 0xcc0 (.mul (.ld (0xc00 + 32 * 4)) (.ld (0xc00 + 32 * 3)))).run ρ
  have g3keep : ∀ q, 96 ≤ q → (q < 0xcc0 ∨ 0xce0 ≤ q) → G3 q = G2 q := fun q h1 h2 =>
    hF3 q h1 fun a ha => by
      rw [show Ln.writes _ = [0xcc0] from rfl, List.mem_singleton] at ha; subst ha; omega
  -- entry 2 j
  have c20_3 : ∀ G' : Nat → UInt8, (∀ q, 96 ≤ q → G' q = G3 q) → val G' 0xc20 = dst + 64 * j := fun G' hG' => by
    rw [val_congr fun q q1 q2 => (hG' q (by omega)).trans ((g3keep q (by omega) (by omega)).trans
      (g2keep q (by omega)))]
    exact h.c20
  refine hoare_seq (mstore_fx hR hfn hrank hS3 (Fx.xor (.ld (0xc00 + 32 * 4)) (.ld (0xc00 + 32 * 6))) (by decide) rfl
    hA3 (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (dst + 64 * j) fun G' v hG' => by
      rw [store_at_run, c20_3 G' hG']) (P3OrdinaryRun.hoare_ex fun G4 => ?_) s hs3
  intro s ⟨hs4, hk4⟩
  let ρ3 := (Ln.put 0xcc0 (.mul (.ld (0xc00 + 32 * 4)) (.ld (0xc00 + 32 * 3)))).run ρ
  have ev1 : Fx.eval ρ3 (Fx.xor (.ld (0xc00 + 32 * 4)) (.ld (0xc00 + 32 * 6))) = evenV o x y := rfl
  rw [ev1] at hs4
  let G5 := upd G4 (dst + 64 * j) (word (rep (evenV o x y)))
  have g5keep : ∀ q, 96 ≤ q → (q < dst + 64 * j ∨ dst + 64 * j + 32 ≤ q) → G5 q = G3 q := fun q h1 h2 =>
    (up_apart _ _ _ _ h2).trans (hk4 q h1)
  have hA5 : Agree G5 ρ3 ((Ln.put 0xcc0 (.mul (.ld (0xc00 + 32 * 4)) (.ld (0xc00 + 32 * 3)))).out
      [0xc40, 0xc60, 0xc80, 0xca0]) := fun a ha => by
    have := (good_iff.1 (hS3 a ha))
    have hlo : a + 32 ≤ 0xce0 := by
      simp only [Ln.out, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [val_congr fun q q1 q2 => g5keep q (by omega) (by omega)]
    exact hA3 a ha
  -- entry 2 j + 1
  have c20_5 : ∀ G' : Nat → UInt8, (∀ q, 96 ≤ q → G' q = G5 q) → val G' 0xc20 = dst + 64 * j := fun G' hG' => by
    rw [val_congr fun q q1 q2 => (hG' q (by omega)).trans (g5keep q (by omega) (by omega))]
    exact c20_3 G3 fun _ _ => rfl
  refine hoare_seq (mstore_fx hR hfn hrank hS3
    (Fx.xor (.ld (0xc00 + 32 * 6)) (.mul (.ld (0xc00 + 32 * 2)) (.xor (.ld (0xc00 + 32 * 4)) (.ld (0xc00 + 32 * 5)))))
    (by decide) rfl hA5 (EvmDsl.eAdd (EvmDsl.eMload (EvmDsl.pushNat 0xc20)) (EvmDsl.pushNat 32)) (dst + 64 * j + 32)
    fun G' v hG' => by
      rw [store_next_run, c20_5 G' hG', Nat.mod_eq_of_lt (show dst + 64 * j + 32 < 2 ^ 256 by omega)])
    (P3OrdinaryRun.hoare_ex fun G6 => ?_) s hs4
  intro s ⟨hs6, hk6⟩
  have ev2 : Fx.eval ρ3 (Fx.xor (.ld (0xc00 + 32 * 6)) (.mul (.ld (0xc00 + 32 * 2))
      (.xor (.ld (0xc00 + 32 * 4)) (.ld (0xc00 + 32 * 5))))) = oddV o o' x y := rfl
  rw [ev2] at hs6
  let G7 := upd G6 (dst + 64 * j + 32) (word (rep (oddV o o' x y)))
  refine (hp hR (incS_run _ _ _ _ (by decide) []) (hq hR (incS_run _ _ _ _ (by decide) [])
    fun t ht => ⟨bump (bump G7 0xc00 32) 0xc20 64, ht, ?_⟩)) s hs6
  -- the state after the pass
  -- every word from 96 on but the slots and entries 2j, 2j+1 is that of G
  have g7 : ∀ q, 96 ≤ q → (q < 0xc80 ∨ 0xce0 ≤ q) → (q < dst + 64 * j ∨ dst + 64 * j + 64 ≤ q) → G7 q = G q :=
    fun q h1 h2 h3 => by
      show upd _ _ _ q = _
      rw [up_apart _ _ _ _ (by omega), hk6 q h1, g5keep q h1 (by omega), g3keep q h1 (by omega),
        g2keep q (by omega)]
  have v7c00 : val G7 0xc00 = 32 * j := by
    rw [val_congr fun q q1 q2 => g7 q (by omega) (by omega) (by omega)]; exact h.c00
  have v7c20 : val (upd G7 0xc00 (word ((val G7 0xc00 + 32) % 2 ^ 256))) 0xc20 = dst + 64 * j := by
    rw [ap32 _ _ _ _ (by omega), val_congr fun q q1 q2 => g7 q (by omega) (by omega) (by omega)]; exact h.c20
  have fin : ∀ q, 96 ≤ q → 0xc40 ≤ q → val (bump (bump G7 0xc00 32) 0xc20 64) q = val G7 q := fun q h1 h2 => by
    unfold bump
    rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega)]
  refine ⟨by omega, ?_, ?_, ?_, ?_, fun a ha => ?_, fun a ha => ?_, fun q h1 h2 h3 => ?_⟩
  · unfold bump
    rw [ap32 _ _ _ _ (by omega), val_word _ _ (Nat.mod_lt _ (by decide)), v7c00, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold bump
    rw [val_word _ _ (Nat.mod_lt _ (by decide)), v7c20, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [fin _ (by omega) (by omega), val_congr fun q q1 q2 => g7 q (by omega) (by omega) (by omega)]; exact h.c40
  · rw [fin _ (by omega) (by omega), val_congr fun q q1 q2 => g7 q (by omega) (by omega) (by omega)]; exact h.c60
  · rw [fin _ (by omega) (by omega)]
    by_cases ea : a = j
    · subst ea
      show val (upd G6 _ _) _ = _
      rw [ap32 _ _ _ _ (by omega), val_congr fun q q1 q2 => hk6 q (by omega)]
      exact val_word _ _ (rep_lt _)
    · rw [val_congr fun q q1 q2 => g7 q (by omega) (by omega) (by omega)]
      exact h.ev a (by omega)
  · rw [fin _ (by omega) (by omega)]
    by_cases ea : a = j
    · subst ea
      exact val_word _ _ (rep_lt _)
    · rw [val_congr fun q q1 q2 => g7 q (by omega) (by omega) (by omega)]
      exact h.od a (by omega)
  · unfold bump
    rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), g7 q h1 (by omega) (by omega)]
    exact h.kept q h1 h2 h3

/-! ## A stage -/

/-- Stage `k`: coordinate `i` at `u` and `v`, the old table at `src`, the new one at `dst`. -/
def stageS (u v src dst k i : Nat) : EvmStmt :=
  EvmDsl.seqList [
    (Ln.put 0xc00 .zero).stmt, EvmDsl.mstore (EvmDsl.pushNat 0xc20) (EvmDsl.pushNat dst),
    (Ln.put 0xc40 (.mul (.ld (v + 32 * i)) (.xor .one (.ld (u + 32 * i))))).stmt,
    (Ln.put 0xc60 (.xor (.ld (u + 32 * i)) (.ld (v + 32 * i)))).stmt,
    EvmDsl.whileDo (EvmDsl.eLt (Fx.ld (0xc00 + 32 * 0)).stmt (EvmDsl.pushNat (64 * 2 ^ k))) (sbody src k)]

/-- Where a coordinate sits: a word below the slots. -/
def Coord (a : Nat) : Prop := 96 ≤ a ∧ a % 32 = 0 ∧ a + 32 ≤ 0xc00

/-- The two field stores leave both cursors intact. Together the four
stores set up the even and odd recurrence and preserve the source table. -/
theorem shift_entry (bound : dst < 2 ^ 256) {G2 : Nat → UInt8}
    (v40 : val G2 0xc40 = rep (mul y (add one x))) (v60 : val G2 0xc60 = rep (add x y))
    (g2 : ∀ q, 96 ≤ q → (q < 0xc40 ∨ 0xc80 ≤ q) →
      G2 q = upd (upd M 0xc00 (word 0)) 0xc20 (word dst) q) :
    SIn dst k old x y M G2 0 := by
  have s0 : SIn dst k old x y M G2 0 := by
    refine ⟨Nat.zero_le _, ?_, ?_, v40, v60, fun a ha => absurd ha (Nat.not_lt_zero _),
      fun a ha => absurd ha (Nat.not_lt_zero _), fun q h1 h2 h3 => ?_⟩
    · rw [val_congr fun q q1 q2 => g2 q (by omega) (by omega)]
      show val (upd (upd M _ _) _ _) _ = _
      rw [ap32 _ _ _ _ (by decide), val_word _ _ (by decide)]
    · rw [val_congr fun q q1 q2 => g2 q (by omega) (by omega)]
      show val (upd _ _ _) _ = _
      rw [val_word _ _ (by omega)]; omega
    · by_cases hq : q < 0xc40 ∨ 0xc80 ≤ q
      · rw [g2 q h1 hq]
        show upd (upd M _ _) _ _ q = _
        rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
      · omega
  exact s0

/-- **A stage** turns the old table at `src` into the doubled table at `dst`: entry `2 j` is
`evenV`, entry `2 j + 1` is `oddV` of the old entries `j` and `j + 1 mod 2^(k+1)`. -/
theorem stage_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) {u v i : Nat} (hf : SFit src dst k old M) (hu : Coord (u + 32 * i)) (hv : Coord (v + 32 * i))
    (huv : u + 32 * i ≠ v + 32 * i) (hx : val M (u + 32 * i) = rep x) (hy : val M (v + 32 * i) = rep y)
    (hk : k < 5) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G, Line w G [] s ∧ (∀ a, a < 2 ^ (k + 1) → val G (dst + 64 * a) = rep (evenV (old a) x y) ∧
        val G (dst + 64 * a + 32) = rep (oddV (old a) (old ((a + 1) % 2 ^ (k + 1))) x y)) ∧ SKept dst k M G) R
      (stageS u v src dst k i) := by
  have hs := hf.hs; have hd := hf.hd; have ⟨hr1, hr2⟩ := hf.room
  obtain ⟨u1, u2, u3⟩ := hu
  obtain ⟨v1, v2, v3⟩ := hv
  have hpk : 2 ^ (k + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  show EvmHoare _ _ _ _ _ _ _ (.seq _ (.seq _ (.seq _ (.seq _ _))))
  refine hoare_seq (P3ExitExtra.put_hoare hR 0xc00 0 (by decide) (by decide)) ?_
  refine hoare_seq (P3ExitExtra.put_hoare hR 0xc20 dst (by omega) (by omega)) ?_
  let G0 := upd (upd M 0xc00 (word 0)) 0xc20 (word dst)
  let ρ : Nat → F := fun a => if a = u + 32 * i then x else y
  have hS : ∀ a ∈ [u + 32 * i, v + 32 * i], Good a = true := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact good_iff.2 ⟨by omega, by omega, by omega⟩
  have hA : Agree G0 ρ [u + 32 * i, v + 32 * i] := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), hx]
      show rep x = rep (if u + 32 * i = u + 32 * i then x else y); rw [if_pos rfl]
    · rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), hy]
      show rep y = rep (if v + 32 * i = u + 32 * i then x else y); rw [if_neg (Ne.symm huv)]
  have ok1 : (Ln.put 0xc40 (.mul (.ld (v + 32 * i)) (.xor .one (.ld (u + 32 * i))))).ok
      [u + 32 * i, v + 32 * i] = true := by
    simp only [Ln.ok, Fx.reads, Fx.consts, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false, Bool.and_true, Bool.true_and,
      Bool.or_true, Bool.true_or]
    decide
  refine hoare_seq (ln_spec hR hfn hrank _ _ hS ok1 hA) (P3OrdinaryRun.hoare_ex fun G1 => ?_)
  intro s ⟨hs1, hA1, hF1⟩
  have hS1 : ∀ a ∈ (Ln.put 0xc40 (.mul (.ld (v + 32 * i)) (.xor .one (.ld (u + 32 * i))))).out
      [u + 32 * i, v + 32 * i], Good a = true :=
    out_good (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (R := R) (w := w) _ _ hS ok1
  have ok2 : (Ln.put 0xc60 (.xor (.ld (u + 32 * i)) (.ld (v + 32 * i)))).ok
      ((Ln.put 0xc40 (.mul (.ld (v + 32 * i)) (.xor .one (.ld (u + 32 * i))))).out [u + 32 * i, v + 32 * i]) = true := by
    simp only [Ln.ok, Ln.out, Fx.reads, Fx.consts, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false, Bool.and_true, Bool.true_and,
      Bool.or_true, Bool.true_or]
    decide
  refine (hoare_seq (ln_spec hR hfn hrank _ _ hS1 ok2 hA1) (P3OrdinaryRun.hoare_ex fun G2 => ?_)) s hs1
  intro s ⟨hs2, hA2, hF2⟩
  -- the slots and the frame before the loop
  have v40 : val G2 0xc40 = rep (mul y (add one x)) := by
    have := hA2 0xc40 (by simp [Ln.out])
    rw [this]
    show rep (assign (assign ρ 0xc40 _) 0xc60 _ 0xc40) = _
    unfold assign
    rw [if_neg (by decide), if_pos rfl]
    show rep (mul (if v + 32 * i = u + 32 * i then x else y)
      (add one (if u + 32 * i = u + 32 * i then x else y))) = _
    rw [if_neg (Ne.symm huv), if_pos rfl]
  have v60 : val G2 0xc60 = rep (add x y) := by
    have := hA2 0xc60 (by simp [Ln.out])
    rw [this]
    show rep (assign (assign ρ 0xc40 _) 0xc60 _ 0xc60) = _
    unfold assign
    rw [if_pos rfl]
    show rep (add (if u + 32 * i = 0xc40 then _ else ρ (u + 32 * i)) (if v + 32 * i = 0xc40 then _ else ρ (v + 32 * i))) = _
    rw [if_neg (by omega), if_neg (by omega)]
    show rep (add (if u + 32 * i = u + 32 * i then x else y) (if v + 32 * i = u + 32 * i then x else y)) = _
    rw [if_neg (Ne.symm huv), if_pos rfl]
  have g2 : ∀ q, 96 ≤ q → (q < 0xc40 ∨ 0xc80 ≤ q) → G2 q = G0 q := fun q h1 h2 =>
    (hF2 q h1 fun a ha => by
      rw [show Ln.writes _ = [0xc60] from rfl, List.mem_singleton] at ha; subst ha; omega).trans
    (hF1 q h1 fun a ha => by
      rw [show Ln.writes _ = [0xc40] from rfl, List.mem_singleton] at ha; subst ha; omega)
  have s0 := shift_entry dst k old x y M (by omega) v40 v60 g2
  -- the loop
  have loop : EvmHoare fns ctx rank hidden (fun s => ∃ G j, Line w G [] s ∧ SIn dst k old x y M G j)
      (fun s => ∃ G, Line w G [] s ∧ SIn dst k old x y M G (2 ^ (k + 1))) R
      (EvmDsl.whileDo (EvmDsl.eLt (Fx.ld (0xc00 + 32 * 0)).stmt (EvmDsl.pushNat (64 * 2 ^ k))) (sbody src k)) := by
    refine hoare_while hR hE (Ib := fun s => ∃ G j, Line w G [] s ∧ SIn dst k old x y M G j ∧ j < 2 ^ (k + 1))
      (fun s t' ⟨G, j, hs, ha⟩ q e => ⟨G, j, line_stable w G _ s t' hs q e, ha⟩) ?_ ?_
    · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun j => ?_
      intro s ⟨hs, hd'⟩
      have hle := hd'.le
      have e2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hN : 64 * 2 ^ k < 2 ^ 256 := by
        have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      refine P3OrdinaryNibble.cond_branch hR (P3OrdinaryNibble.ltN_run ctx.calldata G 0xc00 (64 * 2 ^ k) (by decide) hN)
        (fun hc t ht => ⟨G, j, ht, hd', ?_⟩) (fun hc t ht => ⟨G, ht, ?_⟩) s hs
      · rw [hd'.c00] at hc
        exact Classical.byContradiction fun hn => hc (by rw [if_neg (by omega)])
      · rw [hd'.c00] at hc
        have : j = 2 ^ (k + 1) := Classical.byContradiction fun hn => by
          rw [if_pos (by omega)] at hc; exact absurd hc (by decide)
        subst this; exact hd'
    · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun j => ?_
      intro s ⟨hs, hd', hj⟩
      exact hoare_weaken (fun _ h => h) (fun t ⟨G', ht, hg⟩ => ⟨G', j + 1, ht, hg⟩) (fun _ h => h)
        (sstep_spec src dst k old x y M hR hfn hrank hf hd' hj) s hs
  refine hoare_weaken (fun t ht => ⟨G2, 0, ht, s0⟩) (fun t ⟨G, ht, hg⟩ => ⟨G, ht, fun a ha =>
    ⟨hg.ev a ha, hg.od a ha⟩, hg.kept⟩) (fun _ h => h) loop s hs2

/-! ## The table -/

/-- Where `shifts` may put its tables: the coordinates below the slots, the scratch table above
them and below the correlation table. -/
structure ShiftRoom (u v scratch corr : Nat) : Prop where
  hu : 96 ≤ u ∧ u % 32 = 0 ∧ u + 32 * 6 ≤ 0xc00
  hv : 96 ≤ v ∧ v % 32 = 0 ∧ v + 32 * 6 ≤ 0xc00
  huv : u + 32 * 6 ≤ v ∨ v + 32 * 6 ≤ u
  hscr : 0xce0 ≤ scratch ∧ scratch % 32 = 0 ∧ scratch + 32 * 32 ≤ corr
  hcorr : corr + 32 * 64 < 2 ^ 64

/-- Every byte from 96 on outside the slots and the two tables is that of `M`. -/
def OKept (scratch corr : Nat) (M G : Nat → UInt8) : Prop :=
  ∀ q, 96 ≤ q → (q < 0xc00 ∨ 0xce0 ≤ q) → (q < scratch ∨ scratch + 32 * 32 ≤ q) → (q < corr ∨ corr + 32 * 64 ≤ q) →
    G q = M q

def srcOf (scratch corr k : Nat) : Nat := if k % 2 = 0 then scratch else corr
def dstOf (scratch corr k : Nat) : Nat := if k % 2 = 0 then corr else scratch

theorem shifts_eq (u v scratch corr : Nat) : P3EqTable.shifts u v scratch corr = EvmDsl.seqList [
    (Ln.put scratch (.xor .one (.xor (.ld (u + 32 * 5)) (.ld (v + 32 * 5))))).stmt,
    (Ln.put (scratch + 32) (.xor (.ld (u + 32 * 5)) (.ld (v + 32 * 5)))).stmt,
    EvmDsl.seqList ((List.range 5).map fun k =>
      stageS u v (srcOf scratch corr k) (dstOf scratch corr k) k (4 - k))] := rfl

theorem drop_cons (U : List F) (hU : U.length = 6) (k : Nat) (hk : k < 5) :
    U.drop (4 - k) = U.getD (4 - k) zero :: U.drop (5 - k) := by
  rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    show 4 - k + 1 = 5 - k by omega]
  rfl

/-- **The shift correlations.** From memory `M` holding the six packed coordinates `U` at `u` and
`V` at `v`, `shifts u v scratch corr` leaves `rep (corrC U V s)` at `corr + 32 s` for every
`s < 64`, and keeps every byte from 96 on outside the slots `0xc00 ..< 0xce0` and the two tables;
or halts exceptionally. -/
theorem shifts_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) {u v scratch corr : Nat} (hr : ShiftRoom u v scratch corr) {U V : List F}
    (hU : U.length = 6) (hV : V.length = 6) {M : Nat → UInt8}
    (hu : ∀ i, i < 6 → val M (u + 32 * i) = rep (U.getD i zero))
    (hv : ∀ i, i < 6 → val M (v + 32 * i) = rep (V.getD i zero)) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G, Line w G [] s ∧ (∀ e, e < 64 → val G (corr + 32 * e) = rep (corrC U V e)) ∧
        OKept scratch corr M G) R
      (P3EqTable.shifts u v scratch corr) := by
  obtain ⟨u1, u2, u3⟩ := hr.hu
  obtain ⟨v1, v2, v3⟩ := hr.hv
  have huv := hr.huv
  obtain ⟨s1, s2, s3⟩ := hr.hscr
  have c1 := hr.hcorr
  rw [shifts_eq]
  show EvmHoare _ _ _ _ _ _ _ (.seq _ (.seq _ _))
  -- the table of coordinate 5
  let x5 := U.getD 5 zero
  let y5 := V.getD 5 zero
  let ρ : Nat → F := fun a => if a = u + 32 * 5 then x5 else y5
  have hS : ∀ a ∈ [u + 32 * 5, v + 32 * 5], Good a = true := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact good_iff.2 ⟨by omega, by omega, by omega⟩
  have hA : Agree M ρ [u + 32 * 5, v + 32 * 5] := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [hu 5 (by decide)]
      show rep x5 = rep (if u + 32 * 5 = u + 32 * 5 then x5 else y5); rw [if_pos rfl]
    · rw [hv 5 (by decide)]
      show rep y5 = rep (if v + 32 * 5 = u + 32 * 5 then x5 else y5); rw [if_neg (by omega)]
  have ok1 : (Ln.put scratch (.xor .one (.xor (.ld (u + 32 * 5)) (.ld (v + 32 * 5))))).ok
      [u + 32 * 5, v + 32 * 5] = true := by
    simp only [Ln.ok, Fx.reads, Fx.consts, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false, Bool.and_true, Bool.true_and,
      Bool.or_true, Bool.true_or]
    exact good_iff.2 ⟨by omega, s2, by omega⟩
  refine hoare_seq (ln_spec hR hfn hrank _ _ hS ok1 hA) (P3OrdinaryRun.hoare_ex fun G1 => ?_)
  intro s ⟨hs1, hA1, hF1⟩
  have hS1 : ∀ a ∈ (Ln.put scratch (.xor .one (.xor (.ld (u + 32 * 5)) (.ld (v + 32 * 5))))).out
      [u + 32 * 5, v + 32 * 5], Good a = true :=
    out_good (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (R := R) (w := w) _ _ hS ok1
  have ok2 : (Ln.put (scratch + 32) (.xor (.ld (u + 32 * 5)) (.ld (v + 32 * 5)))).ok
      ((Ln.put scratch (.xor .one (.xor (.ld (u + 32 * 5)) (.ld (v + 32 * 5))))).out [u + 32 * 5, v + 32 * 5]) = true := by
    simp only [Ln.ok, Ln.out, Fx.reads, Fx.consts, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false, Bool.and_true, Bool.true_and,
      Bool.or_true, Bool.true_or]
    exact good_iff.2 ⟨by omega, by omega, by omega⟩
  refine (hoare_seq (ln_spec hR hfn hrank _ _ hS1 ok2 hA1) (P3OrdinaryRun.hoare_ex fun G2 => ?_)) s hs1
  intro s ⟨hs2, hA2, hF2⟩
  have base := corr_base two_F x5 y5
  have hU5 : U.drop 5 = [x5] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
    show _ = [U.getD 5 zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hV5 : V.drop 5 = [y5] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
    show _ = [V.getD 5 zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have k2 : OKept scratch corr M G2 := fun q h1 h2 h3 h4 =>
    (hF2 q h1 fun a ha => by
      rw [show Ln.writes _ = [scratch + 32] from rfl, List.mem_singleton] at ha; subst ha; omega).trans
    (hF1 q h1 fun a ha => by
      rw [show Ln.writes _ = [scratch] from rfl, List.mem_singleton] at ha; subst ha; omega)
  let P : Nat → Frame.State → Prop := fun k s => ∃ G, Line w G [] s ∧
    (∀ e, e < 2 ^ (k + 1) → val G (srcOf scratch corr k + 32 * e) = rep (corrC (U.drop (5 - k)) (V.drop (5 - k)) e)) ∧
    OKept scratch corr M G
  have p0 : P 0 s := by
    refine ⟨G2, hs2, fun e he => ?_, k2⟩
    show val G2 (scratch + 32 * e) = _
    rw [show 5 - 0 = 5 from rfl, hU5, hV5]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · have := hA2 scratch (by simp [Ln.out])
      rw [Nat.mul_zero, Nat.add_zero, this, base.1]
      show rep (assign (assign ρ scratch _) (scratch + 32) _ scratch) = _
      unfold assign
      rw [if_neg (by omega), if_pos rfl]
      show rep (add one (add (if u + 32 * 5 = u + 32 * 5 then x5 else y5) (if v + 32 * 5 = u + 32 * 5 then x5 else y5))) = _
      rw [if_pos rfl, if_neg (by omega)]
    · have := hA2 (scratch + 32) (by simp [Ln.out])
      rw [Nat.mul_one, this, base.2]
      show rep (assign (assign ρ scratch _) (scratch + 32) _ (scratch + 32)) = _
      unfold assign
      rw [if_pos rfl]
      show rep (add (if u + 32 * 5 = scratch then _ else ρ (u + 32 * 5)) (if v + 32 * 5 = scratch then _ else ρ (v + 32 * 5))) = _
      rw [if_neg (by omega), if_neg (by omega)]
      show rep (add (if u + 32 * 5 = u + 32 * 5 then x5 else y5) (if v + 32 * 5 = u + 32 * 5 then x5 else y5)) = _
      rw [if_pos rfl, if_neg (by omega)]
  -- each stage doubles the table
  have step : ∀ k, 0 ≤ k → k < 0 + 5 → EvmHoare fns ctx rank hidden (P k) (P (k + 1)) R
      (stageS u v (srcOf scratch corr k) (dstOf scratch corr k) k (4 - k)) := fun k _ hk => by
    refine P3OrdinaryRun.hoare_ex fun G => ?_
    intro s ⟨hs, ht, hk'⟩
    have hp : 2 ^ (k + 1) ≤ 32 := by
      have : 2 ^ (k + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      exact this
    have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hfit : SFit (srcOf scratch corr k) (dstOf scratch corr k) k
        (corrC (U.drop (5 - k)) (V.drop (5 - k))) G := by
      refine ⟨?_, ?_, ?_, ?_, ht⟩
      · unfold srcOf; split <;> omega
      · unfold dstOf; split <;> omega
      · unfold srcOf dstOf
        rcases hpar with h | h
        · rw [if_pos h, if_pos h]; left; omega
        · rw [if_neg (by omega), if_neg (by omega)]
          right
          have : k = 1 ∨ k = 3 := by omega
          rcases this with rfl | rfl <;> simp at hp ⊢ <;> omega
      · unfold srcOf dstOf; constructor <;> split <;> omega
    have hx : val G (u + 32 * (4 - k)) = rep (U.getD (4 - k) zero) := by
      rw [val_congr fun q q1 q2 => hk' q (by omega) (by omega) (by omega) (by omega)]
      exact hu _ (by omega)
    have hy : val G (v + 32 * (4 - k)) = rep (V.getD (4 - k) zero) := by
      rw [val_congr fun q q1 q2 => hk' q (by omega) (by omega) (by omega) (by omega)]
      exact hv _ (by omega)
    refine hoare_weaken (fun _ h => h) (fun t ⟨G', ht', hev, hkept⟩ => ⟨G', ht', fun e he => ?_, fun q h1 h2 h3 h4 => ?_⟩)
      (fun _ h => h) (stage_spec _ _ k _ _ _ G hR hE hfn hrank hfit ⟨by omega, by omega, by omega⟩
        ⟨by omega, by omega, by omega⟩ (by omega) hx hy hk) s hs
    · have hsrc : srcOf scratch corr (k + 1) = dstOf scratch corr k := by
        unfold srcOf dstOf
        rcases hpar with h | h
        · rw [if_neg (by omega), if_pos h]
        · rw [if_pos (by omega), if_neg (by omega)]
      rw [hsrc, show 5 - (k + 1) = 4 - k by omega, drop_cons U hU k hk, drop_cons V hV k hk]
      have hlen : (U.drop (5 - k)).length = k + 1 := by rw [List.length_drop]; omega
      have hlenV : (U.drop (5 - k)).length = (V.drop (5 - k)).length := by
        rw [List.length_drop, List.length_drop]; omega
      obtain ⟨a, rfl | rfl⟩ : ∃ a, e = 2 * a ∨ e = 2 * a + 1 := ⟨e / 2, by omega⟩
      · have := (hev a (by omega)).1
        rw [show dstOf scratch corr k + 32 * (2 * a) = dstOf scratch corr k + 64 * a by omega, this, evenV_corr]
      · have := (hev a (by omega)).2
        rw [show dstOf scratch corr k + 32 * (2 * a + 1) = dstOf scratch corr k + 64 * a + 32 by omega, this,
          ← hlen, oddV_corr _ _ _ _]
    · rw [hkept q h1 h2 (by
        unfold dstOf
        rcases hpar with h | h
        · rw [if_pos h]; omega
        · rw [if_neg (by omega)]
          have : 64 * 2 ^ (k + 1) ≤ 32 * 32 := by
            have : k = 1 ∨ k = 3 := by omega
            rcases this with rfl | rfl <;> decide
          omega)]
      exact hk' q h1 h2 h3 h4
  have stages := P3EqTable.hoare_stages (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (R := R)
    P (fun k => stageS u v (srcOf scratch corr k) (dstOf scratch corr k) k (4 - k)) 5 0 step
  rw [← List.range_eq_range'] at stages
  refine hoare_weaken (fun _ h => h) (fun t ⟨G, ht, hv', hk'⟩ => ⟨G, ht, fun e he => ?_, hk'⟩) (fun _ h => h) stages s p0
  have := hv' e he
  rwa [show srcOf scratch corr (0 + 5) = corr from rfl, show 5 - (0 + 5) = 0 from rfl, List.drop_zero,
    List.drop_zero] at this

#assert_std_axioms evenV_corr oddV_corr sstep_spec shift_entry stage_spec shifts_spec

end Dreggference.Evm.P3RoundShifts

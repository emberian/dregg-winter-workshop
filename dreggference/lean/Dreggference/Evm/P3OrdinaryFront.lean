-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3WideRead
import Dreggference.Evm.P3OrdinaryTables

/-!
# From the inputs to the runs of the ordinary tape

`P3NativeOrdinary.progLayout` runs, before the tape's runs, the prefix (`bitWeights`), the two
halves of the nibble tables (`buildPart`) and the statement projection (`publicWords`).
`mid_spec` composes `prefix_spec`, `buildPart_spec` twice and `public_spec` with `projV_sel`:
from registers below `q = 2 + sb / 24` holding the inputs, it reaches `Pub`, every register
below `n0 + cut` holding its `den` value, for inputs `inp` whose projection registers
`q + i` hold the sum, over the bits `b` set in statement word `i`, of the bit weight registers
`bitReg p b`.
-/

namespace Dreggference.Evm.P3OrdinaryFront
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryProg
open Dreggference.Evm.P3OrdinaryPrefix (PreAt prefix_spec)
open Dreggference.Evm.P3OrdinaryNibble (Base buildPart_spec sel base ws)
open Dreggference.Evm.P3OrdinaryPublic
open Dreggference.Evm.P3OrdinaryTape (den regBase Program total total_range_succ)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_add)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
set_option autoImplicit false

/-! ## Packed sums -/

theorem rep_zero : rep (zero : F) = 0 := by decide

theorem rep_one : rep (one : F) = 1 := by decide

theorem sel_fun {ws ws' : Nat → Nat} : ∀ (n : Nat), (∀ k, k < n → ws k = ws' k) → ∀ e, sel ws n e = sel ws' n e
  | 0, _, _ => rfl
  | n + 1, h, e => by
    show sel ws n e ^^^ _ = sel ws' n e ^^^ _
    rw [sel_fun n (fun k hk => h k (by omega)) e, h n (by omega)]

/-- `sel` of packed words is the packed sum of the selected elements. -/
theorem sel_rep (d : Nat → F) (x : Nat) : ∀ n,
    sel (fun b => rep (d b)) n x =
      rep (total ((List.range n).map fun b => mul (bitVal (x.testBit b)) (d b)))
  | 0 => rep_zero.symm
  | n + 1 => by
    rw [total_range_succ, rep_add, ← sel_rep d x n]
    show sel _ n x ^^^ _ = _
    congr 1
    cases x.testBit n
    · simp only [bitVal, Bool.false_eq_true, ↓reduceIte, zero_mul, rep_zero]
    · simp only [bitVal, ↓reduceIte, LawfulCommRing.one_mul]

theorem den_input (n0 : Nat) (ops : Array (Bool × Nat × Nat)) (inp : Nat → F) {r : Nat} (h : r < n0) :
    den n0 ops inp r = inp r := by
  rw [den, if_pos h]

/-! ## The composition -/

/-- The register holding bit weight `b < 64`. -/
def bitReg (p : Program) (b : Nat) : Nat := if b < 32 then p.bits0 + b else p.bits1 + (b - 32)

section Mid
variable (p : Program) (n0 : Nat) (inp : Nat → F) (T : Nat → UInt8) (sb words : Nat) (xs : Nat → Nat)
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem reg_lt {r : Nat} (hr : r < 379) : regAt r + 32 ≤ 0x5000 := by unfold regAt regBase; omega

/-- **The front of the interpreter, after the inputs**: the prefix, both table halves and the
statement projection take registers below `q` holding the inputs to `Pub`. `wf` is
`P3OrdinaryDag.program_reads` and the build's `fitsOf`; `hcd`
is the call-data layout and `hproj` the meaning of the projection inputs, both discharged by
the caller's choice of `inp`. -/
theorem mid_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (wf : WF p n0 (2 + sb / 24)) (hn : n0 = 2 + sb / 24 + words)
    (htape : Holds T 0x30000 (bs (P3OrdinaryTape.encode p)))
    (hcd : ∀ i, i < words → Le8 ctx.calldata (sb + 8 * i) (xs i))
    (hproj : ∀ i, i < words → inp (2 + sb / 24 + i) =
      total ((List.range 64).map fun b => mul (bitVal ((xs i).testBit b)) (den n0 p.ops inp (bitReg p b))))
    (hfb : sb + 8 * words < 2 ^ 256) :
    EvmHoare fns ctx rank hidden
      (fun s => ∃ F, Line w F [] s ∧ Above T F ∧ ∀ r, r < 2 + sb / 24 → val F (regAt r) = rep (inp r))
      (fun s => ∃ F, Line w F [] s ∧ Pub p n0 inp T F) R
      (.seq (P3NativeOrdinary.bitWeights n0 (4 * p.cut)) (.seq (P3NativeOrdinary.buildPart p.bits0 0)
        (.seq (P3NativeOrdinary.buildPart p.bits1 1) (P3NativeOrdinary.publicWords sb (sb + 8 * words))))) := by
  obtain ⟨⟨hpre, hroom, hcut, hsz⟩, ⟨h0, hb1, hb0, hb1', _⟩, _⟩ := wf.all
  refine hoare_seq (prefix_spec p n0 (2 + sb / 24) inp T hR hE hfn hrank wf htape) ?_
  refine hoare_ex fun F1 => ?_
  intro s ⟨hs, pre⟩
  refine (hoare_seq (buildPart_spec F1 p.bits0 0 hR hE (by decide) (by omega)) ?_) s hs
  refine hoare_ex fun F2 => ?_
  intro s ⟨hs, b2⟩
  refine (hoare_seq (buildPart_spec F2 p.bits1 1 hR hE (by decide) (by omega)) ?_) s hs
  refine hoare_ex fun F3 => ?_
  intro s ⟨hs, b3⟩
  refine Tactics.hoare_weaken (fun _ h => h) (fun t ⟨F4, ht, hp⟩ => ⟨F4, ht, ?_⟩) (fun _ h => h)
    (public_spec F3 sb words hR hE (by omega) hfb) s hs
  have e0 : base 0 = 0x5000 := rfl
  have e1 : base 1 = 0x6000 := rfl
  -- bytes below the tables and from 0x7000 on are those after the prefix
  have f31 : ∀ k, 0x4e0 ≤ k → (k < 0x5000 ∨ 0x7000 ≤ k) → F3 k = F1 k := fun k h1 h2 => by
    rw [b3.frame k h1 (by rw [e1]; omega), b2.frame k h1 (by rw [e0]; omega)]
  have rq : regAt (2 + sb / 24 + words) ≤ 0x5000 := by have := reg_lt (r := n0) (by omega); subst hn; omega
  have bit (b : Nat) (hb : b < 64) : val F1 (regAt (bitReg p b)) = rep (den n0 p.ops inp (bitReg p b)) := by
    unfold bitReg; split
    · exact pre.regs _ (by omega) (by omega)
    · exact pre.regs _ (by omega) (by omega)
  have tabs : Tables F3 (fun b => rep (den n0 p.ops inp (bitReg p b))) := by
    intro j e hj he
    by_cases h8 : j < 8
    · have := b2.done j h8 e he
      rw [e0] at this
      rw [val_congr (G := F3) (F := F2) fun k k1 k2 => b3.frame k (by omega) (by rw [e1]; omega), this]
      refine sel_fun 4 (fun k hk => ?_) e
      show ws F1 p.bits0 j k = rep (den n0 p.ops inp (bitReg p (4 * j + k)))
      rw [← bit (4 * j + k) (by omega)]
      unfold bitReg ws; rw [if_pos (by omega), Nat.add_assoc]
    · have := b3.done (j - 8) (by omega) e he
      rw [e1, show 0x6000 + 512 * (j - 8) + 32 * e = 0x5000 + 512 * j + 32 * e by omega] at this
      rw [this]
      refine sel_fun 4 (fun k hk => ?_) e
      show ws F2 p.bits1 (j - 8) k = rep (den n0 p.ops inp (bitReg p (4 * j + k)))
      rw [← bit (4 * j + k) (by omega)]
      unfold bitReg ws; rw [if_neg (by omega)]
      have rr := reg_lt (r := p.bits1 + 4 * (j - 8) + k) (by omega)
      have := regAt_ge (p.bits1 + 4 * (j - 8) + k)
      rw [val_congr (G := F2) (F := F1) fun k' k1 k2 => b2.frame k' (by omega) (by rw [e0]; omega)]
      congr 2; omega
  refine ⟨fun k hk => ?_, fun r hr => ?_⟩
  · rw [hp.frame k (by omega) (by omega), f31 k (by omega) (by omega)]; exact pre.tape k hk
  · by_cases hq : 2 + sb / 24 ≤ r ∧ r < n0
    · have hi : r - (2 + sb / 24) < words := by omega
      have := hp.done _ hi
      rw [show 2 + sb / 24 + (r - (2 + sb / 24)) = r by omega] at this
      rw [this, projV_sel tabs (hcd _ hi), sel_rep (fun b => den n0 p.ops inp (bitReg p b)), ← hproj _ hi,
        show 2 + sb / 24 + (r - (2 + sb / 24)) = r by omega, den_input n0 p.ops inp hq.2]
    · have rr := reg_lt (r := r) (by omega)
      have := regAt_ge r
      rw [val_congr (G := F4) (F := F1) fun k k1 k2 => by
        rw [hp.frame k (by omega) (by unfold regAt regBase at *; omega), f31 k (by omega) (by omega)]]
      exact pre.regs r (by omega) (by omega)

end Mid

#assert_std_axioms mid_spec

/-! ## The scalar inputs -/

open Dreggference.Evm.P3OrdinaryNibble (putS ldS incS incS_run bump up_apart ltN_run)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3WideRead (Rows Limbs readV readF_run readV_eq init_spec hp hq)

theorem decode_eq (sb : Nat) : P3NativeOrdinary.decode sb =
    .seq (P3Wide.init 0x5000) (.seq (putS 8352 (EvmDsl.pushNat 0)) (.seq (putS 8384 (EvmDsl.pushNat 1))
      (.seq (putS 0x400 (EvmDsl.pushNat 0)) (.seq (putS 0x420 (EvmDsl.pushNat 8416))
        (.whileNz (EvmDsl.eLt (ldS 0x400) (EvmDsl.pushNat sb))
          (.seq (EvmDsl.mstore (ldS 0x420) (P3Wide.readF 0x5000 (ldS 0x400)))
            (.seq (incS 0x400 24) (incS 0x420 32)))))))) := rfl

theorem store_read_run (cd : Bytes) (G : Nat → UInt8) :
    prun cd (EvmDsl.mstore (ldS 0x420) (P3Wide.readF 0x5000 (ldS 0x400))) (G, []) =
      some (upd G (val G 0x420) (word (readV 0x5000 G (cdw cd (val G 0x400)))), []) := by
  simp only [EvmDsl.mstore, P3WideRead.prun_seqList, List.foldlM_cons, List.foldlM_nil, ldS, readF_run (T := 0x5000) (by decide) cd G (show 0x400 < 2 ^ 256 by decide),
    P3WideRead.bind_some', ldS_run' cd G 0x420]
  rfl

section Decode
variable (inp : Nat → F) (T : Nat → UInt8) (sb : Nat)
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- The decode loop after `i` scalars. -/
structure DecAt (G : Nat → UInt8) (i : Nat) : Prop where
  rows : Rows 0x5000 G
  tape : Above T G
  pos : val G 0x400 = 24 * i
  dst : val G 0x420 = regAt (2 + i)
  r0 : val G (regAt 0) = rep (inp 0)
  r1 : val G (regAt 1) = rep (inp 1)
  done : ∀ j, j < i → val G (regAt (2 + j)) = rep (inp (2 + j))
  hi : i ≤ sb / 24

theorem ap32 (H : Nat → UInt8) (a q v : Nat) (h : q + 32 ≤ a ∨ a + 32 ≤ q) : val (upd H a (word v)) q = val H q :=
  val_upd_apart _ _ (word_length _) h

theorem DecAt.next {G : Nat → UInt8} {i : Nat} (h : DecAt inp T sb G i) (hi : i < sb / 24)
    (hq : 2 + sb / 24 ≤ 379) :
    DecAt inp T sb (bump (bump (upd G (regAt (2 + i)) (word (rep (inp (2 + i))))) 0x400 24) 0x420 32) (i + 1) := by
  have rl := reg_lt (r := 2 + i) (by omega)
  have rg := regAt_ge (2 + i)
  have rl0 := reg_lt (r := 0) (by omega)
  have rg0 := regAt_ge 0
  have g400 : val (upd G (regAt (2 + i)) (word (rep (inp (2 + i))))) 0x400 = 24 * i := by rw [ap32 _ _ _ _ (by omega)]; exact h.pos
  have g420 : val (upd G (regAt (2 + i)) (word (rep (inp (2 + i))))) 0x420 = regAt (2 + i) := by rw [ap32 _ _ _ _ (by omega)]; exact h.dst
  have fr (k : Nat) (hk : k < 0x400 ∨ 0x440 ≤ k ∧ k < regAt (2 + i) ∨ regAt (2 + i) + 32 ≤ k) :
      bump (bump (upd G (regAt (2 + i)) (word (rep (inp (2 + i))))) 0x400 24) 0x420 32 k = G k := by
    unfold bump
    rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
  have vfr (q : Nat) (hk : q + 32 ≤ 0x400 ∨ 0x440 ≤ q ∧ q + 32 ≤ regAt (2 + i) ∨ regAt (2 + i) + 32 ≤ q) :
      val (bump (bump (upd G (regAt (2 + i)) (word (rep (inp (2 + i))))) 0x400 24) 0x420 32) q = val G q :=
    val_congr fun k k1 k2 => fr k (by omega)
  refine ⟨fun a e ha he => ?_, fun k hk => (fr k (by omega)).trans (h.tape k hk), ?_, ?_, ?_, ?_,
    fun j hj => ?_, by omega⟩
  · rw [P3WideRead.rowA] at *
    rw [vfr _ (by unfold regAt P3OrdinaryTape.regBase at *; omega)]; exact h.rows a e ha he
  · unfold bump
    rw [ap32 _ _ _ _ (by omega), val_word _ _ (Nat.mod_lt _ (by decide)), g400, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold bump
    rw [val_word _ _ (Nat.mod_lt _ (by decide)), ap32 _ _ _ _ (by omega), g420, Nat.mod_eq_of_lt (by omega)]
    unfold regAt; omega
  · rw [vfr _ (by unfold regAt P3OrdinaryTape.regBase at *; omega)]; exact h.r0
  · rw [vfr _ (by unfold regAt P3OrdinaryTape.regBase at *; omega)]; exact h.r1
  · by_cases ej : j = i
    · subst ej
      unfold bump
      rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega)]
      exact val_word _ _ (P3WideField.rep_lt _)
    · rw [vfr _ (by unfold regAt P3OrdinaryTape.regBase at *; omega)]; exact h.done j (by omega)

/-- The byte table survives the four stores of zero, one and the two cursors. -/
theorem decode_entry (h0 : inp 0 = zero) (h1 : inp 1 = one)
    {G1 : Nat → UInt8} (rows : Rows 0x5000 G1) (hT : Above T G1) :
    let G2 := upd (upd (upd (upd G1 8352 (word 0)) 8384 (word 1)) 1024 (word 0)) 1056 (word 8416)
    DecAt inp T sb G2 0 := by
  dsimp only
  let G2 := upd (upd (upd (upd G1 8352 (word 0)) 8384 (word 1)) 1024 (word 0)) 1056 (word 8416)
  have dec0 : DecAt inp T sb G2 0 := by
    have vfr (q : Nat) (hk : 8416 ≤ q) : val G2 q = val G1 q := by
      show val (upd _ _ _) _ = _
      rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega)]
    refine ⟨fun a e ha he => ?_, fun k hk => ?_, ?_, ?_, ?_, ?_, fun j hj => absurd hj (by omega), by omega⟩
    · rw [vfr _ (by unfold P3WideRead.rowA; omega)]; exact rows a e ha he
    · show upd _ _ _ k = _
      rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega),
        up_apart _ _ _ _ (by omega)]; exact hT k hk
    · show val (upd _ _ _) _ = _
      rw [ap32 _ _ _ _ (by omega), val_word _ _ (by decide)]
    · show val (upd _ _ _) _ = _
      rw [val_word _ _ (by decide)]; rfl
    · show val (upd _ _ _) _ = _
      rw [ap32 _ _ _ _ (by decide), ap32 _ _ _ _ (by decide), ap32 _ _ _ _ (by decide),
        show regAt 0 = 8352 from rfl, val_word _ _ (by decide), h0,
        rep_zero]
    · show val (upd _ _ _) _ = _
      rw [ap32 _ _ _ _ (by decide), ap32 _ _ _ _ (by decide), show regAt 1 = 8384 from rfl,
        val_word _ _ (by decide), h1, rep_one]
  exact dec0

/-- **The scalars**: `decode sb` builds the byte tables and puts zero, one and the `sb / 24`
field elements whose limbs the call data holds at `24 i` into registers `0`, `1` and `2 + i`. -/
theorem decode_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (h0 : inp 0 = zero) (h1 : inp 1 = one)
    (hl : ∀ i, i < sb / 24 → Limbs ctx.calldata (24 * i) (inp (2 + i))) (hsb : sb % 24 = 0)
    (hroom : 2 + sb / 24 ≤ 379) :
    EvmHoare fns ctx rank hidden (fun s => ∃ F, Line w F [] s ∧ Above T F)
      (fun s => ∃ F, Line w F [] s ∧ Above T F ∧ ∀ r, r < 2 + sb / 24 → val F (regAt r) = rep (inp r)) R
      (P3NativeOrdinary.decode sb) := by
  rw [decode_eq]
  refine hoare_ex fun F => ?_
  intro s ⟨hs, hT⟩
  refine (hoare_seq (init_spec (T := 0x5000) (by decide) hR hE F) ?_) s hs
  refine hoare_ex fun G1 => ?_
  intro s ⟨hs, rows, fr1⟩
  have hsbl : sb < 2 ^ 256 := by omega
  refine (hp hR (P3OrdinaryProg.put_run _ _ _ _ _) (hp hR (P3OrdinaryProg.put_run _ _ _ _ _)
    (hp hR (P3OrdinaryProg.put_run _ _ _ _ _) (hp hR (P3OrdinaryProg.put_run _ _ _ _ _) ?_)))) s hs
  simp only [show (8352 : Nat) % 2 ^ 256 = 8352 from rfl, show (8384 : Nat) % 2 ^ 256 = 8384 from rfl,
    show (1024 : Nat) % 2 ^ 256 = 1024 from rfl, show (1056 : Nat) % 2 ^ 256 = 1056 from rfl,
    show (0 : Nat) % 2 ^ 256 = 0 from rfl, show (1 : Nat) % 2 ^ 256 = 1 from rfl,
    show (8416 : Nat) % 2 ^ 256 = 8416 from rfl]
  let G2 := upd (upd (upd (upd G1 8352 (word 0)) 8384 (word 1)) 1024 (word 0)) 1056 (word 8416)
  have dec0 := decode_entry inp T sb h0 h1 rows (hT.step fun k hk => fr1 k (by omega))
  have loop : EvmHoare fns ctx rank hidden (fun s => ∃ G i, Line w G [] s ∧ DecAt inp T sb G i)
      (fun s => ∃ G, Line w G [] s ∧ DecAt inp T sb G (sb / 24)) R
      (.whileNz (EvmDsl.eLt (ldS 0x400) (EvmDsl.pushNat sb))
        (.seq (EvmDsl.mstore (ldS 0x420) (P3Wide.readF 0x5000 (ldS 0x400))) (.seq (incS 0x400 24) (incS 0x420 32)))) := by
    refine hoare_while hR hE (Ib := fun s => ∃ G i, Line w G [] s ∧ DecAt inp T sb G i ∧ i < sb / 24)
      (fun s t' ⟨G, i, hs, ha⟩ k e => ⟨G, i, line_stable w G _ s t' hs k e, ha⟩) ?_ ?_
    · refine hoare_ex fun G => hoare_ex fun i => ?_
      intro s ⟨hs, hd⟩
      have := hd.hi
      refine P3OrdinaryNibble.cond_branch hR (ltN_run ctx.calldata G 0x400 sb (by decide) hsbl)
        (fun hc t ht => ⟨G, i, ht, hd, ?_⟩) (fun hc t ht => ⟨G, ht, ?_⟩) s hs
      · rw [hd.pos] at hc
        exact Classical.byContradiction fun hn => hc (by rw [if_neg (by omega)])
      · rw [hd.pos] at hc
        have : i = sb / 24 := Classical.byContradiction fun hn => by
          rw [if_pos (by omega)] at hc; exact absurd hc (by decide)
        subst this; exact hd
    · refine hoare_ex fun G => hoare_ex fun i => ?_
      intro s ⟨hs, hd, hi⟩
      have hr := readV_eq (by decide) hd.rows (hl i hi)
      have e1 := store_read_run ctx.calldata G
      rw [hd.pos, hd.dst, hr] at e1
      exact hp hR e1 (hp hR (incS_run _ _ _ _ (by decide) []) (hq hR (incS_run _ _ _ _ (by decide) [])
        fun t ht => ⟨_, i + 1, ht, hd.next inp T sb hi hroom⟩)) s hs
  refine Tactics.hoare_weaken (fun t ht => ⟨G2, 0, ht, dec0⟩) (fun t ⟨G, ht, hd⟩ => ⟨G, ht, hd.tape, fun r hr => ?_⟩)
    (fun _ h => h) loop
  rcases r with _ | _ | r
  · exact hd.r0
  · exact hd.r1
  · have := hd.done r (by omega); rwa [show 2 + r = r + 1 + 1 by omega] at this

#assert_std_axioms decode_entry decode_spec

end Decode


/-! ## From the fetched tape to the return -/

section Assoc
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}

theorem eval_assoc (a b c : EvmStmt) (s : Frame.State) :
    evalStmt fns ctx rank (.seq (.seq a b) c) hidden s = evalStmt fns ctx rank (.seq a (.seq b c)) hidden s := by
  simp only [evalStmt]
  cases evalStmt fns ctx rank a hidden s <;> rfl

theorem eval_right (a : EvmStmt) {X Y : EvmStmt} (e : ∀ s, evalStmt fns ctx rank X hidden s = evalStmt fns ctx rank Y hidden s)
    (s : Frame.State) :
    evalStmt fns ctx rank (.seq a X) hidden s = evalStmt fns ctx rank (.seq a Y) hidden s := by
  simp only [evalStmt]
  cases evalStmt fns ctx rank a hidden s with
  | halt o => rfl
  | cont t => exact e t

theorem eval_seq4 (a b c d k : EvmStmt) (s : Frame.State) :
    evalStmt fns ctx rank (.seq (.seq a (.seq b (.seq c d))) k) hidden s =
      evalStmt fns ctx rank (.seq a (.seq b (.seq c (.seq d k)))) hidden s := by
  rw [eval_assoc, eval_right a (eval_assoc b (.seq c d) k),
    eval_right a (eval_right b (eval_assoc c d k))]

theorem hoare_of_eval {P Q : Frame.State → Prop} {R : Except Fault Frame.Exit → Prop} {X Y : EvmStmt}
    (e : ∀ s, evalStmt fns ctx rank X hidden s = evalStmt fns ctx rank Y hidden s)
    (h : EvmHoare fns ctx rank hidden P Q R X) : EvmHoare fns ctx rank hidden P Q R Y := by
  intro s hs; rw [← e s]; exact h s hs

end Assoc

section After
variable (p : Program) (n0 : Nat) (inp : Nat → F) (T : Nat → UInt8) (sb words : Nat) (xs : Nat → Nat)
variable {ctx : CallContext} {w : World}

theorem rest3_eq (addr : Nat) : rest 3 (P3NativeOrdinary.progLayout addr (P3OrdinaryTape.planOf n0 p) sb (sb + 8 * words)).main =
    .seq (P3NativeOrdinary.decode sb) (.seq (P3NativeOrdinary.bitWeights n0 (4 * p.cut))
      (.seq (P3NativeOrdinary.buildPart p.bits0 0) (.seq (P3NativeOrdinary.buildPart p.bits1 1)
        (.seq (P3NativeOrdinary.publicWords sb (sb + 8 * words))
          (rest 8 (P3NativeOrdinary.progLayout addr (P3OrdinaryTape.planOf n0 p) sb (sb + 8 * words)).main))))) := rfl

/-- **The interpreter after the tape is fetched.** From memory whose bytes from `0x30000` on hold
`encode p`, the rest of `progLayout` returns the packed words of `den` at the constant and matrix
registers, for the inputs `inp`: zero and one, the field elements whose limbs the call data holds
(`hl`), and at each projection register the sum over the bits of statement word `i` (call-data
bytes `sb + 8 i`, `hcd`) of `den` at the bit-weight registers (`hproj`). Partial correctness: any
exceptional halt is allowed. `wf` is `program_reads` and the build's `fitsOf`, which also places
the constant and matrix registers among the program's. -/
theorem after_fetch (addr : Nat) (wf : WF p n0 (2 + sb / 24)) (hn : n0 = 2 + sb / 24 + words)
    (htape : Holds T 0x30000 (bs (P3OrdinaryTape.encode p))) (hsb : sb % 24 = 0)
    (h0 : inp 0 = zero) (h1 : inp 1 = one)
    (hl : ∀ i, i < sb / 24 → Limbs ctx.calldata (24 * i) (inp (2 + i)))
    (hcd : ∀ i, i < words → Le8 ctx.calldata (sb + 8 * i) (xs i))
    (hproj : ∀ i, i < words → inp (2 + sb / 24 + i) =
      total ((List.range 64).map fun b => mul (bitVal ((xs i).testBit b)) (den n0 p.ops inp (bitReg p b))))
    (hfb : sb + 8 * words < 2 ^ 256) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => ∃ F, Line w F [] s ∧ Above T F) (fun _ => False)
      (Returns (P3WideTimes.word (rep (den n0 p.ops inp p.constant)) ++
        P3WideTimes.word (rep (den n0 p.ops inp p.matrix))))
      (rest 3 (P3NativeOrdinary.progLayout addr (P3OrdinaryTape.planOf n0 p) sb (sb + 8 * words)).main) := by
  have hR := returns_haltOk (P3WideTimes.word (rep (den n0 p.ops inp p.constant)) ++
    P3WideTimes.word (rep (den n0 p.ops inp p.matrix)))
  have hE := returns_error (P3WideTimes.word (rep (den n0 p.ops inp p.constant)) ++
    P3WideTimes.word (rep (den n0 p.ops inp p.matrix)))
  have hpre := wf.bounds.1
  obtain ⟨_, _, _, _, hc, hm⟩ := wf.all.2.1
  rw [rest3_eq]
  refine hoare_seq (decode_spec inp T sb hR hE h0 h1 hl hsb (by omega)) (hoare_of_eval (eval_seq4 _ _ _ _ _) ?_)
  exact hoare_seq (mid_spec p n0 inp T sb words xs hR hE P3WideTimes.fns_zero (by decide) wf hn htape hcd hproj hfb)
    (from_pub p n0 inp T wf hc hm htape addr sb (sb + 8 * words))

#assert_std_axioms after_fetch

end After

end Dreggference.Evm.P3OrdinaryFront

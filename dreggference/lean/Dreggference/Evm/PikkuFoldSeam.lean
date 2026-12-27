-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldVerifier
import Dreggference.Evm.EvmStraight

/-!
# What a `true` from the PikkuFold EVM verifier says about its call data

`pikkuFoldVerifierProg` answers `verifyReceipt(bytes32 vkDigest, bytes32 statementsRoot, bytes proof)`
(and `verifyPikkuFold`, the same body) with one ABI word. A rejected proof either reverts (a
malformed ABI frame, a nonzero call value) or returns the zero word (`pkfReturnFalse`).

This module gives `pkfReceiptHead`, the verifier's calldata guards, their meaning under Jaune's
semantics, and carries it through the compiled bytes: when a frame running the compiled
`pikkuFoldVerifierProg` on call data `cd` with one of the two selectors *finishes* with any nonzero
output byte, then some rank `kappa` makes the header fields decoded from `cd` satisfy the header
conjuncts of `PkfkWireAcceptance.accepted`:

`vkDigest ≠ 0`, `statementsRoot ≠ 0`, `projMode ≤ 1`, `1 ≤ vRings ≤ 20`, `kappa` the sound rank of
`vRings`, the exact envelope length, `epoch = 0`, `rejNonce < 64`, `0 < bFresh ≤ bFreshMax` and the
header binding to `statementsRoot`.

The fields are read from `cd` (`pkfDecode`), not supplied by the caller. The remaining four fields
of `PkfkWireAcceptance` (limb canonicality, the JL norm, the sumcheck and the spectral bound) are
computed by `pkfReceiptBody`; `pkfDecode` takes them as arguments and `headerAccepted` does not
read them.

Partial correctness: any exceptional halt (out of gas, ...) and any revert is allowed.
-/

namespace Dreggference.Evm.PikkuFoldSeam
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Straight
open Dreggference.Evm.ViewCall (HaltOk rd upd rd_upd_same Keep)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip IsRevertOrHalt revertErr_halts)
set_option autoImplicit false

/-! ## Words in memory -/

/-- The 32 bytes `MSTORE` writes for the natural `v`. -/
def word (v : Nat) : List UInt8 := (Nat.toU256 v).toBytes

theorem word_length (v : Nat) : (word v).length = 32 := rfl

theorem toNat_word {v : Nat} (hv : v < 2 ^ 256) : Bytes.toNat (word v) = v := by
  rw [← Sym.Bytes.toU256_toNat _ (by rw [word_length]), word, U256.toU256_toBytes,
    U256.toNat_toU256_of_lt hv]

/-- The word `MLOAD` reads at `a`. -/
def val (F : Nat → UInt8) (a : Nat) : Nat := Bytes.toNat (rd F a 32)

theorem rd_length (F : Nat → UInt8) (a n : Nat) : (rd F a n).length = n := by simp [rd]

theorem val_lt (F : Nat → UInt8) (a : Nat) : val F a < 2 ^ 256 := by
  have := Bytes.toNat_lt (rd F a 32)
  rwa [rd_length] at this

theorem rd_upd_apart (F : Nat → UInt8) (i j n : Nat) (bs : List UInt8)
    (h : j + n ≤ i ∨ i + bs.length ≤ j) : rd (upd F i bs) j n = rd F j n := by
  unfold rd upd
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [ite_eq_right (by omega)]

theorem val_word (F : Nat → UInt8) (i : Nat) {v : Nat} (hv : v < 2 ^ 256) :
    val (upd F i (word v)) i = v := by
  rw [val, show (32 : Nat) = (word v).length from rfl, rd_upd_same, toNat_word hv]

theorem val_upd_apart (F : Nat → UInt8) {a b : Nat} (bs : List UInt8) (hb : bs.length = 32)
    (h : b + 32 ≤ a ∨ a + 32 ≤ b) : val (upd F a bs) b = val F b := by
  rw [val, val, rd_upd_apart _ _ _ _ _ (by rw [hb]; exact h)]

theorem val_congr {F G : Nat → UInt8} {q : Nat} (h : ∀ k, q ≤ k → k < q + 32 → G k = F k) :
    val G q = val F q := by
  unfold val rd
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact h _ (by omega) (by omega)

theorem upd_apart (F : Nat → UInt8) (i : Nat) (bs : List UInt8) {k : Nat}
    (h : k < i ∨ i + bs.length ≤ k) : upd F i bs k = F k := by
  unfold upd; rw [ite_eq_right (by omega)]

/-! ## The variables

`setVar i` and `getVar i` use the word at `32 i`; every variable index of the verifier is below
48 and every buffer it writes starts at `0x600` or above. -/

/-- The first 48 words of memory are `v`. -/
def Vars (F : Nat → UInt8) (v : Nat → Nat) : Prop := ∀ i, i < 48 → val F (32 * i) = v i

theorem Vars.read (F : Nat → UInt8) : Vars F (fun i => val F (32*i)) :=
  fun _ _ => rfl

/-- `v` with variable `i` set to `x`. -/
def setv (v : Nat → Nat) (i x : Nat) : Nat → Nat := fun j => if j = i then x else v j

theorem setv_same (v : Nat → Nat) (i x : Nat) : setv v i x i = x := by simp [setv]
theorem setv_ne (v : Nat → Nat) {i j : Nat} (x : Nat) (h : j ≠ i) : setv v i x j = v j := by
  simp [setv, h]

theorem Vars.lt {F : Nat → UInt8} {v : Nat → Nat} (h : Vars F v) {i : Nat} (hi : i < 48) :
    v i < 2 ^ 256 := h i hi ▸ val_lt F _

theorem Vars.set {F : Nat → UInt8} {v : Nat → Nat} (h : Vars F v) {i : Nat} (hi : i < 48) {x : Nat}
    (hx : x < 2 ^ 256) : Vars (upd F (32 * i) (word x)) (setv v i x) := fun j hj => by
  unfold setv
  by_cases e : j = i
  · subst e; simp only [↓reduceIte]; exact val_word F _ hx
  · simp only [e, ↓reduceIte]
    rw [val_upd_apart _ _ (word_length x) (by omega), h j hj]

theorem Vars.high {F G : Nat → UInt8} {v : Nat → Nat} (h : Vars F v)
    (e : ∀ k, k < 0x600 → G k = F k) : Vars G v := fun i hi => by
  rw [← h i hi]; exact val_congr fun k _ hk => e k (by omega)

theorem Vars.upd {F : Nat → UInt8} {v : Nat → Nat} (h : Vars F v) {b : Nat} (hb : 0x600 ≤ b)
    (bs : List UInt8) : Vars (upd F b bs) v :=
  h.high fun k hk => upd_apart F b bs (.inl (by omega))

/-- A frame state whose variables are `v`, with an empty local stack. -/
def Rel (w : World) (v : Nat → Nat) (s : Frame.State) : Prop := ∃ F, Vars F v ∧ Line w F [] s

theorem rel_stable (w : World) (v : Nat → Nat) : Stable (Rel w v) :=
  fun _ _ ⟨F, hv, hs⟩ k e => ⟨F, hv, line_stable w F [] _ _ hs k e⟩

/-! ## What a run may end with -/

/-- A return whose output has a nonzero byte. -/
def TrueOut (o : Bytes) : Prop := ∃ b ∈ o, b ≠ 0

/-- An exit that finishes with a nonzero output only when `C` holds. -/
def Accepts (C : Prop) : Except Fault Frame.Exit → Prop
  | .ok (.finished o _) => TrueOut o → C
  | _ => True

theorem accepts_haltOk (C : Prop) : HaltOk (Accepts C) := fun _ _ => trivial

theorem accepts_rev (C : Prop) (o : Except Fault Frame.Exit) (h : IsRevertOrHalt o) : Accepts C o := by
  match o, h with
  | .ok (.reverted _ _), _ => trivial
  | .ok (.halted _ _), _ => trivial

theorem accepts_err (C : Prop) (e : Fault) : Accepts C (.error e) := trivial

theorem accepts_zero (C : Prop) {o : Bytes} (ho : ∀ b ∈ o, b = 0) (t : Frame.State) :
    Accepts C (.ok (.finished o t)) := fun ⟨b, hb, hne⟩ => absurd (ho b hb) hne

theorem accepts_of (C : Prop) (hC : C) (o : Except Fault Frame.Exit) : Accepts C o := by
  match o with
  | .ok (.finished _ _) => exact fun _ => hC
  | .ok (.reverted _ _) => trivial
  | .ok (.halted _ _) => trivial
  | .error _ => trivial

/-- Exits that `Accepts` allows for every `C`: reverts, exceptional halts, faults, zero outputs. -/
structure Rejects (R : Except Fault Frame.Exit → Prop) : Prop where
  halt : HaltOk R
  rev : ∀ o, IsRevertOrHalt o → R o
  err : ∀ e, R (.error e)
  zero : ∀ (o : Bytes) (t : Frame.State), (∀ b ∈ o, b = 0) → R (.ok (.finished o t))

theorem rejects_accepts (C : Prop) : Rejects (Accepts C) :=
  ⟨accepts_haltOk C, accepts_rev C, accepts_err C, fun _ t ho => accepts_zero C ho t⟩

/-! ## Hoare rules over the variables -/

section Rules
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem hoare_false (stmt : EvmStmt) {Q : Frame.State → Prop} :
    EvmHoare fns ctx rank hidden (fun _ => False) Q R stmt := fun _ h => h.elim

/-- A pure fact rides along any statement. -/
theorem hoare_pure {C : Prop} {P Q : Frame.State → Prop} {stmt : EvmStmt}
    (h : EvmHoare fns ctx rank hidden P Q R stmt) :
    EvmHoare fns ctx rank hidden (fun s => C ∧ P s) (fun s => C ∧ Q s) R stmt := by
  intro s ⟨hc, hs⟩
  have := h s hs
  cases e : evalStmt fns ctx rank stmt hidden s with
  | cont t => rw [e] at this; exact ⟨hc, this⟩
  | halt o => rw [e] at this; exact this

/-- Under a pure hypothesis. -/
theorem hoare_assume {C : Prop} {P Q : Frame.State → Prop} {stmt : EvmStmt}
    (h : C → EvmHoare fns ctx rank hidden P Q R stmt) :
    EvmHoare fns ctx rank hidden (fun s => C ∧ P s) Q R stmt :=
  fun s ⟨hc, hs⟩ => h hc s hs

theorem branch_line {F : Nat → UInt8} {c : Nat} {Ib Q : Frame.State → Prop}
    (hb : c ≠ 0 → ∀ t, Line w F [] t → Ib t) (hq : c = 0 → ∀ t, Line w F [] t → Q t)
    {s : Frame.State} (hs : Line w F [c] s) : Branch Ib Q s := by
  obtain ⟨x, rest, hl, hx, hr⟩ := map_cons1 hs.2.2
  have hr' : rest = [] := List.map_eq_nil_iff.mp hr
  subst hr'
  refine ⟨x, [], hl, fun t k e => ⟨fun hc => hb ?_ t ?_, fun hc => hq ?_ t ?_⟩⟩
  · intro h0; apply hc; apply U256.toNat_inj; rw [hx, h0]; rfl
  · exact ⟨k.1.trans hs.1, k.2.trans hs.2.1, by rw [e]; rfl⟩
  · rw [← hx, hc]; rfl
  · exact ⟨k.1.trans hs.1, k.2.trans hs.2.1, by rw [e]; rfl⟩

/-- `setVar i e` for an expression `e` that reads to `x`. -/
theorem set_spec (hR : HaltOk R) {v : Nat → Nat} {i : Nat} (hi : i < 48) {e : EvmStmt} {x : Nat}
    (hx : x < 2 ^ 256) (he : ∀ F, Vars F v → prun ctx.calldata e (F, []) = some (F, [x])) :
    EvmHoare fns ctx rank hidden (Rel w v) (Rel w (setv v i x)) R (setVar i e) := by
  intro s ⟨F, hv, hs⟩
  have hrun : prun ctx.calldata (setVar i e) (F, []) = some (upd F (32 * i) (word x), []) := by
    simp only [setVar, mstore, seqList, prun, he F hv, Option.bind_some, prun_pushNat, varAddr]
    rw [Nat.mod_eq_of_lt (show 32 * i < 2 ^ 256 by omega)]
    rfl
  exact hoare_weaken (fun _ h => h) (fun t ht => ⟨_, hv.set hi hx, ht⟩) (fun _ h => h)
    (prun_sound hR _ hrun) s hs

/-- A statement that writes only at `0x600` and above. -/
theorem high_spec (hR : HaltOk R) {v : Nat → Nat} {S : EvmStmt}
    (h : ∀ F, Vars F v → ∃ G, prun ctx.calldata S (F, []) = some (G, []) ∧ ∀ k, k < 0x600 → G k = F k) :
    EvmHoare fns ctx rank hidden (Rel w v) (Rel w v) R S := by
  intro s ⟨F, hv, hs⟩
  obtain ⟨G, hrun, hG⟩ := h F hv
  exact hoare_weaken (fun _ h => h) (fun t ht => ⟨G, hv.high hG, ht⟩) (fun _ h => h)
    (prun_sound hR _ hrun) s hs

/-- `require cond`, for a condition that leaves `c` and keeps memory: it reverts, or `c ≠ 0`
and nothing changed. -/
theorem require_hoare (hR : Rejects R) {v : Nat → Nat} {cond : EvmStmt} {c : Nat} (err : String)
    (hc : ∀ F, Vars F v → EvmHoare fns ctx rank hidden (Line w F []) (Line w F [c]) R cond) :
    EvmHoare fns ctx rank hidden (Rel w v) (fun s => c ≠ 0 ∧ Rel w v s) R (require cond err) := by
  intro s ⟨F, hv, hs⟩
  have hQ : Stable (fun s => c ≠ 0 ∧ Rel w v s) :=
    fun _ _ ⟨h1, h2⟩ k e => ⟨h1, rel_stable w v _ _ h2 k e⟩
  refine hoare_seq (M := Branch (fun t => c ≠ 0 ∧ Rel w v t) (fun _ => True))
    (hoare_weaken (fun _ h => h) (fun t ht => branch_line (fun h0 t ht => ⟨h0, F, hv, ht⟩)
      (fun _ _ _ => trivial) ht) (fun _ h => h) (hc F hv))
    (hoare_if hR.halt hQ (hoare_skip fun _ h => h)
      (hoare_weaken (fun _ _ => trivial) (fun _ h => h.elim) (fun o h => hR.rev o h)
        (revertErr_halts fns ctx rank hidden err))) s hs

theorem require_spec (hR : Rejects R) {v : Nat → Nat} {cond : EvmStmt} {c : Nat} (err : String)
    (hc : ∀ F, Vars F v → prun ctx.calldata cond (F, []) = some (F, [c])) :
    EvmHoare fns ctx rank hidden (Rel w v) (fun s => c ≠ 0 ∧ Rel w v s) R (require cond err) :=
  require_hoare hR err fun F hv => prun_sound hR.halt _ (hc F hv)

/-- `require (CALLVALUE == 0)`. -/
theorem require_novalue (hR : Rejects R) {v : Nat → Nat} (err : String) :
    EvmHoare fns ctx rank hidden (Rel w v) (Rel w v) R (require (eIsZero eCallvalue) err) :=
  hoare_weaken (fun _ h => h) (fun _ h => h.2) (fun _ h => h)
    (require_hoare (c := if ctx.value.toNat = 0 then 1 else 0) hR err fun F _ =>
      hoare_seq (line_callvalue_eq hR.halt [])
        (prun_sound hR.halt (.prim (.coreOp 0x15)) (F := F) (st := [ctx.value.toNat])
          (σ := (F, [if ctx.value.toNat = 0 then 1 else 0])) rfl))

/-- `returnWords [0]` halts, with 32 zero bytes when it returns. -/
theorem returnFalse_spec (hR : Rejects R) {Q : Frame.State → Prop} (F : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w F []) Q R pkfReturnFalse := by
  have h1 : prun ctx.calldata (mstore (pushNat (0x0c00 + 32 * 0)) (pushNat 0)) (F, []) =
      some (upd F 0xc00 (word 0), []) := rfl
  have h2 : prun ctx.calldata (pushNat 32) (upd F 0xc00 (word 0), []) =
      some (upd F 0xc00 (word 0), [32]) := rfl
  have h3 : prun ctx.calldata (pushNat 0x0c00) (upd F 0xc00 (word 0), [32]) =
      some (upd F 0xc00 (word 0), [0xc00, 32]) := rfl
  show EvmHoare _ _ _ _ _ _ _ (.seq (mstore (pushNat (0x0c00 + 32 * 0)) (pushNat 0))
    (.seq (pushNat 32) (.seq (pushNat 0x0c00) (.halt .returnOp))))
  refine hoare_seq (prun_sound hR.halt _ h1) (hoare_seq (prun_sound hR.halt _ h2)
    (hoare_seq (prun_sound hR.halt _ h3) (Tactics.hoare_halt fun s hs => ?_)))
  obtain ⟨xa, xn, rest, hl, ha, hn, hr⟩ := map_cons2 hs.2.2
  have hp : (padHiddenStack hidden s).machine.stack = xa :: xn :: (rest ++ List.replicate hidden 0) := by
    rw [pad_stack, hl]; rfl
  dsimp only [evalHaltOp, Jaune.HaltOp.step, Jaune.Frame.Exit.catchHalt, bind, Except.bind, pure,
    Except.pure]
  rw [show (padHiddenStack hidden s).popToNat = .ok (xa.toNat, (padHiddenStack hidden s).withMachine
    { (padHiddenStack hidden s).machine with stack := xn :: (rest ++ List.replicate hidden 0) }) by
    simp only [Frame.State.popToNat, Frame.State.liftMachineValue, Machine.popToNat, Machine.pop, hp]]
  dsimp only
  rw [show Frame.State.popToNat ((padHiddenStack hidden s).withMachine
    { (padHiddenStack hidden s).machine with stack := xn :: (rest ++ List.replicate hidden 0) }) =
      .ok (xn.toNat, (padHiddenStack hidden s).withMachine
        { (padHiddenStack hidden s).machine with stack := rest ++ List.replicate hidden 0 }) by
    simp only [Frame.State.popToNat, Frame.State.liftMachineValue, Machine.popToNat, Machine.pop]; rfl]
  dsimp only
  generalize hv : Frame.State.chargeGas _ _ = cg
  cases cg with
  | error e => obtain ⟨r, t⟩ := e; exact hR.halt _ _
  | ok u =>
    dsimp only
    refine hR.zero _ _ ?_
    have hm : u.machine.memory = s.machine.memory := by
      unfold Frame.State.chargeGas Frame.State.liftMachine Machine.chargeGas at hv
      split at hv
      · cases hv
      · rename_i m hc
        cases hv
        split at hc
        · cases hc
        · cases hc; rfl
    have : (u.readMemory xa.toNat xn.toNat).1 = word 0 := by
      show (u.machine.memory.read xa.toNat xn.toNat).1 = _
      rw [ViewCall.read_rd, hm, ha, hn, show mb s.machine.memory = _ from hs.2.1]
      exact rd_upd_same F 0xc00 (word 0)
    rw [this]
    decide

/-- `whenDo cond pkfReturnFalse`: it returns the zero word, or `c = 0` and nothing changed. -/
theorem guard_spec (hR : Rejects R) {v : Nat → Nat} {cond : EvmStmt} {c : Nat}
    (hc : ∀ F, Vars F v → prun ctx.calldata cond (F, []) = some (F, [c])) :
    EvmHoare fns ctx rank hidden (Rel w v) (fun s => c = 0 ∧ Rel w v s) R
      (whenDo cond pkfReturnFalse) := by
  intro s ⟨F, hv, hs⟩
  have hQ : Stable (fun s => c = 0 ∧ Rel w v s) :=
    fun _ _ ⟨h1, h2⟩ k e => ⟨h1, rel_stable w v _ _ h2 k e⟩
  refine hoare_seq (M := Branch (Line w F []) (fun t => c = 0 ∧ Rel w v t))
    (hoare_weaken (fun _ h => h) (fun t ht => branch_line (fun _ t ht => ht)
      (fun h0 t ht => ⟨h0, F, hv, ht⟩) ht) (fun _ h => h) (prun_sound hR.halt _ (hc F hv)))
    (hoare_if hR.halt hQ (returnFalse_spec hR F) (hoare_skip fun _ h => h)) s hs

end Rules

/-! ## Booleans as words -/

theorem ite01_eq_zero (p : Prop) [Decidable p] : ((if p then 1 else 0 : Nat) = 0) ↔ ¬ p := by
  by_cases h : p <;> simp [h]

theorem ite01_ne_zero (p : Prop) [Decidable p] : ((if p then 1 else 0 : Nat) ≠ 0) ↔ p := by
  by_cases h : p <;> simp [h]

theorem iszero01 (p : Prop) [Decidable p] :
    (if (if p then 1 else 0 : Nat) = 0 then 1 else 0 : Nat) = if ¬ p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem and01 (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : Nat) &&& (if q then 1 else 0)) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem or01 (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : Nat) ||| (if q then 1 else 0)) = if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-! ## Word operations as the interpreter computes them -/

/-- `LT`. -/
def wlt (a b : Nat) : Nat := if a < b then 1 else 0
/-- `GT`. -/
def wgt (a b : Nat) : Nat := if b < a then 1 else 0
/-- `EQ`. -/
def weq (a b : Nat) : Nat := if a = b then 1 else 0
/-- `ISZERO`. -/
def wz (a : Nat) : Nat := if a = 0 then 1 else 0
/-- `ADD`. -/
def wadd (a b : Nat) : Nat := (a + b) % 2 ^ 256
/-- `MUL`. -/
def wmul (a b : Nat) : Nat := (a * b) % 2 ^ 256

theorem wz_wlt (a b : Nat) : wz (wlt a b) = if b ≤ a then 1 else 0 := by
  unfold wz wlt; by_cases h : a < b <;> simp [h] <;> omega
theorem wz_wgt (a b : Nat) : wz (wgt a b) = if a ≤ b then 1 else 0 := by
  unfold wz wgt; by_cases h : b < a <;> simp [h] <;> omega
theorem wz_weq (a b : Nat) : wz (weq a b) = if a ≠ b then 1 else 0 := by
  unfold wz weq; by_cases h : a = b <;> simp [h]
theorem wz_eq (a : Nat) : wz a = if a = 0 then 1 else 0 := rfl
theorem wlt_eq (a b : Nat) : wlt a b = if a < b then 1 else 0 := rfl
theorem wgt_eq (a b : Nat) : wgt a b = if b < a then 1 else 0 := rfl
theorem weq_eq (a b : Nat) : weq a b = if a = b then 1 else 0 := rfl

theorem wadd_small {a b : Nat} (h : a + b < 2 ^ 256) : wadd a b = a + b := Nat.mod_eq_of_lt h
theorem wmul_small {a b : Nat} (h : a * b < 2 ^ 256) : wmul a b = a * b := Nat.mod_eq_of_lt h

/-- Turns a word condition built from comparisons, `AND` and `OR` into a proposition. -/
theorem cond01 {p : Prop} [Decidable p] : ((if p then 1 else 0 : Nat) ≠ 0) ↔ p := ite01_ne_zero p

/-! ## Rules over a set of variable assignments -/

/-- Some variables `v` satisfying `P`, with an empty local stack. -/
def St (w : World) (P : (Nat → Nat) → Prop) (s : Frame.State) : Prop := ∃ v, P v ∧ Rel w v s

/-- Receipt dispatch reads the incoming memory as it stands. Only the stack must be empty. -/
theorem st_entry (s : Frame.State) (empty : s.machine.stack = []) :
    St s.world (fun _ => True) s :=
  ⟨fun i => val (mb s.machine.memory) (32*i), trivial, mb s.machine.memory, Vars.read _, rfl, rfl, by rw [empty]; rfl⟩

theorem st_stable (w : World) (P : (Nat → Nat) → Prop) : Stable (St w P) :=
  fun _ _ ⟨v, hp, h⟩ k e => ⟨v, hp, rel_stable w v _ _ h k e⟩

section StRules
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem st_weaken {P Q : (Nat → Nat) → Prop} (h : ∀ v, P v → Q v) (s : Frame.State) :
    St w P s → St w Q s := fun ⟨v, hp, hr⟩ => ⟨v, h v hp, hr⟩

theorem set_st (hR : HaltOk R) {P Q : (Nat → Nat) → Prop} {i : Nat} (hi : i < 48) {e : EvmStmt}
    (x : (Nat → Nat) → Nat) (hx : ∀ v, P v → x v < 2 ^ 256)
    (he : ∀ v F, P v → Vars F v → prun ctx.calldata e (F, []) = some (F, [x v]))
    (hQ : ∀ v, P v → Q (setv v i (x v))) :
    EvmHoare fns ctx rank hidden (St w P) (St w Q) R (setVar i e) := by
  intro s ⟨v, hp, hrel⟩
  exact hoare_weaken (fun _ h => h) (fun t ht => ⟨_, hQ v hp, ht⟩) (fun _ h => h)
    (set_spec hR hi (hx v hp) (fun F hv => he v F hp hv)) s hrel

/-- `set_st` where the bound on the value may use the variables' own bounds. -/
theorem set_stv (hR : HaltOk R) {P Q : (Nat → Nat) → Prop} {i : Nat} (hi : i < 48) {e : EvmStmt}
    (x : (Nat → Nat) → Nat) (hx : ∀ v F, P v → Vars F v → x v < 2 ^ 256)
    (he : ∀ v F, P v → Vars F v → prun ctx.calldata e (F, []) = some (F, [x v]))
    (hQ : ∀ v, P v → Q (setv v i (x v))) :
    EvmHoare fns ctx rank hidden (St w P) (St w Q) R (setVar i e) := by
  intro s ⟨v, hp, F, hv, hs⟩
  exact hoare_weaken (fun _ h => h) (fun t ht => ⟨_, hQ v hp, ht⟩) (fun _ h => h)
    (set_spec hR hi (hx v F hp hv) (fun F hv => he v F hp hv)) s ⟨F, hv, hs⟩

/-- A call: the body takes the variables from `P` to `Q`. -/
theorem call_st (hR : HaltOk R) {idx : Nat} {fn : EvmFn} (hidx : idx < rank)
    (hfn : fns[idx]? = some fn) {P Q : (Nat → Nat) → Prop}
    (hbody : ∀ h, EvmHoare fns ctx idx h (St w P) (St w Q) R fn.body) :
    EvmHoare fns ctx rank hidden (St w P) (St w Q) R (.callFn idx) := by
  intro s ⟨v, hp, F, hv, hs⟩
  exact hoare_weaken (fun _ h => h) (fun t ⟨G, ⟨v', hq, hv'⟩, ht⟩ => ⟨v', hq, G, hv', ht⟩)
    (fun _ h => h)
    (hoare_callFn_ex (F := F) (Pg := fun G => ∃ v', Q v' ∧ Vars G v') (st := []) hR hidx hfn
      fun h => hoare_weaken (fun t ht => ⟨v, hp, F, hv, ht⟩)
        (fun t ⟨v', hq, G, hv', ht⟩ => ⟨G, ⟨v', hq, hv'⟩, ht⟩) (fun _ h => h) (hbody h)) s hs

/-- Split on a function of the variables. -/
theorem st_split {P : (Nat → Nat) → Prop} {Q : Frame.State → Prop} {S : EvmStmt} {α : Type}
    (f : (Nat → Nat) → α) (h : ∀ a, EvmHoare fns ctx rank hidden (St w fun v => P v ∧ f v = a) Q R S) :
    EvmHoare fns ctx rank hidden (St w P) Q R S :=
  fun s ⟨v, hp, hr⟩ => h (f v) s ⟨v, ⟨hp, rfl⟩, hr⟩

/-- Fix the variables to a known `v0`. -/
theorem st_fix {P : (Nat → Nat) → Prop} {Q : Frame.State → Prop} {S : EvmStmt} {v0 : Nat → Nat}
    (h : P v0 → EvmHoare fns ctx rank hidden (St w fun v => v = v0) Q R S) :
    EvmHoare fns ctx rank hidden (St w fun v => P v ∧ id v = v0) Q R S := by
  intro s ⟨v, ⟨hp, e⟩, hr⟩
  subst e
  exact h hp s ⟨v, rfl, hr⟩

/-- The branch a loop condition leaves. -/
theorem cond_st (hR : HaltOk R) {P : (Nat → Nat) → Prop} {cond : EvmStmt} (c : (Nat → Nat) → Nat)
    (hc : ∀ v F, P v → Vars F v → prun ctx.calldata cond (F, []) = some (F, [c v])) :
    EvmHoare fns ctx rank hidden (St w P)
      (Branch (St w fun v => P v ∧ c v ≠ 0) (St w fun v => P v ∧ c v = 0)) R cond := by
  intro s ⟨v, hp, F, hv, hs⟩
  exact hoare_weaken (fun _ h => h) (fun t ht => branch_line (fun h0 t ht => ⟨v, ⟨hp, h0⟩, F, hv, ht⟩)
    (fun h0 t ht => ⟨v, ⟨hp, h0⟩, F, hv, ht⟩) ht) (fun _ h => h) (prun_sound hR _ (hc v F hp hv)) s hs

theorem high_st (hR : HaltOk R) {P : (Nat → Nat) → Prop} {S : EvmStmt}
    (h : ∀ v F, P v → Vars F v →
      ∃ G, prun ctx.calldata S (F, []) = some (G, []) ∧ ∀ k, k < 0x600 → G k = F k) :
    EvmHoare fns ctx rank hidden (St w P) (St w P) R S := by
  intro s ⟨v, hp, hrel⟩
  exact hoare_weaken (fun _ h => h) (fun t ht => ⟨v, hp, ht⟩) (fun _ h => h)
    (high_spec hR (fun F hv => h v F hp hv)) s hrel

theorem require_st (hR : Rejects R) {P Q : (Nat → Nat) → Prop} {cond : EvmStmt} (err : String)
    (c : (Nat → Nat) → Nat)
    (hc : ∀ v F, P v → Vars F v → prun ctx.calldata cond (F, []) = some (F, [c v]))
    (hQ : ∀ v, P v → c v ≠ 0 → Q v) :
    EvmHoare fns ctx rank hidden (St w P) (St w Q) R (require cond err) := by
  intro s ⟨v, hp, hrel⟩
  exact hoare_weaken (fun _ h => h) (fun t ⟨h0, ht⟩ => ⟨v, hQ v hp h0, ht⟩) (fun _ h => h)
    (require_spec hR err (fun F hv => hc v F hp hv)) s hrel

theorem guard_st (hR : Rejects R) {P Q : (Nat → Nat) → Prop} {cond : EvmStmt}
    (c : (Nat → Nat) → Nat)
    (hc : ∀ v F, P v → Vars F v → prun ctx.calldata cond (F, []) = some (F, [c v]))
    (hQ : ∀ v, P v → c v = 0 → Q v) :
    EvmHoare fns ctx rank hidden (St w P) (St w Q) R (whenDo cond pkfReturnFalse) := by
  intro s ⟨v, hp, hrel⟩
  exact hoare_weaken (fun _ h => h) (fun t ⟨h0, ht⟩ => ⟨v, hQ v hp h0, ht⟩) (fun _ h => h)
    (guard_spec hR (fun F hv => hc v F hp hv)) s hrel

/-- `whenDo cond pkfReturnFalse` whose word may depend on memory: nothing is learned. -/
theorem guard_any (hR : Rejects R) {P : (Nat → Nat) → Prop} {cond : EvmStmt}
    (hc : ∀ v F, P v → Vars F v → ∃ c, prun ctx.calldata cond (F, []) = some (F, [c])) :
    EvmHoare fns ctx rank hidden (St w P) (St w P) R (whenDo cond pkfReturnFalse) := by
  intro s ⟨v, hp, F, hv, hs⟩
  obtain ⟨c, e⟩ := hc v F hp hv
  refine hoare_seq (M := Branch (Line w F []) (St w P))
    (hoare_weaken (fun _ h => h) (fun t ht => branch_line (fun _ t ht => ht)
      (fun _ t ht => ⟨v, hp, F, hv, ht⟩) ht) (fun _ h => h) (prun_sound hR.halt _ e))
    (hoare_if hR.halt (st_stable w P) (returnFalse_spec hR F) (hoare_skip fun _ h => h)) s hs

/-- `setVar i e` for a value that may depend on memory, into a `Q` that does not read it. -/
theorem set_any (hR : HaltOk R) {P Q : (Nat → Nat) → Prop} {i : Nat} (hi : i < 48) {e : EvmStmt}
    (he : ∀ v F, P v → Vars F v → ∃ x, prun ctx.calldata e (F, []) = some (F, [x]) ∧ x < 2 ^ 256)
    (hQ : ∀ v x, P v → Q (setv v i x)) :
    EvmHoare fns ctx rank hidden (St w P) (St w Q) R (setVar i e) := by
  intro s ⟨v, hp, F, hv, hs⟩
  obtain ⟨x, ex, hx⟩ := he v F hp hv
  have hrun : prun ctx.calldata (setVar i e) (F, []) = some (upd F (32 * i) (word x), []) := by
    simp only [setVar, mstore, seqList, prun, ex, Option.bind_some, prun_pushNat, varAddr]
    rw [Nat.mod_eq_of_lt (show 32 * i < 2 ^ 256 by omega)]
    rfl
  exact hoare_weaken (fun _ h => h) (fun t ht => ⟨_, hQ v x hp, _, hv.set hi hx, ht⟩) (fun _ h => h)
    (prun_sound hR _ hrun) s hs

/-- `whenDo cond S` for any `S`. -/
theorem when_st (hR : HaltOk R) {P Q : (Nat → Nat) → Prop} {cond S : EvmStmt}
    (c : (Nat → Nat) → Nat)
    (hc : ∀ v F, P v → Vars F v → prun ctx.calldata cond (F, []) = some (F, [c v]))
    (hS : EvmHoare fns ctx rank hidden (St w fun v => P v ∧ c v ≠ 0) (St w Q) R S)
    (hskip : ∀ v, P v → c v = 0 → Q v) :
    EvmHoare fns ctx rank hidden (St w P) (St w Q) R (whenDo cond S) := by
  intro s ⟨v, hp, F, hv, hs⟩
  refine hoare_seq (M := Branch (St w fun v => P v ∧ c v ≠ 0) (St w Q))
    (hoare_weaken (fun _ h => h) (fun t ht => branch_line (fun h0 t ht => ⟨v, ⟨hp, h0⟩, F, hv, ht⟩)
      (fun h0 t ht => ⟨v, hskip v hp h0, F, hv, ht⟩) ht) (fun _ h => h)
      (prun_sound hR _ (hc v F hp hv)))
    (hoare_if hR (st_stable w Q) hS (hoare_skip fun _ h => h)) s hs

/-- `ifThenElse cond A B` into any stable postcondition. -/
theorem ite_gen (hR : HaltOk R) {P : (Nat → Nat) → Prop} {Q : Frame.State → Prop} (sQ : Stable Q)
    {cond A B : EvmStmt} (c : (Nat → Nat) → Nat)
    (hc : ∀ v F, P v → Vars F v → prun ctx.calldata cond (F, []) = some (F, [c v]))
    (hA : EvmHoare fns ctx rank hidden (St w fun v => P v ∧ c v ≠ 0) Q R A)
    (hB : EvmHoare fns ctx rank hidden (St w fun v => P v ∧ c v = 0) Q R B) :
    EvmHoare fns ctx rank hidden (St w P) Q R (ifThenElse cond A B) := by
  intro s ⟨v, hp, F, hv, hs⟩
  refine hoare_seq (M := Branch (St w fun v => P v ∧ c v ≠ 0) (St w fun v => P v ∧ c v = 0))
    (hoare_weaken (fun _ h => h) (fun t ht => branch_line (fun h0 t ht => ⟨v, ⟨hp, h0⟩, F, hv, ht⟩)
      (fun h0 t ht => ⟨v, ⟨hp, h0⟩, F, hv, ht⟩) ht) (fun _ h => h)
      (prun_sound hR _ (hc v F hp hv)))
    (hoare_if hR sQ hA hB) s hs

/-- `ifThenElse cond A B`. -/
theorem ite_st (hR : HaltOk R) {P Q : (Nat → Nat) → Prop} {cond A B : EvmStmt}
    (c : (Nat → Nat) → Nat)
    (hc : ∀ v F, P v → Vars F v → prun ctx.calldata cond (F, []) = some (F, [c v]))
    (hA : EvmHoare fns ctx rank hidden (St w fun v => P v ∧ c v ≠ 0) (St w Q) R A)
    (hB : EvmHoare fns ctx rank hidden (St w fun v => P v ∧ c v = 0) (St w Q) R B) :
    EvmHoare fns ctx rank hidden (St w P) (St w Q) R (ifThenElse cond A B) := by
  intro s ⟨v, hp, F, hv, hs⟩
  refine hoare_seq (M := Branch (St w fun v => P v ∧ c v ≠ 0) (St w fun v => P v ∧ c v = 0))
    (hoare_weaken (fun _ h => h) (fun t ht => branch_line (fun h0 t ht => ⟨v, ⟨hp, h0⟩, F, hv, ht⟩)
      (fun h0 t ht => ⟨v, ⟨hp, h0⟩, F, hv, ht⟩) ht) (fun _ h => h)
      (prun_sound hR _ (hc v F hp hv)))
    (hoare_if hR (st_stable w Q) hA hB) s hs

theorem novalue_st (hR : Rejects R) {P : (Nat → Nat) → Prop} (err : String) :
    EvmHoare fns ctx rank hidden (St w P) (St w P) R (require (eIsZero eCallvalue) err) := by
  intro s ⟨v, hp, hrel⟩
  exact hoare_weaken (fun _ h => h) (fun t ht => ⟨v, hp, ht⟩) (fun _ h => h)
    (require_novalue hR err) s hrel

theorem hoare_cons {P M Q : Frame.State → Prop} {a b : EvmStmt} {rest : List EvmStmt}
    (ha : EvmHoare fns ctx rank hidden P M R a)
    (hb : EvmHoare fns ctx rank hidden M Q R (seqList (b :: rest))) :
    EvmHoare fns ctx rank hidden P Q R (seqList (a :: b :: rest)) := hoare_seq ha hb

end StRules

/-! ## `_bswap64` -/

/-- What `_bswap64` leaves in variable 43 for the argument `y`: three swap stages on the low
64 bits. `bsw_eq` shows it is `bswap64`. -/
def bsw (y : Nat) : Nat :=
  let a := y &&& pkfMask64
  let b := (((a &&& 0x00ff00ff00ff00ff) <<< 8) % 2 ^ 256) ||| ((a >>> 8) &&& 0x00ff00ff00ff00ff)
  let c := (((b &&& 0x0000ffff0000ffff) <<< 16) % 2 ^ 256) ||| ((b >>> 16) &&& 0x0000ffff0000ffff)
  (((c &&& pkfMask32) <<< 32) % 2 ^ 256) ||| (c >>> 32)

/-- Every variable but 43 and 44 as in `v0`. -/
def Fr (v0 v : Nat → Nat) : Prop := ∀ j, j ≠ 43 → j ≠ 44 → v j = v0 j

theorem Fr.set {v0 v : Nat → Nat} (h : Fr v0 v) {i : Nat} (hi : i = 43 ∨ i = 44) (x : Nat) :
    Fr v0 (setv v i x) := fun j h1 h2 => by
  rw [setv_ne _ _ (by omega)]; exact h j h1 h2

theorem or_lt {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a ||| b < 2 ^ 256 :=
  Nat.or_lt_two_pow ha hb
theorem and_lt {a b : Nat} (ha : a < 2 ^ 256) : a &&& b < 2 ^ 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem shr_lt {a : Nat} (b : Nat) (ha : a < 2 ^ 256) : a >>> b < 2 ^ 256 :=
  Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ha

section Bswap
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem bswap_body (hR : HaltOk R) (v0 : Nat → Nat) :
    EvmHoare fns ctx rank hidden (St w fun v => v = v0)
      (St w fun v => Fr v0 v ∧ v 43 = bsw (v0 42)) R pkfFnBswap64.body := by
  have m8 : (0x00ff00ff00ff00ff : Nat) < 2 ^ 256 := by decide
  have m16 : (0x0000ffff0000ffff : Nat) < 2 ^ 256 := by decide
  refine hoare_cons (set_stv (Q := fun v => Fr v0 v ∧ v 43 = v0 42 &&& pkfMask64) hR (by decide)
    (fun v => v 42 &&& pkfMask64) (fun v F _ hv => and_lt (hv.lt (by decide)))
    (fun v F _ hv => by rw [← hv 42 (by decide)]; rfl)
    (fun v hv => by subst hv; exact ⟨Fr.set (fun _ _ _ => rfl) (.inl rfl) _, setv_same _ _ _⟩)) ?_
  refine hoare_cons (set_stv (Q := fun v => Fr v0 v ∧ v 43 = v0 42 &&& pkfMask64 ∧
      v 44 = 0x00ff00ff00ff00ff) hR (by decide)
    (fun _ => 0x00ff00ff00ff00ff) (fun _ _ _ _ => m8) (fun _ _ _ _ => rfl)
    (fun v ⟨hf, h43⟩ => ⟨hf.set (.inr rfl) _, by rw [setv_ne _ _ (by decide)]; exact h43,
      setv_same _ _ _⟩)) ?_
  refine hoare_cons (set_stv (Q := fun v => Fr v0 v ∧
      v 43 = (((v0 42 &&& pkfMask64 &&& 0x00ff00ff00ff00ff) <<< 8) % 2 ^ 256) |||
        ((v0 42 &&& pkfMask64) >>> 8 &&& 0x00ff00ff00ff00ff)) hR (by decide)
    (fun v => (((v 43 &&& v 44) <<< 8) % 2 ^ 256) ||| ((v 43 >>> 8) &&& v 44))
    (fun v F _ hv => or_lt (Nat.mod_lt _ (by decide)) (and_lt (shr_lt _ (hv.lt (by decide)))))
    (fun v F _ hv => by rw [← hv 43 (by decide), ← hv 44 (by decide)]; rfl)
    (fun v ⟨hf, h43, h44⟩ => ⟨hf.set (.inl rfl) _, by rw [setv_same, h43, h44]⟩)) ?_
  refine hoare_cons (set_stv (Q := fun v => Fr v0 v ∧
      v 43 = (((v0 42 &&& pkfMask64 &&& 0x00ff00ff00ff00ff) <<< 8) % 2 ^ 256) |||
        ((v0 42 &&& pkfMask64) >>> 8 &&& 0x00ff00ff00ff00ff) ∧ v 44 = 0x0000ffff0000ffff)
    hR (by decide) (fun _ => 0x0000ffff0000ffff) (fun _ _ _ _ => m16) (fun _ _ _ _ => rfl)
    (fun v ⟨hf, h43⟩ => ⟨hf.set (.inr rfl) _, by rw [setv_ne _ _ (by decide)]; exact h43,
      setv_same _ _ _⟩)) ?_
  refine hoare_cons (set_stv (Q := fun v => Fr v0 v ∧ v 43 =
      let a := v0 42 &&& pkfMask64
      let b := (((a &&& 0x00ff00ff00ff00ff) <<< 8) % 2 ^ 256) ||| ((a >>> 8) &&& 0x00ff00ff00ff00ff)
      (((b &&& 0x0000ffff0000ffff) <<< 16) % 2 ^ 256) ||| ((b >>> 16) &&& 0x0000ffff0000ffff))
    hR (by decide)
    (fun v => (((v 43 &&& v 44) <<< 16) % 2 ^ 256) ||| ((v 43 >>> 16) &&& v 44))
    (fun v F _ hv => or_lt (Nat.mod_lt _ (by decide)) (and_lt (shr_lt _ (hv.lt (by decide)))))
    (fun v F _ hv => by rw [← hv 43 (by decide), ← hv 44 (by decide)]; rfl)
    (fun v ⟨hf, h43, h44⟩ => ⟨hf.set (.inl rfl) _, by rw [setv_same, h43, h44]⟩)) ?_
  exact set_stv hR (by decide)
    (fun v => (((v 43 &&& pkfMask32) <<< 32) % 2 ^ 256) ||| (v 43 >>> 32))
    (fun v F _ hv => or_lt (Nat.mod_lt _ (by decide)) (shr_lt _ (hv.lt (by decide))))
    (fun v F _ hv => by rw [← hv 43 (by decide)]; rfl)
    (fun v ⟨hf, h43⟩ => ⟨hf.set (.inl rfl) _, by rw [setv_same, h43]; rfl⟩)

/-- `callBswap64 x` for an `x` that reads to `y v`. -/
theorem bswap_call (hR : HaltOk R) (hrank : 0 < rank) (hfn : fns[0]? = some pkfFnBswap64)
    {P : (Nat → Nat) → Prop} {x : EvmStmt} (y : (Nat → Nat) → Nat)
    (hy : ∀ v F, P v → Vars F v → y v < 2 ^ 256)
    (he : ∀ v F, P v → Vars F v → prun ctx.calldata x (F, []) = some (F, [y v])) :
    EvmHoare fns ctx rank hidden (St w P)
      (St w fun v' => ∃ v, P v ∧ v' 43 = bsw (y v) ∧ ∀ j, j ≠ 42 → j ≠ 43 → j ≠ 44 → v' j = v j) R
      (callBswap64 x) := by
  refine st_split id fun v0 => st_fix fun hp0 => ?_
  refine hoare_cons (set_stv (Q := fun v => v = setv v0 42 (y v0)) hR (by decide) y
    (fun v F e hv => by subst e; exact hy v F hp0 hv) (fun v F e hv => by subst e; exact he v F hp0 hv)
    (fun v e => by subst e; rfl)) ?_
  refine hoare_weaken (fun _ h => h) (st_weaken fun v ⟨hf, h43⟩ => ⟨v0, hp0, ?_, ?_⟩) (fun _ h => h)
    (call_st (P := fun v => v = setv v0 42 (y v0)) hR hrank hfn fun h => bswap_body hR _)
  · rw [h43, setv_same]
  · intro j h1 h2 h3; rw [hf j h2 h3, setv_ne _ _ h1]

/-- A predicate that reads no variable among 36, 42, 43, 44. -/
def Framed (P : (Nat → Nat) → Prop) : Prop :=
  ∀ v v', P v → (∀ j, j ≠ 36 → j ≠ 42 → j ≠ 43 → j ≠ 44 → v' j = v j) → P v'

theorem Framed.set {P : (Nat → Nat) → Prop} (h : Framed P) {v : Nat → Nat} (hp : P v) {i : Nat}
    (hi : i = 36 ∨ i = 42 ∨ i = 43 ∨ i = 44) (x : Nat) : P (setv v i x) :=
  h v _ hp fun j a b c d => setv_ne _ _ (by omega)

/-- `writeDescriptor16` writes above `0x600` and sets variables 36, 42, 43, 44 only. -/
theorem desc_spec (hR : Rejects R) (hrank : 0 < rank) (hfn : fns[0]? = some pkfFnBswap64)
    {P : (Nat → Nat) → Prop} (hP : Framed P) :
    EvmHoare fns ctx rank hidden (St w P) (St w P) R
      (writeDescriptor16 0x0630 (getVar 5) (getVar 6) (getVar 7) (getVar 24)) := by
  unfold writeDescriptor16
  iterate 8
    refine hoare_cons (high_st hR.halt fun v F _ _ =>
      ⟨_, rfl, fun j hj => upd_apart _ _ _ (.inl (Nat.lt_of_lt_of_le hj (by decide)))⟩) ?_
  refine hoare_cons (bswap_call hR.halt hrank hfn (fun v => v 24) (fun v F _ hv => hv.lt (by decide))
    (fun v F _ hv => by rw [← hv 24 (by decide)]; rfl)) ?_
  refine hoare_cons (set_st (P := fun v' => ∃ v, P v ∧ v' 43 = bsw (v 24) ∧
      ∀ j, j ≠ 42 → j ≠ 43 → j ≠ 44 → v' j = v j) (Q := P) hR.halt (by decide)
    (fun _ => 0) (fun _ _ => by decide) (fun _ _ _ _ => rfl)
    (fun v' ⟨v, hp, _, hfr⟩ => hP v _ hp fun j a b c d => by rw [setv_ne _ _ a, hfr j b c d])) ?_
  refine hoare_weaken (Q := St w fun v => P v ∧ wlt (v 36) 8 = 0) (fun _ h => h)
    (st_weaken fun v h => h.1) (fun _ h => h) ?_
  refine hoare_while (Ib := St w fun v => P v ∧ wlt (v 36) 8 ≠ 0) hR.halt hR.err (st_stable w P) ?_ ?_
  · exact cond_st hR.halt (fun v => wlt (v 36) 8) (fun v F _ hv => by rw [← hv 36 (by decide)]; rfl)
  refine hoare_cons (high_st hR.halt fun v F ⟨_, hc⟩ hv =>
    ⟨upd F (wadd 1592 (v 36)) [UInt8.ofNat ((v 24 >>> ((v 36 <<< 3) % 2 ^ 256)) &&& 0xff)],
      by rw [← hv 36 (by decide), ← hv 24 (by decide)]; rfl,
      fun j hj => upd_apart _ _ _ (.inl (by
        rw [wlt_eq, cond01] at hc
        rw [wadd_small (by omega)]; omega))⟩) ?_
  exact set_st hR.halt (by decide) (fun v => wadd (v 36) 1) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 36 (by decide)]; rfl) (fun v ⟨hp, _⟩ => hP.set hp (.inl rfl) _)
end Bswap

/-! ## `_bswap64` is the byte reversal -/

/-- The byte reversal of a 64-bit word: byte `j` of `y` (from the low end) becomes byte `7 - j`. -/
def bswap64 (y : Nat) : Nat :=
  (y % 2 ^ 8) <<< 56 ||| (y >>> 8 % 2 ^ 8) <<< 48 ||| (y >>> 16 % 2 ^ 8) <<< 40 |||
  (y >>> 24 % 2 ^ 8) <<< 32 ||| (y >>> 32 % 2 ^ 8) <<< 24 ||| (y >>> 40 % 2 ^ 8) <<< 16 |||
  (y >>> 48 % 2 ^ 8) <<< 8 ||| (y >>> 56 % 2 ^ 8)


theorem byte_shl_lt (x : Nat) {k : Nat} (hk : k ≤ 56) : (x % 2 ^ 8) <<< k < 2 ^ 64 := by
  rw [Nat.shiftLeft_eq]
  calc x % 2 ^ 8 * 2 ^ k < 2 ^ 8 * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (Nat.two_pow_pos _)
    _ ≤ 2 ^ 8 * 2 ^ 56 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    _ = 2 ^ 64 := by decide

theorem bswap64_lt (y : Nat) : bswap64 y < 2 ^ 64 := by
  unfold bswap64
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals first
    | exact byte_shl_lt _ (by decide)
    | exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)

theorem stage16_lt (b : Nat) : (((b &&& 0x0000ffff0000ffff) <<< 16) % 2 ^ 256) |||
    ((b >>> 16) &&& 0x0000ffff0000ffff) < 2 ^ 64 := by
  apply Nat.or_lt_two_pow
  · refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    rw [Nat.shiftLeft_eq]
    have := Nat.lt_of_le_of_lt (Nat.and_le_right (n := b)) (show (0x0000ffff0000ffff : Nat) < 2 ^ 48 by decide)
    calc (b &&& 0x0000ffff0000ffff) * 2 ^ 16 < 2 ^ 48 * 2 ^ 16 :=
          Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by decide
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem stage32_lt {c : Nat} (hc : c < 2 ^ 64) :
    (((c &&& pkfMask32) <<< 32) % 2 ^ 256) ||| (c >>> 32) < 2 ^ 64 := by
  apply Nat.or_lt_two_pow
  · refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    rw [Nat.shiftLeft_eq]
    have : c &&& pkfMask32 < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    calc (c &&& pkfMask32) * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
          Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by decide
  · rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc

theorem bsw_lt (y : Nat) : bsw y < 2 ^ 64 := by
  unfold bsw; dsimp only
  exact stage32_lt (stage16_lt _)

theorem tb_m8 (j : Nat) :
    Nat.testBit 0x00ff00ff00ff00ff j = (decide (j < 64) && decide ((j / 8) % 2 = 0)) := by
  by_cases h : j < 64
  · have e : ∀ j, j < 64 → Nat.testBit 0x00ff00ff00ff00ff j = decide ((j / 8) % 2 = 0) := by decide
    rw [e j h]; simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt h)))]
    simp [h]

theorem tb_m16 (j : Nat) :
    Nat.testBit 0x0000ffff0000ffff j = (decide (j < 64) && decide ((j / 16) % 2 = 0)) := by
  by_cases h : j < 64
  · have e : ∀ j, j < 64 → Nat.testBit 0x0000ffff0000ffff j = decide ((j / 16) % 2 = 0) := by decide
    rw [e j h]; simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt h)))]
    simp [h]

set_option maxRecDepth 4000 in
/-- **`_bswap64` reverses the bytes** of the low 64 bits of its argument. -/
theorem bsw_eq (y : Nat) : bsw y = bswap64 (y % 2 ^ 64) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : 64 ≤ i
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bsw_lt y) (Nat.pow_le_pow_right (by decide) hi)),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bswap64_lt _) (Nat.pow_le_pow_right (by decide) hi))]
  have m64 : pkfMask64 = 2 ^ 64 - 1 := by decide
  have m32 : pkfMask32 = 2 ^ 32 - 1 := by decide
  unfold bsw bswap64
  simp only [m64, m32, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, tb_m8, tb_m16]
  iterate 64
    rcases i with _ | i
    · simp +decide
  omega


/-! ## The fields, read from call data -/

/-- The big-endian word `CALLDATALOAD` reads at byte `off` (zero past the end). -/
def cdw (cd : Bytes) (off : Nat) : Nat := Bytes.toNat (cd.sliceD off 32 0)

theorem cdw_lt (cd : Bytes) (off : Nat) : cdw cd off < 2 ^ 256 := by
  have h := Bytes.toNat_lt (cd.sliceD off 32 0)
  have hl : (cd.sliceD off 32 0).length = 32 := by simp [List.sliceD]
  rw [hl] at h
  exact h

/-- Where `proof` starts: the head of `bytes proof` is at the relative offset in word 2. -/
def pkfBase (cd : Bytes) : Nat := 36 + cdw cd 68

/-- `proof.length`. -/
def pkfLen (cd : Bytes) : Nat := cdw cd (4 + cdw cd 68)

/-- The 64-byte `PKFK` header of the envelope for rank `k`: after the 32-byte seed and `k`
1,568-byte commitment rings. -/
def pkfHdr (cd : Bytes) (k : Nat) : Nat := pkfBase cd + 32 + k * 1568

/-- The header's first word: magic `PKFK` (bytes 0..3), tier (4), `projMode` (5), `vRings` (6),
`rejNonce` (7), `epoch` (8..11), `bFresh` (12..19, little-endian). -/
def pkfHw (cd : Bytes) (k : Nat) : Nat := cdw cd (pkfHdr cd k)

/-- `projMode` (header byte 5) and `vRings` (byte 6) at rank `k`. -/
def pkfPm (cd : Bytes) (k : Nat) : Nat := (pkfHw cd k >>> 208) % 256
def pkfVr (cd : Bytes) (k : Nat) : Nat := (pkfHw cd k >>> 200) % 256

/-- Rank `k`'s envelope as the probe accepts it: the header fits in `proof`, carries the magic
`PKFK` and tier 1, an admitted `(projMode, vRings)`, `k` is the sound rank of `vRings`, and the
envelope has exactly the length `proof` declares. -/
def Probe (cd : Bytes) (k : Nat) : Prop :=
  pkfHdr cd k + 64 ≤ pkfBase cd + pkfLen cd ∧
  pkfHw cd k >>> 224 = 0x504b464b ∧ (pkfHw cd k >>> 216) % 256 = 1 ∧
  pkfPm cd k ≤ 1 ∧ 1 ≤ pkfVr cd k ∧ pkfVr cd k ≤ 20 ∧
  pkfExpectedKappa (pkfVr cd k) = k ∧
  pkfLen cd = 5702 + k * 1568 + pkfVr cd k * 98

/-- What `pkfReceiptBody` decides; the header conjuncts do not read it. -/
structure PkfkTail where
  cmFreshCanonical : Bool
  jlNormSq : Nat
  sumcheckMatches : Bool
  chalOpNormSq : Nat

/-- The acceptance record of call data `cd` at rank `k`, its header fields decoded from `cd`. -/
def pkfDecode (cd : Bytes) (k : Nat) (t : PkfkTail) : PkfkWireAcceptance where
  vkDigest := BitVec.ofNat 256 (cdw cd 4)
  statementsRoot := BitVec.ofNat 256 (cdw cd 36)
  projMode := pkfPm cd k
  vRings := pkfVr cd k
  kappa := k
  envelopeLen := pkfLen cd
  epoch := (pkfHw cd k >>> 160) % 2 ^ 32
  rejNonce := (pkfHw cd k >>> 192) % 256
  bFresh := bswap64 ((pkfHw cd k >>> 96) % 2 ^ 64)
  headerBindMatches := decide (cdw cd (pkfHdr cd k + 52) >>> 160 = cdw cd 36 >>> 160)
  cmFreshCanonical := t.cmFreshCanonical
  jlNormSq := t.jlNormSq
  sumcheckMatches := t.sumcheckMatches
  chalOpNormSq := t.chalOpNormSq

/-! ## The head, statement by statement -/

/-- After the ABI frame and the sentinels: the variables hold the statement words and the
`proof` bounds, and both statement words are nonzero. -/
def PA (cd : Bytes) (v : Nat → Nat) : Prop :=
  v 1 = cdw cd 4 ∧ v 2 = cdw cd 36 ∧ v 3 = pkfBase cd ∧ v 4 = pkfLen cd ∧
  cdw cd 68 ≤ 0x100000 ∧ pkfLen cd ≤ 0x100000 ∧ pkfBase cd + pkfLen cd ≤ cd.length ∧
  cdw cd 4 ≠ 0 ∧ cdw cd 36 ≠ 0

section Head
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem len_mod_le (cd : Bytes) : cd.length % 2 ^ 256 ≤ cd.length := Nat.mod_le _ _


theorem PA.of_sentinels {cd : Bytes} {v : Nat → Nat}
    (args : v 1 = cdw cd 4 ∧ v 2 = cdw cd 36 ∧ v 3 = pkfBase cd ∧ v 4 = pkfLen cd ∧
      cdw cd 68 ≤ 0x100000 ∧ pkfLen cd ≤ 0x100000 ∧ pkfBase cd + pkfLen cd ≤ cd.length)
    (ok : wz (v 1) ||| wz (v 2) = 0) : PA cd v := by
  obtain ⟨h1,h2,h3,h4,d0,d1,d2⟩ := args
  rw [wz_eq, wz_eq, or01, ite01_eq_zero] at ok
  exact ⟨h1,h2,h3,h4,d0,d1,d2,fun e => ok (.inl (h1.trans e)),fun e => ok (.inr (h2.trans e))⟩

theorem PA_set {cd : Bytes} {v : Nat → Nat} {i : Nat} (x : Nat) (hi : 4 < i) (h : PA cd v) :
    PA cd (setv v i x) := by
  obtain ⟨h1, h2, h3, h4, r⟩ := h
  refine ⟨?_, ?_, ?_, ?_, r⟩ <;> rw [setv_ne _ _ (by omega)] <;> assumption

theorem and_ff (x : Nat) : x &&& 0xff = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8

/-- The rank the probe found: `v 7`, with `projMode` and `vRings` read from its header. -/
def Found (cd : Bytes) (v : Nat → Nat) : Prop :=
  4 ≤ v 7 ∧ v 7 ≤ 6 ∧ Probe cd (v 7) ∧ v 5 = pkfPm cd (v 7) ∧ v 6 = pkfVr cd (v 7)

/-- The probe loop's invariant. -/
def LI (cd : Bytes) (v : Nat → Nat) : Prop :=
  PA cd v ∧ 4 ≤ v 22 ∧ v 22 ≤ 7 ∧ (v 7 = 0 ∨ Found cd v)

/-- One pass at rank `k`, entered with no rank found. -/
def E0 (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop := PA cd v ∧ v 22 = k ∧ 4 ≤ k ∧ k ≤ 6 ∧ v 7 = 0
def E1 (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  E0 cd k v ∧ v 10 = pkfHdr cd k ∧ pkfHdr cd k + 64 ≤ pkfBase cd + pkfLen cd
def E2 (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  E1 cd k v ∧ v 23 = pkfHw cd k ∧ pkfHw cd k >>> 224 = 0x504b464b ∧ (pkfHw cd k >>> 216) % 256 = 1
def E3 (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  E2 cd k v ∧ v 5 = pkfPm cd k ∧ v 6 = pkfVr cd k
def E4 (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  E3 cd k v ∧ pkfPm cd k ≤ 1 ∧ 1 ≤ pkfVr cd k ∧ pkfVr cd k ≤ 20
def E5 (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  E4 cd k v ∧ v 24 = pkfExpectedKappa (pkfVr cd k)
def E6 (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  E5 cd k v ∧ v 25 = 5702 + pkfExpectedKappa (pkfVr cd k) * 1568 + pkfVr cd k * 98
/-- After a pass at rank `k`. -/
def Mid (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  PA cd v ∧ v 22 = k ∧ 4 ≤ k ∧ k ≤ 6 ∧ (v 7 = 0 ∨ Found cd v)

theorem E0.of_loop_guard {cd : Bytes} {v : Nat → Nat} {k : Nat}
    (pa : PA cd v) (lo : 4 ≤ v 22) (ix : v 22 = k)
    (ok : wz (v 7) &&& wz (wgt (v 22) 6) ≠ 0) : E0 cd k v := by
  rw [wz_eq, wz_wgt, and01, cond01] at ok
  exact ⟨pa, ix, ix ▸ lo, ix ▸ ok.2, ok.1⟩

theorem E4.of_mode_guard {cd : Bytes} {k : Nat} {v : Nat → Nat}
    (entry : E0 cd k v) (off : v 10 = pkfHdr cd k)
    (fits : pkfHdr cd k + 64 ≤ pkfBase cd + pkfLen cd) (word : v 23 = pkfHw cd k)
    (magic : pkfHw cd k >>> 224 = 0x504b464b) (tier : (pkfHw cd k >>> 216) % 256 = 1)
    (mode : v 5 = pkfPm cd k) (rings : v 6 = pkfVr cd k)
    (ok : wz (wgt (v 5) 1) &&& (wz (wlt (v 6) 1) &&& wz (wgt (v 6) 20)) ≠ 0) :
    E4 cd k v := by
  rw [wz_wgt, wz_wlt, wz_wgt, and01, and01, cond01, mode, rings] at ok
  exact ⟨⟨⟨⟨entry,off,fits⟩,word,magic,tier⟩,mode,rings⟩,ok⟩

theorem Probe.of_rank_guard {cd : Bytes} {k : Nat} {v : Nat → Nat}
    (p : E4 cd k v) (rank : v 24 = pkfExpectedKappa (pkfVr cd k))
    (len : v 25 = 5702 + pkfExpectedKappa (pkfVr cd k) * 1568 + pkfVr cd k * 98)
    (ok : weq (v 24) (v 22) &&& weq (v 4) (v 25) ≠ 0) : v 24 = k ∧ Probe cd k := by
  rw [weq_eq, weq_eq, and01, cond01] at ok
  obtain ⟨⟨⟨⟨⟨pa,ix,_⟩,_,fit⟩,_,magic,tier⟩,_,_⟩,pm,lo,hi⟩ := p
  have found := ok.1.trans ix
  refine ⟨found,fit,magic,tier,pm,lo,hi,?_,?_⟩
  · rw [← rank,found]
  · rw [← pa.2.2.2.1,ok.2,len,← rank,found]

theorem E0.mid {cd : Bytes} {k : Nat} {v : Nat → Nat} (h : E0 cd k v) : Mid cd k v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .inl h.2.2.2.2⟩

theorem pkfBase_le {cd : Bytes} {v : Nat → Nat} (h : PA cd v) : pkfBase cd ≤ 36 + 0x100000 := by
  have := h.2.2.2.2.1; unfold pkfBase; omega

theorem kappa_le (x : Nat) : pkfExpectedKappa x ≤ 6 := by
  unfold pkfExpectedKappa; split <;> (try split) <;> omega

theorem E4_set {cd : Bytes} {k : Nat} {v : Nat → Nat} (x : Nat) {i : Nat} (hi : i = 24 ∨ i = 25)
    (h : E4 cd k v) : E4 cd k (setv v i x) := by
  rcases hi with rfl | rfl <;> simpa only [E4, E3, E2, E1, E0, PA, setv, Nat.reduceEqDiff, ↓reduceIte] using h

theorem probe_body (hR : Rejects R) (k : Nat) :
    EvmHoare fns ctx rank hidden (St w (E0 ctx.calldata k)) (St w (LI ctx.calldata)) R
      (seqList [
        setVar 10 (eAdd (eAdd (getVar 3) (pushNat 32)) (eMul (getVar 22) (pushNat 1568))),
        whenDo (eLe (eAdd (getVar 10) (pushNat 64)) (eAdd (getVar 3) (getVar 4))) (seqList [
          setVar 23 (eCalldataLoad (getVar 10)),
          whenDo (eAnd (eEq (eShr (getVar 23) (pushNat 224)) (pushNat 0x504b464b))
                       (eEq (eAnd (eShr (getVar 23) (pushNat 216)) (pushNat 0xff)) (pushNat 1))) (seqList [
            setVar 5 (eAnd (eShr (getVar 23) (pushNat 208)) (pushNat 0xff)),
            setVar 6 (eAnd (eShr (getVar 23) (pushNat 200)) (pushNat 0xff)),
            whenDo (eAnd (eLe (getVar 5) (pushNat 1))
                         (eAnd (eGe (getVar 6) (pushNat 1)) (eLe (getVar 6) (pushNat 20)))) (seqList [
              ifThenElse (eLe (getVar 6) (pushNat 12))
                (setVar 24 (pushNat 4))
                (ifThenElse (eLe (getVar 6) (pushNat 18))
                  (setVar 24 (pushNat 5))
                  (setVar 24 (pushNat 6))),
              setVar 25 (eAdd (pushNat 5702) (eAdd (eMul (getVar 24) (pushNat 1568))
                (eMul (getVar 6) (pushNat 98)))),
              whenDo (eAnd (eEq (getVar 24) (getVar 22)) (eEq (getVar 4) (getVar 25)))
                (setVar 7 (getVar 24))
            ])
          ])
        ]),
        setVar 22 (eAdd (getVar 22) (pushNat 1))]) := by
  -- `v 10`: the header offset at rank `k`.
  refine hoare_cons (set_st (Q := fun v => E0 ctx.calldata k v ∧ v 10 = pkfHdr ctx.calldata k) hR.halt
    (by decide) (fun v => wadd (wadd (v 3) 32) (wmul (v 22) 1568)) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 3 (by decide), ← hv 22 (by decide)]; rfl)
    (fun v h => by
      have hb := pkfBase_le h.1
      obtain ⟨pa, h22, hk1, hk2, h7⟩ := h
      have h3 := pa.2.2.1
      refine ⟨⟨PA_set _ (by decide) pa, by rw [setv_ne _ _ (by decide)]; exact h22, hk1, hk2,
        by rw [setv_ne _ _ (by decide)]; exact h7⟩, ?_⟩
      rw [setv_same, h3, h22, wadd_small (a := pkfBase ctx.calldata) (b := 32) (by omega),
        wmul_small (a := k) (b := 1568) (by omega), wadd_small (by omega)]
      rfl)) ?_
  refine hoare_cons (when_st (Q := Mid ctx.calldata k) hR.halt
    (fun v => wz (wgt (wadd (v 10) 64) (wadd (v 3) (v 4))))
    (fun v F _ hv => by rw [← hv 10 (by decide), ← hv 3 (by decide), ← hv 4 (by decide)]; rfl)
    ?_ (fun v h _ => h.1.mid)) ?set22
  case set22 =>
    refine set_st hR.halt (by decide) (fun v => wadd (v 22) 1) (fun _ _ => Nat.mod_lt _ (by decide))
      (fun v F _ hv => by rw [← hv 22 (by decide)]; rfl) ?_
    intro v ⟨pa, h22, hk1, hk2, h7⟩
    refine ⟨PA_set _ (by decide) pa, ?_, ?_, ?_⟩
    · rw [setv_same, h22, wadd_small (by omega)]; omega
    · rw [setv_same, h22, wadd_small (by omega)]; omega
    · rcases h7 with h7 | hf
      · exact .inl (by rw [setv_ne _ _ (by decide)]; exact h7)
      · exact .inr (by simpa only [Found, setv, Nat.reduceEqDiff, ↓reduceIte] using hf)
  -- The header fits: read its first word.
  refine hoare_cons (set_st (Q := fun v => E1 ctx.calldata k v ∧ v 23 = pkfHw ctx.calldata k) hR.halt
    (by decide) (fun v => cdw ctx.calldata (v 10)) (fun _ _ => cdw_lt _ _)
    (fun v F _ hv => by rw [← hv 10 (by decide)]; rfl)
    (fun v ⟨⟨h0, h10⟩, hc⟩ => by
      have hb := pkfBase_le h0.1
      obtain ⟨pa, h22, hk1, hk2, h7⟩ := h0
      have ⟨_, _, h3, h4, _, hl, _⟩ := pa
      rw [wz_wgt, cond01, h10, h3, h4, wadd_small (a := pkfHdr ctx.calldata k) (b := 64)
        (by unfold pkfHdr; omega), wadd_small (by omega)] at hc
      refine ⟨⟨⟨PA_set _ (by decide) pa, ?_, hk1, hk2, ?_⟩, ?_, hc⟩, ?_⟩
      · rw [setv_ne _ _ (by decide)]; exact h22
      · rw [setv_ne _ _ (by decide)]; exact h7
      · rw [setv_ne _ _ (by decide)]; exact h10
      · simp only [setv, ↓reduceIte, h10]; try rfl)) ?_
  refine when_st (Q := Mid ctx.calldata k) hR.halt
    (fun v => weq (v 23 >>> 224) 0x504b464b &&& weq ((v 23 >>> 216) &&& 0xff) 1)
    (fun v F _ hv => by rw [← hv 23 (by decide)]; rfl)
    ?_ (fun v h _ => h.1.1.mid)
  -- Magic and tier: read `projMode` and `vRings`.
  refine hoare_cons (set_st (Q := fun v => E2 ctx.calldata k v ∧ v 5 = pkfPm ctx.calldata k) hR.halt
    (by decide) (fun v => (v 23 >>> 208) &&& 0xff) (fun v ⟨⟨_, h23⟩, _⟩ => by
      rw [and_ff]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    (fun v F _ hv => by rw [← hv 23 (by decide)]; rfl)
    (fun v ⟨⟨h1, h23⟩, hc⟩ => by
      rw [weq_eq, weq_eq, and01, cond01, h23, and_ff] at hc
      obtain ⟨⟨pa, h22, hk1, hk2, h7⟩, h10, hfit⟩ := h1
      refine ⟨⟨⟨⟨PA_set _ (by decide) pa, ?_, hk1, hk2, ?_⟩, ?_, hfit⟩, ?_, hc.1, hc.2⟩, ?_⟩
      · rw [setv_ne _ _ (by decide)]; exact h22
      · rw [setv_ne _ _ (by decide)]; exact h7
      · rw [setv_ne _ _ (by decide)]; exact h10
      · rw [setv_ne _ _ (by decide)]; exact h23
      · rw [setv_same, h23, and_ff]; rfl)) ?_
  refine hoare_cons (set_st (Q := E3 ctx.calldata k) hR.halt
    (by decide) (fun v => (v 23 >>> 200) &&& 0xff) (fun v _ => by
      rw [and_ff]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    (fun v F _ hv => by rw [← hv 23 (by decide)]; rfl)
    (fun v ⟨h2, h5⟩ => by
      have h23 := h2.2.1
      refine ⟨?_, ?_, ?_⟩
      · simpa only [E2, E1, E0, PA, setv, Nat.reduceEqDiff, ↓reduceIte] using h2
      · rw [setv_ne _ _ (by decide)]; exact h5
      · rw [setv_same, h23, and_ff]; rfl)) ?_
  refine when_st (Q := Mid ctx.calldata k) hR.halt
    (fun v => wz (wgt (v 5) 1) &&& (wz (wlt (v 6) 1) &&& wz (wgt (v 6) 20)))
    (fun v F _ hv => by rw [← hv 5 (by decide), ← hv 6 (by decide)]; rfl)
    ?_ (fun v h _ => h.1.1.1.mid)
  -- An admitted `(projMode, vRings)`: the sound rank and the envelope length.
  refine hoare_weaken (P := St w (E4 ctx.calldata k))
    (fun s hs => st_weaken (fun _ ⟨⟨⟨⟨entry,off,fit⟩,word,magic,tier⟩,pm,vr⟩,hc⟩ =>
      E4.of_mode_guard entry off fit word magic tier pm vr hc) s hs) (fun _ h => h) (fun _ h => h) ?_
  refine hoare_cons (ite_st (Q := E5 ctx.calldata k) hR.halt (fun v => wz (wgt (v 6) 12))
    (fun v F _ hv => by rw [← hv 6 (by decide)]; rfl)
    (set_st hR.halt (by decide) (fun _ => 4) (fun _ _ => by decide) (fun _ _ _ _ => rfl)
      (fun v ⟨h4, hc⟩ => by
        rw [wz_wgt, cond01, h4.1.2.2] at hc
        refine ⟨E4_set _ (.inl rfl) h4, ?_⟩
        rw [setv_same]; unfold pkfExpectedKappa; simp [hc]))
    (ite_st hR.halt (fun v => wz (wgt (v 6) 18))
      (fun v F _ hv => by rw [← hv 6 (by decide)]; rfl)
      (set_st hR.halt (by decide) (fun _ => 5) (fun _ _ => by decide) (fun _ _ _ _ => rfl)
        (fun v ⟨⟨h4, hc1⟩, hc⟩ => by
          rw [wz_wgt, cond01, h4.1.2.2] at hc
          rw [wz_wgt, ite01_eq_zero, h4.1.2.2] at hc1
          refine ⟨E4_set _ (.inl rfl) h4, ?_⟩
          rw [setv_same]; unfold pkfExpectedKappa; simp [hc, hc1]))
      (set_st hR.halt (by decide) (fun _ => 6) (fun _ _ => by decide) (fun _ _ _ _ => rfl)
        (fun v ⟨⟨h4, hc1⟩, hc⟩ => by
          rw [wz_wgt, ite01_eq_zero, h4.1.2.2] at hc hc1
          refine ⟨E4_set _ (.inl rfl) h4, ?_⟩
          rw [setv_same]; unfold pkfExpectedKappa; simp [hc, hc1])))) ?_
  refine hoare_cons (set_st (Q := E6 ctx.calldata k) hR.halt (by decide)
    (fun v => wadd 5702 (wadd (wmul (v 24) 1568) (wmul (v 6) 98))) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 24 (by decide), ← hv 6 (by decide)]; rfl)
    (fun v ⟨h4, h24⟩ => by
      have hk := kappa_le (pkfVr ctx.calldata k)
      have hvr := h4.2.2.2
      refine ⟨⟨E4_set _ (.inr rfl) h4, by rw [setv_ne _ _ (by decide)]; exact h24⟩, ?_⟩
      rw [setv_same, h24, h4.1.2.2, wmul_small (a := pkfExpectedKappa _) (by omega),
        wmul_small (a := pkfVr ctx.calldata k) (by omega),
        wadd_small (a := pkfExpectedKappa (pkfVr ctx.calldata k) * 1568) (by omega),
        wadd_small (by omega)]
      omega)) ?_
  refine when_st (Q := Mid ctx.calldata k) hR.halt
    (fun v => weq (v 24) (v 22) &&& weq (v 4) (v 25))
    (fun v F _ hv => by rw [← hv 24 (by decide), ← hv 22 (by decide), ← hv 4 (by decide),
      ← hv 25 (by decide)]; rfl)
    ?_ (fun v h _ => h.1.1.1.1.1.1.mid)
  -- Every check passed at rank `k`: record it.
  refine set_st hR.halt (by decide) (fun v => v 24) (fun v ⟨h6, _⟩ => by
      rw [h6.1.2]; exact Nat.lt_of_le_of_lt (kappa_le _) (by decide))
    (fun v F _ hv => by rw [← hv 24 (by decide)]; rfl) ?_
  intro v ⟨⟨⟨h4, h24⟩, h25⟩, hc⟩
  obtain ⟨hkk,probe⟩ := Probe.of_rank_guard h4 h24 h25 hc
  obtain ⟨⟨⟨⟨⟨pa, h22, hk1, hk2, _⟩, _, _⟩, _, _, _⟩, h5, h6⟩, _⟩ := h4
  refine ⟨PA_set _ (by decide) pa, by rw [setv_ne _ _ (by decide)]; exact h22, hk1, hk2, .inr ?_⟩
  refine ⟨by rw [setv_same, hkk]; exact hk1, by rw [setv_same, hkk]; exact hk2, ?_, ?_, ?_⟩
  · rw [setv_same, hkk]
    exact probe
  · rw [setv_same, hkk, setv_ne _ _ (by decide)]; exact h5
  · rw [setv_same, hkk, setv_ne _ _ (by decide)]; exact h6

/-- The probe loop: it leaves the invariant, with a rank found or every rank tried. -/
theorem probe_loop (hR : Rejects R) :
    EvmHoare fns ctx rank hidden (St w (LI ctx.calldata))
      (St w fun v => LI ctx.calldata v ∧ wz (v 7) &&& wz (wgt (v 22) 6) = 0) R
      (whileDo (eAnd (eIsZero (getVar 7)) (eLe (getVar 22) (pushNat 6))) (seqList [
        setVar 10 (eAdd (eAdd (getVar 3) (pushNat 32)) (eMul (getVar 22) (pushNat 1568))),
        whenDo (eLe (eAdd (getVar 10) (pushNat 64)) (eAdd (getVar 3) (getVar 4))) (seqList [
          setVar 23 (eCalldataLoad (getVar 10)),
          whenDo (eAnd (eEq (eShr (getVar 23) (pushNat 224)) (pushNat 0x504b464b))
                       (eEq (eAnd (eShr (getVar 23) (pushNat 216)) (pushNat 0xff)) (pushNat 1))) (seqList [
            setVar 5 (eAnd (eShr (getVar 23) (pushNat 208)) (pushNat 0xff)),
            setVar 6 (eAnd (eShr (getVar 23) (pushNat 200)) (pushNat 0xff)),
            whenDo (eAnd (eLe (getVar 5) (pushNat 1))
                         (eAnd (eGe (getVar 6) (pushNat 1)) (eLe (getVar 6) (pushNat 20)))) (seqList [
              ifThenElse (eLe (getVar 6) (pushNat 12))
                (setVar 24 (pushNat 4))
                (ifThenElse (eLe (getVar 6) (pushNat 18))
                  (setVar 24 (pushNat 5))
                  (setVar 24 (pushNat 6))),
              setVar 25 (eAdd (pushNat 5702) (eAdd (eMul (getVar 24) (pushNat 1568))
                (eMul (getVar 6) (pushNat 98)))),
              whenDo (eAnd (eEq (getVar 24) (getVar 22)) (eEq (getVar 4) (getVar 25)))
                (setVar 7 (getVar 24))
            ])
          ])
        ]),
        setVar 22 (eAdd (getVar 22) (pushNat 1))])) :=
  hoare_while hR.halt hR.err (st_stable w _)
    (cond_st hR.halt (fun v => wz (v 7) &&& wz (wgt (v 22) 6))
      (fun v F _ hv => by rw [← hv 7 (by decide), ← hv 22 (by decide)]; rfl))
    (st_split (fun v => v 22) fun k => hoare_weaken
      (fun s hs => st_weaken (fun _ ⟨⟨⟨pa, h4, _, _⟩, hc⟩, e⟩ => E0.of_loop_guard pa h4 e hc) s hs)
      (fun _ h => h) (fun _ h => h) (probe_body hR k))

/-- A rank was found, with its header read. -/
def HB (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  PA cd v ∧ v 7 = k ∧ v 5 = pkfPm cd k ∧ v 6 = pkfVr cd k ∧ 4 ≤ k ∧ k ≤ 6 ∧ Probe cd k ∧
  v 10 = pkfHdr cd k ∧ v 23 = pkfHw cd k

/-- `bFresh` as the verifier computes it. -/
def bFreshOf (cd : Bytes) (k : Nat) : Nat := bsw ((pkfHw cd k >>> 96) &&& pkfMask64)

/-- What the header checks leave as facts about the call data at rank `k`. -/
def HF (cd : Bytes) (k : Nat) : Prop :=
  4 ≤ k ∧ k ≤ 6 ∧ Probe cd k ∧ cdw cd 4 ≠ 0 ∧ cdw cd 36 ≠ 0 ∧
  cdw cd 68 ≤ 0x100000 ∧ pkfLen cd ≤ 0x100000 ∧ pkfBase cd + pkfLen cd ≤ cd.length ∧
  (pkfHw cd k >>> 192) % 256 < 64 ∧ (pkfHw cd k >>> 160) % 2 ^ 32 = 0 ∧
  0 < bFreshOf cd k ∧ bFreshOf cd k ≤ pkfExpectedBFreshMax (pkfVr cd k)

/-- The variables the rest of the head reads. -/
def HK (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  v 1 = cdw cd 4 ∧ v 2 = cdw cd 36 ∧ v 3 = pkfBase cd ∧ v 5 = pkfPm cd k ∧ v 6 = pkfVr cd k ∧
  v 7 = k ∧ v 10 = pkfHdr cd k ∧ v 24 = pkfExpectedBFreshMax (pkfVr cd k) ∧
  v 8 = bFreshOf cd k ∧ v 9 = (pkfHw cd k >>> 192) % 256

theorem HK_set {cd : Bytes} {k : Nat} {v : Nat → Nat} (x : Nat) {i : Nat}
    (hi : i = 25 ∨ i = 26 ∨ i = 36 ∨ i = 42 ∨ i = 43 ∨ i = 44) (h : HK cd k v) :
    HK cd k (setv v i x) := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa only [HK, setv, Nat.reduceEqDiff, ↓reduceIte] using h

theorem and_mask32 (x : Nat) : x &&& pkfMask32 = x % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod x 32


theorem checked_fresh_bound {cd : Bytes} {k : Nat} {v : Nat → Nat}
    (pa : PA cd v) (rank : v 7 = k) (mode : v 5 = pkfPm cd k) (rings : v 6 = pkfVr cd k)
    (lo : 4 ≤ k) (hi : k ≤ 6) (probe : Probe cd k) (off : v 10 = pkfHdr cd k)
    (nonce : (pkfHw cd k >>> 192) % 256 < 64) (epoch : (pkfHw cd k >>> 160) % 2^32 = 0)
    (h9 : v 9 = (pkfHw cd k >>> 192) % 256) (h8 : v 8 = bFreshOf cd k)
    (h24 : v 24 = pkfExpectedBFreshMax (pkfVr cd k))
    (hc : wz (v 8) ||| wgt (v 8) (v 24) = 0) : HF cd k ∧ HK cd k v := by
  obtain ⟨p1,p2,p3,_,p68,pl,pbl,p4n,p36n⟩ := pa
  rw [wz_eq, wgt_eq, or01, ite01_eq_zero, h8, h24] at hc
  exact ⟨⟨lo,hi,probe,p4n,p36n,p68,pl,pbl,nonce,epoch,by omega,by omega⟩,
    p1,p2,p3,mode,rings,rank,off,h24,h8,h9⟩

theorem head_live (hR : Rejects R) (hrank : 0 < rank) :
    EvmHoare pikkuFoldVerifierProg.fns ctx rank hidden (St w fun _ => True)
      (St w fun v => ∃ k, HK ctx.calldata k v ∧
        v 26 = cdw ctx.calldata (pkfHdr ctx.calldata k + 20) ∧ HF ctx.calldata k ∧
        cdw ctx.calldata (pkfHdr ctx.calldata k + 52) >>> 160 = cdw ctx.calldata 36 >>> 160) R
      (seqList pkfReceiptHead) := by
  have hfn : pikkuFoldVerifierProg.fns[0]? = some pkfFnBswap64 := rfl
  have hl := len_mod_le ctx.calldata
  unfold pkfReceiptHead
  refine hoare_cons (novalue_st hR "TransferFailed()") ?_
  refine hoare_cons (require_st (Q := fun _ => True) hR "InvalidTerms()"
    (fun _ => wz (wlt (ctx.calldata.length % 2 ^ 256) 132)) (fun _ _ _ _ => rfl)
    (fun _ _ _ => trivial)) ?_
  refine hoare_cons (set_st (Q := fun v => v 1 = cdw ctx.calldata 4) hR.halt (by decide)
    (fun _ => cdw ctx.calldata 4) (fun _ _ => cdw_lt _ _) (fun _ _ _ _ => rfl)
    (fun v _ => by simp [setv])) ?_
  refine hoare_cons (set_st (Q := fun v => v 1 = cdw ctx.calldata 4 ∧ v 2 = cdw ctx.calldata 36)
    hR.halt (by decide) (fun _ => cdw ctx.calldata 36) (fun _ _ => cdw_lt _ _) (fun _ _ _ _ => rfl)
    (fun v hp => by simp [setv, hp])) ?_
  refine hoare_cons (set_st (Q := fun v => v 1 = cdw ctx.calldata 4 ∧ v 2 = cdw ctx.calldata 36 ∧
      v 22 = cdw ctx.calldata 68)
    hR.halt (by decide) (fun _ => cdw ctx.calldata 68) (fun _ _ => cdw_lt _ _) (fun _ _ _ _ => rfl)
    (fun v hp => by simp [setv, hp])) ?_
  refine hoare_cons (require_st (Q := fun v => v 1 = cdw ctx.calldata 4 ∧ v 2 = cdw ctx.calldata 36 ∧
      v 22 = cdw ctx.calldata 68 ∧ 96 ≤ cdw ctx.calldata 68 ∧ cdw ctx.calldata 68 ≤ 0x100000 ∧
      36 + cdw ctx.calldata 68 ≤ ctx.calldata.length) hR "InvalidTerms()"
    (fun v => wz (wlt (v 22) 96) &&& (wz (wgt (v 22) 0x100000) &&&
      wz (wgt (wadd 36 (v 22)) (ctx.calldata.length % 2 ^ 256))))
    (fun v F _ hv => by rw [← hv 22 (by decide)]; rfl)
    (fun v ⟨h1, h2, h22⟩ hc => by
      rw [wz_wlt, wz_wgt, wz_wgt, and01, and01, cond01] at hc
      obtain ⟨c1, c2, c3⟩ := hc
      rw [h22] at c1 c2 c3
      rw [wadd_small (by omega)] at c3
      exact ⟨h1, h2, h22, c1, c2, by omega⟩)) ?_
  refine hoare_cons (set_st (Q := fun v => v 1 = cdw ctx.calldata 4 ∧ v 2 = cdw ctx.calldata 36 ∧
      v 22 = cdw ctx.calldata 68 ∧ 96 ≤ cdw ctx.calldata 68 ∧ cdw ctx.calldata 68 ≤ 0x100000 ∧
      36 + cdw ctx.calldata 68 ≤ ctx.calldata.length ∧ v 4 = pkfLen ctx.calldata)
    hR.halt (by decide) (fun v => cdw ctx.calldata (wadd 4 (v 22))) (fun _ _ => cdw_lt _ _)
    (fun v F _ hv => by rw [← hv 22 (by decide)]; rfl)
    (fun v ⟨h1, h2, h22, c1, c2, c3⟩ => by
      simp only [setv]
      refine ⟨h1, h2, h22, c1, c2, c3, ?_⟩
      simp only [↓reduceIte]
      rw [h22, wadd_small (by omega)]; rfl)) ?_
  refine hoare_cons (set_st (Q := fun v => v 1 = cdw ctx.calldata 4 ∧ v 2 = cdw ctx.calldata 36 ∧
      96 ≤ cdw ctx.calldata 68 ∧ cdw ctx.calldata 68 ≤ 0x100000 ∧
      36 + cdw ctx.calldata 68 ≤ ctx.calldata.length ∧ v 4 = pkfLen ctx.calldata ∧
      v 3 = pkfBase ctx.calldata)
    hR.halt (by decide) (fun v => wadd 36 (v 22)) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 22 (by decide)]; rfl)
    (fun v ⟨h1, h2, h22, c1, c2, c3, h4⟩ => by
      simp only [setv]
      refine ⟨h1, h2, c1, c2, c3, h4, ?_⟩
      simp only [↓reduceIte]
      rw [h22, wadd_small (by omega)]; rfl)) ?_
  refine hoare_cons (require_st (Q := fun v => v 1 = cdw ctx.calldata 4 ∧ v 2 = cdw ctx.calldata 36 ∧
      v 3 = pkfBase ctx.calldata ∧ v 4 = pkfLen ctx.calldata ∧
      cdw ctx.calldata 68 ≤ 0x100000 ∧ pkfLen ctx.calldata ≤ 0x100000 ∧
      pkfBase ctx.calldata + pkfLen ctx.calldata ≤ ctx.calldata.length) hR "InvalidTerms()"
    (fun v => wz (wgt (v 4) 0x100000) &&& wz (wgt (wadd (v 3) (v 4)) (ctx.calldata.length % 2 ^ 256)))
    (fun v F _ hv => by rw [← hv 3 (by decide), ← hv 4 (by decide)]; rfl)
    (fun v ⟨h1, h2, c1, c2, c3, h4, h3⟩ hc => by
      rw [wz_wgt, wz_wgt, and01, cond01] at hc
      obtain ⟨d1, d2⟩ := hc
      rw [h4] at d1
      rw [h3, h4, wadd_small (by unfold pkfBase; omega)] at d2
      exact ⟨h1, h2, h3, h4, c2, d1, by omega⟩)) ?_
  refine hoare_cons (guard_st (Q := PA ctx.calldata) hR (fun v => wz (v 1) ||| wz (v 2))
    (fun v F _ hv => by rw [← hv 1 (by decide), ← hv 2 (by decide)]; rfl)
    (fun _ args hc => PA.of_sentinels args hc)) ?_
  -- The rank probe.
  refine hoare_cons (set_st (Q := fun v => PA ctx.calldata v ∧ v 7 = 0) hR.halt (by decide)
    (fun _ => 0) (fun _ _ => by decide) (fun _ _ _ _ => rfl)
    (fun v pa => ⟨PA_set _ (by decide) pa, setv_same _ _ _⟩)) ?_
  refine hoare_cons (set_st (Q := LI ctx.calldata) hR.halt (by decide)
    (fun _ => 4) (fun _ _ => by decide) (fun _ _ _ _ => rfl)
    (fun v ⟨pa, h7⟩ => ⟨PA_set _ (by decide) pa, by rw [setv_same], by rw [setv_same]; decide,
      .inl (by rw [setv_ne _ _ (by decide)]; exact h7)⟩)) ?_
  refine hoare_cons (probe_loop hR) ?_
  refine hoare_cons (guard_st (Q := fun v => PA ctx.calldata v ∧ Found ctx.calldata v) hR
    (fun v => wz (v 7)) (fun v F _ hv => by rw [← hv 7 (by decide)]; rfl)
    (fun v ⟨⟨pa, _, _, hf⟩, _⟩ hc => by
      rw [wz_eq, ite01_eq_zero] at hc
      exact ⟨pa, hf.resolve_left hc⟩)) ?_
  refine st_split (fun v => v 7) fun k => ?_
  -- The header at the found rank.
  refine hoare_cons (set_st (Q := fun v => PA ctx.calldata v ∧ v 7 = k ∧ v 5 = pkfPm ctx.calldata k ∧
      v 6 = pkfVr ctx.calldata k ∧ 4 ≤ k ∧ k ≤ 6 ∧ Probe ctx.calldata k ∧ v 10 = pkfHdr ctx.calldata k)
    hR.halt (by decide) (fun v => wadd (wadd (v 3) 32) (wmul (v 7) 1568))
    (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 3 (by decide), ← hv 7 (by decide)]; rfl)
    (fun v ⟨⟨pa, h4, h6, hp, h5, h6'⟩, e⟩ => by
      have hb := pkfBase_le pa
      have h3 := pa.2.2.1
      subst e
      refine ⟨PA_set _ (by decide) pa, by rw [setv_ne _ _ (by decide)], by rw [setv_ne _ _ (by decide)]; exact h5,
        by rw [setv_ne _ _ (by decide)]; exact h6', h4, h6, hp, ?_⟩
      rw [setv_same, h3, wadd_small (a := pkfBase ctx.calldata) (b := 32) (by omega),
        wmul_small (a := v 7) (b := 1568) (by omega), wadd_small (by omega)]
      rfl)) ?_
  refine hoare_cons (set_st (Q := HB ctx.calldata k) hR.halt (by decide)
    (fun v => cdw ctx.calldata (v 10)) (fun _ _ => cdw_lt _ _)
    (fun v F _ hv => by rw [← hv 10 (by decide)]; rfl)
    (fun v ⟨pa, h7, h5, h6, hk1, hk2, hp, h10⟩ => ⟨PA_set _ (by decide) pa,
      by rw [setv_ne _ _ (by decide)]; exact h7, by rw [setv_ne _ _ (by decide)]; exact h5,
      by rw [setv_ne _ _ (by decide)]; exact h6, hk1, hk2, hp,
      by rw [setv_ne _ _ (by decide)]; exact h10, by rw [setv_same, h10]; rfl⟩)) ?_
  refine hoare_cons (set_st (Q := fun v => HB ctx.calldata k v ∧ v 9 = (pkfHw ctx.calldata k >>> 192) % 256)
    hR.halt (by decide) (fun v => (v 23 >>> 192) &&& 0xff)
    (fun _ _ => by rw [and_ff]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    (fun v F _ hv => by rw [← hv 23 (by decide)]; rfl)
    (fun v h => ⟨by simpa only [HB, PA, setv, Nat.reduceEqDiff, ↓reduceIte] using h,
      by rw [setv_same, h.2.2.2.2.2.2.2.2, and_ff]⟩)) ?_
  refine hoare_cons (guard_st (Q := fun v => HB ctx.calldata k v ∧
      (pkfHw ctx.calldata k >>> 192) % 256 < 64 ∧ v 9 = (pkfHw ctx.calldata k >>> 192) % 256) hR
    (fun v => wz (wlt (v 9) 64)) (fun v F _ hv => by rw [← hv 9 (by decide)]; rfl)
    (fun v ⟨h, h9⟩ hc => by
      rw [wz_wlt, ite01_eq_zero, h9] at hc
      exact ⟨h, by omega, h9⟩)) ?_
  refine hoare_cons (guard_st (Q := fun v => HB ctx.calldata k v ∧
      (pkfHw ctx.calldata k >>> 192) % 256 < 64 ∧ (pkfHw ctx.calldata k >>> 160) % 2 ^ 32 = 0 ∧
      v 9 = (pkfHw ctx.calldata k >>> 192) % 256) hR
    (fun v => wz (weq ((v 23 >>> 160) &&& pkfMask32) 0))
    (fun v F _ hv => by rw [← hv 23 (by decide)]; rfl)
    (fun v ⟨h, hr, h9⟩ hc => by
      rw [wz_weq, ite01_eq_zero, h.2.2.2.2.2.2.2.2, and_mask32] at hc
      exact ⟨h, hr, by simpa using hc, h9⟩)) ?_
  -- `bFresh`, little-endian.
  refine hoare_cons (bswap_call hR.halt hrank hfn (fun v => (v 23 >>> 96) &&& pkfMask64)
    (fun v F _ hv => and_lt (shr_lt _ (hv.lt (by decide))))
    (fun v F _ hv => by rw [← hv 23 (by decide)]; rfl)) ?_
  refine hoare_cons (set_stv (Q := fun v => HB ctx.calldata k v ∧
      (pkfHw ctx.calldata k >>> 192) % 256 < 64 ∧ (pkfHw ctx.calldata k >>> 160) % 2 ^ 32 = 0 ∧
      v 9 = (pkfHw ctx.calldata k >>> 192) % 256 ∧ v 8 = bFreshOf ctx.calldata k) hR.halt (by decide) (fun v => v 43)
    (fun v F _ hv => hv.lt (by decide))
    (fun v F _ hv => by rw [← hv 43 (by decide)]; rfl)
    (fun v' ⟨v, ⟨h, hr, he, h9⟩, h43, hfr⟩ => by
      have e : ∀ j, j ≠ 42 → j ≠ 43 → j ≠ 44 → j ≠ 8 → setv v' 8 (v' 43) j = v j := fun j a b c d => by
        rw [setv_ne _ _ d, hfr j a b c]
      obtain ⟨pa, h7, h5, h6, hk1, hk2, hp, h10, h23⟩ := h
      obtain ⟨p1, p2, p3, p4, pr⟩ := pa
      refine ⟨⟨⟨by rw [e 1 (by decide) (by decide) (by decide) (by decide)]; exact p1,
        by rw [e 2 (by decide) (by decide) (by decide) (by decide)]; exact p2,
        by rw [e 3 (by decide) (by decide) (by decide) (by decide)]; exact p3,
        by rw [e 4 (by decide) (by decide) (by decide) (by decide)]; exact p4, pr⟩,
        by rw [e 7 (by decide) (by decide) (by decide) (by decide)]; exact h7,
        by rw [e 5 (by decide) (by decide) (by decide) (by decide)]; exact h5,
        by rw [e 6 (by decide) (by decide) (by decide) (by decide)]; exact h6, hk1, hk2, hp,
        by rw [e 10 (by decide) (by decide) (by decide) (by decide)]; exact h10,
        by rw [e 23 (by decide) (by decide) (by decide) (by decide)]; exact h23⟩, hr, he,
        by rw [e 9 (by decide) (by decide) (by decide) (by decide)]; exact h9, ?_⟩
      rw [setv_same, h43, h23]; rfl)) ?_
  refine hoare_cons (set_st (Q := fun v => HB ctx.calldata k v ∧
      (pkfHw ctx.calldata k >>> 192) % 256 < 64 ∧ (pkfHw ctx.calldata k >>> 160) % 2 ^ 32 = 0 ∧
      v 9 = (pkfHw ctx.calldata k >>> 192) % 256 ∧
      v 8 = bFreshOf ctx.calldata k ∧ v 24 = pkfExpectedBFreshMax (pkfVr ctx.calldata k)) hR.halt
    (by decide) (fun v => (1 <<< (wadd (v 6) 9 / 2)) % 2 ^ 256) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 6 (by decide)]; rfl)
    (fun v ⟨h, hr, he, h9, h8⟩ => by
      have hvr := h.2.2.2.2.2.2.1.2.2.2.2.2.1
      refine ⟨by simpa only [HB, PA, setv, Nat.reduceEqDiff, ↓reduceIte] using h, hr, he,
        by rw [setv_ne _ _ (by decide)]; exact h9, by rw [setv_ne _ _ (by decide)]; exact h8, ?_⟩
      rw [setv_same, h.2.2.2.1, wadd_small (by omega)]
      unfold pkfExpectedBFreshMax
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))])) ?_
  refine hoare_cons (guard_st (Q := fun v => HF ctx.calldata k ∧ HK ctx.calldata k v) hR
    (fun v => wz (v 8) ||| wgt (v 8) (v 24))
    (fun v F _ hv => by rw [← hv 8 (by decide), ← hv 24 (by decide)]; rfl)
    (fun _ ⟨⟨pa,h7,h5,h6,hk1,hk2,hp,h10,_⟩,hr,he,h9,h8,h24⟩ hc =>
      checked_fresh_bound pa h7 h5 h6 hk1 hk2 hp h10 hr he h9 h8 h24 hc)) ?_
  -- The verifying key and `cm_fresh` digests: memory above `0x600`, variables 25, 26, 36, 42-44.
  have frK : Framed fun v => HF ctx.calldata k ∧ HK ctx.calldata k v := fun v v' ⟨hf, hk⟩ e =>
    ⟨hf, by
      obtain ⟨h1, h2, h3, h5, h6, h7, h10, h24, h8, h9⟩ := hk
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (rw [e 8 (by decide) (by decide) (by decide) (by decide)]; assumption)
        | (rw [e 9 (by decide) (by decide) (by decide) (by decide)]; assumption)
        | (rw [e 1 (by decide) (by decide) (by decide) (by decide)]; assumption)
        | (rw [e 2 (by decide) (by decide) (by decide) (by decide)]; assumption)
        | (rw [e 3 (by decide) (by decide) (by decide) (by decide)]; assumption)
        | (rw [e 5 (by decide) (by decide) (by decide) (by decide)]; assumption)
        | (rw [e 6 (by decide) (by decide) (by decide) (by decide)]; assumption)
        | (rw [e 7 (by decide) (by decide) (by decide) (by decide)]; assumption)
        | (rw [e 10 (by decide) (by decide) (by decide) (by decide)]; assumption)
        | (rw [e 24 (by decide) (by decide) (by decide) (by decide)]; assumption)⟩
  refine hoare_cons (high_st hR.halt fun v F _ _ =>
    ⟨_, rfl, fun j hj => upd_apart _ _ _ (.inl (Nat.lt_of_lt_of_le hj (by decide)))⟩) ?_
  refine hoare_cons (high_st hR.halt fun v F _ _ =>
    ⟨_, rfl, fun j hj => upd_apart _ _ _ (.inl (Nat.lt_of_lt_of_le hj (by decide)))⟩) ?_
  refine hoare_cons (desc_spec hR hrank hfn frK) ?_
  refine hoare_cons (guard_any hR fun v F _ _ => ⟨_, rfl⟩) ?_
  refine hoare_cons (set_st (Q := fun v => HF ctx.calldata k ∧ HK ctx.calldata k v) hR.halt
    (by decide) (fun v => wmul (v 7) 1568) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 7 (by decide)]; rfl)
    (fun v ⟨hf, hk⟩ => ⟨hf, HK_set _ (.inl rfl) hk⟩)) ?_
  refine hoare_cons (high_st hR.halt fun v F _ _ =>
    ⟨_, rfl, fun j hj => upd_apart _ _ _ (.inl (Nat.lt_of_lt_of_le hj (by decide)))⟩) ?_
  refine hoare_cons (high_st hR.halt fun v F _ _ =>
    ⟨_, rfl, fun j hj => upd_apart _ _ _ (.inl (Nat.lt_of_lt_of_le hj (by decide)))⟩) ?_
  refine hoare_cons (set_any (Q := fun v => HF ctx.calldata k ∧ HK ctx.calldata k v) hR.halt
    (by decide) (fun v F _ _ => ⟨_, rfl, U256.toNat_lt _⟩)
    (fun v x ⟨hf, hk⟩ => ⟨hf, HK_set _ (.inr (.inl rfl)) hk⟩)) ?_
  refine hoare_cons (guard_st (Q := fun v => HF ctx.calldata k ∧ HK ctx.calldata k v ∧
      v 26 = cdw ctx.calldata (pkfHdr ctx.calldata k + 20)) hR
    (fun v => wz (weq (v 26) (cdw ctx.calldata (wadd (v 10) 20))))
    (fun v F _ hv => by rw [← hv 26 (by decide), ← hv 10 (by decide)]; rfl) ?_) ?_
  · intro v ⟨hf, hk⟩ hc
    have hbase := hf.2.2.2.2.2.1
    have hk6 := hf.2.1
    rw [wz_weq, ite01_eq_zero, hk.2.2.2.2.2.2.1, wadd_small (by unfold pkfHdr pkfBase; omega)] at hc
    exact ⟨hf, hk, by simpa using hc⟩
  -- The header binding.
  refine guard_st (Q := fun v => ∃ k, HK ctx.calldata k v ∧
      v 26 = cdw ctx.calldata (pkfHdr ctx.calldata k + 20) ∧ HF ctx.calldata k ∧
      cdw ctx.calldata (pkfHdr ctx.calldata k + 52) >>> 160 = cdw ctx.calldata 36 >>> 160) hR
    (fun v => wz (weq (cdw ctx.calldata (wadd (v 10) 52) >>> 160) (v 2 >>> 160)))
    (fun v F _ hv => by rw [← hv 10 (by decide), ← hv 2 (by decide)]; rfl) ?_
  intro v ⟨hf, hk, h26⟩ hc
  have h2 := hk.2.1
  have h10 := hk.2.2.2.2.2.2.1
  rw [wz_weq, ite01_eq_zero, h10, h2, wadd_small] at hc
  · exact ⟨k, hk, h26, hf, by simpa using hc⟩
  · have := hf.2.2.2.2.2.1
    have := hf.2.1
    unfold pkfHdr pkfBase; omega

theorem head_spec (hR : Rejects R) (hrank : 0 < rank) :
    EvmHoare pikkuFoldVerifierProg.fns ctx rank hidden (St w fun _ => True)
      (St w fun _ => ∃ k, HF ctx.calldata k ∧
        cdw ctx.calldata (pkfHdr ctx.calldata k + 52) >>> 160 = cdw ctx.calldata 36 >>> 160) R
      (seqList pkfReceiptHead) := by
  exact hoare_weaken (fun _ h => h)
    (st_weaken fun _ ⟨k, _, _, h⟩ => ⟨k, h⟩) (fun _ h => h) (head_live hR hrank)

end Head

section Whole
variable {ctx : CallContext} {rank hidden : Nat} {w : World}

/-! ## The whole verifier -/

/-- The header facts at rank `k`, as the head leaves them. -/
def HeaderOk (cd : Bytes) (k : Nat) : Prop :=
  HF cd k ∧ cdw cd (pkfHdr cd k + 52) >>> 160 = cdw cd 36 >>> 160

/-- `verifyReceipt`: whatever the body does, a nonzero output means the head's facts hold. -/
theorem receipt_spec (hrank : 0 < rank) :
    EvmHoare pikkuFoldVerifierProg.fns ctx rank hidden (St w fun _ => True) (fun _ => True)
      (Accepts (∃ k, HeaderOk ctx.calldata k)) pkfVerifyReceipt := by
  refine hoare_seq (head_spec (rejects_accepts _) hrank) ?_
  intro s ⟨_, hk, _⟩
  cases evalStmt pikkuFoldVerifierProg.fns ctx rank pkfReceiptBody hidden s with
  | cont _ => trivial
  | halt o => exact accepts_of _ hk o

/-- The selectors that run `pkfVerifyReceipt`. -/
def selReceipt : Nat := (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat
def selPikkuFold : Nat := (abiSelector32 "verifyPikkuFold(bytes32,bytes32,bytes)").toNat

/-- The call data's selector word. -/
def selectorOf (cd : Bytes) : Nat := cdw cd 0 >>> 224

theorem dispatch_spec {C : Prop} (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (receipt : EvmHoare pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size 0
      (St w fun _ => True) (fun _ => True) (Accepts C) pkfVerifyReceipt) :
    EvmHoare pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size 0 (St w fun _ => True)
      (fun _ => True) (Accepts C) pikkuFoldVerifierProg.main := by
  have hR := rejects_accepts C
  have hA : selReceipt < 2 ^ 256 :=
    Nat.lt_trans (UInt32.toNat_lt _) (by decide)
  have hB : selPikkuFold < 2 ^ 256 :=
    Nat.lt_trans (UInt32.toNat_lt _) (by decide)
  have sT : Stable fun _ => True := fun _ _ _ _ _ => trivial
  refine ite_gen hR.halt sT (fun _ => wlt (ctx.calldata.length % 2 ^ 256) 4)
    (fun _ _ _ _ => rfl) ?_ ?_
  · exact hoare_weaken (fun _ _ => trivial) (fun _ h => h.elim) (fun o h => hR.rev o h)
      (revertErr_halts _ _ _ _ _)
  refine hoare_cons (set_st (Q := fun v => v 0 = selectorOf ctx.calldata) hR.halt (by decide)
    (fun _ => selectorOf ctx.calldata) (fun _ _ => shr_lt _ (cdw_lt _ _)) (fun _ _ _ _ => rfl)
    (fun v _ => setv_same _ _ _)) ?_
  refine ite_gen hR.halt sT (fun v => weq (v 0) (selReceipt % 2 ^ 256) ||| weq (v 0) (selPikkuFold % 2 ^ 256))
    (fun v F _ hv => by
      rw [← hv 0 (by decide)]
      have e81 : ∀ (G : Nat → UInt8) a st, pstep ctx.calldata (.coreOp 81) (G, a :: st) =
          some (G, Bytes.toNat (rd G a 32) :: st) := fun _ _ _ => rfl
      have e20 : ∀ (G : Nat → UInt8) a b st, pstep ctx.calldata (.coreOp 20) (G, a :: b :: st) =
          some (G, (if a = b then 1 else 0) :: st) := fun _ _ _ _ => rfl
      have e23 : ∀ (G : Nat → UInt8) a b st, pstep ctx.calldata (.coreOp 23) (G, a :: b :: st) =
          some (G, (a ||| b) :: st) := fun _ _ _ _ => rfl
      simp only [eOr, eEq, binOp, seqList, pushU32, prun, prun_pushNat, getVar, eMload, unOp, varAddr,
        Option.bind_some, selReceipt, selPikkuFold, e81, e20, e23]
      rfl) ?_ ?_
  · exact hoare_weaken (fun s h => st_weaken (fun _ _ => trivial) s h) (fun _ h => h) (fun _ h => h)
      receipt
  · refine hoare_weaken (fun s ⟨v, ⟨h0, hc⟩, _⟩ => ?_) (fun _ h => h) (fun _ h => h) (hoare_false _)
    rw [weq_eq, weq_eq, or01, ite01_eq_zero, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB, h0] at hc
    exact hc hsel

theorem main_spec (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold) :
    EvmHoare pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size 0 (St w fun _ => True)
      (fun _ => True) (Accepts (∃ k, HeaderOk ctx.calldata k)) pikkuFoldVerifierProg.main := by
  exact dispatch_spec hsel (receipt_spec (rank := pikkuFoldVerifierProg.fns.size) (hidden := 0) (w := w) (by decide))

end Whole

/-- **The seam.** A frame running the compiled PikkuFold verifier on call data whose selector is
`verifyReceipt` or `verifyPikkuFold`, from an empty stack, that finishes with a nonzero output
byte, had call data whose header at some rank `k` passes every header check. -/
theorem pkf_true_header {code : ByteArray} (hComp : pikkuFoldVerifierProg.compile = .ok code)
    {ctx : CallContext} (hCode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    Accepts (∃ k, HeaderOk ctx.calldata k) (Frame.run ⟨0, ctx, s⟩) := by
  refine Tactics.hoare_to_jaune_run hComp hCode (P := St s.world fun _ => True) ?_
    (fun _ _ => fun ⟨b, hb, _⟩ => absurd hb (List.not_mem_nil)) (main_spec hsel) s hEmpty
    (st_entry s hEmpty)
  intro e₁ e₂ ho h
  match e₁, e₂, ho with
  | .ok (.finished _ _), .ok (.finished _ _), ⟨ho, _⟩ => exact fun ht => h (ho ▸ ht)
  | .ok (.reverted _ _), _, _ => trivial
  | .ok (.halted _ _), _, _ => trivial
  | .error _, _, _ => trivial


/-! ## In `PkfkWireAcceptance`'s terms -/

/-- The header conjuncts of `PkfkWireAcceptance.accepted`. -/
def headerAccepted (a : PkfkWireAcceptance) : Prop :=
  a.vkDigest ≠ 0 ∧
  a.statementsRoot ≠ 0 ∧
  a.projMode ≤ 1 ∧
  1 ≤ a.vRings ∧ a.vRings ≤ 20 ∧
  a.kappa = pkfExpectedKappa a.vRings ∧
  a.envelopeLen = pkfEnvelopeByteLen a.vRings ∧
  a.epoch = 0 ∧
  a.rejNonce < 64 ∧
  0 < a.bFresh ∧ a.bFresh ≤ pkfExpectedBFreshMax a.vRings ∧
  a.headerBindMatches = true

/-- The conjuncts `pkfReceiptBody` decides. -/
def tailAccepted (a : PkfkWireAcceptance) : Prop :=
  a.cmFreshCanonical = true ∧
  a.jlNormSq ≤ 544 * a.bFresh * a.bFresh ∧
  a.sumcheckMatches = true ∧
  a.chalOpNormSq ≤ pkfOp18MaxSq

theorem accepted_iff (a : PkfkWireAcceptance) : a.accepted ↔ headerAccepted a ∧ tailAccepted a := by
  simp only [PkfkWireAcceptance.accepted, headerAccepted, tailAccepted, and_assoc]

theorem word_ne_zero {x : Nat} (hx : x < 2 ^ 256) (h : x ≠ 0) : BitVec.ofNat 256 x ≠ 0 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact h this

/-- The decoded header of call data that passed the head is accepted, whatever the tail fields. -/
theorem headerOk_accepted {cd : Bytes} {k : Nat} (h : HeaderOk cd k) (t : PkfkTail) :
    headerAccepted (pkfDecode cd k t) := by
  obtain ⟨⟨_, _, hp, h4, h36, _, _, _, hr, he, hb0, hb1⟩, hbind⟩ := h
  obtain ⟨_, _, _, hpm, hv1, hv2, hk, hlen⟩ := hp
  have hbf : bswap64 ((pkfHw cd k >>> 96) % 2 ^ 64) = bFreshOf cd k := by
    unfold bFreshOf
    rw [bsw_eq, show pkfMask64 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  refine ⟨word_ne_zero (cdw_lt _ _) h4, word_ne_zero (cdw_lt _ _) h36, hpm, hv1, hv2, hk.symm, ?_,
    he, hr, ?_, ?_, decide_eq_true hbind⟩
  · show pkfLen cd = pkfEnvelopeByteLen (pkfVr cd k)
    rw [hlen, pkfEnvelopeByteLen, hk]
  · show 0 < bswap64 _; rw [hbf]; exact hb0
  · show bswap64 _ ≤ _; rw [hbf]; exact hb1

theorem accepts_mono {C D : Prop} (h : C → D) : ∀ o, Accepts C o → Accepts D o
  | .ok (.finished _ _), a => fun ht => h (a ht)
  | .ok (.reverted _ _), _ => trivial
  | .ok (.halted _ _), _ => trivial
  | .error _, _ => trivial

/-- **The seam in `PkfkWireAcceptance`'s terms.** When the compiled PikkuFold verifier, called with
`verifyReceipt` or `verifyPikkuFold`, finishes with a nonzero output byte, some rank `k` makes the
record decoded from the call data satisfy every header conjunct of `accepted`, for any values of the
four fields the body decides. -/
theorem pkf_true_accepts_header {code : ByteArray} (hComp : pikkuFoldVerifierProg.compile = .ok code)
    {ctx : CallContext} (hCode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    Accepts (∃ k, ∀ t, headerAccepted (pkfDecode ctx.calldata k t)) (Frame.run ⟨0, ctx, s⟩) :=
  accepts_mono (fun ⟨k, h⟩ => ⟨k, headerOk_accepted h⟩) _ (pkf_true_header hComp hCode hsel s hEmpty)

/-- A zero `vkDigest` word never gets a `true`: every finishing run returns only zero bytes. -/
theorem pkf_zero_vk_never_true {code : ByteArray} (hComp : pikkuFoldVerifierProg.compile = .ok code)
    {ctx : CallContext} (hCode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (hz : cdw ctx.calldata 4 = 0) (s : Frame.State) (hEmpty : s.machine.stack = []) :
    Accepts False (Frame.run ⟨0, ctx, s⟩) :=
  accepts_mono (fun ⟨_, h⟩ => h.1.2.2.2.1 hz) _ (pkf_true_header hComp hCode hsel s hEmpty)

end Dreggference.Evm.PikkuFoldSeam

#assert_std_axioms
  Dreggference.Evm.Straight.line_mstore8
  Dreggference.Evm.PikkuFoldSeam.returnFalse_spec
  Dreggference.Evm.PikkuFoldSeam.probe_body
  Dreggference.Evm.PikkuFoldSeam.probe_loop
  Dreggference.Evm.PikkuFoldSeam.desc_spec
  Dreggference.Evm.PikkuFoldSeam.head_live
  Dreggference.Evm.PikkuFoldSeam.dispatch_spec
  Dreggference.Evm.PikkuFoldSeam.head_spec
  Dreggference.Evm.PikkuFoldSeam.receipt_spec
  Dreggference.Evm.PikkuFoldSeam.main_spec
  Dreggference.Evm.PikkuFoldSeam.bsw_eq
  Dreggference.Evm.PikkuFoldSeam.accepted_iff
  Dreggference.Evm.PikkuFoldSeam.headerOk_accepted
  Dreggference.Evm.PikkuFoldSeam.pkf_true_header
  Dreggference.Evm.PikkuFoldSeam.pkf_true_accepts_header
  Dreggference.Evm.PikkuFoldSeam.pkf_zero_vk_never_true

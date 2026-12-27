-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3OrdinaryProg

/-!
# The prefix of the ordinary tape

`P3NativeOrdinary.bitWeights n first` runs the first `first / 4` instructions of the tape, the
prefix that computes the 64 bit weights of `u[0:6]`. A prefix instruction is four bytes: the
product flag in the top bit and the first register number in the other fifteen bits of the
first half, the second register number in the second half (`P3OrdinaryProg.pins`).

The prefix runs before the statement words are projected, so the registers `q ..< n0` of those
projections do not yet hold their values. `fitsOf n0 q p` requires that no prefix operation reads
them (`Clean`, `clean_of`); `prefix_spec` then shows that `bitWeights n0 (4 * p.cut)` leaves every register below
`n0 + p.cut` outside `q ..< n0` holding its `den` value, from registers below `q` holding the
inputs.
-/

namespace Dreggference.Evm.P3OrdinaryPrefix
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryProg
open Dreggference.Evm.P3OrdinaryTape (den regBase opVal encode Program)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep)
open Dreggference.Evm.P3WideTimes (word word_length scratch scratch_frame times_words productNat_lt)
open Dreggference.Evm.P3WideField (productNat)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
set_option autoImplicit false

/-! ## The loop as written -/

/-- The register operand load of a prefix instruction. -/
def ldX (off : Nat) : EvmStmt :=
  EvmDsl.eMload (EvmDsl.eAdd (EvmDsl.pushNat P3NativeOrdinary.regs) (P3NativeOrdinary.operand 0 off))

def flagS : EvmStmt := EvmDsl.eShr (P3NativeOrdinary.readAt 0) (EvmDsl.pushNat 255)

def toDst (v : EvmStmt) : EvmStmt := EvmDsl.mstore (EvmDsl.eMload (EvmDsl.pushNat 0x420)) v

def preBody : EvmStmt :=
  .seq (.seq flagS (.ifNz (toDst (P3Wide.times (ldX 235) (ldX 219))) (toDst (EvmDsl.eXor (ldX 235) (ldX 219)))))
    (.seq (P3NativeOrdinary.inc P3NativeOrdinary.pos 4) (P3NativeOrdinary.inc P3NativeOrdinary.dst 32))

theorem bitWeights_eq (n first : Nat) : P3NativeOrdinary.bitWeights n first =
    .seq (EvmDsl.mstore (EvmDsl.pushNat 0x400) (EvmDsl.pushNat 0x30000))
      (.seq (EvmDsl.mstore (EvmDsl.pushNat 0x420) (EvmDsl.pushNat (P3NativeOrdinary.reg n)))
        (.whileNz (moreS (0x30000 + first)) preBody)) := rfl

set_option maxRecDepth 100000 in
theorem flag_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) :
    prun cd flagS (F, st) = some (F, val F (val F 0x400) >>> 255 :: st) := rfl

set_option maxRecDepth 100000 in
theorem ldX_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) : ∀ off, off = 235 ∨ off = 219 →
    prun cd (ldX off) (F, st) = some (F, val F ((8352 + opnd F 0 off) % 2 ^ 256) :: st)
  | _, .inl rfl => rfl
  | _, .inr rfl => rfl

set_option maxRecDepth 100000 in
theorem toDst_run (cd : Bytes) (F : Nat → UInt8) (v : Nat) (st : List Nat) :
    prun cd (.seq (EvmDsl.eMload (EvmDsl.pushNat 0x420)) (.prim (.coreOp 0x52))) (F, v :: st) =
      some (upd F (val F 0x420) (word v), st) := rfl

set_option maxRecDepth 100000 in
theorem xorDst_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) :
    prun cd (toDst (EvmDsl.eXor (ldX 235) (ldX 219))) (F, st) =
      some (upd F (val F 0x420) (word (val F ((8352 + opnd F 0 235) % 2 ^ 256) ^^^
        val F ((8352 + opnd F 0 219) % 2 ^ 256))), st) := by
  simp only [toDst, EvmDsl.mstore, EvmDsl.eXor, EvmDsl.binOp, EvmDsl.seqList, prun]
  rw [ldX_run _ _ _ _ (.inr rfl), Option.bind_some, ldX_run _ _ _ _ (.inl rfl)]
  rfl

/-! ## Decoding a prefix instruction -/

/-- The instruction at `P` names registers `a` and `b` and has product flag `k`. -/
theorem decode_pre {F : Nat → UInt8} {P : Nat} {k : Bool} {a b : Nat}
    (h : rd F P 4 = u16 ((if k then 32768 else 0) + a) ++ u16 b) (ha : a < 2 ^ 15) (hb : b < 2 ^ 15)
    (hpos : val F 0x400 = P) :
    (8352 + opnd F 0 235) % 2 ^ 256 = regAt a ∧ (8352 + opnd F 0 219) % 2 ^ 256 = regAt b ∧
      val F (val F 0x400) >>> 255 = (if k then 1 else 0) := by
  have hA : (if k then 32768 else 0) + a < 2 ^ 16 := by split <;> omega
  have hB : b < 2 ^ 16 := by omega
  have hadr : addr (val F 0x400) (4 * 0) = P := by rw [hpos]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold opnd; rw [hadr, decode_hi h hA hB]
    have : ((if k then 32768 else 0) + a) % 2 ^ 15 = a := by split <;> omega
    rw [this, Nat.mod_eq_of_lt (by omega)]; unfold regAt regBase; omega
  · unfold opnd; rw [hadr, decode_lo h hA hB, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]
    unfold regAt regBase; omega
  · obtain ⟨r, hr, e⟩ := val_instr h hA hB
    rw [hpos, e, show (255 : Nat) = 224 + 31 from rfl, shift_top hr, Nat.shiftRight_eq_div_pow]
    cases k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.div_eq_of_lt (by omega)]
    · simp only [↓reduceIte]
      omega

/-! ## The loop -/

section Prefix
variable (p : Program) (n0 q : Nat) (inp : Nat → F) (T : Nat → UInt8)

/-- No prefix operation reads a register of `q ..< n0`. -/
def Clean : Prop :=
  ∀ k o, k < p.cut → p.ops[k]? = some o → (o.2.1 < q ∨ n0 ≤ o.2.1) ∧ (o.2.2 < q ∨ n0 ≤ o.2.2)

/-- `fitsOf` carries `Clean`. -/
theorem clean_of (wf : WF p n0 q) : Clean p n0 q := fun k o hk hop => wf.all.2.2 k hk o hop

/-- The interpreter after `i` prefix instructions. -/
structure PreAt (F : Nat → UInt8) (i : Nat) : Prop where
  tape : Above T F
  hi : i ≤ p.cut
  pos : val F 0x400 = 0x30000 + 4 * i
  dst : val F 0x420 = regAt (n0 + i)
  regs : ∀ r, r < n0 + i → (r < q ∨ n0 ≤ r) → val F (regAt r) = rep (den n0 p.ops inp r)

theorem PreAt.next {F G : Nat → UInt8} {i : Nat} (wf : WF p n0 q) (h : PreAt p n0 q inp T F i)
    (hi : i < p.cut) {o : P3OrdinaryProg.Op} (hop : p.ops[i]? = some o) (ca : o.2.1 < q ∨ n0 ≤ o.2.1)
    (cb : o.2.2 < q ∨ n0 ≤ o.2.2)
    (hG : Sets F G (n0 + i) (kval o.1 (val F (regAt o.2.1)) (val F (regAt o.2.2)))) :
    PreAt p n0 q inp T
      (upd (upd G 0x400 (word ((val G 0x400 + 4) % 2 ^ 256))) 0x420
        (word ((val (upd G 0x400 (word ((val G 0x400 + 4) % 2 ^ 256))) 0x420 + 32) % 2 ^ 256)))
      (i + 1) := by
  obtain ⟨hpre, _, _, _⟩ := wf.bounds
  obtain ⟨ra, rb⟩ := wf.reads i o hop
  have rge := regAt_ge (n0 + i)
  have rlt : regAt (n0 + i) + 32 ≤ 0x30000 := by unfold regAt regBase; omega
  have g400 : val G 0x400 = val F 0x400 := val_congr fun k h1 h2 => hG.rest k (by omega) (by omega)
  have g420 : val G 0x420 = val F 0x420 := val_congr fun k h1 h2 => hG.rest k (by omega) (by omega)
  have hpos : (val G 0x400 + 4) % 2 ^ 256 = 0x30000 + 4 * (i + 1) := by
    rw [g400, h.pos, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hpos]
  have v420 : val (upd G 0x400 (word (0x30000 + 4 * (i + 1)))) 0x420 = regAt (n0 + i) := by
    rw [val_upd_apart _ _ (word_length _) (by omega), g420, h.dst]
  rw [v420, show (regAt (n0 + i) + 32) % 2 ^ 256 = regAt (n0 + (i + 1)) by
    rw [Nat.mod_eq_of_lt (by omega)]; unfold regAt regBase; omega]
  have up (H : Nat → UInt8) (a1 : Nat) (v : Nat) (k : Nat) (hk : k < a1 ∨ a1 + 32 ≤ k) :
      upd H a1 (word v) k = H k := upd_apart H a1 (word v) (by rw [word_length]; exact hk)
  refine ⟨h.tape.step fun k hk => ?_, by omega, ?_, ?_, ?_⟩
  · rw [up _ _ _ k (by omega), up _ _ _ k (by omega), hG.rest k (by omega) (by omega)]
  · rw [val_upd_apart _ _ (word_length _) (by omega), val_word _ _ (by omega)]
  · exact val_word _ _ (by unfold regAt regBase at *; omega)
  · intro r hr hc
    rw [val_upd_apart _ _ (word_length _) (by unfold regAt regBase; omega),
      val_upd_apart _ _ (word_length _) (by unfold regAt regBase; omega)]
    by_cases e : r = n0 + i
    · subst e
      have hop' : p.ops[n0 + i - n0]? = some (o.1, o.2.1, o.2.2) := by
        rw [show n0 + i - n0 = i by omega, hop]
      rw [hG.val, h.regs _ (by omega) ca, h.regs _ (by omega) cb, kval_rep,
        den_at p.ops inp (by omega) hop' ra rb]
    · rw [val_congr fun k h1 h2 => hG.rest k (by unfold regAt regBase at *; omega)
          (by unfold regAt regBase at *; omega), h.regs r (by omega) hc]

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- One prefix instruction with its `pos` and `dst` increments. -/
theorem pre_step (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (wf : WF p n0 q) (htape : Holds T 0x30000 (bs (encode p)))
    {F : Nat → UInt8} {i : Nat} (h : PreAt p n0 q inp T F i) (hi : i < p.cut) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun s => ∃ G, Line w G [] s ∧ PreAt p n0 q inp T G (i + 1)) R preBody := by
  obtain ⟨hpre, hroom, hcut, hsz⟩ := wf.bounds
  have hlen : i < p.ops.toList.length := by simp; omega
  let o : P3OrdinaryProg.Op := p.ops.toList[i]
  have hop : p.ops[i]? = some o := by rw [← Array.getElem?_toList]; exact List.getElem?_eq_getElem hlen
  obtain ⟨ra, rb⟩ := wf.reads i o hop
  obtain ⟨ca, cb⟩ := clean_of p n0 q wf i o hi hop
  -- the instruction's bytes
  have ht := htape
  rw [encode_bytes] at ht
  have hc := Holds.flatMap pins_length ht.append.1 i (by simp; omega)
  have hoi : (p.ops.toList.take p.cut)[i]'(by simp; omega) = o := by simp [o]
  rw [hoi] at hc
  have hcF : rd F (0x30000 + 4 * i) 4 = u16 ((if o.1 then 32768 else 0) + o.2.1) ++ u16 o.2.2 := by
    rw [rd_congr (fun k hk _ => h.tape k (by omega))]; exact hc
  obtain ⟨dA, dB, dK⟩ := decode_pre hcF (by omega) (by omega) h.pos
  have rge := regAt_ge (n0 + i)
  have hd : val F 0x420 = regAt (n0 + i) := h.dst
  -- both branches end in `Sets` for register `n0 + i`
  let Mq : Frame.State → Prop := fun s =>
    ∃ G, Line w G [] s ∧ Sets F G (n0 + i) (kval o.1 (val F (regAt o.2.1)) (val F (regAt o.2.2)))
  have sMq : Stable Mq := fun s t ⟨G, hs, hg⟩ k e => ⟨G, line_stable w G [] s t hs k e, hg⟩
  have branch : EvmHoare fns ctx rank hidden (Line w F []) Mq R
      (.seq flagS (.ifNz (toDst (P3Wide.times (ldX 235) (ldX 219)))
        (toDst (EvmDsl.eXor (ldX 235) (ldX 219))))) := by
    refine hoare_seq (Tactics.hoare_weaken (fun _ h => h)
      (fun _ hs => branch_of_line (Ib := fun s => Line w F [] s ∧ o.1 = true)
        (Q := fun s => Line w F [] s ∧ o.1 = false)
        (fun hc t ht => ⟨ht, by cases e : o.1 <;> simp_all⟩)
        (fun hc t ht => ⟨ht, by cases e : o.1 <;> simp_all⟩) hs)
      (fun _ h => h) (prun_sound hR _ (flag_run ctx.calldata F []))) ?_
    refine hoare_if hR sMq ?_ ?_
    · intro s ⟨hs, hk⟩
      have ea := ldX_run ctx.calldata F [] 235 (.inl rfl)
      have eb := ldX_run ctx.calldata F [val F ((8352 + opnd F 0 235) % 2 ^ 256)] 219 (.inr rfl)
      rw [dA] at ea; rw [dA, dB] at eb
      have et := toDst_run ctx.calldata (scratch F (val F (regAt o.2.1)) (val F (regAt o.2.2)))
        (productNat (val F (regAt o.2.1)) (val F (regAt o.2.2))) []
      rw [val_scratch _ _ _ (by decide), hd] at et
      refine Tactics.hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, ?_⟩) (fun _ h => h)
        (hoare_seq (times_words hR hfn hrank (val_lt _ _) (val_lt _ _) (prun_sound hR _ ea)
          (prun_sound hR _ eb)) (prun_sound hR _ et)) s hs
      rw [show kval o.1 _ _ = productNat (val F (regAt o.2.1)) (val F (regAt o.2.2)) by
        unfold kval; rw [hk]; rfl]
      exact sets_mul F _ _ _ (by omega)
    · intro s ⟨hs, hk⟩
      have e := xorDst_run ctx.calldata F []
      rw [dA, dB, hd] at e
      refine Tactics.hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, ?_⟩) (fun _ h => h)
        (prun_sound hR _ e) s hs
      rw [show kval o.1 _ _ = val F (regAt o.2.1) ^^^ val F (regAt o.2.2) by unfold kval; rw [hk]; rfl]
      exact sets_xor F _ _ (Nat.xor_lt_two_pow (val_lt _ _) (val_lt _ _))
  refine hoare_seq branch ?_
  refine hoare_ex fun G => ?_
  intro s ⟨hs, hg⟩
  exact Tactics.hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, h.next p n0 q inp T wf hi hop ca cb hg⟩)
    (fun _ h => h) (prun_sound hR _ (incs_run ctx.calldata G [])) s hs

/-- After the two pointer stores, the prefix may read the decoded inputs,
but no register reserved for the later projection. -/
theorem prefix_entry (wf : WF p n0 q) {F : Nat → UInt8} (htF : Above T F)
    (hregs : ∀ r, r < q → val F (regAt r) = rep (inp r)) :
    let F1 := upd F (0x400 % 2 ^ 256) (word (0x30000 % 2 ^ 256))
    let F2 := upd F1 (0x420 % 2 ^ 256) (word (P3NativeOrdinary.reg n0 % 2 ^ 256))
    PreAt p n0 q inp T F2 0 := by
  dsimp only
  obtain ⟨hpre, _, _, _⟩ := wf.bounds
  let F1 := upd F (0x400 % 2 ^ 256) (word (0x30000 % 2 ^ 256))
  let F2 := upd F1 (0x420 % 2 ^ 256) (word (P3NativeOrdinary.reg n0 % 2 ^ 256))
  have e4 : (0x400 : Nat) % 2 ^ 256 = 0x400 := by decide
  have e42 : (0x420 : Nat) % 2 ^ 256 = 0x420 := by decide
  have pre0 : PreAt p n0 q inp T F2 0 := by
    refine ⟨htF.step (above_pointers F (0x30000 % 2 ^ 256) (P3NativeOrdinary.reg n0 % 2 ^ 256)),
      by omega, ?_, ?_, fun r hr hc => ?_⟩
    · show val (upd F1 _ _) _ = _
      rw [e42, val_upd_apart _ _ (word_length _) (by decide)]
      show val (upd F _ _) _ = _
      rw [e4, val_word _ _ (Nat.mod_lt _ (by decide))]
    · show val (upd F1 _ _) _ = _
      rw [e42, val_word _ _ (Nat.mod_lt _ (by decide)),
        Nat.mod_eq_of_lt (by unfold P3NativeOrdinary.reg P3NativeOrdinary.regs; omega), regAt_eq]
      rfl
    · have := regAt_ge r
      have hrq : r < q := by omega
      show val (upd F1 _ _) _ = _
      rw [e42, val_upd_apart _ _ (word_length _) (by omega)]
      show val (upd F _ _) _ = _
      rw [e4, val_upd_apart _ _ (word_length _) (by omega), hregs r hrq, den,
        if_pos (by omega)]
  exact pre0

/-- **The prefix**: `bitWeights n0 (4 * p.cut)` runs the `p.cut` prefix operations from registers
below `q` holding the inputs, and leaves every register below `n0 + p.cut` outside `q ..< n0`
holding its `den` value. -/
theorem prefix_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (wf : WF p n0 q)
    (htape : Holds T 0x30000 (bs (encode p))) :
    EvmHoare fns ctx rank hidden
      (fun s => ∃ F, Line w F [] s ∧ Above T F ∧ ∀ r, r < q → val F (regAt r) = rep (inp r))
      (fun s => ∃ F, Line w F [] s ∧ PreAt p n0 q inp T F p.cut) R
      (P3NativeOrdinary.bitWeights n0 (4 * p.cut)) := by
  obtain ⟨hpre, hroom, hcut, hsz⟩ := wf.bounds
  rw [bitWeights_eq]
  intro s ⟨F, hs, htF, hregs⟩
  let F1 := upd F (0x400 % 2 ^ 256) (word (0x30000 % 2 ^ 256))
  let F2 := upd F1 (0x420 % 2 ^ 256) (word (P3NativeOrdinary.reg n0 % 2 ^ 256))
  have pre0 := prefix_entry p n0 q inp T wf htF hregs
  have sI : Stable (fun s => ∃ F i, Line w F [] s ∧ PreAt p n0 q inp T F i) :=
    fun s t ⟨F, i, hs, ha⟩ k e => ⟨F, i, line_stable w F [] s t hs k e, ha⟩
  have loop : EvmHoare fns ctx rank hidden (fun s => ∃ F i, Line w F [] s ∧ PreAt p n0 q inp T F i)
      (fun s => ∃ F, Line w F [] s ∧ PreAt p n0 q inp T F p.cut) R
      (.whileNz (moreS (0x30000 + 4 * p.cut)) preBody) := by
    refine hoare_while hR hE
      (Ib := fun s => ∃ F i, Line w F [] s ∧ PreAt p n0 q inp T F i ∧ i < p.cut) sI ?_ ?_
    · refine hoare_ex fun F => hoare_ex fun i => ?_
      intro s ⟨hs, ha⟩
      have spec := prun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) hR _
        (more_run ctx.calldata (0x30000 + 4 * p.cut) F []) s hs
      have hi := ha.hi
      rw [ha.pos, Nat.mod_eq_of_lt (by omega)] at spec
      revert spec
      cases evalStmt fns ctx rank (moreS (0x30000 + 4 * p.cut)) hidden s with
      | halt out => exact id
      | cont s' =>
        intro spec
        refine branch_of_line (fun hc t ht => ⟨F, i, ht, ha, ?_⟩) (fun hc t ht => ⟨F, ht, ?_⟩) spec
        · exact Classical.byContradiction fun hn => hc (by rw [if_neg (by omega)])
        · have : i = p.cut := Classical.byContradiction fun hn => by
            rw [if_pos (by omega)] at hc; exact absurd hc (by decide)
          subst this; exact ha
    · refine hoare_ex fun F => hoare_ex fun i => ?_
      intro s ⟨hs, ha, hi⟩
      exact Tactics.hoare_weaken (fun _ h => h) (fun t ⟨G, ht, hg⟩ => ⟨G, i + 1, ht, hg⟩) (fun _ h => h)
        (pre_step p n0 q inp T hR hfn hrank wf htape ha hi) s hs
  exact hoare_seq (prun_sound hR _ (put_run ctx.calldata 0x400 0x30000 F []))
    (hoare_seq (prun_sound hR _ (put_run ctx.calldata 0x420 _ F1 []))
      (Tactics.hoare_weaken (fun t ht => ⟨F2, 0, ht, pre0⟩) (fun _ h => h) (fun _ h => h) loop)) s hs

#assert_std_axioms prefix_entry prefix_spec

end Prefix

end Dreggference.Evm.P3OrdinaryPrefix

-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WpRun

/-!
# `wp` is sound for the compiled statement: calls, statements, bytes
-/

namespace Dreggference.Evm.Wp
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Straight
open Dreggference.Evm.ViewCall Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3WideTimes (word word_length toNat_word rd_upd_word rd_upd_apart)
open Dreggference.Evm.P3WideRead (hp hq cond_st branch_st)
open Dreggference.Evm.Tactics (EvmHoare IsRevertOrHalt hoare_seq hoare_weaken hoare_skip hoare_halt)
set_option autoImplicit false

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat} {R : Except Fault Frame.Exit → Prop}

/-! ## The input of a call -/

theorem callInput_length (sel : Nat) (l : List Nat) (tail : Bytes) :
    (callInput sel l tail).length = 4 + 32 * l.length + pad32 tail.length := by
  have : tail.length ≤ pad32 tail.length := by unfold pad32; omega
  simp only [callInput, List.length_append, List.length_take, word_length, abi_length, List.length_replicate]; omega

theorem word_zero : word 0 = List.replicate 32 0 := by decide

/-- The bytes at `0x1000` after the selector and the words. -/
theorem rd_head (F : Nat → UInt8) (sel : Nat) (l : List Nat) :
    rd (put (upd F 0x1000 (word (sel <<< 224 % 2 ^ 256))) 0x1004 l) 0x1000 (4 + 32 * l.length) =
      (word (sel * 2 ^ 224)).take 4 ++ abi l := by
  have e1 : rd (put (upd F 0x1000 (word (sel <<< 224 % 2 ^ 256))) 0x1004 l) 0x1000 4 = (word (sel * 2 ^ 224)).take 4 := by
    rw [rd_congr (F := upd F 0x1000 (word (sel <<< 224 % 2 ^ 256))) fun k h1 h2 => put_apart l _ _ (by omega),
      rd_take _ _ (show 4 ≤ 32 by omega), rd_upd_word]
    refine congrArg (fun x => List.take 4 (U256.toBytes x)) (U256.toNat_inj _ _ ?_)
    rw [Nat.shiftLeft_eq, U256.toNat_toU256, U256.toNat_toU256]
    exact Nat.mod_mod _ _
  have e2 := rd_put l (upd F 0x1000 (word (sel <<< 224 % 2 ^ 256))) 0x1004
  rw [rd_split _ _ 4, e1]
  exact congrArg _ e2

theorem inputS_plain (cd : Bytes) (F : Nat → UInt8) (sel : Nat) (l st : List Nat) (hl : l.length ≤ 16) :
    prun cd (inputS sel l.length false) (F, l ++ st) =
      some (put (upd F 0x1000 (word (sel <<< 224 % 2 ^ 256))) 0x1004 l, (callInput sel l []).length :: st) := by
  simp only [inputS, prun]
  rw [prun_pushNat, Option.bind_some, putAt_run _ _ (by omega), Option.bind_some, storeArgs_run _ _ _ _ _ (by omega),
    Option.bind_some, callInput_length]
  exact push_run _ _ _ (by omega)

/-- Memory after the selector, the words, the zero word and the range. -/
def inputMem (F : Nat → UInt8) (sel : Nat) (l : List Nat) (tail : Bytes) : Nat → UInt8 :=
  let b := 0x1004 + 32 * l.length
  upd (upd (put (upd F 0x1000 (word (sel <<< 224 % 2 ^ 256))) 0x1004 l) (b + tail.length) (word 0)) b tail

theorem inputS_tail (F : Nat → UInt8) (sel : Nat) (l st : List Nat) (o n : Nat) (hl : l.length ≤ 16) (hn : n < 2 ^ 64) :
    prun ctx.calldata (inputS sel l.length true) (F, l ++ o :: n :: st) =
      some (inputMem F sel l (cdRange ctx o n), (callInput sel l (cdRange ctx o n)).length :: st) := by
  have hc : (cdRange ctx o n).length = n := by simp [cdRange, List.sliceD]
  have e1 : (0x1004 + 32 * l.length + n) % 2 ^ 256 = 0x1004 + 32 * l.length + n := by omega
  have e2 : (4 + 32 * l.length + ((n + 31) / 32 * 32)) % 2 ^ 256 = 4 + 32 * l.length + ((n + 31) / 32 * 32) := by omega
  have e3 : (((31 + n) % 2 ^ 256) >>> 5) <<< 5 % 2 ^ 256 = (n + 31) / 32 * 32 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  simp only [inputS, prun, ite_true, seqList]
  rw [prun_pushNat, Option.bind_some, putAt_run _ _ (by omega), Option.bind_some, storeArgs_run _ _ _ _ _ (by omega),
    Option.bind_some]
  simp only [push_run _ _ _ (show 0 < 2 ^ 256 by omega), push_run _ _ _ (show 0x1004 + 32 * l.length < 2 ^ 256 by omega),
    push_run _ _ _ (show 31 < 2 ^ 256 by omega), push_run _ _ _ (show 5 < 2 ^ 256 by omega),
    push_run _ _ _ (show 4 + 32 * l.length < 2 ^ 256 by omega), Option.bind_some, dup3]
  rw [callInput_length, hc]
  show some (upd (upd _ ((0x1004 + 32 * l.length + n) % 2 ^ 256) (word 0)) _ (cdRange ctx o n),
    (4 + 32 * l.length + ((((31 + n) % 2 ^ 256) >>> 5) <<< 5 % 2 ^ 256)) % 2 ^ 256 :: st) = _
  rw [e3, e1, e2, inputMem, hc]; rfl

theorem rd_inputMem (F : Nat → UInt8) (sel : Nat) (l : List Nat) (tail : Bytes) :
    rd (inputMem F sel l tail) 0x1000 (callInput sel l tail).length = callInput sel l tail := by
  rw [callInput_length]
  obtain ⟨z, hz, hz'⟩ : ∃ z, pad32 tail.length = tail.length + z ∧ z ≤ 32 := by
    refine ⟨pad32 tail.length - tail.length, ?_, ?_⟩ <;> unfold pad32 <;> omega
  have tl : rd (upd (put (upd F 0x1000 (word (sel <<< 224 % 2 ^ 256))) 0x1004 l) (0x1004 + 32 * l.length + tail.length) (word 0))
      (0x1004 + 32 * l.length + tail.length) z = List.replicate z 0 := by
    rw [rd_take _ _ hz', rd_upd_word, word_zero, List.take_replicate, Nat.min_eq_left hz']
  simp only [inputMem, hz]
  rw [← Nat.add_assoc, rd_split, rd_split _ _ (4 + 32 * l.length)]
  rw [show 0x1000 + (4 + 32 * l.length + tail.length) = 0x1004 + 32 * l.length + tail.length by omega,
    show 0x1000 + (4 + 32 * l.length) = 0x1004 + 32 * l.length by omega, rd_upd_same,
    rd_upd_apart _ _ _ _ _ (by omega), rd_upd_apart _ _ _ _ _ (by omega), rd_upd_apart _ _ _ _ _ (by omega), rd_head, tl,
    callInput, hz, Nat.add_sub_cancel_left]

/-! ## The input of a raw static call -/

theorem cdRange_length' (o n : Nat) : (cdRange ctx o n).length = n := by simp [cdRange, List.sliceD]

theorem Piece.ev_length {p : Piece} (h : p.ok = true) (σ : St) : (p.ev ctx σ).length = p.len := by
  cases p with
  | words n a =>
    simp only [Piece.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Piece.ev, Piece.len, List.length_take, abi_length, Args.length_ev]; omega
  | data n o => exact cdRange_length' _ _
  | pad n o l => simp [Piece.ev, Piece.len]

theorem zeros_run (cd : Bytes) (st : List Nat) : ∀ (n : Nat) (F : Nat → UInt8) (b : Nat), b + 32 * n < 2 ^ 256 →
    prun cd (zeros b n) (F, st) = some (put F b (List.replicate n 0), st)
  | 0, _, _, _ => rfl
  | n + 1, F, b, h => by
    simp only [zeros, prun]
    rw [push_run _ _ _ (by omega), Option.bind_some, putAt_run _ _ (by omega), Option.bind_some, zeros_run cd st n _ _ (by omega)]
    rfl

theorem abi_zeros (n : Nat) : abi (List.replicate n 0) = List.replicate (32 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, abi, List.flatMap_cons, ← abi, ih, word_zero, List.replicate_append_replicate]
    congr 1; omega

/-- A piece written at `b`: its bytes are there, and nothing below `b` changed. -/
theorem Piece.write_run {p : Piece} (h : p.ok = true) (σ : St) (F : Nat → UInt8) (st : List Nat) {b : Nat} (hb : b + p.len < 2 ^ 255) :
    ∃ G, prun ctx.calldata (p.write b) (F, p.args.ev ctx σ ++ st) = some (G, st) ∧ rd G b p.len = p.ev ctx σ ∧ ∀ k, k < b → G k = F k := by
  cases p with
  | words n a =>
    simp only [Piece.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl := Args.length_ev (ctx := ctx) σ a
    simp only [Piece.len] at hb
    refine ⟨put F b (a.ev ctx σ), ?_, ?_, fun k hk => put_apart _ _ _ (.inl hk)⟩
    · simp only [Piece.write, Piece.args]; rw [← hl, storeArgs_run _ _ _ _ _ (by omega)]
    · rw [Piece.len, rd_take _ _ (show n ≤ 32 * (a.ev ctx σ).length by omega), rd_put]; rfl
  | data n o =>
    simp only [Piece.len] at hb
    refine ⟨upd F b (cdRange ctx (o.ev ctx σ) n), ?_, ?_, fun k hk => upd_apart _ _ _ (.inl hk)⟩
    · simp only [Piece.write, Piece.args, Args.ev, seqList, prun, List.cons_append, List.nil_append]
      rw [push_run _ _ _ (by omega), Option.bind_some, swap1, Option.bind_some, push_run _ _ _ (by omega)]; rfl
    · have := rd_upd_same F b (cdRange ctx (o.ev ctx σ) n)
      rwa [cdRange_length'] at this
  | pad n o l =>
    simp only [Piece.len] at hb
    let r := cdRange ctx (o.ev ctx σ) (l.ev ctx σ)
    let G := put F b (List.replicate ((n + 31) / 32) 0)
    have hr : r.length = l.ev ctx σ := cdRange_length' _ _
    refine ⟨upd G b r, ?_, ?_, fun k hk => (upd_apart _ _ _ (.inl hk)).trans (put_apart _ _ _ (.inl hk))⟩
    · simp only [Piece.write, Piece.args, Args.ev, seqList, prun, List.cons_append, List.nil_append]
      rw [zeros_run _ _ _ _ _ (by omega), Option.bind_some, push_run _ _ _ (by omega)]; rfl
    · show rd (upd G b r) b n = (r ++ List.replicate n 0).take n
      have z : rd G b n = List.replicate n 0 := by
        have := rd_put (List.replicate ((n + 31) / 32) 0) F b
        rw [List.length_replicate, abi_zeros] at this
        rw [rd_take _ _ (show n ≤ 32 * ((n + 31) / 32) by omega), this, List.take_replicate, Nat.min_eq_left (by omega)]
      by_cases hn : n ≤ r.length
      · rw [rd_take _ _ hn, rd_upd_same, List.take_append_of_le_length hn]
      · obtain ⟨m, hm⟩ : ∃ m, n = r.length + m := ⟨n - r.length, by omega⟩
        have tl : rd (upd G b r) (b + r.length) m = List.replicate m 0 := by
          rw [rd_upd_apart _ _ _ _ _ (by omega)]
          have := congrArg (List.drop r.length) z
          rw [hm, rd_split, List.drop_left' (by simp [rd]), List.drop_replicate, Nat.add_sub_cancel_left] at this
          exact this
        rw [hm, rd_split, rd_upd_same, tl, List.take_append, List.take_of_length_le (by omega), List.take_replicate]
        congr 2; omega

theorem evalPieces_sound (hR : HaltOk R) : ∀ (ps : List Piece), ps.all Piece.ok = true → ∀ (σ : St) (st : List Nat),
    EvmHoare fns ctx rank hidden (Rel σ st) (Rel σ (ps.flatMap (fun p => p.args.ev ctx σ) ++ st)) R (evalPieces ps)
  | [], _, _, _ => hoare_skip fun _ h => h
  | p :: ps, h, σ, st => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hp : p.args.ok = true := by
      have := h.1
      cases p <;> simp_all [Piece.ok, Piece.args, Args.ok]
    rw [List.flatMap_cons, List.append_assoc]
    exact hoare_seq (evalPieces_sound hR ps h.2 σ st) (p.args.sound hR hp σ _)

theorem writePieces_run : ∀ (ps : List Piece), ps.all Piece.ok = true → ∀ (σ : St) (F : Nat → UInt8) (st : List Nat) (b : Nat),
    b + piecesLen ps < 2 ^ 255 →
    ∃ G, prun ctx.calldata (writePieces b ps) (F, ps.flatMap (fun p => p.args.ev ctx σ) ++ st) = some (G, st) ∧
      rd G b (piecesLen ps) = rawInput ctx σ ps ∧ ∀ k, k < b → G k = F k
  | [], _, _, F, _, _, _ => ⟨F, rfl, rfl, fun _ _ => rfl⟩
  | p :: ps, h, σ, F, st, b, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hs : piecesLen (p :: ps) = p.len + piecesLen ps := rfl
    rw [hs] at hb ⊢
    obtain ⟨G, g1, g2, g3⟩ := Piece.write_run (ctx := ctx) h.1 σ F (ps.flatMap (fun p => p.args.ev ctx σ) ++ st) (b := b) (by omega)
    obtain ⟨H, h1, h2, h3⟩ := writePieces_run ps h.2 σ G st (b + p.len) (by omega)
    refine ⟨H, ?_, ?_, fun k hk => (h3 k (by omega)).trans (g3 k hk)⟩
    · rw [List.flatMap_cons, List.append_assoc, writePieces, prun, g1, Option.bind_some, h1]
    · rw [rd_split, h2, rd_congr (F := G) fun k _ hk => h3 k (by omega), g2]; rfl

theorem rawInput_length {ps : List Piece} (h : ps.all Piece.ok = true) (σ : St) : (rawInput ctx σ ps).length = piecesLen ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [rawInput, List.flatMap_cons, List.length_append, Piece.ev_length h.1]
    exact congrArg (p.len + ·) (ih h.2)

/-! ## The words of a reply -/

@[simp] theorem sets_w : ∀ (is : List (Fin 48)) (xs : List Nat) (σ : St), (σ.sets is xs).w = σ.w
  | [], _, _ => by simp [St.sets]
  | _ :: _, [], _ => rfl
  | i :: is, x :: xs, σ => by rw [St.sets, sets_w is xs]; rfl

theorem loadOut_run (cd : Bytes) (st : List Nat) : ∀ (is : List (Fin 48)) (a : Nat) (G : Nat → UInt8) (σ : St),
    0x600 ≤ a → a + 32 * is.length < 2 ^ 256 → Vars G σ.v →
    ∃ G', prun cd (loadOut a is) (G, st) = some (G', st) ∧ Vars G' (σ.sets is (window G a is.length)).v
  | [], _, G, σ, _, _, hv => ⟨G, rfl, hv⟩
  | i :: is, a, G, σ, ha, hb, hv => by
    simp only [List.length_cons] at hb
    have hG : ∀ k, 0x600 ≤ k → upd G (32 * i.val) (word (val G a)) k = G k := fun k hk =>
      upd_apart _ _ _ (.inr (by rw [word_length]; omega))
    obtain ⟨G', h1, h2⟩ := loadOut_run cd st is (a + 32) (upd G (32 * i.val) (word (val G a))) (σ.set i (val G a))
      (by omega) (by omega) (hv.set i (val_lt G a))
    refine ⟨G', ?_, ?_⟩
    · simp only [loadOut, prun, eMload, unOp]
      rw [push_run _ _ _ (by omega), Option.bind_some]
      show ((some (G, val G a :: st)).bind _).bind _ = _
      rw [Option.bind_some, putAt_run _ _ (by omega), Option.bind_some, h1]
    · rw [List.length_cons, window_succ, St.sets]
      have : window (upd G (32 * i.val) (word (val G a))) (a + 32) is.length = window G (a + 32) is.length :=
        List.map_congr_left fun j _ => val_congr fun k hk _ => hG k (by omega)
      rwa [this] at h2

/-- **From the call to the end of its statement.** -/
theorem call_tail (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hRev : ∀ o, IsRevertOrHalt o → R o) (stc : Bool)
    {σ : St} {F : Nat → UInt8} (hv : Vars F σ.v) (g to v : Nat) (input : Bytes) (out : List (Fin 48)) (err : Nat) {ea : Args}
    (hea : ea.ok = true) (hes : ea.size ≤ 8) (z1 z2 z3 : Nat) (st : List Nat) (ho : out.length ≤ 8) (hin : rd F 0x1000 input.length = input)
    {Q : St → Prop}
    (hQ : ∀ w' outs, outs.length = out.length → Ran ctx stc σ.w w' to v input outs → Q ({ σ with w := w' }.sets out outs)) :
    EvmHoare fns ctx rank hidden
      (Line σ.w F (g :: to :: ((if stc then [] else [v]) ++ 0x1000 :: input.length :: 0xc00 :: 32 * out.length :: z1 :: z2 :: z3 :: st)))
      (fun s => ∃ σ', Q σ' ∧ Rel σ' st s) R
      (.seq (.seq (opS (if stc then 0xfa else 0xf1)) (opS 0x3d)) (afterCall out.length err ea out)) := by
  refine hoare_seq (line_msg hR hE stc g to v input.length out.length (z1 :: z2 :: z3 :: st)) ?_
  refine hoare_ex fun w' => hoare_ex fun bytes => hoare_ex fun f => hoare_ex fun r => ?_
  intro s ⟨_, hs, hran⟩
  have hvG : Vars (upd F 0xc00 bytes) σ.v := hv.upd (by omega) _
  refine (hp hR (F' := upd F 0xc00 bytes) (st' := (if (if r < 32 * out.length then 1 else 0) = 0 then 1 else 0) :: f :: z1 :: z2 :: z3 :: st) ?_
    (hoare_seq (orRevert_sound hR hea hes (fun _ => hRev) _) ?_)) s hs
  · simp only [prun]
    rw [push_run _ _ _ (by omega), Option.bind_some, swap1, Option.bind_some]; rfl
  · intro s ⟨h1, hs⟩
    refine (hoare_seq (orRevert_sound hR hea hes (fun _ => hRev) _) ?_) s hs
    intro s ⟨h2, hs⟩
    have hlen : 32 * out.length ≤ r := by
      by_cases h : r < 32 * out.length
      · simp [h] at h1
      · omega
    obtain ⟨G', e1, e2⟩ := loadOut_run ctx.calldata st out 0xc00 (upd F 0xc00 bytes) { σ with w := w' } (by omega) (by omega) hvG
    refine (hp hR (F' := upd F 0xc00 bytes) (st' := st) rfl (hq hR e1 ?_)) s hs
    intro s hs
    refine ⟨_, hQ w' _ (by simp [window]) (hran h2 hlen input rfl hin), G', e2, ?_⟩
    rw [sets_w]; exact hs

/-! ## Statements -/

/-- What `Cmd.sound` says of a run that ends: it halted exceptionally or faulted; or it reverted and
`Rv` holds; or it finished with output words and a world that satisfy `Z`. -/
def Good (Z : List Nat → World → Prop) (Rv : Prop) : Except Fault Frame.Exit → Prop
  | .error _ => True
  | .ok (.halted _ _) => True
  | .ok (.reverted _ _) => Rv
  | .ok (.finished o s) => ∃ l : List Nat, o = abi l ∧ (∀ x ∈ l, x < 2 ^ 256) ∧ Z l s.world

variable {Z : List Nat → World → Prop} {Rv : Prop}

theorem good_halt : HaltOk (Good Z Rv) := fun _ _ => trivial
theorem good_err : ∀ e, Good Z Rv (.error e) := fun _ => trivial
theorem good_rev (h : Rv) : ∀ o, IsRevertOrHalt o → Good Z Rv o := by
  intro o ho
  cases o with
  | error _ => trivial
  | ok e => cases e <;> first | exact h | trivial | exact ho.elim

/-- States that represent some state satisfying `Q`. -/
def Rep (Q : St → Prop) (st : List Nat) (s : Frame.State) : Prop := ∃ σ, Q σ ∧ Rel σ st s

theorem rep_of {Q : St → Prop} {σ : St} {st : List Nat} (h : Q σ) (s : Frame.State) (hs : Rel σ st s) : Rep Q st s := ⟨σ, h, hs⟩

theorem rep_stable (Q : St → Prop) (st : List Nat) : Stable (Rep Q st) :=
  fun s t ⟨σ, hq, F, hv, hs⟩ k e => ⟨σ, hq, F, hv, line_stable _ _ _ s t hs k e⟩

theorem stack_lt {w : World} {F : Nat → UInt8} {st : List Nat} {s : Frame.State} (h : Line w F st s) :
    ∀ x ∈ st, x < 2 ^ 256 := by
  intro x hx; rw [← h.2.2] at hx
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact U256.toNat_lt u

/-- **`wp` is sound**: from a frame state that represents `σ`, the compiled statement ends well
(`Good`) or goes on in a state that represents some `σ'` with `Q σ'`. -/
theorem Cmd.sound : ∀ (c : Cmd), c.ok = true → ∀ (Q : St → Prop) (σ : St), wp ctx Z Rv c Q σ →
    EvmHoare fns ctx rank hidden (Rel σ []) (Rep Q []) (Good Z Rv) c.comp
  | .skip, _, Q, σ, h => hoare_skip (rep_of h)
  | .seq a b, hk, Q, σ, h => by
    have hk := Bool.and_eq_true _ _ ▸ hk
    refine hoare_seq (Cmd.sound a hk.1 _ σ h) ?_
    intro s ⟨σ', hq, hs⟩
    exact Cmd.sound b hk.2 Q σ' hq s hs
  | .set i e, hk, Q, σ, h => by
    refine hoare_seq (e.sound good_halt hk σ []) (relOf fun F hv => ?_)
    intro s hs
    have hx := stack_lt hs (e.ev ctx σ) (by simp)
    have hv' := hv.set i (x := e.ev ctx σ) hx
    refine hq good_halt (putAt_run ctx.calldata F (a := 32 * i.val) (by omega) (e.ev ctx σ) []) (fun s hs => ?_) s hs
    exact ⟨σ.set i (e.ev ctx σ), h, _, hv', hs⟩
  | .sstore k x, hk, Q, σ, h => by
    have hk := Bool.and_eq_true _ _ ▸ hk
    refine hoare_seq (x.sound good_halt hk.2 σ []) (hoare_seq (k.sound good_halt hk.1 σ _) (relOf fun F hv => ?_))
    exact hoare_weaken (fun _ h => h) (fun s ⟨hst, hs⟩ => rep_of (h hst) s ⟨F, hv, hs⟩) (fun _ h => h)
      (line_sstore good_halt _ _ [])
  | .ite c a b, hk, Q, σ, h => by
    simp only [Cmd.ok, Bool.and_eq_true] at hk
    refine hoare_seq (c.sound good_halt hk.1.1 σ []) (relOf fun F hv => ?_)
    refine hoare_weaken (P := Branch (fun t => c.ev ctx σ ≠ 0 ∧ Rel σ [] t) (fun t => c.ev ctx σ = 0 ∧ Rel σ [] t))
      (fun s hs => branch_st (fun hc t ht => ⟨hc, F, hv, ht⟩) (fun hc t ht => ⟨hc, F, hv, ht⟩) hs) (fun _ h => h) (fun _ h => h)
      (hoare_if good_halt (rep_stable Q []) (fun s ⟨hc, hs⟩ => Cmd.sound a hk.1.2 Q σ (h.1 hc) s hs)
        (fun s ⟨hc, hs⟩ => Cmd.sound b hk.2 Q σ (h.2 hc) s hs))
  | .revert sel a, hk, Q, σ, h => by
    simp only [Cmd.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact revertS_sound good_halt (good_rev h) hk.1 hk.2 σ []
  | .stop, _, Q, σ, h => hoare_halt fun s ⟨F, _, hs⟩ => by
    refine ⟨[], rfl, by simp, ?_⟩
    rw [show (padHiddenStack hidden s).world = σ.w from hs.1]; exact h
  | .ret a, hk, Q, σ, h => by
    simp only [Cmd.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hl := Args.length_ev (ctx := ctx) σ a
    refine hoare_seq (a.sound good_halt hk.1 σ []) (relOf fun F hv => ?_)
    intro s0 hs0
    have hlt := stack_lt hs0
    rw [← hl]
    refine (hp good_halt (storeArgs_run _ [] _ _ _ (by omega)) (hp good_halt (push_run _ _ _ (by omega))
      (hp good_halt (push_run _ _ _ (by omega)) (hoare_halt fun s hs => ?_)))) s0 hs0
    rcases return_out (ctx := ctx) (hidden := hidden) hs with ⟨r, t, e⟩ | ⟨t, e, hw⟩
    · rw [e]; trivial
    · rw [e]
      exact ⟨a.ev ctx σ, rd_put _ _ _, fun x hx => hlt x (by simpa using hx), by rw [hw]; exact h⟩
  | .log t d, hk, Q, σ, h => by
    simp only [Cmd.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hl := Args.length_ev (ctx := ctx) σ d
    have ht := Args.length_ev (ctx := ctx) σ t
    refine hoare_seq (t.sound good_halt hk.1.1.1 σ []) (hoare_seq (d.sound good_halt hk.1.1.2 σ _) (relOf fun F hv => ?_))
    rw [← hl, ← ht]
    refine hp good_halt (storeArgs_run _ _ _ _ _ (by omega)) (hp good_halt (push_run _ _ _ (by omega))
      (hp good_halt (push_run _ _ _ (by omega)) (hoare_weaken (fun _ h => h)
        (fun s hs => rep_of h s ⟨_, hv.put (by omega) _, hs⟩) (fun _ h => h) (line_log good_halt _ _ _ [] (by omega)))))
  | .pay to amt err, hk, Q, σ, h => by
    have hk := Bool.and_eq_true _ _ ▸ hk
    refine hoare_seq (to.sound good_halt hk.1 σ []) (hoare_seq (amt.sound good_halt hk.2 σ _) (relOf fun F hv => ?_))
    refine hp good_halt (push_run _ _ _ (by omega)) (hp good_halt (F' := F)
      (st' := to.ev ctx σ :: amt.ev ctx σ :: 0x1000 :: 0 :: 0xc00 :: 0 :: 0 :: amt.ev ctx σ :: to.ev ctx σ :: []) ?_
      (hoare_seq (P3OrdinaryFetch.line_gas good_halt _) (hoare_ex fun g => ?_)))
    · simp only [seqList, prun, push_run _ _ _ (show 0 < 2 ^ 256 by omega), push_run _ _ _ (show 0xc00 < 2 ^ 256 by omega),
        push_run _ _ _ (show 0x1000 < 2 ^ 256 by omega), Option.bind_some, dup3, dup6, dup8]
    · exact call_tail good_halt good_err (good_rev h.1) false hv g _ _ [] [] err rfl (by decide) _ _ _ [] (by simp) rfl
        (Q := Q) fun w' outs ho hr => by
          obtain rfl : outs = [] := List.length_eq_zero_iff.mp ho
          exact h.2 w' hr
  | .call stc to sel a tail out err ea, hk, Q, σ, h => by
    simp only [Cmd.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨hto, ha⟩, has⟩, hout⟩, hea⟩, hes⟩, ht⟩ := hk
    have hl := Args.length_ev (ctx := ctx) σ a
    -- the window and the operands, from the size of the input down
    have fin : ∀ (input : Bytes) (F : Nat → UInt8), Vars F σ.v → rd F 0x1000 input.length = input →
        (∀ w' outs, outs.length = out.length → Ran ctx stc σ.w w' (to.ev ctx σ) 0 input outs → Q ({ σ with w := w' }.sets out outs)) →
        EvmHoare fns ctx rank hidden (Line σ.w F (input.length :: 0 :: to.ev ctx σ :: [])) (Rep Q []) (Good Z Rv)
          (.seq (seqList ([pushNat (32 * out.length), pushNat 0xc00, opS 0x82, pushNat 0x1000] ++
              if stc then [opS 0x86] else [opS 0x85, opS 0x87]))
            (.seq (opS 0x5a) (.seq (.seq (opS (if stc then 0xfa else 0xf1)) (opS 0x3d)) (afterCall out.length err ea out)))) := by
      intro input F hv hin hQ
      refine hp good_halt (F' := F) (st' := to.ev ctx σ :: ((if stc then [] else [0]) ++
        0x1000 :: input.length :: 0xc00 :: 32 * out.length :: input.length :: 0 :: to.ev ctx σ :: [])) ?_
        (hoare_seq (P3OrdinaryFetch.line_gas good_halt _) (hoare_ex fun g => ?_))
      · cases stc <;> simp only [List.cons_append, List.nil_append, ite_true, Bool.false_eq_true, ite_false, seqList, prun,
          push_run _ _ _ (show 32 * out.length < 2 ^ 256 by omega), push_run _ _ _ (show 0xc00 < 2 ^ 256 by omega),
          push_run _ _ _ (show 0x1000 < 2 ^ 256 by omega), Option.bind_some, dup3, dup6, dup7, dup8]
      · exact call_tail good_halt good_err (good_rev h.1) stc hv g _ _ input out err hea hes _ _ _ [] hout hin hQ
    refine hoare_seq (to.sound good_halt hto σ []) ?_
    refine hoare_seq (rel_run good_halt (st' := 0 :: to.ev ctx σ :: []) fun F hv => ⟨F, push_run _ _ _ (by omega), hv⟩) ?_
    cases tail with
    | none =>
      refine hoare_seq (hoare_skip fun _ h => h) (hoare_seq (a.sound good_halt ha σ _) (relOf fun F hv => ?_))
      rw [← hl]
      refine hp good_halt (inputS_plain _ _ _ _ _ (by omega)) (fin _ _ ((hv.upd (by omega) _).put (by omega) _) ?_ fun w' outs ho hr => ?_)
      · have := rd_head F sel (a.ev ctx σ)
        have p0 : pad32 ([] : Bytes).length = 0 := by decide
        rw [callInput_length, p0, Nat.add_zero, this, callInput, p0]; simp
      · exact h.2 w' outs ho hr
    | some p =>
      obtain ⟨o, l⟩ := p
      have ht : o.ok = true ∧ l.ok = true := by simpa using ht
      refine hoare_seq (hoare_seq (l.sound good_halt ht.2 σ _) (relOf fun F hv => hp good_halt (F' := F)
        (st' := (if l.ev ctx σ < 2 ^ 64 then 1 else 0) :: l.ev ctx σ :: 0 :: to.ev ctx σ :: []) ?_
        (hoare_seq (orRevert_sound good_halt hea hes (fun _ => good_rev h.1) _) (hoare_weaken
          (P := fun s => l.ev ctx σ < 2 ^ 64 ∧ Rel σ (l.ev ctx σ :: 0 :: to.ev ctx σ :: []) s)
          (Q := fun s => l.ev ctx σ < 2 ^ 64 ∧ Rel σ (o.ev ctx σ :: l.ev ctx σ :: 0 :: to.ev ctx σ :: []) s)
          (fun s ⟨hc, hs⟩ => ⟨by by_cases q : l.ev ctx σ < 2 ^ 64; exact q; simp [q] at hc, F, hv, hs⟩) (fun _ h => h) (fun _ h => h)
          fun s ⟨hc, hs⟩ => ?_)))) ?_
      · simp only [prun, push_run _ _ _ (show 2 ^ 64 < 2 ^ 256 by omega), Option.bind_some, dup2]; rfl
      · have := o.sound (ctx := ctx) (fns := fns) (rank := rank) (hidden := hidden) (R := Good Z Rv) good_halt ht.1 σ (l.ev ctx σ :: 0 :: to.ev ctx σ :: []) s hs
        split <;> rename_i he <;> rw [he] at this
        · exact ⟨hc, this⟩
        · exact this
      · intro s ⟨hc, hs⟩
        refine (hoare_seq (a.sound good_halt ha σ _) (relOf fun F hv => ?_)) s hs
        rw [← hl]
        refine hp good_halt (inputS_tail _ _ _ _ _ _ (by omega) hc) (fin _ _ ?_ (rd_inputMem _ _ _ _) fun w' outs ho hr => ?_)
        · exact ((((hv.upd (by omega) _).put (by omega) _).upd (by omega) _).upd (by omega) _)
        · exact h.2 w' outs ho ⟨hc, hr⟩

  | .raw to ps out err ea, hk, Q, σ, h => by
    simp only [Cmd.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨⟨hps, hlen⟩, hto⟩, hout⟩, hea⟩, hes⟩ := hk
    refine hoare_seq (evalPieces_sound good_halt ps hps σ []) (relOf fun F hv => ?_)
    obtain ⟨G, g1, g2, g3⟩ := writePieces_run (ctx := ctx) ps hps σ F [] 0x1000 (by omega)
    have hvG : Vars G σ.v := hv.congr fun k hk => g3 k (by omega)
    have hin := rawInput_length (ctx := ctx) hps σ
    refine hp good_halt g1 (hp good_halt (F' := G)
      (st' := to :: 0x1000 :: (rawInput ctx σ ps).length :: 0xc00 :: 32 * out.length :: 0 :: 0 :: 0 :: []) ?_
      (hoare_seq (P3OrdinaryFetch.line_gas good_halt _) (hoare_ex fun g => ?_)))
    · simp only [seqList, prun, push_run _ _ _ (show 0 < 2 ^ 256 by omega), push_run _ _ _ (show 0xc00 < 2 ^ 256 by omega),
        push_run _ _ _ (show 0x1000 < 2 ^ 256 by omega), push_run _ _ _ (show 32 * out.length < 2 ^ 256 by omega),
        push_run _ _ _ (show piecesLen ps < 2 ^ 256 by omega), push_run _ _ _ (show to < 2 ^ 256 by omega), Option.bind_some, hin]
    · exact call_tail good_halt good_err (good_rev h.1) true hvG g to 0 _ out err hea hes _ _ _ [] hout (by rw [hin]; exact g2) h.2
  | .loop c b, hk, Q, σ, h => by
    simp only [Cmd.ok, Bool.and_eq_true] at hk
    obtain ⟨I, h0, hb, hq⟩ := h
    refine hoare_weaken (rep_of h0) (fun _ h => h) (fun _ h => h) (hoare_while (Ib := Rep (fun τ => I τ ∧ c.ev ctx τ ≠ 0) []) good_halt good_err
      (rep_stable I []) ?_ ?_)
    · intro s ⟨τ, hi, hs⟩
      refine hoare_weaken (fun _ h => h) (fun s hs => ?_) (fun _ h => h) (c.sound good_halt hk.1 τ []) s hs
      obtain ⟨F, hv, hs⟩ := hs
      exact branch_st (fun hc t ht => ⟨τ, ⟨hi, hc⟩, F, hv, ht⟩) (fun hc t ht => ⟨τ, hq τ hi hc, F, hv, ht⟩) hs
    · intro s ⟨τ, ⟨hi, hc⟩, hs⟩
      exact Cmd.sound b hk.2 I τ (hb τ hi hc) s hs

/-! ## Bytes -/

theorem good_obs : ∀ e₁ e₂, ExitObsEq e₁ e₂ → Good Z Rv e₂ → Good Z Rv e₁ := by
  intro e₁ e₂ h g
  cases e₁ with
  | error _ => trivial
  | ok x =>
    cases e₂ with
    | error _ => cases x <;> exact h.elim
    | ok y =>
      cases x <;> cases y <;> first | trivial | exact h.elim | exact g | skip
      rename_i o s o' s'
      obtain ⟨l, h1, h2, h3⟩ := g
      obtain ⟨e, hw⟩ := h
      exact ⟨l, e.trans h1, h2, by rw [show s.world = s'.world from hw.world]; exact h3⟩

/-- The program of one statement. -/
def Cmd.prog (c : Cmd) : EvmProg := { fns := #[], main := c.comp }

/-- **The compiled bytes satisfy the statement's precondition.** `code` is what `EvmProg.compile`
returns; Jaune's `Frame.run` of it from an empty stack and memory in the world `w` ends well:
exceptionally, or reverted and then `Rv`, or finished with words and a world that satisfy `Z`. The
48 words start at zero; a statement that falls through ends like `STOP`. -/
theorem Cmd.run_sound {c : Cmd} (hc : c.ok = true) {code : ByteArray} (hcomp : c.prog.compile = .ok code)
    {ctx : CallContext} (hcode : ctx.code = code) {s : Frame.State} (hs : s.machine.stack = [])
    (hm : ∀ k, mb s.machine.memory k = 0)
    (h : wp ctx Z Rv c (fun σ => Z [] σ.w) ⟨fun _ => 0, s.world⟩) : Good Z Rv (Frame.run ⟨0, ctx, s⟩) := by
  refine Tactics.hoare_to_jaune_run hcomp hcode good_obs (Q := Rep (fun σ => Z [] σ.w) []) ?_
    (Cmd.sound c hc _ _ h) s hs ⟨mb s.machine.memory, fun i => ?_, rfl, rfl, by rw [hs]; rfl⟩
  · intro t ⟨σ, hq, F, _, ht⟩
    exact ⟨[], rfl, by simp, by rw [show t.world = σ.w from ht.1]; exact hq⟩
  · rw [show mb s.machine.memory = fun _ => 0 from funext hm]
    have : ∀ a, val (fun _ => 0) a = val (fun _ => 0) 0 := fun a => by simp [val, rd]
    rw [this]; show val (fun _ => 0) 0 = 0; decide

/-! ## What a completed static call is -/

theorem rd_upd_part (G : Nat → UInt8) (b : Nat) (bs : List UInt8) (i : Nat) (h : 32 * i + 32 ≤ bs.length) :
    rd (upd G b bs) (b + 32 * i) 32 = (bs.drop (32 * i)).take 32 := by
  apply List.ext_getElem
  · simp [rd]; omega
  · intro j hj _
    have hj : j < 32 := by simpa [rd] using hj
    simp only [rd, upd, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [ite_eq_left ⟨by omega, by omega⟩, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show b + 32 * i + j - b < bs.length by omega), Option.getD_some]
    congr 1; omega

/-- **A completed `STATICCALL` opened**, on a chain without state gas, for a target that is not a
precompile and whose code is not a delegation: the target's code ran on the input bytes, from an
empty stack and memory in the caller's world and block, for the target's account, and finished with an output that holds
the reply words; the caller goes on in the child's world. -/
theorem Ran.child {w w' : World} {to val : Nat} {input : Bytes} {outs : List Nat}
    (h : Ran ctx true w w' to val input outs) (hsg : ctx.block.rules.stateGas = none)
    (hlen : input.length < 2 ^ 256) (hout : outs.length ≤ 8)
    (hdel : getDelegatedCodeAddress (Jaune.State.get w.state (Nat.toU256 to).toAddress).code = none)
    (hpre : ¬ ctx.block.rules.isPrecompile (Nat.toU256 to).toAddress) :
    ∃ (ctxC : CallContext) (sC : Frame.State) (o : Bytes) (x : Frame.State),
      ctxC.calldata = input ∧ ctxC.code = (Jaune.State.get w.state (Nat.toU256 to).toAddress).code ∧
      sC.machine.stack = [] ∧ sC.world = w ∧ Frame.run ⟨0, ctxC, sC⟩ = .ok (.finished o x) ∧ x.world = w' ∧
      32 * outs.length ≤ (Nat.toU256 o.length).toNat ∧
      outs = (List.range outs.length).map (fun i => Bytes.toNat ((o.take (32 * outs.length)).drop (32 * i) |>.take 32)) ∧
      ctxC.recipient = (Nat.toU256 to).toAddress ∧ ctxC.block = ctx.block ∧ ∀ k, mb sC.machine.memory k = 0 := by
  obtain ⟨s, t, g, rest, rest', hw, hst, hin, hrun, ⟨f, hf, hft⟩, hw', hrd, hval⟩ := h
  simp only [ite_true] at hrun hst
  have small : ∀ n, n < 2 ^ 256 → (Nat.toU256 n).toNat = n := fun n hn => U256.toNat_toU256_of_lt hn
  rcases P3AirInvoke.run_cases hsg (s := s) hst (by rw [← hw] at hdel; exact hdel) hpre hrun with h0 | ⟨hc⟩
  · rw [hft] at h0; injection h0 with e _; exact absurd e hf
  · obtain ⟨ctxC, sC, o, x, h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11, h12⟩ := hc
    rw [h9] at hrd
    refine ⟨ctxC, sC, o, x, ?_, ?_, h3, h4.trans hw, h5, h8.symm.trans hw', hrd, ?_, h10, h11, h12⟩
    · rw [h1, small _ (by omega), small _ hlen, hin]
    · rw [h2, ← hw]
    · rw [hval]
      have ho : 32 * outs.length ≤ o.length := by
        have : (Nat.toU256 o.length).toNat ≤ o.length := by rw [U256.toNat_toU256]; exact Nat.mod_le _ _
        omega
      simp only [List.length_map, List.length_range]
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      show Bytes.toNat (rd (mb t.machine.memory) (0xc00 + 32 * i) 32) = _
      rw [h7, small _ (by omega), small _ (by omega), rd_upd_part]
      rw [List.length_take]; omega

/-! ## Storage words -/

theorem slot_write (ctx : CallContext) (w : World) (k x j : Nat) :
    slot ctx (write ctx w k x) j = if k % 2 ^ 256 = j % 2 ^ 256 then x % 2 ^ 256 else slot ctx w j := by
  unfold slot write
  simp only [State.setStorageValue_get_self]
  by_cases h : k % 2 ^ 256 = j % 2 ^ 256
  · rw [ite_eq_left h, show Nat.toU256 k = Nat.toU256 j from U256.toNat_inj _ _ (by rw [U256.toNat_toU256, U256.toNat_toU256]; exact h),
      Storage.get_set_self, U256.toNat_toU256, Nat.lowBits_eq]
  · rw [ite_eq_right h, Storage.get_set_ne _ (fun e => h (by
      have := congrArg U256.toNat e; rw [U256.toNat_toU256, U256.toNat_toU256] at this; exact this))]

theorem balance_write (ctx : CallContext) (w : World) (k x : Nat) :
    (Jaune.State.get (write ctx w k x).state ctx.recipient).balance = (Jaune.State.get w.state ctx.recipient).balance := by
  simp only [write, State.setStorageValue_get_self]

theorem slot_lt (ctx : CallContext) (w : World) (k : Nat) : slot ctx w k < 2 ^ 256 := U256.toNat_lt _

#assert_std_axioms Cmd.sound Cmd.run_sound Ran.child slot_write

end Dreggference.Evm.Wp

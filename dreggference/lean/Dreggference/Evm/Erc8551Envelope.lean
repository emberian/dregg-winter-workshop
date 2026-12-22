-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabBinding
import Dreggference.Evm.Erc8551RefuteSound

/-!
# The envelopes behind settled claims and payments

`KeccakSlabBinding.accepts_bound` reads the key and the statement off the call data of the compiled `KeccakSlabVerifier`.
Here it is joined with the claim verifier and the gate, all as compiled bytes: `Deployed` says which code is where, and
`Carries env vk root` that the key in the envelope hashes to `vk` and its proof's public block has the root `root`.

* `accepted_carries`: an accepted envelope carries the key and the root it was accepted for;
* `Grounds` and `established_grounds`: the grounds of an answer of the claim verifier, where a proof's envelope carries the
  screen's key and the public words of an opening of the claim;
* `settle_carries`, `batch_carries`, `refute_carries`: the same of what `settleProof`, `settleBatch` and `refuteStep` did;
* `clean_release_grounds`: a payment of a pending action by the gate rests on such grounds for exactly the action's claim
  with the output CLEAN;
* `carries_key`, `carries_block`: an envelope that carries a hash holds the bytes it is the hash of, or two named blocks
  collide.

What is left to the proof system is that an accepted proof's circuit has a satisfying trace (`Erc8551Meaning.Backed`).
-/

namespace Dreggference.Evm.Erc8551.Verifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate PanZk.Zkvm PanZk.Zkvm.InferenceGate
open Dreggference.Evm.KeccakSlab.Binding (range wordAt' keyLength blockLength Bound)
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
set_option autoImplicit false

/-! ## Envelopes -/

/-- The key payload in an envelope: behind its length, four bytes. -/
def envKey (env : Bytes) : Bytes := range env 4 (wordAt' env 0 / 2 ^ 224)

/-- The public block of an envelope's proof: 44 bytes into the proof, its length a little-endian number at byte 10. -/
def envBlock (env : Bytes) : Bytes :=
  let k := wordAt' env 0 / 2 ^ 224
  let w := wordAt' env (4 + k + 10)
  range env (4 + k + 44) ((w >>> 248 &&& 0xff) ||| (w >>> 240 &&& 0xff) <<< 8)

/-- The key in the envelope hashes to `vk`, its proof's public block has the statement root `root`, and both lie in it. -/
structure Carries (env : Bytes) (vk root : Nat) : Prop where
  key : keccakNat (envKey env) = vk
  root : rootOf (envBlock env) = root
  fits : 4 + (envKey env).length + 44 + (envBlock env).length ≤ env.length

theorem range_append {a b : Bytes} (o n z : Nat) : range (a ++ b ++ List.replicate z 0) (a.length + o) n = range b o n := by
  have e : ∀ (l : Bytes) (k : Nat), (l ++ List.replicate z 0).getD k 0 = l.getD k 0 := by
    intro l k
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
    split
    · rfl
    · next h => rw [List.getElem?_eq_none (by omega)]; split <;> rfl
  apply List.ext_getElem
  · rw [Dreggference.Evm.KeccakSlab.Binding.range_length, Dreggference.Evm.KeccakSlab.Binding.range_length]
  · intro i h1 h2
    have d : ∀ (l : Bytes) (k : Nat), (l.drop k).getD i 0 = l.getD (k + i) 0 := fun l k => by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have k1 : i < (List.takeD n ((a ++ b ++ List.replicate z 0).drop (a.length + o)) 0).length := h1
    have k2 : i < (List.takeD n (b.drop o) 0).length := h2
    have mid : ((a ++ b ++ List.replicate z 0).drop (a.length + o)).getD i 0 = (b.drop o).getD i 0 := by
      rw [d, d, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD,
        show a.length + o + i - a.length = o + i by omega, e]
    exact (takeD_get n _ i k1).trans (mid.trans (takeD_get n _ i k2).symm)

section
variable {ctx : CallContext} {p : Params}

/-- The call data of `verifyReceipt(vk, root, envelope)`. -/
theorem input_words {vk root : Nat} (h1 : vk < 2 ^ 256) (h2 : root < 2 ^ 256) (env : Bytes) (h3 : env.length < 2 ^ 256) :
    let cd := callInput Sel.verifyReceipt [vk, root, 96, env.length] env
    wordAt' cd 0 / 2 ^ 224 = Sel.verifyReceipt ∧ wordAt' cd 4 = vk ∧ wordAt' cd 36 = root ∧ wordAt' cd 100 = env.length ∧
      ∀ o n, range cd (132 + o) n = range env o n := by
  intro cd
  have at_ : ∀ (a : Bytes) (x : Nat) (c : Bytes), x < 2 ^ 256 → cd = a ++ word x ++ c → wordAt' cd a.length = x := by
    intro a x c hx h
    unfold wordAt'
    rw [h]
    have : range (a ++ word x ++ c) a.length 32 = word x := by
      unfold range List.sliceD
      rw [List.append_assoc, List.drop_left' rfl, List.takeD_eq_take _ (by rw [List.length_append, word_length]; omega), List.take_left' (word_length x)]
    rw [this, toNat_word hx]
  have c0 : cd = (word (Sel.verifyReceipt * 2 ^ 224)).take 4 ++ (word vk ++ (word root ++ (word 96 ++ (word env.length ++ (env ++ List.replicate (pad32 env.length - env.length) 0))))) := by
    show callInput _ _ _ = _
    simp only [callInput, abi, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have l4 : ((word (Sel.verifyReceipt * 2 ^ 224)).take 4).length = 4 := by rw [List.length_take, word_length]; rfl
  refine ⟨?_, ?_, ?_, ?_, fun o n => ?_⟩
  · have r : range cd 0 32 = (word (Sel.verifyReceipt * 2 ^ 224)).take 4 ++ (word vk).take 28 := by
      unfold range List.sliceD
      rw [List.drop_zero, c0, List.takeD_eq_take _ (by simp only [List.length_append, l4, word_length]; omega), List.take_append, l4,
        List.take_of_length_le (by rw [l4]; decide), List.take_append_of_le_length (by rw [word_length]; decide)]
    unfold wordAt'
    rw [r, P3OrdinaryRun.toNat_append]
    have hl : ((word vk).take 28).length = 28 := by rw [List.length_take, word_length]; rfl
    have hb := Bytes.toNat_lt ((word vk).take 28)
    rw [hl] at hb ⊢
    rw [show Bytes.toNat ((word (Sel.verifyReceipt * 2 ^ 224)).take 4) = Sel.verifyReceipt by decide]
    omega
  · have := at_ _ vk _ h1 (by rw [c0, List.append_assoc]); rwa [l4] at this
  · have := at_ ((word (Sel.verifyReceipt * 2 ^ 224)).take 4 ++ word vk) root _ h2 (by rw [c0]; simp only [List.append_assoc]; rfl)
    rwa [List.length_append, l4, word_length] at this
  · have := at_ ((word (Sel.verifyReceipt * 2 ^ 224)).take 4 ++ word vk ++ word root ++ word 96) env.length _ h3 (by rw [c0]; simp only [List.append_assoc]; rfl)
    simpa only [List.length_append, l4, word_length] using this
  · have := range_append (a := (word (Sel.verifyReceipt * 2 ^ 224)).take 4 ++ word vk ++ word root ++ word 96 ++ word env.length) (b := env) o n (pad32 env.length - env.length)
    simp only [List.length_append, l4, word_length] at this
    rw [c0, ← this]; simp only [List.append_assoc]

/-! ## The deployment -/

/-- An address runs `code`: it is no precompile and its code no delegation. -/
structure RunsCode (ctx : CallContext) (w : World) (a : Nat) (code : ByteArray) : Prop where
  holds : (Jaune.State.get w.state (Nat.toU256 a).toAddress).code = code
  plain : getDelegatedCodeAddress code = none
  notPrecompile : ¬ ctx.block.rules.isPrecompile (Nat.toU256 a).toAddress

/-- The pinned proof verifier's address runs the bytes that `KeccakSlabVerifier` at `EvmJohnson128` compiles to, on a chain
without state gas. -/
structure Deployed (p : Params) (ctx : CallContext) (w : World) : Prop where
  stateGas : ctx.block.rules.stateGas = none
  slab : ∃ code, KeccakSlab.keccakSlabVerifierJ128.compile = .ok code ∧ RunsCode ctx w p.proofVerifier code

/-- **An accepted envelope carries the key and the root it was accepted for.** -/
theorem accepted_carries {w : World} {vk root : Nat} {env : Bytes} (hd : Deployed p ctx w) (hv : vk < 2 ^ 256) (hr : root < 2 ^ 256)
    (h : Accepted p ctx w vk root env) : Carries env vk root := by
  obtain ⟨code, hcomp, hc, hdel, hpre⟩ := hd.slab
  obtain ⟨small, w', h⟩ := h
  obtain ⟨i0, i1, i2, i3, i4⟩ := input_words hv hr env (by omega)
  have hlen : (callInput Sel.verifyReceipt [vk, root, 96, env.length] env).length < 2 ^ 65 := by
    rw [callInput_length]; unfold pad32; simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨ctxC, sC, o, x, h1, h2, h3, h4, h5, -⟩ := h.child hd.stateGas (by omega) (by decide) (by rw [hc]; exact hdel) hpre
  have b : Bound ctxC.calldata := KeccakSlab.Binding.accepts_bound hcomp (h2.trans hc) h3 (by rw [h1]; omega)
    (by rw [h1]; exact i0.trans (by decide +kernel)) h5
  rw [h1] at b
  generalize callInput Sel.verifyReceipt [vk, root, 96, env.length] env = cd at *
  have k0 : keyLength cd = wordAt' env 0 / 2 ^ 224 := by
    unfold keyLength wordAt'; rw [← i4 0 32]
  have k1 : envKey env = range env 4 (keyLength cd) := by rw [envKey, k0]
  have k2 : envBlock env = range env (4 + keyLength cd + 44) (blockLength cd) := by
    have e : wordAt' cd (136 + keyLength cd + 10) = wordAt' env (4 + keyLength cd + 10) := by
      unfold wordAt'; rw [← i4 (4 + keyLength cd + 10) 32, show 132 + (4 + keyLength cd + 10) = 136 + keyLength cd + 10 by omega]
    unfold blockLength envBlock
    simp only [e, ← k0]
  have key := b.key
  have rt := b.root
  have ft := b.fits
  rw [show range cd 136 (keyLength cd) = range env 4 (keyLength cd) from i4 4 _, i1, ← k1] at key
  rw [show range cd (136 + keyLength cd + 44) (blockLength cd) = range env (4 + keyLength cd + 44) (blockLength cd) by
    rw [← i4, show 132 + (4 + keyLength cd + 44) = 136 + keyLength cd + 44 by omega], i2, ← k2] at rt
  rw [i3] at ft
  exact ⟨key, rt, by rw [k1, k2, KeccakSlab.Binding.range_length, KeccakSlab.Binding.range_length]; exact ft⟩

/-! ## Claims -/

/-- An opening of `d`, and an envelope that carries the screen's key and the opening's public words. -/
def ScreenCarried (p : Params) (d : Nat) : Prop := ∃ (o : Opening) (env : Bytes), o.Ok ∧ d = (o.claim p.model p.policy).digest ∧
  Carries env p.claimVk (rootOf (blockBytes (publicPairs p d o)))

theorem rootOf_lt (b : Bytes) : rootOf b < 2 ^ 256 := keccak_lt _

theorem screened_carried {w : World} {d : Nat} (hd : Deployed p ctx w) (h : Screened p ctx w d) : ScreenCarried p d := by
  obtain ⟨o, env, ok, hdig, ha⟩ := h
  exact ⟨o, env, ok, hdig, accepted_carries hd p.keys_lt.1 (rootOf_lt _) ha⟩

/-- **The grounds of an answer** `(true, cls)` for the digest `d`, with the proof's envelope opened. -/
inductive Grounds (p : Params) (ctx : CallContext) (w : World) (d : Nat) : Nat → Prop where
  | proof (h : ScreenCarried p d) : Grounds p ctx w d 1
  | settled (cls : Nat) (h : slot ctx w (at_ d 1) = cls) (h0 : cls ≠ 0) : Grounds p ctx w d cls
  | batch (cls root : Nat) (under : Under d (batchLog + spareLevels) root) (h : slot ctx w (at_ root 2) = cls) (h0 : cls ≠ 0) : Grounds p ctx w d cls
  | bond (h : slot ctx w (at_ d 3) / 2 ^ 224 = 1) (over : slot ctx w (at_ d 3) / 2 ^ 160 % 2 ^ 64 ≤ ctx.block.timestamp.toNat) : Grounds p ctx w d 3

theorem established_grounds {w : World} {d cls : Nat} (hd : Deployed p ctx w) (h : Established p ctx w d cls) : Grounds p ctx w d cls := by
  cases h with
  | proof h => exact .proof (screened_carried hd h)
  | settled _ h h0 => exact .settled _ h h0
  | batch _ root u h h0 => exact .batch _ root u h h0
  | bond h o => exact .bond h o

/-- **What `settleProof` stored a class for**: a claim with an opening whose public words the accepted envelope carries,
under the screen's key. -/
theorem settle_carries {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (hd : Deployed p ctx s.world) (hs : selector ctx = Sel.settleProof)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : slot ctx t.world (at_ (asked ctx) 1) = 1 ∧ ScreenCarried p (asked ctx) :=
  ⟨(settled_by_proof r hs h).1, screened_carried hd (settled_by_proof r hs h).2⟩

/-- **What `settleBatch` stored a class for**: the root over eight opened claims whose withdrawals and verdicts one envelope
carries, under the batch's key. -/
theorem batch_carries {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (hd : Deployed p ctx s.world) (hs : selector ctx = Sel.settleBatch)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : slot ctx t.world (at_ (asked ctx) 2) = 2 ∧
    ∃ (os : Nat → Opening) (env : Bytes), (∀ k, k < 2 ^ batchLog → (os k).Ok) ∧ asked ctx = batchRoot (fun k => ((os k).claim p.model p.policy).digest) ∧
      Carries env p.batchVk (rootOf (blockBytes (batchPairs p os))) := by
  obtain ⟨h1, os, env, ok, hr, ha⟩ := batch_by_proof r hs h
  exact ⟨h1, os, env, ok, hr, accepted_carries hd p.keys_lt.2.1 (rootOf_lt _) ha⟩

/-- **What `refuteStep` convicted on**: an envelope that carries, under the step's key, the opened states and the digest
that names this caller, this layer and the two commitments. -/
theorem refute_carries {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (hd : Deployed p ctx s.world) (hs : selector ctx = Sel.refuteStep)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : ∃ (layer next : Nat) (trace : Bytes) (so : StepOpening) (env : Bytes), layer < layers ∧
      keccakNat trace = slot ctx s.world (at_ (asked ctx) 4) ∧ next ≠ commitment trace (layer + 1) ∧ so.Ok ∧ so.before layer = commitment trace layer ∧
      so.after layer = next ∧
      Carries env p.stepVk (rootOf (blockBytes (stepPairs p (stepDigest p layer (commitment trace layer) next ctx.caller.toU256.toNat) so))) := by
  obtain ⟨layer, next, trace, so, env, h1, -, h3, h4, h5, h6, h7, h8⟩ := (refuted_by_step r hs h).step
  exact ⟨layer, next, trace, so, env, h1, h3, h4, h5, h6, h7, accepted_carries hd p.keys_lt.2.2.1 (rootOf_lt _) h8⟩

/-! ## The gate -/

theorem verify_input {d : Nat} (hd : d < 2 ^ 256) (ev : Bytes) : let c := callInput Sel.verifyInference [d, 64, ev.length] ev
    Bytes.toNat (c.sliceD 0 32 0) / 2 ^ 224 = Sel.verifyInference ∧ Bytes.toNat (c.sliceD 4 32 0) = d := by
  intro c
  have c0 : c = (word (Sel.verifyInference * 2 ^ 224)).take 4 ++ (word d ++ (word 64 ++ (word ev.length ++ (ev ++ List.replicate (pad32 ev.length - ev.length) 0)))) := by
    show callInput _ _ _ = _
    simp only [callInput, abi, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have l4 : ((word (Sel.verifyInference * 2 ^ 224)).take 4).length = 4 := by rw [List.length_take, word_length]; rfl
  constructor
  · have r : c.sliceD 0 32 0 = (word (Sel.verifyInference * 2 ^ 224)).take 4 ++ (word d).take 28 := by
      unfold List.sliceD
      rw [List.drop_zero, c0, List.takeD_eq_take _ (by simp only [List.length_append, l4, word_length]; omega), List.take_append, l4,
        List.take_of_length_le (by rw [l4]; decide), List.take_append_of_le_length (by rw [word_length]; decide)]
    rw [r, P3OrdinaryRun.toNat_append]
    have hl : ((word d).take 28).length = 28 := by rw [List.length_take, word_length]; rfl
    have hb := Bytes.toNat_lt ((word d).take 28)
    rw [hl] at hb ⊢
    rw [show Bytes.toNat ((word (Sel.verifyInference * 2 ^ 224)).take 4) = Sel.verifyInference by decide]
    omega
  · have r : c.sliceD 4 32 0 = word d := by
      unfold List.sliceD
      rw [c0, List.drop_left' l4, List.takeD_eq_take _ (by simp only [List.length_append, word_length]; omega), List.take_left' (word_length d)]
    rw [r, toNat_word hd]

theorem two_words {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (List.range 2).map (fun i => Bytes.toNat (((abi [a, b]).take 64).drop (32 * i) |>.take 32)) = [a, b] := by
  have e : abi [a, b] = word a ++ word b := by simp [abi]
  have r : (word a ++ word b).take 64 = word a ++ word b := List.take_of_length_le (by rw [List.length_append, word_length, word_length])
  simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, e, r]
  rw [Nat.mul_zero, List.drop_zero, Nat.mul_one, List.take_left' (word_length a), List.drop_left' (word_length a), List.take_of_length_le (Nat.le_of_eq (word_length b)),
    toNat_word ha, toNat_word hb]

/-- **A verified claim has grounds.** When the verifier of an action's epoch is an address that runs the compiled claim
verifier over the compiled proof verifier, an answer the gate acted on rests on `Grounds` for the action's claim, in that
address's storage. -/
theorem verified_grounds {w : World} {id cls : Nat} {output evidence : Bytes} (h : Gate.Verified ctx w id output evidence cls) (hd : Deployed p ctx w) {code : ByteArray} (hcomp : (verifier p).prog.compile = .ok code)
    (hv : RunsCode ctx w ((view ctx w).config ((view ctx w).action id).epoch).verifier code) :
    ∃ ctxV : CallContext, ctxV.recipient = (Nat.toU256 ((view ctx w).config ((view ctx w).action id).epoch).verifier).toAddress ∧ ctxV.block = ctx.block ∧
      Grounds p ctxV w (claimOf ctx (view ctx w) id output).digest cls := by
  obtain ⟨w', hr⟩ := h.answered
  have small := h.short
  have hlen : (callInput Sel.verifyInference [(claimOf ctx (view ctx w) id output).digest, 64, evidence.length] evidence).length < 2 ^ 65 := by
    rw [callInput_length]; unfold pad32; simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨ctxV, sV, o, x, h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11⟩ := hr.child hd.stateGas (by omega) (Nat.le_of_ble_eq_true rfl) (by rw [hv.holds]; exact hv.plain) hv.notPrecompile
  obtain ⟨i1, i2⟩ := verify_input (d := (claimOf ctx (view ctx w) id output).digest) (keccak_lt _) evidence
  have r : Runs p ctxV sV := ⟨by rw [h2, hv.holds]; exact hcomp, h3, h11⟩
  have hsel : selector ctxV = Sel.verifyInference := by unfold selector cdRange; rw [h1]; exact i1
  have hask : asked ctxV = (claimOf ctx (view ctx w) id output).digest := by unfold asked cdRange; rw [h1]; exact i2
  refine ⟨ctxV, h9, h10, ?_⟩
  have hd' : Deployed p ctxV sV.world := by
    obtain ⟨c, a1, a2, a3, a4⟩ := hd.slab
    exact ⟨by rw [h10]; exact hd.stateGas, c, a1, by rw [h4]; exact a2, a3, by rw [h10]; exact a4⟩
  rcases verify_established r hsel h5 with e | ⟨cls', e, h0, he⟩
  · have h8 : [1, cls] = (List.range 2).map (fun i => Bytes.toNat ((o.take 64).drop (32 * i) |>.take 32)) := h8
    rw [e, two_words (by decide) (by decide)] at h8
    simp at h8
  · have hc : cls = cls' := by
      have hb : cls' < 2 ^ 256 := by
        cases he with
        | proof _ => decide
        | settled _ h _ => rw [← h]; exact slot_lt _ _ _
        | batch _ _ _ h _ => rw [← h]; exact slot_lt _ _ _
        | bond _ _ => decide
      have h8 : [1, cls] = (List.range 2).map (fun i => Bytes.toNat ((o.take 64).drop (32 * i) |>.take 32)) := h8
      rw [e, two_words (by decide) hb] at h8
      simpa using h8
    rw [hc, ← hask]
    have g := established_grounds hd' he
    rw [h4] at g; exact g

/-- **A payment of a pending action rests on these grounds.** Of the compiled gate: a finishing call that paid closed one
action `id` and called its recipient with its amount, and if the action was pending, then under a verifier that is the
compiled claim verifier over the compiled `KeccakSlabVerifier`, the action's claim with the output CLEAN has `Grounds`: an
envelope that carries the screen's key and the claim's public words, or what an earlier call stored on such an envelope
(`settle_carries`, `batch_carries`), or a bond whose window is over. -/
theorem clean_release_grounds {g : Gate.Params} {s t : Frame.State} {o : Bytes} (r : Gate.Runs g ctx s) (inv : Inv (view ctx s.world))
    (hd : Deployed p ctx s.world) {code : ByteArray} (hcomp : (verifier p).prog.compile = .ok code)
    (hv : ∀ id, ((view ctx s.world).action id).status = 1 → RunsCode ctx s.world ((view ctx s.world).config ((view ctx s.world).action id).epoch).verifier code)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    t.world = s.world ∨ Step g ctx.block.timestamp.toNat (vault ctx s.world) (view ctx s.world) (view ctx t.world) 0 ∨
    ∃ id w1, ((view ctx s.world).action id).released = 0 ∧ ((view ctx w1).action id).released = 1 ∧
      Ran ctx false w1 t.world ((view ctx s.world).action id).recipient ((view ctx s.world).action id).amount [] [] ∧
      (((view ctx s.world).action id).status = 1 → ∃ (cls : Nat) (ctxV : CallContext), cls ≠ 0 ∧
        ctxV.recipient = (Nat.toU256 ((view ctx s.world).config ((view ctx s.world).action id).epoch).verifier).toAddress ∧ ctxV.block = ctx.block ∧
        Grounds p ctxV s.world (claimOf ctx (view ctx s.world) id [1]).digest cls) := by
  rcases no_unverified_or_weak_class_release r inv h with e | st | ⟨id, w1, h1, h2, h3, h4, -⟩
  · exact .inl e
  · exact .inr (.inl st)
  · refine .inr (.inr ⟨id, w1, h1, h2, h3, fun hp => ?_⟩)
    obtain ⟨ev, cls, V⟩ := h4 hp
    obtain ⟨ctxV, a, b, c⟩ := verified_grounds V hd hcomp (hv id hp)
    exact ⟨cls, ctxV, V.notUnverified, a, b, c⟩

/-! ## What an envelope that carries a hash holds -/

/-- **The key itself**, or two keys with one digest: the envelope's and the pinned one. -/
theorem carries_key {env key : Bytes} {root : Nat} (h : Carries env (keccakNat key) root) :
    envKey env = key ∨ (envKey env ≠ key ∧ keccakNat (envKey env) = keccakNat key) := by
  by_cases q : envKey env = key
  · exact .inl q
  · exact .inr ⟨q, h.key⟩

theorem word_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : word a = word b) : a = b := by
  have := congrArg Bytes.toNat h
  rwa [toNat_word ha, toNat_word hb] at this

/-- **The public block itself**, or two blocks with one hash, or two root blocks with one hash. -/
theorem carries_block {env block : Bytes} {vk : Nat} (h : Carries env vk (rootOf block)) : envBlock env = block ∨
    (envBlock env ≠ block ∧ keccakNat (envBlock env) = keccakNat block) ∨
    ([1, 0] ++ word (keccakNat (envBlock env)) ≠ [1, 0] ++ word (keccakNat block) ∧ rootOf (envBlock env) = rootOf block) := by
  by_cases q : envBlock env = block
  · exact .inl q
  · by_cases r : [1, 0] ++ word (keccakNat (envBlock env)) = [1, 0] ++ word (keccakNat block)
    · exact .inr (.inl ⟨q, word_inj (keccak_lt _) (keccak_lt _) (List.append_cancel_left r)⟩)
    · exact .inr (.inr ⟨r, h.root⟩)

end

#assert_std_axioms accepted_carries settle_carries batch_carries refute_carries verified_grounds clean_release_grounds carries_key carries_block

end Dreggference.Evm.Erc8551.Verifier

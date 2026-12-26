-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551RefuteSound

/-!
# What settled and refuted claims mean

The claim verifier's grounds (`Screened`, `BatchScreened`, `Refuted`) name a proof that was accepted on public words the
contract computed. Here is what those words say when the proof's circuit has a satisfying trace (`Backed`), which is what
the proof system argues for:

* `screened_means`, `batch_means`: the opened verdicts are the policy's on the opened withdrawals;
* `refuted_means`: the refuted assertion's commitment after some layer is not the commitment to the policy's state there,
  though the one before it is to the state that was opened; so (`honest_not_refuted`) an assertion whose layer is right
  is refuted only with two states of one commitment;
* `settled_claim_means`, `settled_batch_means`: from a finished call of the contract's bytes to that, with the one step
  that is owed in the statement: `Backed` of the very words whose proof the pinned verifier accepted in this call. It is
  no hypothesis on all proofs, since an argument system has accepting proofs without a trace and only makes them
  hard to find: such a hypothesis would hold of no verifier;
* `under_batch`: a claim with a path to the root of a batch screened with given openings is one of those eight, or that path
  and their tree hold two blocks with one hash, or a block that hashes to zero.
-/

namespace Dreggference.Evm.Erc8551.Verifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open PanZk.Zkvm.WithdrawalScreen (Model screenCircuit stepCircuit batchCircuit policy policy_ok verdict hiddenLayer outputLayer Screening)
set_option autoImplicit false

/-- The circuit has a trace with these public words. -/
def Backed (c : Dsig.Compiler.SlabCircuit.SlabCircuit) (pub : List (Nat × BitVec 64)) : Prop := ∃ w, c.Sat (pub.map (·.2)) w

/-- A deployment with the policy's words. -/
structure ForPolicy (p : Params) : Prop where
  verdictWord : p.verdictWord = 59
  stride : p.stride = 64
  unit : ∀ i : Fin 3, p.stepUnit i = 39 + 9 * i.val
  stepVerdict : p.stepVerdict = 62

/-- The deployed verifier names the screening model, policy, circuits and their word layout. -/
structure PolicyDeployment (p : Params) : Prop extends ForPolicy p where
  model : p.model = modelCommitment policy
  rules : p.policy = policyCommitment
  claim : p.claimVk = screenVk policy
  batch : p.batchVk = batchKey policy

/-- The indices the contract hashes are the circuits' public words, in order. -/
theorem publicPairs_words {p : Params} (h : ForPolicy p) (d : Nat) (o : Opening) : (publicPairs p d o).map (·.1) = (screenCircuit policy).pubIoWords := by
  rw [policy_words.1]
  simp only [publicPairs, digestPairs, digestWords, screenPairs, withdrawalPairs, h.verdictWord, show List.range 4 = [0, 1, 2, 3] from rfl,
    show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.zero_add]

theorem batchPairs_words {p : Params} (h : ForPolicy p) (os : Nat → Opening) : (batchPairs p os).map (·.1) = (batchCircuit policy batchLog).pubIoWords := by
  rw [policy_words.2.2]
  simp only [batchPairs, List.map_flatMap]
  congr 1; funext k
  simp only [screenPairs, withdrawalPairs, h.verdictWord, h.stride, List.map_cons, List.map_nil, List.cons_append, List.nil_append]

theorem stepPairs_words {p : Params} (h : ForPolicy p) (d : Nat) {o : StepOpening} (ok : o.Ok) :
    (stepPairs p d o).map (·.1) = (stepCircuit policy).pubIoWords := by
  rw [policy_step_words.1]
  have la := ok.la; have lb := ok.lb
  obtain ⟨x, a, b⟩ := o
  match a, b, la, lb with
  | [a0, a1, a2], [b0, b1, b2], _, _ =>
    simp only [stepPairs, digestPairs, digestWords, withdrawalPairs, h.unit, h.stepVerdict, show List.range 4 = [0, 1, 2, 3] from rfl,
      show List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] from rfl, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Nat.zero_add]
    decide

/-! ## Claims -/

theorem ofNat_small {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact this

theorem verdict_lt (m : Model) (x : PanZk.Zkvm.WithdrawalScreen.Withdrawal) : verdict m x < 2 ^ 64 := by unfold verdict; split <;> decide
theorem output_lt (m : Model) (h : List Nat) : outputLayer m h < 256 := by unfold outputLayer; split <;> decide

/-- **The opened verdict is the policy's.** -/
theorem screened_means {p : Params} {d : Nat} {o : Opening} (ok : o.Ok) (h : Backed (screenCircuit policy) (publicPairs p d o)) :
    o.verdict = verdict policy o.withdrawal := by
  obtain ⟨w, h⟩ := h
  have e : (publicPairs p d o).map (·.2) = digestWords d ++ o.withdrawal.words ++ [BitVec.ofNat 64 o.verdict] := rfl
  rw [e] at h
  have := PanZk.Zkvm.WithdrawalScreen.screen_sound policy_ok (d := digestWords d) rfl ok.small.1 ok.small.2 h
  exact ofNat_small (by have := ok.verdict; omega) (verdict_lt _ _) this

/-- **Each of the eight verdicts is the policy's.** -/
theorem batch_means {p : Params} {os : Nat → Opening} (ok : ∀ k, k < 2 ^ batchLog → (os k).Ok) (h : Backed (batchCircuit policy batchLog) (batchPairs p os)) :
    ∀ k, k < 2 ^ batchLog → (os k).verdict = verdict policy (os k).withdrawal := by
  obtain ⟨w, h⟩ := h
  have e : (batchPairs p os).map (·.2) = ((List.range (2 ^ batchLog)).map fun k => (os k).screening).flatMap Screening.words := by
    simp only [batchPairs, List.map_flatMap, List.flatMap_map]; rfl
  rw [e] at h
  intro k hk
  have := PanZk.Zkvm.WithdrawalScreen.batchScreen_sound policy_ok (by simp) (by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact (ok j (List.mem_range.1 hj)).small) h _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  exact ofNat_small (by have := (ok k hk).verdict; omega) (verdict_lt _ _) this

/-- **What a claim settled by proof means, from the contract's bytes**: a finished `settleProof` opened its digest as a claim about a withdrawal, on a proof that
the pinned verifier accepted there; and if that proof's circuit has a trace, the verdict is the policy's. -/
theorem settled_claim_means {p : Params} {ctx : CallContext} {s t : Frame.State} {out : Bytes} (pin : PolicyDeployment p)
    (r : Runs p ctx s) (hs : selector ctx = Sel.settleProof)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished out t)) :
    slot ctx t.world (at_ (asked ctx) 1) = 1 ∧ ∃ (o : Opening) (envelope : Bytes), o.Ok ∧
      asked ctx = (o.claim (modelCommitment policy) policyCommitment).digest ∧
      (publicPairs p (asked ctx) o).map (·.1) = (screenCircuit policy).pubIoWords ∧
      Accepted p ctx s.world (screenVk policy) (rootOf (blockBytes (publicPairs p (asked ctx) o))) envelope ∧
      (Backed (screenCircuit policy) (publicPairs p (asked ctx) o) → o.verdict = verdict policy o.withdrawal) := by
  obtain ⟨h1, o, envelope, ok, hd, ha⟩ := settled_by_proof r hs h
  rw [pin.model, pin.rules] at hd
  rw [pin.claim] at ha
  exact ⟨h1, o, envelope, ok, hd, publicPairs_words pin.toForPolicy _ _, ha, screened_means ok⟩

/-- The same of a batch: eight openings under the settled root, on one accepted proof. -/
theorem settled_batch_means {p : Params} {ctx : CallContext} {s t : Frame.State} {out : Bytes} (pin : PolicyDeployment p)
    (r : Runs p ctx s) (hs : selector ctx = Sel.settleBatch)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished out t)) :
    slot ctx t.world (at_ (asked ctx) 2) = 2 ∧ ∃ (os : Nat → Opening) (envelope : Bytes), (∀ k, k < 2 ^ batchLog → (os k).Ok) ∧
      asked ctx = batchRoot (fun k => ((os k).claim (modelCommitment policy) policyCommitment).digest) ∧
      (batchPairs p os).map (·.1) = (batchCircuit policy batchLog).pubIoWords ∧
      Accepted p ctx s.world (batchKey policy) (rootOf (blockBytes (batchPairs p os))) envelope ∧
      (Backed (batchCircuit policy batchLog) (batchPairs p os) → ∀ k, k < 2 ^ batchLog → (os k).verdict = verdict policy (os k).withdrawal) := by
  obtain ⟨h1, os, envelope, ok, hd, ha⟩ := batch_by_proof r hs h
  rw [pin.model, pin.rules] at hd
  rw [pin.batch] at ha
  exact ⟨h1, os, envelope, ok, hd, batchPairs_words pin.toForPolicy _, ha, batch_means ok⟩

/-! ## Refutations -/

/-- The commitment to the policy's state after a layer, from the opened state before it. -/
def StepOpening.trueAfter (o : StepOpening) (layer : Nat) : Nat :=
  if layer = 0 then keccakNat (abi (hiddenLayer policy o.x.withdrawal)) else keccakNat [UInt8.ofNat (outputLayer policy o.a)]

/-- **An opened step with a satisfied circuit gives the policy's state.** -/
theorem step_means {p : Params} {d : Nat} {o : StepOpening} (ok : o.Ok) (h : Backed (stepCircuit policy) (stepPairs p d o)) (layer : Nat) :
    o.after layer = o.trueAfter layer := by
  obtain ⟨w, h⟩ := h
  have la := ok.la; have lb := ok.lb
  have e : (stepPairs p d o).map (·.2) = digestWords d ++ o.x.withdrawal.words ++ o.a.map (BitVec.ofNat 64) ++ o.b.map (BitVec.ofNat 64) ++ [BitVec.ofNat 64 o.x.verdict] := by
    obtain ⟨x, a, b⟩ := o
    match a, b, la, lb with
    | [a0, a1, a2], [b0, b1, b2], _, _ => rfl
  rw [e] at h
  obtain ⟨h1, h2⟩ := PanZk.Zkvm.WithdrawalScreen.refuteStep_sound policy_ok (d := digestWords d) rfl ok.x.small.1 ok.x.small.2 (by rw [la]; rfl) (by rw [List.length_map, lb]; rfl) ok.a h
  have hb : o.b = hiddenLayer policy o.x.withdrawal := by
    have inj : ∀ {l l' : List Nat}, (∀ n ∈ l, n < 2 ^ 64) → (∀ n ∈ l', n < 2 ^ 64) → l.map (BitVec.ofNat 64) = l'.map (BitVec.ofNat 64) → l = l' := by
      intro l
      induction l with
      | nil => intro l' _ _ h; exact (List.map_eq_nil_iff.1 h.symm).symm
      | cons x l ih =>
        intro l' hl hl' h
        cases l' with
        | nil => cases h
        | cons y l' =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [ofNat_small (hl x List.mem_cons_self) (hl' y List.mem_cons_self) h.1,
            ih (fun n hn => hl n (List.mem_cons_of_mem _ hn)) (fun n hn => hl' n (List.mem_cons_of_mem _ hn)) h.2]
    exact inj (fun n hn => by have := ok.b n hn; omega) (fun n hn => by have := PanZk.Zkvm.WithdrawalScreen.hiddenLayer_le policy_ok _ n hn; omega) h1
  have hv : o.x.verdict = outputLayer policy o.a := ofNat_small (by have := ok.x.verdict; omega) (by have := output_lt policy o.a; omega) h2
  unfold StepOpening.after StepOpening.trueAfter Opening.output
  rw [hb, hv]

/-- **What a refutation found**: the assertion's commitment after the layer is not the policy's state's, which follows the
state its commitment before the layer is of. -/
theorem refuted_means {p : Params} {trace : Bytes} {layer next d : Nat} {o : StepOpening} (ok : o.Ok) (hb : o.before layer = commitment trace layer)
    (ha : o.after layer = next) (hn : next ≠ commitment trace (layer + 1)) (h : Backed (stepCircuit policy) (stepPairs p d o)) :
    o.before layer = commitment trace layer ∧ o.trueAfter layer ≠ commitment trace (layer + 1) :=
  ⟨hb, by rw [← step_means ok h layer, ha]; exact hn⟩

/-- **An honest layer is not refuted**: when the assertion's commitments around the layer are those of a state and of the
policy's next state, a refutation opened another state with the same commitment. -/
theorem honest_not_refuted {p : Params} {trace : Bytes} {layer next d : Nat} {o s : StepOpening} (ok : o.Ok) (hb : o.before layer = commitment trace layer)
    (ha : o.after layer = next) (hn : next ≠ commitment trace (layer + 1)) (h : Backed (stepCircuit policy) (stepPairs p d o))
    (h0 : s.before layer = commitment trace layer) (h1 : s.trueAfter layer = commitment trace (layer + 1)) :
    o.before layer = s.before layer ∧ (if layer = 0 then (o.x.recipient, o.x.amount, o.x.balance, o.x.isNew) ≠ (s.x.recipient, s.x.amount, s.x.balance, s.x.isNew) else o.a ≠ s.a) := by
  have m := (refuted_means ok hb ha hn h).2
  refine ⟨hb.trans h0.symm, ?_⟩
  rw [← h1] at m
  split
  · next l =>
    intro e
    simp only [Prod.mk.injEq] at e
    apply m
    unfold StepOpening.trueAfter
    rw [ite_eq_left l, ite_eq_left l, show o.x.withdrawal = s.x.withdrawal by unfold Opening.withdrawal; rw [e.1, e.2.1, e.2.2.1, e.2.2.2]]
  · next l =>
    intro e
    apply m
    unfold StepOpening.trueAfter
    rw [ite_eq_right l, ite_eq_right l, e]

/-! ## The batch's tree -/

/-- A path from a leaf up: on which side the path's hash is, and the sibling. -/
inductive Path where
  | leaf
  | left (s : Nat) (p : Path)
  | right (s : Nat) (p : Path)

def Path.height : Path → Nat
  | leaf => 0
  | left _ p | right _ p => p.height + 1

def Path.value (d : Nat) : Path → Nat
  | leaf => Verifier.leaf d
  | left s p => node (p.value d) s
  | right s p => node s (p.value d)

/-- The bytes the path hashes. -/
def Path.blocks (d : Nat) : Path → List Bytes
  | leaf => [abi [leafTag, d]]
  | left s p => abi [nodeTag, p.value d, s] :: p.blocks d
  | right s p => abi [nodeTag, s, p.value d] :: p.blocks d

/-- The siblings are words. -/
def Path.Words : Path → Prop
  | leaf => True
  | left s p | right s p => s < 2 ^ 256 ∧ p.Words

theorem under_path {d n h : Nat} (u : Under d n h) : ∃ p : Path, p.Words ∧ p.height = n ∧ p.value d = h := by
  induction u with
  | leaf => exact ⟨.leaf, trivial, rfl, rfl⟩
  | left s hs _ ih => obtain ⟨p, h0, h1, h2⟩ := ih; exact ⟨.left s p, ⟨hs, h0⟩, by rw [Path.height, h1], by rw [Path.value, h2]⟩
  | right s hs _ ih => obtain ⟨p, h0, h1, h2⟩ := ih; exact ⟨.right s p, ⟨hs, h0⟩, by rw [Path.height, h1], by rw [Path.value, h2]⟩

/-- The bytes the batch's tree hashes. -/
def treeBlocks (d : Nat → Nat) : Nat → Nat → List Bytes
  | 0, i => [abi [leafTag, d i]]
  | k + 1, i => abi [nodeTag, tree (fun j => leaf (d j)) k i, tree (fun j => leaf (d j)) k (i + 2 ^ k)] :: (treeBlocks d k i ++ treeBlocks d k (i + 2 ^ k))

def spareBlocks (h : Nat) : Nat → List Bytes
  | 0 => []
  | n + 1 => abi [nodeTag, spare h n, 0] :: spareBlocks h n

def batchBlocks (d : Nat → Nat) : List Bytes := spareBlocks (tree (fun j => leaf (d j)) batchLog 0) spareLevels ++ treeBlocks d batchLog 0

/-- Two blocks, one of each list, with one hash; or a block of the first that hashes to zero. -/
def Clash (a b : List Bytes) : Prop := (∃ x ∈ a, ∃ y ∈ b, x ≠ y ∧ keccakNat x = keccakNat y) ∨ ∃ x ∈ a, keccakNat x = 0

theorem Clash.mono {a a' b b' : List Bytes} (h : Clash a b) (ha : ∀ x ∈ a, x ∈ a') (hb : ∀ x ∈ b, x ∈ b') : Clash a' b' := by
  rcases h with ⟨x, hx, y, hy, h⟩ | ⟨x, hx, h⟩
  · exact .inl ⟨x, ha x hx, y, hb y hy, h⟩
  · exact .inr ⟨x, ha x hx, h⟩

theorem abi_inj : ∀ {a b : List Nat}, (∀ x ∈ a, x < 2 ^ 256) → (∀ x ∈ b, x < 2 ^ 256) → abi a = abi b → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by have := congrArg List.length h; rw [abi_length, abi_length] at this; simp at this
  | x :: a, [], _, _, h => by have := congrArg List.length h; rw [abi_length, abi_length] at this; simp at this
  | x :: a, y :: b, ha, hb, h => by
    simp only [abi, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [P3WideTimes.word_length, P3WideTimes.word_length])
    have e := congrArg Bytes.toNat h1
    rw [P3WideTimes.toNat_word (ha x List.mem_cons_self), P3WideTimes.toNat_word (hb y List.mem_cons_self)] at e
    rw [e, abi_inj (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz)) h2]

theorem Path.value_lt (d : Nat) (p : Path) : p.value d < 2 ^ 256 := by cases p <;> exact keccak_lt _
theorem tree_lt (d : Nat → Nat) (k i : Nat) : tree (fun j => leaf (d j)) k i < 2 ^ 256 := by cases k <;> exact keccak_lt _

theorem node_open {a b s h : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hs : s < 2 ^ 256) (hh : h < 2 ^ 256) (e : node s h = node a b) :
    (s = a ∧ h = b) ∨ (abi [nodeTag, s, h] ≠ abi [nodeTag, a, b] ∧ keccakNat (abi [nodeTag, s, h]) = keccakNat (abi [nodeTag, a, b])) := by
  by_cases q : abi [nodeTag, s, h] = abi [nodeTag, a, b]
  · left
    have t : nodeTag < 2 ^ 256 := by decide
    have := abi_inj (by simp [hs, hh, t]) (by simp [ha, hb, t]) q
    simpa using this
  · exact .inr ⟨q, e⟩

theorem open_tree {d : Nat} {ds : Nat → Nat} (hd : d < 2 ^ 256) (hds : ∀ k, ds k < 2 ^ 256) : ∀ (k i : Nat) (p : Path), p.Words → p.height = k →
    p.value d = tree (fun j => leaf (ds j)) k i → (∃ j, i ≤ j ∧ j < i + 2 ^ k ∧ d = ds j) ∨ Clash (p.blocks d) (treeBlocks ds k i)
  | 0, i, .leaf, _, _, h => by
    by_cases q : abi [leafTag, d] = abi [leafTag, ds i]
    · left
      have t : leafTag < 2 ^ 256 := by decide
      have := abi_inj (by simp [hd, t]) (by simp [hds i, t]) q
      exact ⟨i, Nat.le_refl _, by simp, by simpa using this⟩
    · exact .inr (.inl ⟨_, List.mem_cons_self, _, List.mem_cons_self, q, h⟩)
  | 0, _, .left _ _, _, hh, _ => by simp [Path.height] at hh
  | 0, _, .right _ _, _, hh, _ => by simp [Path.height] at hh
  | _ + 1, _, .leaf, _, hh, _ => by simp [Path.height] at hh
  | k + 1, i, .left s p, hw, hh, h => by
    rcases node_open (tree_lt _ _ _) (tree_lt _ _ _) (p.value_lt d) hw.1 h with ⟨e, -⟩ | c
    · rcases open_tree hd hds k i p hw.2 (by simpa [Path.height] using hh) e with ⟨j, h1, h2, h3⟩ | c
      · exact .inl ⟨j, h1, by rw [Nat.pow_succ]; omega, h3⟩
      · exact .inr (c.mono (fun x hx => List.mem_cons_of_mem _ hx) fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    · exact .inr (.inl ⟨_, List.mem_cons_self, _, List.mem_cons_self, c⟩)
  | k + 1, i, .right s p, hw, hh, h => by
    rcases node_open (tree_lt _ _ _) (tree_lt _ _ _) hw.1 (p.value_lt d) h with ⟨-, e⟩ | c
    · rcases open_tree hd hds k (i + 2 ^ k) p hw.2 (by simpa [Path.height] using hh) e with ⟨j, h1, h2, h3⟩ | c
      · exact .inl ⟨j, by omega, by rw [Nat.pow_succ]; omega, h3⟩
      · exact .inr (c.mono (fun x hx => List.mem_cons_of_mem _ hx) fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx))
    · exact .inr (.inl ⟨_, List.mem_cons_self, _, List.mem_cons_self, c⟩)

theorem Path.value_mem (d : Nat) (p : Path) : ∃ x ∈ p.blocks d, keccakNat x = p.value d := by
  cases p <;> exact ⟨_, List.mem_cons_self, rfl⟩

/-- **A path to a batch's root starts at one of its eight claims**, or two of the hashed blocks clash. -/
theorem open_batch {d : Nat} {ds : Nat → Nat} (hd : d < 2 ^ 256) (hds : ∀ k, ds k < 2 ^ 256) (p : Path) (hw : p.Words)
    (hh : p.height = batchLog + spareLevels) (h : p.value d = batchRoot ds) :
    (∃ k, k < 2 ^ batchLog ∧ d = ds k) ∨ Clash (p.blocks d) (batchBlocks ds) := by
  have key : ∀ (n : Nat) (p : Path), p.Words → p.height = batchLog + n → p.value d = spare (tree (fun j => leaf (ds j)) batchLog 0) n →
      (∃ k, k < 2 ^ batchLog ∧ d = ds k) ∨ Clash (p.blocks d) (spareBlocks (tree (fun j => leaf (ds j)) batchLog 0) n ++ treeBlocks ds batchLog 0) := by
    intro n
    induction n with
    | zero =>
      intro p hw hh h
      rcases open_tree hd hds batchLog 0 p hw hh h with ⟨j, -, h2, h3⟩ | c
      · exact .inl ⟨j, by simpa using h2, h3⟩
      · exact .inr (c.mono (fun _ h => h) fun x hx => hx)
    | succ n ih =>
      intro p hw hh h
      have sl : spare (tree (fun j => leaf (ds j)) batchLog 0) n < 2 ^ 256 := by cases n <;> first | exact tree_lt _ _ _ | exact keccak_lt _
      match p, hw, hh, h with
      | .leaf, _, hh, _ => simp [Path.height, batchLog] at hh
      | .left s p, hw, hh, h =>
        rcases node_open sl (by decide) (p.value_lt d) hw.1 h with ⟨e, -⟩ | c
        · rcases ih p hw.2 (by simp only [Path.height] at hh; omega) e with r | c
          · exact .inl r
          · exact .inr (c.mono (fun x hx => List.mem_cons_of_mem _ hx) fun x hx => List.mem_cons_of_mem _ hx)
        · exact .inr (.inl ⟨_, List.mem_cons_self, _, List.mem_cons_self, c⟩)
      | .right s p, hw, hh, h =>
        rcases node_open sl (by decide) hw.1 (p.value_lt d) h with ⟨-, e⟩ | c
        · obtain ⟨x, hx, e'⟩ := p.value_mem d
          exact .inr (.inr ⟨x, List.mem_cons_of_mem _ hx, e'.trans e⟩)
        · exact .inr (.inl ⟨_, List.mem_cons_self, _, List.mem_cons_self, c⟩)
  exact key spareLevels p hw hh h

/-- **A claim read by its path is one of the screened eight**, and its verdict is the policy's if the batch's circuit has a trace with their
words; or the path's blocks and the openings' tree hold two blocks with one hash, or one that hashes to zero. The openings are the ones the batch
was screened with (`BatchScreened`, `settled_batch_means` name them) and the path is the one the claim was read by, so the clash is among the
blocks of these two. -/
theorem under_batch {p : Params} {d root : Nat} {os : Nat → Opening} (hd : d < 2 ^ 256) (ok : ∀ k, k < 2 ^ batchLog → (os k).Ok)
    (hr : root = batchRoot fun k => ((os k).claim p.model p.policy).digest) (path : Path) (hw : path.Words)
    (hh : path.height = batchLog + spareLevels) (hv : path.value d = root) :
    (∃ k, k < 2 ^ batchLog ∧ d = ((os k).claim p.model p.policy).digest ∧
        (Backed (batchCircuit policy batchLog) (batchPairs p os) → (os k).verdict = verdict policy (os k).withdrawal)) ∨
      Clash (path.blocks d) (batchBlocks fun k => ((os k).claim p.model p.policy).digest) :=
  (open_batch hd (fun _ => keccak_lt _) path hw hh (hv.trans hr)).imp_left fun ⟨k, hk, e⟩ => ⟨k, hk, e, fun hb => batch_means ok hb k hk⟩

#assert_std_axioms ofNat_small verdict_lt output_lt under_path Clash.mono abi_inj Path.value_lt tree_lt node_open open_tree Path.value_mem
#assert_std_axioms settled_claim_means settled_batch_means under_batch screened_means batch_means step_means refuted_means honest_not_refuted open_batch publicPairs_words batchPairs_words stepPairs_words

end Dreggference.Evm.Erc8551.Verifier

-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551Screen
import Dreggference.Evm.Erc8551GateMain

/-!
# What the verifier's answers rest on

Of the compiled bytes of `verifier p`:

* `verify_established`: an answer `(true, cls)` of `verifyInference` for the digest `d` has one of four grounds
  (`Established`), and `cls` is never `Unverified`;
* `settled_by_proof`: `settleProof` stored a class for a digest after the pinned proof verifier accepted a proof of the
  screen on the public words of an opening of that digest (`Screened`);
* `batch_by_proof`: `settleBatch` stored one for a root after it accepted one proof on the public words of eight openings
  whose tree has that root (`BatchScreened`);

What a finished `refuteStep` was is in `Erc8551RefuteSound`. `Erc8551Meaning` says what they mean when an accepted proof has a satisfied circuit.
-/

namespace Dreggference.Evm.Erc8551.Verifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate PanZk.Zkvm PanZk.Zkvm.InferenceGate
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop} {p : Params}

/-! ## Words -/

/-- A slot of map `m`. -/
def at_ (k m : Nat) : Nat := keccakNat (abi [k, m])

/-- `node s h` and `node h s` are the parents of `h`; `leaf d` is the leaf of the digest `d`. -/
def leaf (d : Nat) : Nat := keccakNat (abi [leafTag, d])
def node (a b : Nat) : Nat := keccakNat (abi [nodeTag, a, b])

/-- `h` is a hash `n` levels above the leaf of `d`. -/
inductive Under (d : Nat) : Nat → Nat → Prop where
  | leaf : Under d 0 (leaf d)
  | left {n h : Nat} (s : Nat) (hs : s < 2 ^ 256) : Under d n h → Under d (n + 1) (node h s)
  | right {n h : Nat} (s : Nat) (hs : s < 2 ^ 256) : Under d n h → Under d (n + 1) (node s h)

/-- The root over the hashes `l i .. l (i + 2^k - 1)`. -/
def tree (l : Nat → Nat) : Nat → Nat → Nat
  | 0, i => l i
  | k + 1, i => node (tree l k i) (tree l k (i + 2 ^ k))

def spare (h : Nat) : Nat → Nat
  | 0 => h
  | n + 1 => node (spare h n) 0

/-- The root of a batch's digests. -/
def batchRoot (d : Nat → Nat) : Nat := spare (tree (fun k => leaf (d k)) batchLog 0) spareLevels

/-- `verifyReceipt(vk, root, envelope)` of the pinned proof verifier, called from the world `w`, returned `true`. -/
def Accepted (p : Params) (ctx : CallContext) (w : World) (vk root : Nat) (envelope : Bytes) : Prop :=
  envelope.length < 2 ^ 64 ∧ ∃ w', Ran ctx true w w' p.proofVerifier 0 (callInput Sel.verifyReceipt [vk, root, 96, envelope.length] envelope) [1]

/-- **A screened claim**: an opening of the digest `d`, as a claim of the pinned model and policy about a withdrawal, and
an accepted proof of the screen circuit whose public words are `d`, that withdrawal and that verdict. -/
def Screened (p : Params) (ctx : CallContext) (w : World) (d : Nat) : Prop :=
  ∃ (o : Opening) (envelope : Bytes), o.Ok ∧ d = (o.claim p.model p.policy).digest ∧
    Accepted p ctx w p.claimVk (rootOf (blockBytes (publicPairs p d o))) envelope

/-- **A screened batch**: eight openings whose claims' tree has this root, and an accepted proof whose public words are
their withdrawals and verdicts. -/
def BatchScreened (p : Params) (ctx : CallContext) (w : World) (root : Nat) : Prop :=
  ∃ (os : Nat → Opening) (envelope : Bytes), (∀ k, k < 2 ^ batchLog → (os k).Ok) ∧
    root = batchRoot (fun k => ((os k).claim p.model p.policy).digest) ∧
    Accepted p ctx w p.batchVk (rootOf (blockBytes (batchPairs p os))) envelope

/-- **The grounds of an answer** for the digest `d` in the world `w`. -/
inductive Established (p : Params) (ctx : CallContext) (w : World) (d : Nat) : Nat → Prop where
  /-- The evidence opens `d` and the pinned verifier accepted its proof, in this call. -/
  | proof (h : Screened p ctx w d) : Established p ctx w d 1
  /-- `d` was settled before. -/
  | settled (cls : Nat) (h : slot ctx w (at_ d 1) = cls) (h0 : cls ≠ 0) : Established p ctx w d cls
  /-- `d` is a leaf under a settled batch root. -/
  | batch (cls root : Nat) (under : Under d (batchLog + spareLevels) root) (h : slot ctx w (at_ root 2) = cls) (h0 : cls ≠ 0) : Established p ctx w d cls
  /-- An assertion of `d` stands and its window is over. -/
  | bond (h : slot ctx w (at_ d 3) / 2 ^ 224 = 1) (over : slot ctx w (at_ d 3) / 2 ^ 160 % 2 ^ 64 ≤ ctx.block.timestamp.toNat) :
      Established p ctx w d 3

theorem Established.ne {w : World} {d cls : Nat} (h : Established p ctx w d cls) : cls ≠ 0 := by
  cases h <;> first | assumption | decide

theorem mapSlot_ev (e : Exp) (m : Nat) (σ : St) (hm : m < 2 ^ 256) : (mapSlot e m).ev ctx σ = at_ (e.ev ctx σ) m := by
  rw [mapSlot, ev_hash]; simp only [Args.ofList, Args.ev, ev_lit, Nat.mod_eq_of_lt hm]; rw [abi_take (by simp)]; rfl

/-! ## The proof check -/

/-- `checkRoot` goes on when the pinned verifier accepted the range as a proof of the circuit `vk` on `root`. -/
theorem checkRoot_wp {τ : St} {Q : St → Prop} {c : Cmd} {vk : Nat} {root : Exp} {off len ok : Fin 48} (hvk : vk < 2 ^ 256)
    (h : ∀ w', Accepted p ctx τ.w vk (root.ev ctx τ) (cdRange ctx (τ.v off) (τ.v len)) → wp ctx Z True c Q (St.set { τ with w := w' } ok 1)) :
    wp ctx Z True ((checkRoot p vk root off len ok).foldr .seq c) Q τ := by
  simp only [checkRoot, List.foldr]
  refine ⟨trivial, fun w' outs ho hr => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, outs = [x] := List.length_eq_one_iff.mp ho
  simp only [St.sets]
  refine wp_req (fun _ => trivial) fun h1 => ?_
  have h1 : x = 1 := by
    have := bit_ne.mp h1
    simpa [Exp.ev, v, St.set] using this
  subst h1
  obtain ⟨small, hr⟩ := hr
  simp only [Args.ofList, Args.ev] at hr
  rw [ev_lit, Nat.mod_eq_of_lt (Nat.lt_trans p.proofVerifier_lt (by decide)), ev_lit, Nat.mod_eq_of_lt hvk] at hr
  exact h w' ⟨by rw [cdRange_length]; exact small, w', by rw [cdRange_length]; exact hr⟩

/-! ## Openings -/

theorem allE_ev {σ : St} : ∀ {es : List Exp}, (allE es).ev ctx σ ≠ 0 → ∀ e ∈ es, e.ev ctx σ ≠ 0
  | [], _, _, h => by cases h
  | e :: es, h, x, hx => by
    rw [allE, ev_band] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · intro h0; rw [h0, Nat.zero_and] at h; exact h rfl
    · exact allE_ev (es := es) (fun h0 => by rw [h0, Nat.and_zero] at h; exact h rfl) x hx

theorem withdrawalConds_ev {τ : St} {b : Fin 48} {o : Nat} (h : ∀ e ∈ withdrawalConds b o, e.ev ctx τ ≠ 0) : (at' b o 0).ev ctx τ < 2 ^ 160 ∧
    (at' b o 1).ev ctx τ < 2 ^ 96 ∧ (at' b o 2).ev ctx τ < 2 ^ 96 ∧ (at' b o 3).ev ctx τ < 2 := by
  simp only [withdrawalConds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  exact ⟨bit_ne.mp h.1, bit_ne.mp h.2.1, bit_ne.mp h.2.2.1, bit_ne.mp h.2.2.2⟩

theorem openingConds_ev {τ : St} {b : Fin 48} {o : Nat} (h : ∀ e ∈ openingConds b o, e.ev ctx τ ≠ 0) : (openAt ctx τ b o).Ok := by
  obtain ⟨h1, h2, h3, h4⟩ := withdrawalConds_ev fun e he => h e (List.mem_append_left _ he)
  exact ⟨h1, h2, h3, h4, bit_ne.mp (h (lt (at' b o 4) 256) (List.mem_append_right _ List.mem_cons_self))⟩

/-- **`checkScreen` goes on only with a screened claim.** -/
theorem checkScreen_wp {τ : St} {Q : St → Prop} {c : Cmd} {d : Nat} (t1 : τ.v 1 = d)
    (h : ∀ τ' : St, τ'.v 1 = d → Screened p ctx τ.w d → wp ctx Z True c Q τ') :
    wp ctx Z True ((checkScreen p).foldr .seq c) Q τ := by
  unfold checkScreen
  rw [List.foldr_append]
  simp only [List.foldr]
  refine wp_req (fun _ => trivial) fun _ => wp_req (fun _ => trivial) fun hc => ?_
  have ok : (openAt ctx τ 2 0).Ok := openingConds_ev (allE_ev hc)
  refine wp_req (fun _ => trivial) fun r6 => wp_set fun k hk => wp_set fun off _ => wp_set fun len _ => ?_
  have hdig : d = ((openAt ctx τ 2 0).claim p.model p.policy).digest := by
    have q := bit_ne.mp r6
    rw [digestE_ev ok.verdict, ev_v, t1] at q; exact q
  have hk' : k = keccakNat (blockBytes (publicPairs p d (openAt ctx τ 2 0))) := by
    rw [hk]; exact blockHash_ev (screen_holds (by rw [ev_v, t1]) ok) (by simp [publicPairs, digestPairs, digestWords, screenPairs, withdrawalPairs])
  refine checkRoot_wp p.keys_lt.1 fun w' hr => h _ t1 ⟨openAt ctx τ 2 0, cdRange ctx off len, ok, hdig, ?_⟩
  rw [rootE_ev (e := v 25) (b := blockBytes (publicPairs p d (openAt ctx τ 2 0))) (by exact hk')] at hr
  exact hr

/-! ## The tree -/

theorem leafE_ev {e : Exp} {σ : St} : (leafE e).ev ctx σ = leaf (e.ev ctx σ) := by
  rw [leafE, ev_hash]; simp only [Args.ofList, Args.ev]; rw [abi_take (by simp)]; rfl

theorem nodeE_ev {a b : Exp} {σ : St} : (nodeE a b).ev ctx σ = node (a.ev ctx σ) (b.ev ctx σ) := by
  rw [nodeE, ev_hash]; simp only [Args.ofList, Args.ev]; rw [abi_take (by simp)]; rfl

theorem treeE_ev {l : Nat → Exp} {l' : Nat → Nat} {σ : St} {n : Nat} (h : ∀ k, k < n → (l k).ev ctx σ = l' k) : ∀ k i, i + 2 ^ k ≤ n →
    (treeE l k i).ev ctx σ = tree l' k i
  | 0, i, hi => h i (by simp at hi; omega)
  | k + 1, i, hi => by
    rw [Nat.pow_succ] at hi
    simp only [treeE, tree]
    rw [nodeE_ev, treeE_ev h k i (by omega), treeE_ev h k _ (by omega)]

theorem spareE_ev {e : Exp} {σ : St} : ∀ n, (spareE e n).ev ctx σ = spare (e.ev ctx σ) n
  | 0 => rfl
  | n + 1 => by simp only [spareE, spare]; rw [nodeE_ev, spareE_ev n]; rfl

/-! ## The front of every entry point -/

theorem block_append (c : Cmd) (r : List Cmd) : ∀ l : List Cmd, Cmd.block (l ++ c :: r) = l.foldr .seq (Cmd.block (c :: r))
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    show Cmd.seq a (Cmd.block ((b :: l) ++ c :: r)) = _
    rw [block_append c r (b :: l)]; rfl

/-- The digest a call is about. -/
def asked (ctx : CallContext) : Nat := Bytes.toNat (cdRange ctx 4 32)

theorem asked_lt : asked ctx < 2 ^ 256 := by
  have := Bytes.toNat_lt (cdRange ctx 4 32); rw [cdRange_length] at this; simpa [asked] using this

theorem front_wp {σ : St} {Q : St → Prop} {c : Cmd} {min : Nat}
    (h : ∀ τ : St, τ.w = σ.w → τ.v 1 = asked ctx → wp ctx Z True c Q τ) :
    wp ctx Z True ((digestAndBytes min).foldr .seq c) Q σ := by
  simp only [digestAndBytes, List.cons_append, List.nil_append, List.foldr]
  refine wp_req (fun _ => trivial) fun _ => wp_req (fun _ => trivial) fun _ => wp_set fun d hd => ?_
  have hd : d = asked ctx := by rw [hd]; rfl
  refine bytesArg_wp (o := 36) (i := 2) (j := 3) (by decide) trivial fun o n _ _ _ => h _ rfl ?_
  exact hd

/-! ## The class of a digest -/

theorem climb_wp {w : World} {d : Nat} {Q : St → Prop} {c : Cmd} : ∀ (ks : List Nat) (n : Nat) (τ : St), τ.w = w → τ.v 1 = d → Under d n (τ.v 5) →
    (∀ τ' : St, τ'.w = w → τ'.v 1 = d → Under d (n + ks.length) (τ'.v 5) → wp ctx Z True c Q τ') → wp ctx Z True ((ks.flatMap climb).foldr .seq c) Q τ
  | [], _, τ, h1, h2, h3, h => h τ h1 h2 h3
  | k :: ks, n, τ, h1, h2, h3, h => by
    have h : ∀ τ' : St, τ'.w = w → τ'.v 1 = d → Under d (n + 1 + ks.length) (τ'.v 5) → wp ctx Z True c Q τ' := fun τ' a b u => h τ' a b (by
      rw [List.length_cons, show n + (ks.length + 1) = n + 1 + ks.length by omega]; exact u)
    simp only [List.flatMap_cons, climb, List.cons_append, List.nil_append, List.foldr]
    refine wp_set fun s hs => ?_
    have hs : s < 2 ^ 256 := by
      rw [hs, ev_cd]
      have := Bytes.toNat_lt (cdRange ctx ((v 2 + .lit (64 + 32 * k)).ev ctx τ) 32); rw [cdRange_length] at this; simpa using this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · refine climb_wp ks (n + 1) _ h1 h2 ?_ h
      exact (Under.right s hs h3 : Under d (n + 1) (node s (τ.v 5)))
    · refine climb_wp ks (n + 1) _ h1 h2 ?_ h
      exact (Under.left s hs h3 : Under d (n + 1) (node (τ.v 5) s))

theorem class_wp {τ : St} {Q : St → Prop} {c : Cmd} {d : Nat} (t1 : τ.v 1 = d)
    (h : ∀ (τ' : St) (cls : Nat), τ'.v 4 = cls → (cls ≠ 0 → Established p ctx τ.w d cls) → wp ctx Z True c Q τ') :
    wp ctx Z True ((classCmds p).foldr .seq c) Q τ := by
  simp only [classCmds, List.foldr]
  refine ⟨fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ?_⟩
  · -- a batch
    show wp ctx Z True (Cmd.block _) _ _
    rw [show ∀ l : List Cmd, l ++ [Cmd.ite (eq (v 5) (.cd (v 2))) (.set 4 (.sload (mapSlot (v 5) 2))) (.set 4 0)] =
      l ++ Cmd.ite (eq (v 5) (.cd (v 2))) (.set 4 (.sload (mapSlot (v 5) 2))) (.set 4 0) :: [] from fun _ => rfl, block_append,
      List.foldr_append]
    simp only [List.foldr]
    refine wp_set fun l hl => wp_set fun i _ => ?_
    refine climb_wp (w := τ.w) (d := d) _ 0 _ rfl t1 ?_ fun τ' h1 _ h5 => ?_
    · have : l = leaf d := by
        rw [hl, ev_hash]; simp only [Args.ofList, Args.ev, ev_v, t1]; rw [abi_take (by simp)]; rfl
      show Under d 0 l
      rw [this]; exact .leaf
    · refine ⟨fun _ => ?_, fun _ => h _ 0 rfl fun q => absurd rfl q⟩
      refine h _ _ rfl fun h0 => ?_
      have e : (Exp.sload (mapSlot (v 5) 2)).ev ctx τ' = slot ctx τ.w (at_ (τ'.v 5) 2) := by
        rw [ev_sload, mapSlot_ev _ _ _ (by omega), h1]; rfl
      exact .batch _ (τ'.v 5) h5 e.symm h0
  · -- a proof
    show wp ctx Z True (Cmd.block _) _ _
    rw [show checkScreen p ++ [Cmd.set 4 1] = checkScreen p ++ Cmd.set 4 1 :: [] from rfl, block_append]
    exact checkScreen_wp t1 fun τ' _ hr => h _ 1 rfl fun _ => .proof hr
  · simp only [Cmd.block]
    refine wp_set fun x hx => ⟨fun hn => ?_, fun hn => ?_⟩
    · refine h _ x rfl fun h0 => .settled x ?_ h0
      rw [hx, ev_sload, mapSlot_ev _ _ _ (by omega), ev_v, t1]
    · have hx0 : x = 0 := hn
      refine wp_set fun a ha => ⟨fun hc => ?_, fun _ => ?_⟩
      · refine h _ 3 rfl fun _ => ?_
        have ha' : a = slot ctx τ.w (at_ d 3) := by
          rw [ha, ev_sload, mapSlot_ev _ _ _ (by omega)]
          show slot ctx τ.w (at_ (τ.v 1) 3) = _; rw [t1]
        evs at hc
        exact .bond (by rw [← ha']; exact hc.1) (by rw [← ha']; exact hc.2)
      · exact h _ x rfl fun q => absurd hx0 q

/-! ## What an answer rests on -/

theorem verifyC_wp {σ : St} {Q : St → Prop} (hZ : ∀ (cls : Nat) (w' : World), (cls ≠ 0 → Established p ctx σ.w (asked ctx) cls) →
    Z [if cls = 0 then 0 else 1, cls] w') : wp ctx Z True (verifyC p) Q σ := by
  unfold verifyC
  rw [List.append_assoc, show classCmds p ++ [Cmd.ret (.ofList [.isz (.isz (v 4)), v 4])] =
    (.ite _ _ _) :: [Cmd.ret (.ofList [.isz (.isz (v 4)), v 4])] from rfl, block_append]
  refine front_wp fun τ hw t1 => ?_
  refine class_wp (p := p) (c := .ret (.ofList [.isz (.isz (v 4)), v 4])) t1 fun τ' cls h4 he => ?_
  rw [hw] at he
  have := hZ cls τ'.w he
  show Z [(Exp.isz (.isz (v 4))).ev ctx τ', τ'.v 4] τ'.w
  rw [ev_isz, ev_isz, ev_v, h4]
  by_cases q : cls = 0
  · simpa [q] using this
  · simpa [q] using this

theorem slot_after {w : World} {k x : Nat} (hx : x < 2 ^ 256) : slot ctx (write ctx w k x) k = x := by
  rw [slot_write, ite_eq_left rfl, Nat.mod_eq_of_lt hx]

theorem at_lt (k m : Nat) : at_ k m < 2 ^ 256 := keccak_lt _

theorem settleProof_wp {σ : St} {Q : St → Prop} (hZ : ∀ w', Screened p ctx σ.w (asked ctx) →
      slot ctx w' (at_ (asked ctx) 1) = 1 → Z [] w') : wp ctx Z True (settleProofC p) Q σ := by
  unfold settleProofC
  rw [block_append, List.foldr_append]
  refine front_wp fun τ hw t1 => ?_
  refine checkScreen_wp (c := .block [.sstore (mapSlot (v 1) 1) 1, .log (.ofList [.lit Ev.ClaimSettled, v 1, 1, v 1]) .nil, .stop])
    t1 fun τ' t1' hr => ?_
  refine wp_sstore fun k x hk hx => ?_
  rw [hw] at hr
  refine hZ _ hr ?_
  rw [mapSlot_ev _ _ _ (by omega)] at hk
  have hk : k = at_ (asked ctx) 1 := by rw [hk, ← t1']; rfl
  have hx : x = 1 := hx
  show slot ctx (write ctx τ'.w k x) _ = 1
  rw [hk, hx]; exact slot_after (by decide)

theorem settleBatch_wp {σ : St} {Q : St → Prop} (hZ : ∀ w', BatchScreened p ctx σ.w (asked ctx) →
      slot ctx w' (at_ (asked ctx) 2) = 2 → Z [] w') : wp ctx Z True (settleBatchC p) Q σ := by
  unfold settleBatchC
  rw [block_append, List.foldr_append, List.foldr_append]
  refine front_wp fun τ hw t1 => ?_
  simp only [List.foldr]
  refine wp_req (fun _ => trivial) fun _ => wp_req (fun _ => trivial) fun hc => ?_
  have ok : ∀ k, k < 2 ^ batchLog → (openAt ctx τ 2 (192 * k)).Ok := fun k hk =>
    openingConds_ev fun e he => allE_ev hc e (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, he⟩)
  refine wp_req (fun _ => trivial) fun r => wp_set fun k hk => wp_set fun off _ => wp_set fun len _ => ?_
  have r : asked ctx = batchRoot (fun k => ((openAt ctx τ 2 (192 * k)).claim p.model p.policy).digest) := by
    have r := bit_ne.mp r
    rw [spareE_ev, treeE_ev (n := 2 ^ batchLog) (l' := fun k => leaf ((openAt ctx τ 2 (192 * k)).claim p.model p.policy).digest)
      (fun k hk => by rw [leafE_ev, digestE_ev (ok k hk).verdict]) batchLog 0 (by omega), ev_v, t1] at r
    exact r
  have hk' : k = keccakNat (blockBytes (batchPairs p fun k => openAt ctx τ 2 (192 * k))) := by
    rw [hk]; exact blockHash_ev (batch_holds ok) (by simp [batchPairs, screenPairs, withdrawalPairs, batchLog, List.length_flatMap]; decide)
  refine checkRoot_wp (c := .block [.sstore (mapSlot (v 1) 2) 2, .log (.ofList [.lit Ev.ClaimSettled, 0, 2, v 1]) .nil, .stop]) p.keys_lt.2.1 fun w' hr => ?_
  refine wp_sstore fun a x ha hx => ?_
  rw [rootE_ev (e := v 25) (b := blockBytes (batchPairs p fun k => openAt ctx τ 2 (192 * k))) (by exact hk')] at hr
  change Accepted p ctx τ.w _ _ (cdRange ctx off len) at hr
  rw [hw] at hr
  refine hZ _ ⟨_, cdRange ctx off len, ok, r, hr⟩ ?_
  rw [mapSlot_ev _ _ _ (by omega)] at ha
  have ha : a = at_ (asked ctx) 2 := by rw [ha, ← t1]; rfl
  have hx : x = 2 := hx
  show slot ctx (write ctx w' a x) _ = 2
  rw [ha, hx]; exact slot_after (by decide)

/-! ## The bytes -/

/-- The verifier's bytes run in a fresh frame. -/
structure Runs (p : Params) (ctx : CallContext) (s : Frame.State) : Prop where
  code : (verifier p).prog.compile = .ok ctx.code
  stack : s.machine.stack = []
  memory : ∀ k, mb s.machine.memory k = 0

set_option maxRecDepth 8000 in
theorem verifier_ok (p : Params) : (verifier p).ok = true := rfl

/-- The selector of a call. -/
def selector (ctx : CallContext) : Nat := Bytes.toNat (cdRange ctx 0 32) / 2 ^ 224

theorem run_at {s : Frame.State} (r : Runs p ctx s) {c : Cmd} (hc : (routes p).lookup (selector ctx) = some c)
    (h : ∀ τ : St, τ.w = s.world → wp ctx Z True c (fun σ => Z [] σ.w) τ) : Good Z True (Frame.run ⟨0, ctx, s⟩) := by
  refine Cmd.run_sound (c := verifier p) (verifier_ok p) r.code rfl r.stack r.memory ?_
  refine Gate.wp_dispatch_at (n := selector ctx) (σ := St.set _ 0 _) ?_ _ c (fun x hx => ?_) hc (h _ rfl)
  · show (shr (.cd 0) 224).ev ctx _ = _
    evs; rfl
  · simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

/-- **An answer has grounds.** A finishing `verifyInference(d, evidence)` returned `(true, cls)` with `cls ≠ 0`
established for `d` (`Established`), or `(false, Unverified)`. It never returned `(true, Unverified)`. -/
theorem verify_established {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (hs : selector ctx = Sel.verifyInference)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    o = abi [0, 0] ∨ ∃ cls, o = abi [1, cls] ∧ cls ≠ 0 ∧ Established p ctx s.world (asked ctx) cls := by
  have g := run_at (Z := fun l _ => l = [0, 0] ∨ ∃ cls, l = [1, cls] ∧ cls ≠ 0 ∧ Established p ctx s.world (asked ctx) cls) r
    (by rw [hs]; rfl) fun τ hτ => verifyC_wp (p := p) fun cls w' he => by
      by_cases q : cls = 0
      · exact .inl (by simp [q])
      · exact .inr ⟨cls, by simp [q], q, hτ ▸ he q⟩
  rw [h] at g
  obtain ⟨l, ho, -, hz⟩ := g
  rcases hz with rfl | ⟨cls, rfl, h1, h2⟩
  · exact .inl ho
  · exact .inr ⟨cls, ho, h1, h2⟩

/-- `settleProof(d, evidence)` stores class 1 for `d` only for a screened claim (`Screened`). -/
theorem settled_by_proof {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (hs : selector ctx = Sel.settleProof)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : slot ctx t.world (at_ (asked ctx) 1) = 1 ∧ Screened p ctx s.world (asked ctx) := by
  have g := run_at (Z := fun _ w' => slot ctx w' (at_ (asked ctx) 1) = 1 ∧ Screened p ctx s.world (asked ctx)) r (by rw [hs]; rfl)
    fun τ hτ => settleProof_wp (p := p) fun w' h1 h2 => ⟨h2, hτ ▸ h1⟩
  rw [h] at g
  obtain ⟨l, -, -, hz⟩ := g; exact hz

/-- `settleBatch(root, evidence)` stores class 2 for `root` only for a screened batch (`BatchScreened`). -/
theorem batch_by_proof {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (hs : selector ctx = Sel.settleBatch)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : slot ctx t.world (at_ (asked ctx) 2) = 2 ∧ BatchScreened p ctx s.world (asked ctx) := by
  have g := run_at (Z := fun _ w' => slot ctx w' (at_ (asked ctx) 2) = 2 ∧ BatchScreened p ctx s.world (asked ctx)) r (by rw [hs]; rfl)
    fun τ hτ => settleBatch_wp (p := p) fun w' h1 h2 => ⟨h2, hτ ▸ h1⟩
  rw [h] at g
  obtain ⟨l, -, -, hz⟩ := g; exact hz

/-! ## A bare opening -/

/-- A proof that opens a polynomial: its coefficients, the point and the claimed value there. The first two
coefficients are where the public words of an input and an output go. -/
structure BareProof where
  coeffs : List Nat
  point : Nat
  value : Nat

/-- The opening is consistent: the polynomial has the claimed value at the point. -/
def BareProof.consistent (π : BareProof) : Bool := π.coeffs.foldr (fun c acc => c + π.point * acc) 0 == π.value

/-- The claim `(input, output)` is only handed over; the check is of the opening alone. -/
def bareAccepts (_claim : Nat × Nat) (π : BareProof) : Bool := π.consistent

/-- The same check, and the polynomial's first coefficients are the claim. -/
def boundAccepts (claim : Nat × Nat) (π : BareProof) : Bool := π.consistent && π.coeffs.take 2 == [claim.1, claim.2]

/-- **A bare opening proves nothing about a claim.** One proof, with a consistent opening, is accepted for two claims that
give the same input different outputs. With the claim's words among the opened ones that proof is accepted for the first
only, and no proof at all is accepted for two different claims. As the pinned `proofVerifier` the bare check would make the
answer `(true, ValidityProof)` free. -/
#tooth tooth_bare_opening_proves_nothing :
    (∃ (π : BareProof) (input out₁ out₂ : Nat), out₁ ≠ out₂ ∧
      bareAccepts (input, out₁) π = true ∧ bareAccepts (input, out₂) π = true ∧
      boundAccepts (input, out₁) π = true ∧ boundAccepts (input, out₂) π = false) ∧
    ∀ (π : BareProof) (c₁ c₂ : Nat × Nat), boundAccepts c₁ π = true → boundAccepts c₂ π = true → c₁ = c₂ := by
  refine ⟨⟨⟨[7, 1, 3], 2, 21⟩, 7, 1, 2, by decide, by decide, by decide, by decide, by decide⟩, fun π c₁ c₂ h₁ h₂ => ?_⟩
  simp only [boundAccepts, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
  have h := h₁.2.symm.trans h₂.2
  simp only [List.cons.injEq, and_true] at h
  exact Prod.ext h.1 h.2

#assert_std_axioms verify_established settled_by_proof batch_by_proof tooth_bare_opening_proves_nothing

end Dreggference.Evm.Erc8551.Verifier

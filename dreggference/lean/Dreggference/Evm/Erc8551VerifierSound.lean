-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551Screen
import Dreggference.Evm.Erc8551GateMain

/-!
# What the verifier's answers rest on

Of the compiled bytes of `verifier p`:

* `verify_established`: an answer `(true, cls)` of `verifyInference` for the digest `d` has one of four grounds
  (`Established`), and `cls` is never `Unverified`;
* `settled_by_proof`, `batch_by_proof`: what `settleProof` and `settleBatch` store, they stored after the pinned
  proof verifier accepted a proof of the pinned circuit: for a claim, on the public words of an opening of that digest
  (`Screened`);
* `refuted_by_step`: a finishing `refuteStep` was in the window, named a layer of the trace the assertion had
  committed to, gave a next commitment other than the asserted one, and carried a proof of the step circuit
  bound to the caller; it then paid a tenth of the bond to the caller and the rest to `burnAddress`.
-/

namespace Dreggference.Evm.Erc8551.Verifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate PanZk.Zkvm PanZk.Zkvm.InferenceGate
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop} {p : Params}

/-! ## Words -/

/-- The digest of a proof's public words when they hold `d`: `keccak (01 00 ‖ keccak (04 00 ‖ 00 00 ‖ d[0..8] ‖ 01 00
‖ d[8..16] ‖ 02 00 ‖ d[16..24] ‖ 03 00 ‖ d[24..32]))`. -/
def statementOf (d : Nat) : Nat :=
  let inner := keccakNat ((abi [0x0400 * 2 ^ 240 + d / 2 ^ 192 * 2 ^ 160 + 0x0100 * 2 ^ 144 + d / 2 ^ 128 % 2 ^ 64 * 2 ^ 80 + 0x0200 * 2 ^ 64 + d / 2 ^ 64 % 2 ^ 64,
    0x0300 * 2 ^ 240 + d % 2 ^ 64 * 2 ^ 176]).take 42)
  keccakNat ((abi [0x0100 * 2 ^ 240 + inner / 2 ^ 16, inner * 2 ^ 240 % 2 ^ 256]).take 34)

-- The encoding of `KeccakSlabFront`: one block of four `(u16 word, u64 value)` pairs.
#guard
  let d := 0x17a7b7af8c89505f5ab74c6233a7fc4d862ac9df4fa5e6986bb7d7caf56b6852
  let b := P3WideTimes.word d
  let block := [4, 0, 0, 0] ++ b.take 8 ++ [1, 0] ++ (b.drop 8).take 8 ++ [2, 0] ++ (b.drop 16).take 8 ++ [3, 0] ++ b.drop 24
  block.length == 42 && statementOf d == keccakNat ([1, 0] ++ (Bytes.keccak block).toBytes)

/-- A slot of map `m`. -/
def at_ (k m : Nat) : Nat := keccakNat (abi [k, m])

/-- `node s h` and `node h s` are the parents of `h`; `leaf d` is the leaf of the digest `d`. -/
def leaf (d : Nat) : Nat := keccakNat (abi [leafTag, d])
def node (a b : Nat) : Nat := keccakNat (abi [nodeTag, a, b])

/-- `h` is a hash above the leaf of `d`. -/
inductive Under (d : Nat) : Nat → Prop where
  | leaf : Under d (leaf d)
  | left {h : Nat} (s : Nat) : Under d h → Under d (node h s)
  | right {h : Nat} (s : Nat) : Under d h → Under d (node s h)

/-- **A screened claim**: an opening of the digest `d`, as a claim of the pinned model and policy about a withdrawal, and
an accepted proof of the screen circuit whose public words are `d`, that withdrawal and that verdict. -/
def Screened (p : Params) (ctx : CallContext) (w : World) (d : Nat) : Prop :=
  ∃ (o : Opening) (envelope : Bytes) (w' : World), o.Ok ∧ d = (o.claim p.model p.policy).digest ∧
    Ran ctx true w w' p.proofVerifier 0 (callInput Sel.verifyReceipt
      [p.claimVk, rootOf (blockBytes (publicPairs p.verdictWord d o)), 96, envelope.length] envelope) [1]

/-- **The grounds of an answer** for the digest `d` in the world `w`. -/
inductive Established (p : Params) (ctx : CallContext) (w : World) (d : Nat) : Nat → Prop where
  /-- The evidence opens `d` and the pinned verifier accepted its proof, in this call. -/
  | proof (h : Screened p ctx w d) : Established p ctx w d 1
  /-- `d` was settled before. -/
  | settled (cls : Nat) (h : slot ctx w (at_ d 1) = cls) (h0 : cls ≠ 0) : Established p ctx w d cls
  /-- `d` is a leaf under a settled batch root. -/
  | batch (cls root : Nat) (under : Under d root) (h : slot ctx w (at_ root 2) = cls) (h0 : cls ≠ 0) : Established p ctx w d cls
  /-- An assertion of `d` stands and its window is over. -/
  | bond (h : slot ctx w (at_ d 3) / 2 ^ 224 = 1) (over : slot ctx w (at_ d 3) / 2 ^ 160 % 2 ^ 64 ≤ ctx.block.timestamp.toNat) :
      Established p ctx w d 3

theorem Established.ne {w : World} {d cls : Nat} (h : Established p ctx w d cls) : cls ≠ 0 := by
  cases h <;> first | assumption | decide

theorem ev_low64 (a : Exp) (σ : St) : (band a (.lit (2 ^ 64 - 1))).ev ctx σ = a.ev ctx σ % 2 ^ 64 := by
  rw [ev_band, ev_lit, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

theorem statement_ev {σ : St} {i : Fin 48} {d : Nat} (h : σ.v i = d) (hd : d < 2 ^ 256) : (statement (v i)).ev ctx σ = statementOf d := by
  have hi : ∀ a : Args, (Exp.hash 42 a).ev ctx σ = keccakNat ((abi (a.ev ctx σ)).take 42) := fun _ => rfl
  simp only [statement]
  rw [ev_hash]
  simp only [Args.ofList, Args.ev]
  rw [ev_add, ev_lit, ev_shr _ _ (by omega), ev_shl _ _ (by omega), hi]
  simp only [Args.ev]
  have e1 : ((Exp.lit (0x0400 * 2 ^ 240) + shl (shr (v i) 192) 160 + .lit (0x0100 * 2 ^ 144) + shl (band (shr (v i) 128) (.lit (2 ^ 64 - 1))) 80 +
      .lit (0x0200 * 2 ^ 64) + band (shr (v i) 64) (.lit (2 ^ 64 - 1))).ev ctx σ) = 0x0400 * 2 ^ 240 + d / 2 ^ 192 * 2 ^ 160 + 0x0100 * 2 ^ 144 +
        d / 2 ^ 128 % 2 ^ 64 * 2 ^ 80 + 0x0200 * 2 ^ 64 + d / 2 ^ 64 % 2 ^ 64 := by
    simp (disch := omega) only [ev_add, ev_lit, ev_shl, ev_shr, ev_low64, ev_v, h]; omega
  have e2 : ((Exp.lit (0x0300 * 2 ^ 240) + shl (band (v i) (.lit (2 ^ 64 - 1))) 176).ev ctx σ) = 0x0300 * 2 ^ 240 + d % 2 ^ 64 * 2 ^ 176 := by
    simp (disch := omega) only [ev_add, ev_lit, ev_shl, ev_low64, ev_v, h]; omega
  rw [e1, e2]
  unfold statementOf
  have b := keccak_lt ((abi [0x0400 * 2 ^ 240 + d / 2 ^ 192 * 2 ^ 160 + 0x0100 * 2 ^ 144 + d / 2 ^ 128 % 2 ^ 64 * 2 ^ 80 + 0x0200 * 2 ^ 64 + d / 2 ^ 64 % 2 ^ 64,
    0x0300 * 2 ^ 240 + d % 2 ^ 64 * 2 ^ 176]).take 42)
  simp only
  generalize keccakNat ((abi [0x0400 * 2 ^ 240 + d / 2 ^ 192 * 2 ^ 160 + 0x0100 * 2 ^ 144 + d / 2 ^ 128 % 2 ^ 64 * 2 ^ 80 + 0x0200 * 2 ^ 64 + d / 2 ^ 64 % 2 ^ 64,
    0x0300 * 2 ^ 240 + d % 2 ^ 64 * 2 ^ 176]).take 42) = k at b ⊢
  rw [show (0x0100 * 2 ^ 240 % 2 ^ 256 + k / 2 ^ 16) % 2 ^ 256 = 0x0100 * 2 ^ 240 + k / 2 ^ 16 by omega]

theorem mapSlot_ev (e : Exp) (m : Nat) (σ : St) (hm : m < 2 ^ 256) : (mapSlot e m).ev ctx σ = at_ (e.ev ctx σ) m := by
  rw [mapSlot, ev_hash]; simp only [Args.ofList, Args.ev, ev_lit, Nat.mod_eq_of_lt hm]; rw [abi_take (by simp)]; rfl

/-! ## The proof check -/

/-- `checkRoot` goes on when the pinned verifier accepted the range as a proof of the circuit `vk` on `root`. -/
theorem checkRoot_wp {τ : St} {Q : St → Prop} {c : Cmd} {vk : Nat} {root : Exp} {off len ok : Fin 48} (hvk : vk < 2 ^ 256)
    (h : ∀ w', Ran ctx true τ.w w' p.proofVerifier 0 (callInput Sel.verifyReceipt [vk, root.ev ctx τ, 96, τ.v len]
      (cdRange ctx (τ.v off) (τ.v len))) [1] → wp ctx Z True c Q (St.set { τ with w := w' } ok 1)) :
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
  obtain ⟨-, hr⟩ := hr
  simp only [Args.ofList, Args.ev] at hr
  rw [ev_lit, Nat.mod_eq_of_lt (Nat.lt_trans p.proofVerifier_lt (by decide)), ev_lit, Nat.mod_eq_of_lt hvk] at hr
  exact h w' hr

/-- `checkProof` goes on when the pinned verifier accepted the range as a proof of the circuit `vk` on `d`. -/
theorem checkProof_wp {τ : St} {Q : St → Prop} {c : Cmd} {vk d : Nat} {i off len ok : Fin 48} (hvk : vk < 2 ^ 256) (hd : d < 2 ^ 256)
    (ti : τ.v i = d)
    (h : ∀ w', Ran ctx true τ.w w' p.proofVerifier 0 (callInput Sel.verifyReceipt [vk, statementOf d, 96, τ.v len]
      (cdRange ctx (τ.v off) (τ.v len))) [1] → wp ctx Z True c Q (St.set { τ with w := w' } ok 1)) :
    wp ctx Z True ((checkProof p vk (v i) off len ok).foldr .seq c) Q τ :=
  checkRoot_wp hvk fun w' hr => h w' (by rwa [statement_ev ti hd] at hr)

theorem one_byte {n : Nat} (h : n < 256) : (abi [n * 2 ^ 248 % 2 ^ 256]).take 1 = [UInt8.ofNat n] := by
  have t : Bytes.toNat ([UInt8.ofNat n] ++ List.replicate 31 0) = n * 2 ^ 248 % 2 ^ 256 := by
    rw [Dreggference.Evm.P3OrdinaryRun.toNat_append, show Bytes.toNat (List.replicate 31 0) = 0 by decide]
    simp only [Bytes.toNat, Bytes.toNat.go, UInt8.toNat_ofNat', List.length_replicate]; omega
  rw [← t]
  simp only [abi, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [word_toNat (by simp)]; rfl

/-- **`checkScreen` goes on only with a screened claim.** -/
theorem checkScreen_wp {τ : St} {Q : St → Prop} {c : Cmd} {d : Nat} (hd : d < 2 ^ 256) (t1 : τ.v 1 = d)
    (h : ∀ τ' : St, τ'.v 1 = d → Screened p ctx τ.w d → wp ctx Z True c Q τ') :
    wp ctx Z True ((checkScreen p).foldr .seq c) Q τ := by
  unfold checkScreen
  rw [List.foldr_append]
  simp only [List.foldr]
  refine wp_req (fun _ => trivial) fun _ => wp_set fun a _ => wp_set fun b _ => wp_set fun e _ => wp_set fun n _ => wp_set fun vd _ => ?_
  refine wp_req (fun _ => trivial) fun r1 => wp_req (fun _ => trivial) fun r2 => wp_req (fun _ => trivial) fun r3 =>
    wp_req (fun _ => trivial) fun r4 => wp_req (fun _ => trivial) fun r5 => wp_req (fun _ => trivial) fun r6 => ?_
  hold r1; hold r2; hold r3; hold r4; hold r5
  refine wp_set fun k hk => wp_set fun off _ => wp_set fun len _ => ?_
  let o : Opening := ⟨a, b, e, n, vd, Bytes.toNat (cdRange ctx ((v 2 + 160 : Exp).ev ctx τ) 32)⟩
  have ok : o.Ok := ⟨r1, r2, r3, r4, r5⟩
  have hdig : d = (o.claim p.model p.policy).digest := by
    have q := bit_ne.mp r6
    rw [ev_hash] at q
    simp only [Args.ofList, Args.ev] at q
    rw [abi_take (by simp), ev_hash, ev_hash] at q
    simp only [Args.ev] at q
    rw [abi_take (by simp), ev_shl _ _ (by omega)] at q
    simp only [ev_v, St.set_v, Fin.isValue, Fin.reduceEq, ite_true, ite_false, ev_lit] at q
    rw [t1, one_byte r5, Nat.mod_eq_of_lt p.keys_lt.2.2.2.1, Nat.mod_eq_of_lt p.keys_lt.2.2.2.2] at q
    exact q
  have hk' : k = keccakNat (blockBytes (publicPairs p.verdictWord d o)) := by
    rw [hk, ev_hash]
    exact congrArg keccakNat (screenWords_bytes p.verdictWord_lt ok (by simpa [Exp.ev, v] using t1) hd rfl rfl rfl rfl rfl)
  refine checkRoot_wp p.keys_lt.1 fun w' hr => h _ t1 ⟨o, cdRange ctx off len, w', ok, hdig, ?_⟩
  rw [rootE_ev (e := v 25) (b := blockBytes (publicPairs p.verdictWord d o)) (by exact hk')] at hr
  rw [cdRange_length]
  exact hr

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

theorem climb_wp {w : World} {d : Nat} {Q : St → Prop} {c : Cmd} : ∀ (ks : List Nat) (τ : St), τ.w = w → τ.v 1 = d → Under d (τ.v 5) →
    (∀ τ' : St, τ'.w = w → τ'.v 1 = d → Under d (τ'.v 5) → wp ctx Z True c Q τ') → wp ctx Z True ((ks.flatMap climb).foldr .seq c) Q τ
  | [], τ, h1, h2, h3, h => h τ h1 h2 h3
  | k :: ks, τ, h1, h2, h3, h => by
    simp only [List.flatMap_cons, climb, List.cons_append, List.nil_append, List.foldr]
    refine wp_set fun s _ => ⟨fun _ => ?_, fun _ => ?_⟩
    · refine climb_wp ks _ h1 h2 ?_ h
      exact (Under.right s h3 : Under d (node s (τ.v 5)))
    · refine climb_wp ks _ h1 h2 ?_ h
      exact (Under.left s h3 : Under d (node (τ.v 5) s))

theorem class_wp {τ : St} {Q : St → Prop} {c : Cmd} {d : Nat} (t1 : τ.v 1 = d) (hd : d < 2 ^ 256)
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
    refine climb_wp (w := τ.w) (d := d) _ _ rfl t1 ?_ fun τ' h1 _ h5 => ?_
    · have : l = leaf d := by
        rw [hl, ev_hash]; simp only [Args.ofList, Args.ev, ev_v, t1]; rw [abi_take (by simp)]; rfl
      show Under d l
      rw [this]; exact .leaf
    · refine ⟨fun _ => ?_, fun _ => h _ 0 rfl fun q => absurd rfl q⟩
      refine h _ _ rfl fun h0 => ?_
      have e : (Exp.sload (mapSlot (v 5) 2)).ev ctx τ' = slot ctx τ.w (at_ (τ'.v 5) 2) := by
        rw [ev_sload, mapSlot_ev _ _ _ (by omega), h1]; rfl
      exact .batch _ (τ'.v 5) h5 e.symm h0
  · -- a proof
    show wp ctx Z True (Cmd.block _) _ _
    rw [show checkScreen p ++ [Cmd.set 4 1] = checkScreen p ++ Cmd.set 4 1 :: [] from rfl, block_append]
    exact checkScreen_wp hd t1 fun τ' _ hr => h _ 1 rfl fun _ => .proof hr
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
  refine class_wp (p := p) (c := .ret (.ofList [.isz (.isz (v 4)), v 4])) t1 asked_lt fun τ' cls h4 he => ?_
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
    asked_lt t1 fun τ' t1' hr => ?_
  refine wp_sstore fun k x hk hx => ?_
  rw [hw] at hr
  refine hZ _ hr ?_
  rw [mapSlot_ev _ _ _ (by omega)] at hk
  have hk : k = at_ (asked ctx) 1 := by rw [hk, ← t1']; rfl
  have hx : x = 1 := hx
  show slot ctx (write ctx τ'.w k x) _ = 1
  rw [hk, hx]; exact slot_after (by decide)

theorem settleBatch_wp {σ : St} {Q : St → Prop} (hZ : ∀ evidence w1 w', Ran ctx true σ.w w1 p.proofVerifier 0
      (callInput Sel.verifyReceipt [p.batchVk, statementOf (keccakNat (abi [batchTag, asked ctx])), 96, evidence.length] evidence) [1] →
      slot ctx w' (at_ (asked ctx) 2) = 2 → Z [] w') : wp ctx Z True (settleBatchC p) Q σ := by
  unfold settleBatchC
  rw [List.append_assoc, List.append_assoc, show ∀ r : List Cmd, [Cmd.set 10 (.hash 64 (.ofList [.lit batchTag, v 1]))] ++ r = _ :: r from fun _ => rfl,
    block_append]
  refine front_wp fun τ hw t1 => ?_
  refine wp_set (d := .seq _ _) fun t ht => ?_
  have ht : t = keccakNat (abi [batchTag, asked ctx]) := by
    rw [ht, ev_hash]; simp only [Args.ofList, Args.ev, ev_v, t1]; rw [abi_take (by simp)]; rfl
  refine checkProof_wp (c := .block [.sstore (mapSlot (v 1) 2) 2, .log (.ofList [.lit Ev.ClaimSettled, 0, 2, v 1]) .nil, .stop])
    (i := 10) (off := 2) (len := 3) (ok := 8) p.keys_lt.2.1 (ht ▸ keccak_lt _) ht fun w' hr => ?_
  refine wp_sstore fun k x hk hx => ?_
  change Ran ctx true τ.w w' _ 0 (callInput _ [_, _, _, τ.v 3] (cdRange ctx (τ.v 2) (τ.v 3))) [1] at hr
  rw [hw] at hr
  refine hZ (cdRange ctx (τ.v 2) (τ.v 3)) w' _ (by rw [cdRange_length]; exact hr) ?_
  rw [mapSlot_ev _ _ _ (by omega)] at hk
  have hk : k = at_ (asked ctx) 2 := by rw [hk, ← t1]; rfl
  have hx : x = 2 := hx
  show slot ctx (write ctx w' k x) _ = 2
  rw [hk, hx]; exact slot_after (by decide)

/-! ## Refuting -/

/-- The digest a step proof is about: the pinned model and policy, the layer, the commitment before, the true
one after, and who refutes. -/
def stepDigest (p : Params) (layer pre next caller : Nat) : Nat :=
  keccakNat (abi [stepTag, p.model, p.policy, layer, pre, next, caller])

/-- Commitment `i` of a trace. -/
def commitment (trace : Bytes) (i : Nat) : Nat := Bytes.toNat ((trace.drop (32 * (i + 1))).take 32)

/-- **What a finished refutation of the digest `d` was**, in the world `w` it began in. -/
structure Refuted (p : Params) (ctx : CallContext) (w w' : World) (d : Nat) : Prop where
  pending : slot ctx w (at_ d 3) / 2 ^ 224 = 1
  inWindow : ctx.block.timestamp.toNat < slot ctx w (at_ d 3) / 2 ^ 160 % 2 ^ 64
  /-- A layer, a next commitment, the trace the assertion committed to, and a step proof made for this caller. -/
  step : ∃ (layer next : Nat) (trace evidence : Bytes) (w0 : World), layer < p.layers ∧ trace.length = traceLen p ∧
    keccakNat trace = slot ctx w (at_ d 4) ∧ next ≠ commitment trace (layer + 1) ∧
    Ran ctx true w w0 p.proofVerifier 0 (callInput Sel.verifyReceipt [p.stepVk,
      statementOf (stepDigest p layer (commitment trace layer) next ctx.caller.toU256.toNat), 96, evidence.length] evidence) [1]
  /-- The bounty, then the rest of the bond, leave this contract. -/
  slash : ∃ w1 w2, slot ctx w1 (at_ d 3) / 2 ^ 224 = 2 ∧
    Ran ctx false w1 w2 p.token 0 (callInput Sel.transfer [ctx.caller.toU256.toNat, p.bond / 10] []) [1] ∧
    Ran ctx false w2 w' p.token 0 (callInput Sel.transfer [burnAddress, p.bond - p.bond / 10] []) [1]

theorem cdRange_part (o n i : Nat) (h : i + 32 ≤ n) : ((cdRange ctx o n).drop i).take 32 = cdRange ctx (o + i) 32 := by
  rw [show n = i + (32 + (n - i - 32)) by omega, cdRange_split, cdRange_split,
    List.drop_left' (cdRange_length o i), List.take_left' (cdRange_length _ 32)]

/-- After an accepted step proof. -/
theorem slash_wp {τ : St} {Q : St → Prop} {d : Nat} (t1 : τ.v 1 = d) (t9 : τ.v 9 / 2 ^ 224 = 1) (_t9 : τ.v 9 < 2 ^ 256)
    (hZ : ∀ w1 w2 w', slot ctx w1 (at_ d 3) / 2 ^ 224 = 2 →
      Ran ctx false w1 w2 p.token 0 (callInput Sel.transfer [ctx.caller.toU256.toNat, p.bond / 10] []) [1] →
      Ran ctx false w2 w' p.token 0 (callInput Sel.transfer [burnAddress, p.bond - p.bond / 10] []) [1] → Z [] w') :
    wp ctx Z True (Cmd.block [
      .sstore (mapSlot (v 1) 3) (v 9 + .lit (2 ^ 224)),
      .log (.ofList [.lit Ev.ClaimDisputed, v 1, .env .caller]) (.ofList [v 15]),
      .call false (.lit p.token) Sel.transfer (.ofList [.env .caller, .lit (p.bond / 10)]) none [8] Err.BondTransferFailed,
      .require (eq (v 8) 1) Err.BondTransferFailed,
      .call false (.lit p.token) Sel.transfer (.ofList [.lit burnAddress, .lit (p.bond - p.bond / 10)]) none [8] Err.BondTransferFailed,
      .require (eq (v 8) 1) Err.BondTransferFailed,
      .stop]) Q τ := by
  have hb := p.bond_lt
  have htk : p.token % 2 ^ 256 = p.token := Nat.mod_eq_of_lt (Nat.lt_trans p.token_lt (by decide))
  simp only [Cmd.block]
  refine wp_sstore fun k x hk hx => ⟨trivial, fun w2 outs ho hr => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, outs = [y] := List.length_eq_one_iff.mp ho
  refine wp_req (fun _ => trivial) fun h1 => ⟨trivial, fun w3 outs' ho' hr' => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, outs' = [z] := List.length_eq_one_iff.mp ho'
  refine wp_req (fun _ => trivial) fun h2 => ?_
  have y1 : y = 1 := by have := bit_ne.mp h1; simpa [Exp.ev, v, St.set, St.sets] using this
  have z1 : z = 1 := by have := bit_ne.mp h2; simpa [Exp.ev, v, St.set, St.sets] using this
  subst y1; subst z1
  simp only [Args.ofList, Args.ev] at hr hr'
  rw [ev_lit, htk, ev_env, ev_lit, Nat.mod_eq_of_lt (by omega)] at hr
  rw [ev_lit, htk, ev_lit, ev_lit, Nat.mod_eq_of_lt (show p.bond - p.bond / 10 < 2 ^ 256 by omega)] at hr'
  rw [mapSlot_ev _ _ _ (by omega), ev_v, t1] at hk
  rw [ev_add, ev_lit, ev_v] at hx
  refine hZ _ w2 w3 ?_ hr hr'
  show slot ctx (write ctx τ.w k x) (at_ d 3) / 2 ^ 224 = 2
  rw [hk, slot_after (by omega)]; omega

theorem refute_wp {σ : St} {Q : St → Prop} (hZ : ∀ w', Refuted p ctx σ.w w' (asked ctx) → Z [] w') : wp ctx Z True (refuteC p) Q σ := by
  have hly := p.layers_lt
  unfold refuteC
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_req (fun _ => trivial) fun _ => wp_req (fun _ => trivial) fun _ => wp_set fun d hd => wp_set fun ly hl =>
    wp_set fun nx hn => wp_set fun a ha => ?_
  have hd : d = asked ctx := by rw [hd]; rfl
  subst hd
  have ha : a = slot ctx σ.w (at_ (asked ctx) 3) := by rw [ha, ev_sload, mapSlot_ev _ _ _ (by omega)]; rfl
  have ha2 : a < 2 ^ 256 := by rw [ha]; exact slot_lt _ _ _
  refine wp_req (fun _ => trivial) fun r1 => wp_req (fun _ => trivial) fun r2 => wp_req (fun _ => trivial) fun r3 => ?_
  hold r1; hold r2; hold r3
  have hly' : p.layers % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = p.layers := Nat.mod_eq_of_lt (by omega)
  rw [hly'] at r3
  refine bytesArg_wp (o := 100) (i := 2) (j := 3) (by decide) trivial fun o n _ ho hn' => ?_
  refine wp_req (fun _ => trivial) fun r4 => wp_req (fun _ => trivial) fun r5 => wp_set fun pre hpre => wp_req (fun _ => trivial) fun r6 => ?_
  have htl : traceLen p < 2 ^ 256 := by unfold traceLen; omega
  have r4 : n = traceLen p := by
    have := bit_ne.mp r4
    rw [ev_v, ev_lit, Nat.mod_eq_of_lt htl] at this; exact this
  subst r4
  have r5 : keccakNat (cdRange ctx o (traceLen p)) = slot ctx σ.w (at_ (asked ctx) 4) := by
    have := bit_ne.mp r5
    rw [ev_sload, mapSlot_ev _ _ _ (by omega)] at this; exact this
  have word : ∀ i, i ≤ p.layers → commitment (cdRange ctx o (traceLen p)) i = Bytes.toNat (cdRange ctx (o + 32 * (i + 1)) 32) := fun i hi => by
    unfold commitment; rw [cdRange_part]; unfold traceLen; omega
  have hpre : pre = commitment (cdRange ctx o (traceLen p)) ly := by
    rw [word _ (by omega), hpre, ev_cd]
    simp (disch := omega) only [ev_add, ev_shl, ev_v, ev_ofNat, St.set_v, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [show ((o + 32 % 2 ^ 256) % 2 ^ 256 + ly * 2 ^ 5 % 2 ^ 256) % 2 ^ 256 = o + 32 * (ly + 1) by omega]
  have r6 : nx ≠ commitment (cdRange ctx o (traceLen p)) (ly + 1) := by
    have h6 := bit_ne.mp r6
    have h6 := bit_eq.mp h6
    rw [word _ (by omega)]
    intro e
    apply h6
    rw [ev_cd]
    simp (disch := omega) only [ev_add, ev_shl, ev_v, ev_ofNat, St.set_v, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [show ((o + 64 % 2 ^ 256) % 2 ^ 256 + ly * 2 ^ 5 % 2 ^ 256) % 2 ^ 256 = o + 32 * (ly + 1 + 1) by omega]
    exact e
  refine bytesArg_wp (o := 132) (i := 10) (j := 11) (by decide) trivial fun eo en _ _ _ => wp_set fun sd hsd => ?_
  have hsd : sd = stepDigest p ly (commitment (cdRange ctx o (traceLen p)) ly) nx ctx.caller.toU256.toNat := by
    rw [hsd, ev_hash]; simp only [Args.ofList, Args.ev]; rw [abi_take (by simp)]
    rw [ev_lit, ev_lit, ev_lit, Nat.mod_eq_of_lt p.keys_lt.2.2.2.1, Nat.mod_eq_of_lt p.keys_lt.2.2.2.2]
    rw [← hpre]; rfl
  refine checkProof_wp (i := 15) (off := 10) (len := 11) (ok := 8) p.keys_lt.2.2.1 (hsd ▸ keccak_lt _) rfl fun w0 hr => ?_
  refine slash_wp (p := p) (d := asked ctx) rfl r1 ha2 fun w1 w2 w' h1 h2 h3 => hZ w' ⟨by rw [← ha]; exact r1, by rw [← ha]; exact r2, ?_, w1, w2, h1, h2, h3⟩
  refine ⟨ly, nx, cdRange ctx o (traceLen p), cdRange ctx eo en, w0, r3, cdRange_length _ _, r5, r6, ?_⟩
  rw [cdRange_length, ← hsd]; exact hr

/-! ## The bytes -/

/-- The verifier's bytes run in a fresh frame. -/
structure Runs (p : Params) (ctx : CallContext) (s : Frame.State) : Prop where
  code : (verifier p).prog.compile = .ok ctx.code
  stack : s.machine.stack = []
  memory : ∀ k, mb s.machine.memory k = 0

/-- The selector of a call. -/
def selector (ctx : CallContext) : Nat := Bytes.toNat (cdRange ctx 0 32) / 2 ^ 224

theorem run_at {s : Frame.State} (r : Runs p ctx s) {c : Cmd} (hc : (routes p).lookup (selector ctx) = some c)
    (h : ∀ τ : St, τ.w = s.world → wp ctx Z True c (fun σ => Z [] σ.w) τ) : Good Z True (Frame.run ⟨0, ctx, s⟩) := by
  refine Cmd.run_sound (c := verifier p) rfl r.code rfl r.stack r.memory ?_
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

/-- `settleBatch(root, evidence)` stores class 2 for `root` only after the pinned verifier accepted a proof of the
batch circuit on it. -/
theorem batch_by_proof {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (hs : selector ctx = Sel.settleBatch)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : slot ctx t.world (at_ (asked ctx) 2) = 2 ∧
    ∃ evidence w1, Ran ctx true s.world w1 p.proofVerifier 0
      (callInput Sel.verifyReceipt [p.batchVk, statementOf (keccakNat (abi [batchTag, asked ctx])), 96, evidence.length] evidence) [1] := by
  have g := run_at (Z := fun _ w' => slot ctx w' (at_ (asked ctx) 2) = 2 ∧ ∃ evidence w1, Ran ctx true s.world w1 p.proofVerifier 0
      (callInput Sel.verifyReceipt [p.batchVk, statementOf (keccakNat (abi [batchTag, asked ctx])), 96, evidence.length] evidence) [1]) r (by rw [hs]; rfl)
    fun τ hτ => settleBatch_wp (p := p) fun ev w1 w' h1 h2 => ⟨h2, ev, w1, hτ ▸ h1⟩
  rw [h] at g
  obtain ⟨l, -, -, hz⟩ := g; exact hz

/-- **One call convicts.** A finishing `refuteStep` was a refutation (`Refuted`). -/
theorem refuted_by_step {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (hs : selector ctx = Sel.refuteStep)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : Refuted p ctx s.world t.world (asked ctx) := by
  have g := run_at (Z := fun _ w' => Refuted p ctx s.world w' (asked ctx)) r (by rw [hs]; rfl)
    fun τ hτ => refute_wp (p := p) fun w' h1 => hτ ▸ h1
  rw [h] at g
  obtain ⟨l, -, -, hz⟩ := g; exact hz

/-- **A bare opening proves nothing about a claim.** A verifier that checks a polynomial opening bound to the
statement, with the opened claims read from the proof, accepts for every digest: here an opening of the
constant `7` claimed to be `7`, with any `root` absorbed. As the pinned `proofVerifier` it would make the
answer `(true, ValidityProof)` free. -/
#tooth tooth_bare_opening_proves_nothing :
    let openingOk : Nat → (Nat × Nat) → Bool := fun _root proof => proof.1 == proof.2
    ∀ root : Nat, openingOk root (7, 7) = true := by
  intro _ _; rfl

#assert_std_axioms verify_established settled_by_proof batch_by_proof refuted_by_step

end Dreggference.Evm.Erc8551.Verifier

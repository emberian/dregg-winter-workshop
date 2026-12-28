-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredNoteBox
import PanZk.Zkvm.SolanaSquaredClosingBound

/-!
# Whole-book soundness of `SolanaSquaredNoteBox` (`NoteBoxBook`, paired ClosingBook lane)

Every accepted run of `noteBoxBook` establishes:
1. `terms = Dg.zero`, `post = pre`, `0 < lamports.toNat`, `lamports.toNat + fee.toNat < lim`,
   and native debit `-(lamports + fee)` (`0` of every other asset);
2. `pre = stateCommit P notes note lamports fee memo` under exact 2-block 12-round Keccak-p;
3. `tx = landTx H (shieldSalt P note nonce) account notes` under exact 1-block 12-round Keccak-p
   and `tx_of` hash chaining;
4. Exact 22-word paired ClosingBook output spine
   `[0, -(lamports + fee), 0] ++ tx ++ [nonce, slot] ++ account ++ inst ++ notes ++ [lamports]`.

Composes with `SolanaSquaredClosingBound.paired_leg` (`noteBox_closing_sound`) and directly with
`SolanaSquaredClosingBound.closingRun_paired_leaves_companion` (`noteBox_closing_run_leaves_notes_leg`)
to prove that whenever `closingBook` discharges a `NoteBox` claim under `pairedKey [shape] 0 0`:
- the box debits `-(lamports + fee)` in `tx = landTx H (shieldSalt P note nonce) key notes` and `inst = inst'`;
- the immediately following claim in the batch is a leg of `notes` in the exact same `tx`, `inst`, and `slot`
  receiving `+lamports` (`> 0`) native lamports and `0` of every other asset;
- and that companion `notes` claim stays in the closing's output `left` list for L1 to verify.

Includes refutation theorems (`tooth_noteBox_zero_lamports_refused`, `tooth_noteBox_state_blocks_inj`,
`tooth_noteBox_shield_block_inj`, and `tooth_noteBox_b1_pay_leg_rejected` proving a negative `Body::Pay`
or non-positive `Body::Flow` leg on `notes` can never match the required `+lamports` companion claim).
-/

namespace PanZk.Zkvm.SolanaSquared.NoteBox

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Closing

set_option autoImplicit false

private theorem agree_at_es {V : Nat → Word} {es es' : ESt} {k : Nat}
    (h : es.Extends es') (ha : Agree V es') (hk : k < es.vals.length) :
    es.v k = V k := by
  obtain ⟨x, e⟩ := h
  have := ha k (by rw [e, List.length_append]; omega)
  rw [this]; unfold ESt.v
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem permW_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {P : Permutation} (hp : IsPerm P sponge) {l : List (W .u64)} (len : l.length = 25) (hl : ∀ w ∈ l, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (permW l) (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = P (l.map fun w => V w.id)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  dsimp only [runSem, permW] at hAg hSt hLog ⊢
  let op : SOp := .hashAl (l.map (·.id)) 25
  let es' := estep es op
  change Agree V es' at hAg
  change ∀ qr ∈ es'.log, _ at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es op rfl).2
  have hins : (l.map (·.id)).map es.v = l.map fun w => V w.id := by
    rw [List.map_map]
    exact List.map_congr_left fun w hw => agree_at_es hext hAg (hlen ▸ hl w hw)
  have hes' : es' = (es.ask (.hash (l.map fun w => V w.id) 25)).pushAll ((List.range 25).map fun i => es.reply.getD i 0#64) := by
    simp only [es', op, estep, hashAlOp, hins]
  have hget : ∀ k < 25, V (n + k) = es.reply.getD k 0#64 := by
    intro k hk
    rw [hAg (n + k) (by rw [(estep_vals_len_and_extends es op rfl).1, hlen]; show n + k < n + 25; omega), hes']
    simp only [ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n + k - es.vals.length = k by omega]
    simp [hk]
  have hmem : (Query.hash (l.map fun w => V w.id) 25, es.reply) ∈ es'.log := by
    rw [hes']; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hr, hs⟩ := (hLog _ hmem).1
  refine ⟨Nat.le_add_right _ _, ⟨?_, ?_⟩, ?_⟩
  · show ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).length = 25
    rw [List.length_map, List.length_range]
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    show n + i < n + 25
    have := List.mem_range.1 hi; omega
  · rw [← hp _ _ (by simpa using len) hr hs]
    show ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).map (fun w => V w.id) = es.reply
    rw [List.map_map]
    apply List.ext_getElem
    · simp [hr]
    · intro i h₁ h₂
      have hi : i < 25 := by simpa using h₁
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [hget i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]⟩

private theorem spinePtr_cons {mem : Heap} {p x t : Word} (h : mem p = (x, t)) :
    ∀ j, spinePtr mem p (j + 1) = spinePtr mem t j
  | 0 => by simp [spinePtr, h]
  | j + 1 => by
      show (mem (spinePtr mem p (j + 1))).2 = (mem (spinePtr mem t j)).2
      rw [spinePtr_cons h j]

private theorem spineWord_cons {mem : Heap} {p x t : Word} (h : mem p = (x, t)) :
    spineWord mem p 0 = x ∧ ∀ j, spineWord mem p (j + 1) = spineWord mem t j :=
  ⟨by simp [spineWord, spinePtr, h], fun j => by simp [spineWord, spinePtr_cons h j]⟩

private theorem consRev_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} :
    ∀ (xs : List Wire) (acc : List Word) {n : Nat} {es : ESt} {tail : Wire},
      tail.id < n → (∀ x ∈ xs, x.id < n) →
      (List.range acc.length).map (spineWord mem (V tail.id)) = acc →
      SemBWP mem sponge C V g true n es
        (forIn xs tail fun x t => do
          let c ← consAllocW x t
          pure (ForInStep.yield c.fromConsPtr))
        (fun r m _ => n ≤ m ∧ r.id < m ∧
          (List.range (xs.length + acc.length)).map (spineWord mem (V r.id)) =
            (xs.reverse.map fun x => V x.id) ++ acc)
  | [], acc, n, es, tail, ht, _, hacc => by
    simp only [List.forIn_nil, List.length_nil, Nat.zero_add, List.reverse_nil, List.map_nil, List.nil_append]
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, ht, hacc⟩
  | x :: xs, acc, n, es, tail, ht, hxs, hacc => by
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    refine SemBWP.step (bwp_consAllocW (hxs x List.mem_cons_self) ht) ?_
    intro c n₁ _ _ ⟨l₁, hc, hvc, _⟩
    have hv1 : mem (V c.fromConsPtr.id) = (V x.id, V tail.id) := hvc rfl
    obtain ⟨h0, hs⟩ := spineWord_cons hv1
    have hacc' : (List.range (V x.id :: acc).length).map (spineWord mem (V c.fromConsPtr.id)) = V x.id :: acc := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, h0]
      congr 1
      simpa only [Function.comp_def, hs] using hacc
    refine (consRev_bwp xs (V x.id :: acc) (tail := c.fromConsPtr) hc
      (fun y hy => Nat.lt_of_lt_of_le (hxs y (List.mem_cons_of_mem _ hy)) (Nat.le_of_lt l₁)) hacc').weaken ?_
    intro r m _ _ ⟨l₂, hr, hmap⟩
    refine ⟨by omega, hr, ?_⟩
    rw [List.length_cons, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    rw [show xs.length + 1 + acc.length = xs.length + (V x.id :: acc).length by simp; omega]
    exact hmap

/-- **`resultM` emits `post` and the exact 22-word `Closing.pairedProg` output spine**:
`[0, negTakes, 0] ++ tx ++ [nonce, slot] ++ account ++ inst ++ notes ++ [lamports]`. -/
theorem resultM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {post tx account inst notes : DW} {negTakes lamports nonce slot zero : Wire}
    (hp : post.Lt n) (hneg : negTakes.id < n) (htx : tx.Lt n) (ha : account.Lt n) (hi : inst.Lt n)
    (hnotes : notes.Lt n) (hlam : lamports.id < n) (hn : nonce.id < n) (hs : slot.id < n)
    (hz : zero.id < n) (hz0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (resultM post negTakes tx account inst notes lamports nonce slot zero)
      (fun r m _ => n ≤ m ∧ r.id < m ∧
        recAt mem (mem (V r.id)).1 = post.v V ∧
        (List.range 22).map (spineWord mem (mem (V r.id)).2) =
          [0#64, V negTakes.id, 0#64] ++ (tx.v V).words ++ [V nonce.id, V slot.id] ++
            (account.v V).words ++ (inst.v V).words ++ (notes.v V).words ++ [V lamports.id]) := by
  unfold resultM
  refine SemBWP.step (allocD_bwp hp) ?_
  intro root n₁ _ _ ⟨l₁, hroot, hval⟩
  let xs : List Wire :=
    [zero, negTakes, zero] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires ++ notes.wires ++ [lamports]
  have hxs_lt : ∀ x ∈ xs.reverse, x.id < n₁ := by
    intro x hx
    rw [List.mem_reverse] at hx
    simp only [xs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨_, _, _, _⟩ := htx
    obtain ⟨_, _, _, _⟩ := ha
    obtain ⟨_, _, _, _⟩ := hi
    obtain ⟨_, _, _, _⟩ := hnotes
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine SemBWP.step (consRev_bwp xs.reverse [] (tail := zero) (Nat.lt_of_lt_of_le hz l₁) hxs_lt rfl) ?_
  intro tail n₂ _ _ ⟨l₂, htail, hmap⟩
  have hroot' : root.fromHashPtr.id < n₂ := Nat.lt_of_lt_of_le hroot l₂
  refine SemBWP.step (bwp_consAllocW hroot' htail) ?_
  intro r m _ _ ⟨l₃, hr, hvr, _⟩
  have hpair : mem (V r.fromConsPtr.id) = (V root.fromHashPtr.id, V tail.id) := hvr rfl
  refine .pure fun _ _ _ => ⟨by omega, hr, ?_, ?_⟩
  · rw [hpair]; exact hval rfl
  · rw [hpair]
    have hlen : xs.reverse.length + ([] : List Word).length = 22 := by simp [xs, DW.wires]
    rw [hlen, List.reverse_reverse, List.append_nil] at hmap
    rw [hmap]
    simp only [xs, DW.wires, Dg.words, DW.v, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hz0]

/-! ## Pure block-layout lemmas -/

private theorem stateBlock1_len (notes note : Dg) (lamports fee : Word) (memo : Dg) :
    (stateBlock1 notes note lamports fee memo).length = 17 := by
  simp [stateBlock1, Dg.words]

private theorem stateCommit_eq (P : Permutation) (notes note : Dg) (lamports fee : Word) (memo : Dg) :
    stateCommit P notes note lamports fee memo =
      headDg (P (absorbed (P (stateBlock1 notes note lamports fee memo ++ List.replicate 8 0#64)) (stateBlock2 memo))) := by
  unfold stateCommit twoBlocks
  have hlen : (stateBlock1 notes note lamports fee memo).length = 17 := stateBlock1_len ..
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]

private theorem sparse_xor_eq_absorbed (s : List Word) (hs : s.length = 25) (b0 b1 b2 b3 b16 : Word) :
    [s.getD 0 0#64 ^^^ b0, s.getD 1 0#64 ^^^ b1, s.getD 2 0#64 ^^^ b2, s.getD 3 0#64 ^^^ b3] ++
      (s.drop 4).take 12 ++ [s.getD 16 0#64 ^^^ b16] ++ s.drop 17 =
      absorbed s ([b0, b1, b2, b3] ++ List.replicate 12 0#64 ++ [b16]) := by
  rcases s with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14, _ | ⟨w15, _ | ⟨w16,
    _ | ⟨w17, _ | ⟨w18, _ | ⟨w19, _ | ⟨w20, _ | ⟨w21, _ | ⟨w22, _ | ⟨w23, _ | ⟨w24, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hs; done)
  simp [absorbed, List.replicate, BitVec.xor_zero]

private theorem getD_lt_of_all {l : List Wire} {z : Wire} {n : Nat}
    (hl : ∀ w ∈ l, w.id < n) (hz : z.id < n) (i : Nat) : (l.getD i z).id < n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact hz
  | some w => exact hl w (List.mem_of_getElem? h)

private theorem map_getD_wire (V : Nat → Word) (l : List Wire) (z : Wire) (i : Nat) (hi : i < l.length) :
    V (l.getD i z).id = (l.map fun w => V w.id).getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Option.getD_some]

private theorem map_drop_take (V : Nat → Word) (l : List Wire) :
    ((l.drop 4).take 12).map (fun w => V w.id) = ((l.map fun w => V w.id).drop 4).take 12 := by
  rw [List.map_take, List.map_drop]

private theorem map_drop (V : Nat → Word) (l : List Wire) (k : Nat) :
    (l.drop k).map (fun w => V w.id) = (l.map fun w => V w.id).drop k :=
  List.map_drop

/-! ## Entry-region BWP and whole-book soundness -/

/-- **What an accepted run of `noteBoxBook` establishes.** -/
def NoteBoxRun (H : Comp) (P : Permutation) (mem : Heap) (ret : Word) (preD termsD : Dg) : Prop :=
  termsD = Dg.zero ∧
  ∃ (notes note memo account inst : Dg) (lamports fee nonce slot : Word),
    0 < lamports.toNat ∧
    lamports.toNat < lim ∧
    fee.toNat < lim ∧
    lamports.toNat + fee.toNat < lim ∧
    preD = stateCommit P notes note lamports fee memo ∧
    recAt mem (mem ret).1 = preD ∧
    (List.range 22).map (spineWord mem (mem ret).2) =
      [0#64, 0#64 - (lamports + fee), 0#64] ++
        (landTx H (shieldSalt P note nonce) account notes).words ++
        [nonce, slot] ++ account.words ++ inst.words ++ notes.words ++ [lamports]

/-- The fields read by the installed entry, in the order of the 24 words
of Rust's `NoteBox::arena`. The two amounts share a cell. -/
structure Invoice where
  notes : Dg
  note : Dg
  memo : Dg
  account : Dg
  inst : Dg
  lamports : Word
  fee : Word
  nonce : Word
  slot : Word

def invoice (mem : Heap) : Invoice :=
  ⟨recAt mem 0, recAt mem 2, recAt mem 4, recAt mem 6, recAt mem 8,
    (mem 10).1, (mem 10).2, (mem 11).1, (mem 11).2⟩

def Invoice.commit (x : Invoice) (P : Permutation) :=
  stateCommit P x.notes x.note x.lamports x.fee x.memo

def Invoice.tx (x : Invoice) (H : Comp) (P : Permutation) :=
  landTx H (shieldSalt P x.note x.nonce) x.account x.notes

def Invoice.outs (x : Invoice) (H : Comp) (P : Permutation) :=
  [0#64, 0#64 - (x.lamports + x.fee), 0#64] ++ (x.tx H P).words ++
    [x.nonce, x.slot] ++ x.account.words ++ x.inst.words ++ x.notes.words ++ [x.lamports]

/-- Keep the original inputs through the run. An existential opening of
the state digest alone would lose the link to the note and its memo. -/
structure InvoiceRun (H : Comp) (P : Permutation) (mem : Heap) (ret : Word) (pre terms : Dg) : Prop where
  zero : terms = Dg.zero
  positive : 0 < (invoice mem).lamports.toNat
  small : (invoice mem).lamports.toNat + (invoice mem).fee.toNat < lim
  before : pre = (invoice mem).commit P
  after : recAt mem (mem ret).1 = pre
  outs : (List.range 22).map (spineWord mem (mem ret).2) = (invoice mem).outs H P

theorem InvoiceRun.run {H : Comp} {P : Permutation} {mem : Heap} {ret : Word} {pre terms : Dg}
    (h : InvoiceRun H P mem ret pre terms) : NoteBoxRun H P mem ret pre terms := by
  have small := h.small
  exact ⟨h.zero, (invoice mem).notes, (invoice mem).note, (invoice mem).memo, (invoice mem).account,
    (invoice mem).inst, (invoice mem).lamports, (invoice mem).fee, (invoice mem).nonce,
    (invoice mem).slot, h.positive, by omega, by omega, small, h.before, h.after, h.outs⟩

private theorem dwAt_lt {k n : Nat} (hk : k + 3 < n) : (dwAt k).Lt n :=
  ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩

set_option maxHeartbeats 1500000 in
theorem entryM_invoice_bwp {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
    {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hH : IsComp H Q sponge) (hP : IsPerm P sponge) (hn : 10 ≤ n) :
    SemBWP mem sponge CallOk V g true n es entryM (fun r _ _ =>
      InvoiceRun H P mem (V r.id) ((dwAt 2).v V) ((dwAt 6).v V)) := by
  unfold entryM
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n1 _ _ ⟨l1, hzero, _, hvzero⟩
  have hdw6 : (dwAt 6).Lt n1 := dwAt_lt (by omega)
  have hzD : (⟨zero, zero, zero, zero⟩ : DW).Lt n1 := ⟨hzero, hzero, hzero, hzero⟩
  refine SemBWP.step (sameD_bwp hdw6 hzD) ?_
  intro _ n2 _ _ ⟨l2, hterms⟩
  have hterms0 : (dwAt 6).v V = Dg.zero := by
    have h := hterms rfl
    simpa [DW.v, Dg.zero, hvzero] using h
  -- Load heap cells 0..11
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro p0 n3 _ _ ⟨l3, hp0, _, hvp0⟩
  refine SemBWP.step (readD_bwp hp0) ?_
  intro notes n4 _ _ ⟨l4, hnotes, read_notes⟩
  refine (SemBWP.of_semWP (wp_constW 2#64)).step ?_
  intro p2 n5 _ _ ⟨l5, hp2, _, hvp2⟩
  refine SemBWP.step (readD_bwp hp2) ?_
  intro note n6 _ _ ⟨l6, hnote, read_note⟩
  refine (SemBWP.of_semWP (wp_constW 4#64)).step ?_
  intro p4 n7 _ _ ⟨l7, hp4, _, hvp4⟩
  refine SemBWP.step (readD_bwp hp4) ?_
  intro memo n8 _ _ ⟨l8, hmemo, read_memo⟩
  refine (SemBWP.of_semWP (wp_constW 6#64)).step ?_
  intro p6 n9 _ _ ⟨l9, hp6, _, hvp6⟩
  refine SemBWP.step (readD_bwp hp6) ?_
  intro account n10 _ _ ⟨l10, haccount, read_account⟩
  refine (SemBWP.of_semWP (wp_constW 8#64)).step ?_
  intro p8 n11 _ _ ⟨l11, hp8, _, hvp8⟩
  refine SemBWP.step (readD_bwp hp8) ?_
  intro inst n12 _ _ ⟨l12, hinst, read_inst⟩
  refine (SemBWP.of_semWP (wp_constW 10#64)).step ?_
  intro p10 n13 _ _ ⟨l13, hp10, _, hvp10⟩
  refine SemBWP.step (bwp_consReadW (p := p10.toConsPtr) hp10) ?_
  intro amtCell n14 _ _ ⟨l14, hlam, hfee, amt, _⟩
  refine (SemBWP.of_semWP (wp_constW 11#64)).step ?_
  intro p11 n15 _ _ ⟨l15, hp11, _, hvp11⟩
  refine SemBWP.step (bwp_consReadW (p := p11.toConsPtr) hp11) ?_
  intro metaCell n16 _ _ ⟨l16, hnonce, hslot, metaRead, _⟩
  -- Amount checks
  refine (SemBWP.of_semWP (wp_constW limitWord)).step ?_
  intro limW n17 _ _ ⟨l17, hlimW, _, hvlimW⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n18 _ _ ⟨l18, _, hlamPos⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n19 _ _ ⟨l19, _, hlamLim⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n20 _ _ ⟨l20, _, hfeeLim⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro takes n21 _ _ ⟨l21, htakes, _, hvtakes⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n22 _ _ ⟨l22, _, htakesLim⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro negTakes n23 _ _ ⟨l23, hnegTakes, _, hvnegTakes⟩
  -- Constants for stateCommit
  refine (SemBWP.of_semWP (wp_constW 32#64)).step ?_
  intro c32 n24 _ _ ⟨l24, hc32, _, hvc32⟩
  refine (SemBWP.of_semWP (wp_constW 112#64)).step ?_
  intro c112 n25 _ _ ⟨l25, hc112, _, hvc112⟩
  refine (SemBWP.of_semWP (wp_constW stateTag0)).step ?_
  intro stTag0 n26 _ _ ⟨l26, hst0, _, hvst0⟩
  refine (SemBWP.of_semWP (wp_constW stateTag1)).step ?_
  intro stTag1 n27 _ _ ⟨l27, hst1, _, hvst1⟩
  refine (SemBWP.of_semWP (wp_constW stateTag2)).step ?_
  intro stTag2 n28 _ _ ⟨l28, hst2, _, hvst2⟩
  refine (SemBWP.of_semWP (wp_constW stateTag3)).step ?_
  intro stTag3 n29 _ _ ⟨l29, hst3, _, hvst3⟩
  refine (SemBWP.of_semWP (wp_constW domainByte)).step ?_
  intro domW n30 _ _ ⟨l30, hdomW, _, hvdomW⟩
  refine (SemBWP.of_semWP (wp_constW padLast)).step ?_
  intro padW n31 _ _ ⟨l31, hpadW, _, hvpadW⟩
  -- Block 1 permW
  let b1 : List Wire :=
    [c32, stTag0, stTag1, stTag2, stTag3, c112] ++
      notes.wires ++ note.wires ++ [amtCell.1, amtCell.2, memo.a] ++ List.replicate 8 zero
  have hb1_len : b1.length = 25 := by simp [b1, DW.wires]
  have hb1_lt : ∀ w ∈ b1, w.id < n31 := by
    intro w hw
    obtain ⟨_, _, _, _⟩ := hnotes
    obtain ⟨_, _, _, _⟩ := hnote
    obtain ⟨_, _, _, _⟩ := hmemo
    simp only [b1, DW.wires, List.replicate, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine SemBWP.step (permW_bwp hP hb1_len hb1_lt) ?_
  intro st1 n32 _ _ ⟨l32, ⟨hst1_len, hst1_lt⟩, hvst1_perm⟩
  -- Sparse XOR block 2
  refine (SemBWP.of_semWP (wp_xorW (getD_lt_of_all hst1_lt (by omega) 0) (by obtain ⟨_, _, _, _⟩ := hmemo; omega))).step ?_
  intro x0 n33 _ _ ⟨l33, hx0, _, hvx0⟩
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (getD_lt_of_all hst1_lt (by omega) 1) (by omega)) (by obtain ⟨_, _, _, _⟩ := hmemo; omega))).step ?_
  intro x1 n34 _ _ ⟨l34, hx1, _, hvx1⟩
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (getD_lt_of_all hst1_lt (by omega) 2) (by omega)) (by obtain ⟨_, _, _, _⟩ := hmemo; omega))).step ?_
  intro x2 n35 _ _ ⟨l35, hx2, _, hvx2⟩
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (getD_lt_of_all hst1_lt (by omega) 3) (by omega)) (by omega))).step ?_
  intro x3 n36 _ _ ⟨l36, hx3, _, hvx3⟩
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (getD_lt_of_all hst1_lt (by omega) 16) (by omega)) (by omega))).step ?_
  intro x16 n37 _ _ ⟨l37, hx16, _, hvx16⟩
  let st1' : List Wire := [x0, x1, x2, x3] ++ (st1.drop 4).take 12 ++ [x16] ++ st1.drop 17
  have hst1'_len : st1'.length = 25 := by simp [st1', hst1_len]
  have hst1'_lt : ∀ w ∈ st1', w.id < n37 := by
    intro w hw
    simp only [st1', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (((rfl | rfl | rfl | rfl) | hmid) | rfl) | htail
    · omega
    · omega
    · omega
    · omega
    · have hm := List.mem_of_mem_drop (List.mem_of_mem_take hmid)
      have := hst1_lt w hm; omega
    · omega
    · have hm := List.mem_of_mem_drop htail
      have := hst1_lt w hm; omega
  refine SemBWP.step (permW_bwp hP hst1'_len hst1'_lt) ?_
  intro st2 n38 _ _ ⟨l38, ⟨hst2_len, hst2_lt⟩, hvst2_perm⟩
  let committed : DW := ⟨st2.getD 0 zero, st2.getD 1 zero, st2.getD 2 zero, st2.getD 3 zero⟩
  have hcom_lt : committed.Lt n38 :=
    ⟨getD_lt_of_all hst2_lt (by omega) 0, getD_lt_of_all hst2_lt (by omega) 1,
     getD_lt_of_all hst2_lt (by omega) 2, getD_lt_of_all hst2_lt (by omega) 3⟩
  refine SemBWP.step (sameD_bwp hcom_lt (dwAt_lt (by omega))) ?_
  intro _ n39 _ _ ⟨l39, hpre_eq⟩
  -- Shield salt permW
  refine (SemBWP.of_semWP (wp_constW 24#64)).step ?_
  intro c24 n40 _ _ ⟨l40, hc24, _, hvc24⟩
  refine (SemBWP.of_semWP (wp_constW 8#64)).step ?_
  intro c8 n41 _ _ ⟨l41, hc8, _, hvc8⟩
  refine (SemBWP.of_semWP (wp_constW shieldTag0)).step ?_
  intro shTag0 n42 _ _ ⟨l42, hsh0, _, hvsh0⟩
  refine (SemBWP.of_semWP (wp_constW shieldTag1)).step ?_
  intro shTag1 n43 _ _ ⟨l43, hsh1, _, hvsh1⟩
  refine (SemBWP.of_semWP (wp_constW shieldTag2)).step ?_
  intro shTag2 n44 _ _ ⟨l44, hsh2, _, hvsh2⟩
  let sb : List Wire :=
    [c24, shTag0, shTag1, shTag2, c32] ++ note.wires ++
      [c8, metaCell.1, domW, zero, zero, zero, zero, padW] ++ List.replicate 8 zero
  have hsb_len : sb.length = 25 := by simp [sb, DW.wires]
  have hsb_lt : ∀ w ∈ sb, w.id < n44 := by
    intro w hw
    obtain ⟨_, _, _, _⟩ := hnote
    simp only [sb, DW.wires, List.replicate, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine SemBWP.step (permW_bwp hP hsb_len hsb_lt) ?_
  intro sst n45 _ _ ⟨l45, ⟨hsst_len, hsst_lt⟩, hvsst_perm⟩
  let salt : DW := ⟨sst.getD 0 zero, sst.getD 1 zero, sst.getD 2 zero, sst.getD 3 zero⟩
  have hsalt_lt : salt.Lt n45 :=
    ⟨getD_lt_of_all hsst_lt (by omega) 0, getD_lt_of_all hsst_lt (by omega) 1,
     getD_lt_of_all hsst_lt (by omega) 2, getD_lt_of_all hsst_lt (by omega) 3⟩
  -- tx_of(salt, [], [account, notes])
  refine SemBWP.step (hashD_bwp hH hsalt_lt (hzD.mono (by omega))) ?_
  intro t0 n46 _ _ ⟨l46, ht0_lt, hvt0⟩
  refine SemBWP.step (hashD_bwp hH (hzD.mono (by omega)) ht0_lt) ?_
  intro t1 n47 _ _ ⟨l47, ht1_lt, hvt1⟩
  refine SemBWP.step (hashD_bwp hH ht1_lt (haccount.mono (by omega))) ?_
  intro t2 n48 _ _ ⟨l48, ht2_lt, hvt2⟩
  refine SemBWP.step (hashD_bwp hH ht2_lt (hnotes.mono (by omega))) ?_
  intro tx n49 _ _ ⟨l49, htx_lt, hvtx⟩
  -- Emit paired-lane 22-word outputs
  refine (resultM_bwp (dwAt_lt (by omega)) (by omega) htx_lt (haccount.mono (by omega))
    (hinst.mono (by omega)) (hnotes.mono (by omega)) (by omega) (by omega) (by omega) (by omega) hvzero).weaken ?_
  intro r n50 _ _ ⟨_, _, hpost, hspine⟩
  -- Discharge exact algebraic equalities
  have hlim_val : (limitWord).toNat = lim := by decide
  have hlamPos' : 0 < (V amtCell.1.id).toNat := by
    have h := hlamPos rfl
    rw [hvzero] at h
    exact h
  have hlamLim' : (V amtCell.1.id).toNat < lim := by
    have h := hlamLim rfl
    rw [hvlimW, hlim_val] at h
    exact h
  have hfeeLim' : (V amtCell.2.id).toNat < lim := by
    have h := hfeeLim rfl
    rw [hvlimW, hlim_val] at h
    exact h
  have hsumLim' : (V amtCell.1.id).toNat + (V amtCell.2.id).toNat < lim := by
    have h := htakesLim rfl
    rw [hvtakes, hvlimW, hlim_val] at h
    have hno : (V amtCell.1.id).toNat + (V amtCell.2.id).toNat < 2 ^ 64 := by
      have : lim + lim < 2 ^ 64 := by decide
      omega
    have hadd : (V amtCell.1.id + V amtCell.2.id).toNat = (V amtCell.1.id).toNat + (V amtCell.2.id).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hno]
    omega
  have hb1_val : b1.map (fun w => V w.id) =
      stateBlock1 (notes.v V) (note.v V) (V amtCell.1.id) (V amtCell.2.id) (memo.v V) ++ List.replicate 8 0#64 := by
    simp [b1, stateBlock1, DW.wires, DW.v, Dg.words, List.replicate, hvc32, hvc112, hvst0, hvst1, hvst2, hvst3, hvzero]
  have hst1_val : st1.map (fun w => V w.id) =
      P (stateBlock1 (notes.v V) (note.v V) (V amtCell.1.id) (V amtCell.2.id) (memo.v V) ++ List.replicate 8 0#64) := by
    rw [hvst1_perm, hb1_val]
  have hst1'_val : st1'.map (fun w => V w.id) =
      absorbed (P (stateBlock1 (notes.v V) (note.v V) (V amtCell.1.id) (V amtCell.2.id) (memo.v V) ++ List.replicate 8 0#64))
        (stateBlock2 (memo.v V)) := by
    have hlen_m : (st1.map fun w => V w.id).length = 25 := by simp [hst1_len]
    have hmap : st1'.map (fun w => V w.id) =
        [(st1.map fun w => V w.id).getD 0 0#64 ^^^ V memo.b.id,
         (st1.map fun w => V w.id).getD 1 0#64 ^^^ V memo.c.id,
         (st1.map fun w => V w.id).getD 2 0#64 ^^^ V memo.d.id,
         (st1.map fun w => V w.id).getD 3 0#64 ^^^ domainByte] ++
        ((st1.map fun w => V w.id).drop 4).take 12 ++
        [(st1.map fun w => V w.id).getD 16 0#64 ^^^ padLast] ++
        (st1.map fun w => V w.id).drop 17 := by
      simp only [st1', List.map_append, List.map_cons, List.map_nil, map_drop_take, map_drop,
        hvx0, hvx1, hvx2, hvx3, hvx16, hvdomW, hvpadW,
        map_getD_wire V st1 zero 0 (by omega),
        map_getD_wire V st1 zero 1 (by omega),
        map_getD_wire V st1 zero 2 (by omega),
        map_getD_wire V st1 zero 3 (by omega),
        map_getD_wire V st1 zero 16 (by omega)]
    rw [hmap, sparse_xor_eq_absorbed _ hlen_m, hst1_val]
    rfl
  have hst2_val : st2.map (fun w => V w.id) =
      P (absorbed (P (stateBlock1 (notes.v V) (note.v V) (V amtCell.1.id) (V amtCell.2.id) (memo.v V) ++ List.replicate 8 0#64))
        (stateBlock2 (memo.v V))) := by
    rw [hvst2_perm, hst1'_val]
  have hcom_val : committed.v V = stateCommit P (notes.v V) (note.v V) (V amtCell.1.id) (V amtCell.2.id) (memo.v V) := by
    rw [stateCommit_eq]
    simp only [committed, DW.v, headDg,
      map_getD_wire V st2 zero 0 (by omega),
      map_getD_wire V st2 zero 1 (by omega),
      map_getD_wire V st2 zero 2 (by omega),
      map_getD_wire V st2 zero 3 (by omega),
      hst2_val]
  have hpre_val : (dwAt 2).v V = stateCommit P (notes.v V) (note.v V) (V amtCell.1.id) (V amtCell.2.id) (memo.v V) := by
    rw [← hpre_eq rfl, hcom_val]
  have hsb_val : sb.map (fun w => V w.id) = shieldBlock (note.v V) (V metaCell.1.id) := by
    simp [sb, shieldBlock, DW.wires, DW.v, Dg.words, List.replicate, hvc24, hvc8, hvc32, hvsh0, hvsh1, hvsh2, hvdomW, hvpadW, hvzero]
  have hsalt_val : salt.v V = shieldSalt P (note.v V) (V metaCell.1.id) := by
    unfold shieldSalt headDg
    change Dg.mk (V (sst.getD 0 zero).id) (V (sst.getD 1 zero).id) (V (sst.getD 2 zero).id) (V (sst.getD 3 zero).id) = _
    rw [map_getD_wire V sst zero 0 (by omega),
        map_getD_wire V sst zero 1 (by omega),
        map_getD_wire V sst zero 2 (by omega),
        map_getD_wire V sst zero 3 (by omega),
        hvsst_perm, hsb_val]
  have htx_val : tx.v V = landTx H (shieldSalt P (note.v V) (V metaCell.1.id)) (account.v V) (notes.v V) := by
    have h0 := (hvt0 rfl).1
    have h1 := (hvt1 rfl).1
    have h2 := (hvt2 rfl).1
    have h3 := (hvtx rfl).1
    have hz0' : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := by simp [DW.v, Dg.zero, hvzero]
    rw [h3, h2, h1, h0, hsalt_val, hz0']
    rfl
  obtain ⟨value, fee⟩ := amt rfl
  obtain ⟨nonce, slot⟩ := metaRead rfl
  simp only [W.toConsPtr, hvp10, hvp11] at value fee nonce slot
  rw [hvnegTakes, hvzero, hvtakes, htx_val] at hspine
  simp only [read_notes rfl, read_note rfl, read_memo rfl, read_account rfl, read_inst rfl,
    hvp0, hvp2, hvp4, hvp6, hvp8, value, fee, nonce, slot] at hpre_val hspine hlamPos' hsumLim'
  exact ⟨hterms0, hlamPos', hsumLim', hpre_val, hpost, hspine⟩

theorem entryM_bwp {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
    {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hH : IsComp H Q sponge) (hP : IsPerm P sponge) (hn : 10 ≤ n) :
    SemBWP mem sponge CallOk V g true n es entryM (fun r _ _ =>
      NoteBoxRun H P mem (V r.id) ((dwAt 2).v V) ((dwAt 6).v V)) := by
  exact (entryM_invoice_bwp hH hP hn).weaken fun _ _ _ _ h => h.run

/-- Open the very invoice read by this book record. -/
theorem noteBox_invoice {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
    (hH : IsComp H Q sponge) (hP : IsPerm P sponge) {rec : SRec}
    (hbook : BookSem noteBoxBook mem sponge rec) (hst : rec.status = 0#64) :
    InvoiceRun H P mem rec.ret (dgAt rec.carry 0) (dgAt rec.carry 4) := by
  cases hbook with
  | mk _ calls hruns _ =>
    obtain ⟨src, hmem, _, hlen, rs, hret, _, hst', _, hlog⟩ := hruns
    simp only [noteBoxBook, List.mem_singleton] at hmem
    subst hmem
    have hmeet := meets_of_bwp (K := fun _ => True)
      (P := fun _ _ cs ret => InvoiceRun H P mem ret
        ⟨cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64⟩
        ⟨cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64, cs.getD 7 0#64⟩)
      entryId "ssq_note_box" 1 8 entryM
      (fun _ _ cs _ V _ _ _ hvc => by
        refine (entryM_invoice_bwp hH hP (n := 11) (by decide)).weaken ?_
        intro r _ _ _ hrun
        have hpre : (dwAt 2).v V = ⟨cs.getD 0 0#64, cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64⟩ := by
          simp [dwAt, DW.v, hvc 0 (by decide), hvc 1 (by decide), hvc 2 (by decide), hvc 3 (by decide)]
        have htm : (dwAt 6).v V = ⟨cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64, cs.getD 7 0#64⟩ := by
          simp [dwAt, DW.v, hvc 4 (by decide), hvc 5 (by decide), hvc 6 (by decide), hvc 7 (by decide)]
        rw [hpre, htm] at hrun
        exact hrun)
      rec.arg0 rec.arg1 rec.fuelIn rec.carry rs hlen (hst'.trans hst)
      (fun qr hqr => ⟨hlog qr hqr, fun _ _ => trivial⟩)
    rw [← hret]
    exact hmeet

/-- **Whole-book soundness of `noteBoxBook`**: any accepted `BookSem noteBoxBook` record
satisfies `NoteBoxRun`. -/
theorem noteBox_book_sound {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
    (hH : IsComp H Q sponge) (hP : IsPerm P sponge) {rec : SRec}
    (hbook : BookSem noteBoxBook mem sponge rec) (hst : rec.status = 0#64) :
    NoteBoxRun H P mem rec.ret
      ⟨rec.carry.getD 0 0#64, rec.carry.getD 1 0#64, rec.carry.getD 2 0#64, rec.carry.getD 3 0#64⟩
      ⟨rec.carry.getD 4 0#64, rec.carry.getD 5 0#64, rec.carry.getD 6 0#64, rec.carry.getD 7 0#64⟩ := by
  exact (noteBox_invoice hH hP hbook hst).run

/-! ## Composition with `ClosingBook` paired lane (`paired_leg` and `closingRun_paired_leaves_companion`) -/

/-- The statement `S` extracted by the transparent verifier for a `noteBoxBook` state run (22 outputs). -/
def NoteBoxSays (H : Comp) (P : Permutation) (S : Nat → Word) : Prop :=
  ∃ (mem : Heap) (rec : SRec) (pre terms : Dg),
    NoteBoxRun H P mem rec.ret pre terms ∧
    dgS S (nameWords + preAt) = pre ∧
    dgS S (nameWords + settledAt) = recAt mem (mem rec.ret).1 ∧
    dgS S (nameWords + instAt) = terms ∧
    ∀ j, j < 22 → S (nameWords + (outsAt + j)) = spineWord mem (mem rec.ret).2 j

private theorem dgS_of_spine22 {S : Nat → Word} {mem : Heap} {p : Word} {l : List Word}
    (h : ∀ j, j < 22 → S (nameWords + (outsAt + j)) = spineWord mem p j)
    {k : Nat} (hk : k + 3 < 22) {d : Dg}
    (hd : (List.range 22).map (spineWord mem p) = l ∧
      l.getD k 0#64 = d.a ∧ l.getD (k + 1) 0#64 = d.b ∧ l.getD (k + 2) 0#64 = d.c ∧ l.getD (k + 3) 0#64 = d.d) :
    dgS S (nameWords + (outsAt + k)) = d := by
  have elem : ∀ i, i < 22 → spineWord mem p i = l.getD i 0#64 := fun i hi => by
    rw [← hd.1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  refine Dg.ext ?_ ?_ ?_ ?_
  · rw [dgS, h k (by omega), elem k (by omega), hd.2.1]
  · rw [dgS, show nameWords + (outsAt + k) + 1 = nameWords + (outsAt + (k + 1)) by omega,
        h (k + 1) (by omega), elem (k + 1) (by omega), hd.2.2.1]
  · rw [dgS, show nameWords + (outsAt + k) + 2 = nameWords + (outsAt + (k + 2)) by omega,
        h (k + 2) (by omega), elem (k + 2) (by omega), hd.2.2.2.1]
  · rw [dgS, show nameWords + (outsAt + k) + 3 = nameWords + (outsAt + (k + 3)) by omega,
        h (k + 3) (by omega), elem (k + 3) (by omega), hd.2.2.2.2]

private theorem noteBoxSays_extract {H : Comp} {P : Permutation} {S : Nat → Word}
    {before com tx key inst peer : Dg} {d0 d1' nonce slot paid : Word}
    (hsays : NoteBoxSays H P S) (hgains : Gains S before com Dg.zero d0 d1')
    (hwhere : Where S tx key inst nonce slot) (hpaired : Paired S peer paid) :
    ∃ (notes note memo : Dg) (lamports fee : Word),
      0 < lamports.toNat ∧
      lamports.toNat + fee.toNat < lim ∧
      before = stateCommit P notes note lamports fee memo ∧
      com = before ∧
      d0 = 0#64 - (lamports + fee) ∧
      d1' = 0#64 ∧
      tx = landTx H (shieldSalt P note nonce) key notes ∧
      peer = notes ∧
      paid = lamports ∧
      ∃ (mem : Heap) (rec : SRec),
        recAt mem (mem rec.ret).1 = before ∧
        (List.range 22).map (spineWord mem (mem rec.ret).2) =
          [0#64, 0#64 - (lamports + fee), 0#64] ++
            (landTx H (shieldSalt P note nonce) key notes).words ++
            [nonce, slot] ++ key.words ++ inst.words ++ notes.words ++ [lamports] := by
  obtain ⟨mem, rec, pre, terms, ⟨_, notes, note, memo, account, inst', lamports, fee, nonce', slot',
    hpos, _, _, hsum, hpre, hpost, hspine⟩, hSpre, hSpost, _, hSouts⟩ := hsays
  have hbefore : pre = before := hSpre.symm.trans hgains.before
  have hcom : com = before := by rw [← hgains.after, hSpost, hpost, hbefore]
  have hword : ∀ j, j < 22 → S (nameWords + (outsAt + j)) =
      ([0#64, 0#64 - (lamports + fee), 0#64] ++
        (landTx H (shieldSalt P note nonce') account notes).words ++
        [nonce', slot'] ++ account.words ++ inst'.words ++ notes.words ++ [lamports]).getD j 0#64 := fun j hj => by
    rw [hSouts j hj]
    have hget : spineWord mem (mem rec.ret).2 j =
        ((List.range 22).map (spineWord mem (mem rec.ret).2)).getD j 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
    rw [hget, hspine]
  have hd0 : d0 = 0#64 - (lamports + fee) := by rw [← hgains.lamports, hword 1 (by decide)]; rfl
  have hd1 : d1' = 0#64 := by rw [← hgains.amount, hword 2 (by decide)]; rfl
  have hnonce_eq : nonce = nonce' := by rw [← hwhere.nonce, hword 7 (by decide)]; simp [Dg.words]
  have hslot_eq : slot = slot' := by rw [← hwhere.slot, hword 8 (by decide)]; simp [Dg.words]
  have hkey_eq : key = account := by
    rw [← hwhere.key]
    exact dgS_of_spine22 hSouts (k := 9) (by decide) ⟨hspine, by simp [Dg.words], by simp [Dg.words], by simp [Dg.words], by simp [Dg.words]⟩
  have hinst_eq : inst = inst' := by
    rw [← hwhere.inst]
    exact dgS_of_spine22 hSouts (k := 13) (by decide) ⟨hspine, by simp [Dg.words], by simp [Dg.words], by simp [Dg.words], by simp [Dg.words]⟩
  have htx_eq : tx = landTx H (shieldSalt P note nonce') account notes := by
    rw [← hwhere.tx]
    exact dgS_of_spine22 hSouts (k := 3) (by decide) ⟨hspine, by simp [Dg.words], by simp [Dg.words], by simp [Dg.words], by simp [Dg.words]⟩
  have hpeer_eq : peer = notes := by
    rw [← hpaired.peer]
    exact dgS_of_spine22 hSouts (k := 17) (by decide) ⟨hspine, by simp [Dg.words], by simp [Dg.words], by simp [Dg.words], by simp [Dg.words]⟩
  have hpaid_eq : paid = lamports := by
    rw [← hpaired.paid, hword 21 (by decide)]
    simp [Dg.words]
  refine ⟨notes, note, memo, lamports, fee, hpos, hsum, hbefore ▸ hpre, hcom, hd0, hd1,
    by rw [htx_eq, hnonce_eq, hkey_eq], hpeer_eq, hpaid_eq, mem, rec, hpost.trans hbefore, ?_⟩
  rw [hspine, ← hnonce_eq, ← hslot_eq, ← hkey_eq, ← hinst_eq]

/-- The two native changes balance with precisely the invoice fee.
The sum bound also rules out wrapping of the debit magnitude. -/
theorem NoteBoxSays.payment {H : Comp} {P : Permutation} {S : Nat → Word}
    {inst tx key com before peer : Dg} {d0 d1 nonce slot paid : Word}
    (says : NoteBoxSays H P S) (gains : Gains S before com Dg.zero d0 d1)
    (location : Where S tx key inst nonce slot) (paired : Paired S peer paid) :
    ∃ note memo fee, 0 < paid.toNat ∧ paid.toNat + fee.toNat < lim ∧
      before = stateCommit P peer note paid fee memo ∧ com = before ∧
      d0 = 0#64 - (paid + fee) ∧ d1 = 0#64 ∧ tx = landTx H (shieldSalt P note nonce) key peer ∧
      d0 + paid + fee = 0#64 := by
  obtain ⟨_, note, memo, _, fee, pos, small, pre, post, debit, other, tid, rfl, rfl, _⟩ :=
    noteBoxSays_extract says gains location paired
  refine ⟨note, memo, fee, pos, small, pre, post, debit, other, tid, ?_⟩
  rw [debit, BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **Backend soundness for `NoteBox` under `pairedKey`**:
any leg accepted by `provenBackend` under `pairedKey H (chain H [shape]) Dg.zero 0#64` either hits a hash
collision / constant, or leaves `before = com = stateCommit P notes note lamports fee memo`, debits
`-(lamports + fee)` native lamports (`0` of every other asset), binds `tx = landTx H (shieldSalt P note nonce) key notes`
and `inst`, AND opens a companion leg of `notes` in the same `tx`, `inst`, and `slot` receiving `+lamports` native
lamports and `0` of every other asset. -/
theorem noteBox_closing_sound {H : Comp} {Q : Asked} {P : Permutation}
    (nb : ¬ Book.Broken H Q) {shape inst tx key com before : Dg}
    {d0 a d1 nonce slot : Word}
    {Says : Dg → (Nat → Word) → Prop}
    (hshape : ∀ S, Says shape S → NoteBoxSays H P S)
    (hl : ChainIn H Q Dg.zero [shape])
    (hk : ChainIn H Q (pairedHead 0#64) (provenBlocks (chain H [shape]) Dg.zero))
    (h : (provenBackend H Q Says inst).leg (wide (pairedKey H (chain H [shape]) Dg.zero 0#64))
      (legSt tx key com d0 a d1 before nonce slot) () = true) :
    (∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = pairedHead 0#64 ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind)) ∨
      ∃ (notes note memo com₁ before₁ vk₁ : Dg) (lamports fee nonce₁ : Word),
        0 < lamports.toNat ∧
        lamports.toNat + fee.toNat < lim ∧
        before = stateCommit P notes note lamports fee memo ∧
        com = before ∧
        deltasOf d0 a d1 = deltasOf (0#64 - (lamports + fee)) 0#64 0#64 ∧
        tx = landTx H (shieldSalt P note nonce) key notes ∧
        ChainIn H Q Dg.zero (legOf tx notes com₁ lamports 0#64 0#64 before₁ vk₁ inst nonce₁ slot) := by
  rcases paired_leg nb hl hk h with hcol | ⟨name, hmem, S, d1', peer, com₁, before₁, vk₁, paid, nonce₁, hsays, hgains, hdeltas, hwhere, hpaired, hq₁⟩
  · exact .inl hcol
  · have hname : name = shape := List.mem_singleton.mp hmem
    subst hname
    obtain ⟨note, memo, fee, hpos, hsum, hpre, hcom, hd0, hd1, htx, _⟩ :=
      (hshape S hsays).payment hgains hwhere hpaired
    exact .inr ⟨peer, note, memo, com₁, before₁, vk₁, paid, fee, nonce₁,
      hpos, hsum, hpre, hcom, by rw [hdeltas, hd0, hd1], htx, hq₁⟩

/-- The exact verifier call, ordered claims and retained opening of the companion.
The descriptor's meaning is independent of locating the call in the closing walk. -/
structure Receipt (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap)
    (shape inst tx key com before : Dg) (d0 a d1 nonce slot : Word) (cs ls : List Dg)
    (base : Word) (peer : Dg) (paid : Word) : Prop where
  checked : Checked C mem base shape
  native : a = 0#64
  gains : Gains (outOf mem base) before com Dg.zero d0 d1
  location : Where (outOf mem base) tx key inst nonce slot
  paired : Paired (outOf mem base) peer paid
  kept : ∃ (post pre vk y : Dg) (n : Word) (l r : List Dg),
    cs = l ++ chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H [shape]) Dg.zero 0#64) inst nonce slot) :: y :: r ∧
    y ∈ ls ∧ y = chain H (legOf tx peer post paid 0#64 0#64 pre vk inst n slot) ∧
    ChainIn H Q Dg.zero (legOf tx peer post paid 0#64 0#64 pre vk inst n slot)

theorem noteBox_closing_receipt {H : Comp} {Q : Asked}
    (nb : ¬ Book.Broken H Q) {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S)
    (joined : Joined H Q ev Says ns)
    {pre inst left : Dg} {r : Word} (run : ClosingRun H Q C mem pre inst (chain H ns) r left)
    {cs ls : List Dg} (hcs : ChainIn H Q Dg.zero cs) (hcs_eq : chain H cs = (kidAt mem 0).claims)
    (hls : ChainIn H Q Dg.zero ls) (hls_eq : chain H ls = left)
    {shape tx key com before : Dg} {d0 a d1 nonce slot : Word}
    (hl : ChainIn H Q Dg.zero [shape])
    (hk : ChainIn H Q (pairedHead 0#64) (provenBlocks (chain H [shape]) Dg.zero))
    (hy_q : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before (pairedKey H (chain H [shape]) Dg.zero 0#64) inst nonce slot))
    (hmem : chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H [shape]) Dg.zero 0#64) inst nonce slot) ∈ cs)
    (hclosed : chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H [shape]) Dg.zero 0#64) inst nonce slot) ∉ ls) :
    (∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = pairedHead 0#64 ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind)) ∨
      ∃ base peer paid, Receipt H Q C mem shape inst tx key com before d0 a d1 nonce slot cs ls base peer paid := by
  rcases closingRun_paired_leaves_companion nb sound hns signed righted joined run hcs hcs_eq hls hls_eq hk hy_q hmem hclosed with
    hcol | ⟨y₁, preC, postC, hp, hcs_split, hy₁_ls⟩
  · exact .inl hcol
  · obtain ⟨tx', key', peer, com₁, before₁, vk₁, a', nonce', slot', paid, nonce₁, S,
      ⟨com', d0', d1', before', l', terms', base, name, ey, hy', hc', hl', hnm, hchk, rfl, hgains⟩, hwhere, hpaired, hy₁_eq, peer_q⟩ := hp
    have eqb := chain_eq nb hy_q hy' ey
    simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq, and_true] at eqb
    obtain ⟨rfl, rfl, rfl, hd, rfl, evk, _, hm⟩ := eqb
    cases hd; cases hm
    obtain ⟨rfl, rfl, rfl⟩ := pairedKey_inj nb hl hl' hk hc' evk
    have hname : name = shape := List.mem_singleton.mp hnm
    subst hname
    exact .inr ⟨base, peer, paid, hchk, rfl, hgains, hwhere, hpaired,
      com₁, before₁, vk₁, y₁, nonce₁, preC, postC, hcs_split, hy₁_ls, hy₁_eq, peer_q⟩

/-- **End-to-end 2-leg `ClosingRun` theorem for `NoteBox` (closes B1)**:
whenever an accepted `closingBook` run discharges a `NoteBox` claim `y₀` from the batch's claims `cs`
(so `y₀ ∈ cs` and `y₀ ∉ ls`, where `ls` are the claims left for L1), either a hash collision / constant
hit occurred, OR:
1. `y₀` debits `-(lamports + fee)` (`0 < lamports`, `lamports + fee < lim`, `0` other assets) with
   `before = com = stateCommit P notes note lamports fee memo`, `tx = landTx H (shieldSalt P note nonce) key notes`,
   and the exact ledger instance `inst`;
2. `cs` contains `y₀` immediately followed by the companion claim `y₁`;
3. `y₁ ∈ ls` (stays in `left` so L1 `claim_run::shielded` must verify it);
4. `y₁ = chain H (legOf tx notes com₁ lamports 0#64 0#64 before₁ vk₁ inst nonce₁ slot)` — a leg of `notes`
   in the exact same `tx`, `inst`, and `slot` receiving `+lamports` (`> 0`) native lamports and `0` of every other asset. -/
theorem noteBox_closing_run_leaves_notes_leg {H : Comp} {Q : Asked} {P : Permutation}
    (nb : ¬ Book.Broken H Q) {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S)
    (joined : Joined H Q ev Says ns)
    {pre inst left : Dg} {r : Word} (run : ClosingRun H Q C mem pre inst (chain H ns) r left)
    {cs ls : List Dg} (hcs : ChainIn H Q Dg.zero cs) (hcs_eq : chain H cs = (kidAt mem 0).claims)
    (hls : ChainIn H Q Dg.zero ls) (hls_eq : chain H ls = left)
    {shape tx key com before : Dg} {d0 a d1 nonce slot : Word}
    (hshape : ∀ S, Says shape S → NoteBoxSays H P S)
    (hl : ChainIn H Q Dg.zero [shape])
    (hk : ChainIn H Q (pairedHead 0#64) (provenBlocks (chain H [shape]) Dg.zero))
    (hy_q : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before (pairedKey H (chain H [shape]) Dg.zero 0#64) inst nonce slot))
    (hmem : chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H [shape]) Dg.zero 0#64) inst nonce slot) ∈ cs)
    (hclosed : chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H [shape]) Dg.zero 0#64) inst nonce slot) ∉ ls) :
    (∃ x y, Q x y ∧ (H x y = provenTail ∨ H x y = pairedHead 0#64 ∨ (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨ ∃ home kind, H x y = rightVk rightsPerm home kind)) ∨
      ∃ (notes note memo com₁ before₁ vk₁ y₁ : Dg) (lamports fee nonce₁ : Word) (preC postC : List Dg),
        0 < lamports.toNat ∧
        lamports.toNat + fee.toNat < lim ∧
        before = stateCommit P notes note lamports fee memo ∧
        com = before ∧
        d0 = 0#64 - (lamports + fee) ∧
        a = 0#64 ∧
        d1 = 0#64 ∧
        tx = landTx H (shieldSalt P note nonce) key notes ∧
        cs = preC ++ chain H (legOf tx key com d0 a d1 before (pairedKey H (chain H [shape]) Dg.zero 0#64) inst nonce slot) :: y₁ :: postC ∧
        y₁ ∈ ls ∧
        y₁ = chain H (legOf tx notes com₁ lamports 0#64 0#64 before₁ vk₁ inst nonce₁ slot) := by
  rcases noteBox_closing_receipt nb sound hns signed righted joined run hcs hcs_eq hls hls_eq hl hk hy_q hmem hclosed with
    hit | ⟨base, peer, paid, receipt⟩
  · exact .inl hit
  obtain ⟨note, memo, fee, pos, small, pre, post, debit, other, tid, _⟩ :=
    (hshape _ (sound _ _ receipt.checked)).payment receipt.gains receipt.location receipt.paired
  obtain ⟨post₁, pre₁, vk₁, y, n, l, rest, split, kept, leg, _⟩ := receipt.kept
  exact .inr ⟨peer, note, memo, post₁, pre₁, vk₁, y, paid, fee, n, l, rest,
    pos, small, pre, post, debit, receipt.native, other, tid, split, kept, leg⟩

/-! ## Negative / tooth refutation theorems -/

/-- **Zero-lamport refusal**: no accepted `NoteBoxRun` can drain a zero-lamport invoice. -/
theorem tooth_noteBox_zero_lamports_refused {H : Comp} {P : Permutation} {mem : Heap}
    {ret : Word} {preD termsD : Dg}
    (h : NoteBoxRun H P mem ret preD termsD) :
    ∃ (notes note memo : Dg) (lamports fee : Word),
      lamports ≠ 0#64 ∧ preD = stateCommit P notes note lamports fee memo := by
  obtain ⟨_, notes, note, memo, _, _, lamports, fee, _, _, hpos, _, _, _, hpre, _, _⟩ := h
  refine ⟨notes, note, memo, lamports, fee, ?_, hpre⟩
  intro hz
  rw [hz] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- **B1 attack refusal**: no negative native delta (such as a `Body::Pay` `-out` or `Body::Flow` `-fee`
drain with `0 < out < lim`) or zero native delta can match the positive `+lamports` companion leg required
by `noteBox_closing_run_leaves_notes_leg`. -/
theorem tooth_noteBox_b1_pay_leg_rejected {lamports out : Word}
    (hpos : 0 < lamports.toNat) (hlim : lamports.toNat < lim) (hout : out.toNat < lim) :
    lamports ≠ 0#64 - out := by
  intro heq
  have h1 : lamports.toNat = (0#64 - out).toNat := congrArg BitVec.toNat heq
  have hlim_val : lim = 2 ^ 62 := rfl
  rw [BitVec.toNat_sub] at h1
  by_cases hz : out.toNat = 0
  · simp [hz] at h1; omega
  · have hsub : (2 ^ 64 - out.toNat + 0) % 2 ^ 64 = 2 ^ 64 - out.toNat := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt]; omega
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    omega

/-- **State preimage injectivity**: mutating any field (`notes`, `note`, `lamports`, `fee`, or `memo`)
produces a distinct 34-word input to `twoBlocks P`, so any forgery requires a `Keccak-p[1600,12]`
collision. -/
theorem tooth_noteBox_state_blocks_inj {notes notes' note note' memo memo' : Dg} {lamports lamports' fee fee' : Word}
    (h : stateBlock1 notes note lamports fee memo ++ stateBlock2 memo =
         stateBlock1 notes' note' lamports' fee' memo' ++ stateBlock2 memo') :
    notes = notes' ∧ note = note' ∧ lamports = lamports' ∧ fee = fee' ∧ memo = memo' := by
  cases notes; cases notes'; cases note; cases note'; cases memo; cases memo'
  simp only [stateBlock1, stateBlock2, Dg.words, List.replicate, List.cons_append, List.nil_append,
    List.cons.injEq, true_and, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨by subst h1 h2 h3 h4; rfl, by subst h5 h6 h7 h8; rfl, h9, h10, by subst h11 h12 h13 h14; rfl⟩

/-- **Salt preimage injectivity**: mutating `note` or `nonce` produces a distinct 25-word input
to `P`, so substituting a different note or nonce requires a `Keccak-p[1600,12]` collision. -/
theorem tooth_noteBox_shield_block_inj {note note' : Dg} {nonce nonce' : Word}
    (h : shieldBlock note nonce = shieldBlock note' nonce') :
    note = note' ∧ nonce = nonce' := by
  cases note; cases note'
  simp only [shieldBlock, Dg.words, List.replicate, List.cons_append, List.nil_append,
    List.cons.injEq, true_and, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by subst h1 h2 h3 h4; rfl, h5⟩

#assert_std_axioms InvoiceRun.run entryM_invoice_bwp noteBox_invoice noteBox_closing_receipt NoteBoxSays.payment
#assert_std_axioms resultM_bwp entryM_bwp noteBox_book_sound noteBox_closing_sound
  noteBox_closing_run_leaves_notes_leg tooth_noteBox_zero_lamports_refused
  tooth_noteBox_b1_pay_leg_rejected tooth_noteBox_state_blocks_inj tooth_noteBox_shield_block_inj

end PanZk.Zkvm.SolanaSquared.NoteBox

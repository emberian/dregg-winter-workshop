import Dsig.Logic.WfsCompleteDefs

/-!
Completeness of the atom block and padding of the well-founded model circuit.
A row of the rule table records both kinds of support independently. The two
lookup addresses choose such rows only for the atoms that require support.
Every lookup is still performed, so even the empty program needs a valid address.
-/

namespace Dsig.Logic.WfsDualRank

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false

namespace CircuitProof

variable {P : GroundProgram} {t f : AtomSet} {sigma ellS : Nat → BitVec 64}

/-- A missing support uses the valid address zero. -/
private def support (P : GroundProgram) (valid : GroundRule → Bool) (a : Nat) : Nat :=
  let i := P.rules.findIdx (fun r => r.head == a && valid r)
  if i < P.rules.length then i else 0

private theorem support_bound (P : GroundProgram) (valid : GroundRule → Bool) (a : Nat) :
    support P valid a < max 1 P.rules.length := by
  unfold support
  dsimp
  split <;> omega

private theorem support_spec {valid : GroundRule → Bool} {a : Nat}
    (h : ∃ r ∈ P.rules, r.head = a ∧ valid r = true) :
    ∃ r, P.rules[support P valid a]? = some r ∧ r.head = a ∧ valid r = true := by
  let test := fun r : GroundRule => r.head == a && valid r
  have hi : P.rules.findIdx test < P.rules.length :=
    List.findIdx_lt_length_of_exists (by simpa [test] using h)
  have hv : test P.rules[P.rules.findIdx test] := List.findIdx_getElem
  have hs : support P valid a = P.rules.findIdx test := ite_eq_left hi
  rw [hs]
  exact ⟨_, List.getElem?_eq_getElem hi, by simpa [test] using hv⟩

private def summary (P : GroundProgram) (t f : AtomSet) (sigma ellS : Nat → BitVec 64) (i : Nat) :
    BitVec 64 :=
  match P.rules[i]? with
  | some r => packRuleSummary r.head (validT t f sigma r) (validS t f ellS r)
  | none => 0#64

private theorem summary_T (hc : DualRankCert P t f sigma ellS) {a : Nat} (ht : t a = true) :
    ∃ vs, summary P t f sigma ellS (support P (validT t f sigma) a) = packRuleSummary a true vs := by
  have hex : ∃ r ∈ P.rules, r.head = a ∧ validT t f sigma r = true := by
    obtain ⟨r,hr,he,hp,hn⟩ := hc.t_rank a ht
    refine ⟨r,hr,he,?_⟩
    simp only [validT, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, he]
    constructor
    · intro b hb
      obtain ⟨htb, c, hbc, hc1⟩ := hp b hb
      exact ⟨htb, (borrow64Eq_lt_iff hbc).1 hc1⟩
    · intro b hb
      obtain ⟨hfb, c, hbc, hc1⟩ := hn b hb
      exact ⟨hfb, (borrow64Eq_lt_iff hbc).1 hc1⟩
  obtain ⟨r,hr,he,hv⟩ := support_spec hex
  exact ⟨validS t f ellS r, by simp [summary, hr, he, hv]⟩

private theorem summary_S (hc : DualRankCert P t f sigma ellS) {a : Nat} (ha : a < P.numAtoms)
    (hf : f a = false) :
    ∃ vt, summary P t f sigma ellS (support P (validS t f ellS) a) = packRuleSummary a vt true := by
  have hex : ∃ r ∈ P.rules, r.head = a ∧ validS t f ellS r = true := by
    obtain ⟨r,hr,he,hn,hp⟩ := hc.s_rank a ha hf
    refine ⟨r,hr,he,?_⟩
    simp only [validS, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, he]
    refine ⟨hn, ?_⟩
    intro b hb
    obtain ⟨hfb, c, hbc, hc1⟩ := hp b hb
    exact ⟨hfb, (borrow64Eq_lt_iff hbc).1 hc1⟩
  obtain ⟨r,hr,he,hv⟩ := support_spec hex
  exact ⟨validT t f sigma r, by simp [summary, hr, he, hv]⟩

private def mask (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0#64

private def column (P : GroundProgram) (t f : AtomSet) (sigma ellS : Nat → BitVec 64)
    (a : Nat) : Nat → BitVec 64
  | 0 => bitW (t a)
  | 1 => bitW (f a)
  | 2 => sigma a
  | 3 => ellS a
  | 4 => mask (t a)
  | 5 => mask (f a)
  | 6 => BitVec.ofNat 64 (support P (validT t f sigma) a)
  | 7 => summary P t f sigma ellS (support P (validT t f sigma) a)
  | 8 => BitVec.ofNat 64 (support P (validS t f ellS) a)
  | _ => summary P t f sigma ellS (support P (validS t f ellS) a)

/-- The atom and rule tables occupy disjoint initial intervals. -/
def initial (P : GroundProgram) (t f : AtomSet) (sigma ellS : Nat → BitVec 64) (i : Nat) :
    BitVec 64 :=
  if i < ruleArenaOff P then column P t f sigma ellS (i / ATOM_STRIDE) (i % ATOM_STRIDE)
  else summary P t f sigma ellS (i - ruleArenaOff P)

private theorem initial_atom {a j : Nat} (ha : a < P.numAtoms) (hj : j < ATOM_STRIDE) :
    initial P t f sigma ellS (ATOM_STRIDE * a + j) = column P t f sigma ellS a j := by
  unfold initial ruleArenaOff ATOM_STRIDE
  unfold ATOM_STRIDE at hj
  rw [ite_eq_left (by omega), show (10 * a + j) / 10 = a by omega, show (10 * a + j) % 10 = j by omega]

private theorem initial_arena (i : Nat) :
    initial P t f sigma ellS (ruleArenaOff P + i) = summary P t f sigma ellS i := by
  rw [initial, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem initial_spec (P : GroundProgram) (t f : AtomSet) (sigma ellS : Nat → BitVec 64) :
    PrefixData P t f sigma ellS (initial P t f sigma ellS) := by
  constructor
  · intro a ha
    exact ⟨initial_atom ha (j := 0) (by decide), initial_atom ha (j := 1) (by decide),
      initial_atom ha (j := 2) (by decide), initial_atom ha (j := 3) (by decide)⟩
  · intro r i hri
    simp [initial_arena, summary, List.mk_mem_zipIdx_iff_getElem?.mp hri]

/-- All constraints other than the flat per-rule rows read only this interval. -/
def Preserves (P : GroundProgram) (t f : AtomSet) (sigma ellS : Nat → BitVec 64)
    (w : Nat → BitVec 64) : Prop :=
  ∀ i < ruleArenaOff P + ruleArenaLen P, w i = initial P t f sigma ellS i

variable {w : Nat → BitVec 64}

private theorem Preserves.atom (hp : Preserves P t f sigma ellS w) {a : Nat} (ha : a < P.numAtoms)
    (j : Nat) (hj : j < ATOM_STRIDE) : w (ATOM_STRIDE * a + j) = column P t f sigma ellS a j := by
  apply Eq.trans (hp _ ?_) (initial_atom ha hj)
  unfold ruleArenaOff ATOM_STRIDE
  unfold ATOM_STRIDE at hj
  omega

private theorem Preserves.arena (hp : Preserves P t f sigma ellS w) {i : Nat} (hi : i < ruleArenaLen P) :
    w (ruleArenaOff P + i) = summary P t f sigma ellS i :=
  (hp _ (Nat.add_lt_add_left hi _)).trans (initial_arena i)

theorem Preserves.ranks (hp : Preserves P t f sigma ellS w) (a : Nat) (ha : a < P.numAtoms) :
    w (atomSigma a) = sigma a ∧ w (atomEllS a) = ellS a :=
  ⟨hp.atom ha 2 (by decide), hp.atom ha 3 (by decide)⟩

theorem Preserves.public (hp : Preserves P t f sigma ellS w)
    (hwf : P.WF) (hc : DualRankCert P t f sigma ellS) :
    wfsPubIo P = (wfsPubIoWords P).map w := by
  obtain ⟨ht, hf⟩ := dualRank_sound hwf hc
  simp only [wfsPubIo, wfsPubIoWords, List.map_flatMap, List.map_cons, List.map_nil]
  suffices ∀ l : List Nat, (∀ a ∈ l, a < P.numAtoms) →
      (l.flatMap fun a => [bitW (wfsT P a), bitW (wfsF P a)]) =
        l.flatMap (fun a => [w (atomT a), w (atomF a)]) from
    this _ (fun _ h => List.mem_range.mp h)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have ha := h a List.mem_cons_self
    have ht' : w (atomT a) = bitW (t a) := hp.atom ha 0 (by decide)
    have hf' : w (atomF a) = bitW (f a) := hp.atom ha 1 (by decide)
    simp only [List.flatMap_cons, ht', hf', ht a, hf a, ih (fun b hb => h _ (List.mem_cons_of_mem a hb))]

/- The two flags occupy bits 32 and 33. Shifting left by 32 drops both. -/
private theorem pack_head (a : Nat) (vt vs : Bool) :
    packRuleSummary a vt vs <<< 32 = BitVec.ofNat 64 a <<< 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 32
  · simp [h]
  · simp [packRuleSummary, h, show i - 32 < 32 by omega, show i - 32 < 33 by omega]

private theorem pack_t {a : Nat} (ha : a < 2^32) (vs : Bool) :
    1#64 &&& ((packRuleSummary a true vs >>> 32) ^^^ 1#64) = 0#64 := by
  rw [BitVec.and_comm, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  have h : (BitVec.ofNat 64 a).getLsbD 32 = false := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    simp [Nat.div_eq_of_lt ha]
  have h' : (BitVec.ofNat 64 a)[32] = false := h
  simp [packRuleSummary, h']

private theorem pack_s {a : Nat} (ha : a < 2^32) (vt : Bool) :
    1#64 &&& ((packRuleSummary a vt true >>> 33) ^^^ 1#64) = 0#64 := by
  rw [BitVec.and_comm, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  have h : (BitVec.ofNat 64 a).getLsbD 33 = false := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    simp [Nat.div_eq_of_lt (show a < 2^33 by omega)]
  have h' : (BitVec.ofNat 64 a)[33] = false := h
  cases vt <;> simp [packRuleSummary, h']

private theorem bit_mask {v : Nat → BitVec 64} {k m : Nat} {b : Bool} (hk : v k = bitW b)
    (hm : v m = mask b) : (bit0ToMaskRow k m).Sat v := by
  simp only [bit0ToMaskRow, SlabAndRow.Sat, eval_xor, eval_shift, eval_word, hk, hm]
  cases b <;> decide

private theorem Preserves.view (hp : Preserves P t f sigma ellS w) {a : Nat} (ha : a < P.numAtoms) :
    (∀ j < ATOM_STRIDE, (atomUniformBlock P).view a w j = column P t f sigma ellS a j) ∧
    (atomUniformBlock P).view a w ATOM_STRIDE = BitVec.ofNat 64 a := by
  constructor
  · intro j hj
    apply Eq.trans _ (hp.atom ha j hj)
    simp only [UniformRowBlock.view, atomUniformBlock]
    rw [List.getElem?_append_left (by simp [hj]), List.getElem?_map, List.getElem?_range hj]
    simp [BlockRef.value, Nat.add_comm, Nat.mul_comm]
  · simp only [UniformRowBlock.view, atomUniformBlock]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self]
    simp [BlockRef.value]

private theorem Preserves.lookup (hp : Preserves P t f sigma ellS w) (hm : P.rules.length < 2^32)
    {v : Nat → BitVec 64} {adr val i : Nat} (hi : i < max 1 P.rules.length)
    (ha : v adr = BitVec.ofNat 64 i) (hs : v val = summary P t f sigma ellS i) :
    (ShoutReadRow.mk 0 (SlabLin.word adr) [SlabLin.word val]).SatIn
      (emitWfsDualRankCircuit P).shoutTables v w := by
  have hi64 : i < 2^64 := by omega
  have hi' : i < ruleArenaLen P := Nat.lt_of_lt_of_le hi (natLog2CeilPos_spec (by omega)).2
  have hadr : ((SlabLin.word adr).eval v).toNat = i := by
    rw [eval_word, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  refine ⟨⟨ruleAddrBits P, 1, .witnessSlice (ruleArenaOff P)⟩, rfl, rfl, ?_, ?_⟩
  · exact hadr.symm ▸ hi'
  · intro j hj
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst j
    change (SlabLin.word val).eval v = w (ruleArenaOff P + ((SlabLin.word adr).eval v).toNat * 1 + 0)
    rw [eval_word, hs, hadr, Nat.mul_one, Nat.add_zero, hp.arena hi']

theorem Preserves.block (hp : Preserves P t f sigma ellS w) (hwf : P.WF)
    (hm : P.rules.length < 2^32) (hc : DualRankCert P t f sigma ellS) :
    (atomUniformBlock P).Sat (emitWfsDualRankCircuit P).shoutTables w := by
  intro a ha
  change a < P.numAtoms at ha
  have ha32 := Nat.lt_trans ha hwf.2.1
  obtain ⟨hv, hidx⟩ := hp.view ha
  let v := (atomUniformBlock P).view a w
  have h0 : v 0 = bitW (t a) := hv 0 (by decide)
  have h1 : v 1 = bitW (f a) := hv 1 (by decide)
  have h4 : v 4 = mask (t a) := hv 4 (by decide)
  have h5 : v 5 = mask (f a) := hv 5 (by decide)
  have h6 : v 6 = BitVec.ofNat 64 (support P (validT t f sigma) a) := hv 6 (by decide)
  have h7 : v 7 = summary P t f sigma ellS (support P (validT t f sigma) a) := hv 7 (by decide)
  have h8 : v 8 = BitVec.ofNat 64 (support P (validS t f ellS) a) := hv 8 (by decide)
  have h9 : v 9 = summary P t f sigma ellS (support P (validS t f ellS) a) := hv 9 (by decide)
  have h10 : v 10 = BitVec.ofNat 64 a := hidx
  constructor
  · change ∀ row ∈ (atomUniformBlock P).templateAndRows, row.Sat v
    simp only [atomUniformBlock, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, bit_mask h0 h4, bit_mask h1 h5, ?_, ?_, ?_, ?_⟩
    all_goals simp only [andZero_sat_iff, eval_word, eval_not, eval_const, eval_xor, eval_shift,
      eval_sll 32 _ (by decide), eval_srl 32 _ (by decide), eval_srl 33 _ (by decide),
      show (32 : UInt8).toNat = 32 from rfl, show (33 : UInt8).toNat = 33 from rfl,
      h0, h1, h4, h5, h7, h9, h10]
    · cases t a <;> decide
    · cases f a <;> decide
    · have hd := hc.disjoint a ha
      cases ht : t a <;> cases hf : f a <;> first | decide | exact False.elim (hd ⟨ht, hf⟩)
    · cases ht : t a
      · exact BitVec.zero_and
      · obtain ⟨vs, h⟩ := summary_T hc ht
        rw [h, pack_head, BitVec.xor_self, BitVec.and_zero]
    · cases ht : t a
      · exact BitVec.zero_and
      · obtain ⟨vs, h⟩ := summary_T hc ht
        rw [h]
        exact pack_t ha32 vs
    · cases hf : f a
      · obtain ⟨vt, h⟩ := summary_S hc ha hf
        rw [h, pack_head, BitVec.xor_self, BitVec.and_zero]
      · exact BitVec.zero_and
    · cases hf : f a
      · obtain ⟨vt, h⟩ := summary_S hc ha hf
        rw [h]
        exact pack_s ha32 vt
      · exact BitVec.zero_and
  · simp only [atomUniformBlock, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hp.lookup hm (support_bound _ _ _) h6 h7, hp.lookup hm (support_bound _ _ _) h8 h9⟩

theorem Preserves.pad (hp : Preserves P t f sigma ellS w)
    {st : RuleEmitState} (hs : ∀ row ∈ st.rows, row.Sat w) :
    ∀ row ∈ (emitArenaPadRows (ruleArenaOff P) P.rules.length (ruleArenaLen P) st).rows, row.Sat w := by
  unfold emitArenaPadRows
  generalize hl : List.range (ruleArenaLen P - P.rules.length) = l
  have hlim : ∀ k ∈ l, k < ruleArenaLen P - P.rules.length := by
    rw [← hl]
    exact fun _ hk => List.mem_range.mp hk
  clear hl
  induction l generalizing st with
  | nil => exact hs
  | cons k ks ih =>
    have hk := hlim k List.mem_cons_self
    apply ih _ (fun _ h => hlim _ (List.mem_cons_of_mem k h))
    simp only [RuleEmitState.push, forall_mem_append', forall_mem_singleton', eqLin_sat_iff,
      eval_word, eval_zero, Nat.add_assoc]
    refine ⟨hs, ?_⟩
    rw [hp.arena (show P.rules.length + k < ruleArenaLen P by omega)]
    simp [summary]

end CircuitProof

end Dsig.Logic.WfsDualRank

import PanZk.Zkvm.TransparentOpeningField

/-! # The opening's field half: the final evaluation from its chain's run

`TransparentOpeningSound.Obligations` assumed that the advice cell the sum-check's end reads as the
final evaluation (`pfcOf + advLay.fe`) holds `BinPcsVerify.finalEvalOf`: the final polynomial's
`2 ^ finalVars` low coefficients read as a multilinear's monomial coefficients, evaluated at the
tail coins. The final evaluation region (`SemVmQueryPhase.feSrc`, its body `feProg`, `feSrc_eq`)
checks it as a chain of lanes, lane `b` for each block of `2 ^ m` coefficients (`m = fd.fm`): it
reads the block from the arena, folds it by the first `m` tail coins in the monomial basis (`s 2j +
r s (2j+1)`, `mfold`), multiplies by the monomial of `b` in the remaining coins (a factor `r_t`
for each set bit, `mono`), adds the product to the sum carried from the lane before and calls the
next lane with it (`SP.callNext`); the last lane checks the sum against the advice cell
(`tri_feProg`). Along the chain (`SpTri.region_ind`) the carried sum of lane `b` is the sum of the
blocks before it, so the advice is the sum of all blocks (`fe_chain`), which is the monomial
evaluation (`feSum_eq`), which is `finalEvalOf` (`BinPcsVerifyEval.finalEvalOf_eq_monoSum`).
`obligations_fe` proves it from the derivation. -/

namespace PanZk.Zkvm.TransparentOpeningFe

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open PanZk.Zkvm.TransparentOpeningField (tri_extAdd tri_chunks tri_addC tri_streamExt1 mono_ext getD_mem
  streamExt_grows extW_shift tri_pure_bind)
open Dsig.BinField (BinExt320)
open Dsig.Piop (CommRingOps LawfulCommRing)
open PanZk.Zkvm.TransparentReplay (cellWord)
open Dsig.Spine.BinPcsVerifyEval (mono rsum_blocks rsum_congr' rsum_mul')
open Dsig.Crypto.RingSwitchSubfield (rsum)

set_option autoImplicit false

/-! ## The monomial evaluation by blocks -/

/-- One fold of monomial coefficients by `r`: `s (2 j) + r s (2 j + 1)`. -/
def mstep (r : BinExt320) (s : Nat → BinExt320) : Nat → BinExt320 := fun j =>
  CommRingOps.add (s (2 * j)) (CommRingOps.mul r (s (2 * j + 1)))

/-- The table after folding by each coordinate of `rs` in turn. -/
def mfold : List BinExt320 → (Nat → BinExt320) → Nat → BinExt320
  | [], s => s
  | r :: rs, s => mfold rs (mstep r s)

theorem mfold_append (r : BinExt320) : ∀ (rs : List BinExt320) (s : Nat → BinExt320),
    mfold (rs ++ [r]) s = mstep r (mfold rs s)
  | [], _ => rfl
  | r' :: rs, s => mfold_append r rs (mstep r' s)

theorem rsum_two (f : Nat → BinExt320) (N : Nat) :
    rsum (2 * N) f = rsum N fun y => CommRingOps.add (f (2 * y)) (f (2 * y + 1)) := by
  rw [rsum_blocks f 2 N]
  refine rsum_congr' N fun y _ => ?_
  show CommRingOps.add (CommRingOps.add CommRingOps.zero (f (2 * y + 0))) (f (2 * y + 1)) = _
  rw [LawfulCommRing.zero_add, Nat.add_zero]

/-- **The monomial fold is the monomial sum**: folding `s` by `rs` gives, at `0`,
`Σ_{y < 2^|rs|} s y Π_{i ∈ y} rs_i`. -/
theorem mfold_eq : ∀ (rs : List BinExt320) (s : Nat → BinExt320),
    mfold rs s 0 = rsum (2 ^ rs.length) fun y => CommRingOps.mul (s y) (mono rs y)
  | [], s => by
    show s 0 = CommRingOps.add CommRingOps.zero (CommRingOps.mul (s 0) CommRingOps.one)
    rw [LawfulCommRing.mul_one, LawfulCommRing.zero_add]
  | r :: rs, s => by
    rw [mfold, mfold_eq rs, List.length_cons, Nat.pow_succ, Nat.mul_comm, rsum_two]
    refine rsum_congr' _ fun y _ => ?_
    simp only [mstep, mono, show (2 * y) % 2 = 0 by omega, show (2 * y) / 2 = y by omega,
      show (2 * y + 1) % 2 = 1 by omega, show (2 * y + 1) / 2 = y by omega, Nat.zero_ne_one, ite_false, ite_true]
    field_alg

/-- The monomial of `j + 2^|lo| b` in `lo ++ hi` is the monomial of `j` in `lo` times that of `b`
in `hi`. -/
theorem mono_split (hi : List BinExt320) : ∀ (lo : List BinExt320) (j b : Nat), j < 2 ^ lo.length →
    mono (lo ++ hi) (j + 2 ^ lo.length * b) = CommRingOps.mul (mono lo j) (mono hi b)
  | [], j, b, hj => by
    have : j = 0 := by simp at hj; omega
    subst this
    simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    show _ = CommRingOps.mul CommRingOps.one _
    rw [LawfulCommRing.one_mul]
  | r :: lo, j, b, hj => by
    simp only [List.cons_append, mono, List.length_cons]
    have e : 2 ^ (lo.length + 1) * b = 2 * (2 ^ lo.length * b) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ lo.length) 2, Nat.mul_assoc]
    generalize hc : 2 ^ lo.length * b = c at e
    rw [e, show (j + 2 * c) % 2 = j % 2 by omega, show (j + 2 * c) / 2 = j / 2 + c by omega, ← hc,
      mono_split hi lo (j / 2) b (by rw [List.length_cons, Nat.pow_succ] at hj; omega)]
    field_alg

/-- **Blocks of the monomial sum.** Summing over the blocks `b` of `2^|lo|` coefficients the
block's fold by `lo` times the monomial of `b` in `hi` is the monomial sum over `lo ++ hi`. -/
theorem feSum_eq (c : Nat → BinExt320) (lo hi : List BinExt320) :
    rsum (2 ^ hi.length) (fun b => CommRingOps.mul (mfold lo (fun j => c (2 ^ lo.length * b + j)) 0) (mono hi b)) =
      rsum (2 ^ (lo.length + hi.length)) (fun y => CommRingOps.mul (c y) (mono (lo ++ hi) y)) := by
  rw [Nat.pow_add, rsum_blocks]
  refine rsum_congr' _ fun b _ => ?_
  rw [mfold_eq, LawfulCommRing.mul_comm, ← rsum_mul']
  refine rsum_congr' _ fun j hj => ?_
  rw [show 2 ^ lo.length * b + j = j + 2 ^ lo.length * b by omega, mono_split hi lo j b hj]
  field_alg

#assert_std_axioms mfold_append rsum_two mfold_eq mono_split feSum_eq

/-! ## Field values and their limbs -/

open PanZk.Zkvm.BinExtVole (limbOf limbOf_ofWords_0 limbOf_ofWords_1 limbOf_ofWords_2 limbOf_ofWords_3
  limbOf_ofWords_4 coord ext_coord)

theorem limbOf_lt (x : BinExt320) (l : Nat) : limbOf x l < 2 ^ 64 := (x.1.getD l CommRingOps.zero).isLt

/-- A field value is the field value of its five limbs. -/
theorem ofWords_limbOf (x : BinExt320) :
    BinExt320.ofWords (limbOf x 0) (limbOf x 1) (limbOf x 2) (limbOf x 3) (limbOf x 4) = x := by
  apply ext_coord
  intro c hc
  unfold coord
  obtain h | h | h | h | h : c / 64 = 0 ∨ c / 64 = 1 ∨ c / 64 = 2 ∨ c / 64 = 3 ∨ c / 64 = 4 := by omega
  · rw [h, limbOf_ofWords_0, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_1, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_2, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_3, Nat.mod_eq_of_lt (limbOf_lt _ _)]
  · rw [h, limbOf_ofWords_4, Nat.mod_eq_of_lt (limbOf_lt _ _)]

theorem limbs_getD_toNat (x : BinExt320) (k : Nat) (hk : k < 5) : ((limbs x).getD k 0#64).toNat = limbOf x k := by
  rw [PanZk.Zkvm.TransparentOpeningField.limbs_getD x k hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limbOf_lt _ _)]

/-- The field value of a field value's limb words is the field value. -/
theorem ofW_limbs (x : BinExt320) (l : List (BitVec 64)) : ofW (limbs x ++ l) = x := by
  have g : ∀ k < 5, (limbs x ++ l).getD k 0#64 = (limbs x).getD k 0#64 := fun k hk =>
    getD_append_lt _ _ _ _ (by simp [limbs]; omega)
  unfold ofW
  rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide),
    limbs_getD_toNat x 0 (by decide), limbs_getD_toNat x 1 (by decide), limbs_getD_toNat x 2 (by decide),
    limbs_getD_toNat x 3 (by decide), limbs_getD_toNat x 4 (by decide), ofWords_limbOf]

/-- An advice cell whose five words are a field value's limbs holds the field value. -/
theorem advVal_of_limbs (heap : BitVec 64 → BitVec 64 × BitVec 64) (a : BitVec 64) (x : BinExt320)
    (h : ∀ k < 5, cellWord heap a k = (limbs x).getD k 0#64) : advVal heap a = x := by
  unfold advVal
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    limbs_getD_toNat x 0 (by decide), limbs_getD_toNat x 1 (by decide), limbs_getD_toNat x 2 (by decide),
    limbs_getD_toNat x 3 (by decide), limbs_getD_toNat x 4 (by decide), ofWords_limbOf]

theorem limbs_length (x : BinExt320) : (limbs x).length = 5 := by simp [limbs]

#assert_std_axioms limbOf_lt ofWords_limbOf limbs_getD_toNat ofW_limbs advVal_of_limbs limbs_length

/-! ## Rules for the lane's operations -/

section Rules

variable (E : Env)

theorem tri_and (P : Nat → Nat → Prop) (x y : Nat) :
    Tri E P (SP.and x y) (fun a n e => P a e ∧ n = a + 1 ∧ (x < a → y < a → E.w a = E.w x &&& E.w y)) :=
  tri_emit E (.and x y) rfl rfl P

theorem tri_not (P : Nat → Nat → Prop) (x : Nat) :
    Tri E P (SP.not x) (fun a n e => P a e ∧ n = a + 1 ∧ (x < a → E.w a = ~~~E.w x)) :=
  tri_emit E (.not x) rfl rfl P

theorem tri_ltu (P : Nat → Nat → Prop) (x y : Nat) :
    Tri E P (SP.ltu x y) (fun a n e => P a e ∧ n = a + 1 ∧
      (x < a → y < a → E.w a = maskOf (decide ((E.w x).toNat < (E.w y).toNat)))) :=
  tri_emit E (.ltu x y) rfl rfl P

/-- The carried words `l` are the value ids `2 + k`. -/
theorem tri_carryIns (P : Nat → Nat → Prop) : ∀ l : List Nat,
    Tri E P (l.mapM fun k => SP.carryIn k) (fun xs n e => P n e ∧ xs = l.map (2 + ·))
  | [] => tri_ret E [] fun _ _ h => ⟨h, rfl⟩
  | k :: l => by
    rw [List.mapM_cons]
    refine tri_pure_bind E ?_
    exact tri_bind E (tri_carryIns P l) fun xs => tri_ret E _ fun n e ⟨h, hx⟩ => ⟨h, by rw [hx]; rfl⟩

theorem getLsbD_and_one (x : BitVec 64) (i : Nat) :
    ((x >>> i) &&& 1#64).toNat = if x.getLsbD i then 1 else 0 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.getLsbD, Nat.testBit, BitVec.toNat_ofNat,
    Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat >>> i) with h | h <;> simp [h]

/-- **`bitE`**: bit `i` of a word as the field's `0` or `1`. -/
theorem tri_bitE (R : Nat → Nat → Prop) (hR : Mono R) (x i : Nat) (hi : i < 64) :
    Tri E (fun n e => R n e ∧ x < n) (bitE x i)
      (fun y n e => R n e ∧ y < e ∧ E.x y = if (E.w x).getLsbD i then CommRingOps.one else CommRingOps.zero) := by
  unfold bitE
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  let K : Nat → Nat → Prop := fun n e => R n e ∧ x < n ∧ z < n ∧ one < n ∧ E.w z = 0#64 ∧ E.w one = 1#64
  have hK : Mono K := fun n e n' e' hn he ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨hR n e n' e' hn he h1, by omega, by omega, by omega, h5, h6⟩
  refine tri_conseq E (P := K) ?_ (fun n e ⟨⟨⟨hRz, hxz⟩, hz1, hwz⟩, hn, hw1⟩ =>
    ⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hRz, by omega, by omega, by omega, hwz, hw1⟩) fun _ _ _ h => h
  have hcont : ∀ s, Tri E (fun n e => K n e ∧ s < n ∧ E.w s = E.w x >>> i)
      (SP.and s one >>= fun b => SP.extFromWords [b, z, z, z, z])
      (fun y n e => R n e ∧ y < e ∧ E.x y = if (E.w x).getLsbD i then CommRingOps.one else CommRingOps.zero) := by
    intro s
    refine tri_bind E (tri_and E _ s one) fun b => ?_
    refine tri_conseq E (tri_extFromWords E _ [b, z, z, z, z]) (fun _ _ h => h)
      fun y n e ⟨⟨⟨⟨hRb, hxb, hzb, hob, hwz, hwo⟩, hs, hsw⟩, hn, hbw⟩, he, hx⟩ =>
        ⟨hR _ _ _ _ (by omega) (by omega) hRb, by omega, ?_⟩
    rw [hx (by simp; omega)]
    simp only [ofW, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, hwz,
      hbw hs hob, hsw, hwo, getLsbD_and_one]
    cases (E.w x).getLsbD i
    · decide
    · decide
  dsimp only
  refine tri_ite E (i = 0) (fun h0 => ?_) fun h0 => ?_
  · subst h0
    exact tri_pure_bind E (tri_conseq E (hcont x) (fun n e h => ⟨h, h.2.1, by simp⟩) fun _ _ _ h => h)
  · refine tri_bind E (tri_conseq E (tri_shift E _ x _) (fun _ _ h => h) fun a n e ⟨hK', hn, hw⟩ =>
      (⟨hK a e n e (by omega) (Nat.le_refl _) hK', by omega, ?_⟩ : K n e ∧ a < n ∧ E.w a = E.w x >>> i)) hcont
    rw [hw hK'.2.1]
    have : (Nat.toUInt8 i).toNat = i := by simp; omega
    simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, this, show ¬ i ≥ 64 by omega, ite_false]

/-- Field values read from the arena words `g t`, `t ∈ l`, under the constant `1`. -/
theorem tri_streamExts (R : Nat → Nat → Prop) (hR : Mono R) (one : Nat) (g : Nat → Nat)
    (hone : ∀ n e, R n e → one < n ∧ E.w one = 1#64) : ∀ l : List Nat,
    Tri E R (l.mapM fun t => streamExt one (g t))
      (fun xs n e => R n e ∧ xs.length = l.length ∧ (∀ y ∈ xs, y < e) ∧
        ∀ k (hk : k < l.length), E.x (xs.getD k 0) = extW (heapStream E.heap 0#64) (g l[k]))
  | [] => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hy => absurd hy List.not_mem_nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | t :: l => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_streamExt1 E R hR one (g t) hone) fun x => ?_
    have hm := mono_ext hR x (E.x x = extW (heapStream E.heap 0#64) (g t))
    refine tri_bind E (tri_streamExts _ hm one g (fun n e h => hone n e h.1) l) fun xs => ?_
    refine tri_ret E _ fun n e ⟨⟨hR', hx, hxv⟩, hl, hxs, hk⟩ => ⟨hR', by simp [hl], fun y hy => ?_, fun k hk' => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hxs y hy
    · cases k with
      | zero => exact hxv
      | succ k => exact hk k (by simp at hk'; omega)

/-- **`valBad`**, enabled: a clear result means the advice cell at `c` holds `f`'s value. -/
theorem tri_valBad (R : Nat → Nat → Prop) (hR : Mono R) (en c f : Nat) (hen : (E.w en).getLsbD 0 = true) :
    Tri E (fun n e => R n e ∧ en < n ∧ c < n ∧ f < e) (valBad en c f)
      (fun b n e => R n e ∧ b < n ∧ ((E.w b).getLsbD 0 = false → advVal E.heap (E.w c) = E.x f)) := by
  unfold valBad
  refine tri_bind E (tri_conseq E (tri_frame E (tri_readCells E en c 3 hen) (fun n e => R n e ∧ f < e)
    (fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hR n e n' e' hn he h1, by omega⟩))
    (fun n e ⟨h, h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h, h3⟩) fun _ _ _ h => h) fun ws => ?_
  refine tri_bind E (tri_extToWords E _ f) fun fw => ?_
  let F : Nat → Nat → Prop := fun n e => R n e ∧ (∀ m < 6, E.w (ws.getD m 0) = cellWord E.heap (E.w c) m) ∧
    ws.length = 6 ∧ ∃ a, fw = [a, a + 1, a + 2, a + 3, a + 4] ∧ ∀ k < 5, E.w (a + k) = (limbs (E.x f)).getD k 0#64
  have hF : Mono F := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hR n e n' e' hn he h1, h2⟩
  refine tri_conseq E (tri_frame E (tri_neqWords E (ws.take 5) fw) F hF)
    (fun n e ⟨a, ⟨⟨_, _, hl, hws, hw⟩, hRn, hf⟩, hfw, hn, hlim⟩ => ⟨fun x hx => ?_,
      hR _ _ _ _ (by omega) (Nat.le_refl _) hRn, hw, hl, a, hfw, hlim hf⟩)
    fun b n e ⟨⟨hb, hcl⟩, hRn, hw, hl, a, hfw, hlim⟩ => ⟨hRn, hb, fun h0 => advVal_of_limbs _ _ _ fun k hk => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · have := hws x (List.mem_of_mem_take hx); omega
    · rw [hfw] at hx; simp at hx; omega
  · have hlen : k < ((ws.take 5).zip fw).length := by simp [hl, hfw]; omega
    have hmem := List.getElem_mem hlen
    rw [List.getElem_zip] at hmem
    have := hcl h0 _ hmem
    rw [← hw k (by omega), ← hlim k hk]
    subst hfw
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals simpa [List.getD_eq_getElem?_getD, List.getElem_take, List.getElem?_eq_getElem, hl] using this

end Rules

#assert_std_axioms tri_and tri_not tri_ltu tri_carryIns getLsbD_and_one tri_bitE tri_streamExts tri_valBad

/-! ## The final evaluation region's lane -/

/-- The final evaluation region's program: `feSrc`'s body (`feSrc_eq`). -/
def feProg (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let bt ← SP.arg0
  let nb ← SP.arg1
  let accw ← (List.range 5).mapM fun k => SP.carryIn k
  let pFC ← SP.carryIn 5
  let m := fd.fm
  let rt ← (List.range fd.fv).mapM fun t => streamExt one (fd.rp (fd.tf + t))
  let s1 ← SP.shl bt (m + 2).toUInt8
  let s2 ← SP.shl bt m.toUInt8
  let s5 ← SP.add s1 s2
  let wa ← addC s5 fd.finPos
  let par := if m > 0 then some (fd.finPos % 2) else none
  let fw ← arenaWordsDyn one wa (5 * 2 ^ m) par
  let mut cur ← (List.range (2 ^ m)).mapM fun c => SP.extFromWords ((fw.drop (5 * c)).take 5)
  for t in List.range m do
    let mut nxt : List Nat := []
    for j in List.range (cur.length / 2) do
      let pr ← SP.extMul (rt.getD t 0) (cur.getD (2 * j + 1) 0)
      let x ← SP.extAdd (cur.getD (2 * j) 0) pr
      nxt := nxt ++ [x]
    cur := nxt
  let mut term := cur.headD 0
  for t in (List.range fd.fv).drop m do
    let bf ← bitE bt (t - m)
    let op ← SP.extLin 1 [(rt.getD t 0, 0)]
    let pr ← SP.extMul bf op
    let sel ← SP.extLin 1 [(pr, 0)]
    term ← SP.extMul term sel
  let acc ← SP.extFromWords accw
  let accn ← SP.extAdd acc term
  let b1 ← SP.addK bt 1#64
  let more ← SP.ltu b1 nb
  let fin ← SP.not more
  let fc ← addC pFC la.fe
  let bad0 ← valBad fin fc accn
  let bad ← SP.and bad0 fin
  SP.trapIf (if ck.fe then bad else z)
  let accnw ← SP.extToWords accn
  let r ← SP.callNext more selfId b1 nb (accnw ++ [pFC])
  SP.mux more r one

theorem feSrc_eq (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) :
    feSrc rid fd la ck = SP.regionC rid "binpcs_final_eval" 1 6 (feProg rid fd la ck) := rfl

/-- Tail coin `t` as the final evaluation reads it. -/
def rtv (W : Nat → BitVec 64) (fd : FdShape) (t : Nat) : BinExt320 := extW W (fd.rp (fd.tf + t))

/-- Coefficient `y` of the final polynomial in the arena. -/
def coef (W : Nat → BitVec 64) (fd : FdShape) (y : Nat) : BinExt320 := extW W (fd.finPos + 5 * y)

/-- The tail coins a lane folds its block by, and those its monomial is in. -/
def feLo (W : Nat → BitVec 64) (fd : FdShape) : List BinExt320 := (List.range fd.fm).map (rtv W fd)
def feHi (W : Nat → BitVec 64) (fd : FdShape) : List BinExt320 :=
  (List.range (fd.fv - fd.fm)).map fun t => rtv W fd (fd.fm + t)

/-- **Lane `b`'s term**: block `b` (`2 ^ fm` coefficients) folded by the first `fm` tail coins,
times the monomial of `b` in the others. -/
def feTerm (W : Nat → BitVec 64) (fd : FdShape) (b : Nat) : BinExt320 :=
  CommRingOps.mul (mfold (feLo W fd) (fun j => coef W fd (2 ^ fd.fm * b + j)) 0) (mono (feHi W fd) b)

theorem fv_lt (fd : FdShape) (hfp : fd.finPos + 5 * 2 ^ fd.fv < 2 ^ 64) : fd.fv < 62 := by
  have h : 2 ^ fd.fv < 2 ^ 62 := by omega
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp h

/-- The block address: `5 · 2^m · b` from two shifts, plus the final polynomial's offset. -/
theorem wa_eq (x : BitVec 64) (m f : Nat) :
    (x <<< (m + 2) + x <<< m) + BitVec.ofNat 64 f = BitVec.ofNat 64 (f + 5 * (2 ^ m * x.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  have e1 : x.toNat * 2 ^ (m + 2) = 4 * (2 ^ m * x.toNat) := by
    rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl, ← Nat.mul_assoc, Nat.mul_comm _ 4, Nat.mul_comm x.toNat]
  have e2 : x.toNat * 2 ^ m = 2 ^ m * x.toNat := Nat.mul_comm _ _
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, e1, e2]
  generalize 2 ^ m * x.toNat = c
  omega

#assert_std_axioms feSrc_eq fv_lt wa_eq

/-! ## A lane of the final evaluation -/

theorem eval_sll (w : BitVec 64) (k : Nat) (hk : k < 64) :
    (PanZk.Zkvm.WordCompile.ShiftOp.sll k.toUInt8).eval w = w <<< k := by
  have : (Nat.toUInt8 k).toNat = k := by simp; omega
  simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, this, show ¬ k ≥ 64 by omega, ite_false]

theorem linVal_one1 (x : Nat → BinExt320) (a : Nat) :
    linVal x 1 ([(a, 0)].map fun t => (t.1, t.2, (1 : BinExt320))) = CommRingOps.add CommRingOps.one (x a) := by
  show CommRingOps.add CommRingOps.one (CommRingOps.mul CommRingOps.one (x a)) = _
  rw [LawfulCommRing.one_mul]

/-- `1 + b (1 + r)` is `r` for `b = 1` and `1` for `b = 0` (characteristic two). -/
theorem sel_eq (b : Bool) (r : BinExt320) :
    CommRingOps.add CommRingOps.one ((if b then CommRingOps.one else CommRingOps.zero) *
      CommRingOps.add CommRingOps.one r) = if b then r else CommRingOps.one := by
  show CommRingOps.add CommRingOps.one (CommRingOps.mul (if b then CommRingOps.one else CommRingOps.zero)
      (CommRingOps.add CommRingOps.one r)) = _
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [LawfulCommRing.zero_mul, LawfulCommRing.add_zero]
  · simp only [ite_true]
    rw [LawfulCommRing.one_mul, ← LawfulCommRing.add_assoc, PanZk.Zkvm.BinExtVole.binExt_add_self,
      LawfulCommRing.zero_add]

/-- **`valBad`**, under any enable: when the enable is set, a clear result means the advice cell
at `c` holds `f`'s value. -/
theorem tri_valBadC (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (en c f : Nat) :
    Tri E (fun n e => R n e ∧ en < n ∧ c < n ∧ f < e) (valBad en c f)
      (fun b n e => R n e ∧ b < n ∧ ((E.w en).getLsbD 0 = true → (E.w b).getLsbD 0 = false →
        advVal E.heap (E.w c) = E.x f)) := by
  by_cases hen : (E.w en).getLsbD 0 = true
  · exact tri_conseq E (tri_valBad E R hR en c f hen) (fun _ _ h => h) fun b n e ⟨h1, h2, h3⟩ => ⟨h1, h2, fun _ => h3⟩
  · exact tri_conseq E (TransparentOpeningField.tri_valBad_lt E R hR en c f) (fun n e h => h.1)
      fun b n e ⟨h1, h2⟩ => ⟨h1, h2, fun h => absurd h hen⟩

theorem map_limbs (E : Env) (a : Nat) (x : BinExt320) (h : ∀ k < 5, E.w (a + k) = (limbs x).getD k 0#64) :
    [a, a + 1, a + 2, a + 3, a + 4].map E.w = limbs x := by
  apply List.ext_getElem (by simp [limbs])
  intro i h1 h2
  have hi : i < 5 := by simpa using h1
  have e := h i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e
  rw [← e]
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals rfl

/-- The carried sum a lane starts from: the field value of carried words `0..4`. -/
def feAcc (E : Env) : BinExt320 := ofW ((List.range 5).map fun k => E.w (2 + k))

/-- **What a lane of the final evaluation establishes**, its block `E.w 0`, its block count
`E.w 1`, its codeword cell `E.w 7`: the sum `V` of the carried sum and the lane's term goes to the
next lane when there is one, and is the advice value at the codeword cell plus `la.fe` when not. -/
def FeLane (E : Env) (rid : Nat) (fd : FdShape) (la : AdvLay) : Prop :=
  ((E.w 0 + 1#64).toNat < (E.w 1).toNat → Called E (BitVec.ofNat 64 rid) (E.w 0 + 1#64) (E.w 1)
    (limbs (CommRingOps.add (feAcc E) (feTerm (heapStream E.heap 0#64) fd (E.w 0).toNat)) ++ [E.w 7])) ∧
  (¬ (E.w 0 + 1#64).toNat < (E.w 1).toNat → advVal E.heap (E.w 7 + BitVec.ofNat 64 la.fe) =
    CommRingOps.add (feAcc E) (feTerm (heapStream E.heap 0#64) fd (E.w 0).toNat))

set_option maxHeartbeats 4000000 in
/-- **A lane of the final evaluation** (`feProg`), from its carried words (value ids `0..7`), its
block `bt0` below `2 ^ (fv - fm)` and the final polynomial below word `2 ^ 64`: `FeLane`. -/
theorem tri_feProg (E : Env) (rid : Nat) (fd : FdShape) (la : AdvLay) (bt0 : BitVec 64)
    (hfp : fd.finPos + 5 * 2 ^ fd.fv < 2 ^ 64) (hbt : bt0.toNat < 2 ^ (fd.fv - fd.fm)) :
    Tri E (fun n _ => 8 ≤ n ∧ E.w 0 = bt0) (feProg rid fd la {}) (fun _ _ _ => FeLane E rid fd la) := by
  have hm4 : fd.fm ≤ 4 := Nat.min_le_right _ _
  have hmf : fd.fm ≤ fd.fv := Nat.min_le_left _ _
  have hfv := fv_lt fd hfp
  have hblk : 2 ^ fd.fm * bt0.toNat + 2 ^ fd.fm ≤ 2 ^ fd.fv := by
    have h1 : 2 ^ fd.fm * (bt0.toNat + 1) ≤ 2 ^ fd.fm * 2 ^ (fd.fv - fd.fm) := Nat.mul_le_mul_left _ hbt
    rw [← Nat.pow_add, Nat.add_sub_cancel' hmf, Nat.mul_succ] at h1
    exact h1
  have hpm : 2 ^ fd.fm ≤ 2 ^ fd.fv := Nat.pow_le_pow_right (by decide) hmf
  let W := heapStream E.heap 0#64
  obtain ⟨T, hTdef⟩ : ∃ T, T = fd.finPos + 5 * (2 ^ fd.fm * bt0.toNat) := ⟨_, rfl⟩
  have hT : T + 5 * 2 ^ fd.fm ≤ fd.finPos + 5 * 2 ^ fd.fv := by omega
  unfold feProg
  dsimp only
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  let B : Nat → Nat → Prop := fun n _ => 8 ≤ n ∧ one < n ∧ E.w one = 1#64 ∧ E.w 0 = bt0
  have hB : Mono B := fun _ _ _ _ h _ ⟨h1, h2, h3, h4⟩ => ⟨by omega, by omega, h3, h4⟩
  refine tri_conseq E (P := B) ?_ (fun n e ⟨⟨h8, h0⟩, hn, hw⟩ => ⟨by omega, by omega, hw, h0⟩) fun _ _ _ h => h
  have hone : ∀ n e, B n e → one < n ∧ E.w one = 1#64 := fun _ _ h => ⟨h.2.1, h.2.2.1⟩
  refine tri_seq E (SpGrows.grows_const _) hB fun z => ?_
  refine tri_bind E (tri_const E _ (BitVec.ofNat 64 rid)) fun selfId => ?_
  let B1 : Nat → Nat → Prop := fun n e => B n e ∧ selfId < n ∧ E.w selfId = BitVec.ofNat 64 rid
  have hB1 : Mono B1 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hB n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := B1) ?_ (fun n e ⟨hb, hn, hw⟩ => ⟨hB selfId e n e (by omega) (Nat.le_refl _) hb, by omega, hw⟩)
    fun _ _ _ h => h
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_bind E (tri_carryIns E B1 (List.range 5)) fun accw => ?_
  refine tri_pure_bind E ?_
  let B2 : Nat → Nat → Prop := fun n e => B1 n e ∧ accw = (List.range 5).map (2 + ·)
  have hB2 : Mono B2 := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hB1 n e n' e' hn he h1, h2⟩
  -- the tail coins
  let B3 (rt : List Nat) : Nat → Nat → Prop := fun n e => B2 n e ∧ (∀ y ∈ rt, y < e) ∧ rt.length = fd.fv ∧
    ∀ t < fd.fv, E.x (rt.getD t 0) = rtv W fd t
  have hB3 : ∀ rt, Mono (B3 rt) := fun rt n e n' e' hn he ⟨h1, h2, h3⟩ =>
    ⟨hB2 n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, h3⟩
  refine tri_bind E (tri_conseq E (tri_streamExts E B2 hB2 one (fun t => fd.rp (fd.tf + t))
    (fun n e h => hone n e h.1.1) (List.range fd.fv)) (fun _ _ h => h)
    fun rt n e ⟨h, hl, hy, hk⟩ => (⟨h, hy, by simpa using hl, fun t ht => by
      rw [hk t (by simpa using ht), List.getElem_range]; rfl⟩ : B3 rt n e)) fun rt => ?_
  -- the block's address
  refine tri_bind E (tri_shift E _ 0 _) fun s1 => ?_
  refine tri_bind E (tri_shift E _ 0 _) fun s2 => ?_
  refine tri_bind E (tri_add E _ s1 s2) fun s5 => ?_
  let B4 (wa : Nat) : Nat → Nat → Prop := fun n e => B3 rt n e ∧ wa < n ∧ E.w wa = BitVec.ofNat 64 T
  have hB4 : ∀ wa, Mono (B4 wa) := fun wa n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hB3 rt n e n' e' hn he h1, by omega, h3⟩
  have hR5 : Mono fun n e => B3 rt n e ∧ E.w s5 = E.w 0 <<< (fd.fm + 2) + E.w 0 <<< fd.fm :=
    fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hB3 rt n e n' e' hn he h1, h2⟩
  refine tri_bind E (tri_conseq E (tri_addC E _ hR5 s5 fd.finPos)
    (fun n e ⟨⟨⟨hB3', hs2, h1⟩, hs5, h2⟩, hn, h3⟩ =>
      ⟨⟨hB3 rt _ _ _ _ (by omega) (Nat.le_refl _) hB3', by
        have h8 := hB3'.1.1.1.1
        rw [h3 (by omega) (by omega), h1 (by omega), h2 (by omega), eval_sll _ _ (by omega),
          eval_sll _ _ (by omega)]⟩, by omega⟩)
    (Q' := fun wa n e => B4 wa n e) fun wa n e ⟨⟨hB3', hs5w⟩, hwa, hwaw⟩ => ⟨hB3', hwa, by
      rw [hwaw, hs5w, wa_eq, hB3'.1.1.1.2.2.2, hTdef]⟩) fun wa => ?_
  -- the block's words
  have hpar : (if fd.fm > 0 then some (fd.finPos % 2) else none) = none ∨
      (if fd.fm > 0 then some (fd.finPos % 2) else none) = some (T % 2) := by
    by_cases hm0 : fd.fm > 0
    · right
      simp only [hm0, ↓reduceIte]
      rw [hTdef]
      have : 2 ^ fd.fm = 2 * 2 ^ (fd.fm - 1) := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
      rw [this, Nat.mul_assoc]
      congr 1
      omega
    · left
      simp only [hm0, ↓reduceIte]
  refine tri_bind E (tri_conseq E (tri_frame E (tri_assume E ((E.w one).getLsbD 0 = true ∧ E.w wa = BitVec.ofNat 64 T)
    (TransparentOpeningField.arenaWordsDyn_grows ..) fun ⟨hen, ht⟩ =>
      tri_arenaWordsDyn E one wa (5 * 2 ^ fd.fm) T _ hen ht (by omega) hpar) _ (hB4 wa))
    (fun n e h => ⟨⟨⟨by rw [h.1.1.1.1.2.2.1]; rfl, h.2.2⟩, h.1.1.1.1.2.1, h.2.1⟩, h⟩) fun _ _ _ h => h) fun fw => ?_
  -- the block's coefficients
  let s0 : Nat → BinExt320 := fun j => coef W fd (2 ^ fd.fm * bt0.toNat + j)
  let I : Nat → List Nat → Nat → Nat → Prop := fun i cur n e => B4 wa n e ∧ (∀ y ∈ cur, y < e) ∧
    cur.length = 2 ^ fd.fm / 2 ^ i ∧ ∀ j < cur.length, E.x (cur.getD j 0) = mfold ((List.range i).map (rtv W fd)) s0 j
  have hI : ∀ i cur, Mono (I i cur) := fun i cur n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hB4 wa n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, h3, h4⟩
  refine tri_bind E (tri_conseq E (tri_assume E (fw.length = 5 * 2 ^ fd.fm ∧
      ∀ j < fw.length, E.w (fw.getD j 0) = (fun j => heapStream E.heap 0#64 (T + j)) j)
    (SpGrows.grows_mapM _ (fun _ => SpGrows.grows_extFromWords _) _) fun ⟨hzl, hws⟩ =>
      tri_chunks E fw _ hws (B4 wa) (hB4 wa) (List.range (2 ^ fd.fm)) fun t ht => by
        rw [hzl]; have := List.mem_range.mp ht; omega)
    (fun n e ⟨⟨hzl, hzn, hzw⟩, hBn⟩ => ⟨⟨hzl, fun j hj => hzw j (by omega)⟩, hBn, hzn⟩)
    (fun zs n e ⟨⟨hBn, _⟩, hl, hzs, hk⟩ => (⟨hBn, hzs, by simpa using hl, fun k hk' => by
      have hl' : zs.length = 2 ^ fd.fm := by simpa using hl
      rw [hk k (by rw [List.length_range, ← hl']; exact hk'), List.getElem_range, extW_shift]
      show _ = coef W fd (2 ^ fd.fm * bt0.toNat + k)
      unfold coef
      congr 1
      rw [hTdef, Nat.mul_add]; omega⟩ : I 0 zs n e))) fun cur => ?_
  -- the low folds
  refine tri_bind E (tri_forIn E (List.range fd.fm) _ I ?_ cur) fun cur => ?_
  · intro i hi cur
    simp only [List.length_range] at hi
    simp only [List.getElem_range]
    have hm := hI i cur
    refine tri_bind E (tri_conseq E (tri_forIn E (List.range (cur.length / 2)) _
      (fun k nxt n e => I i cur n e ∧ nxt.length = k ∧ (∀ y ∈ nxt, y < e) ∧
        ∀ q < k, E.x (nxt.getD q 0) = mstep (rtv W fd i) (mfold ((List.range i).map (rtv W fd)) s0) q) ?_ [])
      (fun n e h => ⟨h, rfl, fun _ hy => absurd hy List.not_mem_nil, fun q hq => absurd hq (Nat.not_lt_zero _)⟩)
      fun _ _ _ h => h) fun nxt => ?_
    · intro k hk nxt
      simp only [List.length_range] at hk
      simp only [List.getElem_range]
      refine tri_bind E (tri_extMul E _ _ _) fun pr => ?_
      refine tri_bind E (tri_extAdd E _ _ _) fun x => ?_
      refine tri_ret E _ fun n e ⟨⟨⟨hI', hl, hnx, hvals⟩, he1, hpr⟩, he2, hx⟩ => ⟨_, rfl, ?_⟩
      have h2k : 2 * k + 1 < cur.length := by omega
      have ha : cur.getD (2 * k) 0 < pr := hI'.2.1 _ (getD_mem (by omega))
      have hb : cur.getD (2 * k + 1) 0 < pr := hI'.2.1 _ (getD_mem h2k)
      have hrt : rt.getD i 0 < pr := hI'.1.1.2.1 _ (getD_mem (by rw [hI'.1.1.2.2.1]; omega))
      refine ⟨hm n pr n e (Nat.le_refl _) (by omega) hI', by simp [hl], fun y hy => ?_, fun j hj => ?_⟩
      · rcases List.mem_append.mp hy with hy | hy
        · have := hnx y hy; omega
        · rw [List.mem_singleton.mp hy]; omega
      · by_cases hjk : j < k
        · rw [getD_append_lt _ _ _ _ (by omega)]
          exact hvals j hjk
        · have hj' : j = k := by omega
          subst hj'
          rw [getD_append_ge _ _ _ _ (by omega), hl, Nat.sub_self]
          show E.x x = _
          rw [hx (by omega) (by omega), hpr (by omega) (by omega), hI'.2.2.2 _ (by omega), hI'.2.2.2 _ h2k,
            hI'.1.1.2.2.2 i (by omega)]
          rfl
    · refine tri_ret E _ fun n e ⟨hI', hl, hnx, hvals⟩ => ⟨_, rfl, hI'.1, hnx, ?_, fun j hj => ?_⟩
      · rw [hl, List.length_range, hI'.2.2.1, Nat.div_div_eq_div_mul, Nat.pow_succ]
      · rw [List.range_succ, List.map_append, List.map_singleton, mfold_append]
        exact hvals j (by rw [hl] at hj; exact hj)
  -- the high bits' monomial
  let c0 := mfold (feLo W fd) s0 0
  let g : Nat → BinExt320 := fun t => rtv W fd (fd.fm + t)
  let K : Nat → Nat → Nat → Nat → Prop := fun i term n e => B4 wa n e ∧ term < e ∧
    E.x term = CommRingOps.mul c0 (mono ((List.range i).map g) bt0.toNat)
  have hK : ∀ i term, Mono (K i term) := fun i term n e n' e' hn he ⟨h1, h2, h3⟩ =>
    ⟨hB4 wa n e n' e' hn he h1, by omega, h3⟩
  refine tri_bind E (tri_conseq E (tri_forIn E ((List.range fd.fv).drop fd.fm) _ K ?_ (cur.headD 0))
    (fun n e ⟨hB, hy, hl, hv⟩ => ?_) fun _ _ _ h => h) fun term => ?_
  · intro i hi term
    simp only [List.length_drop, List.length_range] at hi
    simp only [List.getElem_drop, List.getElem_range, show fd.fm + i - fd.fm = i by omega]
    have hm := hK i term
    refine tri_bind E (tri_conseq E (tri_bitE E (K i term) hm 0 i (by omega)) (fun n e h => ⟨h, by
      have := h.1.1.1.1.1.1; omega⟩) fun _ _ _ h => h) fun bf => ?_
    refine tri_bind E (tri_extLinC E _ 1 _) fun op => ?_
    refine tri_bind E (tri_extMul E _ bf op) fun pr => ?_
    refine tri_bind E (tri_extLinC E _ 1 _) fun sel => ?_
    refine tri_bind E (tri_extMul E _ term sel) fun t' => ?_
    refine tri_ret E _ fun n e ⟨⟨⟨⟨⟨hK', hbf, hbfx⟩, he1, hop⟩, he2, hpr⟩, he3, hsel⟩, he4, ht'⟩ => ⟨_, rfl, ?_⟩
    obtain ⟨hB4', ht, htx⟩ := hK'
    have hrt : rt.getD (fd.fm + i) 0 < op := hB4'.1.2.1 _ (getD_mem (by rw [hB4'.1.2.2.1]; omega))
    refine ⟨hB4 wa n op n e (Nat.le_refl _) (by omega) hB4', by omega, ?_⟩
    rw [ht' (by omega) (by omega), hsel (fun t ht => by
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht; show pr < sel; omega),
      linVal_one1, hpr (by omega) (by omega), hop (fun t ht => by
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht; exact hrt),
      linVal_one1, hbfx, hB4'.1.2.2.2 _ (by omega), sel_eq, htx, hB4'.1.1.1.1.2.2.2,
      List.range_succ, List.map_append, List.map_singleton, Dsig.Spine.BinPcsVerifyEval.mono_snoc,
      List.length_map, List.length_range, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    exact LawfulCommRing.mul_assoc _ _ _
  · simp only [List.length_range, Nat.div_self (Nat.two_pow_pos _)] at hl hv
    have hh : cur.headD 0 = cur.getD 0 0 := by
      cases cur with
      | nil => simp at hl
      | cons a l => rfl
    refine ⟨hB, by rw [hh]; exact hy _ (getD_mem (by omega)), ?_⟩
    rw [hh, hv 0 (by omega)]
    show _ = CommRingOps.mul c0 CommRingOps.one
    rw [LawfulCommRing.mul_one]
    rfl
  -- the lane's sum
  simp only [List.length_drop, List.length_range]
  refine tri_bind E (tri_extFromWords E _ accw) fun acc => ?_
  refine tri_bind E (tri_extAdd E _ acc term) fun accn => ?_
  let V := CommRingOps.add (feAcc E) (feTerm W fd (E.w 0).toNat)
  let D : Nat → Nat → Prop := fun n e => B4 wa n e ∧ accn < e ∧ E.x accn = V
  have hD : Mono D := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hB4 wa n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D) ?_ (fun n e ⟨⟨⟨hB4', ht, htx⟩, he1, hacc⟩, he2, haccn⟩ => ?_) fun _ _ _ h => h
  rotate_left
  · have h8 := hB4'.1.1.1.1.1
    have hacw := hB4'.1.1.2
    refine ⟨hB4 wa n acc n e (Nat.le_refl _) (by omega) hB4', by omega, ?_⟩
    rw [haccn (by omega) (by omega), hacc (by rw [hacw]; simp; omega), htx, hacw, List.map_map]
    show _ = CommRingOps.add (feAcc E) (feTerm W fd (E.w 0).toNat)
    rw [hB4'.1.1.1.1.2.2.2]
    rfl
  -- the next block, the last lane's check
  refine tri_bind E (tri_addK E D 0 1#64) fun b1 => ?_
  let D1 : Nat → Nat → Prop := fun n e => D n e ∧ b1 < n ∧ E.w b1 = E.w 0 + 1#64
  have hD1 : Mono D1 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D1) ?_ (fun n e ⟨⟨b, hDb, hb⟩, hn, hw⟩ =>
    ⟨hD b e n e (by omega) (Nat.le_refl _) hDb, by omega, hw (by have := hDb.1.1.1.1.1.1; omega)⟩)
    fun _ _ _ h => h
  refine tri_bind E (tri_ltu E D1 b1 1) fun more => ?_
  let D2 : Nat → Nat → Prop := fun n e => D1 n e ∧ more < n ∧
    E.w more = maskOf (decide ((E.w b1).toNat < (E.w 1).toNat))
  have hD2 : Mono D2 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD1 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D2) ?_ (fun n e ⟨hD1', hn, hw⟩ =>
    ⟨hD1 more e n e (by omega) (Nat.le_refl _) hD1', by omega, hw hD1'.2.1 (by
      have := hD1'.1.1.1.1.1.1.1; omega)⟩) fun _ _ _ h => h
  refine tri_bind E (tri_not E D2 more) fun fin => ?_
  let D3 : Nat → Nat → Prop := fun n e => D2 n e ∧ fin < n ∧ E.w fin = ~~~E.w more
  have hD3 : Mono D3 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD2 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D3) ?_ (fun n e ⟨hD2', hn, hw⟩ =>
    ⟨hD2 fin e n e (by omega) (Nat.le_refl _) hD2', by omega, hw hD2'.2.1⟩) fun _ _ _ h => h
  refine tri_bind E (tri_conseq E (tri_addC E D3 hD3 7 la.fe) (fun n e h => ⟨h, by
    have := h.1.1.1.1.1.1.1.1.1; omega⟩) fun _ _ _ h => h) fun fc => ?_
  let D4 : Nat → Nat → Prop := fun n e => D3 n e ∧ fc < n ∧ E.w fc = E.w 7 + BitVec.ofNat 64 la.fe
  have hD4 : Mono D4 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD3 n e n' e' hn he h1, by omega, h3⟩
  refine tri_bind E (tri_conseq E (tri_valBadC E D4 hD4 fin fc accn)
    (fun n e h => ⟨h, h.1.2.1, h.2.1, h.1.1.1.1.2.1⟩) fun _ _ _ h => h) fun bad0 => ?_
  refine tri_bind E (tri_and E _ bad0 fin) fun bad => ?_
  refine tri_bind E (tri_trapIf E _ bad) fun _ => ?_
  let Fin : Prop := ¬ (E.w 0 + 1#64).toNat < (E.w 1).toNat → advVal E.heap (E.w 7 + BitVec.ofNat 64 la.fe) = V
  let G : Nat → Nat → Prop := fun n e => D3 n e ∧ Fin
  have hG : Mono G := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hD3 n e n' e' hn he h1, h2⟩
  refine tri_conseq E (P := G) ?_ (fun n e ⟨⟨⟨hD4', hb0, hval⟩, hn, hbw⟩, htr⟩ => ?_) fun _ _ _ h => h
  rotate_left
  · obtain ⟨hD3', hfc, hfcw⟩ := hD4'
    refine ⟨hD3 bad e n e (by omega) (Nat.le_refl _) hD3', fun hlt => ?_⟩
    obtain ⟨⟨⟨hD', hb1, hb1w⟩, hmo, hmow⟩, hfi, hfiw⟩ := hD3'
    have hmore : E.w more = 0#64 := by rw [hmow, hb1w, decide_eq_false hlt]; rfl
    have hfin : (E.w fin).getLsbD 0 = true := by rw [hfiw, hmore]; rfl
    have hbad := htr (by omega)
    rw [hbw (by omega) (by omega), BitVec.getLsbD_and, hfin, Bool.and_true] at hbad
    rw [← hfcw, hval hfin hbad, hD'.2.2]
  -- the call of the next lane
  refine tri_bind E (tri_extToWords E G accn) fun accnw => ?_
  let H : Nat → Nat → Prop := fun n e => G n e ∧ ∃ a, accnw = [a, a + 1, a + 2, a + 3, a + 4] ∧ a + 5 ≤ n ∧
    ∀ k < 5, E.w (a + k) = (limbs (E.x accn)).getD k 0#64
  have hH : Mono H := fun n e n' e' hn he ⟨h1, a, h2, h3, h4⟩ => ⟨hG n e n' e' hn he h1, a, h2, by omega, h4⟩
  refine tri_bind E (tri_conseq E (tri_calledNext E H hH more selfId b1 1 (accnw ++ [7]))
    (fun n e ⟨a, hGa, hacw, hn, hlim⟩ => ?_) fun _ _ _ h => h) fun _ => ?_
  · have h8 := hGa.1.1.1.1.1.1.1.1.1.1
    refine ⟨⟨hG a e n e (by omega) (Nat.le_refl _) hGa, a, hacw, by omega,
      hlim (hGa.1.1.1.1.2.1)⟩, by have := hGa.1.1.2.1; omega, by have := hGa.1.1.1.1.1.1.1.1.2.1; omega,
      by have := hGa.1.1.1.2.1; omega, by omega, fun i hi => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · rw [hacw] at hi; simp at hi; omega
    · rw [List.mem_singleton.mp hi]; omega
  refine tri_conseq E (tri_grows E (SpGrows.grows_mux ..) _ (fun _ _ _ _ _ _ h => h : Mono fun _ _ => FeLane E rid fd la))
    (fun n e ⟨⟨⟨hD3', hFin⟩, a, hacw, _, hlim⟩, hcall⟩ => ?_) fun _ _ _ h => h
  obtain ⟨⟨⟨hD', hb1, hb1w⟩, hmo, hmow⟩, hfi, hfiw⟩ := hD3'
  refine ⟨fun hlt => ?_, hFin⟩
  have hmb : (E.w more).getLsbD 0 = true := by
    rw [hmow, hb1w, PanZk.Zkvm.TransparentReplay.maskOf_bit]; exact decide_eq_true hlt
  have hc := hcall hmb
  rw [hb1w, hD'.1.1.1.1.2.2, List.map_append, hacw, map_limbs E a _ hlim, hD'.2.2] at hc
  exact hc

#assert_std_axioms eval_sll linVal_one1#assert_std_axioms eval_sll linVal_one1 sel_eq tri_valBadC tri_feProg

/-! ## Along the chain -/

attribute [local irreducible] SP.regionC

theorem ofW_getD (l : List (BitVec 64)) (w : Nat → BitVec 64) (h : ∀ k < 5, w (2 + k) = l.getD k 0#64) :
    ofW ((List.range 5).map fun k => w (2 + k)) = ofW l := by
  unfold ofW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, show (0 : Nat) < 5 by decide,
    show (1 : Nat) < 5 by decide, show (2 : Nat) < 5 by decide, show (3 : Nat) < 5 by decide,
    show (4 : Nat) < 5 by decide, Option.map_some, Option.getD_some]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  simp only [List.getD_eq_getElem?_getD]

set_option maxHeartbeats 1000000 in
/-- **The final evaluation chain.** In a book whose sources with the id `rid` are the final
evaluation region, a status-`0` record of it whose block count is `2 ^ (fv - fm)`, whose block is
below it and whose carried sum is the sum of the terms of the blocks before it has the advice
value at its codeword cell plus `la.fe` equal to the sum of every block's term. -/
theorem fe_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (rid : Nat) (fd : FdShape) (la : AdvLay)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid → src = feSrc rid fd la {})
    (hfp : fd.finPos + 5 * 2 ^ fd.fv < 2 ^ 64) :
    ∀ r : SRec, BookSem b heap sponge r → r.region = BitVec.ofNat 64 rid → r.status = 0#64 →
      r.arg1 = BitVec.ofNat 64 (2 ^ (fd.fv - fd.fm)) → r.arg0.toNat < 2 ^ (fd.fv - fd.fm) →
      ofW r.carry = rsum r.arg0.toNat (feTerm (heapStream heap 0#64) fd) →
      advVal heap (r.carry.getD 5 0#64 + BitVec.ofNat 64 la.fe) =
        rsum (2 ^ (fd.fv - fd.fm)) (feTerm (heapStream heap 0#64) fd) := by
  have hnb : 2 ^ (fd.fv - fd.fm) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) (by omega)
  refine region_ind b heap sponge rid "binpcs_final_eval" 1 6 (feProg rid fd la {})
    (fun src hs hid => (hsrc src hs hid).trans (feSrc_eq _ _ _ _)) _ ?_
  intro r hreg hst hcl E hE1 hE2 hlog hder hIH htri ha1 ha0 hacc
  let Hin : Prop := ∀ i < 2 + 6, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => (8 ≤ n ∧ E.w 0 = r.arg0) ∧ Hin) (fun _ _ _ => FeLane E rid fd la ∧ Hin)
    (tri_frame E (tri_feProg E rid fd la r.arg0 hfp ha0) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨⟨Nat.le_refl _, hin 0 (by omega)⟩, hin⟩
  have h0 : E.w 0 = r.arg0 := hin 0 (by omega)
  have h1 : E.w 1 = r.arg1 := hin 1 (by omega)
  have h7 : E.w 7 = r.carry.getD 5 0#64 := hin 7 (by omega)
  have hfa : feAcc E = ofW r.carry := ofW_getD _ _ fun k hk => by
    rw [hin (2 + k) (by omega), getD_append_ge _ _ _ _ (by simp)]
    simp
  obtain ⟨hnext, hlast⟩ := hlane
  have hb1 : (r.arg0 + 1#64).toNat = r.arg0.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hnbv : r.arg1.toNat = 2 ^ (fd.fv - fd.fm) := by rw [ha1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnb]
  have hV : CommRingOps.add (feAcc E) (feTerm (heapStream E.heap 0#64) fd r.arg0.toNat) =
      rsum (r.arg0.toNat + 1) (feTerm (heapStream heap 0#64) fd) := by
    rw [hfa, hacc, hE1]
    rfl
  rw [h0, h1, hb1, hnbv] at hnext hlast
  rw [hV, h7] at hnext hlast
  by_cases hlt : r.arg0.toNat + 1 < 2 ^ (fd.fv - fd.fm)
  · obtain ⟨f, rep, hmem, hst0⟩ := hnext hlt
    have := hIH _ _ _ _ _ _ hmem rfl hst0 ha1 (by show (r.arg0 + 1#64).toNat < _; rw [hb1]; exact hlt)
      (by show ofW (limbs _ ++ _) = _; rw [ofW_limbs, hb1])
    have hg : ∀ (X : BinExt320) (c : BitVec 64), (limbs X ++ [c]).getD 5 0#64 = c := fun X c => by
      rw [getD_append_ge _ _ _ _ (by rw [limbs_length]; exact Nat.le_refl _), limbs_length]; rfl
    simpa only [hg] using this
  · rw [hE1] at hlast
    have : r.arg0.toNat + 1 = 2 ^ (fd.fv - fd.fm) := by omega
    rw [← this]
    exact hlast hlt

#assert_std_axioms ofW_getD fe_chain

/-! ## The model: the sum of the blocks' terms is `finalEvalOf` -/

open Dsig.Spine.BinPcsVerify (finalEvalOf totalFolds wordVars)

/-- **The blocks' terms sum to the final evaluation**: with the coefficients `fin` the arena's
from `finPos` and the tail coins `rTail` those the lanes read, the sum over the `2 ^ (fv - fm)`
blocks is `finalEvalOf fv fin rTail` (`feSum_eq`, `BinPcsVerifyEval.finalEvalOf_eq_monoSum`). -/
theorem fe_model (W : Nat → BitVec 64) (fd : FdShape) (fin rTail : List BinExt320) (hmf : fd.fm ≤ fd.fv)
    (hlen : 2 ^ fd.fv ≤ fin.length) (hfin : ∀ y < 2 ^ fd.fv, fin.getD y CommRingOps.zero = coef W fd y)
    (hr : rTail = (List.range fd.fv).map (rtv W fd)) :
    rsum (2 ^ (fd.fv - fd.fm)) (feTerm W fd) = finalEvalOf fd.fv fin rTail := by
  have hlo : (feLo W fd).length = fd.fm := by simp [feLo]
  have hhi : (feHi W fd).length = fd.fv - fd.fm := by simp [feHi]
  have hcat : feLo W fd ++ feHi W fd = rTail := by
    rw [hr, feLo, feHi, ← Nat.add_sub_cancel' hmf, List.range_add, List.map_append, List.map_map,
      Nat.add_sub_cancel' hmf]
    rfl
  have := feSum_eq (coef W fd) (feLo W fd) (feHi W fd)
  rw [hlo, hhi, hcat, Nat.add_sub_cancel' hmf] at this
  rw [Dsig.Spine.BinPcsVerifyEval.finalEvalOf_eq_monoSum _ _ _ hlen (by rw [hr]; simp)]
  unfold Dsig.Spine.BinPcsVerifyEval.monoSum
  rw [show rTail.length = fd.fv by rw [hr]; simp]
  refine this.trans (rsum_congr' _ fun y hy => ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hy, ← List.getD_eq_getElem?_getD, hfin y hy]

#assert_std_axioms fe_model

/-! ## The open lemma `fe` from the derivation -/

open PanZk.Zkvm.TransparentOpening (openingPlan claimWord bindProg bindPairs stateWord rootWord openingBook)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentOpeningSound (arenaProof coinsAt pfcOf advLay)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

/-- **What `openingChecked` gives the final evaluation**: the final polynomial's low coefficients
lie below word `2 ^ 64`. -/
theorem openingChecked_finPos (r : Row) (p : SemVmTranscript.TxPlan) (srcs : List SemSrc) (base : Nat)
    (h : TransparentOpening.openingChecked r p srcs base = true) :
    p.offsets.finalPos + 5 * 2 ^ r.finalVars < 2 ^ 64 := by
  simp only [TransparentOpening.openingChecked, Bool.and_eq_true] at h
  have hF := h.1.2
  simp only [TransparentOpening.fieldChecked, Bool.and_eq_true, decide_eq_true_eq] at hF
  exact hF.2

/-- The opening's source after its stage regions and six field regions is the final evaluation. -/
theorem openingBook_fe (r : Row) (desc : List Nat) (o : Nat) :
    (openingBook r desc o).srcs[3 + 2 * r.folds.length + 6]? = some (feSrc
      (o + 3 + 2 * r.folds.length + 6) (fdShape r (openingPlan r))
      ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩ {}) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rw [List.getElem?_append_right (by
    rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
      TransparentOpeningEntry.qpStages_length]; simp)]
  rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
    TransparentOpeningEntry.qpStages_length]
  simp only [List.length_cons, List.length_nil,
    show 3 + 2 * r.folds.length + 6 - (0 + 1 + 1 + 1 + 2 * r.folds.length) = 6 by omega]
  rfl

/-- **The final evaluation's first record, from the derivation**: its sources are `feSrc` of the
opening's shape, and its record on block `0` of `2 ^ (fv - fm)`, the zero sum and the header's
codeword cell derives with status `0`. -/
theorem opening_fe (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    (∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
        BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * r.folds.length + 6) →
      src = feSrc (4 + nRegions steps + 3 + 2 * r.folds.length + 6) (fdShape r (openingPlan r))
        ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩ {}) ∧
    ∃ f ret fuel, BookSem (book steps calls op) heap (realSponge 12 0x1F)
      ⟨BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * r.folds.length + 6), 0#64,
        BitVec.ofNat 64 (2 ^ ((fdShape r (openingPlan r)).fv - (fdShape r (openingPlan r)).fm)), f, ret, fuel, 0#64,
        [0#64, 0#64, 0#64, 0#64, 0#64, pfcOf r heap]⟩ := by
  obtain ⟨-, -, -, -, -, hfe, -⟩ := TransparentOpeningField.opening_fieldP steps calls op r desc rootPos claimOff hop
    hchk heap r0 hder hreg hsel hstatus
  refine ⟨fun src hs hid => ?_, hfe⟩
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := TransparentOpeningEntry.openingChecked_facts _ _ _ _ hoc
  have hb := TransparentOpeningEntry.book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have e := openingBook_fe r desc (4 + nRegions steps)
  rw [List.getElem?_eq_some_iff] at e
  obtain ⟨hlt, e⟩ := e
  have := hb (3 + 2 * r.folds.length + 6) (by rw [hop]; exact hlt) src hs
    (by rw [show 4 + nRegions steps + (3 + 2 * r.folds.length + 6) = 4 + nRegions steps + 3 + 2 * r.folds.length + 6
      by omega]; exact hid)
  rw [this]
  simp only [hop]
  rw [e]

/-- **The open lemma `fe`, from the derivation**: the advice cell the sum-check's end reads as the
final evaluation holds `finalEvalOf` of the arena's final polynomial at the tail coins. The final
evaluation region's first record derives with status `0` (`opening_fe`); along its chain the advice
is the sum of the blocks' terms (`fe_chain`), which is `finalEvalOf` (`fe_model`), with the
coefficients the arena's and the tail coins the arena's (`TransparentOpeningField.roundsAt_coins`).
Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem obligations_fe (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    advVal heap (pfcOf r heap + BitVec.ofNat 64 (advLay r).fe) =
      finalEvalOf r.finalVars (arenaProof r heap).final
        (((coinsAt r (heapStream heap 0#64)).rs.map Prod.fst).drop (totalFolds r)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hoc, -, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc
  dsimp only at hoc
  obtain ⟨-, hwv, htf, -, hsc, hte⟩ := TransparentOpeningField.openingChecked_field _ _ _ _ hoc
  have hfp := openingChecked_finPos _ _ _ _ hoc
  obtain ⟨hsrc, f, ret, fuel, hrec⟩ := opening_fe steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg
    hsel hstatus
  have hmf : (fdShape r (openingPlan r)).fm ≤ (fdShape r (openingPlan r)).fv := Nat.min_le_left _ _
  have hfv : (fdShape r (openingPlan r)).fv = r.finalVars := rfl
  have hwvd : (fdShape r (openingPlan r)).wv = wordVars r := rfl
  have htfd : (fdShape r (openingPlan r)).tf = totalFolds r := rfl
  have hchain := fe_chain _ heap _ _ _ _ hsrc hfp _ hrec rfl rfl rfl (by simpa using Nat.two_pow_pos _) (by
    show BinExt320.ofWords 0 0 0 0 0 = CommRingOps.zero
    decide)
  have hval : ([0#64, 0#64, 0#64, 0#64, 0#64, pfcOf r heap] : List (BitVec 64)).getD 5 0#64 = pfcOf r heap := rfl
  rw [hval] at hchain
  refine hchain.trans (fe_model _ _ _ _ hmf (by simp [arenaProof, hfv]) (fun y hy => ?_) ?_)
  · rw [hfv] at hy
    simp only [arenaProof]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · have hR := TransparentOpeningField.roundsAt_coins r heap htf hwv hsc hte
    obtain ⟨hrl, hr⟩ := hR
    apply List.ext_getElem (by simp [hrl, hwvd, hfv]; omega)
    intro t h1 h2
    have ht : t < r.finalVars := by simpa [hfv] using h2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
    have := (hr (totalFolds r + t) (by rw [hwvd]; omega)).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrl, hwvd]; omega)] at this
    exact this

#assert_std_axioms openingChecked_finPos openingBook_fe opening_fe obligations_fe

end PanZk.Zkvm.TransparentOpeningFe

import PanZk.Layerless.ChainCell

/-!
# `PanZk.Layerless.ChainGuards` — the block's environment, bound words and guards

For a call `x` on a state `s`, `blockEnv x s` is the environment the block's guards and body read:
the call's words, the state, the refusal code, the accept flag and the block's bound words.

* `ev_o`, `ev_c`: its operand and state slots are the call's and the state's words;
* `blockEnv_sat`: it satisfies the block's bound words;
* `blockProg_spec`: every phase's statement (`ChainSpec`, `ChainWorkSpec`) at once, of
  `blockOut`, the bound words the guards and the body read;
* `guards_hold`: when every guard of the block holds, the sixteen conditions it states, as
  numbers.
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit (W G)
open PanZk.Layerless.ChainWords
open PanZk.Pancake (boolWord wordCmp)

set_option autoImplicit false

/-! ## The environment -/

theorem env_length (x : Call) (s : St) : (env x s).length = letBase := by
  simp [env, opEnv, x.len, s.len, letBase, ncells, nargs, Cell.count_]

/-- The block's final environment. -/
def blockEnv (x : Call) (s : St) : List W := Kit.bound blockP.lets (env x s)

theorem blockEnv_sat (x : Call) (s : St) : Sat (blockEnv x s) letBase blockP.lets := by
  have := bound_sat blockP.lets (env x s) (by rw [env_length]; exact block_scoped)
  rwa [env_length] at this

theorem blockEnv_getD (x : Call) (s : St) (k : Nat) (hk : k < letBase) :
    (blockEnv x s).getD k 0 = (env x s).getD k 0 :=
  bound_getD _ _ _ (by rw [env_length]; exact hk)

theorem getD_app_l (a b : List W) (n : Nat) (h : n < a.length) : (a ++ b).getD n 0 = a.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r (a b : List W) (n : Nat) (h : a.length ≤ n) :
    (a ++ b).getD n 0 = b.getD (n - a.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem ev_o (x : Call) (s : St) (i : Nat) (hi : i < Op.count) :
    (o i).eval (blockEnv x s) = opw x i := by
  show (blockEnv x s).getD (8 + i) 0 = _
  rw [blockEnv_getD _ _ _ (by unfold letBase nargs ncells; omega)]
  have hx := x.len
  have hs := s.len
  unfold env opEnv opw
  rw [getD_app_l _ _ _ (by simp [hx, hs]; unfold nargs; omega),
    getD_app_l _ _ _ (by rw [hx]; unfold nargs; omega)]

theorem ev_c (x : Call) (s : St) (j : Nat) (hj : j < Cell.count_) :
    (c j).eval (blockEnv x s) = cw s j := by
  show (blockEnv x s).getD (nargs + j) 0 = _
  rw [blockEnv_getD _ _ _ (by unfold letBase ncells; omega)]
  have hx := x.len
  have hs := s.len
  unfold env opEnv cw
  rw [getD_app_l _ _ _ (by simp [hx, hs]; omega), getD_app_r _ _ _ (by omega), hx,
    Nat.add_sub_cancel_left, getD_app_l _ _ _ (by omega)]

theorem nv_o (x : Call) (s : St) (i : Nat) (hi : i < Op.count) :
    nv (blockEnv x s) (o i) = (opw x i).toNat := by
  unfold nv; rw [ev_o x s i hi]

theorem nv_c (x : Call) (s : St) (j : Nat) (hj : j < Cell.count_) :
    nv (blockEnv x s) (c j) = (cw s j).toNat := by
  unfold nv; rw [ev_c x s j hj]

/-! ## The bound words, all phases -/

theorem Holds.imp {α : Type} {E : List W} {m : M α} {P : Prop} {Q : α → Prop}
    (h : P → Holds E m Q) : Holds E m fun a => P → Q a :=
  fun o s p => h p o s

/-- The hint `Q`'s check, as numbers. -/
abbrev qOk (E : List W) : Prop :=
  opv E Op.hintQ * nv E (c Cell.halflife) ≤ dOf E * 65536 ∧
    dOf E * 65536 < opv E Op.hintQ * nv E (c Cell.halflife) + nv E (c Cell.halflife)

/-- What the block's bound words compute, every phase. -/
structure BlockFacts (E : List W) (b : BlockOut) : Prop where
  aT : nv E b.e.aT = aTOf E
  okQ : b.e.okQ.eval E = boolWord (decide (qOk E))
  nq : valL E b.e.nq = dOf E * 65536
  req : opv E Op.hintQ = dOf E * 65536 / nv E (c Cell.halflife) →
    nv E b.req = ChainMath.tgtN (decide (bOf E ≤ nv E (o Op.time)))
      (dOf E * 65536 / nv E (c Cell.halflife) +
        (if ¬ bOf E ≤ nv E (o Op.time) ∧ dOf E * 65536 % nv E (c Cell.halflife) ≠ 0 then 1 else 0))
      (nv E (c Cell.anchorTarget)) (nv E (c Cell.minTarget)) (nv E (c Cell.maxTarget))
  okW : b.w.okW.eval E = boolWord (decide (opv E Op.hintW * nv E (c Cell.required) ≤ 2 ^ 96 ∧
    2 ^ 96 < opv E Op.hintW * nv E (c Cell.required) + nv E (c Cell.required)))
  okI : b.w.okI.eval E = boolWord (decide
    (opv E Op.hintI * nv E (c Cell.gammaDen) ≤ opv E Op.hintW * nv E (c Cell.gammaNum) ∧
    opv E Op.hintW * nv E (c Cell.gammaNum) <
      opv E Op.hintI * nv E (c Cell.gammaDen) + nv E (c Cell.gammaDen)))
  okPB : b.w.okPB.eval E = boolWord (decide
    (opv E Op.hintPB * (refOf E * 10000) ≤ idleOf E * nv E (c Cell.safetyBps) * 65536 ∧
    idleOf E * nv E (c Cell.safetyBps) * 65536 <
      opv E Op.hintPB * (refOf E * 10000) + refOf E * 10000))
  workLen : b.w.work.length = 2
  work : idleOf E ≤ opv E Op.hintW → valL E b.w.work = idleOf E +
    (if nv E (o Op.useful) ≠ 0 then min (nv E (o Op.fee) * opv E Op.hintPB)
      (opv E Op.hintW - idleOf E) else 0)
  cumWork : valL E b.w.cumWork =
    (valL E [c Cell.cumWork, c (Cell.cumWork + 1)] + opv E Op.work) % 2 ^ 128
  cumWorkLen : b.w.cumWork.length = 2
  okEM : b.okEM.eval E = boolWord (decide
    (opv E Op.hintEM * nv E (c Cell.emaWindow) ≤
      emaOf E * (nv E (c Cell.emaWindow) - 1) + feeUOf E * 65536 ∧
    emaOf E * (nv E (c Cell.emaWindow) - 1) + feeUOf E * 65536 <
      opv E Op.hintEM * nv E (c Cell.emaWindow) + nv E (c Cell.emaWindow)))
  cnt : nv E b.cnt = cntOf E
  len : nv E b.len = min (nv E (c Cell.count)) 11
  eraPos : nv E b.eraPos = (if nv E (c Cell.eraPos) + 1 = nv E (c Cell.eraLength) then 0
    else nv E (c Cell.eraPos) + 1)
  era : nv E b.era = nv E (c Cell.era) +
    (if nv E (c Cell.eraPos) + 1 = nv E (c Cell.eraLength) then 1 else 0)

/-- The ranges every phase is exact in. -/
structure BlockRange (E : List W) : Prop where
  exp : ExpRange E
  tgt : TgtRange E
  work : WorkRange E
  w0 : 1 ≤ nv E (c Cell.emaWindow)
  w : nv E (c Cell.emaWindow) < 2 ^ 32
  eraPos : nv E (c Cell.eraPos) + 1 < 2 ^ 64
  era : nv E (c Cell.era) + 1 < 2 ^ 64

/-- **Every phase of the block's bound words, at once.** -/
theorem blockProg_spec (E : List W) (r : BlockRange E) : Holds E blockProg (BlockFacts E) := by
  refine Holds.bind_ (expProg_spec E r.exp) fun e ⟨eaT, epos, enq, eokQ, em⟩ => ?_
  refine Holds.bind_ (Holds.imp (P := opv E Op.hintQ = dOf E * 65536 / nv E (c Cell.halflife))
    fun hq => targetProg_spec E r.tgt e.pos e.m0 e.m1 _ epos
      (by
        rw [em hq]
        have hd := dOf_lt E r.exp
        have : dOf E * 65536 / nv E (c Cell.halflife) ≤ dOf E * 65536 := Nat.div_le_self _ _
        split <;> omega)
      (fun hb => by
        rw [em hq]
        have hb' : ¬ bOf E ≤ nv E (o Op.time) := by simpa using hb
        have hd : 0 < dOf E := by unfold dOf; simp [hb']; omega
        have hl := r.exp.hl0
        by_cases h0 : dOf E * 65536 / nv E (c Cell.halflife) = 0
        · have : dOf E * 65536 % nv E (c Cell.halflife) ≠ 0 := by
            have := Nat.div_add_mod (dOf E * 65536) (nv E (c Cell.halflife))
            rw [h0, Nat.mul_zero, Nat.zero_add] at this; omega
          simp [hb', this]
        · omega)) fun req ereq => ?_
  refine Holds.bind_ (workProg_spec E r.work) fun w ⟨ewW, ewI, ewPB, ewl, ewk, ecw, ecl⟩ => ?_
  refine Holds.bind_ (emaProg_spec E r.w0 r.w r.work.ema) fun ⟨ne, okEM⟩ eem => ?_
  refine Holds.bind_ (countProg_spec E) fun ⟨cnt, len⟩ ⟨ecnt, elen⟩ => ?_
  refine Holds.bind_ (eraProg_spec E r.eraPos r.era) fun ⟨ep, er⟩ ⟨eep, eer⟩ => Holds.pure_ ?_
  exact ⟨eaT, eokQ, enq, fun hq => by rw [ereq hq, em hq], ewW, ewI, ewPB, ewl, ewk, ecw, ecl, eem,
    ecnt, elen, eep, eer⟩

/-! ## Guards -/

section Guards

variable (E : List W)

private theorem val_foldl_and : ∀ (r : List G) (g : G),
    (r.foldl G.and g).val E = (g.val E && r.all (G.val E))
  | [], g => by simp
  | h :: r, g => by
    simp [List.foldl, val_foldl_and r, G.val, Bool.and_assoc]

private theorem val_foldl_or : ∀ (r : List G) (g : G),
    (r.foldl G.or g).val E = (g.val E || r.any (G.val E))
  | [], g => by simp
  | h :: r, g => by
    simp [List.foldl, val_foldl_or r, G.val, Bool.or_assoc]

theorem val_all (gs : List G) (h : gs ≠ []) : (G.all gs).val E = true ↔ ∀ g ∈ gs, g.val E = true := by
  match gs, h with
  | g :: r, _ => simp [G.all, val_foldl_and, List.all_eq_true]

theorem val_any (gs : List G) (h : gs ≠ []) : (G.any gs).val E = true ↔ ∃ g ∈ gs, g.val E = true := by
  match gs, h with
  | g :: r, _ => simp [G.any, val_foldl_or, List.any_eq_true]

theorem val_eq (a b : BExp) : (G.eq a b).val E = true ↔ nv E a = nv E b := by
  show wordCmp .Equal _ _ = true ↔ _
  simp only [wordCmp, beq_iff_eq, nv]
  exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩

theorem val_ne (a b : BExp) : (G.ne a b).val E = true ↔ nv E a ≠ nv E b := by
  show wordCmp .NotEqual _ _ = true ↔ _
  simp only [wordCmp, bne_iff_ne, ne_eq, nv]
  exact ⟨fun h e => h (BitVec.eq_of_toNat_eq e), fun h e => h (by rw [e])⟩

theorem val_ltu (a b : BExp) : (G.ltu a b).val E = true ↔ nv E a < nv E b := by
  show wordCmp .Lower _ _ = true ↔ _
  simp [wordCmp, nv]

theorem val_le (a b : BExp) : (G.le a b).val E = true ↔ nv E a ≤ nv E b := by
  show wordCmp .NotLower _ _ = true ↔ _
  simp [wordCmp, nv]

theorem val_range_eq (n : Nat) (f g : Nat → BExp) :
    (G.all ((List.range (n + 1)).map fun i => G.eq (f i) (g i))).val E = true ↔
      ∀ i, i < n + 1 → nv E (f i) = nv E (g i) := by
  rw [val_all E _ (by simp)]
  simp [val_eq]

theorem val_isE (n at_ slot : Nat) (hn : 0 < n) :
    (Kit.isE n at_ slot).val E = true ↔ ∀ i, i < n → nv E (o (at_ + i)) = nv E (.var (slot + i)) := by
  unfold Kit.isE
  rw [val_all E _ (by simp; omega)]
  simp [val_eq]

theorem val_eqO (n a b : Nat) (hn : 0 < n) :
    (eqO n a b).val E = true ↔ ∀ i, i < n → nv E (o (a + i)) = nv E (o (b + i)) := by
  unfold eqO
  rw [val_all E _ (by simp; omega)]
  simp [val_eq]

theorem nv_lit_mod (n : Nat) : nv E (.lit n) = n % 2 ^ 64 := by
  simp [nv, BExp.lit]

theorem val_and (a b : G) : (G.and a b).val E = (a.val E && b.val E) := rfl
theorem val_or (a b : G) : (G.or a b).val E = (a.val E || b.val E) := rfl

end Guards

/-- The conditions the block's guards state, as numbers. -/
structure GuardFacts (E : List W) (b : BlockOut) : Prop where
  opened : nv E (c Cell.opened) ≠ 0
  time : nv E (o Op.time) < 2 ^ 62
  count : nv E (c Cell.count) < 2 ^ 32 - 1
  domContent : nv E (o Op.domContent) = domContentW
  domSigma : nv E (o Op.domSigma) = domSigmaW
  domBound : nv E (o Op.domBound) = domBoundW
  domTip : nv E (o Op.domTip) = domTipW
  ledger : ∀ i, i < 7 → nv E (o (Op.ledgerPre + i)) = nv E (c (Cell.ledger + i))
  eraDesync : nv E (c Cell.era) = nv E (o Op.preEra)
  chain : ∀ i, i < 4 → nv E (o (Op.chainId + i)) = nv E (c (Cell.chainId + i))
  registry : ∀ i, i < 4 → nv E (o (Op.registry + i)) = nv E (o (Op.regRoot + i))
  era : nv E (o Op.era) = nv E (c Cell.era)
  timeLo : nv E (c Cell.tipTime) ≤ nv E (o Op.time)
  timeHi : nv E (o Op.time) ≤ nv E (.add (c Cell.tipTime) (mulN 3 (.lit 6) (c Cell.spacing)))
  median : nv E b.len = 0 ∨ nv E (.add (.shr b.len 1) (.lit 1)) ≤ nv E b.cnt
  parent : ∀ i, i < 4 → nv E (o (Op.prev + i)) = nv E (c (Cell.tip + i))
  height : nv E (o Op.height) = nv E (c Cell.count)
  target : nv E (o Op.target) = nv E (c Cell.required)
  onePass : nv E (o Op.useful) = 0 ∨ nv E (o Op.eta) = 0
  unbound : (nv E (o Op.useful) = 0 ∧ ∀ i, i < 4 → nv E (o (Op.txRoot + i)) = nv E (o (Op.content + i))) ∨
    (nv E (o Op.useful) ≠ 0 ∧ ∀ i, i < 4 → nv E (o (Op.txRoot + i)) = nv E (o (Op.bound + i)))
  okQ : nv E b.e.okQ ≠ 0
  okW : nv E b.w.okW ≠ 0
  okI : nv E b.w.okI ≠ 0
  okPB : nv E b.w.okPB ≠ 0
  okEM : nv E b.okEM ≠ 0
  work : nv E (eqL b.w.work [o Op.work, o (Op.work + 1)]) = 1

/-- **What the block's guards state.** When every guard holds in an environment, the sixteen
conditions of `blockGs`, as numbers. -/
theorem guards_hold (E : List W) (b : BlockOut)
    (h : ∀ ch ∈ Kit.checksOf (blockGs b) E, ch.1 = true) : GuardFacts E b := by
  simp only [Kit.checksOf, blockGs, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  have d1 : domContentW % 2 ^ 64 = domContentW := Nat.mod_eq_of_lt (by unfold domContentW; decide)
  have d2 : domSigmaW % 2 ^ 64 = domSigmaW := Nat.mod_eq_of_lt (by unfold domSigmaW; decide)
  have d3 : domBoundW % 2 ^ 64 = domBoundW := Nat.mod_eq_of_lt (by unfold domBoundW; decide)
  have d4 : domTipW % 2 ^ 64 = domTipW := Nat.mod_eq_of_lt (by unfold domTipW; decide)
  simp only [G.all, G.any, List.foldl, val_and, val_or, Bool.and_eq_true, Bool.or_eq_true, val_eq,
    val_ne, val_ltu, val_le, nv_lit_mod, gbit, Nat.reduceMod, Nat.reducePow, Nat.reduceSub,
    d1, d2, d3, d4, val_eqO E 4 _ _ (by decide)] at h1 h2 h3 h5 h7 h8 h9 h11 h12 h13 h14 h15 h16
  rw [val_isE E 7 _ _ (by decide)] at h4
  rw [val_isE E 4 _ _ (by decide)] at h6 h10
  have ac : ∀ j i, (BExp.var (nargs + j + i)) = c (j + i) := fun j i => by
    simp only [c, Nat.add_assoc]
  simp only [ac] at h4 h6 h10
  obtain ⟨h2a, h2b⟩ := h2
  obtain ⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩ := h3
  obtain ⟨⟨h9a, h9b⟩, h9c⟩ := h9
  obtain ⟨⟨⟨⟨h15a, h15b⟩, h15c⟩, h15d⟩, h15e⟩ := h15
  exact ⟨h1, h2a, h2b, h3a, h3b, h3c, h3d, h4, h5, h6, h7, h8, h9a, h9b, h9c, h10, h11, h12, h13,
    by simpa using h14, h15a, h15b, h15c, h15d, h15e, h16⟩

#assert_std_axioms blockEnv_sat ev_o ev_c blockProg_spec guards_hold

end PanZk.Layerless.ChainProg

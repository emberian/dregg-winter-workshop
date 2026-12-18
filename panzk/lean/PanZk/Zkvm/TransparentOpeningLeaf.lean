import PanZk.Zkvm.TransparentOpeningLeaf0

/-! # A later stage's leaf lanes from their runs

A stage after `0` (`leafSrc`, its body `SemVmQueryPhase.leafProg`) runs one lane per query of the
stage. Lane `j`, with `pp` previous queries consumed and `ep` sent symbols read, takes the previous
query `a` at the cell `pPrev + pp`, the fiber index `q = a >>> k`, checks that the stage's query
list holds `q` at the cell `pL + j`, and scans the fiber's `2^k` positions `q 2^k + t`: a position
the previous stage queried next (`pp < K'` and the cell `pPrev + pp` holds it) takes the previous
stage's fold from its table (cell `pF + 3 pp`) and consumes it, any other position the next sent
symbol (five words from the word `2 pExt + 5 ep`). It hashes the symbols' words and the leaf address,
checks queue item `j`, folds the symbols and checks the fold against its table, checks at the last
lane that the sent symbols are all read, and calls lane `j + 1` while previous queries remain.

`scanW` is the scan on the values the lane reads; `tri_leafProg` proves that one lane, over the
real sponge, establishes `LeafLane`. -/

namespace PanZk.Zkvm.TransparentOpeningLeaf

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.SemVmTranscript (TxArena)
open PanZk.Zkvm.TransparentOpeningClimb (digW digW_congr Ids tri_thenK tri_constI tri_xorI tri_andI tri_addI tri_subI
  tri_ltuI tri_shiftI tri_muxI tri_notI tri_eqI tri_addKI tri_idx3I tri_readCellsI tri_neqI tri_orAllI tri_trapI
  getD_mem_of zip_getD_mem take_getD sub_maskOf)
open PanZk.Zkvm.TransparentOpeningSponge (stAfter ids_app ids_cons ids_nil ids_mono)
open PanZk.Zkvm.TransparentOpeningLeaf0 (tri_consReadI tri_spongeWordsI)
open PanZk.Zkvm.TransparentOpeningSound (advVal extW)
open PanZk.Zkvm.TransparentOpeningFold (chalArr)
open PanZk.Zkvm.TransparentOpeningQuery (CalledR)
open Dsig.Spine.BinPcsVerify (Subspaces foldFiber)

set_option autoImplicit false

/-! ## The scan -/

/-- One position `pos` of the scan on the values the lane reads: with `pp` previous queries
consumed and `ep` sent symbols read, whether the previous stage queried `pos` next, and the symbol's
five words: the previous stage's table cell `pF + 3 pp`, or the arena's five words from the word
`ext2 + 5 ep`. -/
def scanStep (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev pF ext2 kp pos pp ep : BitVec 64) :
    Bool × List (BitVec 64) :=
  let hit := decide (pp.toNat < kp.toNat) && ((H (pPrev + pp)).1 == pos)
  (hit, if hit then (List.range 5).map (cellWord H (pF + ((pp <<< 1) + pp)))
    else (List.range 5).map fun i => heapStream H 0#64 ((ext2 + ((ep <<< 2) + ep)).toNat + i))

/-- The scan after `t` positions `qk + 0, …`: previous queries consumed, sent symbols read, the
symbols' words. -/
def scanW (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev pF ext2 kp qk pp0 ep0 : BitVec 64) :
    Nat → BitVec 64 × BitVec 64 × List (BitVec 64)
  | 0 => (pp0, ep0, [])
  | t + 1 =>
    let s := scanW H pPrev pF ext2 kp qk pp0 ep0 t
    let r := scanStep H pPrev pF ext2 kp (qk + BitVec.ofNat 64 t) s.1 s.2.1
    (if r.1 then s.1 + 1#64 else s.1, if r.1 then s.2.1 else s.2.1 + 1#64, s.2.2 ++ r.2)

theorem scanStep_length (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev pF ext2 kp pos pp ep : BitVec 64) :
    (scanStep H pPrev pF ext2 kp pos pp ep).2.length = 5 := by
  unfold scanStep; dsimp only; split <;> simp

theorem scanW_length (H : BitVec 64 → BitVec 64 × BitVec 64) (pPrev pF ext2 kp qk pp0 ep0 : BitVec 64) :
    ∀ t, (scanW H pPrev pF ext2 kp qk pp0 ep0 t).2.2.length = 5 * t
  | 0 => rfl
  | t + 1 => by
    simp only [scanW, List.length_append, scanW_length H pPrev pF ext2 kp qk pp0 ep0 t, scanStep_length]
    omega

/-- One position of the scan as the lane runs it (`leafProg`'s loop body at the position `pos`). -/
def scanBody (kp pPrev pF ext2 z pp ep : Nat) (syms : List Nat) (pos : Nat) :
    SP (ForInStep (Nat × Nat × List Nat)) := do
  let inr ← SP.ltu pp kp
  let pa ← SP.add pPrev pp
  let (pv, _) ← SP.consRead inr pa
  let hit0 ← SP.eq pv pos
  let hit ← SP.and inr hit0
  let miss ← SP.not hit
  let fa ← idx3 pF pp
  let fw ← readCells hit fa 3
  let ep4 ← SP.shl ep 2
  let ep5 ← SP.add ep4 ep
  let wa ← SP.add ext2 ep5
  let ew ← arenaWordsDyn miss wa 5
  let sym ← (List.range 5).mapM fun i => SP.mux hit (fw.getD i z) (ew.getD i z)
  let syms := syms ++ sym
  let pp' ← SP.sub pp hit
  let ep' ← SP.sub ep miss
  pure (ForInStep.yield (pp', ep', syms))

theorem maskOf_and (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by
  cases a <;> cases b <;> simp [maskOf]

theorem not_maskOf (a : Bool) : ~~~maskOf a = maskOf (!a) := by
  cases a <;> simp [maskOf]

/-! ## Step rules -/

section Steps

variable (E : Env)

/-- `arenaWordsDyn` without a parity, under any enable: when it is set, word `j` read is the heap's
word `wa + j` from cell `0`. -/
theorem tri_arenaWordsDynI (I : List Nat) (en wa k : Nat) (hen : en ∈ I) (hwa : wa ∈ I) :
    Tri E (fun n _ => Ids I n) (arenaWordsDyn en wa k) (fun ws n _ => Ids (ws ++ I) n ∧ (ws.length = k ∧
      ((E.w en).getLsbD 0 = true → ∀ j < k, E.w (ws.getD j 0) = heapStream E.heap 0#64 ((E.w wa).toNat + j)))) := by
  have hmono : Mono fun n (_ : Nat) => Ids I n := fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega
  by_cases hb : (E.w en).getLsbD 0 = true
  · exact tri_conseq E (tri_frame E (tri_arenaWordsDyn E en wa k _ none hb (by rw [BitVec.ofNat_toNat,
      BitVec.setWidth_eq]) (E.w wa).isLt (Or.inl rfl)) _ hmono) (fun n e h => ⟨⟨h en hen, h wa hwa⟩, h⟩)
      fun ws n e ⟨⟨h3, h4, h5⟩, hI⟩ => ⟨fun x hx => (List.mem_append.mp hx).elim (h4 x) (hI x), h3, fun _ => h5⟩
  · unfold arenaWordsDyn
    refine tri_bind E (tri_constI E I 0#64) fun z => ?_
    refine tri_bind E (tri_conseq E (tri_shiftI E (z :: I) wa _ (List.mem_cons_of_mem _ hwa)) (fun _ _ h => h.1)
      fun _ _ _ h => h.1) fun ca => ?_
    refine tri_bind E (tri_readCellsI E (ca :: z :: I) en ca ((k + 2) / 2) (by simp [hen]) (by simp)) fun ws => ?_
    dsimp only
    have hm : Mono fun n (_ : Nat) => Ids (ws ++ ca :: z :: I) n := fun _ _ _ _ h _ hI x hx => by
      have := hI x hx; omega
    refine tri_conseq E (tri_frame E (tri_muxMap E wa (fun i => ws.getD (i + 1) z) (fun i => ws.getD i z) (List.range k))
      _ hm) (fun n e h => ⟨⟨h.1 wa (by simp [hwa]), fun i _ => ⟨h.1 _ (getD_mem_of (by simp) fun x hx => List.mem_append_left _ hx),
        h.1 _ (getD_mem_of (by simp) fun x hx => List.mem_append_left _ hx)⟩⟩, h.1⟩)
      fun rs n e ⟨⟨hl, hrs, _⟩, hI⟩ => ⟨fun x hx => (List.mem_append.mp hx).elim (hrs x) fun hx =>
        hI x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))), by simp [hl],
        fun h => absurd h hb⟩

/-- **One position of the scan.** The symbol's words, the counts after it, and the value ids below
the counter, as `scanStep` on the values at the ids. -/
theorem tri_scanBodyI (I : List Nat) (kp pPrev pF ext2 z pp ep pos : Nat) (syms : List Nat)
    (hkp : kp ∈ I) (hpPrev : pPrev ∈ I) (hpF : pF ∈ I) (hext2 : ext2 ∈ I) (hz : z ∈ I) (hpp : pp ∈ I)
    (hep : ep ∈ I) (hpos : pos ∈ I) :
    Tri E (fun n _ => Ids I n) (scanBody kp pPrev pF ext2 z pp ep syms pos) (fun r n _ => ∃ pp' ep' sym,
      r = .yield (pp', ep', syms ++ sym) ∧ Ids (sym ++ pp' :: ep' :: I) n ∧ sym.length = 5 ∧
      (E.w pp' = (if (scanStep E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w pos) (E.w pp) (E.w ep)).1
          then E.w pp + 1#64 else E.w pp) ∧
        E.w ep' = (if (scanStep E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w pos) (E.w pp) (E.w ep)).1
          then E.w ep else E.w ep + 1#64) ∧
        ∀ i < 5, E.w (sym.getD i 0) =
          (scanStep E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w pos) (E.w pp) (E.w ep)).2.getD i 0#64)) := by
  unfold scanBody
  refine tri_thenK E (tri_ltuI E I pp kp hpp hkp) fun inr => ?_
  refine tri_thenK E (tri_addI E _ pPrev pp (by simp [hpPrev]) (by simp [hpp])) fun pa => ?_
  refine tri_thenK E (tri_consReadI E _ inr pa (by simp) (by simp)) fun pv2 => ?_
  rcases pv2 with ⟨pv, pv'⟩
  dsimp only
  refine tri_thenK E (tri_eqI E _ pv pos (by simp) (by simp [hpos])) fun hit0 => ?_
  refine tri_thenK E (tri_andI E _ inr hit0 (by simp) (by simp)) fun hit => ?_
  refine tri_thenK E (tri_notI E _ hit (by simp)) fun miss => ?_
  refine tri_thenK E (tri_idx3I E _ pF pp (by simp [hpF]) (by simp [hpp])) fun fa => ?_
  refine tri_thenK E (tri_readCellsI E _ hit fa 3 (by simp) (by simp)) fun fw => ?_
  refine tri_thenK E (tri_shiftI E _ ep _ (by simp [hep])) fun ep4 => ?_
  refine tri_thenK E (tri_addI E _ ep4 ep (by simp) (by simp [hep])) fun ep5 => ?_
  refine tri_thenK E (tri_addI E _ ext2 ep5 (by simp [hext2]) (by simp)) fun wa => ?_
  refine tri_thenK E (tri_arenaWordsDynI E _ miss wa 5 (by simp) (by simp)) fun ew => ?_
  -- the symbol's words
  let J := ew ++ wa :: ep5 :: ep4 :: (fw ++ fa :: miss :: hit :: hit0 :: pv :: pv' :: pa :: inr :: I)
  have hmJ : Mono fun n (_ : Nat) => Ids J n := fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega
  refine tri_bind E (tri_conseq E (tri_frame E (tri_muxMap E hit (fun i => fw.getD i z) (fun i => ew.getD i z)
    (List.range 5)) _ hmJ) (fun n e h => ⟨⟨h hit (by simp), fun i _ => ⟨h _ (getD_mem_of (by simp [hz])
      fun x hx => by simp [hx]), h _ (getD_mem_of (by simp [hz]) fun x hx => by simp [hx])⟩⟩, h⟩)
    fun _ _ _ h => h) fun sym => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_subI E (sym ++ J) pp hit (by simp [J, hpp]) (by simp [J]))
    (fun _ _ => sym.length = 5 ∧ ∀ j (hj : j < 5), E.w (sym.getD j 0) =
      if (E.w hit).getLsbD 0 then E.w (fw.getD j z) else E.w (ew.getD j z)) fun _ _ _ _ _ _ h => h)
    (fun n e ⟨⟨hl, hs, hv⟩, hI⟩ => ⟨fun x hx => (List.mem_append.mp hx).elim (hs x) (hI x), by simpa using hl,
      fun j hj => by have := hv j (by simpa using hj); simpa [List.getElem_range] using this⟩)
    fun _ _ _ h => h) fun pp' => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_subI E (pp' :: (sym ++ J)) ep miss (by simp [J, hep]) (by simp [J]))
    (fun _ _ => E.w pp' = E.w pp - E.w hit ∧ sym.length = 5 ∧ ∀ j (hj : j < 5), E.w (sym.getD j 0) =
      if (E.w hit).getLsbD 0 then E.w (fw.getD j z) else E.w (ew.getD j z)) fun _ _ _ _ _ _ h => h)
    (fun n e ⟨⟨hI, hpp⟩, hsl, hsv⟩ => ⟨hI, hpp, hsl, hsv⟩) fun _ _ _ h => h) fun ep' => ?_
  refine tri_ret E _ fun n e ⟨⟨hI, hep'⟩, hpp', hsl, hsv⟩ => ?_
  refine fun h_ew h_wa h_ep5 h_ep4 h_fw h_fa h_miss h_hit h_hit0 h_pv h_pa h_inr => ⟨pp', ep', sym, rfl, ?_, hsl, ?_⟩
  · simp only [J] at hI
    idstac hI
  · obtain ⟨hewl, hewv⟩ := h_ew
    obtain ⟨hfwl, hfwv⟩ := h_fw
    have hb : E.w hit = maskOf (scanStep E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w pos) (E.w pp)
        (E.w ep)).1 := by
      unfold scanStep
      dsimp only
      rw [h_hit, h_inr, h_hit0, maskOf_and]
      by_cases hlt : (E.w pp).toNat < (E.w kp).toNat
      · have hv := (h_pv (by rw [h_inr, PanZk.Zkvm.TransparentReplay.maskOf_bit]; simpa using hlt)).1
        rw [hv, h_pa]
        by_cases he : (E.heap (E.w pPrev + E.w pp)).1 = E.w pos
        · simp [hlt, he]
        · have hne : ((E.heap (E.w pPrev + E.w pp)).1 == E.w pos) = false := by simpa using he
          simp [hlt, he, hne]
      · simp [hlt]
    have hsc2 : (scanStep E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w pos) (E.w pp) (E.w ep)).2 =
        if (scanStep E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w pos) (E.w pp) (E.w ep)).1 then
          (List.range 5).map (cellWord E.heap (E.w pF + ((E.w pp <<< 1) + E.w pp)))
        else (List.range 5).map fun i => heapStream E.heap 0#64 ((E.w ext2 + ((E.w ep <<< 2) + E.w ep)).toNat + i) := rfl
    generalize scanStep E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w pos) (E.w pp) (E.w ep) = sc at hb hsc2 ⊢
    refine ⟨by rw [hpp', hb, sub_maskOf], by rw [hep', h_miss, hb, not_maskOf, sub_maskOf]; cases sc.1 <;> rfl,
      fun i hi => ?_⟩
    rw [hsv i hi, hb, PanZk.Zkvm.TransparentReplay.maskOf_bit, hsc2]
    have hgd : ∀ (l : List Nat) (d d' : Nat), i < l.length → l.getD i d = l.getD i d' := fun l d d' h => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    cases hsb : sc.1
    · have hm : (E.w miss).getLsbD 0 = true := by rw [h_miss, hb, hsb, not_maskOf, PanZk.Zkvm.TransparentReplay.maskOf_bit]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hgd ew z 0 (by omega), hewv hm i hi, h_wa, h_ep5, h_ep4]
      simp [List.getD_eq_getElem?_getD, hi]
    · have hh : (E.w hit).getLsbD 0 = true := by rw [hb, hsb, PanZk.Zkvm.TransparentReplay.maskOf_bit]
      simp only [↓reduceIte]
      rw [hgd fw z 0 (by omega), hfwv hh i (by omega), h_fa]
      simp [List.getD_eq_getElem?_getD, hi]

end Steps

/-! ## The scan loop -/

section Loop

variable (E : Env)

/-- `leafProg`'s loop body at position `t`: the position `qk + t`, then `scanBody`. -/
def scanLoopBody (kp pPrev pF ext2 z qk : Nat) (t : Nat) (s : Nat × Nat × List Nat) :
    SP (ForInStep (Nat × Nat × List Nat)) :=
  if t = 0 then pure qk >>= fun pos => scanBody kp pPrev pF ext2 z s.1 s.2.1 s.2.2 pos
  else SP.addK qk (BitVec.ofNat 64 t) >>= fun pos => scanBody kp pPrev pF ext2 z s.1 s.2.1 s.2.2 pos

/-- What the scan loop has established after `i` positions, its state `b`. -/
def ScanInv (I : List Nat) (kp pPrev pF ext2 qk pp0 ep0 : Nat) (i : Nat) (b : Nat × Nat × List Nat) (n : Nat) : Prop :=
  Ids (b.2.2 ++ b.1 :: b.2.1 :: I) n ∧ b.2.2.length = 5 * i ∧
    E.w b.1 = (scanW E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w qk) (E.w pp0) (E.w ep0) i).1 ∧
    E.w b.2.1 = (scanW E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w qk) (E.w pp0) (E.w ep0) i).2.1 ∧
    ∀ m < 5 * i, E.w (b.2.2.getD m 0) =
      (scanW E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w qk) (E.w pp0) (E.w ep0) i).2.2.getD m 0#64

/-- **The scan loop** over `N` positions from `qk`: its state is `scanW`'s. -/
theorem tri_scanLoopI (I : List Nat) (kp pPrev pF ext2 z qk pp0 ep0 N : Nat) (hkp : kp ∈ I) (hpPrev : pPrev ∈ I)
    (hpF : pF ∈ I) (hext2 : ext2 ∈ I) (hz : z ∈ I) (hqk : qk ∈ I) (hpp0 : pp0 ∈ I) (hep0 : ep0 ∈ I) :
    Tri E (fun n _ => Ids I n) (forIn (List.range N) (pp0, ep0, ([] : List Nat)) (scanLoopBody kp pPrev pF ext2 z qk))
      (fun b n _ => ScanInv E I kp pPrev pF ext2 qk pp0 ep0 N b n) := by
  refine tri_conseq E (tri_forIn E (List.range N) _ (fun i b n _ => ScanInv E I kp pPrev pF ext2 qk pp0 ep0 i b n) ?_
    (pp0, ep0, [])) (fun n _ h => ⟨fun x hx => by
      simp only [List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx <;> first | exact h _ hpp0 | exact h _ hep0 | exact h _ hx,
      rfl, rfl, rfl, fun m hm => absurd hm (by omega)⟩)
    fun b n e h => by simpa using h
  intro i hi b
  simp only [List.getElem_range]
  obtain ⟨pp, ep, syms⟩ := b
  let J := syms ++ pp :: ep :: I
  let F : Prop := syms.length = 5 * i ∧
    E.w pp = (scanW E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w qk) (E.w pp0) (E.w ep0) i).1 ∧
    E.w ep = (scanW E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w qk) (E.w pp0) (E.w ep0) i).2.1 ∧
    ∀ m < 5 * i, E.w (syms.getD m 0) =
      (scanW E.heap (E.w pPrev) (E.w pF) (E.w ext2) (E.w kp) (E.w qk) (E.w pp0) (E.w ep0) i).2.2.getD m 0#64
  have hJ : ∀ x ∈ I, x ∈ J := fun x hx => by simp [J, hx]
  -- the step from a position id `pos` whose value is `qk + i`
  have hstep : ∀ (K : List Nat) (pos : Nat), (∀ x ∈ J, x ∈ K) → pos ∈ K →
      Tri E (fun n _ => Ids K n) (scanBody kp pPrev pF ext2 z pp ep syms pos)
        (fun r n e => E.w pos = E.w qk + BitVec.ofNat 64 i → F →
          ∃ b', r = .yield b' ∧ ScanInv E I kp pPrev pF ext2 qk pp0 ep0 (i + 1) b' n) := by
    intro K pos hK hpos
    refine tri_conseq E (tri_scanBodyI E K kp pPrev pF ext2 z pp ep pos syms (hK _ (hJ _ hkp)) (hK _ (hJ _ hpPrev))
      (hK _ (hJ _ hpF)) (hK _ (hJ _ hext2)) (hK _ (hJ _ hz)) (hK _ (by simp [J])) (hK _ (by simp [J])) hpos)
      (fun _ _ h => h) fun r n e ⟨pp', ep', sym, hr, hI, hsl, hpv, hev, hsv⟩ hposv ⟨hsyl, hpp, hep, hsy⟩ => ?_
    refine ⟨_, hr, fun x hx => ?_, by simp [hsyl, hsl]; omega, ?_, ?_, fun m hm => ?_⟩
    · simp only [List.append_assoc, List.mem_append, List.mem_cons] at hx
      apply hI
      simp only [List.mem_append, List.mem_cons]
      rcases hx with hx | hx | rfl | rfl | hx
      · exact Or.inr (Or.inr (Or.inr (hK _ (by simp [J, hx]))))
      · exact Or.inl hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (hK _ (hJ _ hx))))
    · rw [hpv, hposv, hpp, hep]; rfl
    · rw [hev, hposv, hpp, hep]; rfl
    · by_cases hm' : m < 5 * i
      · rw [SpTri.getD_append_lt _ _ _ _ (by omega), hsy m hm']
        simp only [scanW]
        rw [SpTri.getD_append_lt _ _ _ _ (by rw [scanW_length]; omega)]
      · rw [SpTri.getD_append_ge _ _ _ _ (by omega), hsyl, hsv _ (by omega), hposv, hpp, hep]
        simp only [scanW]
        rw [SpTri.getD_append_ge _ _ _ _ (by rw [scanW_length]; omega), scanW_length]
  refine tri_conseq E (tri_frame E (?_ : Tri E (fun n _ => Ids J n) (scanLoopBody kp pPrev pF ext2 z qk i (pp, ep, syms))
      (fun r n e => F → ∃ b', r = .yield b' ∧ ScanInv E I kp pPrev pF ext2 qk pp0 ep0 (i + 1) b' n))
    (fun _ _ => F) fun _ _ _ _ _ _ h => h) (fun n e ⟨hI, h⟩ => ⟨hI, h⟩) fun r n e ⟨h, hF⟩ => h hF
  unfold scanLoopBody
  split
  · rename_i h0
    subst h0
    refine TransparentOpeningField.tri_pure_bind E ?_
    exact tri_conseq E (hstep J qk (fun x hx => hx) (by simp [J, hqk])) (fun _ _ h => h)
      fun r n e h hF => h (by simp) hF
  · refine tri_bind E (tri_addKI E J qk _ (by simp [J, hqk])) fun pos => ?_
    refine tri_conseq E (tri_frame E (hstep (pos :: J) pos (fun x hx => List.mem_cons_of_mem _ hx) List.mem_cons_self)
      (fun _ _ => E.w pos = E.w qk + BitVec.ofNat 64 i) fun _ _ _ _ _ _ h => h) (fun n e ⟨hI, hv⟩ => ⟨hI, hv⟩)
      fun r n e ⟨h, hv⟩ hF => h hv hF

end Loop

/-! ## The fold check of a later stage's lane -/

open PanZk.Zkvm.TransparentOpeningFold (tri_stageChals tri_foldSP tri_foldBad tri_foldBad_lt chalArr_getD
  stageChals_grows foldSP_grows)

/-- What a later stage's fold check establishes: under the constant `1` at `one`, a fiber index at
`q` below `2 ^ h` and `5 · 2^k` symbol words `syms`, a clear result means the cell `pF + 3 idx` holds
the fold of the symbols (five words each). -/
def FoldLFact (E : Env) (tws : Subspaces) (st : QpStage) (one q pF idx : Nat) (syms : List Nat) (badF : Nat) :
    Prop :=
  E.w one = 1#64 → (E.w q).toNat < 2 ^ st.h → syms.length = 5 * 2 ^ st.k → (E.w badF).getLsbD 0 = false →
    advVal E.heap (E.w pF + ((E.w idx <<< 1) + E.w idx)) =
      foldFiber tws (chalArr (heapStream E.heap 0#64) st) (E.w q).toNat st.k st.step
        ((List.range (2 ^ st.k)).map fun t => extW (fun m => E.w (syms.getD m 0)) (5 * t))

/-- **The fold check of a later stage's lane** (`stageChals`, the symbols' field values from their
words, `foldSP`, `foldBad`), its fact deferred to the end of the lane. -/
theorem tri_foldLK {β : Type} (E : Env) (tws : Subspaces) (st : QpStage) (I : List Nat)
    (one q pF idx : Nat) (syms : List Nat) (hone : one ∈ I) (hq : q ∈ I) (hpF : pF ∈ I)
    (hidx : idx ∈ I) (hsyms : ∀ x ∈ syms, x ∈ I) (hab : st.ab.length = st.k) (hh : st.h < 64)
    (rest : Nat → SP β) (Q : β → Nat → Nat → Prop)
    (hk : ∀ badF, Tri E (fun n _ => Ids (badF :: I) n) (rest badF)
      (fun b n e => FoldLFact E tws st one q pF idx syms badF → Q b n e)) :
    Tri E (fun n _ => Ids I n) (stageChals one st >>= fun chs =>
      (List.range (2 ^ st.k)).mapM (fun t => SP.extFromWords ((syms.drop (5 * t)).take 5)) >>= fun fs =>
      foldSP tws st.step st.k st.h q chs fs >>= fun f =>
      foldBad pF idx f >>= rest) Q := by
  have hI : Mono fun n (_ : Nat) => Ids I n := fun _ _ _ _ h _ hI x hx => by have := hI x hx; omega
  by_cases hF : E.w one = 1#64 ∧ (E.w q).toNat < 2 ^ st.h ∧ syms.length = 5 * 2 ^ st.k
  · obtain ⟨h1, hql, hsl⟩ := hF
    let W := heapStream E.heap 0#64
    refine tri_bind E (tri_stageChals E _ hI one (fun n _ h => ⟨h one hone, h1⟩) st) fun chs => ?_
    let CH : Prop := chs.length = st.ab.length ∧ ∀ l < st.ab.length,
      E.x (chs.getD l (0, 0)).1 = extW W (st.ab.getD l (0, 0)).1 ∧ E.x (chs.getD l (0, 0)).2 = extW W (st.ab.getD l (0, 0)).2
    let R1 : Nat → Nat → Prop := fun n e => Ids I n ∧ (∀ p ∈ chs, p.1 < e ∧ p.2 < e) ∧ CH
    have hR1 : Mono R1 := fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
      ⟨hI n e n' e' hn he h1, fun p hp => ⟨by have := (h2 p hp).1; omega, by have := (h2 p hp).2; omega⟩, h3⟩
    let f : Nat → BitVec 64 := fun m => E.w (syms.getD m 0)
    refine tri_bind E (tri_conseq E (TransparentOpeningField.tri_chunks E syms f (fun _ _ => rfl) R1 hR1
      (List.range (2 ^ st.k)) fun t ht => by rw [hsl]; have := List.mem_range.mp ht; omega)
      (fun n e ⟨hIn, hl, hb, hv⟩ => ⟨⟨hIn, hb, hl, hv⟩, fun x hx => hIn x (hsyms x hx)⟩)
      fun _ _ _ h => h) fun fs => ?_
    let S := (List.range (2 ^ st.k)).map fun t => extW f (5 * t)
    let SY : Prop := fs.length = 2 ^ st.k ∧ ∀ t < 2 ^ st.k, E.x (fs.getD t 0) = S.getD t 0
    let R2 : Nat → Nat → Prop := fun n e => R1 n e ∧ ∀ y ∈ fs, y < e
    have hR2 : Mono R2 := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hR1 n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega⟩
    have hfold : CH → SY → Tri E (fun n e => R2 n e ∧ q < n ∧
        (∀ l < st.k, (chs.getD l (0, 0)).1 < e ∧ (chs.getD l (0, 0)).2 < e) ∧ ∀ y ∈ fs, y < e)
        (foldSP tws st.step st.k st.h q chs fs)
        (fun f' n e => R2 n e ∧ f' < e ∧ E.x f' = foldFiber tws (chalArr W st) (E.w q).toNat st.k st.step S) := by
      rintro ⟨hcl, hcv⟩ ⟨hfl, hfv⟩
      refine tri_foldSP E R2 hR2 tws st.step st.k st.h q chs fs (chalArr W st) S hql hh (fun l hl => ?_)
        hfl (by simp [S]) fun t ht => hfv t ht
      · rw [chalArr_getD W st l hl]
        exact hcv l (by omega)
    refine tri_bind E (tri_conseq E (tri_assume E (CH ∧ SY) (foldSP_grows ..) fun h => hfold h.1 h.2)
      (fun n e ⟨⟨⟨hIn, hb, hch⟩, _⟩, hfl, hfb, hfv⟩ => ⟨⟨hch, by simpa using hfl, fun t ht => by
          rw [hfv t (by simpa using ht)]
          simp [S, List.getD_eq_getElem?_getD, ht]⟩, ⟨⟨hIn, hb, hch⟩, hfb⟩, hIn q hq,
        fun l hl => by
          have hl' : l < chs.length := by rw [hch.1, hab]; exact hl
          exact hb _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']; exact List.getElem_mem hl'),
        hfb⟩)
      fun _ _ _ h => h) fun fv => ?_
    let FV : Prop := E.x fv = foldFiber tws (chalArr W st) (E.w q).toNat st.k st.step S
    let R3 : Nat → Nat → Prop := fun n e => Ids I n ∧ FV
    have hR3 : Mono R3 := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hI n e n' e' hn he h1, h2⟩
    refine tri_bind E (tri_conseq E (tri_foldBad E R3 hR3 pF idx fv)
      (fun n e ⟨⟨⟨hIn, _⟩, _⟩, hf, hfv⟩ => ⟨⟨hIn, hfv⟩, hIn pF hpF, hIn idx hidx, hf⟩) fun _ _ _ h => h) fun badF => ?_
    let G : Prop := FV ∧ ((E.w badF).getLsbD 0 = false → advVal E.heap (E.w pF + ((E.w idx <<< 1) + E.w idx)) = E.x fv)
    refine tri_conseq E (tri_frame E (hk badF) (fun _ _ => G) fun _ _ _ _ _ _ h => h)
      (fun n e ⟨⟨hIn, hfv⟩, hb, hv⟩ => ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact hIn x hx, hfv, hv⟩) fun r n e ⟨hQ, hfv, hv⟩ => hQ fun _ _ _ hb => (hv hb).trans hfv
  · refine PanZk.Zkvm.SpTri.tri_seq E (stageChals_grows ..) hI fun chs => ?_
    refine PanZk.Zkvm.SpTri.tri_seq E (SpGrows.grows_mapM _ (fun _ => SpGrows.grows_extFromWords _) _) hI fun fs => ?_
    refine PanZk.Zkvm.SpTri.tri_seq E (foldSP_grows ..) hI fun fv => ?_
    refine tri_bind E (tri_foldBad_lt E _ hI pF idx fv) fun badF => ?_
    refine tri_conseq E (hk badF) (fun n e ⟨hIn, hb⟩ x hx => ?_) fun _ _ _ h => h fun h1 hql hsl _ => absurd ⟨h1, hql, hsl⟩ hF
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact hIn x hx

/-! ## A leaf lane of a later stage -/

section Lane

variable (E : Env)

theorem tri_callNextRI (I : List Nat) (c k a0 a1 : Nat) (cs : List Nat) (hc : c ∈ I) (hk : k ∈ I) (h0 : a0 ∈ I)
    (h1 : a1 ∈ I) (hcs : ∀ x ∈ cs, x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.callNext c k a0 a1 cs) (fun a n _ => Ids (a :: I) n ∧
      ((E.w c).getLsbD 0 = true → CalledR E (E.w k) (E.w a0) (E.w a1) (cs.map E.w) (E.w a))) :=
  tri_conseq E (tri_emit E (.call c k a0 a1 cs true) rfl rfl _) (fun _ _ h => h)
    fun a n e ⟨hI, hn, hsat⟩ => ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hn]; show x < x + 1; omega
      · have := hI x hx; rw [hn]; show x < a + 1; omega, fun hb => by
      obtain ⟨f, rep, hmem, hst, hret⟩ := hsat (hI c hc) (hI k hk) (hI a0 h0) (hI a1 h1) (fun x hx => hI x (hcs x hx)) hb
      exact ⟨f, rep, hmem, hst, hret.symm⟩⟩

theorem tri_leafAddrI (I : List Nat) (tree q : Nat) (hq : q ∈ I) :
    Tri E (fun n _ => Ids I n) (leafAddrWord tree q) (fun a n _ => Ids (a :: I) n ∧
      E.w a = BitVec.ofNat 64 ((tree % 256) <<< 56) ^^^ E.w q) := by
  unfold leafAddrWord
  split
  · rename_i h0
    exact tri_ret E q fun n _ h => ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h _ hq
      · exact h x hx, by rw [h0]; simp⟩
  · refine tri_bind E (tri_constI E I _) fun c => ?_
    exact tri_conseq E (tri_frame E (tri_xorI E (c :: I) c q List.mem_cons_self (List.mem_cons_of_mem _ hq))
      (fun _ _ => E.w c = BitVec.ofNat 64 ((tree % 256) <<< 56)) fun _ _ _ _ _ _ h => h) (fun _ _ h => h)
      fun a n _ ⟨⟨hI, hv⟩, hc⟩ => ⟨PanZk.Zkvm.TransparentOpeningClimb.ids_cons_drop hI, by rw [hv, hc]⟩

/-- **What a later stage's leaf lane establishes**, its lane `j = E.w 0`, previous count
`K' = E.w 1`, carried `pp, ep, pPrev, pF, pL, pExt, pQ, nExt, pFo` (`E.w 2 .. E.w 10`) and its
return value `ret`: with `a` the previous query at the cell `pPrev + pp`, `q = a >>> k`, the scan
`scanW` of the fiber's positions from `q << k`: the stage's query list holds `q` at `pL + j`, queue
item `j` is `q + 2^h` and the digest of the symbols' words and the leaf address; when `q < 2^h`,
the table cell `pFo + 3 idx` holds the fold of the symbols; if no previous query remains, every
sent symbol was read (`ep = nExt`) and the lane returns `j + 1`; else it returns what lane `j + 1`
returns. -/
def LeafLane (E : Env) (tws : Subspaces) (st : QpStage) (tree rid : Nat) (last : Bool) (ret : BitVec 64) : Prop :=
  let H := E.heap
  let a := (H (E.w 4 + E.w 2)).1
  let q := (PanZk.Zkvm.WordCompile.ShiftOp.srl st.k.toUInt8).eval a
  let qk := (PanZk.Zkvm.WordCompile.ShiftOp.sll st.k.toUInt8).eval q
  let ext2 := (PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval (E.w 7)
  let S := scanW H (E.w 4) (E.w 5) ext2 (E.w 1) qk (E.w 2) (E.w 3) (2 ^ st.k)
  let addr := BitVec.ofNat 64 ((tree % 256) <<< 56) ^^^ q
  let U := S.2.2 ++ [addr]
  let qa := E.w 8 + E.w 0 <<< 2
  let idx := if last then q else E.w 0
  (H (E.w 6 + E.w 0)).1 = q ∧
  cellWord H qa 0 = q + BitVec.ofNat 64 (2 ^ st.h) ∧
  digW st.dw (fun i => cellWord H qa (1 + i)) = digW st.dw (stAfter U 0x1A (U.length / 17 + 1) (U.length / 17 + 1)) ∧
  (q.toNat < 2 ^ st.h → advVal H (E.w 10 + ((idx <<< 1) + idx)) =
    foldFiber tws (chalArr (heapStream H 0#64) st) q.toNat st.k st.step
      ((List.range (2 ^ st.k)).map fun t => extW (fun m => S.2.2.getD m 0#64) (5 * t))) ∧
  (S.1.toNat < (E.w 1).toNat → CalledR E (BitVec.ofNat 64 rid) (E.w 0 + 1#64) (E.w 1)
    [S.1, S.2.1, E.w 4, E.w 5, E.w 6, E.w 7, E.w 8, E.w 9, E.w 10] ret) ∧
  (¬ S.1.toNat < (E.w 1).toNat → S.2.1 = E.w 9 ∧ ret = E.w 0 + 1#64)

theorem leafSrc_eq (rid tree : Nat) (tws : Subspaces) (st : QpStage) (last : Bool) (ck : QpChecks) :
    leafSrc rid tree tws st last ck = SP.regionC rid s!"binpcs_leaf{tree}" 1 9 (leafProg rid tree tws st last ck) := rfl

/-- **A leaf lane of a later stage** (`leafProg`), over the real sponge, from its arguments and
carried words (value ids `0 .. 10`): `LeafLane` of its return value. -/
theorem tri_leafProg (E : Env) (hE : E.sponge = PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1F)
    (rid tree : Nat) (tws : Subspaces) (st : QpStage) (last : Bool) (hab : st.ab.length = st.k) (hh : st.h < 64)
    (hdw : st.dw ≤ 6) :
    Tri E (fun n _ => Ids (List.range 11) n) (leafProg rid tree tws st last {})
      (fun a _ _ => LeafLane E tws st tree rid last (E.w a)) := by
  have hqc : st.dw + 1 ≤ 2 * qCells st.dw := by unfold qCells; omega
  generalize hQ : qCells st.dw = QC at hqc
  unfold leafProg
  rw [hQ]
  simp only [ite_true]
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ _) fun selfId => ?_
  refine tri_thenK E (tri_constI E _ 0#64) fun z => ?_
  iterate 11 refine TransparentOpeningField.tri_pure_bind E ?_
  refine tri_thenK E (tri_addI E _ (2 + 2) (2 + 0) (by simp) (by simp)) fun a0 => ?_
  refine tri_thenK E (tri_consReadI E _ one a0 (by simp) (by simp)) fun aa => ?_
  rcases aa with ⟨a, a'⟩
  dsimp only
  refine tri_thenK E (tri_shiftI E _ a _ (by simp)) fun q => ?_
  refine tri_thenK E (tri_addI E _ (2 + 4) 0 (by simp) (by simp)) fun la => ?_
  refine tri_thenK E (tri_consReadI E _ one la (by simp) (by simp)) fun ll => ?_
  rcases ll with ⟨lq, lq'⟩
  dsimp only
  refine tri_thenK E (tri_neqI E _ [lq] [q] (by simp)) fun badL => ?_
  refine tri_thenK E (tri_shiftI E _ q _ (by simp)) fun qk => ?_
  refine tri_thenK E (tri_shiftI E _ (2 + 5) _ (by simp)) fun ext2 => ?_
  refine tri_thenK E (tri_conseq E (tri_scanLoopI E _ 1 (2 + 2) (2 + 3) ext2 z qk (2 + 0) (2 + 1) (2 ^ st.k)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (fun _ _ h => h)
    fun b n _ h => (⟨h.1, h.2⟩ : Ids (b.2.2 ++ b.1 :: b.2.1 :: _) n ∧ _)) fun b => ?_
  rcases b with ⟨pp, ep, syms⟩
  dsimp only
  refine tri_thenK E (tri_leafAddrI E _ tree q (by simp)) fun addr => ?_
  refine tri_thenK E (tri_spongeWordsI E hE st.dw (by omega) _ (syms ++ [addr]) 0x1A fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [hx]
    · simp only [List.mem_singleton] at hx; subst hx; simp) fun d => ?_
  refine tri_thenK E (tri_addKI E _ q _ (by simp)) fun n => ?_
  refine tri_thenK E (tri_shiftI E _ 0 _ (by simp)) fun qo => ?_
  refine tri_thenK E (tri_addI E _ (2 + 6) qo (by simp) (by simp)) fun qc => ?_
  refine tri_thenK E (tri_readCellsI E _ one qc QC (by simp) (by simp)) fun item => ?_
  refine tri_thenK E (tri_neqI E _ (item.take (st.dw + 1)) (n :: d) fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [List.mem_of_mem_take hx]
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · simp [hx]) fun badQ => ?_
  refine tri_thenK E (tri_ltuI E _ pp 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_notI E _ more (by simp)) fun fin => ?_
  refine tri_thenK E (tri_neqI E _ [ep] [2 + 7] (by simp)) fun badE0 => ?_
  refine tri_thenK E (tri_andI E _ badE0 fin (by simp) (by simp)) fun badE => ?_
  refine tri_foldLK E tws st _ one q (2 + 8) (if last then q else 0) syms ?m1 ?m2 ?m3 ?m4 ?m5 hab hh _ _
    fun badF => ?_
  case m1 => simp
  case m2 => simp
  case m3 => simp
  case m4 => split <;> simp
  case m5 => exact fun x hx => by simp [hx]
  refine tri_thenK E (tri_orAllI E _ ([badL, badQ] ++ [badE] ++ [badF]) (by simp)) fun bad => ?_
  refine tri_thenK E (tri_trapI E _ bad (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addKI E _ 0 1#64 (by simp)) fun j1 => ?_
  refine tri_thenK E (tri_callNextRI E _ more selfId j1 1 [pp, ep, 2 + 2, 2 + 3, 2 + 4, 2 + 5, 2 + 6, 2 + 7, 2 + 8]
    (by simp) (by simp) (by simp) (by simp) (by simp)) fun r => ?_
  refine tri_conseq E (tri_muxI E _ more r j1 (by simp) (by simp) (by simp)) (fun _ _ h => h) fun res _ _ ⟨_, h_res⟩ => ?_
  rintro h_call h_j1 h_trap h_bad h_fold h_badE h_badE0 h_fin h_more h_badQ ⟨h_iteml, h_item⟩ h_qc h_qo h_n
    ⟨h_dl, h_d⟩ h_addr ⟨h_syl, h_pp, h_ep, h_sy⟩ h_ext2 h_qk h_badL h_lq h_la h_q h_a h_a0 h_z h_self h_one
  simp only [show (2 : Nat) + 0 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl, show (2 : Nat) + 2 = 4 from rfl,
    show (2 : Nat) + 3 = 5 from rfl, show (2 : Nat) + 4 = 6 from rfl, show (2 : Nat) + 5 = 7 from rfl,
    show (2 : Nat) + 6 = 8 from rfl, show (2 : Nat) + 7 = 9 from rfl, show (2 : Nat) + 8 = 10 from rfl] at *
  have hb1 : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  have hav : E.w a = (E.heap (E.w 4 + E.w 2)).1 := by rw [(h_a hb1).1, h_a0]
  have hqv : E.w q = (PanZk.Zkvm.WordCompile.ShiftOp.srl st.k.toUInt8).eval (E.heap (E.w 4 + E.w 2)).1 := by
    rw [h_q, hav]
  have hz := h_bad h_trap
  unfold LeafLane
  dsimp only
  rw [← hqv, ← h_qk, ← h_ext2]
  generalize hS : scanW E.heap (E.w 4) (E.w 5) (E.w ext2) (E.w 1) (E.w qk) (E.w 2) (E.w 3) (2 ^ st.k) = S at h_pp h_ep h_sy
  have hSl : S.2.2.length = 5 * 2 ^ st.k := by rw [← hS, scanW_length]
  have hsyw : syms.map E.w = S.2.2 := by
    apply List.ext_getElem (by simp [h_syl, hSl])
    intro m h1 h2
    simp only [List.length_map] at h1
    have := h_sy m (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
    simp [this]
  have hU : (syms ++ [addr]).map E.w = S.2.2 ++ [BitVec.ofNat 64 ((tree % 256) <<< 56) ^^^ E.w q] := by
    rw [List.map_append, hsyw, List.map_singleton, h_addr]
  have hUl : (syms ++ [addr]).length = ((syms ++ [addr]).map E.w).length := by simp
  have hqcv : E.w qc = E.w 8 + E.w 0 <<< 2 := by rw [h_qc, h_qo]; rfl
  have hzQ := h_badQ (hz badQ (by simp))
  refine ⟨?_, ?_, ?_, fun hql => ?_, fun hlt => ?_, fun hlt => ?_⟩
  · have := h_badL (hz badL (by simp)) (lq, q) (by simp)
    simp only at this
    rw [(h_lq hb1).1, h_la] at this
    exact this
  · have := hzQ _ (zip_getD_mem (item.take (st.dw + 1)) (n :: d) 0 (by simp; omega) (by simp))
    rw [take_getD item (st.dw + 1) 0 0 (by omega) (by omega), List.getD_cons_zero, h_item hb1 0 (by omega), hqcv, h_n] at this
    exact this
  · apply digW_congr
    intro i hi
    have := hzQ _ (zip_getD_mem (item.take (st.dw + 1)) (n :: d) (i + 1) (by simp; omega) (by simp; omega))
    rw [take_getD item (st.dw + 1) (i + 1) 0 (by omega) (by omega), List.getD_cons_succ, h_item hb1 (i + 1) (by omega), hqcv,
      h_d i hi, hUl, hU] at this
    rw [Nat.add_comm 1 i]
    exact this
  · have hF := h_fold h_one hql h_syl (hz badF (by simp))
    have hidx : E.w (if last then q else 0) = if last then E.w q else E.w 0 := by split <;> rfl
    rw [hidx] at hF
    rw [hF]
    congr 1
    apply List.map_congr_left
    intro t ht
    have htk := List.mem_range.mp ht
    refine TransparentOpeningSound.extW_congr _ _ _ _ fun k hk => ?_
    rw [h_sy _ (by omega)]
  · have hm : (E.w more).getLsbD 0 = true := by
      rw [h_more, PanZk.Zkvm.TransparentReplay.maskOf_bit, h_pp]; simpa using hlt
    have := h_call hm
    rw [h_self, h_j1] at this
    rw [h_res, ite_eq_left hm]
    simpa [h_pp, h_ep] using this
  · have hm : (E.w more).getLsbD 0 = false := by
      rw [h_more, PanZk.Zkvm.TransparentReplay.maskOf_bit, h_pp]; simpa using hlt
    have hE0 : (E.w badE0).getLsbD 0 = false := by
      have := hz badE (by simp)
      rw [h_badE, BitVec.getLsbD_and, h_fin, BitVec.getLsbD_not, hm] at this
      simpa using this
    refine ⟨?_, by rw [h_res, ite_eq_right (by rw [hm]; simp), h_j1]⟩
    rw [← h_ep]
    exact h_badE0 hE0 (ep, 9) (by simp)

#assert_std_axioms scanStep_length scanW_length maskOf_and not_maskOf tri_arenaWordsDynI tri_scanBodyI tri_scanLoopI
  tri_foldLK tri_callNextRI tri_leafAddrI leafSrc_eq tri_leafProg

end Lane

end PanZk.Zkvm.TransparentOpeningLeaf

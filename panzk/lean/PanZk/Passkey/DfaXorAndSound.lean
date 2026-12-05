import PanZk.Passkey.DfaXorAnd

/-! # Soundness of `dfaCircuit`

`dfaCircuit_sound`: if an assignment satisfies `dfaCircuit A sink n pad` and its output form is
`1`, then `A` accepts the `n` bytes the input wires hold followed by `pad` zeros. It holds for
every automaton over bytes whose `sink` is absorbing and not accepting, so it is proved once,
without evaluating any automaton's table. -/

namespace PanZk.Passkey.DfaXorAnd

open PanZk.Zkvm.XorAnd
open Dsig.Automata (FinDfa finDfaAccepts finDfaRunFrom)

set_option autoImplicit false

/-! ## XOR of lists -/

/-- The XOR of a list of bits. -/
def bxor (bs : List Bool) : Bool := bs.foldr (· ^^ ·) false

@[simp] theorem bxor_nil : bxor [] = false := rfl
@[simp] theorem bxor_cons (b : Bool) (bs : List Bool) : bxor (b :: bs) = (b ^^ bxor bs) := rfl

theorem xorL_val (w : Nat → Bool) (ls : List Lin) : (xorL ls).val w = bxor (ls.map (Lin.val w)) := by
  induction ls with
  | nil => simp [xorL]
  | cons l ls ih => simp [xorL, ih]

/-- Over a duplicate-free list, the XOR of `x = y ∧ f x` is `y ∈ xs ∧ f y`. -/
theorem bxor_eq_mem {α : Type} [DecidableEq α] (y : α) (f : α → Bool) :
    ∀ xs : List α, xs.Nodup → bxor (xs.map fun x => decide (y = x) && f x) = (decide (y ∈ xs) && f y)
  | [], _ => by simp
  | x :: xs, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, bxor_cons, bxor_eq_mem y f xs hxs]
    by_cases h : y = x
    · subst h; simp [hx]
    · simp [h]

/-- Dropping entries that are `0` does not change a XOR. -/
theorem bxor_filterMap {α : Type} (xs : List α) (g : α → Option Bool) (f : α → Bool)
    (h : ∀ x ∈ xs, g x = none → f x = false) (h' : ∀ x ∈ xs, ∀ b, g x = some b → b = f x) :
    bxor (xs.filterMap g) = bxor (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun y hy => h' y (List.mem_cons_of_mem _ hy))
    rw [List.filterMap_cons, List.map_cons, bxor_cons]
    cases hg : g x with
    | none => simp [ih', h x (List.mem_cons_self ..) hg]
    | some b => simp [ih', h' x (List.mem_cons_self ..) b hg]

/-! ## The decoder -/

theorem prods_sound (b : Lin) :
    ∀ hs : List Lin, Sound (prods b hs) fun w ps => ps.map (Lin.val w) = hs.map fun h => h.val w && b.val w
  | [] => Sound.pure _ fun _ => rfl
  | h :: hs => by
    refine Sound.bind (Sound.emit h b (Lin.const false)) fun p => ?_
    refine Sound.bind (prods_sound b hs) fun ps => ?_
    exact Sound.pure _ fun w hps hp => by simp [hp, hps]

theorem interleave_length : ∀ hs ps : List Lin, ps.length = hs.length →
    (interleave hs ps).length = 2 * hs.length
  | [], _, _ => by simp [interleave]
  | _ :: _, [], h => by simp at h
  | h :: hs, p :: ps, hl => by
    simp only [interleave, List.length_cons]
    rw [interleave_length hs ps (by simpa using hl)]
    omega

theorem interleave_getElem : ∀ (hs ps : List Lin) (hl : ps.length = hs.length) (i : Nat)
    (hi : i < (interleave hs ps).length),
    (interleave hs ps)[i] =
      if i % 2 = 0 then (hs[i / 2]'(by rw [interleave_length hs ps hl] at hi; omega)).add
        (ps[i / 2]'(by rw [interleave_length hs ps hl] at hi; omega))
      else ps[i / 2]'(by rw [interleave_length hs ps hl] at hi; omega)
  | [], _, _, _, hi => by simp [interleave] at hi
  | _ :: _, [], hl, _, _ => by simp at hl
  | h :: hs, p :: ps, hl, i, hi => by
    match i with
    | 0 => simp [interleave]
    | 1 => simp [interleave]
    | i + 2 =>
      have hl' : ps.length = hs.length := by simpa using hl
      have hi' : i < (interleave hs ps).length := by simp only [interleave, List.length_cons] at hi; omega
      simp only [interleave, List.getElem_cons_succ]
      rw [interleave_getElem hs ps hl' i hi']
      have h2 : (i + 2) / 2 = i / 2 + 1 := by omega
      have h3 : (i + 2) % 2 = i % 2 := by omega
      simp only [h2, h3, List.getElem_cons_succ]

theorem bitsVal_lt (w : Nat → Bool) : ∀ bs : List Lin, bitsVal w bs < 2 ^ bs.length
  | [] => by simp [bitsVal]
  | b :: bs => by
    have := bitsVal_lt w bs
    simp only [bitsVal, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- The minterms: entry `a` of `oneHot bs` is `1` exactly when `bs` denotes `a`. -/
theorem oneHot_sound : ∀ bs : List Lin, Sound (oneHot bs) fun w hs =>
    hs.map (Lin.val w) = (List.range (2 ^ bs.length)).map fun a => decide (bitsVal w bs = a)
  | [] => Sound.pure _ fun w => by simp [bitsVal]
  | b :: bs => by
    refine Sound.bind (oneHot_sound bs) fun hs => ?_
    refine Sound.bind (prods_sound b hs) fun ps => ?_
    refine Sound.pure _ fun w hps hhs => ?_
    have lh : hs.length = 2 ^ bs.length := by simpa using congrArg List.length hhs
    have lp : ps.length = hs.length := by simpa using congrArg List.length hps
    apply List.ext_getElem
    · simp [interleave_length hs ps lp, lh, Nat.pow_succ, Nat.mul_comm]
    · intro i h1 h2
      have h1' : i < (interleave hs ps).length := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [interleave_getElem hs ps lp i h1']
      have hi : i / 2 < hs.length := by rw [interleave_length hs ps lp] at h1'; omega
      have hH : (hs[i / 2]).val w = decide (bitsVal w bs = i / 2) := by
        have := List.getElem_of_eq hhs (by simpa using hi)
        simpa [List.getElem_map, List.getElem_range] using this
      have hP : (ps[i / 2]'(by omega)).val w = ((hs[i / 2]).val w && b.val w) := by
        have := List.getElem_of_eq hps (by simpa using (show i / 2 < ps.length by omega))
        simpa [List.getElem_map] using this
      have hbv : bitsVal w (b :: bs) = (if b.val w then 1 else 0) + 2 * bitsVal w bs := rfl
      simp only [hbv]
      split
      · simp only [Lin.val_add, hP, hH]
        rcases Bool.eq_false_or_eq_true (b.val w) with hb | hb <;> simp only [hb] <;>
          by_cases hv : bitsVal w bs = i / 2 <;> simp [hv] <;> omega
      · simp only [hP, hH]
        rcases Bool.eq_false_or_eq_true (b.val w) with hb | hb <;> simp only [hb] <;>
          by_cases hv : bitsVal w bs = i / 2 <;> simp [hv] <;> omega

/-! ## Lookups -/

/-- `look` on keys and values. -/
def lookB (st : List (Nat × Bool)) (q : Nat) : Bool := ((st.find? fun e => e.1 == q).map Prod.snd).getD false

theorem look_val (w : Nat → Bool) : ∀ (st : List (Nat × Lin)) (q : Nat),
    (look st q).val w = lookB (st.map fun e => (e.1, e.2.val w)) q
  | [], q => by simp [look, lookB]
  | e :: st, q => by
    by_cases h : e.1 = q
    · simp [look, lookB, h]
    · have := look_val w st q
      simp only [look, lookB] at this ⊢
      simp [h, this]

theorem lookB_map (f : Nat → Bool) (q : Nat) : ∀ keys : List Nat,
    lookB (keys.map fun k => (k, f k)) q = (decide (q ∈ keys) && f q)
  | [] => by simp [lookB]
  | k :: keys => by
    have ih := lookB_map f q keys
    unfold lookB at ih ⊢
    rw [List.map_cons, List.find?_cons]
    by_cases h : k = q
    · subst h; simp
    · have hb : ((k, f k).1 == q) = false := by simp [h]
      rw [hb]
      dsimp only
      rw [ih]
      simp [Ne.symm h]

/-! ## The rows of one step -/

theorem classRows_sound (m : List Lin) : ∀ mems : List (Nat × List Nat),
    Sound (classRows m mems) fun w cls => cls.map (fun e => (e.1, e.2.val w)) =
      mems.map fun d => (d.1, bxor (d.2.map fun a => (m.getD a (Lin.const false)).val w))
  | [] => Sound.pure _ fun _ => rfl
  | (r, as) :: rest => by
    refine Sound.bind (Sound.emit _ _ _) fun c => ?_
    refine Sound.bind (classRows_sound m rest) fun cs => ?_
    exact Sound.pure _ fun w hcs hc => by simp [hc, hcs, xorL_val, Function.comp_def]

theorem pairRows_sound (st cls : List (Nat × Lin)) : ∀ srcs : List (Nat × List Nat),
    Sound (pairRows st cls srcs) fun w ps => ps.map (Lin.val w) =
      srcs.map fun d => (look st d.1).val w && bxor (d.2.map fun r => (look cls r).val w)
  | [] => Sound.pure _ fun _ => rfl
  | (q, rs) :: rest => by
    refine Sound.bind (Sound.emit _ _ _) fun p => ?_
    refine Sound.bind (pairRows_sound st cls rest) fun ps => ?_
    exact Sound.pure _ fun w hps hp => by simp [hp, hps, xorL_val, Function.comp_def]

theorem nextRows_sound (st cls : List (Nat × Lin)) : ∀ tbl : List (Nat × List (Nat × List Nat)),
    Sound (nextRows st cls tbl) fun w ns => ns.map (fun e => (e.1, e.2.val w)) =
      tbl.map fun d => (d.1, bxor (d.2.map fun s =>
        (look st s.1).val w && bxor (s.2.map fun r => (look cls r).val w)))
  | [] => Sound.pure _ fun _ => rfl
  | (t, srcs) :: rest => by
    refine Sound.bind (pairRows_sound st cls srcs) fun ps => ?_
    refine Sound.bind (nextRows_sound st cls rest) fun ns => ?_
    exact Sound.pure _ fun w hns hps => by
      simp only [List.map_cons, hns, xorL_val, hps]

/-! ## Byte classes -/

theorem find?_congr_mem {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.find?_cons, List.find?_cons, h x (List.mem_cons_self ..),
      find?_congr_mem p q l fun y hy => h y (List.mem_cons_of_mem _ hy)]

section classes

variable (A : FinDfa) (sts : List Nat)

theorem repTable_getD (a : Nat) (ha : a < 256) : (repTable A sts).getD a a = rep A sts a := by
  unfold repTable rep
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  apply find?_congr_mem
  intro x hx
  have hx := List.mem_range.mp hx
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx, List.getElem?_range ha]

theorem rep_find (a : Nat) (ha : a < 256) :
    ∃ x, (List.range 256).find? (fun a' => col A sts a' == col A sts a) = some x := by
  cases h : (List.range 256).find? (fun a' => col A sts a' == col A sts a) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h a (List.mem_range.mpr ha))
  | some x => exact ⟨x, rfl⟩

theorem rep_spec (a : Nat) (ha : a < 256) : rep A sts a < 256 ∧ col A sts (rep A sts a) = col A sts a := by
  obtain ⟨x, hx⟩ := rep_find A sts a ha
  have hr : rep A sts a = x := by simp [rep, hx]
  rw [hr]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hx), by simpa using List.find?_some hx⟩

theorem rep_rep (a : Nat) (ha : a < 256) : rep A sts (rep A sts a) = rep A sts a := by
  obtain ⟨x, hx⟩ := rep_find A sts a ha
  have hr : rep A sts a = x := by simp [rep, hx]
  have hcol := (rep_spec A sts a ha).2
  rw [show rep A sts (rep A sts a) = ((List.range 256).find? fun a' =>
    col A sts a' == col A sts (rep A sts a)).getD (rep A sts a) from rfl, hcol, hx, Option.getD_some, hr]

theorem step_rep (a : Nat) (ha : a < 256) (q : Nat) (hq : q ∈ sts) : A.step q (rep A sts a) = A.step q a := by
  have h := (rep_spec A sts a ha).2
  simp only [col] at h
  exact (List.map_inj_left.mp h) q hq

end classes

/-! ## One step -/

/-- The invariant: the state forms are one-hot at `run`, over the tracked states. -/
def Inv (P : Plan) (w : Nat → Bool) (run : Nat) (st : List (Nat × Lin)) : Prop :=
  ∀ q, (look st q).val w = (decide (run = q) && decide (q ∈ P.sts))

section step

variable (A : FinDfa) (sink : Nat)

theorem plan_sts : (plan A sink).sts = (List.range A.numStates).filter (· != sink) := rfl

theorem mem_sts (q : Nat) : q ∈ (plan A sink).sts ↔ q < A.numStates ∧ q ≠ sink := by
  simp [plan_sts]

theorem sts_nodup : (plan A sink).sts.Nodup := (List.nodup_range).filter _

/-- What a class row evaluates to on byte `v`. -/
theorem class_val (w : Nat → Bool) (v : Nat) (hv : v < 256) (m : List Lin)
    (hm : m.map (Lin.val w) = (List.range 256).map fun a => decide (v = a)) (cls : List (Nat × Lin))
    (hcls : cls.map (fun e => (e.1, e.2.val w)) = (plan A sink).members.map
      fun d => (d.1, bxor (d.2.map fun a => (m.getD a (Lin.const false)).val w))) (r : Nat) :
    (look cls r).val w = (decide (r ∈ (plan A sink).reps) && decide (rep A (plan A sink).sts v = r)) := by
  rw [look_val, hcls]
  have hmem : (plan A sink).members = (plan A sink).reps.map fun r =>
      (r, (List.range 256).filter fun a => (repTable A (plan A sink).sts).getD a a == r) := rfl
  rw [hmem, List.map_map]
  simp only [Function.comp_def]
  rw [lookB_map]
  congr 1
  have hm' : ∀ a < 256, (m.getD a (Lin.const false)).val w = decide (v = a) := by
    intro a ha
    have hlen : m.length = 256 := by simpa using congrArg List.length hm
    have hl : a < m.length := by omega
    have := List.getElem_of_eq hm (by simpa using hl)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] using this
  have hfil : ∀ a ∈ (List.range 256).filter (fun a => (repTable A (plan A sink).sts).getD a a == r),
      (m.getD a (Lin.const false)).val w = (decide (v = a) && true) := by
    intro a ha
    rw [hm' a (List.mem_range.mp (List.mem_filter.mp ha).1), Bool.and_true]
  rw [List.map_congr_left hfil, bxor_eq_mem v (fun _ => true) _ ((List.nodup_range).filter _)]
  have hrv := repTable_getD A (plan A sink).sts v hv
  simp only [List.mem_filter, List.mem_range, hv, true_and, hrv, beq_iff_eq, Bool.and_true]

theorem rep_mem_reps (v : Nat) (hv : v < 256) : rep A (plan A sink).sts v ∈ (plan A sink).reps := by
  have ⟨hlt, _⟩ := rep_spec A (plan A sink).sts v hv
  show _ ∈ (List.range 256).filter fun a => (repTable A (plan A sink).sts).getD a a == a
  simp only [List.mem_filter, List.mem_range, hlt, true_and, repTable_getD A _ _ hlt, beq_iff_eq]
  exact rep_rep A _ v hv

/-- The classes leading `q₀` to `t` select exactly the bytes on which `q₀` steps to `t`. -/
theorem pair_val (v : Nat) (hv : v < 256) (cls : List (Nat × Lin)) (w : Nat → Bool)
    (hcls : ∀ r, (look cls r).val w = (decide (r ∈ (plan A sink).reps) && decide (rep A (plan A sink).sts v = r)))
    (q₀ t : Nat) (hq₀ : q₀ ∈ (plan A sink).sts) :
    bxor (((plan A sink).reps.filter fun r => A.step q₀ r == t).map fun r => (look cls r).val w) =
      decide (A.step q₀ v = t) := by
  have h : ∀ r ∈ (plan A sink).reps.filter (fun r => A.step q₀ r == t),
      (look cls r).val w = (decide (rep A (plan A sink).sts v = r) && true) := by
    intro r hr
    rw [hcls, decide_eq_true (List.mem_filter.mp hr).1]
    simp
  have hnd : ((plan A sink).reps.filter fun r => A.step q₀ r == t).Nodup :=
    ((List.nodup_range).filter _).filter _
  rw [List.map_congr_left h, bxor_eq_mem _ (fun _ => true) _ hnd]
  simp only [Bool.and_true, List.mem_filter, rep_mem_reps A sink v hv, true_and, beq_iff_eq,
    step_rep A _ v hv q₀ hq₀]

theorem plan_tbl : (plan A sink).tbl = (plan A sink).sts.map fun t =>
    (t, (plan A sink).sts.filterMap fun q =>
      match (plan A sink).reps.filter (fun r => A.step q r == t) with
      | [] => none
      | rs => some (q, rs)) := rfl

/-- The next state is one-hot at `step run v`. -/
theorem next_inv (hsink : ∀ a, A.step sink a = sink) (w : Nat → Bool) (v : Nat) (hv : v < 256)
    (run : Nat) (hrun : run < A.numStates) (st cls ns : List (Nat × Lin))
    (hinv : Inv (plan A sink) w run st)
    (hcls : ∀ r, (look cls r).val w = (decide (r ∈ (plan A sink).reps) && decide (rep A (plan A sink).sts v = r)))
    (hns : ns.map (fun e => (e.1, e.2.val w)) = (plan A sink).tbl.map fun d => (d.1, bxor (d.2.map fun s =>
        (look st s.1).val w && bxor (s.2.map fun r => (look cls r).val w)))) :
    Inv (plan A sink) w (A.step run v) ns := by
  intro q
  rw [look_val, hns, plan_tbl, List.map_map]
  simp only [Function.comp_def]
  rw [lookB_map]
  by_cases hq : q ∈ (plan A sink).sts
  · simp only [hq, decide_true, Bool.true_and, Bool.and_true]
    rw [List.map_filterMap, bxor_filterMap _ _ (fun q₀ => decide (run = q₀) && decide (A.step q₀ v = q))]
    · rw [bxor_eq_mem run _ _ (sts_nodup A sink)]
      by_cases hr : run ∈ (plan A sink).sts
      · simp [hr]
      · have hrs : run = sink := by
          rw [mem_sts] at hr
          omega
        have hqs : q ≠ sink := ((mem_sts A sink q).mp hq).2
        subst hrs
        simp [hr, hsink, Ne.symm hqs]
    · intro q₀ hq₀ hnone
      have hp := pair_val A sink v hv cls w hcls q₀ q hq₀
      split at hnone
      · rename_i heq
        rw [heq] at hp
        simp at hp
        simp [hp]
      · simp at hnone
    · intro q₀ hq₀ b hb
      have hp := pair_val A sink v hv cls w hcls q₀ q hq₀
      split at hb
      · simp at hb
      · simp only [Option.map_some, Option.some.injEq] at hb
        rw [← hb, hinv, hp]
        simp [hq₀]
  · simp [hq]

end step

/-! ## The run and the output -/

section run

variable (A : FinDfa) (sink : Nat)

theorem stepB_sound (hsink : ∀ a, A.step sink a = sink) (st : List (Nat × Lin)) (bs : List Lin)
    (hbs : bs.length = 8) :
    Sound (stepB (plan A sink) st bs) fun w st' => ∀ run, run < A.numStates →
      Inv (plan A sink) w run st → Inv (plan A sink) w (A.step run (bitsVal w bs)) st' := by
  unfold stepB
  refine Sound.bind (oneHot_sound bs) fun m => ?_
  refine Sound.bind (classRows_sound m _) fun cls => ?_
  refine Sound.mono (nextRows_sound st cls _) ?_
  intro w ns hns hcls hm run hrun hinv
  have hv : bitsVal w bs < 256 := by simpa [hbs] using bitsVal_lt w bs
  exact next_inv A sink hsink w _ hv run hrun st cls ns hinv
    (class_val A sink w _ hv m (by simpa [hbs] using hm) cls hcls) hns

theorem runB_sound (hwf : A.WF) (h256 : A.alphabetSize = 256) (hsink : ∀ a, A.step sink a = sink) :
    ∀ (bss : List (List Lin)), (∀ bs ∈ bss, bs.length = 8) → ∀ st,
    Sound (runB (plan A sink) st bss) fun w st' => ∀ run, run < A.numStates →
      Inv (plan A sink) w run st → Inv (plan A sink) w (finDfaRunFrom A run (bss.map (bitsVal w))) st'
  | [], _, st => Sound.pure _ fun _ _ _ h => h
  | bs :: rest, hl, st => by
    have hbs := hl bs (List.mem_cons_self ..)
    refine Sound.bind (stepB_sound A sink hsink st bs hbs) fun st' => ?_
    refine Sound.mono (runB_sound hwf h256 hsink rest (fun b hb => hl b (List.mem_cons_of_mem _ hb)) st') ?_
    intro w st'' hrest hstep run hrun hinv
    have hv : bitsVal w bs < A.alphabetSize := by simpa [h256, hbs] using bitsVal_lt w bs
    exact hrest _ (hwf.2 run hrun _ hv) (hstep run hrun hinv)

theorem init_inv_from (q0 : Nat) (w : Nat → Bool) :
    Inv (plan A sink) w q0 (initStateFrom (plan A sink) q0) := by
  intro q
  rw [look_val]
  simp only [initStateFrom, List.map_map, Function.comp_def, Lin.val_const]
  rw [lookB_map]
  by_cases h : q = q0
  · subst h; simp [Bool.and_comm]
  · simp [h, Ne.symm h]

theorem init_inv (w : Nat → Bool) : Inv (plan A sink) w A.init (initState A (plan A sink)) :=
  init_inv_from A sink A.init w

theorem accForm_val (pad : Nat) (w : Nat → Bool) (run : Nat) (st : List (Nat × Lin))
    (hinv : Inv (plan A sink) w run st) :
    (accForm A (plan A sink) pad st).val w =
      (decide (run ∈ (plan A sink).sts) && A.acc (finDfaRunFrom A run (List.replicate pad 0))) := by
  unfold accForm
  rw [xorL_val, List.map_filterMap,
    bxor_filterMap _ _ (fun q => decide (run = q) && A.acc (finDfaRunFrom A q (List.replicate pad 0))),
    bxor_eq_mem run _ _ (sts_nodup A sink)]
  · intro q _ hnone
    split at hnone
    · simp at hnone
    · rename_i hacc
      simp [hacc]
  · intro q hq b hb
    split at hb
    · simp only [Option.map_some, Option.some.injEq] at hb
      rename_i hacc
      rw [← hb, hinv]
      simp [hq, hacc]
    · simp at hb

theorem runFrom_append (q : Nat) (u v : List Nat) :
    finDfaRunFrom A q (u ++ v) = finDfaRunFrom A (finDfaRunFrom A q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih _

end run

theorem byteForms_length (n : Nat) : ∀ bs ∈ byteForms n, bs.length = 8 := by
  simp [byteForms]

theorem finDfaRunFrom_lt (A : FinDfa) (hwf : A.WF) :
    ∀ (u : List Nat) (q : Nat), q < A.numStates → (∀ a ∈ u, a < A.alphabetSize) →
      finDfaRunFrom A q u < A.numStates
  | [], _, hq, _ => hq
  | a :: u, q, hq, hu =>
    finDfaRunFrom_lt A hwf u (A.step q a)
      (hwf.2 q hq a (hu a List.mem_cons_self))
      (fun b hb => hu b (List.mem_cons_of_mem _ hb))

/-- **Soundness of the prefix-folded automaton circuit.** Starting from any valid state
`q0 < A.numStates`, an assignment satisfying `dfaCircuitFrom A sink q0 n pad` whose output is `1`
holds `n` suffix bytes that carry `A` from `q0` (followed by `pad` zeros) to an accepting state. -/
theorem dfaCircuitFrom_sound (A : FinDfa) (sink q0 n pad : Nat) (hwf : A.WF) (h256 : A.alphabetSize = 256)
    (hsink : ∀ a, A.step sink a = sink) (hq0 : q0 < A.numStates) (w : Nat → Bool)
    (hsat : Sat (dfaCircuitFrom A sink q0 n pad) w)
    (hout : ∀ o ∈ (dfaCircuitFrom A sink q0 n pad).outputs, o.val w = true) :
    A.acc (finDfaRunFrom A q0 ((byteForms n).map (bitsVal w) ++ List.replicate pad 0)) = true := by
  have hrun := Sound.circuit (runB_sound A sink hwf h256 hsink (byteForms n) (byteForms_length n)
    (initStateFrom (plan A sink) q0)) (8 * n) (fun st => [accForm A (plan A sink) pad st]) w hsat
  have hI := hrun q0 hq0 (init_inv_from A sink q0 w)
  have ho := hout _ (List.mem_singleton_self _)
  rw [accForm_val A sink pad w _ _ hI] at ho
  rw [runFrom_append]
  simp only [Bool.and_eq_true] at ho
  exact ho.2

/-- **Prefix-folded automaton soundness on `prefix ++ suffix`.** Folding any public byte prefix
`pfx` into `q0 = finDfaRunFrom A A.init (pfx.map UInt8.toNat)` yields full acceptance of
`pfx ++ suffix ++ pad zeros`. -/
theorem dfaCircuitPrefixFolded_sound (A : FinDfa) (sink : Nat) (pfx : List UInt8) (n pad : Nat)
    (hwf : A.WF) (h256 : A.alphabetSize = 256) (hsink : ∀ a, A.step sink a = sink)
    (w : Nat → Bool)
    (hsat : Sat (dfaCircuitFrom A sink (finDfaRunFrom A A.init (pfx.map UInt8.toNat)) n pad) w)
    (hout : ∀ o ∈ (dfaCircuitFrom A sink (finDfaRunFrom A A.init (pfx.map UInt8.toNat)) n pad).outputs,
      o.val w = true) :
    finDfaAccepts A (pfx.map UInt8.toNat ++ (byteForms n).map (bitsVal w) ++ List.replicate pad 0) = true := by
  have hpfx : ∀ a ∈ pfx.map UInt8.toNat, a < A.alphabetSize := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    rw [h256]; exact UInt8.toNat_lt b
  have hq0 := finDfaRunFrom_lt A hwf (pfx.map UInt8.toNat) A.init hwf.1 hpfx
  have hacc := dfaCircuitFrom_sound A sink _ n pad hwf h256 hsink hq0 w hsat hout
  unfold finDfaAccepts
  rw [List.append_assoc, runFrom_append]
  exact hacc

/-- **Soundness of the automaton circuit.** An assignment that satisfies `dfaCircuit A sink n pad`
and makes its output `1` holds `n` bytes on its input wires that `A` accepts, followed by `pad`
zeros. -/
theorem dfaCircuit_sound (A : FinDfa) (sink n pad : Nat) (hwf : A.WF) (h256 : A.alphabetSize = 256)
    (hsink : ∀ a, A.step sink a = sink) (w : Nat → Bool) (hsat : Sat (dfaCircuit A sink n pad) w)
    (hout : ∀ o ∈ (dfaCircuit A sink n pad).outputs, o.val w = true) :
    finDfaAccepts A ((byteForms n).map (bitsVal w) ++ List.replicate pad 0) = true :=
  dfaCircuitFrom_sound A sink A.init n pad hwf h256 hsink hwf.1 w hsat hout

end PanZk.Passkey.DfaXorAnd

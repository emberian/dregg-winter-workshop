import Dsig.Emit.CertDescriptors
import Dsig.Ir.LogUpBridge
import Dsig.Kripke.ParityProgress

/-! # Soundness of the `nfa_absence` and `buchi_progress` certificate descriptors

## 1. Bound `nfa_absence` (`compileNfaAbsenceDescriptor_sound`)
Every assignment `(pub, w)` satisfying `compileNfaAbsenceDescriptor A logRows` certifies BOTH:
* **Binding**: `nfaWordCommit logRows (nfaWord σ logRows w) (nfaSalt w) = nfaPubCommit σ logRows pub`,
  via trailing-padding enforcement (`mono_pad`), injective base-`(σ + 1)` Horner chunk packing
  (`pack_word_sound`, `packWordLimbs_inj`), the `"word_limbs"` and `"perm_chain"` buses, and
  width-16 `Poseidon2` permutation soundness (`poseidon2_perm_sound`).
* **Absence**: `¬ A.Lang (nfaWord σ logRows w)`, via the upper-closed subset trace argument
  (`trace_absent`).

Falsifiers:
* `falsifier_nfa_missing_close_forges_absence`: dropping `close_*` allows forging absence.
* `falsifier_nfa_commit_rejects_empty_forgery`: no witness committing `[]` (with matching salt) can
  satisfy `nfaAkiaDescriptor` against the public commitment of an `"AKIA..."` leak, and no witness
  committing `"AKIA..."` can satisfy `nfaAkiaDescriptor` under any salt or public commitment.

## 2. Packed-word Büchi progress-measure liveness (`compileBuchiProgressDescriptor_sound`)
Every assignment `(pub, w)` satisfying `compileBuchiProgressDescriptor logV logE logR` certifies
that `v0` lies in `even`'s winning region of the public 2-player Büchi game `buchiGame logV logE pub`
(`BuchiLive`), composing directly with `Dsig.Kripke.ParityProgress.prog_iff_word` and
`Dsig.Kripke.ParityProgress.progressMeasure_winning` to yield bounded-response liveness
`□◇_{< 2^logR} F`, `no_odd_limsup`, and even maximum priority on every consistent cycle.

Falsifier:
* `falsifier_buchi_odd_loop_rejected_and_fair_loop_accepted`: a non-accepting self-loop at `v0` has
  no satisfying witness whatsoever, whereas a 2-state fair accepting loop has a concrete satisfying
  witness.
-/

namespace Dsig.Emit.Certs.Sound
open Dsig.Piop Dsig.Ir Dsig.Automata Dsig.Emit.Certs Dsig.Emit.Guardrail
open Dsig.Kripke.ParityProgress
set_option autoImplicit false

/-! ## Common field & list helpers -/

private theorem ofNat_val (x : Fp61) : Fp61.ofNat x.val = x :=
  Fp61.ext (Nat.mod_eq_of_lt x.isLt)

private theorem ofNat_mod (a : Nat) : Fp61.ofNat (a % p61) = Fp61.ofNat a :=
  Fp61.ext (Nat.mod_mod a p61)

private theorem ofNat_inj {a b : Nat} (ha : a < p61) (hb : b < p61) (h : Fp61.ofNat a = Fp61.ofNat b) :
    a = b := by
  have hv := congrArg Fp61.val h
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private theorem ofNat_mul (a b : Nat) :
    CommRingOps.mul (Fp61.ofNat a) (Fp61.ofNat b) = Fp61.ofNat (a * b) := by
  apply Fp61.ext
  show (a % p61 * (b % p61)) % p61 = (a * b) % p61
  rw [← Nat.mul_mod]

private theorem fp1_mul (x : Fp61) : CommRingOps.mul (Fp61.ofNat 1) x = x := LawfulCommRing.one_mul x
private theorem fp0_mul (x : Fp61) : CommRingOps.mul (Fp61.ofNat 0) x = Fp61.ofNat 0 := LawfulCommRing.zero_mul x
private theorem fp0_add (x : Fp61) : CommRingOps.add (Fp61.ofNat 0) x = x := LawfulCommRing.zero_add x
private theorem fp_add_0 (x : Fp61) : CommRingOps.add x (Fp61.ofNat 0) = x := LawfulCommRing.add_zero x
private theorem fp_sub_0 (x : Fp61) : CommRingOps.sub x (Fp61.ofNat 0) = x := LawfulCommRing.sub_zero x
private theorem fp_sub_self (x : Fp61) : CommRingOps.sub x x = Fp61.ofNat 0 := LawfulCommRing.sub_self x

private theorem one_sub_bit {b : Nat} (hb : b ≤ 1) :
    CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat b) = Fp61.ofNat (1 - b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

private theorem val_le_one_of_bool {x : Fp61}
    (h : CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) x) CommRingOps.one) =
      Fp61.ofNat 0) : x.val ≤ 1 := by
  rw [LawfulCommRing.mul_one] at h
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h0 | h1
  · have : x.val = 0 := congrArg Fp61.val h0
    omega
  · have : Fp61.ofNat 1 = x := LawfulCommRing.eq_of_sub_eq_zero h1
    have : x.val = 1 := (congrArg Fp61.val this).symm
    omega

/-- Folded sum of a list of expressions. -/
def fsum (env : String → Fp61) (xs : List EmitExpr) : Fp61 :=
  xs.foldr (fun e acc => CommRingOps.add (evalEmitExpr env e) acc) CommRingOps.zero

private theorem evalEmitAdd_eq (env : String → Fp61) : ∀ xs, evalEmitAdd env xs = fsum env xs
  | [] => rfl
  | e :: es => by
    show CommRingOps.add (evalEmitExpr env e) (evalEmitAdd env es) = _
    rw [evalEmitAdd_eq env es]; rfl

theorem eval_sumE (env : String → Fp61) (xs : List EmitExpr) :
    evalEmitExpr env (sumE xs) = fsum env xs := by
  match xs with
  | [] => rfl
  | [x] =>
    show evalEmitExpr env x = CommRingOps.add (evalEmitExpr env x) CommRingOps.zero
    rw [LawfulCommRing.add_zero]
  | x :: y :: zs =>
    show evalEmitAdd env (x :: y :: zs) = _
    exact evalEmitAdd_eq env _

private theorem fsum_append (env : String → Fp61) :
    ∀ xs ys : List EmitExpr, fsum env (xs ++ ys) = CommRingOps.add (fsum env xs) (fsum env ys)
  | [], ys => by
    simp only [List.nil_append, fsum, List.foldr]
    exact (LawfulCommRing.zero_add _).symm
  | x :: xs, ys => by
    simp only [List.cons_append, fsum, List.foldr]
    rw [← fsum, fsum_append env xs ys, LawfulCommRing.add_assoc]; rfl

private theorem fsum_map_nat {α : Type} (env : String → Fp61) (F : α → EmitExpr) (g : α → Nat) :
    ∀ L : List α, (∀ a ∈ L, evalEmitExpr env (F a) = Fp61.ofNat (g a)) →
      fsum env (L.map F) = Fp61.ofNat (L.map g).sum
  | [], _ => rfl
  | a :: L, h => by
    show CommRingOps.add (evalEmitExpr env (F a)) (fsum env (L.map F)) = _
    rw [h a List.mem_cons_self, fsum_map_nat env F g L (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      List.map_cons, List.sum_cons, Fp61.ofNat_add_ring]

theorem eval_col (env : String → Fp61) (c : String) :
    evalEmitExpr env (.col c) = Fp61.ofNat (env c).val := (ofNat_val _).symm

theorem eval_mul2 (env : String → Fp61) (a b : EmitExpr) {x y : Nat}
    (ha : evalEmitExpr env a = Fp61.ofNat x) (hb : evalEmitExpr env b = Fp61.ofNat y) :
    evalEmitExpr env (.mul [a, b]) = Fp61.ofNat (x * y) := by
  show CommRingOps.mul (evalEmitExpr env a) (CommRingOps.mul (evalEmitExpr env b) CommRingOps.one) = _
  rw [LawfulCommRing.mul_one, ha, hb, ofNat_mul]

private theorem sum_le_of_le {α : Type} (f : α → Nat) (c : Nat) :
    ∀ L : List α, (∀ a ∈ L, f a ≤ c) → (L.map f).sum ≤ L.length * c
  | [], _ => by simp
  | a :: L, h => by
    have h1 := h a List.mem_cons_self
    have h2 := sum_le_of_le f c L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem eq_zero_of_sum_eq_zero {α : Type} (f : α → Nat) :
    ∀ L : List α, (L.map f).sum = 0 → ∀ a ∈ L, f a = 0
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: L, h, a, ha => by
    simp only [List.map_cons, List.sum_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact eq_zero_of_sum_eq_zero f L (by omega) a ha

private theorem fsum_filterMap (env : String → Fp61) (F : Nat → Option EmitExpr) (g : Nat → Nat) :
    ∀ L : List Nat, (∀ x ∈ L, (F x = none ∧ g x = 0) ∨
        ∃ e, F x = some e ∧ evalEmitExpr env e = Fp61.ofNat (g x)) →
      fsum env (L.filterMap F) = Fp61.ofNat (L.map g).sum
  | [], _ => rfl
  | x :: L, h => by
    have ih := fsum_filterMap env F g L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x List.mem_cons_self with ⟨hF, hg⟩ | ⟨e, hF, he⟩
    · rw [List.filterMap_cons_none hF, ih, List.map_cons, List.sum_cons, hg, Nat.zero_add]
    · rw [List.filterMap_cons_some hF]
      show CommRingOps.add (evalEmitExpr env e) (fsum env (L.filterMap F)) = _
      rw [he, ih, List.map_cons, List.sum_cons, Fp61.ofNat_add_ring]

private theorem collect_cons {d : CanonicalDescriptor} {pub w : TableAssignment} (wantOp : String)
    (term : EmitLinMemTerm) (rest : List EmitLinMemTerm) {tups restTups : List (List Fp61)}
    (h1 : linmemTermCollect d pub w term = some tups)
    (h2 : collectLinMemOp d pub w wantOp rest = some restTups) :
    collectLinMemOp d pub w wantOp (term :: rest) =
      some (if term.op == wantOp then tups ++ restTups else restTups) := by
  have h : collectLinMemOp d pub w wantOp (term :: rest) =
      (match linmemTermCollect d pub w term, collectLinMemOp d pub w wantOp rest with
       | some tups, some restTups =>
         if term.op == wantOp then some (tups ++ restTups) else some restTups
       | _, _ => none) := rfl
  rw [h, h1, h2]
  cases term.op == wantOp <;> rfl

theorem one_le_T (logRows : Nat) : 1 ≤ 1 <<< logRows := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow

theorem T_lt_p61 {logRows : Nat} (h : logRows ≤ 60) : 1 <<< logRows < p61 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)

/-! ## Part 1: Width-16 `Poseidon2` permutation row soundness (`poseidon2_perm_sound`) -/

section Poseidon2Sound

/-- Field carrier for `Guardrail.permute`. -/
def p2FpOps : PermOps Fp61 where
  zero := Fp61.ofNat 0
  add := CommRingOps.add
  scale c x := CommRingOps.mul (Fp61.ofNat c) x
  addConst x c := CommRingOps.add x (Fp61.ofNat c)
  sbox _ x := CommRingOps.mul (CommRingOps.mul x x) x

/-- Linear-operation homomorphism between `PermOps` carriers. -/
structure PermLinHom {α β : Type} (O : PermOps α) (O' : PermOps β) (f : α → β) : Prop where
  zero : f O.zero = O'.zero
  add : ∀ a b, f (O.add a b) = O'.add (f a) (f b)
  scale : ∀ c a, f (O.scale c a) = O'.scale c (f a)
  addConst : ∀ a c, f (O.addConst a c) = O'.addConst (f a) c

theorem at_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (s : List α) (i : Nat) :
    at_ O' (s.map f) i = f (at_ O s i) := by
  unfold at_
  rw [← h.zero, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? <;> rfl

theorem mds4_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (a b c d : α) :
    (mds4 O a b c d).map f = mds4 O' (f a) (f b) (f c) (f d) := by
  simp only [mds4, List.map, h.add, h.scale]

theorem matExternal_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (s : List α) :
    (matExternal O s).map f = matExternal O' (s.map f) := by
  simp only [matExternal, List.map_map]
  have hB : ((List.range 4).flatMap fun b =>
      mds4 O' (at_ O' (s.map f) (4 * b)) (at_ O' (s.map f) (4 * b + 1))
        (at_ O' (s.map f) (4 * b + 2)) (at_ O' (s.map f) (4 * b + 3))) =
      ((List.range 4).flatMap fun b =>
        mds4 O (at_ O s (4 * b)) (at_ O s (4 * b + 1))
          (at_ O s (4 * b + 2)) (at_ O s (4 * b + 3))).map f := by
    rw [List.map_flatMap]
    simp only [at_map h, mds4_map h]
  rw [hB]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, h.add, at_map h]
  congr 1
  rw [← at_map h]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, h.add]

theorem foldl_add_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) :
    ∀ (s : List α) (z : α), f (s.foldl O.add z) = (s.map f).foldl O'.add (f z)
  | [], _ => rfl
  | x :: xs, z => by
    simp only [List.foldl, List.map]
    rw [foldl_add_map h xs, h.add]

theorem matInternal_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (s : List α) :
    (matInternal O s).map f = matInternal O' (s.map f) := by
  simp only [matInternal, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  split <;> simp only [h.add, h.scale, at_map h, foldl_add_map h, h.zero]

theorem fullRound_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (hs : ∀ n a, f (O.sbox n a) = O'.sbox n (f a))
    (tag : String) (rc : Nat → Nat → Nat) (s : List α) (r : Nat) :
    (fullRound O tag rc s r).map f = fullRound O' tag rc (s.map f) r := by
  unfold fullRound
  rw [matExternal_map h, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, hs, h.addConst, at_map h]

theorem partialRound_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (hs : ∀ n a, f (O.sbox n a) = O'.sbox n (f a))
    (s : List α) (r : Nat) :
    (partialRound O s r).map f = partialRound O' (s.map f) r := by
  unfold partialRound
  rw [matInternal_map h, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  split <;> simp only [hs, h.addConst, at_map h]

theorem foldl_map_comm {α β γ : Type} {f : α → β} (g : List α → γ → List α) (g' : List β → γ → List β)
    (hg : ∀ s r, (g s r).map f = g' (s.map f) r) :
    ∀ (rs : List γ) (s : List α), (rs.foldl g s).map f = rs.foldl g' (s.map f)
  | [], _ => rfl
  | r :: rs, s => by
    simp only [List.foldl]
    rw [foldl_map_comm g g' hg rs, hg]

theorem permute_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (hs : ∀ n a, f (O.sbox n a) = O'.sbox n (f a))
    (s : List α) : (permute O s).map f = permute O' (s.map f) := by
  unfold permute
  simp only
  rw [foldl_map_comm _ _ (fun s r => fullRound_map h hs "g" rcExtTerm s r),
    foldl_map_comm _ _ (fun s r => partialRound_map h hs s r),
    foldl_map_comm _ _ (fun s r => fullRound_map h hs "f" rcExtInit s r),
    matExternal_map h]

theorem val_linHom : PermLinHom p2FpOps natOps Fp61.val where
  zero := rfl
  add _ _ := rfl
  scale c a := by
    show (Fp61.mul (Fp61.ofNat c) a).val = (c * a.val) % p61
    rw [Fp61.mul_val]
    exact Nat.mod_mul_mod c a.val p61
  addConst a c := by
    show (Fp61.add a (Fp61.ofNat c)).val = (a.val + c) % p61
    rw [Fp61.add_val]
    exact Nat.add_mod_mod a.val c p61

theorem val_sbox (n : String) (a : Fp61) : (p2FpOps.sbox n a).val = natOps.sbox n a.val := rfl

theorem permute_fp_val (s : List Fp61) :
    (permute p2FpOps s).map Fp61.val = permuteNat (s.map Fp61.val) :=
  permute_map val_linHom val_sbox s

/-- Evaluate a `Guardrail.Lin` affine form directly in `Fp61`. -/
def evalLinTerms (env : String → Fp61) : List (String × Nat) → Fp61
  | [] => CommRingOps.zero
  | (m, c) :: rest => CommRingOps.add (CommRingOps.mul (Fp61.ofNat c) (env m)) (evalLinTerms env rest)

def evalLinFp (env : String → Fp61) (l : Lin) : Fp61 :=
  CommRingOps.add (Fp61.ofNat l.const) (evalLinTerms env l.terms)

private theorem evalLinTerms_addTerm (env : String → Fp61) :
    ∀ (ts : List (String × Nat)) (n : String) (c : Nat),
      evalLinTerms env (Lin.addTerm ts n c) =
        CommRingOps.add (evalLinTerms env ts) (CommRingOps.mul (Fp61.ofNat c) (env n))
  | [], n, c => by
    simp only [Lin.addTerm, evalLinTerms, ofNat_mod]
    rw [LawfulCommRing.add_zero, LawfulCommRing.zero_add]
  | (m, d) :: rest, n, c => by
    unfold Lin.addTerm
    split
    · rename_i hmn
      subst hmn
      simp only [evalLinTerms, ofNat_mod]
      rw [Fp61.ofNat_add_ring d c, LawfulCommRing.right_distrib, LawfulCommRing.add_assoc,
        LawfulCommRing.add_comm (CommRingOps.mul (Fp61.ofNat c) (env m)),
        ← LawfulCommRing.add_assoc]
    · simp only [evalLinTerms, evalLinTerms_addTerm env rest n c, LawfulCommRing.add_assoc]

private theorem evalLinTerms_foldAdd (env : String → Fp61) :
    ∀ (ys xs : List (String × Nat)),
      evalLinTerms env (ys.foldl (fun ts t => Lin.addTerm ts t.1 t.2) xs) =
        CommRingOps.add (evalLinTerms env xs) (evalLinTerms env ys)
  | [], xs => by simp only [List.foldl, evalLinTerms, LawfulCommRing.add_zero]
  | (n, c) :: ys, xs => by
    simp only [List.foldl, evalLinTerms_foldAdd env ys, evalLinTerms_addTerm, evalLinTerms,
      LawfulCommRing.add_assoc]

private theorem evalLinTerms_scale (env : String → Fp61) (c : Nat) :
    ∀ ts : List (String × Nat),
      evalLinTerms env (ts.map fun t => (t.1, (c * t.2) % p61)) =
        CommRingOps.mul (Fp61.ofNat c) (evalLinTerms env ts)
  | [] => by simp only [List.map, evalLinTerms, LawfulCommRing.mul_zero]
  | (m, d) :: rest => by
    simp only [List.map, evalLinTerms, evalLinTerms_scale env c rest, ofNat_mod, ← ofNat_mul,
      LawfulCommRing.left_distrib, LawfulCommRing.mul_assoc]

theorem evalLinFp_linHom (env : String → Fp61) : PermLinHom linOps p2FpOps (evalLinFp env) where
  zero := by
    show CommRingOps.add (Fp61.ofNat 0) CommRingOps.zero = Fp61.ofNat 0
    exact LawfulCommRing.add_zero _
  add a b := by
    show evalLinFp env (Lin.add a b) = CommRingOps.add (evalLinFp env a) (evalLinFp env b)
    simp only [evalLinFp, Lin.add, ofNat_mod, evalLinTerms_foldAdd]
    rw [Fp61.ofNat_add_ring a.const b.const]
    exact LawfulCommRing.add_add_add_comm (Fp61.ofNat a.const) (Fp61.ofNat b.const)
      (evalLinTerms env a.terms) (evalLinTerms env b.terms)
  scale c a := by
    show evalLinFp env (Lin.scale c a) = CommRingOps.mul (Fp61.ofNat c) (evalLinFp env a)
    simp only [evalLinFp, Lin.scale, ofNat_mod, ← ofNat_mul, evalLinTerms_scale,
      LawfulCommRing.left_distrib]
  addConst a c := by
    show evalLinFp env (Lin.addConst a c) = CommRingOps.add (evalLinFp env a) (Fp61.ofNat c)
    simp only [evalLinFp, Lin.addConst, ofNat_mod]
    rw [Fp61.ofNat_add_ring a.const c, LawfulCommRing.add_assoc,
      LawfulCommRing.add_comm (Fp61.ofNat c), ← LawfulCommRing.add_assoc]

theorem evalLinFp_ofCol (env : String → Fp61) (s : String) :
    evalLinFp env (Lin.ofCol s) = env s := by
  simp only [evalLinFp, Lin.ofCol, evalLinTerms]
  change CommRingOps.add CommRingOps.zero
    (CommRingOps.add (CommRingOps.mul CommRingOps.one (env s)) CommRingOps.zero) = env s
  rw [LawfulCommRing.zero_add, LawfulCommRing.add_zero, LawfulCommRing.one_mul]

private theorem fsum_lin_terms (env : String → Fp61) :
    ∀ ts : List (String × Nat),
      fsum env ((ts.filter fun t => decide (t.2 ≠ 0)).map fun t =>
        if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1]) =
      evalLinTerms env ts
  | [] => rfl
  | (m, c) :: rest => by
    have ih := fsum_lin_terms env rest
    by_cases hc0 : c = 0
    · subst hc0
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, evalLinTerms, ih]
      change _ = CommRingOps.add (CommRingOps.mul CommRingOps.zero (env m)) _
      rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
    · simp only [List.filter_cons, ne_eq, hc0, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, evalLinTerms]
      change CommRingOps.add (evalEmitExpr env (if c = 1 then EmitExpr.col m else EmitExpr.mul [.const c, .col m]))
        (fsum env _) = _
      rw [ih]
      by_cases hc1 : c = 1
      · subst hc1
        simp only [↓reduceIte, evalEmitExpr]
        change CommRingOps.add (env m) _ = CommRingOps.add (CommRingOps.mul CommRingOps.one (env m)) _
        rw [LawfulCommRing.one_mul]
      · simp only [hc1, ↓reduceIte]
        change CommRingOps.add (CommRingOps.mul (Fp61.ofNat c) (CommRingOps.mul (env m) CommRingOps.one)) _ = _
        rw [LawfulCommRing.mul_one]

theorem evalEmitExpr_toExpr (env : String → Fp61) (l : Lin) :
    evalEmitExpr env l.toExpr = evalLinFp env l := by
  have hTo : l.toExpr = sumE
      (let ts := (l.terms.filter fun t => decide (t.2 ≠ 0)).map fun t =>
        if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1]
       if l.const = 0 then ts else ts ++ [EmitExpr.const l.const]) := by
    unfold Lin.toExpr
    dsimp only
    generalize (if l.const = 0 then
      (l.terms.filter fun t => decide (t.2 ≠ 0)).map fun t =>
        if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1]
      else ((l.terms.filter fun t => decide (t.2 ≠ 0)).map fun t =>
        if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1]) ++ [EmitExpr.const l.const]) = ts
    cases ts with
    | nil => rfl
    | cons a tl => cases tl <;> rfl
  rw [hTo, eval_sumE]
  by_cases hc : l.const = 0
  · simp only [hc, ↓reduceIte, fsum_lin_terms, evalLinFp]
    change _ = CommRingOps.add CommRingOps.zero _
    rw [LawfulCommRing.zero_add]
  · simp only [hc, ↓reduceIte, fsum_append, fsum_lin_terms, evalLinFp]
    change CommRingOps.add _ (CommRingOps.add (Fp61.ofNat l.const) CommRingOps.zero) = _
    rw [LawfulCommRing.add_zero, LawfulCommRing.add_comm]

private abbrev sboxFullStep (tag : String) (rc : Nat → Nat → Nat)
    (acc : List Lin × List (String × Lin)) (r : Nat) : List Lin × List (String × Lin) :=
  let ins := (List.range 16).map fun i => Lin.addConst (acc.1.getD i Lin.zero) (rc r i)
  let names := (List.range 16).map fun i => s!"{tag}{r}_{i}"
  (matExternal linOps (names.map Lin.ofCol), acc.2 ++ names.zip ins)

private abbrev sboxPartStep (acc : List Lin × List (String × Lin)) (r : Nat) :
    List Lin × List (String × Lin) :=
  let x := Lin.addConst (acc.1.getD 0 Lin.zero) (rcInternal r)
  let name := s!"p{r}"
  (matInternal linOps ((List.range 16).map fun i =>
    if i = 0 then Lin.ofCol name else acc.1.getD i Lin.zero), acc.2 ++ [(name, x)])

private theorem foldl_sboxFull (env : String → Fp61) (tag : String) (rc : Nat → Nat → Nat) :
    ∀ (rs : List Nat) (st : List Lin) (sched : List (String × Lin)) (fpSt : List Fp61),
      st.map (evalLinFp env) = fpSt →
      (∀ nx ∈ (rs.foldl (sboxFullStep tag rc) (st, sched)).2,
        env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2)) →
      (rs.foldl (sboxFullStep tag rc) (st, sched)).1 = rs.foldl (fullRound linOps tag rc) st ∧
      (rs.foldl (sboxFullStep tag rc) (st, sched)).1.map (evalLinFp env) =
        rs.foldl (fullRound p2FpOps tag rc) fpSt
  | [], st, _, fpSt, hEq, _ => ⟨rfl, hEq⟩
  | r :: rs, st, sched, fpSt, hEq, hSat => by
    have hMono : ∀ (l : List Nat) (a : List Lin × List (String × Lin)) (p : String × Lin),
        p ∈ a.2 → p ∈ (l.foldl (sboxFullStep tag rc) a).2 := by
      intro l
      induction l with
      | nil => intro _ _ hp; exact hp
      | cons r' rs' ih =>
        intro a p hp
        exact ih _ p (List.mem_append_left _ hp)
    have hStep1 : (sboxFullStep tag rc (st, sched) r).1 = fullRound linOps tag rc st r := by
      simp only [fullRound, List.map_map]
      rfl
    have hStepFp : (sboxFullStep tag rc (st, sched) r).1.map (evalLinFp env) =
        fullRound p2FpOps tag rc fpSt r := by
      simp only [fullRound]
      rw [matExternal_map (evalLinFp_linHom env), List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hi16 : i < 16 := List.mem_range.mp hi
      simp only [Function.comp, evalLinFp_ofCol]
      have hMem : (s!"{tag}{r}_{i}", Lin.addConst (st.getD i Lin.zero) (rc r i)) ∈
          (sboxFullStep tag rc (st, sched) r).2 := by
        apply List.mem_append_right
        have hZip : (s!"{tag}{r}_{i}", Lin.addConst (st.getD i Lin.zero) (rc r i)) =
            (((List.range 16).map fun i => s!"{tag}{r}_{i}").zip
              ((List.range 16).map fun i => Lin.addConst (st.getD i Lin.zero) (rc r i)))[i]'(by simp [hi16]) := by
          simp
        rw [hZip]
        exact List.getElem_mem _
      have hS := hSat _ (hMono rs _ _ hMem)
      dsimp only at hS
      rw [hS]
      change p2FpOps.sbox _ (evalLinFp env (linOps.addConst (at_ linOps st i) (rc r i))) = _
      rw [(evalLinFp_linHom env).addConst, ← at_map (evalLinFp_linHom env) st i, hEq]
    have ih := foldl_sboxFull env tag rc rs (sboxFullStep tag rc (st, sched) r).1
      (sboxFullStep tag rc (st, sched) r).2 (fullRound p2FpOps tag rc fpSt r) hStepFp hSat
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ← hStep1]
    exact ih

private theorem foldl_sboxPart (env : String → Fp61) :
    ∀ (rs : List Nat) (st : List Lin) (sched : List (String × Lin)) (fpSt : List Fp61),
      st.map (evalLinFp env) = fpSt →
      (∀ nx ∈ (rs.foldl sboxPartStep (st, sched)).2,
        env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2)) →
      (rs.foldl sboxPartStep (st, sched)).1 = rs.foldl (partialRound linOps) st ∧
      (rs.foldl sboxPartStep (st, sched)).1.map (evalLinFp env) =
        rs.foldl (partialRound p2FpOps) fpSt
  | [], st, _, fpSt, hEq, _ => ⟨rfl, hEq⟩
  | r :: rs, st, sched, fpSt, hEq, hSat => by
    have hMono : ∀ (l : List Nat) (a : List Lin × List (String × Lin)) (p : String × Lin),
        p ∈ a.2 → p ∈ (l.foldl sboxPartStep a).2 := by
      intro l
      induction l with
      | nil => intro _ _ hp; exact hp
      | cons r' rs' ih =>
        intro a p hp
        exact ih _ p (List.mem_append_left _ hp)
    have hStep1 : (sboxPartStep (st, sched) r).1 = partialRound linOps st r := by
      simp only [partialRound]
      rfl
    have hStepFp : (sboxPartStep (st, sched) r).1.map (evalLinFp env) =
        partialRound p2FpOps fpSt r := by
      simp only [partialRound]
      rw [matInternal_map (evalLinFp_linHom env), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      split
      · rw [evalLinFp_ofCol]
        have hMem : (s!"p{r}", Lin.addConst (st.getD 0 Lin.zero) (rcInternal r)) ∈
            (sboxPartStep (st, sched) r).2 :=
          List.mem_append_right _ List.mem_cons_self
        have hS := hSat _ (hMono rs _ _ hMem)
        dsimp only at hS
        rw [hS]
        change p2FpOps.sbox _ (evalLinFp env (linOps.addConst (at_ linOps st 0) (rcInternal r))) = _
        rw [(evalLinFp_linHom env).addConst, ← at_map (evalLinFp_linHom env) st 0, hEq]
      · rw [← hEq]
        exact (at_map (evalLinFp_linHom env) st i).symm
    have ih := foldl_sboxPart env rs (sboxPartStep (st, sched) r).1
      (sboxPartStep (st, sched) r).2 (partialRound p2FpOps fpSt r) hStepFp hSat
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ← hStep1]
    exact ih

private theorem sboxSched_mono_full (tag : String) (rc : Nat → Nat → Nat) :
    ∀ (rs : List Nat) (a : List Lin × List (String × Lin)) (p : String × Lin),
      p ∈ a.2 → p ∈ (rs.foldl (sboxFullStep tag rc) a).2
  | [], _, _, hp => hp
  | _ :: rs, _, p, hp => sboxSched_mono_full tag rc rs _ p (List.mem_append_left _ hp)

private theorem sboxSched_mono_part :
    ∀ (rs : List Nat) (a : List Lin × List (String × Lin)) (p : String × Lin),
      p ∈ a.2 → p ∈ (rs.foldl sboxPartStep a).2
  | [], _, _, hp => hp
  | _ :: rs, _, p, hp => sboxSched_mono_part rs _ p (List.mem_append_left _ hp)

private theorem ringPow_three (x : Fp61) :
    ringPow x 3 = CommRingOps.mul (CommRingOps.mul x x) x := by
  show CommRingOps.mul x (CommRingOps.mul x (CommRingOps.mul x CommRingOps.one)) = _
  rw [LawfulCommRing.mul_one, LawfulCommRing.mul_assoc]

/-- **Soundness of a `Poseidon2` permutation row**: if an environment satisfies every S-box gate in
    `Guardrail.sboxSchedule` (`env name - (x.toExpr)^3 = 0`), then `Guardrail.outputExprs` evaluate
    to `poseidon2Compress` of its 12 rate inputs `in_0 .. in_11`. -/
theorem poseidon2_perm_sound (env : String → Fp61)
    (hSbox : ∀ nx ∈ sboxSchedule,
      CommRingOps.sub (env nx.1) (ringPow (evalEmitExpr env nx.2.toExpr) 3) = Fp61.ofNat 0) :
    (outputExprs.map fun e => (evalEmitExpr env e).val) =
      poseidon2Compress ((List.range 12).map fun i => (env (inputName i)).val) := by
  have hS : ∀ nx ∈ sboxSchedule, env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2) := by
    intro nx hnx
    have h0 := LawfulCommRing.eq_of_sub_eq_zero (hSbox nx hnx)
    rw [evalEmitExpr_toExpr, ringPow_three] at h0
    exact h0
  let a0 : List Lin × List (String × Lin) := (matExternal linOps symbolicInput, [])
  let a1 := (List.range fullHalf).foldl (sboxFullStep "f" rcExtInit) a0
  let a2 := (List.range partialRounds).foldl sboxPartStep a1
  let a3 := (List.range fullHalf).foldl (sboxFullStep "g" rcExtTerm) a2
  have hS3 : ∀ nx ∈ a3.2, env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2) := hS
  have hS2 : ∀ nx ∈ a2.2, env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2) :=
    fun nx hnx => hS3 nx (sboxSched_mono_full "g" rcExtTerm _ a2 nx hnx)
  have hS1 : ∀ nx ∈ a1.2, env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2) :=
    fun nx hnx => hS2 nx (sboxSched_mono_part _ a1 nx hnx)
  have h0 : a0.1.map (evalLinFp env) = matExternal p2FpOps (symbolicInput.map (evalLinFp env)) :=
    matExternal_map (evalLinFp_linHom env) symbolicInput
  obtain ⟨h1st, h1fp⟩ := foldl_sboxFull env "f" rcExtInit (List.range fullHalf) a0.1 a0.2 _ h0 hS1
  obtain ⟨h2st, h2fp⟩ := foldl_sboxPart env (List.range partialRounds) a1.1 a1.2 _ h1fp hS2
  obtain ⟨h3st, h3fp⟩ := foldl_sboxFull env "g" rcExtTerm (List.range fullHalf) a2.1 a2.2 _ h2fp hS3
  have hPermLin : a3.1 = permute linOps symbolicInput := by
    show a3.1 = _
    rw [h3st, h2st, h1st]
    rfl
  have hPermFp : (permute linOps symbolicInput).map (evalLinFp env) =
      permute p2FpOps (symbolicInput.map (evalLinFp env)) := by
    rw [← hPermLin]; exact h3fp
  have hOut : outputExprs.map (evalEmitExpr env) = (permute p2FpOps (symbolicInput.map (evalLinFp env))).take 4 := by
    unfold outputExprs outputForms
    rw [List.map_map]
    have hCong : ((permute linOps symbolicInput).take 4).map (evalEmitExpr env ∘ Lin.toExpr) =
        ((permute linOps symbolicInput).take 4).map (evalLinFp env) :=
      List.map_congr_left fun l _ => evalEmitExpr_toExpr env l
    rw [hCong, List.map_take, hPermFp]
  have hVal : (outputExprs.map fun e => (evalEmitExpr env e).val) =
      (permuteNat ((symbolicInput.map (evalLinFp env)).map Fp61.val)).take 4 := by
    have : (outputExprs.map fun e => (evalEmitExpr env e).val) =
        (outputExprs.map (evalEmitExpr env)).map Fp61.val := by rw [List.map_map]; rfl
    rw [this, hOut, List.map_take, permute_fp_val]
  rw [hVal]
  unfold poseidon2Compress
  congr 2
  rw [List.map_map]
  unfold symbolicInput
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp]
  by_cases hi12 : i < 12
  · simp only [poseidonRate, hi12, ↓reduceIte, evalLinFp_ofCol]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi12]
    simp only [Option.map_some, Option.getD_some]
    exact (Nat.mod_eq_of_lt (env (inputName i)).isLt).symm
  · simp only [poseidonRate, hi12, ↓reduceIte]
    rfl

end Poseidon2Sound

/-! ## Part 2: Word packing arithmetic and injectivity (`packWordLimbs_inj`) -/

section WordPack

theorem nfaChunkWidth_cases (σ : Nat) :
    nfaChunkWidth σ = 16 ∨ nfaChunkWidth σ = 8 ∨ nfaChunkWidth σ = 4 ∨
      nfaChunkWidth σ = 2 ∨ nfaChunkWidth σ = 1 := by
  unfold nfaChunkWidth
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · split
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem nfaChunkWidth_pow_lt {σ : Nat} (hσ : σ + 1 < p61) :
    (σ + 1) ^ nfaChunkWidth σ < p61 := by
  unfold nfaChunkWidth
  split
  · assumption
  · split
    · assumption
    · split
      · assumption
      · split
        · assumption
        · simpa using hσ

theorem nfaChunkWidth_pos (σ : Nat) : 1 ≤ nfaChunkWidth σ := by
  rcases nfaChunkWidth_cases σ with h | h | h | h | h <;> omega

theorem nfaChunkSize_pos (σ logRows : Nat) : 1 ≤ nfaChunkSize σ logRows := by
  unfold nfaChunkSize
  have h1 := one_le_T logRows
  have h2 := nfaChunkWidth_pos σ
  omega

theorem nfaChunkSize_le_width (σ logRows : Nat) : nfaChunkSize σ logRows ≤ nfaChunkWidth σ :=
  Nat.min_le_right _ _

theorem nfaChunkSize_le_T (σ logRows : Nat) : nfaChunkSize σ logRows ≤ 1 <<< logRows :=
  Nat.min_le_left _ _

private theorem pow2_min_dvd (a b : Nat) : min (2 ^ a) (2 ^ b) ∣ 2 ^ a := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h)]
    exact Nat.dvd_refl _
  · rw [Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h)]
    exact Nat.pow_dvd_pow 2 h

theorem nfaChunkSize_dvd_T (σ logRows : Nat) : nfaChunkSize σ logRows ∣ (1 <<< logRows) := by
  unfold nfaChunkSize
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  rcases nfaChunkWidth_cases σ with h | h | h | h | h
  · rw [h]; exact pow2_min_dvd logRows 4
  · rw [h]; exact pow2_min_dvd logRows 3
  · rw [h]; exact pow2_min_dvd logRows 2
  · rw [h]; exact pow2_min_dvd logRows 1
  · rw [h]; exact pow2_min_dvd logRows 0

theorem nfaNumLimbs_mul_chunkSize (σ logRows : Nat) :
    nfaNumLimbs σ logRows * nfaChunkSize σ logRows = 1 <<< logRows := by
  unfold nfaNumLimbs
  exact Nat.div_mul_cancel (nfaChunkSize_dvd_T σ logRows)

theorem nfaNumLimbs_pos (σ logRows : Nat) : 1 ≤ nfaNumLimbs σ logRows := by
  have hMul := nfaNumLimbs_mul_chunkSize σ logRows
  have hT := one_le_T logRows
  cases hM : nfaNumLimbs σ logRows with
  | zero => rw [hM, Nat.zero_mul] at hMul; omega
  | succ _ => omega

theorem nfaNumLimbs_le_T (σ logRows : Nat) : nfaNumLimbs σ logRows ≤ 1 <<< logRows := by
  unfold nfaNumLimbs
  exact Nat.div_le_self _ _

theorem nfaNumBlocks_pos (σ logRows : Nat) : 1 ≤ nfaNumBlocks σ logRows := by
  unfold nfaNumBlocks
  have := nfaNumLimbs_pos σ logRows
  omega

private theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases h2 : n ≥ 2
  · rw [Nat.log2_def, ite_eq_left h2]
    have ih := lt_two_pow_log2_succ (n / 2)
    rw [Nat.pow_succ]
    omega
  · rw [Nat.log2_def, ite_eq_right h2]
    omega
termination_by n

theorem nfaNumBlocks_le_P (σ logRows : Nat) :
    nfaNumBlocks σ logRows ≤ 1 <<< nfaPermLogRows σ logRows := by
  unfold nfaPermLogRows natLog2Ceil
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  generalize nfaNumBlocks σ logRows = k
  by_cases hk : k ≤ 1
  · simp only [hk, ↓reduceIte]
    have : max 1 0 = 1 := rfl
    rw [this]; omega
  · simp only [hk, ↓reduceIte]
    have hlt : k - 1 < 2 ^ (Nat.log2 (k - 1) + 1) := lt_two_pow_log2_succ (k - 1)
    have hle : Nat.log2 (k - 1) + 1 ≤ max 1 (Nat.log2 (k - 1) + 1) := Nat.le_max_right _ _
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    omega

theorem nfaChunkSize_pow_lt {σ : Nat} (hσ : σ + 1 < p61) (logRows : Nat) :
    (σ + 1) ^ nfaChunkSize σ logRows < p61 := by
  have hle := Nat.pow_le_pow_right (Nat.succ_pos σ) (nfaChunkSize_le_width σ logRows)
  exact Nat.lt_of_le_of_lt hle (nfaChunkWidth_pow_lt hσ)

theorem horner_lt (B : Nat) (d : Nat → Nat) (k : Nat) (hd : ∀ o < k, d o < B) :
    (List.range k).foldl (fun acc o => acc * B + d o) 0 < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, Nat.pow_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 := ih (fun o ho => hd o (by omega))
    have h2 := hd k (Nat.lt_succ_self k)
    have hmul : ((List.range k).foldl (fun acc o => acc * B + d o) 0 + 1) * B ≤ B ^ k * B :=
      Nat.mul_le_mul_right B h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

theorem horner_inj (B : Nat) (d1 d2 : Nat → Nat) (k : Nat)
    (h1 : ∀ o < k, d1 o < B) (h2 : ∀ o < k, d2 o < B)
    (heq : (List.range k).foldl (fun acc o => acc * B + d1 o) 0 =
           (List.range k).foldl (fun acc o => acc * B + d2 o) 0) :
    ∀ o < k, d1 o = d2 o := by
  induction k with
  | zero => intro o ho; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append] at heq
    simp only [List.foldl_cons, List.foldl_nil] at heq
    have hk1 := h1 k (Nat.lt_succ_self k)
    have hk2 := h2 k (Nat.lt_succ_self k)
    have hBpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hk1
    have hMod : d1 k = d2 k := by
      have hm := congrArg (· % B) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at hm
      exact hm
    have hDiv : (List.range k).foldl (fun acc o => acc * B + d1 o) 0 =
        (List.range k).foldl (fun acc o => acc * B + d2 o) 0 := by
      have hd := congrArg (· / B) heq
      rw [Nat.mul_comm _ B, Nat.mul_comm _ B, Nat.mul_add_div hBpos, Nat.mul_add_div hBpos,
        Nat.div_eq_of_lt hk1, Nat.div_eq_of_lt hk2, Nat.add_zero, Nat.add_zero] at hd
      exact hd
    intro o ho
    by_cases hok : o = k
    · subst hok; exact hMod
    · exact ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)) hDiv o (by omega)

theorem nfaPaddedSym_lt {σ : Nat} (w : List (Fin σ)) (r : Nat) :
    nfaPaddedSym w r < σ + 1 := by
  unfold nfaPaddedSym
  cases h : w[r]? with
  | none => simp only; omega
  | some x => simp only; have := x.isLt; omega

theorem packWordChunk_lt {σ : Nat} (hσ : σ + 1 < p61) (logRows : Nat) (w : List (Fin σ)) (j : Nat) :
    packWordChunk logRows w j < p61 :=
  Nat.lt_trans (horner_lt (σ + 1) _ _ fun _ _ => nfaPaddedSym_lt w _) (nfaChunkSize_pow_lt hσ logRows)

/-- **Injectivity of word packing**: distinct words of length `≤ 2^logRows` have distinct packed
    limb vectors (both length and every letter are uniquely determined). -/
theorem packWordLimbs_inj {σ : Nat} (logRows : Nat) {w1 w2 : List (Fin σ)}
    (h1 : w1.length ≤ 1 <<< logRows) (h2 : w2.length ≤ 1 <<< logRows)
    (heq : packWordLimbs logRows w1 = packWordLimbs logRows w2) : w1 = w2 := by
  have hSym : ∀ r < 1 <<< logRows, nfaPaddedSym w1 r = nfaPaddedSym w2 r := by
    intro r hr
    let K := nfaChunkSize σ logRows
    have hKpos : 0 < K := nfaChunkSize_pos σ logRows
    have hMK : nfaNumLimbs σ logRows * K = 1 <<< logRows := nfaNumLimbs_mul_chunkSize σ logRows
    have hj : r / K < nfaNumLimbs σ logRows := by
      apply Decidable.byContradiction
      intro hge
      have hge' : nfaNumLimbs σ logRows ≤ r / K := Nat.le_of_not_lt hge
      have hmul := Nat.mul_le_mul_right K hge'
      have hdiv := Nat.div_mul_le_self r K
      omega
    have hChunk : packWordChunk logRows w1 (r / K) = packWordChunk logRows w2 (r / K) := by
      have hg := congrArg (fun l => l[r / K]?) heq
      simp only [packWordLimbs, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.some.injEq] at hg
      exact hg
    have ho : r % K < K := Nat.mod_lt r hKpos
    have hEqAt := horner_inj (σ + 1)
      (fun o => nfaPaddedSym w1 ((r / K) * K + o))
      (fun o => nfaPaddedSym w2 ((r / K) * K + o))
      K (fun _ _ => nfaPaddedSym_lt w1 _) (fun _ _ => nfaPaddedSym_lt w2 _) hChunk (r % K) ho
    have hDivMod : (r / K) * K + r % K = r := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod r K
    rwa [hDivMod] at hEqAt
  apply List.ext_getElem?
  intro r
  by_cases hr : r < 1 <<< logRows
  · have hs := hSym r hr
    unfold nfaPaddedSym at hs
    cases h1r : w1[r]? <;> cases h2r : w2[r]? <;> simp only [h1r, h2r] at hs
    · rfl
    · omega
    · omega
    · rename_i x y
      exact congrArg some (Fin.ext (by omega))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end WordPack

/-! ## Part 3: Bound `nfa_absence` soundness (`compileNfaAbsenceDescriptor_sound`) -/

def nfaFirstVals (T : Nat) : List Nat := 1 :: (List.range (T - 1)).map fun _ => 0
def nfaLastVals (T : Nat) : List Nat := (List.range (T - 1)).map (fun _ => 0) ++ [1]

def nfaStepTable (σ n logRows : Nat) : EmitTable :=
  let T := 1 <<< logRows
  let K := nfaChunkSize σ logRows
  { name := "step"
    logRows := logRows
    columns :=
      [.preprocessedIndex "i", .preprocessedValues "is_first" (nfaFirstVals T),
       .preprocessedValues "is_last" (nfaLastVals T),
       .preprocessedValues "is_cstart" ((List.range T).map fun r => if r % K == 0 then 1 else 0),
       .preprocessedValues "is_cend" ((List.range T).map fun r => if r % K == K - 1 then 1 else 0),
       .preprocessedValues "blk" ((List.range T).map fun r => (r / K) / 8),
       .preprocessedValues "lane" ((List.range T).map fun r => (r / K) % 8)] ++
      (List.range (σ + 1)).map (fun x => .committed (selCol x)) ++
      (List.finRange n).map (fun q => .committed (curCol q.val)) ++
      (List.finRange n).map (fun q => .committed (nxtCol q.val)) ++
      [.committed "prev_pad", .committed "acc_in", .committed "acc_out"] }

def nfaBndTable (n logRows : Nat) : EmitTable :=
  { name := "bnd"
    logRows := 1
    columns :=
      [.preprocessedValues "pos" [0, 1 <<< logRows], .preprocessedValues "push" [1, 0],
       .preprocessedValues "pop" [0, 1]] ++
      (List.range (limbCount n)).map (fun k => .committed s!"limb{k}") ++
      [.committed "bnd_pad", .committed "bnd_acc"] }

def nfaPermTable (σ logRows : Nat) : EmitTable :=
  let M := nfaNumLimbs σ logRows
  let B := nfaNumBlocks σ logRows
  let pLog := nfaPermLogRows σ logRows
  let P := 1 <<< pLog
  { name := "perm"
    logRows := pLog
    columns :=
      [.preprocessedIndex "idx",
       .preprocessedValues "is_last_blk" ((List.range P).map fun b => if b == B - 1 then 1 else 0),
       .preprocessedValues "is_chain_src" ((List.range P).map fun b => if b + 1 < B then 1 else 0),
       .preprocessedValues "is_chain_dst" ((List.range P).map fun b => if 1 ≤ b ∧ b < B then 1 else 0)] ++
      (List.range 8).map (fun lane =>
        .preprocessedValues s!"pop_in_{lane}" ((List.range P).map fun b =>
          if 8 * b + lane < M then 1 else 0)) ++
      (List.range 8).map (fun lane =>
        .preprocessedValues s!"pad_in_{lane}" ((List.range P).map fun b =>
          if b < B ∧ !(8 * b + lane < M) then 1 else 0)) ++
      (List.range 4).map (fun k => .pubCol s!"h{k}") ++
      (names "in" poseidonRate).map EmitColumn.committed ++
      sboxSchedule.map fun nx => EmitColumn.committed nx.1 }

theorem find_step {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) :
    (compileNfaAbsenceDescriptor A logRows).tables.find? (fun t => t.name == "step") =
      some (nfaStepTable σ n logRows) := rfl
theorem find_bnd {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) :
    (compileNfaAbsenceDescriptor A logRows).tables.find? (fun t => t.name == "bnd") =
      some (nfaBndTable n logRows) := rfl
theorem find_perm {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) :
    (compileNfaAbsenceDescriptor A logRows).tables.find? (fun t => t.name == "perm") =
      some (nfaPermTable σ logRows) := rfl

def initGates {σ n : Nat} (A : Nfa (Fin σ) n) : List EmitPolyGate :=
  let inits := ((List.finRange n).filter A.init).map Fin.val
  if inits.isEmpty then [] else
      [{ name := "init", table := "step",
         expr := .mul [.col "is_first", sumE (inits.map fun q => .sub (.const 1) (.col (curCol q)))] }]
def finalGates {σ n : Nat} (A : Nfa (Fin σ) n) : List EmitPolyGate :=
  let accs := ((List.finRange n).filter A.accept).map Fin.val
  if accs.isEmpty then [] else
      [{ name := "final", table := "step",
         expr := .mul [.col "is_last", sumE (accs.map fun q => .col (nxtCol q))] }]
def onehotGate (σ : Nat) : EmitPolyGate :=
  { name := "onehot", table := "step",
    expr := .sub (sumE ((List.range (σ + 1)).map fun x => .col (selCol x))) (.const 1) }
def nfaBoolGates (σ n : Nat) : List EmitPolyGate :=
    (List.range (σ + 1)).map (fun x => mkBoolGate s!"bool_s{x}" "step" (selCol x)) ++
    (List.finRange n).map (fun q => mkBoolGate s!"bool_c{q.val}" "step" (curCol q.val)) ++
    (List.finRange n).map (fun q => mkBoolGate s!"bool_n{q.val}" "step" (nxtCol q.val))
def closeGates {σ n : Nat} (A : Nfa (Fin σ) n) : List EmitPolyGate :=
  ((List.finRange n).filter fun r => !(List.range (σ + 1)).all fun x => (preds A r x).isEmpty).map
    (closeGate A)
def monoPadGate (σ : Nat) : EmitPolyGate :=
  { name := "mono_pad", table := "step",
    expr := .mul [.col "prev_pad", .sub (.const 1) (.col (selCol σ))] }
def accStepGate (σ : Nat) : EmitPolyGate :=
  { name := "acc_step", table := "step",
    expr := .sub (.col "acc_out")
      (.add [.mul [.sub (.const 1) (.col "is_cstart"), .mul [.const (σ + 1), .col "acc_in"]],
             symExpr σ]) }
def padInGates : List EmitPolyGate :=
  (List.range 8).map fun lane =>
    { name := s!"pad_in_{lane}", table := "perm",
      expr := .mul [.col s!"pad_in_{lane}", .col s!"in_{lane}"] }
def commitGates : List EmitPolyGate :=
  (List.range 4).map fun k =>
    { name := s!"commit_{k}", table := "perm",
      expr := .mul [.col "is_last_blk",
        .sub (outputExprs.getD k (.const 0)) (.col s!"h{k}")] }

theorem polyGates_eq {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) :
    (compileNfaAbsenceDescriptor A logRows).polyGates =
      nfaBoolGates σ n ++ [onehotGate σ] ++ initGates A ++ closeGates A ++ finalGates A ++
      [monoPadGate σ, accStepGate σ] ++ sboxGates "perm" ++ padInGates ++ commitGates := rfl

def pushStep (σ n : Nat) : EmitLinMemTerm :=
  { op := "push", table := "step", multiplicity := .const 1,
    tuple := .add [.col "i", .const 1] :: packed nxtCol n ++ [.col (selCol σ), .col "acc_out"] }
def popStep (n : Nat) : EmitLinMemTerm :=
  { op := "pop", table := "step", multiplicity := .const 1,
    tuple := .col "i" :: packed curCol n ++ [.col "prev_pad", .col "acc_in"] }
def pushBnd (n : Nat) : EmitLinMemTerm :=
  { op := "push", table := "bnd", multiplicity := .col "push",
    tuple := .col "pos" :: (List.range (limbCount n)).map (fun k => .col s!"limb{k}") ++
      [.col "bnd_pad", .col "bnd_acc"] }
def popBnd (n : Nat) : EmitLinMemTerm :=
  { op := "pop", table := "bnd", multiplicity := .col "pop",
    tuple := .col "pos" :: (List.range (limbCount n)).map (fun k => .col s!"limb{k}") ++
      [.col "bnd_pad", .col "bnd_acc"] }
def nfaBus (σ n : Nat) : EmitLinMemBus :=
  { name := "nfa_run", terms := [pushStep σ n, popStep n, pushBnd n, popBnd n] }

def wordLimbsPush : EmitLinMemTerm :=
  { op := "push", table := "step", multiplicity := .col "is_cend",
    tuple := [.col "blk", .col "lane", .col "acc_out"] }
def wordLimbsPop (lane : Nat) : EmitLinMemTerm :=
  { op := "pop", table := "perm", multiplicity := .col s!"pop_in_{lane}",
    tuple := [.col "idx", .const lane, .col s!"in_{lane}"] }
def wordLimbsBus : EmitLinMemBus :=
  { name := "word_limbs", terms := wordLimbsPush :: (List.range 8).map wordLimbsPop }

def permChainPush : EmitLinMemTerm :=
  { op := "push", table := "perm", multiplicity := .col "is_chain_src",
    tuple := .add [.col "idx", .const 1] :: outputExprs }
def permChainPop : EmitLinMemTerm :=
  { op := "pop", table := "perm", multiplicity := .col "is_chain_dst",
    tuple := .col "idx" :: (List.range 4).map fun k => .col s!"in_{8 + k}" }
def permChainBus : EmitLinMemBus :=
  { name := "perm_chain", terms := [permChainPush, permChainPop] }

theorem buses_eq {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) :
    (compileNfaAbsenceDescriptor A logRows).linmemBuses =
      [nfaBus σ n, wordLimbsBus] ++ (if 1 < nfaNumBlocks σ logRows then [permChainBus] else []) := rfl

theorem collect_pushBnd {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment) :
    linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w (pushBnd n) =
      some [evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaBndTable n logRows) 0) (pushBnd n).tuple] := rfl
theorem collect_popBnd {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment) :
    linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w (popBnd n) =
      some [evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaBndTable n logRows) 1) (popBnd n).tuple] := rfl
theorem pos0 {d : CanonicalDescriptor} (n logRows : Nat) (pub w : TableAssignment) :
    evalEmitColAt (d := d) pub w (nfaBndTable n logRows) 0 "pos" = Fp61.ofNat 0 := rfl
theorem env_i {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "i" = Fp61.ofNat r := rfl
theorem env_first {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "is_first" =
      Fp61.ofNat ((nfaFirstVals (1 <<< logRows))[r]?.getD 0) := rfl
theorem env_last {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "is_last" =
      Fp61.ofNat ((nfaLastVals (1 <<< logRows))[r]?.getD 0) := rfl
theorem env_cstart {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "is_cstart" =
      Fp61.ofNat ((((List.range (1 <<< logRows)).map fun r =>
        if r % nfaChunkSize σ logRows == 0 then 1 else 0)[r]?).getD 0) := rfl
theorem env_cend {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "is_cend" =
      Fp61.ofNat ((((List.range (1 <<< logRows)).map fun r =>
        if r % nfaChunkSize σ logRows == nfaChunkSize σ logRows - 1 then 1 else 0)[r]?).getD 0) := rfl
theorem env_blk {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "blk" =
      Fp61.ofNat ((((List.range (1 <<< logRows)).map fun r =>
        (r / nfaChunkSize σ logRows) / 8)[r]?).getD 0) := rfl
theorem env_lane {d : CanonicalDescriptor} (σ n logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "lane" =
      Fp61.ofNat ((((List.range (1 <<< logRows)).map fun r =>
        (r / nfaChunkSize σ logRows) % 8)[r]?).getD 0) := rfl

/-! ### Column lookup on `"step"` and `"perm"` -/

private theorem find_committed {s : String} : ∀ {l : List EmitColumn},
    (∀ c ∈ l, c.name = s → c = .committed s) → EmitColumn.committed s ∈ l →
    l.find? (fun c => c.name == s) = some (.committed s)
  | [], _, hex => absurd hex List.not_mem_nil
  | c :: l, hall, hex => by
    by_cases hc : c.name = s
    · rw [List.find?_cons, show (c.name == s) = true from beq_iff_eq.mpr hc,
        hall c List.mem_cons_self hc]
    · rw [List.find?_cons, show (c.name == s) = false from beq_eq_false_iff_ne.mpr hc]
      refine find_committed (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')) ?_
      rcases List.mem_cons.mp hex with h | h
      · exact absurd (by rw [← h]; rfl) hc
      · exact h

theorem head_selCol (x : Nat) : (selCol x).toList.head? = some 's' := by
  change ("s" ++ toString x).toList.head? = some 's'
  rw [String.toList_append]; rfl
theorem head_curCol (x : Nat) : (curCol x).toList.head? = some 'c' := by
  change ("c" ++ toString x).toList.head? = some 'c'
  rw [String.toList_append]; rfl
theorem head_nxtCol (x : Nat) : (nxtCol x).toList.head? = some 'n' := by
  change ("n" ++ toString x).toList.head? = some 'n'
  rw [String.toList_append]; rfl

private theorem ne_of_head {s t : String} {a b : Char} (hs : s.toList.head? = some a)
    (ht : t.toList.head? = some b) (hab : a ≠ b) : t ≠ s := by
  intro h; rw [h, hs] at ht; exact hab (Option.some.inj ht)

theorem step_find {σ n logRows : Nat} {s : String}
    (hs : ∃ a, s.toList.head? = some a ∧ a ≠ 'i' ∧ a ≠ 'b' ∧ a ≠ 'l')
    (hmem : EmitColumn.committed s ∈ (nfaStepTable σ n logRows).columns) :
    (nfaStepTable σ n logRows).columns.find? (fun c => c.name == s) = some (.committed s) := by
  obtain ⟨a, ha, hai, hab, hal⟩ := hs
  apply find_committed _ hmem
  intro c hc hname
  simp only [nfaStepTable, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_finRange, List.not_mem_nil, or_false, true_and] at hc
  rcases hc with ((((h | h | h | h | h | h | h) | ⟨x, _, h⟩) | ⟨q, h⟩) | ⟨q, h⟩) | (h | h | h)
  · subst h; exact absurd hname (ne_of_head ha (show ("i").toList.head? = some 'i' by decide) hai)
  · subst h; exact absurd hname (ne_of_head ha (show ("is_first").toList.head? = some 'i' by decide) hai)
  · subst h; exact absurd hname (ne_of_head ha (show ("is_last").toList.head? = some 'i' by decide) hai)
  · subst h; exact absurd hname (ne_of_head ha (show ("is_cstart").toList.head? = some 'i' by decide) hai)
  · subst h; exact absurd hname (ne_of_head ha (show ("is_cend").toList.head? = some 'i' by decide) hai)
  · subst h; exact absurd hname (ne_of_head ha (show ("blk").toList.head? = some 'b' by decide) hab)
  · subst h; exact absurd hname (ne_of_head ha (show ("lane").toList.head? = some 'l' by decide) hal)
  all_goals (subst h; rw [← hname]; rfl)

theorem env_sel {d : CanonicalDescriptor} {σ n logRows : Nat} (pub w : TableAssignment) (r : Nat)
    {x : Nat} (hx : x ≤ σ) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r (selCol x) = w "step" (selCol x) r := by
  unfold evalEmitColAt
  rw [step_find ⟨'s', head_selCol x, by decide, by decide, by decide⟩ (by
    simp only [nfaStepTable, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, by omega, rfl⟩))))]
  rfl

theorem env_cur {d : CanonicalDescriptor} {σ n logRows : Nat} (pub w : TableAssignment) (r : Nat)
    {q : Nat} (hq : q < n) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r (curCol q) = w "step" (curCol q) r := by
  unfold evalEmitColAt
  rw [step_find ⟨'c', head_curCol q, by decide, by decide, by decide⟩ (by
    simp only [nfaStepTable, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩)))]
  rfl

theorem env_nxt {d : CanonicalDescriptor} {σ n logRows : Nat} (pub w : TableAssignment) (r : Nat)
    {q : Nat} (hq : q < n) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r (nxtCol q) = w "step" (nxtCol q) r := by
  unfold evalEmitColAt
  rw [step_find ⟨'n', head_nxtCol q, by decide, by decide, by decide⟩ (by
    simp only [nfaStepTable, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩))]
  rfl

theorem env_prev_pad {d : CanonicalDescriptor} {σ n logRows : Nat} (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "prev_pad" = w "step" "prev_pad" r := by
  unfold evalEmitColAt
  rw [step_find ⟨'p', by decide, by decide, by decide, by decide⟩ (by simp [nfaStepTable])]
  rfl

theorem env_acc_in {d : CanonicalDescriptor} {σ n logRows : Nat} (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "acc_in" = w "step" "acc_in" r := by
  unfold evalEmitColAt
  rw [step_find ⟨'a', by decide, by decide, by decide, by decide⟩ (by simp [nfaStepTable])]
  rfl

theorem env_acc_out {d : CanonicalDescriptor} {σ n logRows : Nat} (pub w : TableAssignment) (r : Nat) :
    evalEmitColAt (d := d) pub w (nfaStepTable σ n logRows) r "acc_out" = w "step" "acc_out" r := by
  unfold evalEmitColAt
  rw [step_find ⟨'a', by decide, by decide, by decide, by decide⟩ (by simp [nfaStepTable])]
  rfl

/-! ### Column lookup on `"perm"` -/

theorem perm_env_idx {d : CanonicalDescriptor} {σ logRows : Nat} (pub w : TableAssignment) (b : Nat) :
    evalEmitColAt (d := d) pub w (nfaPermTable σ logRows) b "idx" = Fp61.ofNat b := rfl

theorem perm_env_last_blk {d : CanonicalDescriptor} {σ logRows : Nat} (pub w : TableAssignment) (b : Nat) :
    evalEmitColAt (d := d) pub w (nfaPermTable σ logRows) b "is_last_blk" =
      Fp61.ofNat ((((List.range (1 <<< nfaPermLogRows σ logRows)).map fun r =>
        if r == nfaNumBlocks σ logRows - 1 then 1 else 0)[b]?).getD 0) := rfl

theorem perm_env_chain_src {d : CanonicalDescriptor} {σ logRows : Nat} (pub w : TableAssignment) (b : Nat) :
    evalEmitColAt (d := d) pub w (nfaPermTable σ logRows) b "is_chain_src" =
      Fp61.ofNat ((((List.range (1 <<< nfaPermLogRows σ logRows)).map fun r =>
        if r + 1 < nfaNumBlocks σ logRows then 1 else 0)[b]?).getD 0) := rfl

theorem perm_env_chain_dst {d : CanonicalDescriptor} {σ logRows : Nat} (pub w : TableAssignment) (b : Nat) :
    evalEmitColAt (d := d) pub w (nfaPermTable σ logRows) b "is_chain_dst" =
      Fp61.ofNat ((((List.range (1 <<< nfaPermLogRows σ logRows)).map fun r =>
        if 1 ≤ r ∧ r < nfaNumBlocks σ logRows then 1 else 0)[b]?).getD 0) := rfl

theorem perm_env_pop_in {d : CanonicalDescriptor} {σ logRows : Nat} (pub w : TableAssignment) (b : Nat)
    {lane : Nat} (hl : lane < 8) :
    evalEmitColAt (d := d) pub w (nfaPermTable σ logRows) b s!"pop_in_{lane}" =
      Fp61.ofNat ((((List.range (1 <<< nfaPermLogRows σ logRows)).map fun r =>
        if 8 * r + lane < nfaNumLimbs σ logRows then 1 else 0)[b]?).getD 0) := by
  match lane, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem perm_env_pad_in {d : CanonicalDescriptor} {σ logRows : Nat} (pub w : TableAssignment) (b : Nat)
    {lane : Nat} (hl : lane < 8) :
    evalEmitColAt (d := d) pub w (nfaPermTable σ logRows) b s!"pad_in_{lane}" =
      Fp61.ofNat ((((List.range (1 <<< nfaPermLogRows σ logRows)).map fun r =>
        if r < nfaNumBlocks σ logRows ∧ !(8 * r + lane < nfaNumLimbs σ logRows) then 1 else 0)[b]?).getD 0) := by
  match lane, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem perm_env_h {d : CanonicalDescriptor} {σ logRows : Nat} (pub w : TableAssignment) (b : Nat)
    {k : Nat} (hk : k < 4) :
    evalEmitColAt (d := d) pub w (nfaPermTable σ logRows) b s!"h{k}" = pub "perm" s!"h{k}" b := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem perm_env_in {d : CanonicalDescriptor} {σ logRows : Nat} (pub w : TableAssignment) (b : Nat)
    {i : Nat} (hi : i < 12) :
    evalEmitColAt (d := d) pub w (nfaPermTable σ logRows) b (inputName i) = w "perm" (inputName i) b := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl

/-! ### Gates as row equations -/

theorem gate_rows {σ n : Nat} {A : Nfa (Fin σ) n} {logRows : Nat} {pub w : TableAssignment}
    {g : EmitPolyGate} (ht : g.table = "step")
    (h : polyGateSat (compileNfaAbsenceDescriptor A logRows) pub w g = true) :
    ∀ r, r < 1 <<< logRows →
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) r) g.expr = Fp61.ofNat 0 := by
  unfold polyGateSat at h
  rw [ht, find_step] at h
  intro r hr
  exact eq_of_beq (List.all_eq_true.mp h r (List.mem_range.mpr hr))

theorem perm_gate_rows {σ n : Nat} {A : Nfa (Fin σ) n} {logRows : Nat} {pub w : TableAssignment}
    {g : EmitPolyGate} (ht : g.table = "perm")
    (h : polyGateSat (compileNfaAbsenceDescriptor A logRows) pub w g = true) :
    ∀ b, b < 1 <<< nfaPermLogRows σ logRows →
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaPermTable σ logRows) b) g.expr = Fp61.ofNat 0 := by
  unfold polyGateSat at h
  rw [ht, find_perm] at h
  intro b hb
  exact eq_of_beq (List.all_eq_true.mp h b (List.mem_range.mpr hb))

/-- Natural value of the inner closure sum `Σ_x sel_x · Σ_{q ∈ preds(r, x)} cur_q`. -/
def closeSum {σ n : Nat} (A : Nfa (Fin σ) n) (env : String → Fp61) (r : Fin n) : Nat :=
  ((List.range (σ + 1)).map fun x =>
    (env (selCol x)).val * ((preds A r x).map fun q => (env (curCol q)).val).sum).sum

theorem eval_closeGate {σ n : Nat} (A : Nfa (Fin σ) n) (env : String → Fp61) (r : Fin n)
    (hn : (env (nxtCol r.val)).val ≤ 1) :
    evalEmitExpr env (closeGate A r).expr =
      Fp61.ofNat ((1 - (env (nxtCol r.val)).val) * closeSum A env r) := by
  unfold closeGate closeSum
  apply eval_mul2
  · show CommRingOps.sub (Fp61.ofNat 1) (env (nxtCol r.val)) = _
    conv => lhs; rw [← ofNat_val (env (nxtCol r.val))]
    exact one_sub_bit hn
  · rw [eval_sumE, fsum_filterMap]
    intro x _
    cases h : preds A r x with
    | nil => exact Or.inl ⟨rfl, by simp⟩
    | cons p ps =>
      refine Or.inr ⟨_, rfl, ?_⟩
      apply eval_mul2 _ _ _ (eval_col env _)
      rw [eval_sumE, fsum_map_nat env _ (fun q => (env (curCol q)).val) _ (fun q _ => eval_col env _)]

theorem preds_lt {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) (x : Nat) :
    ∀ q ∈ preds A r x, q < n := by
  intro q hq
  unfold preds at hq
  split at hq
  · obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq
    exact q'.isLt
  · rw [List.mem_singleton.mp hq]; exact r.isLt

theorem preds_length {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) (x : Nat) :
    (preds A r x).length ≤ n := by
  unfold preds
  split
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  · have := r.isLt
    simp only [List.length_singleton]; omega

theorem mem_preds_edge {σ n : Nat} (A : Nfa (Fin σ) n) (r q : Fin n) (x : Fin σ)
    (h : A.edge q x r = true) : q.val ∈ preds A r x.val := by
  unfold preds
  split
  · exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, h⟩, rfl⟩
  · exact absurd x.isLt ‹_›

theorem mem_preds_pad {σ n : Nat} (A : Nfa (Fin σ) n) (r : Fin n) : r.val ∈ preds A r σ := by
  unfold preds
  split
  · exact absurd ‹σ < σ› (Nat.lt_irrefl σ)
  · exact List.mem_singleton_self _

/-! ### Packed state limbs -/

def limbNat (env : String → Fp61) (col : Nat → String) (n k : Nat) : Nat :=
  ((List.range limbBits).map fun j =>
    2 ^ j * (if limbBits * k + j < n then (env (col (limbBits * k + j))).val else 0)).sum

theorem eval_packLimb (env : String → Fp61) (col : Nat → String) (n k : Nat) :
    evalEmitExpr env (packLimb col n k) = Fp61.ofNat (limbNat env col n k) := by
  unfold packLimb limbNat
  rw [eval_sumE, fsum_filterMap]
  intro j _
  by_cases hq : limbBits * k + j < n
  · by_cases hj : j = 0
    · subst hj
      refine Or.inr ⟨_, by simp only [hq, ↓reduceIte]; rfl, ?_⟩
      simp only [hq, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
      exact eval_col env _
    · refine Or.inr ⟨_, by simp only [hq, hj, ↓reduceIte]; rfl, ?_⟩
      simp only [hq, ↓reduceIte]
      exact eval_mul2 env _ _ rfl (eval_col env _)
  · exact Or.inl ⟨by simp only [hq, ↓reduceIte], by simp only [hq, ↓reduceIte, Nat.mul_zero]⟩

private theorem bitsum_lt (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) :
    ∀ m, ((List.range m).map fun j => 2 ^ j * b j).sum < 2 ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bitsum_lt b hb m
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.pow_succ]
    have h1 : 2 ^ m * b m ≤ 2 ^ m := by
      have := hb m
      calc 2 ^ m * b m ≤ 2 ^ m * 1 := Nat.mul_le_mul_left _ this
        _ = 2 ^ m := Nat.mul_one _
    omega

private theorem bitsum_inj (b b' : Nat → Nat) (hb : ∀ j, b j ≤ 1) (hb' : ∀ j, b' j ≤ 1) :
    ∀ m, ((List.range m).map fun j => 2 ^ j * b j).sum =
        ((List.range m).map fun j => 2 ^ j * b' j).sum → ∀ j < m, b j = b' j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, h, j, hj => by
    have lt1 := bitsum_lt b hb m
    have lt2 := bitsum_lt b' hb' m
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h
    have hm : b m = b' m := by
      have h1 := hb m
      have h2 := hb' m
      generalize ((List.range m).map fun j => 2 ^ j * b j).sum = s1 at h lt1
      generalize ((List.range m).map fun j => 2 ^ j * b' j).sum = s2 at h lt2
      generalize 2 ^ m = P at h lt1 lt2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with e1 | e1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with e2 | e2 <;>
      rw [e1, e2] at h ⊢ <;> omega
    rw [hm] at h
    by_cases hjm : j = m
    · subst hjm; exact hm
    · exact bitsum_inj b b' hb hb' m (by omega) j (by omega)

theorem limbNat_lt (env : String → Fp61) (col : Nat → String) (n k : Nat)
    (hb : ∀ q, q < n → (env (col q)).val ≤ 1) : limbNat env col n k < p61 := by
  have h := bitsum_lt (fun j => if limbBits * k + j < n then (env (col (limbBits * k + j))).val else 0)
    (fun j => by
      by_cases hq : limbBits * k + j < n
      · simp only [hq, ↓reduceIte]; exact hb _ hq
      · simp only [hq, ↓reduceIte]; omega) limbBits
  unfold limbNat
  exact Nat.lt_trans h (by decide)

theorem limbNat_inj (env env' : String → Fp61) (col col' : Nat → String) (n k : Nat)
    (hb : ∀ q, q < n → (env (col q)).val ≤ 1) (hb' : ∀ q, q < n → (env' (col' q)).val ≤ 1)
    (h : limbNat env col n k = limbNat env' col' n k) :
    ∀ j < limbBits, limbBits * k + j < n →
      (env (col (limbBits * k + j))).val = (env' (col' (limbBits * k + j))).val := by
  intro j hj hq
  have := bitsum_inj
    (fun j => if limbBits * k + j < n then (env (col (limbBits * k + j))).val else 0)
    (fun j => if limbBits * k + j < n then (env' (col' (limbBits * k + j))).val else 0)
    (fun j => by
      by_cases hq : limbBits * k + j < n
      · simp only [hq, ↓reduceIte]; exact hb _ hq
      · simp only [hq, ↓reduceIte]; omega)
    (fun j => by
      by_cases hq : limbBits * k + j < n
      · simp only [hq, ↓reduceIte]; exact hb' _ hq
      · simp only [hq, ↓reduceIte]; omega) limbBits h j hj
  simpa only [hq, ↓reduceIte] using this

/-! ### The `nfa_run` bus -/

theorem collect_step {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment)
    (op : String) (tuple : List EmitExpr) :
    linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w
        { op := op, table := "step", multiplicity := .const 1, tuple := tuple } =
      some ((List.range (1 <<< logRows)).map fun r =>
        evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaStepTable σ n logRows) r) tuple) := by
  have hAll : ((List.range (1 <<< logRows)).all fun _ =>
      Fp61.ofNat 1 == Fp61.ofNat 0 || Fp61.ofNat 1 == Fp61.ofNat 1) = true :=
    List.all_eq_true.mpr fun _ _ => by decide
  have hFilt : (List.range (1 <<< logRows)).filter (fun _ => Fp61.ofNat 1 == Fp61.ofNat 1) =
      List.range (1 <<< logRows) :=
    List.filter_eq_self.mpr fun _ _ => by decide
  have h : linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w
        { op := op, table := "step", multiplicity := .const 1, tuple := tuple } =
      (if ((List.range (1 <<< logRows)).all fun _ =>
          Fp61.ofNat 1 == Fp61.ofNat 0 || Fp61.ofNat 1 == Fp61.ofNat 1) = true then
        some (((List.range (1 <<< logRows)).filter (fun _ => Fp61.ofNat 1 == Fp61.ofNat 1)).map fun r =>
          evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
            (nfaStepTable σ n logRows) r) tuple)
      else none) := rfl
  rw [h, ite_eq_left hAll, hFilt]

abbrev stepTups {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment)
    (tuple : List EmitExpr) : List (List Fp61) :=
  (List.range (1 <<< logRows)).map fun r => evalEmitTuple (evalEmitColAt
    (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaStepTable σ n logRows) r) tuple

abbrev bndTup {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment)
    (j : Nat) (tuple : List EmitExpr) : List Fp61 :=
  evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
    (nfaBndTable n logRows) j) tuple

theorem collect_push {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment) :
    collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "push" (nfaBus σ n).terms =
      some (stepTups A logRows pub w (pushStep σ n).tuple ++
        ([bndTup A logRows pub w 0 (pushBnd n).tuple] ++ [])) := by
  have h4 := collect_cons "push" _ [] (collect_popBnd A logRows pub w)
    (rfl : collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "push" [] = some [])
  have h3 := collect_cons "push" _ _ (collect_pushBnd A logRows pub w) h4
  have h2 := collect_cons "push" _ _ (collect_step A logRows pub w "pop" (popStep n).tuple) h3
  have h1 := collect_cons "push" _ _ (collect_step A logRows pub w "push" (pushStep σ n).tuple) h2
  exact h1

theorem collect_pop {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment) :
    collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "pop" (nfaBus σ n).terms =
      some (stepTups A logRows pub w (popStep n).tuple ++
        [bndTup A logRows pub w 1 (popBnd n).tuple]) := by
  have h4 := collect_cons "pop" _ [] (collect_popBnd A logRows pub w)
    (rfl : collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "pop" [] = some [])
  have h3 := collect_cons "pop" _ _ (collect_pushBnd A logRows pub w) h4
  have h2 := collect_cons "pop" _ _ (collect_step A logRows pub w "pop" (popStep n).tuple) h3
  have h1 := collect_cons "pop" _ _ (collect_step A logRows pub w "push" (pushStep σ n).tuple) h2
  exact h1

theorem pop_mem_push {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) (pub w : TableAssignment)
    (hBus : linmemBusSat (compileNfaAbsenceDescriptor A logRows) pub w (nfaBus σ n) = true)
    {tup : List Fp61} (htup : tup ∈ stepTups A logRows pub w (popStep n).tuple) :
    tup ∈ stepTups A logRows pub w (pushStep σ n).tuple ∨
      tup = bndTup A logRows pub w 0 (pushBnd n).tuple := by
  unfold linmemBusSat at hBus
  rw [collect_push, collect_pop] at hBus
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hBus
  have hpop : tup ∈ stepTups A logRows pub w (popStep n).tuple ++
      [bndTup A logRows pub w 1 (popBnd n).tuple] := List.mem_append_left _ htup
  have hc := hBus.2 tup (List.mem_append_right _ hpop)
  have hpos : 0 < List.count tup (stepTups A logRows pub w (popStep n).tuple ++
      [bndTup A logRows pub w 1 (popBnd n).tuple]) := List.count_pos_iff.mpr hpop
  rw [← hc] at hpos
  have hmem := List.count_pos_iff.mp hpos
  simpa only [List.append_nil, List.mem_append, List.mem_singleton] using hmem

/-! ### Row facts extracted from `Sat` -/

abbrev selBit (w : TableAssignment) (r x : Nat) : Nat := (w "step" (selCol x) r).val
abbrev curBit (w : TableAssignment) (r q : Nat) : Nat := (w "step" (curCol q) r).val
abbrev nxtBit (w : TableAssignment) (r q : Nat) : Nat := (w "step" (nxtCol q) r).val

section RowFacts
variable {σ n : Nat} {A : Nfa (Fin σ) n} {logRows : Nat} {pub w : TableAssignment}

private theorem mem_prefix_gates {L : List EmitPolyGate} {g : EmitPolyGate} (hg : g ∈ L)
    (R : List EmitPolyGate) : g ∈ L ++ R := List.mem_append_left R hg

theorem mem_gates_of_bool {g : EmitPolyGate} (hg : g ∈ nfaBoolGates σ n) :
    g ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
  rw [polyGates_eq]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hg)))))))

theorem sat_sel_bit (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) {r : Nat}
    (hr : r < 1 <<< logRows) {x : Nat} (hx : x ≤ σ) : selBit w r x ≤ 1 := by
  have hmem : mkBoolGate s!"bool_s{x}" "step" (selCol x) ∈
      (compileNfaAbsenceDescriptor A logRows).polyGates :=
    mem_gates_of_bool (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨x, List.mem_range.mpr (by omega), rfl⟩)))
  have h0 := gate_rows rfl (h.1 _ hmem) r hr
  change CommRingOps.mul (evalEmitColAt pub w _ r (selCol x)) (CommRingOps.mul
    (CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ r (selCol x))) CommRingOps.one) = _ at h0
  rw [env_sel pub w r hx] at h0
  exact val_le_one_of_bool h0

theorem sat_cur_bit (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) {r : Nat}
    (hr : r < 1 <<< logRows) {q : Nat} (hq : q < n) : curBit w r q ≤ 1 := by
  have hmem : mkBoolGate s!"bool_c{q}" "step" (curCol q) ∈
      (compileNfaAbsenceDescriptor A logRows).polyGates :=
    mem_gates_of_bool (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩)))
  have h0 := gate_rows rfl (h.1 _ hmem) r hr
  change CommRingOps.mul (evalEmitColAt pub w _ r (curCol q)) (CommRingOps.mul
    (CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ r (curCol q))) CommRingOps.one) = _ at h0
  rw [env_cur pub w r hq] at h0
  exact val_le_one_of_bool h0

theorem sat_nxt_bit (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) {r : Nat}
    (hr : r < 1 <<< logRows) {q : Nat} (hq : q < n) : nxtBit w r q ≤ 1 := by
  have hmem : mkBoolGate s!"bool_n{q}" "step" (nxtCol q) ∈
      (compileNfaAbsenceDescriptor A logRows).polyGates :=
    mem_gates_of_bool (List.mem_append_right _
      (List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩))
  have h0 := gate_rows rfl (h.1 _ hmem) r hr
  change CommRingOps.mul (evalEmitColAt pub w _ r (nxtCol q)) (CommRingOps.mul
    (CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ r (nxtCol q))) CommRingOps.one) = _ at h0
  rw [env_nxt pub w r hq] at h0
  exact val_le_one_of_bool h0

theorem sat_onehot (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hσ : σ + 1 < p61)
    {r : Nat} (hr : r < 1 <<< logRows) :
    ((List.range (σ + 1)).map fun x => selBit w r x).sum = 1 := by
  have hmem : onehotGate σ ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
    rw [polyGates_eq]; simp
  have h0 := gate_rows rfl (h.1 _ hmem) r hr
  change CommRingOps.sub (evalEmitExpr _ (sumE ((List.range (σ + 1)).map fun x => .col (selCol x))))
    (Fp61.ofNat 1) = _ at h0
  rw [eval_sumE, fsum_map_nat _ _ (fun x => selBit w r x) _ (fun x hx => by
    rw [eval_col, env_sel pub w r (Nat.le_of_lt_succ (List.mem_range.mp hx))])] at h0
  have h1 := LawfulCommRing.eq_of_sub_eq_zero h0
  have hle := sum_le_of_le (fun x => selBit w r x) 1 (List.range (σ + 1)) (fun x hx =>
    sat_sel_bit h hr (Nat.le_of_lt_succ (List.mem_range.mp hx)))
  rw [List.length_range, Nat.mul_one] at hle
  exact ofNat_inj (by omega) (by decide) h1

theorem closeGate_mem (r : Fin n) : closeGate A r ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
  rw [polyGates_eq]
  simp only [List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨r, ?_, rfl⟩))))))
  refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
  rw [Bool.not_eq_true', List.all_eq_false]
  refine ⟨σ, List.mem_range.mpr (Nat.lt_succ_self σ), ?_⟩
  have hp := mem_preds_pad A r
  cases hc : preds A r σ with
  | nil => rw [hc] at hp; exact absurd hp List.not_mem_nil
  | cons _ _ => simp

theorem sat_close (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hσn : (σ + 1) * n < p61) {r : Nat} (hr : r < 1 <<< logRows) (r' : Fin n)
    (hn0 : nxtBit w r r'.val = 0) {x : Nat} (hx : x ≤ σ) (hs : selBit w r x = 1)
    {q : Nat} (hq : q ∈ preds A r' x) : curBit w r q = 0 := by
  have h0 := gate_rows rfl (h.1 _ (closeGate_mem (logRows := logRows) r')) r hr
  have hnb : (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) r (nxtCol r'.val)).val ≤ 1 := by
    rw [env_nxt pub w r r'.isLt]; exact sat_nxt_bit h hr r'.isLt
  rw [eval_closeGate A _ r' hnb, env_nxt pub w r r'.isLt] at h0
  change Fp61.ofNat ((1 - nxtBit w r r'.val) * _) = _ at h0
  rw [hn0, Nat.sub_zero, Nat.one_mul] at h0
  have hcs : closeSum A (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) r) r' = ((List.range (σ + 1)).map fun x =>
        selBit w r x * ((preds A r' x).map fun q => curBit w r q).sum).sum := by
    unfold closeSum
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [env_sel pub w r (Nat.le_of_lt_succ (List.mem_range.mp hx))]
    congr 2
    apply List.map_congr_left
    intro q hq
    rw [env_cur pub w r (preds_lt A r' x q hq)]
  rw [hcs] at h0
  have hle : ((List.range (σ + 1)).map fun x =>
      selBit w r x * ((preds A r' x).map fun q => curBit w r q).sum).sum ≤ (σ + 1) * n := by
    have := sum_le_of_le (fun x => selBit w r x * ((preds A r' x).map fun q => curBit w r q).sum)
      n (List.range (σ + 1)) (fun x hx => by
      have hx' : x ≤ σ := Nat.le_of_lt_succ (List.mem_range.mp hx)
      have hin := sum_le_of_le (fun q => curBit w r q) 1 (preds A r' x) (fun q hq =>
        sat_cur_bit h hr (preds_lt A r' x q hq))
      rw [Nat.mul_one] at hin
      have hsb := sat_sel_bit h hr hx'
      have hpl := preds_length A r' x
      calc selBit w r x * _ ≤ 1 * _ := Nat.mul_le_mul_right _ hsb
        _ ≤ n := by rw [Nat.one_mul]; omega)
    rwa [List.length_range] at this
  have hz := ofNat_inj (by omega) (by decide) h0
  have hterm := eq_zero_of_sum_eq_zero _ _ hz x (List.mem_range.mpr (by omega))
  rw [hs, Nat.one_mul] at hterm
  exact eq_zero_of_sum_eq_zero _ _ hterm q hq

def initGate {σ n : Nat} (A : Nfa (Fin σ) n) : EmitPolyGate :=
  { name := "init", table := "step",
    expr := .mul [.col "is_first", sumE ((((List.finRange n).filter A.init).map Fin.val).map
      fun q => .sub (.const 1) (.col (curCol q)))] }

def finalGate {σ n : Nat} (A : Nfa (Fin σ) n) : EmitPolyGate :=
  { name := "final", table := "step",
    expr := .mul [.col "is_last", sumE ((((List.finRange n).filter A.accept).map Fin.val).map
      fun q => .col (nxtCol q))] }

theorem initGate_mem {q : Fin n} (hq : A.init q = true) :
    initGate A ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
  have hne : (((List.finRange n).filter A.init).map Fin.val).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨q.val, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, hq⟩, rfl⟩⟩
  have hg : initGates A = [initGate A] := by
    unfold initGates; simp only [hne, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [polyGates_eq, hg]; simp

theorem finalGate_mem {q : Fin n} (hq : A.accept q = true) :
    finalGate A ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
  have hne : (((List.finRange n).filter A.accept).map Fin.val).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨q.val, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, hq⟩, rfl⟩⟩
  have hg : finalGates A = [finalGate A] := by
    unfold finalGates; simp only [hne, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [polyGates_eq, hg]; simp

theorem mem_vals_lt {P : Fin n → Bool} {q : Nat} (hq : q ∈ ((List.finRange n).filter P).map Fin.val) :
    q < n := by
  obtain ⟨q', _, rfl⟩ := List.mem_map.mp hq
  exact q'.isLt

theorem sat_init (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hn : n < p61)
    (q : Fin n) (hq : A.init q = true) : curBit w 0 q.val = 1 := by
  have h0 := gate_rows rfl (h.1 _ (initGate_mem (logRows := logRows) hq)) 0 (one_le_T logRows)
  have hsum : ∀ q ∈ ((List.finRange n).filter A.init).map Fin.val,
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) 0) (.sub (.const 1) (.col (curCol q))) =
        Fp61.ofNat (1 - curBit w 0 q) := fun q hq' => by
    show CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ 0 (curCol q)) = _
    rw [env_cur pub w 0 (mem_vals_lt hq'), ← one_sub_bit (sat_cur_bit h (one_le_T logRows)
      (mem_vals_lt hq')), ofNat_val]
  have hfirst : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) 0) (.col "is_first") = Fp61.ofNat 1 := rfl
  change evalEmitExpr _ (.mul [.col "is_first", sumE ((((List.finRange n).filter A.init).map
    Fin.val).map fun q => .sub (.const 1) (.col (curCol q)))]) = _ at h0
  rw [eval_mul2 _ _ _ hfirst (by rw [eval_sumE]; exact fsum_map_nat _ _ _ _ hsum), Nat.one_mul] at h0
  have hle := sum_le_of_le (fun q => 1 - curBit w 0 q) 1
    (((List.finRange n).filter A.init).map Fin.val) (fun _ _ => Nat.sub_le _ _)
  rw [Nat.mul_one, List.length_map] at hle
  have hlen := Nat.le_trans (List.length_filter_le A.init (List.finRange n))
    (Nat.le_of_eq List.length_finRange)
  have hz := ofNat_inj (by omega) (by decide) h0
  have hq0 := eq_zero_of_sum_eq_zero _ _ hz q.val
    (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, hq⟩, rfl⟩)
  have := sat_cur_bit h (one_le_T logRows) q.isLt
  omega

theorem lastVals_last (T : Nat) : ((nfaLastVals T)[T - 1]?).getD 0 = 1 := by
  have hLen : ((List.range (T - 1)).map (fun _ => (0 : Nat))).length = T - 1 := by
    rw [List.length_map, List.length_range]
  unfold nfaLastVals
  rw [List.getElem?_append_right (Nat.le_of_eq hLen), hLen, Nat.sub_self]
  rfl

theorem sat_final (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hn : n < p61)
    (q : Fin n) (hq : A.accept q = true) : nxtBit w ((1 <<< logRows) - 1) q.val = 0 := by
  have hT := one_le_T logRows
  have hr : (1 <<< logRows) - 1 < 1 <<< logRows := by omega
  have h0 := gate_rows rfl (h.1 _ (finalGate_mem (logRows := logRows) hq)) _ hr
  have hsum : ∀ q ∈ ((List.finRange n).filter A.accept).map Fin.val,
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) ((1 <<< logRows) - 1)) (.col (nxtCol q)) =
        Fp61.ofNat (nxtBit w ((1 <<< logRows) - 1) q) := fun q hq' => by
    rw [eval_col, env_nxt pub w _ (mem_vals_lt (P := A.accept) hq')]
  have hlast : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) ((1 <<< logRows) - 1)) (.col "is_last") = Fp61.ofNat 1 := by
    show evalEmitColAt pub w _ _ "is_last" = _
    rw [env_last, lastVals_last]
  change evalEmitExpr _ (.mul [.col "is_last", sumE ((((List.finRange n).filter A.accept).map
    Fin.val).map fun q => .col (nxtCol q))]) = _ at h0
  rw [eval_mul2 _ _ _ hlast
    (by rw [eval_sumE]; exact fsum_map_nat _ _ _ _ hsum), Nat.one_mul] at h0
  have hle := sum_le_of_le (nxtBit w ((1 <<< logRows) - 1)) 1
    (((List.finRange n).filter A.accept).map Fin.val) (fun q hq' =>
    sat_nxt_bit h hr (mem_vals_lt (P := A.accept) hq'))
  rw [Nat.mul_one, List.length_map] at hle
  have hlen := Nat.le_trans (List.length_filter_le A.accept (List.finRange n))
    (Nat.le_of_eq List.length_finRange)
  have hz := ofNat_inj (by omega) (by decide) h0
  exact eq_zero_of_sum_eq_zero _ _ hz q.val
    (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange _, hq⟩, rfl⟩)

/-- The `nfa_run` bus chains `nxt` -> `cur`, `s_σ` -> `prev_pad`, and `acc_out` -> `acc_in`. -/
theorem sat_chain_all (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) {r : Nat} (hr : r + 1 < 1 <<< logRows) :
    (∀ q < n, curBit w (r + 1) q = nxtBit w r q) ∧
    w "step" "prev_pad" (r + 1) = w "step" (selCol σ) r ∧
    w "step" "acc_in" (r + 1) = w "step" "acc_out" r := by
  have hBus := h.2.2.1 (nfaBus σ n) (by rw [buses_eq]; simp)
  have hmem : evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) (r + 1)) (popStep n).tuple ∈
      stepTups A logRows pub w (popStep n).tuple :=
    List.mem_map.mpr ⟨r + 1, List.mem_range.mpr hr, rfl⟩
  rcases pop_mem_push A logRows pub w hBus hmem with hpush | hbnd
  · obtain ⟨ρ, hρ, heq⟩ := List.mem_map.mp hpush
    have hρT := List.mem_range.mp hρ
    obtain ⟨hhead, htail⟩ := List.cons.inj heq
    have e1 : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) ρ) (.add [.col "i", .const 1]) = Fp61.ofNat (ρ + 1) := by
      show CommRingOps.add (evalEmitColAt pub w _ ρ "i")
        (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero) = _
      rw [env_i, LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring]
    have e2 : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) (r + 1)) (.col "i") = Fp61.ofNat (r + 1) := env_i _ _ _ _ _ _
    rw [e1, e2] at hhead
    have hρr : ρ = r := by
      have := ofNat_inj (by omega) (by omega) hhead
      omega
    subst hρr
    have hLenN : (evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) ρ) (packed nxtCol n)).length = limbCount n := by
      simp [evalEmitTuple, packed]
    have hLenC : (evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) (ρ + 1)) (packed curCol n)).length = limbCount n := by
      simp [evalEmitTuple, packed]
    have hSplit :
        evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
            (nfaStepTable σ n logRows) ρ) (packed nxtCol n) =
          evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
            (nfaStepTable σ n logRows) (ρ + 1)) (packed curCol n) ∧
        evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
            (nfaStepTable σ n logRows) ρ) [.col (selCol σ), .col "acc_out"] =
          evalEmitTuple (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
            (nfaStepTable σ n logRows) (ρ + 1)) [.col "prev_pad", .col "acc_in"] := by
      have hT2 : (packed nxtCol n).map (evalEmitExpr (evalEmitColAt
            (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaStepTable σ n logRows) ρ)) ++
          ([EmitExpr.col (selCol σ), EmitExpr.col "acc_out"]).map (evalEmitExpr (evalEmitColAt
            (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaStepTable σ n logRows) ρ)) =
          (packed curCol n).map (evalEmitExpr (evalEmitColAt
            (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaStepTable σ n logRows) (ρ + 1))) ++
          ([EmitExpr.col "prev_pad", EmitExpr.col "acc_in"]).map (evalEmitExpr (evalEmitColAt
            (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaStepTable σ n logRows) (ρ + 1))) := by
        rw [← List.map_append, ← List.map_append]
        exact htail
      exact List.append_inj hT2 (by rw [hLenN, hLenC])
    refine ⟨fun q hq => ?_, ?_, ?_⟩
    · have hk : q / limbBits < limbCount n := by unfold limbCount limbBits; omega
      have hget := congrArg (fun l => l[q / limbBits]?) hSplit.1
      simp only [evalEmitTuple, packed, List.map_map, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Function.comp_def] at hget
      have hv := Option.some.inj hget
      rw [eval_packLimb, eval_packLimb] at hv
      have hbN : ∀ q, q < n → ((evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaStepTable σ n logRows) ρ) (nxtCol q)).val ≤ 1 := fun q hq => by
        rw [env_nxt pub w ρ hq]; exact sat_nxt_bit h hρT hq
      have hbC : ∀ q, q < n → ((evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaStepTable σ n logRows) (ρ + 1)) (curCol q)).val ≤ 1 := fun q hq => by
        rw [env_cur pub w (ρ + 1) hq]; exact sat_cur_bit h hr hq
      have hnat := ofNat_inj (limbNat_lt _ _ n _ hbN) (limbNat_lt _ _ n _ hbC) hv
      have hbit := limbNat_inj _ _ _ _ n _ hbN hbC hnat (q % limbBits)
        (Nat.mod_lt _ (by unfold limbBits; omega)) (by rw [Nat.div_add_mod]; exact hq)
      rw [Nat.div_add_mod, env_nxt pub w ρ hq, env_cur pub w (ρ + 1) hq] at hbit
      exact hbit.symm
    · have hp := (List.cons.inj hSplit.2).1
      simp only [evalEmitExpr, env_sel pub w ρ (Nat.le_refl σ), env_prev_pad pub w (ρ + 1)] at hp
      exact hp.symm
    · have ha := (List.cons.inj (List.cons.inj hSplit.2).2).1
      simp only [evalEmitExpr, env_acc_out pub w ρ, env_acc_in pub w (ρ + 1)] at ha
      exact ha.symm
  · have hhead := (List.cons.inj hbnd).1
    have e2 : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) (r + 1)) (.col "i") = Fp61.ofNat (r + 1) := env_i _ _ _ _ _ _
    have e3 : evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaBndTable n logRows) 0) (.col "pos") = Fp61.ofNat 0 := pos0 _ _ _ _
    rw [e2, e3] at hhead
    have := ofNat_inj (by omega) (by decide) hhead
    omega

theorem sat_chain (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) {r : Nat} (hr : r + 1 < 1 <<< logRows) {q : Nat} (hq : q < n) :
    curBit w (r + 1) q = nxtBit w r q :=
  (sat_chain_all h hT hr).1 q hq

end RowFacts

/-! ### Decoded word, trailing padding, and commitment binding -/

def nfaLetterAt (σ : Nat) (w : TableAssignment) (r : Nat) : Option (Fin σ) :=
  (List.finRange σ).find? fun x => selBit w r x.val == 1

def nfaWord (σ logRows : Nat) (w : TableAssignment) : List (Fin σ) :=
  (List.range (1 <<< logRows)).filterMap (nfaLetterAt σ w)

/-- The 4 blinding salt limbs committed on row `0` of `"perm"` (`in_8 .. in_11`). -/
def nfaSalt (w : TableAssignment) : List Nat :=
  (List.range 4).map fun k => (w "perm" (inputName (8 + k)) 0).val

/-- The 4 public commitment limbs on row `nfaNumBlocks σ logRows - 1` of `"perm"` (`h0 .. h3`). -/
def nfaPubCommit (σ logRows : Nat) (pub : TableAssignment) : List Nat :=
  (List.range 4).map fun k => (pub "perm" s!"h{k}" (nfaNumBlocks σ logRows - 1)).val

theorem trace_absent {σ n : Nat} (A : Nfa (Fin σ) n) (T : Nat) (hT : 1 ≤ T)
    (letter : Nat → Option (Fin σ)) (cur nxt : Nat → Nat → Nat)
    (hpad : ∀ r, r < T → letter r = none → ∀ q : Fin n, cur r q.val = 1 → nxt r q.val = 1)
    (hstep : ∀ r, r < T → ∀ x, letter r = some x → ∀ q r' : Fin n, cur r q.val = 1 →
      A.edge q x r' = true → nxt r r'.val = 1)
    (hchain : ∀ r, r + 1 < T → ∀ q : Fin n, cur (r + 1) q.val = nxt r q.val)
    (hinit : ∀ q : Fin n, A.init q = true → cur 0 q.val = 1)
    (hfinal : ∀ q : Fin n, A.accept q = true → nxt (T - 1) q.val ≠ 1) :
    ¬ A.Lang ((List.range T).filterMap letter) := by
  let S : Nat → Fin n → Prop := fun r q => (r < T ∧ cur r q.val = 1) ∨ (r = T ∧ nxt (T - 1) q.val = 1)
  have advance : ∀ r, r < T → ∀ q : Fin n, nxt r q.val = 1 → S (r + 1) q := by
    intro r hr q hq
    by_cases hr1 : r + 1 < T
    · exact Or.inl ⟨hr1, (hchain r hr1 q).trans hq⟩
    · have : r = T - 1 := by omega
      subst this
      exact Or.inr ⟨by omega, hq⟩
  have claim : ∀ k r, r + k = T → ∀ q, S r q →
      ¬ AcceptsFrom A q ((List.range' r k).filterMap letter) := by
    intro k
    induction k with
    | zero =>
      intro r hrk q hS hacc
      have hrT : r = T := by omega
      cases hacc with
      | done hacc =>
        rcases hS with ⟨hlt, _⟩ | ⟨_, hn⟩
        · omega
        · exact hfinal q hacc hn
    | succ k ih =>
      intro r hrk q hS hacc
      have hrT : r < T := by omega
      have hc : cur r q.val = 1 := by
        rcases hS with ⟨_, hc⟩ | ⟨hr, _⟩
        · exact hc
        · omega
      have hrange : List.range' r (k + 1) = r :: List.range' (r + 1) k := rfl
      rw [hrange, List.filterMap_cons] at hacc
      cases hl : letter r with
      | none =>
        rw [hl] at hacc
        exact ih (r + 1) (by omega) q (advance r hrT q (hpad r hrT hl q hc)) hacc
      | some x =>
        rw [hl] at hacc
        cases hacc with
        | step he hrest =>
          exact ih (r + 1) (by omega) _ (advance r hrT _ (hstep r hrT x hl q _ hc he)) hrest
  rintro ⟨q, hq, hacc⟩
  rw [List.range_eq_range'] at hacc
  exact claim T 0 (Nat.zero_add T) q (Or.inl ⟨by omega, hinit q hq⟩) hacc

private theorem single_le_sum (f : Nat → Nat) : ∀ m x, x < m → f x ≤ ((List.range m).map f).sum
  | 0, _, hx => absurd hx (Nat.not_lt_zero _)
  | m + 1, x, hx => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hxm : x < m
    · have := single_le_sum f m x hxm; omega
    · have : x = m := by omega
      subst this; omega

private theorem pair_le_sum (f : Nat → Nat) : ∀ m x y, x < y → y < m →
    f x + f y ≤ ((List.range m).map f).sum
  | 0, _, _, _, hy => absurd hy (Nat.not_lt_zero _)
  | m + 1, x, y, hxy, hy => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hym : y < m
    · have := pair_le_sum f m x y hxy hym; omega
    · have : y = m := by omega
      subst this
      have := single_le_sum f y x hxy; omega

section DecodingAndCommit
variable {σ n : Nat} {A : Nfa (Fin σ) n} {logRows : Nat} {pub w : TableAssignment}

theorem sat_sel_unique (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hσ : σ + 1 < p61)
    {r : Nat} (hr : r < 1 <<< logRows) {x y : Nat} (hx : x ≤ σ) (hy : y ≤ σ)
    (h1 : selBit w r x = 1) (h2 : selBit w r y = 1) : x = y := by
  have hsum := sat_onehot h hσ hr
  rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
  · have := pair_le_sum (fun x => selBit w r x) (σ + 1) x y hxy (by omega)
    omega
  · exact hxy
  · have := pair_le_sum (fun x => selBit w r x) (σ + 1) y x hxy (by omega)
    omega

theorem sat_letter_spec (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) (hσ : σ + 1 < p61)
    {r : Nat} (hr : r < 1 <<< logRows) :
    (nfaLetterAt σ w r = none ↔ selBit w r σ = 1) ∧
      ∀ x : Fin σ, nfaLetterAt σ w r = some x ↔ selBit w r x.val = 1 := by
  refine ⟨⟨fun hl => ?_, fun hpad => ?_⟩, fun x => ⟨fun hl => ?_, fun hx => ?_⟩⟩
  · have hzero : ∀ x : Fin σ, selBit w r x.val = 0 := by
      intro x
      have hne := List.find?_eq_none.mp hl x (List.mem_finRange x)
      have hb := sat_sel_bit h hr (Nat.le_of_lt x.isLt)
      simp only [beq_iff_eq] at hne
      omega
    have hsum := sat_onehot h hσ hr
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton] at hsum
    have hle := sum_le_of_le (fun x => selBit w r x) 0 (List.range σ) (fun x hx =>
      Nat.le_of_eq (hzero ⟨x, List.mem_range.mp hx⟩))
    rw [Nat.mul_zero] at hle
    omega
  · apply List.find?_eq_none.mpr
    intro x _ hx
    have := sat_sel_unique h hσ hr (Nat.le_of_lt x.isLt) (Nat.le_refl σ) (beq_iff_eq.mp hx) hpad
    exact absurd x.isLt (by omega)
  · simpa only [beq_iff_eq] using List.find?_some hl
  · cases hl : nfaLetterAt σ w r with
    | none =>
      have := List.find?_eq_none.mp hl x (List.mem_finRange x)
      simp only [beq_iff_eq] at this
      exact absurd hx this
    | some y =>
      have hy : selBit w r y.val = 1 := by simpa only [beq_iff_eq] using List.find?_some hl
      exact congrArg some (Fin.ext (sat_sel_unique h hσ hr (Nat.le_of_lt y.isLt)
        (Nat.le_of_lt x.isLt) hy hx))

/-- `mono_pad` + `nfa_run`: once padding starts at row `r`, row `r + 1` is also padding. -/
theorem sat_mono_pad (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) {r : Nat} (hr : r + 1 < 1 <<< logRows)
    (hpad : selBit w r σ = 1) : selBit w (r + 1) σ = 1 := by
  have hmem : monoPadGate σ ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
    rw [polyGates_eq]; simp
  have h0 := gate_rows rfl (h.1 _ hmem) (r + 1) hr
  change CommRingOps.mul (evalEmitColAt pub w _ (r + 1) "prev_pad")
    (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ (r + 1) (selCol σ)))
      CommRingOps.one) = _ at h0
  rw [LawfulCommRing.mul_one, env_prev_pad, env_sel pub w (r + 1) (Nat.le_refl σ),
    (sat_chain_all h hT hr).2.1] at h0
  have h1 : w "step" (selCol σ) r = Fp61.ofNat 1 := by
    rw [← ofNat_val (w "step" (selCol σ) r)]
    exact congrArg Fp61.ofNat hpad
  rw [h1, fp1_mul] at h0
  have heq := (LawfulCommRing.eq_of_sub_eq_zero h0).symm
  exact congrArg Fp61.val heq

theorem sat_pad_suffix (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) (hσ : σ + 1 < p61) :
    ∀ {r1 r2 : Nat}, r1 ≤ r2 → r2 < 1 <<< logRows →
      nfaLetterAt σ w r1 = none → nfaLetterAt σ w r2 = none := by
  intro r1 r2 hle hr2 h1
  induction r2 with
  | zero =>
    have : r1 = 0 := by omega
    subst this; exact h1
  | succ r2 ih =>
    by_cases hEq : r1 = r2 + 1
    · subst hEq; exact h1
    · have hPrev := ih (by omega) (by omega)
      have hp1 := (sat_letter_spec h hσ (by omega)).1.mp hPrev
      exact (sat_letter_spec h hσ hr2).1.mpr (sat_mono_pad h hT hr2 hp1)

private theorem filterMap_range_prefix {α : Type} (f : Nat → Option α) :
    ∀ (T : Nat), (∀ i j, i ≤ j → j < T → f i = none → f j = none) →
      ∀ r < T, ((List.range T).filterMap f)[r]? = f r
  | 0, _, r, hr => by omega
  | T + 1, hMono, r, hr => by
    rw [List.range_succ, List.filterMap_append]
    have ih := filterMap_range_prefix f T (fun i j hij hj => hMono i j hij (by omega))
    cases hFT : f T with
    | none =>
      simp only [List.filterMap_cons, hFT, List.filterMap_nil, List.append_nil]
      by_cases hrT : r < T
      · exact ih r hrT
      · have hEqT : r = T := by omega
        subst hEqT
        have hlen : ((List.range r).filterMap f).length ≤ r := by
          calc ((List.range r).filterMap f).length ≤ (List.range r).length := List.length_filterMap_le _ _
            _ = r := List.length_range
        exact (List.getElem?_eq_none hlen).trans hFT.symm
    | some x =>
      have hAllSome : ∀ i < T, (f i).isSome = true := by
        intro i hi
        cases hfi : f i with
        | none =>
          have := hMono i T (by omega) (Nat.lt_succ_self T) hfi
          rw [hFT] at this; cases this
        | some _ => rfl
      have hLen : ((List.range T).filterMap f).length = T := by
        have go : ∀ m, (∀ i < m, (f i).isSome = true) → ((List.range m).filterMap f).length = m := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            rw [List.range_succ, List.filterMap_append, List.length_append, ihm (fun i hi => hm i (by omega))]
            cases hfm : f m with
            | none => have := hm m (Nat.lt_succ_self m); rw [hfm] at this; cases this
            | some _ => simp [hfm]
        exact go T hAllSome
      simp only [List.filterMap_cons, hFT, List.filterMap_nil]
      by_cases hrT : r < T
      · rw [List.getElem?_append_left (by omega)]
        exact ih r hrT
      · have hEqT : r = T := by omega
        subst hEqT
        rw [List.getElem?_append_right (by omega), hLen, Nat.sub_self]
        exact hFT.symm

theorem sat_eval_symExpr (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) (hσ : σ + 1 < p61) {r : Nat} (hr : r < 1 <<< logRows) :
    evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
      (nfaStepTable σ n logRows) r) (symExpr σ) =
      Fp61.ofNat (nfaPaddedSym (nfaWord σ logRows w) r) := by
  unfold symExpr
  rw [eval_sumE, fsum_map_nat _ _ (fun x => (x + 1) * selBit w r x) (List.range σ) (fun x hx => by
    have hxlt : x < σ := List.mem_range.mp hx
    by_cases hx0 : x = 0
    · subst hx0
      simp only [↓reduceIte, Nat.zero_add, Nat.one_mul]
      rw [eval_col, env_sel pub w r (Nat.le_of_lt hxlt)]
    · simp only [hx0, ↓reduceIte]
      exact eval_mul2 _ _ _ rfl (by rw [eval_col, env_sel pub w r (Nat.le_of_lt hxlt)]))]
  have hAt : (nfaWord σ logRows w)[r]? = nfaLetterAt σ w r :=
    filterMap_range_prefix (nfaLetterAt σ w) (1 <<< logRows)
      (fun i j hij hj => sat_pad_suffix h hT hσ hij hj) r hr
  unfold nfaPaddedSym
  rw [hAt]
  cases hl : nfaLetterAt σ w r with
  | none =>
    have hpad := (sat_letter_spec h hσ hr).1.mp hl
    have hzero : ∀ x ∈ List.range σ, (x + 1) * selBit w r x = 0 := by
      intro x hx
      have hxlt : x < σ := List.mem_range.mp hx
      have hb := sat_sel_bit h hr (Nat.le_of_lt hxlt)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h0 | h1
      · rw [h0, Nat.mul_zero]
      · have := sat_sel_unique h hσ hr (Nat.le_of_lt hxlt) (Nat.le_refl σ) h1 hpad
        omega
    have hsum : ((List.range σ).map fun x => (x + 1) * selBit w r x).sum = 0 := by
      have hle := sum_le_of_le (fun x => (x + 1) * selBit w r x) 0 (List.range σ)
        (fun x hx => Nat.le_of_eq (hzero x hx))
      rw [Nat.mul_zero] at hle; omega
    rw [hsum]
  | some y =>
    have hy1 := ((sat_letter_spec h hσ hr).2 y).mp hl
    have hsum' : ∀ m ≤ σ, ((List.range m).map fun x => (x + 1) * selBit w r x).sum =
        if y.val < m then y.val + 1 else 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hmσ : m < σ := by omega
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        by_cases hlt : y.val < m
        · have hb := sat_sel_bit h hr (Nat.le_of_lt hmσ)
          have hm0 : selBit w r m = 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h0 | h1
            · exact h0
            · exact absurd (sat_sel_unique h hσ hr (Nat.le_of_lt hmσ) (Nat.le_of_lt y.isLt) h1 hy1) (by omega)
          rw [ih (by omega), ite_eq_left hlt, hm0, Nat.mul_zero, Nat.add_zero, ite_eq_left (by omega)]
        · by_cases heq : y.val = m
          · subst heq
            rw [ih (by omega), ite_eq_right (Nat.lt_irrefl _), Nat.zero_add, hy1, Nat.mul_one,
              ite_eq_left (Nat.lt_succ_self _)]
          · have hb := sat_sel_bit h hr (Nat.le_of_lt hmσ)
            have hm0 : selBit w r m = 0 := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h0 | h1
              · exact h0
              · exact absurd (sat_sel_unique h hσ hr (Nat.le_of_lt hmσ) (Nat.le_of_lt y.isLt) h1 hy1) (by omega)
            rw [ih (by omega), ite_eq_right hlt, hm0, Nat.mul_zero, Nat.add_zero, ite_eq_right (by omega)]
    rw [hsum' σ (Nat.le_refl σ), ite_eq_left y.isLt]

/-- `acc_step` + `nfa_run`: at chunk end `j * K + K - 1`, `acc_out` equals `packWordChunk`. -/
theorem pack_word_sound (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) (hσ : σ + 1 < p61)
    {j : Nat} (hj : j < nfaNumLimbs σ logRows) :
    w "step" "acc_out" (j * nfaChunkSize σ logRows + (nfaChunkSize σ logRows - 1)) =
      Fp61.ofNat (packWordChunk logRows (nfaWord σ logRows w) j) := by
  let K := nfaChunkSize σ logRows
  have hKpos : 1 ≤ K := nfaChunkSize_pos σ logRows
  have hMK : nfaNumLimbs σ logRows * K = 1 <<< logRows := nfaNumLimbs_mul_chunkSize σ logRows
  have hGate : accStepGate σ ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
    rw [polyGates_eq]; simp
  have hAcc : ∀ o < K,
      w "step" "acc_out" (j * K + o) =
        Fp61.ofNat ((List.range (o + 1)).foldl
          (fun acc t => acc * (σ + 1) + nfaPaddedSym (nfaWord σ logRows w) (j * K + t)) 0) := by
    intro o
    induction o with
    | zero =>
      intro ho
      have hr : j * K < 1 <<< logRows := by
        have h1 : (j + 1) * K ≤ nfaNumLimbs σ logRows * K := Nat.mul_le_mul_right K hj
        rw [Nat.add_mul, Nat.one_mul, hMK] at h1
        omega
      have h0 := gate_rows rfl (h.1 _ hGate) (j * K) hr
      have hcs : evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaStepTable σ n logRows) (j * K) "is_cstart" = Fp61.ofNat 1 := by
        rw [env_cstart, List.getElem?_map, List.getElem?_range hr]
        simp [K, Nat.mul_mod_left]
      have hSym := sat_eval_symExpr h hT hσ hr
      change CommRingOps.sub (evalEmitColAt pub w _ (j * K) "acc_out")
        (CommRingOps.add
          (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ (j * K) "is_cstart"))
            (CommRingOps.mul (CommRingOps.mul (Fp61.ofNat (σ + 1))
              (CommRingOps.mul (evalEmitColAt pub w _ (j * K) "acc_in") CommRingOps.one)) CommRingOps.one))
          (CommRingOps.add (evalEmitExpr _ (symExpr σ)) CommRingOps.zero)) = _ at h0
      rw [env_acc_out, hcs, hSym, fp_sub_self, fp0_mul, LawfulCommRing.add_zero, fp0_add] at h0
      have heq := LawfulCommRing.eq_of_sub_eq_zero h0
      simpa using heq
    | succ o ih =>
      intro ho
      have hr : j * K + (o + 1) < 1 <<< logRows := by
        have h1 : (j + 1) * K ≤ nfaNumLimbs σ logRows * K := Nat.mul_le_mul_right K hj
        rw [Nat.add_mul, Nat.one_mul, hMK] at h1
        omega
      have h0 := gate_rows rfl (h.1 _ hGate) (j * K + (o + 1)) hr
      have hModNe : (j * K + (o + 1)) % K ≠ 0 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ho]
        omega
      have hcs : evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaStepTable σ n logRows) (j * K + (o + 1)) "is_cstart" = Fp61.ofNat 0 := by
        rw [env_cstart, List.getElem?_map, List.getElem?_range hr]
        simp only [Option.map_some, Option.getD_some, beq_iff_eq]
        rw [ite_eq_right hModNe]
      have hSym := sat_eval_symExpr h hT hσ hr
      have hChain := (sat_chain_all h hT (r := j * K + o) (by omega)).2.2
      have hPrev := ih (by omega)
      change CommRingOps.sub (evalEmitColAt pub w _ (j * K + (o + 1)) "acc_out")
        (CommRingOps.add
          (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (evalEmitColAt pub w _ (j * K + (o + 1)) "is_cstart"))
            (CommRingOps.mul (CommRingOps.mul (Fp61.ofNat (σ + 1))
              (CommRingOps.mul (evalEmitColAt pub w _ (j * K + (o + 1)) "acc_in") CommRingOps.one)) CommRingOps.one))
          (CommRingOps.add (evalEmitExpr _ (symExpr σ)) CommRingOps.zero)) = _ at h0
      rw [env_acc_out, env_acc_in, hcs, hSym, fp_sub_0, fp1_mul,
        LawfulCommRing.mul_one, LawfulCommRing.mul_one, LawfulCommRing.add_zero] at h0
      have heq := LawfulCommRing.eq_of_sub_eq_zero h0
      rw [show j * K + (o + 1) = j * K + o + 1 by omega] at heq ⊢
      rw [hChain, hPrev, ofNat_mul, ← Fp61.ofNat_add_ring, Nat.mul_comm (σ + 1)] at heq
      rw [heq]
      congr 1
      conv => rhs; rw [List.range_succ, List.foldl_append]
      simp [Nat.add_assoc]
  have hFinal := hAcc (K - 1) (by omega)
  have hK1 : K - 1 + 1 = K := by omega
  rw [hK1] at hFinal
  exact hFinal

/-! ### `word_limbs` bus, `pad_in` gates, `perm_chain`, and `commit` gates -/

private theorem collect_wordLimbsPush :
    linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w wordLimbsPush =
      some (((List.range (1 <<< logRows)).filter fun r =>
          r % nfaChunkSize σ logRows == nfaChunkSize σ logRows - 1).map fun r =>
        [Fp61.ofNat ((r / nfaChunkSize σ logRows) / 8),
         Fp61.ofNat ((r / nfaChunkSize σ logRows) % 8),
         w "step" "acc_out" r]) := by
  unfold linmemTermCollect wordLimbsPush
  rw [find_step]; dsimp only
  have hAll : ((List.range (1 <<< (nfaStepTable σ n logRows).logRows)).all fun r =>
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) r) (.col "is_cend") == Fp61.ofNat 0 ||
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) r) (.col "is_cend") == Fp61.ofNat 1) = true := by
    rw [List.all_eq_true]
    intro r hr
    have hr' : r < 1 <<< logRows := List.mem_range.mp hr
    dsimp only [evalEmitExpr]
    rw [env_cend, List.getElem?_map, List.getElem?_range hr']
    simp only [Option.map_some, Option.getD_some]
    split <;> decide
  rw [ite_eq_left hAll]
  congr 1
  have hFilt : ((List.range (1 <<< (nfaStepTable σ n logRows).logRows)).filter fun r =>
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaStepTable σ n logRows) r) (.col "is_cend") == Fp61.ofNat 1) =
      ((List.range (1 <<< logRows)).filter fun r =>
        r % nfaChunkSize σ logRows == nfaChunkSize σ logRows - 1) := by
    apply List.filter_congr
    intro r hr
    have hr' : r < 1 <<< logRows := List.mem_range.mp hr
    dsimp only [evalEmitExpr]
    rw [env_cend, List.getElem?_map, List.getElem?_range hr']
    simp only [Option.map_some, Option.getD_some]
    cases (r % nfaChunkSize σ logRows == nfaChunkSize σ logRows - 1) <;> decide
  rw [hFilt]
  apply List.map_congr_left
  intro r hr
  have hr' := List.mem_range.mp (List.mem_filter.mp hr).1
  simp only [evalEmitTuple, List.map, evalEmitExpr, env_blk, env_lane, env_acc_out,
    List.getElem?_map, List.getElem?_range hr', Option.map_some, Option.getD_some]

private theorem collect_wordLimbsPop {lane : Nat} (hl : lane < 8) :
    linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w (wordLimbsPop lane) =
      some (((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun b =>
          decide (8 * b + lane < nfaNumLimbs σ logRows)).map fun b =>
        [Fp61.ofNat b, Fp61.ofNat lane, w "perm" (inputName lane) b]) := by
  unfold linmemTermCollect wordLimbsPop
  rw [find_perm]; dsimp only
  have hAll : ((List.range (1 <<< (nfaPermTable σ logRows).logRows)).all fun b =>
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaPermTable σ logRows) b) (.col s!"pop_in_{lane}") == Fp61.ofNat 0 ||
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaPermTable σ logRows) b) (.col s!"pop_in_{lane}") == Fp61.ofNat 1) = true := by
    rw [List.all_eq_true]
    intro b hb
    have hb' : b < 1 <<< nfaPermLogRows σ logRows := List.mem_range.mp hb
    dsimp only [evalEmitExpr]
    rw [perm_env_pop_in pub w b hl, List.getElem?_map, List.getElem?_range hb']
    simp only [Option.map_some, Option.getD_some]
    split <;> decide
  rw [ite_eq_left hAll]
  congr 1
  have hFilt : ((List.range (1 <<< (nfaPermTable σ logRows).logRows)).filter fun b =>
      evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaPermTable σ logRows) b) (.col s!"pop_in_{lane}") == Fp61.ofNat 1) =
      ((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun b =>
        decide (8 * b + lane < nfaNumLimbs σ logRows)) := by
    apply List.filter_congr
    intro b hb
    have hb' : b < 1 <<< nfaPermLogRows σ logRows := List.mem_range.mp hb
    dsimp only [evalEmitExpr]
    rw [perm_env_pop_in pub w b hl, List.getElem?_map, List.getElem?_range hb']
    simp only [Option.map_some, Option.getD_some]
    by_cases hlt : 8 * b + lane < nfaNumLimbs σ logRows <;> simp [hlt] <;> decide
  rw [hFilt]
  apply List.map_congr_left
  intro b _
  simp only [evalEmitTuple, List.map, evalEmitExpr, perm_env_idx]
  have hIn := perm_env_in (d := compileNfaAbsenceDescriptor A logRows) (σ := σ) (logRows := logRows)
    pub w b (by omega : lane < 12)
  simpa [inputName] using hIn

private theorem collect_pop_lanes :
    ∀ (ls : List Nat), (∀ l ∈ ls, l < 8) →
      collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "pop" (ls.map wordLimbsPop) =
        some (ls.flatMap fun lane =>
          ((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun b =>
            decide (8 * b + lane < nfaNumLimbs σ logRows)).map fun b =>
            [Fp61.ofNat b, Fp61.ofNat lane, w "perm" (inputName lane) b])
  | [], _ => rfl
  | l :: ls, hl => by
    have ih := collect_pop_lanes ls (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have h1 := collect_wordLimbsPop (A := A) (logRows := logRows) (pub := pub) (w := w)
      (hl l List.mem_cons_self)
    simpa [wordLimbsPop, List.map_cons, List.flatMap_cons] using collect_cons "pop" (wordLimbsPop l) _ h1 ih

private theorem collect_push_lanes :
    ∀ (ls : List Nat), (∀ l ∈ ls, l < 8) →
      collectLinMemOp (compileNfaAbsenceDescriptor A logRows) pub w "push" (ls.map wordLimbsPop) =
        some []
  | [], _ => rfl
  | l :: ls, hl => by
    have ih := collect_push_lanes ls (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have h1 := collect_wordLimbsPop (A := A) (logRows := logRows) (pub := pub) (w := w)
      (hl l List.mem_cons_self)
    simpa [wordLimbsPop, List.map_cons] using collect_cons "push" (wordLimbsPop l) _ h1 ih

/-- Every data lane `in_{lane}` on an active `"perm"` block `b < nfaNumBlocks` holds
    `(packWordLimbs logRows (nfaWord σ logRows w)).getD (8 * b + lane) 0`. -/
theorem sat_perm_data_lanes (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) (hσ : σ + 1 < p61)
    {b lane : Nat} (hb : b < nfaNumBlocks σ logRows) (hl : lane < 8) :
    (w "perm" (inputName lane) b).val =
      (packWordLimbs logRows (nfaWord σ logRows w)).getD (8 * b + lane) 0 := by
  have hbP : b < 1 <<< nfaPermLogRows σ logRows :=
    Nat.lt_of_lt_of_le hb (nfaNumBlocks_le_P σ logRows)
  by_cases hlt : 8 * b + lane < nfaNumLimbs σ logRows
  · have hBus := h.2.2.1 wordLimbsBus (by rw [buses_eq]; simp)
    obtain ⟨pushes, pops, hPushEq, hPopEq, hCnt, _⟩ := linmemBusSat_sound_counts hBus
    have hP : pushes = ((List.range (1 <<< logRows)).filter fun r =>
          r % nfaChunkSize σ logRows == nfaChunkSize σ logRows - 1).map fun r =>
        [Fp61.ofNat ((r / nfaChunkSize σ logRows) / 8),
         Fp61.ofNat ((r / nfaChunkSize σ logRows) % 8),
         w "step" "acc_out" r] := by
      have hAll := collect_cons "push" wordLimbsPush _ (collect_wordLimbsPush (A := A) (logRows := logRows) (pub := pub) (w := w))
        (collect_push_lanes (A := A) (logRows := logRows) (pub := pub) (w := w) (List.range 8) (fun x hx => List.mem_range.mp hx))
      change collectLinMemOp _ _ _ "push" wordLimbsBus.terms = _ at hAll
      rw [hPushEq] at hAll
      have := Option.some.inj hAll
      simpa [wordLimbsPush] using this
    have hQ : pops = (List.range 8).flatMap fun l =>
        ((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun b' =>
          decide (8 * b' + l < nfaNumLimbs σ logRows)).map fun b' =>
          [Fp61.ofNat b', Fp61.ofNat l, w "perm" (inputName l) b'] := by
      have hAll := collect_cons "pop" wordLimbsPush _ (collect_wordLimbsPush (A := A) (logRows := logRows) (pub := pub) (w := w))
        (collect_pop_lanes (A := A) (logRows := logRows) (pub := pub) (w := w) (List.range 8) (fun x hx => List.mem_range.mp hx))
      change collectLinMemOp _ _ _ "pop" wordLimbsBus.terms = _ at hAll
      rw [hPopEq] at hAll
      have := Option.some.inj hAll
      simpa [wordLimbsPush] using this
    let tup := [Fp61.ofNat b, Fp61.ofNat lane, w "perm" (inputName lane) b]
    have hInPop : tup ∈ pops := by
      rw [hQ]
      refine List.mem_flatMap.mpr ⟨lane, List.mem_range.mpr hl, ?_⟩
      exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hbP, decide_eq_true hlt⟩, rfl⟩
    have hPos : 0 < pushes.count tup := by rw [hCnt]; exact List.count_pos_iff.mpr hInPop
    have hInPush : tup ∈ pushes := List.count_pos_iff.mp hPos
    rw [hP] at hInPush
    obtain ⟨r, hr, hEq⟩ := List.mem_map.mp hInPush
    obtain ⟨hrT, hrMod⟩ := List.mem_filter.mp hr
    have hrLt : r < 1 <<< logRows := List.mem_range.mp hrT
    have hrEnd : r % nfaChunkSize σ logRows = nfaChunkSize σ logRows - 1 := eq_of_beq hrMod
    simp only [tup, List.cons.injEq, and_true] at hEq
    have hBlkLt1 : (r / nfaChunkSize σ logRows) / 8 < p61 := by
      have h1 := Nat.div_le_self (r / nfaChunkSize σ logRows) 8
      have h2 := Nat.div_le_self r (nfaChunkSize σ logRows)
      omega
    have hBlkLt2 : b < p61 := by
      have := nfaNumLimbs_le_T σ logRows
      omega
    have hBlkEq : (r / nfaChunkSize σ logRows) / 8 = b := ofNat_inj hBlkLt1 hBlkLt2 hEq.1
    have hLaneLt : lane < p61 := Nat.lt_trans hl (by decide)
    have hLaneEq : (r / nfaChunkSize σ logRows) % 8 = lane :=
      ofNat_inj (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)) hLaneLt hEq.2.1
    have hJ : r / nfaChunkSize σ logRows = 8 * b + lane := by
      have := Nat.div_add_mod (r / nfaChunkSize σ logRows) 8
      omega
    have hR : r = (8 * b + lane) * nfaChunkSize σ logRows + (nfaChunkSize σ logRows - 1) := by
      have hdm := Nat.div_add_mod r (nfaChunkSize σ logRows)
      rw [Nat.mul_comm, hJ, hrEnd] at hdm
      exact hdm.symm
    have hAcc := pack_word_sound h hT hσ hlt
    rw [← hR] at hAcc
    have hValEq : w "perm" (inputName lane) b =
        Fp61.ofNat (packWordChunk logRows (nfaWord σ logRows w) (8 * b + lane)) :=
      hEq.2.2.symm.trans hAcc
    rw [hValEq, List.getD_eq_getElem?_getD, packWordLimbs, List.getElem?_map,
      List.getElem?_range hlt, Option.map_some, Option.getD_some]
    exact Nat.mod_eq_of_lt (packWordChunk_lt hσ logRows _ _)
  · let gPad : EmitPolyGate :=
      { name := s!"pad_in_{lane}", table := "perm",
        expr := .mul [.col s!"pad_in_{lane}", .col s!"in_{lane}"] }
    have hmem : gPad ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
      rw [polyGates_eq]
      simp only [List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨lane, List.mem_range.mpr hl, rfl⟩))
    have h0 := perm_gate_rows (g := gPad) rfl (h.1 _ hmem) b hbP
    change CommRingOps.mul (evalEmitColAt pub w _ b s!"pad_in_{lane}")
      (CommRingOps.mul (evalEmitColAt pub w _ b s!"in_{lane}") CommRingOps.one) = _ at h0
    rw [LawfulCommRing.mul_one, perm_env_pad_in pub w b hl, List.getElem?_map,
      List.getElem?_range hbP] at h0
    have hIn := perm_env_in (d := compileNfaAbsenceDescriptor A logRows) (σ := σ) (logRows := logRows)
      pub w b (by omega : lane < 12)
    have hPad1 : (if b < nfaNumBlocks σ logRows ∧ !(8 * b + lane < nfaNumLimbs σ logRows) then 1 else 0) = 1 := by
      simp [hb, hlt]
    simp only [Option.map_some, Option.getD_some, hPad1] at h0
    rw [show s!"in_{lane}" = inputName lane from rfl, hIn, fp1_mul] at h0
    have hz : (w "perm" (inputName lane) b).val = 0 := congrArg Fp61.val h0
    rw [hz, List.getD_eq_getElem?_getD, packWordLimbs, List.getElem?_map,
      List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt hlt)]
    rfl

/-- Every active `"perm"` row `b` computes `poseidon2Compress` of its 12 rate inputs. -/
theorem sat_perm_row_sound (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    {b : Nat} (hb : b < 1 <<< nfaPermLogRows σ logRows) :
    (outputExprs.map fun e => (evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows)
        pub w (nfaPermTable σ logRows) b) e).val) =
      poseidon2Compress ((List.range 12).map fun i => (w "perm" (inputName i) b).val) := by
  have hSbox : ∀ nx ∈ sboxSchedule,
      CommRingOps.sub (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
        (nfaPermTable σ logRows) b nx.1)
        (ringPow (evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaPermTable σ logRows) b) nx.2.toExpr) 3) = Fp61.ofNat 0 := by
    intro nx hnx
    let gSbox : EmitPolyGate :=
      { name := s!"sbox_{nx.1}", table := "perm",
        expr := .sub (.col nx.1) (.pow nx.2.toExpr 3) }
    have hmem : gSbox ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
      rw [polyGates_eq]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨nx, hnx, rfl⟩)))
    exact perm_gate_rows (g := gSbox) rfl (h.1 _ hmem) b hb
  have hP := poseidon2_perm_sound (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
    (nfaPermTable σ logRows) b) hSbox
  rw [hP]
  congr 1

/-- When `1 < nfaNumBlocks`, `"perm_chain"` chains `outputExprs` of row `b` to `in_8..in_11` of row `b + 1`. -/
theorem sat_perm_chain (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) {b : Nat} (hb : b + 1 < nfaNumBlocks σ logRows) :
    ((List.range 4).map fun k => (w "perm" (inputName (8 + k)) (b + 1)).val) =
      outputExprs.map fun e => (evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows)
        pub w (nfaPermTable σ logRows) b) e).val := by
  have hBgt : 1 < nfaNumBlocks σ logRows := by omega
  have hBus := h.2.2.1 permChainBus (by rw [buses_eq, ite_eq_left hBgt]; simp)
  obtain ⟨pushes, pops, hPushEq, hPopEq, hCnt, _⟩ := linmemBusSat_sound_counts hBus
  have hColPush : linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w permChainPush =
      some (((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun r =>
          decide (r + 1 < nfaNumBlocks σ logRows)).map fun r =>
        Fp61.ofNat (r + 1) :: outputExprs.map (evalEmitExpr (evalEmitColAt
          (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaPermTable σ logRows) r))) := by
    unfold linmemTermCollect permChainPush
    rw [find_perm]; dsimp only
    have hAll : ((List.range (1 <<< (nfaPermTable σ logRows).logRows)).all fun r =>
        evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaPermTable σ logRows) r) (.col "is_chain_src") == Fp61.ofNat 0 ||
        evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaPermTable σ logRows) r) (.col "is_chain_src") == Fp61.ofNat 1) = true := by
      rw [List.all_eq_true]
      intro r hr
      have hr' : r < 1 <<< nfaPermLogRows σ logRows := List.mem_range.mp hr
      dsimp only [evalEmitExpr]
      rw [perm_env_chain_src, List.getElem?_map, List.getElem?_range hr']
      simp only [Option.map_some, Option.getD_some]
      split <;> decide
    rw [ite_eq_left hAll]
    congr 1
    have hFilt : ((List.range (1 <<< (nfaPermTable σ logRows).logRows)).filter fun r =>
        evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaPermTable σ logRows) r) (.col "is_chain_src") == Fp61.ofNat 1) =
        ((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun r =>
          decide (r + 1 < nfaNumBlocks σ logRows)) := by
      apply List.filter_congr
      intro r hr
      have hr' : r < 1 <<< nfaPermLogRows σ logRows := List.mem_range.mp hr
      dsimp only [evalEmitExpr]
      rw [perm_env_chain_src, List.getElem?_map, List.getElem?_range hr']
      simp only [Option.map_some, Option.getD_some]
      by_cases hlt : r + 1 < nfaNumBlocks σ logRows <;> simp [hlt] <;> decide
    rw [hFilt]
    apply List.map_congr_left
    intro r _
    simp only [evalEmitTuple, List.map_cons]
    congr 1
    show CommRingOps.add (evalEmitColAt pub w (nfaPermTable σ logRows) r "idx")
      (CommRingOps.add (Fp61.ofNat 1) CommRingOps.zero) = _
    rw [perm_env_idx, LawfulCommRing.add_zero, ← Fp61.ofNat_add_ring]
  have hColPop : linmemTermCollect (compileNfaAbsenceDescriptor A logRows) pub w permChainPop =
      some (((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun r =>
          decide (1 ≤ r ∧ r < nfaNumBlocks σ logRows)).map fun r =>
        Fp61.ofNat r :: (List.range 4).map fun k => w "perm" (inputName (8 + k)) r) := by
    unfold linmemTermCollect permChainPop
    rw [find_perm]; dsimp only
    have hAll : ((List.range (1 <<< (nfaPermTable σ logRows).logRows)).all fun r =>
        evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaPermTable σ logRows) r) (.col "is_chain_dst") == Fp61.ofNat 0 ||
        evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaPermTable σ logRows) r) (.col "is_chain_dst") == Fp61.ofNat 1) = true := by
      rw [List.all_eq_true]
      intro r hr
      have hr' : r < 1 <<< nfaPermLogRows σ logRows := List.mem_range.mp hr
      dsimp only [evalEmitExpr]
      rw [perm_env_chain_dst, List.getElem?_map, List.getElem?_range hr']
      simp only [Option.map_some, Option.getD_some]
      split <;> decide
    rw [ite_eq_left hAll]
    congr 1
    have hFilt : ((List.range (1 <<< (nfaPermTable σ logRows).logRows)).filter fun r =>
        evalEmitExpr (evalEmitColAt (d := compileNfaAbsenceDescriptor A logRows) pub w
          (nfaPermTable σ logRows) r) (.col "is_chain_dst") == Fp61.ofNat 1) =
        ((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun r =>
          decide (1 ≤ r ∧ r < nfaNumBlocks σ logRows)) := by
      apply List.filter_congr
      intro r hr
      have hr' : r < 1 <<< nfaPermLogRows σ logRows := List.mem_range.mp hr
      dsimp only [evalEmitExpr]
      rw [perm_env_chain_dst, List.getElem?_map, List.getElem?_range hr']
      simp only [Option.map_some, Option.getD_some]
      by_cases hlt : 1 ≤ r ∧ r < nfaNumBlocks σ logRows <;> simp [hlt] <;> decide
    rw [hFilt]
    apply List.map_congr_left
    intro r _
    simp only [evalEmitTuple, List.map_cons, List.map_map, evalEmitExpr, perm_env_idx]
    congr 1
  have hP : pushes = ((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun r =>
        decide (r + 1 < nfaNumBlocks σ logRows)).map fun r =>
      Fp61.ofNat (r + 1) :: outputExprs.map (evalEmitExpr (evalEmitColAt
        (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaPermTable σ logRows) r)) := by
    have h2 := collect_cons "push" permChainPop [] hColPop rfl
    have h1 := collect_cons "push" permChainPush [permChainPop] hColPush h2
    change collectLinMemOp _ _ _ "push" permChainBus.terms = _ at h1
    rw [hPushEq] at h1
    have := Option.some.inj h1
    simpa [permChainPush, permChainPop] using this
  have hQ : pops = ((List.range (1 <<< nfaPermLogRows σ logRows)).filter fun r =>
        decide (1 ≤ r ∧ r < nfaNumBlocks σ logRows)).map fun r =>
      Fp61.ofNat r :: (List.range 4).map fun k => w "perm" (inputName (8 + k)) r := by
    have h2 := collect_cons "pop" permChainPop [] hColPop rfl
    have h1 := collect_cons "pop" permChainPush [permChainPop] hColPush h2
    change collectLinMemOp _ _ _ "pop" permChainBus.terms = _ at h1
    rw [hPopEq] at h1
    have := Option.some.inj h1
    simpa [permChainPush, permChainPop] using this
  let tup := Fp61.ofNat (b + 1) :: (List.range 4).map fun k => w "perm" (inputName (8 + k)) (b + 1)
  have hb1P : b + 1 < 1 <<< nfaPermLogRows σ logRows :=
    Nat.lt_of_lt_of_le hb (nfaNumBlocks_le_P σ logRows)
  have hInPop : tup ∈ pops := by
    rw [hQ]
    exact List.mem_map.mpr ⟨b + 1, List.mem_filter.mpr
      ⟨List.mem_range.mpr hb1P, decide_eq_true ⟨by omega, hb⟩⟩, rfl⟩
  have hInPush : tup ∈ pushes := List.count_pos_iff.mp (by rw [hCnt]; exact List.count_pos_iff.mpr hInPop)
  rw [hP] at hInPush
  obtain ⟨r, hr, hEq⟩ := List.mem_map.mp hInPush
  have hrB : r + 1 < nfaNumBlocks σ logRows := of_decide_eq_true (List.mem_filter.mp hr).2
  obtain ⟨hHead, hTail⟩ := List.cons.inj hEq
  have hBLt : nfaNumBlocks σ logRows ≤ 1 <<< logRows := by
    unfold nfaNumBlocks
    have := nfaNumLimbs_le_T σ logRows
    have := nfaNumLimbs_pos σ logRows
    omega
  have hrEq : r = b := by
    have := ofNat_inj (by omega) (by omega) hHead
    omega
  subst hrEq
  have hMap := congrArg (List.map Fp61.val) hTail.symm
  simpa [List.map_map, Function.comp_def] using hMap

/-- **Full commitment binding**: `Sat` implies `nfaWordCommit` of `nfaWord` and `nfaSalt` equals
    the public commitment `nfaPubCommit`. -/
theorem sat_commit_eq (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w)
    (hT : 1 <<< logRows < p61) (hσ : σ + 1 < p61) :
    nfaWordCommit logRows (nfaWord σ logRows w) (nfaSalt w) = nfaPubCommit σ logRows pub := by
  let limbs := packWordLimbs logRows (nfaWord σ logRows w)
  let B := nfaNumBlocks σ logRows
  let initChain := (List.range 4).map fun k => (nfaSalt w).getD k 0 % p61
  let stepFn := fun (chain : List Nat) (b : Nat) =>
    let data := (List.range 8).map fun lane => limbs.getD (8 * b + lane) 0
    poseidon2Compress (data ++ chain)
  have hInit : initChain = (List.range 4).map fun k => (w "perm" (inputName (8 + k)) 0).val := by
    apply List.map_congr_left
    intro k hk
    have hk4 := List.mem_range.mp hk
    simp only [nfaSalt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk4,
      Option.map_some, Option.getD_some]
    exact Nat.mod_eq_of_lt (w "perm" (inputName (8 + k)) 0).isLt
  have hRowOut : ∀ b < B,
      (List.range (b + 1)).foldl stepFn initChain =
        outputExprs.map fun e => (evalEmitExpr (evalEmitColAt
          (d := compileNfaAbsenceDescriptor A logRows) pub w (nfaPermTable σ logRows) b) e).val := by
    intro b
    induction b with
    | zero =>
      intro hb
      have hbP : 0 < 1 <<< nfaPermLogRows σ logRows :=
        Nat.lt_of_lt_of_le hb (nfaNumBlocks_le_P σ logRows)
      rw [List.range_succ, List.foldl_append]
      simp only [List.range_zero, List.foldl_nil, List.foldl_cons, stepFn]
      rw [sat_perm_row_sound h hbP]
      congr 1
      apply List.ext_getElem?
      intro i
      by_cases hi12 : i < 12
      · rw [List.getElem?_map, List.getElem?_range hi12, Option.map_some]
        by_cases hi8 : i < 8
        · rw [List.getElem?_append_left (by simp [hi8]), List.getElem?_map, List.getElem?_range hi8,
            Option.map_some, Option.some.injEq]
          exact (sat_perm_data_lanes h hT hσ hb hi8).symm
        · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
            hInit, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.some.injEq]
          have : 8 + (i - 8) = i := by omega
          rw [this]
      · rw [List.getElem?_eq_none (by simp [initChain]; omega),
          List.getElem?_eq_none (by simp; omega)]
    | succ b ih =>
      intro hb
      have hbP : b + 1 < 1 <<< nfaPermLogRows σ logRows :=
        Nat.lt_of_lt_of_le hb (nfaNumBlocks_le_P σ logRows)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih (by omega), ← sat_perm_chain h hT hb, sat_perm_row_sound h hbP]
      simp only [stepFn]
      congr 1
      apply List.ext_getElem?
      intro i
      by_cases hi12 : i < 12
      · rw [List.getElem?_map, List.getElem?_range hi12, Option.map_some]
        by_cases hi8 : i < 8
        · rw [List.getElem?_append_left (by simp [hi8]), List.getElem?_map, List.getElem?_range hi8,
            Option.map_some, Option.some.injEq]
          exact (sat_perm_data_lanes h hT hσ hb hi8).symm
        · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
            List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.some.injEq]
          have : 8 + (i - 8) = i := by omega
          rw [this]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hBpos : 1 ≤ B := nfaNumBlocks_pos σ logRows
  have hB1 : B - 1 + 1 = B := by omega
  have hLast := hRowOut (B - 1) (by omega)
  rw [hB1] at hLast
  change (List.range B).foldl stepFn initChain = nfaPubCommit σ logRows pub
  rw [hLast]
  have hOutLen : outputExprs.length = 4 := by decide
  apply List.ext_getElem?
  intro k
  by_cases hk4 : k < 4
  · have hBP : B - 1 < 1 <<< nfaPermLogRows σ logRows :=
      Nat.lt_of_lt_of_le (by omega) (nfaNumBlocks_le_P σ logRows)
    let gCom : EmitPolyGate :=
      { name := s!"commit_{k}", table := "perm",
        expr := .mul [.col "is_last_blk",
          .sub (outputExprs.getD k (.const 0)) (.col s!"h{k}")] }
    have hmem : gCom ∈ (compileNfaAbsenceDescriptor A logRows).polyGates := by
      rw [polyGates_eq]
      simp only [List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨k, List.mem_range.mpr hk4, rfl⟩)
    have h0 := perm_gate_rows (g := gCom) rfl (h.1 _ hmem) (B - 1) hBP
    change CommRingOps.mul (evalEmitColAt pub w _ (B - 1) "is_last_blk")
      (CommRingOps.mul (CommRingOps.sub (evalEmitExpr _ (outputExprs.getD k (.const 0)))
        (evalEmitColAt pub w _ (B - 1) s!"h{k}")) CommRingOps.one) = _ at h0
    rw [LawfulCommRing.mul_one, perm_env_last_blk, List.getElem?_map, List.getElem?_range hBP,
      perm_env_h pub w (B - 1) hk4] at h0
    simp only [B, Option.map_some, Option.getD_some, beq_self_eq_true, ↓reduceIte] at h0
    rw [fp1_mul] at h0
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    have hGetD : outputExprs.getD k (.const 0) = outputExprs[k]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hGetD] at heq
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
      nfaPubCommit, List.getElem?_map, List.getElem?_range hk4, Option.map_some, Option.some.injEq]
    exact congrArg Fp61.val heq
  · rw [List.getElem?_eq_none (by simp [hOutLen]; omega),
      List.getElem?_eq_none (by simp [nfaPubCommit]; omega)]

end DecodingAndCommit

/-- **Bound soundness of `compileNfaAbsenceDescriptor`**: every satisfying assignment `(pub, w)`
    certifies BOTH that `nfaWord σ logRows w` commits (with `nfaSalt w`) to the public commitment
    `nfaPubCommit σ logRows pub`, AND that `nfaWord σ logRows w ∉ L(A)`. -/
theorem compileNfaAbsenceDescriptor_sound {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat)
    (hRows : logRows ≤ 60) (hσ : σ + 1 < p61) (hSize : (σ + 1) * n < p61)
    (pub w : TableAssignment) (h : Sat (compileNfaAbsenceDescriptor A logRows) pub w) :
    nfaWordCommit logRows (nfaWord σ logRows w) (nfaSalt w) = nfaPubCommit σ logRows pub ∧
    ¬ A.Lang (nfaWord σ logRows w) := by
  refine ⟨sat_commit_eq h (T_lt_p61 hRows) hσ, ?_⟩
  intro hL
  have hn1 : 1 ≤ n := by
    obtain ⟨q, _⟩ := hL
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hn : n < p61 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n (Nat.succ_pos σ)) hSize
  refine trace_absent A (1 <<< logRows) (one_le_T logRows) (nfaLetterAt σ w) (curBit w) (nxtBit w)
    ?_ ?_ ?_ ?_ ?_ hL
  · intro r hr hl q hc
    have hpadBit : selBit w r σ = 1 := (sat_letter_spec h hσ hr).1.mp hl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (sat_nxt_bit h hr q.isLt) with h0 | h1
    · have := sat_close h hSize hr q h0 (Nat.le_refl σ) hpadBit (mem_preds_pad A q)
      omega
    · exact h1
  · intro r hr x hl q r' hc he
    have hsel : selBit w r x.val = 1 := ((sat_letter_spec h hσ hr).2 x).mp hl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (sat_nxt_bit h hr r'.isLt) with h0 | h1
    · have := sat_close h hSize hr r' h0 (Nat.le_of_lt x.isLt) hsel (mem_preds_edge A r' q x he)
      omega
    · exact h1
  · intro r hr q
    exact sat_chain h (T_lt_p61 hRows) hr q.isLt
  · intro q hq
    exact sat_init h hn q hq
  · intro q hq
    rw [sat_final h hn q hq]
    decide

/-! ### Emitted NFA instances -/

set_option maxRecDepth 200000 in
theorem nfaKthFromEnd_shape :
    nfaKthFromEndDescriptor.polyGates.length = 236 ∧
    (nfaKthFromEndDescriptor.tables.map fun t => t.columns.length) = [57, 6, 186] ∧
    nfaKthFromEndDescriptor.linmemBuses.length = 2 := by decide

set_option maxRecDepth 200000 in
theorem nfaAkia_shape :
    nfaAkiaDescriptor.polyGates.length = 200 ∧
    (nfaAkiaDescriptor.tables.map fun t => t.columns.length) = [34, 6, 186] ∧
    nfaAkiaDescriptor.linmemBuses.length = 2 := by decide

theorem nfaKthFromEnd_sound (pub w : TableAssignment) (h : Sat nfaKthFromEndDescriptor pub w) :
    nfaWordCommit 6 (nfaWord 2 6 w) (nfaSalt w) = nfaPubCommit 2 6 pub ∧
    ¬ (kthFromEndNfa 20).Lang (nfaWord 2 6 w) :=
  compileNfaAbsenceDescriptor_sound _ 6 (by decide) (by decide) (by decide) pub w h

theorem nfaAkia_sound (pub w : TableAssignment) (h : Sat nfaAkiaDescriptor pub w) :
    nfaWordCommit 7 (nfaWord 5 7 w) (nfaSalt w) = nfaPubCommit 5 7 pub ∧
    ¬ akiaNfa.Lang (nfaWord 5 7 w) :=
  compileNfaAbsenceDescriptor_sound _ 7 (by decide) (by decide) (by decide) pub w h

/-! ### Falsifiers for bound `nfa_absence` -/

/-- The leak word `"AKIA0000"` in `akiaNfa`'s 5-class alphabet (`0='A', 1='K', 2='I', 3=[A-Z0-9]`). -/
def akiaLeakWord : List (Fin 5) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩,
   ⟨3, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩]

def akiaTestSalt : List Nat := [11, 22, 33, 44]

/-- Public assignment committing to `akiaLeakWord` under `akiaTestSalt`. -/
def akiaLeakPub : TableAssignment := fun tbl col r =>
  if tbl == "perm" && r == 0 then
    if col == "h0" then Fp61.ofNat ((nfaWordCommit 7 akiaLeakWord akiaTestSalt).getD 0 0)
    else if col == "h1" then Fp61.ofNat ((nfaWordCommit 7 akiaLeakWord akiaTestSalt).getD 1 0)
    else if col == "h2" then Fp61.ofNat ((nfaWordCommit 7 akiaLeakWord akiaTestSalt).getD 2 0)
    else if col == "h3" then Fp61.ofNat ((nfaWordCommit 7 akiaLeakWord akiaTestSalt).getD 3 0)
    else Fp61.ofNat 0
  else Fp61.ofNat 0

set_option maxRecDepth 200000 in
theorem akia_empty_ne_leak_commit :
    nfaWordCommit 7 ([] : List (Fin 5)) akiaTestSalt ≠
    nfaWordCommit 7 akiaLeakWord akiaTestSalt := by decide

set_option maxRecDepth 200000 in
/-- **Binding falsifier**:
    (1) `akiaLeakWord` IS accepted by `akiaNfa`;
    (2) NO witness committing to `[]` (with `akiaTestSalt`) can satisfy `nfaAkiaDescriptor` against
        `akiaLeakPub` (eliminating the empty-word forgery!);
    (3) NO witness committing to `akiaLeakWord` can satisfy `nfaAkiaDescriptor` against ANY public
        commitment or salt! -/
theorem falsifier_nfa_commit_rejects_empty_forgery :
    akiaNfa.Lang akiaLeakWord ∧
    (∀ w, nfaWord 5 7 w = [] → nfaSalt w = akiaTestSalt →
      ¬ Sat nfaAkiaDescriptor akiaLeakPub w) ∧
    (∀ pub w, nfaWord 5 7 w = akiaLeakWord →
      ¬ Sat nfaAkiaDescriptor pub w) := by
  have hAccept : akiaNfa.Lang akiaLeakWord :=
    checkNfaPath_sound (path := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
      ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩]) (by decide)
  refine ⟨hAccept, ?_, ?_⟩
  · intro w hw hsalt hSat
    have hBind := (nfaAkia_sound akiaLeakPub w hSat).1
    rw [hw, hsalt] at hBind
    have hPub : nfaPubCommit 5 7 akiaLeakPub = nfaWordCommit 7 akiaLeakWord akiaTestSalt := by
      have hLen : (nfaWordCommit 7 akiaLeakWord akiaTestSalt).length = 4 := by decide
      have hLt : ∀ i < 4, (nfaWordCommit 7 akiaLeakWord akiaTestSalt).getD i 0 < p61 := by decide
      unfold nfaPubCommit akiaLeakPub
      change [(Fp61.ofNat ((nfaWordCommit 7 akiaLeakWord akiaTestSalt).getD 0 0)).val,
        (Fp61.ofNat ((nfaWordCommit 7 akiaLeakWord akiaTestSalt).getD 1 0)).val,
        (Fp61.ofNat ((nfaWordCommit 7 akiaLeakWord akiaTestSalt).getD 2 0)).val,
        (Fp61.ofNat ((nfaWordCommit 7 akiaLeakWord akiaTestSalt).getD 3 0)).val] = _
      simp only [Fp61.ofNat, Nat.mod_eq_of_lt (hLt 0 (by decide)), Nat.mod_eq_of_lt (hLt 1 (by decide)),
        Nat.mod_eq_of_lt (hLt 2 (by decide)), Nat.mod_eq_of_lt (hLt 3 (by decide))]
      cases hC : nfaWordCommit 7 akiaLeakWord akiaTestSalt with
      | nil => rw [hC] at hLen; cases hLen
      | cons a l1 =>
        cases l1 with
        | nil => rw [hC] at hLen; cases hLen
        | cons b l2 =>
          cases l2 with
          | nil => rw [hC] at hLen; cases hLen
          | cons c l3 =>
            cases l3 with
            | nil => rw [hC] at hLen; cases hLen
            | cons d l4 =>
              cases l4 with
              | nil => rfl
              | cons _ _ => rw [hC] at hLen; cases hLen
    rw [hPub] at hBind
    exact akia_empty_ne_leak_commit hBind
  · intro pub w hw hSat
    have hAbs := (nfaAkia_sound pub w hSat).2
    rw [hw] at hAbs
    exact hAbs hAccept

/-- One state, one letter, everything initial, accepting and connected: `L = Σ*`. -/
def allNfa : Nfa (Fin 1) 1 := ⟨fun _ => true, fun _ => true, fun _ _ _ => true⟩

/-- `compileNfaAbsenceDescriptor` with every `close_*` gate dropped. -/
def noCloseDescriptor {σ n : Nat} (A : Nfa (Fin σ) n) (logRows : Nat) : CanonicalDescriptor :=
  { compileNfaAbsenceDescriptor A logRows with
    polyGates := (compileNfaAbsenceDescriptor A logRows).polyGates.filter
      fun g => !g.name.startsWith "close_" }

private def permRow0Witness : List (String × Nat) :=
  sboxWitness [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def permRow1Witness : List (String × Nat) :=
  sboxWitness [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def permRow0Out : List Nat := outputOfWitness permRow0Witness

/-- Forged witness for `allNfa 0` reading letter `0` with `cur = {0}`, `nxt = ∅`, and honest
    `Poseidon2` commitment to `[0]`. -/
def forgedWitness : TableAssignment := fun tbl col r =>
  if tbl == "step" && r == 0 then
    if col == "s0" || col == "c0" || col == "acc_out" then Fp61.ofNat 1 else Fp61.ofNat 0
  else if tbl == "bnd" then
    if r == 0 && col == "limb0" then Fp61.ofNat 1
    else if r == 1 && col == "bnd_acc" then Fp61.ofNat 1
    else Fp61.ofNat 0
  else if tbl == "perm" then
    if r == 0 then
      if col == "h0" then Fp61.ofNat (permRow0Out.getD 0 0)
      else if col == "h1" then Fp61.ofNat (permRow0Out.getD 1 0)
      else if col == "h2" then Fp61.ofNat (permRow0Out.getD 2 0)
      else if col == "h3" then Fp61.ofNat (permRow0Out.getD 3 0)
      else Fp61.ofNat ((permRow0Witness.find? (·.1 == col)).map Prod.snd |>.getD 0)
    else
      Fp61.ofNat ((permRow1Witness.find? (·.1 == col)).map Prod.snd |>.getD 0)
  else Fp61.ofNat 0

theorem forgedWitness_noClose_reject_real :
    allNfa.Lang (nfaWord 1 0 forgedWitness) ∧
    ¬ Sat (compileNfaAbsenceDescriptor allNfa 0) forgedWitness forgedWitness := by
  have hw : nfaWord 1 0 forgedWitness = [⟨0, by decide⟩] := by decide
  have hLang : allNfa.Lang (nfaWord 1 0 forgedWitness) := by
    rw [hw]; exact ⟨0, rfl, .step (r := 0) rfl (.done rfl)⟩
  refine ⟨hLang, fun hSat => (compileNfaAbsenceDescriptor_sound allNfa 0 (by decide) (by decide)
    (by decide) forgedWitness forgedWitness hSat).2 hLang⟩

/-! ## Part 4: Packed-word Büchi progress-measure liveness (`compileBuchiProgressDescriptor_sound`) -/

section BuchiSound

abbrev buchiD (logV logE logR : Nat) : CanonicalDescriptor :=
  compileBuchiProgressDescriptor logV logE logR

def buchiNodeTable (logV : Nat) : EmitTable :=
  { name := "node", logRows := logV
    columns := [.preprocessedIndex "v", .pubCol "acc", .pubCol "owner",
      .committed "win", .committed "rank", .committed "nxt", .committed "nxt_rank",
      .committed "even_win", .committed "even_dec",
      .committed "m_start", .committed "m_nxt", .committed "m_esrc", .committed "m_edst"] }

def buchiEdgeTable (logE : Nat) : EmitTable :=
  { name := "edge", logRows := logE
    columns := [.pubCol "src", .pubCol "dst",
      .committed "s_win", .committed "s_acc", .committed "s_owner", .committed "s_rank",
      .committed "d_win", .committed "d_rank", .committed "odd_act", .committed "odd_dec",
      .committed "m_eve"] }

def buchiStartTable : EmitTable :=
  { name := "start", logRows := 1
    columns := [.preprocessedValues "on" [1, 0], .pubCol "v0", .committed "r0"] }

def buchiRngTable (logR : Nat) : EmitTable :=
  { name := "rng", logRows := logR
    columns := [.preprocessedIndex "val",
      .committed "m_rank", .committed "m_edec", .committed "m_odec"] }

/-- The public 2-player Büchi / max-parity (`d = 3`: accepting `2`, non-accepting `1`) game
    carried on the public columns of `compileBuchiProgressDescriptor`. -/
def buchiGame (logV logE : Nat) (pub : TableAssignment) : ParityGame (Fin (1 <<< logV)) 3 where
  owner v := if (pub "node" "owner" v.val).val == 0 then .even else .odd
  prio v := if (pub "node" "acc" v.val).val == 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
  succ v :=
    (List.range (1 <<< logE)).filterMap fun e =>
      if (pub "edge" "src" e).val == v.val then
        if h : (pub "edge" "dst" e).val < 1 <<< logV then some ⟨(pub "edge" "dst" e).val, h⟩
        else none
      else none

/-- **Büchi liveness certificate**: `even` has a memoryless winning strategy `σ` and closed winning
    region `W` containing `v0` such that every consistent play from `v0` visits an accepting state
    within every window of `R` steps (`□◇_{< R} F`, hence `□◇ F`), has no odd limsup, and every
    consistent cycle through `W` has even maximum priority. -/
def BuchiLive {V : Type} (G : ParityGame V 3) (v0 : V) (R : Nat) : Prop :=
  ∃ (σ : V → V) (W : V → Prop),
    W v0 ∧
    (∀ v, W v → G.owner v = .even → σ v ∈ G.succ v) ∧
    (∀ v u, W v → Step G σ v u → W u) ∧
    (∀ π : Nat → V, π 0 = v0 → (∀ k, Step G σ (π k) (π (k + 1))) →
      (∀ N, ∃ k, N ≤ k ∧ k < N + R ∧ (G.prio (π k)).val = 2) ∧
      (∀ p, p % 2 = 1 →
        ¬ ((∀ N, ∃ k, N ≤ k ∧ (G.prio (π k)).val = p) ∧
            ∃ N, ∀ k, N ≤ k → (G.prio (π k)).val ≤ p))) ∧
    (∀ (c : List V) (hpos : 0 < c.length), W c[0] →
      (∀ (i : Nat) (hi : i < c.length),
        Step G σ c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ hpos))) →
      maxPrio G c % 2 = 0)

private theorem buchi_node_gate {logV logE logR : Nat} {pub w : TableAssignment}
    (hSat : Sat (buchiD logV logE logR) pub w) {g : EmitPolyGate}
    (hg : g ∈ (buchiD logV logE logR).polyGates) (ht : g.table = "node")
    {v : Nat} (hv : v < 1 <<< logV) :
    evalEmitExpr (evalEmitColAt (d := buchiD logV logE logR) pub w (buchiNodeTable logV) v) g.expr =
      Fp61.ofNat 0 := by
  have h := hSat.1 g hg
  unfold polyGateSat at h
  rw [ht] at h
  exact eq_of_beq (List.all_eq_true.mp h v (List.mem_range.mpr hv))

private theorem buchi_edge_gate {logV logE logR : Nat} {pub w : TableAssignment}
    (hSat : Sat (buchiD logV logE logR) pub w) {g : EmitPolyGate}
    (hg : g ∈ (buchiD logV logE logR).polyGates) (ht : g.table = "edge")
    {e : Nat} (he : e < 1 <<< logE) :
    evalEmitExpr (evalEmitColAt (d := buchiD logV logE logR) pub w (buchiEdgeTable logE) e) g.expr =
      Fp61.ofNat 0 := by
  have h := hSat.1 g hg
  unfold polyGateSat at h
  rw [ht] at h
  exact eq_of_beq (List.all_eq_true.mp h e (List.mem_range.mpr he))

private theorem occ_all_one {V : Type} (G : ParityGame V 3) (π : Nat → V) (N : Nat) :
    ∀ L, (∀ k, N ≤ k → k < N + L → (G.prio (π k)).val = 1) → occ G π 1 N L = L
  | 0, _ => rfl
  | L + 1, h => by
    show occ G π 1 N L + (if (G.prio (π (N + L))).val = 1 then 1 else 0) = L + 1
    rw [occ_all_one G π N L (fun k h1 h2 => h k h1 (by omega)),
      ite_eq_left (h (N + L) (by omega) (by omega))]

/-- **Soundness of `compileBuchiProgressDescriptor`**: every satisfying assignment `(pub, w)`
    certifies `BuchiLive (buchiGame logV logE pub) v0 (1 <<< logR)`, proved directly through
    `ParityProgress.prog_iff_word` and `ParityProgress.progressMeasure_winning`. -/
theorem compileBuchiProgressDescriptor_sound (logV logE logR : Nat)
    (hV : 1 <<< logV < p61) (hE : 1 <<< logE < p61) (hR : 2 * (1 <<< logR) < p61)
    (pub w : TableAssignment)
    (hSat : Sat (compileBuchiProgressDescriptor logV logE logR) pub w) :
    ∃ hv0 : (pub "start" "v0" 0).val < 1 <<< logV,
      BuchiLive (buchiGame logV logE pub) ⟨(pub "start" "v0" 0).val, hv0⟩ (1 <<< logR) := by
  let V := 1 <<< logV
  let E := 1 <<< logE
  let R := 1 <<< logR
  let G := buchiGame logV logE pub
  have hRpos : 1 ≤ R := one_le_T logR
  -- 1. Booleanity & product gates on `"node"`
  have hBoolWin : ∀ v < V, (w "node" "win" v).val ≤ 1 := fun v hv =>
    val_le_one_of_bool (buchi_node_gate hSat (g := mkBoolGate "bool_win" "node" "win")
      (by simp [buchiD, compileBuchiProgressDescriptor]) rfl hv)
  have hBoolAcc : ∀ v < V, (pub "node" "acc" v).val ≤ 1 := fun v hv =>
    val_le_one_of_bool (buchi_node_gate hSat (g := mkBoolGate "bool_acc" "node" "acc")
      (by simp [buchiD, compileBuchiProgressDescriptor]) rfl hv)
  have hBoolOwn : ∀ v < V, (pub "node" "owner" v).val ≤ 1 := fun v hv =>
    val_le_one_of_bool (buchi_node_gate hSat (g := mkBoolGate "bool_owner" "node" "owner")
      (by simp [buchiD, compileBuchiProgressDescriptor]) rfl hv)
  have hEvenWin : ∀ v < V, (w "node" "win" v).val = 1 → (pub "node" "owner" v).val = 0 →
      w "node" "even_win" v = Fp61.ofNat 1 := by
    intro v hv hwin hown
    let gEW : EmitPolyGate := EmitPolyGate.mk "def_even_win" "node"
      (.sub (.col "even_win") (.mul [.col "win", .sub (.const 1) (.col "owner")]))
    have h0 := buchi_node_gate hSat (g := gEW)
      (by simp [gEW, buchiD, compileBuchiProgressDescriptor]) rfl hv
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    change w "node" "even_win" v = CommRingOps.mul (w "node" "win" v)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "node" "owner" v)) CommRingOps.one) at heq
    rw [heq, LawfulCommRing.mul_one, ← ofNat_val (w "node" "win" v), hwin,
      ← ofNat_val (pub "node" "owner" v), hown]
    decide
  have hEvenDec : ∀ v < V, (w "node" "win" v).val = 1 → (pub "node" "owner" v).val = 0 →
      (pub "node" "acc" v).val = 0 → w "node" "even_dec" v = Fp61.ofNat 1 := by
    intro v hv hwin hown hacc
    let gED : EmitPolyGate := EmitPolyGate.mk "def_even_dec" "node"
      (.sub (.col "even_dec") (.mul [.col "even_win", .sub (.const 1) (.col "acc")]))
    have h0 := buchi_node_gate hSat (g := gED)
      (by simp [gED, buchiD, compileBuchiProgressDescriptor]) rfl hv
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    change w "node" "even_dec" v = CommRingOps.mul (w "node" "even_win" v)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "node" "acc" v)) CommRingOps.one) at heq
    rw [heq, LawfulCommRing.mul_one, hEvenWin v hv hwin hown,
      ← ofNat_val (pub "node" "acc" v), hacc]
    decide
  -- 2. Product & closure gates on `"edge"`
  have hOddAct : ∀ e < E, (w "edge" "s_win" e).val = 1 → (w "edge" "s_owner" e).val = 1 →
      w "edge" "odd_act" e = Fp61.ofNat 1 := by
    intro e he hsw hso
    let gOA : EmitPolyGate := EmitPolyGate.mk "def_odd_act" "edge"
      (.sub (.col "odd_act") (.mul [.col "s_win", .col "s_owner"]))
    have h0 := buchi_edge_gate hSat (g := gOA)
      (by simp [gOA, buchiD, compileBuchiProgressDescriptor]) rfl he
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    change w "edge" "odd_act" e = CommRingOps.mul (w "edge" "s_win" e)
      (CommRingOps.mul (w "edge" "s_owner" e) CommRingOps.one) at heq
    rw [heq, LawfulCommRing.mul_one, ← ofNat_val (w "edge" "s_win" e), hsw,
      ← ofNat_val (w "edge" "s_owner" e), hso]
    decide
  have hOddDec : ∀ e < E, (w "edge" "s_win" e).val = 1 → (w "edge" "s_owner" e).val = 1 →
      (w "edge" "s_acc" e).val = 0 → w "edge" "odd_dec" e = Fp61.ofNat 1 := by
    intro e he hsw hso hsa
    let gOD : EmitPolyGate := EmitPolyGate.mk "def_odd_dec" "edge"
      (.sub (.col "odd_dec") (.mul [.col "odd_act", .sub (.const 1) (.col "s_acc")]))
    have h0 := buchi_edge_gate hSat (g := gOD)
      (by simp [gOD, buchiD, compileBuchiProgressDescriptor]) rfl he
    have heq := LawfulCommRing.eq_of_sub_eq_zero h0
    change w "edge" "odd_dec" e = CommRingOps.mul (w "edge" "odd_act" e)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (w "edge" "s_acc" e)) CommRingOps.one) at heq
    rw [heq, LawfulCommRing.mul_one, hOddAct e he hsw hso,
      ← ofNat_val (w "edge" "s_acc" e), hsa]
    decide
  have hOddClosed : ∀ e < E, (w "edge" "s_win" e).val = 1 → (w "edge" "s_owner" e).val = 1 →
      (w "edge" "d_win" e).val = 1 := by
    intro e he hsw hso
    let gOC : EmitPolyGate := EmitPolyGate.mk "odd_closed" "edge"
      (.mul [.col "odd_act", .sub (.const 1) (.col "d_win")])
    have h0 := buchi_edge_gate hSat (g := gOC)
      (by simp [gOC, buchiD, compileBuchiProgressDescriptor]) rfl he
    change CommRingOps.mul (w "edge" "odd_act" e)
      (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (w "edge" "d_win" e)) CommRingOps.one) = _ at h0
    rw [LawfulCommRing.mul_one, hOddAct e he hsw hso, fp1_mul] at h0
    exact congrArg Fp61.val (LawfulCommRing.eq_of_sub_eq_zero h0).symm
  -- 3. LogUp pulls
  have hStart : ∃ hv0 : (pub "start" "v0" 0).val < V, (w "node" "win" (pub "start" "v0" 0).val).val = 1 := by
    let pStart : EmitLogUpPull := EmitLogUpPull.mk "pull_start" "start" "node" (.col "on") "m_start"
      [.col "v0", .const 1, .col "r0"] [.col "v", .col "win", .col "rank"] []
    have hP := hSat.2.1 pStart (by simp [pStart, compileBuchiProgressDescriptor])
    obtain ⟨j, hj, hTup, _⟩ := logupPullSat_sound_row (src := buchiStartTable)
      (tgt := buchiNodeTable logV) rfl rfl (by decide) hP 0 (by decide) rfl
    simp only [pStart, evalEmitTuple, List.map, List.cons.injEq] at hTup
    have hJv : j = (pub "start" "v0" 0).val := by
      have h1 : Fp61.ofNat j = pub "start" "v0" 0 := hTup.1
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj hV)] using h2
    subst hJv
    exact ⟨hj, congrArg Fp61.val hTup.2.1⟩
  have hRankLt : ∀ v < V, (w "node" "rank" v).val < R := by
    intro v hv
    let pRng : EmitLogUpPull := EmitLogUpPull.mk "pull_rank_rng" "node" "rng" (.const 1) "m_rank"
      [.col "rank"] [.col "val"] []
    have hP := hSat.2.1 pRng (by simp [pRng, compileBuchiProgressDescriptor])
    obtain ⟨j, hj, hTup, _⟩ := logupPullSat_sound_row (src := buchiNodeTable logV)
      (tgt := buchiRngTable logR) rfl rfl hV hP v hv rfl
    have hjR : j < R := hj
    have h1 : Fp61.ofNat j = w "node" "rank" v := (List.cons.inj hTup).1
    have h2 := congrArg Fp61.val h1
    have hRLt : R < p61 := by omega
    rw [show (Fp61.ofNat j).val = j from Nat.mod_eq_of_lt (Nat.lt_trans hjR hRLt)] at h2
    omega
  have hEdgeSrc : ∀ e < E,
      (pub "edge" "src" e).val < V ∧
      w "edge" "s_win" e = w "node" "win" (pub "edge" "src" e).val ∧
      w "edge" "s_acc" e = pub "node" "acc" (pub "edge" "src" e).val ∧
      w "edge" "s_owner" e = pub "node" "owner" (pub "edge" "src" e).val ∧
      w "edge" "s_rank" e = w "node" "rank" (pub "edge" "src" e).val := by
    intro e he
    let pESrc : EmitLogUpPull := EmitLogUpPull.mk "pull_edge_src" "edge" "node" (.const 1) "m_esrc"
      [.col "src", .col "s_win", .col "s_acc", .col "s_owner", .col "s_rank"]
      [.col "v", .col "win", .col "acc", .col "owner", .col "rank"] []
    have hP := hSat.2.1 pESrc (by simp [pESrc, compileBuchiProgressDescriptor])
    obtain ⟨j, hj, hTup, _⟩ := logupPullSat_sound_row (src := buchiEdgeTable logE)
      (tgt := buchiNodeTable logV) rfl rfl hE hP e he rfl
    simp only [pESrc, evalEmitTuple, List.map, List.cons.injEq] at hTup
    have hJv : j = (pub "edge" "src" e).val := by
      have h1 : Fp61.ofNat j = pub "edge" "src" e := hTup.1
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj hV)] using h2
    subst hJv
    exact ⟨hj, hTup.2.1.symm, hTup.2.2.1.symm, hTup.2.2.2.1.symm, hTup.2.2.2.2.1.symm⟩
  have hEdgeDst : ∀ e < E,
      (pub "edge" "dst" e).val < V ∧
      w "edge" "d_win" e = w "node" "win" (pub "edge" "dst" e).val ∧
      w "edge" "d_rank" e = w "node" "rank" (pub "edge" "dst" e).val := by
    intro e he
    let pEDst : EmitLogUpPull := EmitLogUpPull.mk "pull_edge_dst" "edge" "node" (.const 1) "m_edst"
      [.col "dst", .col "d_win", .col "d_rank"]
      [.col "v", .col "win", .col "rank"] []
    have hP := hSat.2.1 pEDst (by simp [pEDst, compileBuchiProgressDescriptor])
    obtain ⟨j, hj, hTup, _⟩ := logupPullSat_sound_row (src := buchiEdgeTable logE)
      (tgt := buchiNodeTable logV) rfl rfl hE hP e he rfl
    simp only [pEDst, evalEmitTuple, List.map, List.cons.injEq] at hTup
    have hJv : j = (pub "edge" "dst" e).val := by
      have h1 : Fp61.ofNat j = pub "edge" "dst" e := hTup.1
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj hV)] using h2
    subst hJv
    exact ⟨hj, hTup.2.1.symm, hTup.2.2.1.symm⟩
  have hEveStep : ∀ (v : Nat) (hv : v < V), (w "node" "win" v).val = 1 → (pub "node" "owner" v).val = 0 →
      ∃ u : Fin V, u ∈ G.succ ⟨v, hv⟩ ∧
        (w "node" "win" u.val).val = 1 ∧
        w "node" "nxt_rank" v = w "node" "rank" u.val := by
    intro v hv hwin hown
    have hEW := hEvenWin v hv hwin hown
    let pEveEdge : EmitLogUpPull := EmitLogUpPull.mk "pull_eve_edge" "node" "edge" (.col "even_win") "m_eve"
      [.col "v", .col "nxt"] [.col "src", .col "dst"] []
    have hP1 := hSat.2.1 pEveEdge (by simp [pEveEdge, compileBuchiProgressDescriptor])
    obtain ⟨e, he, hTup1, _⟩ := logupPullSat_sound_row (src := buchiNodeTable logV)
      (tgt := buchiEdgeTable logE) rfl rfl hV hP1 v hv hEW
    let pEveNxt : EmitLogUpPull := EmitLogUpPull.mk "pull_eve_nxt" "node" "node" (.col "even_win") "m_nxt"
      [.col "nxt", .const 1, .col "nxt_rank"] [.col "v", .col "win", .col "rank"] []
    have hP2 := hSat.2.1 pEveNxt (by simp [pEveNxt, compileBuchiProgressDescriptor])
    obtain ⟨u, hu, hTup2, _⟩ := logupPullSat_sound_row (src := buchiNodeTable logV)
      (tgt := buchiNodeTable logV) rfl rfl hV hP2 v hv hEW
    simp only [pEveEdge, pEveNxt, evalEmitTuple, List.map, List.cons.injEq] at hTup1 hTup2
    have hSrcEq : (pub "edge" "src" e).val = v := by
      have h1 : pub "edge" "src" e = Fp61.ofNat v := hTup1.1
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv hV)] using h2
    have hDstEq : (pub "edge" "dst" e).val = u := by
      have h1 : pub "edge" "dst" e = Fp61.ofNat u := hTup1.2.1.trans hTup2.1.symm
      have h2 := congrArg Fp61.val h1
      simpa [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hu hV)] using h2
    have hUwin : (w "node" "win" u).val = 1 := congrArg Fp61.val hTup2.2.1
    have huV : u < 1 <<< logV := hu
    refine ⟨⟨u, huV⟩, ?_, hUwin, hTup2.2.2.1.symm⟩
    refine List.mem_filterMap.mpr ⟨e, List.mem_range.mpr he, ?_⟩
    simp only [hSrcEq, beq_self_eq_true, ↓reduceIte, hDstEq, huV, ↓reduceDIte]
  -- 4. BeforeBounds: strict rank decrease on non-accepting winning vertices
  have hEveDec : ∀ v < V, (w "node" "win" v).val = 1 → (pub "node" "owner" v).val = 0 →
      (pub "node" "acc" v).val = 0 →
      (w "node" "nxt_rank" v).val < (w "node" "rank" v).val := by
    intro v hv hwin hown hacc
    let bbED : EmitBeforeBound := EmitBeforeBound.mk "bb_even_dec" "node" (.col "even_dec")
      (.col "nxt_rank") (.col "rank") "rng" "val" "m_edec"
    have hBB := hSat.2.2.2 bbED (by simp [bbED, compileBuchiProgressDescriptor])
    obtain ⟨gap, hgap, hEq⟩ := beforeBoundSat_sound_row (src := buchiNodeTable logV)
      (rng := buchiRngTable logR) rfl rfl (fun _ _ => rfl) hV hBB v hv (hEvenDec v hv hwin hown hacc)
    have hgapR : gap < R := hgap
    let pEveNxt : EmitLogUpPull := EmitLogUpPull.mk "pull_eve_nxt" "node" "node" (.col "even_win") "m_nxt"
      [.col "nxt", .const 1, .col "nxt_rank"] [.col "v", .col "win", .col "rank"] []
    have hP2 := hSat.2.1 pEveNxt (by simp [pEveNxt, compileBuchiProgressDescriptor])
    obtain ⟨u, hu, hTup2, _⟩ := logupPullSat_sound_row (src := buchiNodeTable logV)
      (tgt := buchiNodeTable logV) rfl rfl hV hP2 v hv (hEvenWin v hv hwin hown)
    simp only [pEveNxt, evalEmitTuple, List.map, List.cons.injEq] at hTup2
    have hNxtLt : (w "node" "nxt_rank" v).val < R := by
      have : w "node" "nxt_rank" v = w "node" "rank" u := hTup2.2.2.1.symm
      rw [this]; exact hRankLt u hu
    have hCurLt : (w "node" "rank" v).val < R := hRankLt v hv
    change CommRingOps.sub (CommRingOps.sub (w "node" "rank" v) (w "node" "nxt_rank" v))
      (Fp61.ofNat 1) = Fp61.ofNat gap at hEq
    rw [← ofNat_val (w "node" "rank" v), ← ofNat_val (w "node" "nxt_rank" v)] at hEq
    exact nat_lt_of_fp61_gap (Nat.le_of_lt hNxtLt) (Nat.le_of_lt hCurLt) hgapR (by omega) hEq
  have hOddEdgeDec : ∀ e < E, (w "edge" "s_win" e).val = 1 → (w "edge" "s_owner" e).val = 1 →
      (w "edge" "s_acc" e).val = 0 →
      (w "edge" "d_rank" e).val < (w "edge" "s_rank" e).val := by
    intro e he hsw hso hsa
    let bbOD : EmitBeforeBound := EmitBeforeBound.mk "bb_odd_dec" "edge" (.col "odd_dec")
      (.col "d_rank") (.col "s_rank") "rng" "val" "m_odec"
    have hBB := hSat.2.2.2 bbOD (by simp [bbOD, compileBuchiProgressDescriptor])
    obtain ⟨gap, hgap, hEq⟩ := beforeBoundSat_sound_row (src := buchiEdgeTable logE)
      (rng := buchiRngTable logR) rfl rfl (fun _ _ => rfl) hE hBB e he (hOddDec e he hsw hso hsa)
    have hgapR : gap < R := hgap
    obtain ⟨hsLt, _, _, _, hsRank⟩ := hEdgeSrc e he
    obtain ⟨hdLt, _, hdRank⟩ := hEdgeDst e he
    have hSLt : (w "edge" "s_rank" e).val < R := by rw [hsRank]; exact hRankLt _ hsLt
    have hDLt : (w "edge" "d_rank" e).val < R := by rw [hdRank]; exact hRankLt _ hdLt
    change CommRingOps.sub (CommRingOps.sub (w "edge" "s_rank" e) (w "edge" "d_rank" e))
      (Fp61.ofNat 1) = Fp61.ofNat gap at hEq
    rw [← ofNat_val (w "edge" "s_rank" e), ← ofNat_val (w "edge" "d_rank" e)] at hEq
    exact nat_lt_of_fp61_gap (Nat.le_of_lt hDLt) (Nat.le_of_lt hSLt) hgapR (by omega) hEq
  -- 5. Restrict G to the winning region `WinV` and apply `ParityProgress.prog_iff_word` + `progressMeasure_winning`
  let WinV := { v : Fin V // (w "node" "win" v.val).val = 1 }
  have hOddSuccWin : ∀ (v : WinV), G.owner v.val = .odd → ∀ u ∈ G.succ v.val,
      (w "node" "win" u.val).val = 1 ∧
      ((G.prio v.val).val = 1 → (w "node" "rank" u.val).val < (w "node" "rank" v.val.val).val) := by
    intro v hown u hu
    obtain ⟨e, heR, heSpec⟩ := List.mem_filterMap.mp hu
    have he := List.mem_range.mp heR
    by_cases hsrc : (pub "edge" "src" e).val == v.val.val
    · simp only [hsrc, ↓reduceIte] at heSpec
      have hsrcEq : (pub "edge" "src" e).val = v.val.val := eq_of_beq hsrc
      split at heSpec
      · rename_i hdstLt
        have huEq : u.val = (pub "edge" "dst" e).val := (congrArg Fin.val (Option.some.inj heSpec)).symm
        obtain ⟨_, hsWin, hsAcc, hsOwn, hsRank⟩ := hEdgeSrc e he
        obtain ⟨_, hdWin, hdRank⟩ := hEdgeDst e he
        have hOwnNe : (pub "node" "owner" v.val.val).val ≠ 0 := by
          intro h0
          have : G.owner v.val = .even := by simp [G, buchiGame, h0]
          rw [hown] at this; cases this
        have hOwn1 : (pub "node" "owner" v.val.val).val = 1 := by
          have := hBoolOwn v.val.val v.val.isLt; omega
        have hsw1 : (w "edge" "s_win" e).val = 1 := by rw [hsWin, hsrcEq]; exact v.property
        have hso1 : (w "edge" "s_owner" e).val = 1 := by rw [hsOwn, hsrcEq]; exact hOwn1
        refine ⟨?_, ?_⟩
        · rw [huEq, ← hdWin]; exact hOddClosed e he hsw1 hso1
        · intro hPrio1
          have hAccNe : (pub "node" "acc" v.val.val).val ≠ 1 := by
            intro h1
            have : (G.prio v.val).val = 2 := by simp [G, buchiGame, h1]
            omega
          have hAcc0 : (pub "node" "acc" v.val.val).val = 0 := by
            have := hBoolAcc v.val.val v.val.isLt; omega
          have hsa0 : (w "edge" "s_acc" e).val = 0 := by rw [hsAcc, hsrcEq]; exact hAcc0
          have hDec := hOddEdgeDec e he hsw1 hso1 hsa0
          rwa [hdRank, hsRank, hsrcEq, ← huEq] at hDec
      · cases heSpec
    · simp only [hsrc, Bool.false_eq_true, ↓reduceIte] at heSpec; cases heSpec
  let Gwin : ParityGame WinV 3 := {
    owner := fun v => G.owner v.val
    prio := fun v => G.prio v.val
    succ := fun v =>
      (G.succ v.val).filterMap fun u =>
        if hu : (w "node" "win" u.val).val = 1 then some ⟨u, hu⟩ else none
  }
  let ρ : WinV → ProgressVal (3 / 2) (fun _ => R - 1) := fun v =>
    some ⟨fun _ => (w "node" "rank" v.val.val).val, fun _ _ => by
      have := hRankLt v.val.val v.val.isLt; omega⟩
  have hProgOfLt : ∀ (a b : Tuple (3 / 2) (fun _ => R - 1)) (p : Nat) (hp : p ≤ 3),
      (p = 1 → b.val 0 < a.val 0) → (p = 1 ∨ p = 2) → Prog p (some a) (some b) := by
    intro a b p hp hlt h12
    have hW : (R - 1 + 1) ^ ((3 + 1) / 2) < 2 ^ (2 * logR + 1) := by
      have hRR : R - 1 + 1 = R := by omega
      rw [hRR]
      show (1 <<< logR) ^ 2 < 2 ^ (2 * logR + 1)
      rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_mul, Nat.mul_comm logR 2, Nat.pow_succ]
      have : 0 < 2 ^ (2 * logR) := Nat.pos_of_ne_zero (Nat.ne_of_gt Nat.one_le_two_pow)
      omega
    have hPIW := (prog_iff_word (d := 3) (m := R - 1) (W := 2 * logR + 1) (n := fun _ => R - 1)
      (fun _ _ => Nat.le_refl _) hW a b p hp).2.2
    rw [hPIW]
    have hWa : word (R - 1 + 1) 3 a.val = a.val 0 := by simp [word, packR]
    have hWb : word (R - 1 + 1) 3 b.val = b.val 0 := by simp [word, packR]
    rcases h12 with rfl | rfl
    · simp only [Nat.one_mod, ↓reduceIte, hWa, hWb]
      rw [show (1 : Nat) / 2 = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.div_one]
      exact hlt rfl
    · simp only [Nat.mod_self, Nat.zero_ne_one, ↓reduceIte, hWa, hWb]
      have haLt : a.val 0 < R - 1 + 1 := by have := a.bound 0 (by decide); omega
      have hbLt : b.val 0 < R - 1 + 1 := by have := b.bound 0 (by decide); omega
      have hPow1 : (R - 1 + 1) ^ (2 / 2) = R - 1 + 1 := Nat.pow_one _
      rw [hPow1, Nat.div_eq_of_lt hbLt, Nat.div_eq_of_lt haLt]
      exact Nat.le_refl 0
  have hPrio12 : ∀ v : Fin V, (G.prio v).val = 1 ∨ (G.prio v).val = 2 := by
    intro v; dsimp only [G, buchiGame]; split <;> simp
  have hValid : Valid Gwin ρ := by
    constructor
    · intro v hown
      have hOwn0 : (pub "node" "owner" v.val.val).val = 0 := by
        unfold Gwin G buchiGame at hown
        apply Decidable.byContradiction
        intro hne
        have hbf : ((pub "node" "owner" v.val.val).val == 0) = false := beq_eq_false_iff_ne.mpr hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hown
        cases hown
      obtain ⟨u, huSucc, huWin, huRank⟩ := hEveStep v.val.val v.val.isLt v.property hOwn0
      refine ⟨⟨u, huWin⟩, List.mem_filterMap.mpr ⟨u, huSucc, by simp [huWin]⟩, ?_⟩
      refine hProgOfLt _ _ (G.prio v.val).val (by have := (G.prio v.val).isLt; omega) ?_ (hPrio12 v.val)
      intro hPrio1
      have hAcc0 : (pub "node" "acc" v.val.val).val = 0 := by
        have hne : (pub "node" "acc" v.val.val).val ≠ 1 := by
          intro h1
          have : (G.prio v.val).val = 2 := by simp [G, buchiGame, h1]
          omega
        have := hBoolAcc v.val.val v.val.isLt; omega
      have hDec := hEveDec v.val.val v.val.isLt v.property hOwn0 hAcc0
      rwa [huRank] at hDec
    · intro v hown u hu
      obtain ⟨u', hu'Succ, hu'Spec⟩ := List.mem_filterMap.mp hu
      split at hu'Spec
      · rename_i hu'Win
        have huEq : u = ⟨u', hu'Win⟩ := (Option.some.inj hu'Spec).symm
        subst huEq
        obtain ⟨_, hDec⟩ := hOddSuccWin v hown u' hu'Succ
        exact hProgOfLt _ _ (G.prio v.val).val (by have := (G.prio v.val).isLt; omega)
          hDec (hPrio12 v.val)
      · cases hu'Spec
  obtain ⟨σwin, hLegalW, _, hNoOddW, hOccW, hCycW⟩ := progressMeasure_winning Gwin ρ hValid
  let σ : Fin V → Fin V := fun v =>
    if hv : (w "node" "win" v.val).val = 1 then (σwin ⟨v, hv⟩).val else v
  let W : Fin V → Prop := fun v => (w "node" "win" v.val).val = 1
  have hStepLift : ∀ (a b : Fin V) (ha : W a), Step G σ a b →
      ∃ hb : W b, Step Gwin σwin ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hSt
    cases ho : G.owner a with
    | even =>
      have hbEq : b = (σwin ⟨a, ha⟩).val := by
        have h1 := hSt.1 ho
        dsimp only [σ] at h1
        rw [dite_eq_left ha] at h1
        exact h1
      have hb : W b := by rw [hbEq]; exact (σwin ⟨a, ha⟩).property
      refine ⟨hb, ⟨fun _ => Subtype.ext hbEq,
        fun hodd => (by rw [show Gwin.owner ⟨a, ha⟩ = G.owner a from rfl, ho] at hodd; cases hodd)⟩⟩
    | odd =>
      have huSucc : b ∈ G.succ a := hSt.2 ho
      have hb : W b := (hOddSuccWin ⟨a, ha⟩ ho b huSucc).1
      refine ⟨hb, ⟨fun hev => (by rw [show Gwin.owner ⟨a, ha⟩ = G.owner a from rfl, ho] at hev; cases hev),
        fun _ => List.mem_filterMap.mpr ⟨b, huSucc, by rw [dite_eq_left hb]⟩⟩⟩
  obtain ⟨hv0, hv0Win⟩ := hStart
  refine ⟨hv0, σ, W, hv0Win, ?_, ?_, ?_, ?_⟩
  · intro v hv hown
    have hLeg := hLegalW ⟨v, hv⟩ hown (fun hn => by cases hn)
    obtain ⟨u, huSucc, huSpec⟩ := List.mem_filterMap.mp hLeg
    split at huSpec
    · have hEqU : (σwin ⟨v, hv⟩).val = u := congrArg Subtype.val (Option.some.inj huSpec).symm
      dsimp only [σ]
      rw [dite_eq_left hv, hEqU]
      exact huSucc
    · cases huSpec
  · intro v u hv hSt
    exact (hStepLift v u hv hSt).1
  · intro π hπ0 hSteps
    have hWinPlay : ∀ k, W (π k) := by
      intro k
      induction k with
      | zero => rw [hπ0]; exact hv0Win
      | succ k ih => exact (hStepLift (π k) (π (k + 1)) ih (hSteps k)).1
    let πw : Nat → WinV := fun k => ⟨π k, hWinPlay k⟩
    have hStepsW : ∀ k, Step Gwin σwin (πw k) (πw (k + 1)) := fun k =>
      (hStepLift (π k) (π (k + 1)) (hWinPlay k) (hSteps k)).2
    refine ⟨?_, ?_⟩
    · intro N
      match hf : (List.range R).find? (fun d => decide ((G.prio (π (N + d))).val = 2)) with
      | some d =>
        have hd : d < R := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hp2 : (G.prio (π (N + d))).val = 2 :=
          of_decide_eq_true (List.find?_some (p := fun d => decide ((G.prio (π (N + d))).val = 2)) hf)
        exact ⟨N + d, by omega, by omega, hp2⟩
      | none =>
        exfalso
        have hAll1 : ∀ k, N ≤ k → k < N + R → (Gwin.prio (πw k)).val = 1 := by
          intro k h1 h2
          rcases hPrio12 (π k) with hp1 | hp2
          · exact hp1
          · have hNone := List.find?_eq_none.mp hf (k - N) (List.mem_range.mpr (by omega))
            have hNk : N + (k - N) = k := by omega
            rw [hNk] at hNone
            exact absurd (decide_eq_true hp2) hNone
        have hLt := (hOccW πw 1 (by decide) N R (fun hn => by cases hn)
          (fun k _ _ => hStepsW k) (fun k h1 h2 => by rw [hAll1 k h1 h2]; exact Nat.le_refl 1)).2
        have hOccEq : occ Gwin πw 1 N R = R := occ_all_one Gwin πw N R hAll1
        have hRad : radixProd (rad (fun _ => R - 1)) (1 / 2) (3 / 2 - 1 / 2) = R := by
          simp [radixProd, rad]; omega
        omega
    · exact fun p hp => hNoOddW πw (fun hn => by cases hn) hStepsW p hp
  · intro c hpos hc0 hCyc
    have hAllW : ∀ i (hi : i < c.length), W c[i] := by
      intro i
      induction i with
      | zero => intro _; exact hc0
      | succ i ih =>
        intro hi
        have hSt := hCyc i (by omega)
        have hMod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt hi
        have hEq : c[(i + 1) % c.length]'(Nat.mod_lt _ hpos) = c[i + 1] := by simp [hMod]
        rw [hEq] at hSt
        exact (hStepLift c[i] c[i + 1] (ih (by omega)) hSt).1
    let cw : List WinV := (List.range c.length).map fun i =>
      if hi : i < c.length then ⟨c[i], hAllW i hi⟩ else ⟨c[0], hc0⟩
    have hCwLen : cw.length = c.length := by simp [cw]
    have hCwGet : ∀ (i : Nat) (hi : i < c.length), cw[i]'(by omega) = ⟨c[i], hAllW i hi⟩ := by
      intro i hi; simp [cw, hi]
    have hMax : maxPrio Gwin cw = maxPrio G c := by
      have hMap : cw.map Subtype.val = c := by
        apply List.ext_getElem (by simp [cw])
        intro i h1 h2
        simp [cw, h2]
      have go : ∀ l : List WinV, maxPrio Gwin l = maxPrio G (l.map Subtype.val) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          show max (Gwin.prio x).val (maxPrio Gwin xs) = max (G.prio x.val).val (maxPrio G (xs.map Subtype.val))
          rw [ih]
      rw [go cw, hMap]
    rw [← hMax]
    refine (hCycW cw (by omega) (fun hn => by cases hn) ?_).2
    intro i hi
    have hi' : i < c.length := by omega
    have hNextLt : (i + 1) % cw.length < c.length := by rw [hCwLen]; exact Nat.mod_lt _ hpos
    rw [hCwGet i hi', hCwGet ((i + 1) % cw.length) hNextLt]
    have hSt := hCyc i hi'
    have hIdxEq : (i + 1) % cw.length = (i + 1) % c.length := by rw [hCwLen]
    have hSub : c[(i + 1) % cw.length]'hNextLt = c[(i + 1) % c.length]'(Nat.mod_lt _ hpos) := by
      simp [hIdxEq]
    rw [← hSub] at hSt
    exact (hStepLift _ _ (hAllW i hi') hSt).2

theorem buchiProgress_sound (pub w : TableAssignment) (h : Sat buchiProgressDescriptor pub w) :
    ∃ hv0 : (pub "start" "v0" 0).val < 16,
      BuchiLive (buchiGame 4 5 pub) ⟨(pub "start" "v0" 0).val, hv0⟩ 64 :=
  compileBuchiProgressDescriptor_sound 4 5 6 (by decide) (by decide) (by decide) pub w h

/-! ### Falsifier for Büchi progress: odd self-loop rejected, fair accepting loop accepted -/

/-- Public 2-vertex graph where `v0 = 0` is non-accepting (`acc = 0`) and every edge is `(0, 0)`. -/
def oddLoopPub : TableAssignment := fun tbl col r =>
  if tbl == "start" && col == "v0" && r == 0 then Fp61.ofNat 0
  else Fp61.ofNat 0

/-- Public 2-vertex fair loop: `v0 = 0` (`acc = 0`, `even`), `1` (`acc = 1`, `even`),
    edges `(0, 1)` and `(1, 0)`. -/
def fairLoopPub : TableAssignment := fun tbl col r =>
  if tbl == "node" && col == "acc" && r == 1 then Fp61.ofNat 1
  else if tbl == "edge" && col == "src" && r == 1 then Fp61.ofNat 1
  else if tbl == "edge" && col == "dst" && r == 0 then Fp61.ofNat 1
  else Fp61.ofNat 0

/-- Honest witness for `fairLoopPub`: `win = [1, 1]`, `rank = [1, 0]`, `nxt = [1, 0]`, `nxt_rank = [0, 1]`. -/
def fairLoopWit : TableAssignment := fun tbl col r =>
  if tbl == "node" then
    if col == "win" then Fp61.ofNat 1
    else if col == "rank" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "nxt" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "nxt_rank" then Fp61.ofNat (if r == 0 then 0 else 1)
    else if col == "even_win" then Fp61.ofNat 1
    else if col == "even_dec" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "m_start" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "m_nxt" then Fp61.ofNat 1
    else if col == "m_esrc" then Fp61.ofNat 1
    else if col == "m_edst" then Fp61.ofNat 1
    else Fp61.ofNat 0
  else if tbl == "edge" then
    if col == "s_win" then Fp61.ofNat 1
    else if col == "s_acc" then Fp61.ofNat (if r == 1 then 1 else 0)
    else if col == "s_rank" then Fp61.ofNat (if r == 0 then 1 else 0)
    else if col == "d_win" then Fp61.ofNat 1
    else if col == "d_rank" then Fp61.ofNat (if r == 0 then 0 else 1)
    else if col == "m_eve" then Fp61.ofNat 1
    else Fp61.ofNat 0
  else if tbl == "start" then
    if col == "r0" && r == 0 then Fp61.ofNat 1 else Fp61.ofNat 0
  else if tbl == "rng" then
    if col == "m_rank" && (r == 0 || r == 1) then Fp61.ofNat 1
    else if col == "m_edec" && r == 0 then Fp61.ofNat 1
    else Fp61.ofNat 0
  else Fp61.ofNat 0

/-- **Büchi liveness falsifier**:
    (1) On `oddLoopPub` (non-accepting self-loop at `v0`), NO witness satisfies
        `compileBuchiProgressDescriptor 1 1 2`;
    (2) On `fairLoopPub` (`0 -> 1 -> 0` with `1` accepting), `fairLoopWit` satisfies
        `compileBuchiProgressDescriptor 1 1 2`. -/
theorem falsifier_buchi_odd_loop_rejected_and_fair_loop_accepted :
    (∀ w, ¬ Sat (compileBuchiProgressDescriptor 1 1 2) oddLoopPub w) ∧
    Sat (compileBuchiProgressDescriptor 1 1 2) fairLoopPub fairLoopWit := by
  refine ⟨fun w hSat => ?_, by decide⟩
  obtain ⟨hv0, σ, W, hWv0, hLegal, _, hPlay, _⟩ :=
    compileBuchiProgressDescriptor_sound 1 1 2 (by decide) (by decide) (by decide) oddLoopPub w hSat
  let v0 : Fin 2 := ⟨0, by decide⟩
  have hv0Eq : (⟨(oddLoopPub "start" "v0" 0).val, hv0⟩ : Fin 2) = v0 := rfl
  rw [hv0Eq] at hWv0 hPlay
  have hOwn0 : (buchiGame 1 1 oddLoopPub).owner v0 = .even := rfl
  have hSucc0 : (buchiGame 1 1 oddLoopPub).succ v0 = [v0, v0] := by decide
  have hσ0 : σ v0 = v0 := by
    have hMem := hLegal v0 hWv0 hOwn0
    rw [hSucc0] at hMem
    simp at hMem
    exact hMem
  have hStep0 : Step (buchiGame 1 1 oddLoopPub) σ v0 v0 :=
    ⟨fun _ => hσ0.symm, fun h => by rw [hOwn0] at h; cases h⟩
  obtain ⟨k, _, _, hAcc⟩ := (hPlay (fun _ => v0) rfl (fun _ => hStep0)).1 0
  have hPrio : ((buchiGame 1 1 oddLoopPub).prio v0).val = 1 := rfl
  omega

end BuchiSound

end Dsig.Emit.Certs.Sound

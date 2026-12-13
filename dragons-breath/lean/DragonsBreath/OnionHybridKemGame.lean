import Dsig.Prelude.CountingGame

/-!
# Hybrid ML-KEM-768 + Decaf448 combiner and DRGBLND1 link games

The first part models the two-stage derivation in `dregg-onion/src/blind_stream.rs`:

* `hybrid_secret = H(role, ss_kem, ss_dh, capsule, ek_hash, decaf448_pk)`;
* `session_secret = H_session(hybrid_secret, client_nonce, unix_s)`.

`protected_game_advantage` is a finite, adaptive-ROM indifferentiability proof for a generic
protected component. Its two instantiations are `hybrid_kem_ind_cca_of_mlkem` (the adversary is
handed `ss_dh`) and `hybrid_kem_ind_cca_of_decaf448` (the adversary is handed `ss_kem`). The
protected component's real/ideal game includes its public capsule and therefore its CCA oracle
interface; the explicit reduction simply runs the hybrid adversary on that challenge. After the
component hop, its ideal secret is independent of the public capsule. A reprogramming hop then
replaces `H(input)` by an independent key. The only residual is the event that the adaptive ROM
program queries the challenge input; its numerator is at most `C * Cr * Cu * Q`, i.e. `Q / Cs`
after normalization by the common mass `C * Cs * Cr * Cu`.

The second part gives the two-link cover/data game three explicit ChaCha20 hops: client-link outer
re-encryption, fixed-length body encryption, and masking of the 12-byte inner header. In the ideal
world the one-time-pad shifts erase both the payload bit and `FLAG_COVER`; the reductions' PRF
advantages are the only terms left. The unmasked-header falsifier has numerator equal to the whole
coin mass (normalized advantage one).

All probabilities are integer numerators over finite uniform coin spaces. There are no probability
axioms, no kernel-external evaluation, and no extracted-secret hypotheses disguised as conclusions.
-/

namespace DragonsBreath.OnionHybridKemGame

open Dsig.Prelude.CountingGame

set_option autoImplicit false

/-! ## 1. Finite counting lemmas -/

theorem qsum_const_zero (n : Nat) : qsum n (fun _ => 0) = 0 := by
  simp [qsum_const]

theorem qsum_eq_zero (n : Nat) (f : Fin n → Nat) (h : ∀ i, f i = 0) : qsum n f = 0 := by
  rw [show f = fun _ => 0 from funext h]; exact qsum_const_zero n

theorem qsum_eq_const (n c : Nat) (f : Fin n → Nat) (h : ∀ i, f i = c) : qsum n f = n * c := by
  rw [show f = fun _ => c from funext h]; exact qsum_const n c

theorem qsum_swap {α : Type} (S : (α → Nat) → Nat)
    (hadd : ∀ f g : α → Nat, S (fun x => f x + g x) = S f + S g)
    (hzero : S (fun _ => 0) = 0) :
    ∀ (n : Nat) (F : Fin n → α → Nat),
      qsum n (fun i => S (F i)) = S (fun x => qsum n (fun i => F i x))
  | 0, _ => hzero.symm
  | n + 1, F => by
    show qsum n (fun i => S (F i.castSucc)) + S (F (Fin.last n)) =
      S (fun x => qsum n (fun i => F i.castSucc x) + F (Fin.last n) x)
    rw [qsum_swap S hadd hzero n (fun i => F i.castSucc), hadd]

theorem qsum_swap_qsum (n m : Nat) (F : Fin n → Fin m → Nat) :
    qsum n (fun i => qsum m (fun j => F i j)) = qsum m (fun j => qsum n (fun i => F i j)) :=
  qsum_swap (qsum m) (qsum_add m) (qsum_const_zero m) n F

theorem qsum_rotate_third (a b c : Nat) (F : Fin a → Fin b → Fin c → Nat) :
    qsum a (fun i => qsum b fun j => qsum c fun k => F i j k) =
      qsum c (fun k => qsum a fun i => qsum b fun j => F i j k) := by
  calc
    _ = qsum a (fun i => qsum c fun k => qsum b fun j => F i j k) := by
      apply qsum_congr
      intro i
      exact qsum_swap_qsum b c (fun j k => F i j k)
    _ = _ := qsum_swap_qsum a c (fun i k => qsum b fun j => F i j k)

/-- Boolean acceptance counts differ only on an explicitly identified bad event. -/
theorem qsum_bool_diff_le_bad (n : Nat) (f g bad : Fin n → Bool)
    (h : ∀ i, bad i = false → f i = g i) :
    natAbsDiff (qsum n (fun i => if f i then 1 else 0))
      (qsum n (fun i => if g i then 1 else 0)) ≤ qsum n (fun i => if bad i then 1 else 0) := by
  refine Nat.le_trans (natAbsDiff_qsum_le _ _) (qsum_le_qsum fun i => ?_)
  cases hb : bad i with
  | false =>
    rw [h i hb]
    simp [natAbsDiff]
  | true =>
    cases f i <;> cases g i <;> simp [natAbsDiff]

/-- The sum of an indicator for one distinguished index is one. -/
theorem qsum_eq_single : ∀ (n : Nat) (i : Fin n), qsum n (fun j => if j = i then 1 else 0) = 1
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    have cast_ne_last (j : Fin n) : j.castSucc ≠ Fin.last n := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      have := j.isLt
      omega
    cases i using Fin.lastCases with
    | last =>
      rw [qsum, qsum_eq_zero]
      · simp
      · intro j
        simp [cast_ne_last j]
    | cast j =>
      rw [qsum]
      have hlast : Fin.last n ≠ j.castSucc := (cast_ne_last j).symm
      simp only [hlast, ↓reduceIte, Nat.add_zero]
      rw [show (fun i : Fin n => if i.castSucc = j.castSucc then 1 else 0) =
        (fun i => if i = j then 1 else 0) from funext fun i => by
          by_cases hij : i = j
          · subst hij; simp
          · have hc : i.castSucc ≠ j.castSucc := by
              intro he
              have hv := congrArg Fin.val he
              simp only [Fin.val_castSucc] at hv
              exact hij (Fin.ext hv)
            simp [hij, hc]]
      exact qsum_eq_single n j

/-- An injective sampler hits any fixed value on at most one coin. -/
theorem qsum_injective_hit_le_one {S : Type} [DecidableEq S] (n : Nat) (sec : Fin n → S)
    (hinj : Function.Injective sec) (x : S) : qsum n (fun i => if sec i = x then 1 else 0) ≤ 1 := by
  by_cases hex : ∃ i, sec i = x
  · obtain ⟨i, rfl⟩ := hex
    have he : (fun j => if sec j = sec i then 1 else 0) = (fun j => if j = i then 1 else 0) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · have hs : sec j ≠ sec i := fun h => hj (hinj h)
        simp [hj, hs]
    rw [he, qsum_eq_single]
    exact Nat.le_refl 1
  · have hz : ∀ i, sec i ≠ x := by
      intro i hi
      exact hex ⟨i, hi⟩
    rw [qsum_eq_zero]
    · exact Nat.zero_le 1
    · intro i
      simp [hz i]

/-- Query-union bound over an injective uniform secret sampler. -/
theorem qsum_secret_mem_le_length {S : Type} [DecidableEq S] (n : Nat) (sec : Fin n → S)
    (hinj : Function.Injective sec) (xs : List S) :
    qsum n (fun i => if sec i ∈ xs then 1 else 0) ≤ xs.length := by
  induction xs with
  | nil =>
    rw [qsum_eq_zero]
    · exact Nat.le_refl 0
    · intro i; simp
  | cons x xs ih =>
    have hpoint : ∀ i, (if sec i ∈ x :: xs then 1 else 0) ≤
        (if sec i = x then 1 else 0) + (if sec i ∈ xs then 1 else 0) := by
      intro i
      by_cases hx : sec i = x <;> by_cases hxs : sec i ∈ xs <;> simp [hx, hxs]
    have hs := qsum_le_qsum hpoint
    rw [qsum_add] at hs
    have hhit := qsum_injective_hit_le_one n sec hinj x
    simp only [List.length_cons]
    omega

/-! ## 2. Adaptive random-oracle programs and reprogramming -/

/-- A query-bounded adaptive ROM computation. `ret` may stop early; `query` consumes one unit of
fuel. The log records actual queries, including queries whose inputs depend on earlier answers. -/
inductive RoComp (I K A : Type) : Nat → Type where
  | ret {n : Nat} (a : A) : RoComp I K A n
  | query {n : Nat} (i : I) (next : K → RoComp I K A n) : RoComp I K A (n + 1)

/-- Evaluate a ROM program and return its result and exact adaptive query log. -/
def evalRo {I K A : Type} {n : Nat} (H : I → K) : RoComp I K A n → A × List I
  | .ret a => (a, [])
  | .query i next =>
    let r := evalRo H (next (H i))
    (r.1, i :: r.2)

theorem evalRo_log_length_le {I K A : Type} {n : Nat} (H : I → K) (p : RoComp I K A n) :
    (evalRo H p).2.length ≤ n := by
  induction p with
  | ret a => exact Nat.zero_le _
  | query i next ih =>
    simp only [evalRo, List.length_cons]
    have h := ih (H i)
    omega

/-- Change one random-oracle answer and leave every other answer untouched. -/
def reprogram {I K : Type} [DecidableEq I] (H : I → K) (x : I) (u : K) : I → K :=
  fun y => if y = x then u else H y

/-- Until the challenge input is queried, the original and reprogrammed executions are identical. -/
theorem evalRo_reprogram_of_not_mem {I K : Type} [DecidableEq I] (H : I → K) (x : I) (u : K) :
    ∀ {A' : Type} {n : Nat} (p : RoComp I K A' n), x ∉ (evalRo H p).2 →
      evalRo (reprogram H x u) p = evalRo H p
  | _, _, .ret a, _ => rfl
  | _, _, .query i next, h => by
    simp only [evalRo, List.mem_cons, not_or] at h
    have hix : i ≠ x := fun e => h.1 e.symm
    have hHi : reprogram H x u i = H i := by simp [reprogram, hix]
    simp only [evalRo]
    rw [hHi, evalRo_reprogram_of_not_mem H x u (next (H i)) h.2]

/-- More strongly, the first challenge query occurs at the same point in both executions. Thus
reprogramming preserves the bad event itself, not merely good executions. -/
theorem evalRo_mem_reprogram_iff {I K : Type} [DecidableEq I] (H : I → K) (x : I) (u : K) :
    ∀ {A' : Type} {n : Nat} (p : RoComp I K A' n),
      x ∈ (evalRo H p).2 ↔ x ∈ (evalRo (reprogram H x u) p).2
  | _, _, .ret a => by simp [evalRo]
  | _, _, .query i next => by
    by_cases hix : i = x
    · subst i
      simp [evalRo]
    · have hHi : reprogram H x u i = H i := by simp [reprogram, hix]
      have hxi : x ≠ i := fun e => hix e.symm
      simp only [evalRo, List.mem_cons, hxi, false_or, hHi]
      exact evalRo_mem_reprogram_iff H x u (next (H i))

/-- Finite independent uniform random-oracle entry and independent challenge key. The law is the
finite bijection `(H,u) ↦ (H[x:=u], H(x))`; it is stated for every observable `F`, so it covers both
acceptance and the adaptive bad event. -/
structure RandomOracle (I K : Type) [DecidableEq I] where
  Cr : Nat
  Cu : Nat
  table : Fin Cr → I → K
  uniform : Fin Cu → K
  uniformEntry : ∀ (x : I) (F : (I → K) → K → Nat),
    qsum Cr (fun r => qsum Cu (fun u => F (reprogram (table r) x (uniform u)) (table r x))) =
      qsum Cr (fun r => qsum Cu (fun u => F (table r) (uniform u)))

/-- Uniform bit sampler used by the small inhabitation and falsifier examples. -/
def boolSampler : Fin 2 → Bool := fun j => j.val == 1

/-- A non-trivial inhabited `RandomOracle`: one input and one output bit. Reprogramming swaps the two
independent coordinates `(H(x),u)`, so `uniformEntry` is proved by finite Fubini rather than assumed. -/
def singletonBoolRom : RandomOracle (Fin 1) Bool where
  Cr := 2
  Cu := 2
  table := fun r _ => boolSampler r
  uniform := boolSampler
  uniformEntry := by
    intro x F
    have hre : ∀ r u, reprogram (fun _ : Fin 1 => boolSampler r) x (boolSampler u) =
        (fun _ => boolSampler u) := by
      intro r u
      funext y
      have hy : y = x := by
        apply Fin.ext
        have hy0 := y.isLt
        have hx0 := x.isLt
        omega
      simp [reprogram, hy]
    have hL : qsum 2 (fun r => qsum 2 fun u =>
        F (reprogram (fun _ : Fin 1 => boolSampler r) x (boolSampler u)) (boolSampler r)) =
        qsum 2 (fun r => qsum 2 fun u => F (fun _ => boolSampler u) (boolSampler r)) := by
      apply qsum_congr
      intro r
      apply qsum_congr
      intro u
      rw [hre r u]
    rw [hL, qsum_swap_qsum]

/-! ## 3. One protected component: exact IND-CCA + adaptive-ROM hop -/

/-- A protected-component challenge. `sample` is the real public/secret pair. In the ideal branch
its public part is retained but its secret is replaced by an independent injective uniform sampler.
A concrete ML-KEM/Decaf challenge may additionally carry its decapsulation/Gap-CDH oracle in `Pub`. -/
structure Component (Pub S : Type) where
  C : Nat
  Cs : Nat
  sample : Fin C → Pub × S
  uniform : Fin Cs → S
  uniform_injective : Function.Injective uniform

/-- An adaptive hybrid adversary with at most `Q` ROM queries. Its public view can contain the
capsule, static public keys, the completely broken component's secret, and a CCA oracle. -/
structure HybridAdversary (Pub I K : Type) (Q : Nat) where
  prog : Pub → K → RoComp I K Bool Q

inductive ProtectedWorld where
  | real
  | middle
  | random
  deriving DecidableEq

section ProtectedGame

variable {Pub S I K : Type} [DecidableEq S] [DecidableEq I]
variable (comp : Component Pub S) (rom : RandomOracle I K) (input : Pub → S → I)
variable {Q : Nat} (A : HybridAdversary Pub I K Q)

/-- Secret used by each world. The random world still has a target uniform secret for defining its
ROM bad event, although the adversary's key and public view do not depend on it. -/
def worldSecret : ProtectedWorld → Fin comp.C → Fin comp.Cs → S
  | .real, c, _ => (comp.sample c).2
  | .middle, _, s => comp.uniform s
  | .random, _, s => comp.uniform s

/-- All worlds share the public part of the real component challenge. -/
def worldPub (c : Fin comp.C) : Pub := (comp.sample c).1

/-- Acceptance numerator. All three worlds have mass `C * Cs * Cr * Cu`; unused coins are retained
so no cross-denominator correction is hidden in the reductions. -/
def protectedCount (w : ProtectedWorld) : Nat :=
  qsum comp.C fun c => qsum comp.Cs fun s => qsum rom.Cr fun r => qsum rom.Cu fun u =>
    let pub := worldPub comp c
    let secret := worldSecret comp w c s
    let key := match w with
      | .random => rom.uniform u
      | _ => rom.table r (input pub secret)
    if (evalRo (rom.table r) (A.prog pub key)).1 then 1 else 0

/-- The challenge-input bad event in the middle and random worlds. -/
def protectedBad (w : ProtectedWorld) : Nat :=
  qsum comp.C fun c => qsum comp.Cs fun s => qsum rom.Cr fun r => qsum rom.Cu fun u =>
    let pub := worldPub comp c
    let secret := worldSecret comp w c s
    let x := input pub secret
    let key := match w with
      | .random => rom.uniform u
      | _ => rom.table r x
    if x ∈ (evalRo (rom.table r) (A.prog pub key)).2 then 1 else 0

/-- Distinguisher against the protected component. It receives only the component challenge, samples
its own ROM and challenge-key coins, and runs the original hybrid adversary. -/
def protectedReduction (_comp : Component Pub S) (challenge : Pub × S) : Nat :=
  qsum rom.Cr fun r => qsum rom.Cu fun _u =>
    let pub := challenge.1
    let key := rom.table r (input pub challenge.2)
    if (evalRo (rom.table r) (A.prog pub key)).1 then 1 else 0

/-- Real protected-component game; the independent ideal-secret coin is retained in the mass. -/
def componentReal (B : Pub × S → Nat) : Nat :=
  qsum comp.C fun c => qsum comp.Cs fun _s => B (comp.sample c)

/-- Ideal protected-component game: same public capsule, independent uniform secret. -/
def componentIdeal (B : Pub × S → Nat) : Nat :=
  qsum comp.C fun c => qsum comp.Cs fun s => B ((comp.sample c).1, comp.uniform s)

def componentAdv (B : Pub × S → Nat) : Nat := natAbsDiff (componentReal comp B) (componentIdeal comp B)

omit [DecidableEq S] in
theorem protected_real_eq_componentReal :
    protectedCount comp rom input A .real = componentReal comp (protectedReduction rom input A comp) := rfl

omit [DecidableEq S] in
theorem protected_middle_eq_componentIdeal :
    protectedCount comp rom input A .middle = componentIdeal comp (protectedReduction rom input A comp) := rfl

omit [DecidableEq S] in
/-- Per-context/secret reprogramming hop. The acceptance gap is at most the middle bad count, and
reprogramming identifies that count exactly with the random-world bad count. -/
theorem protected_rom_hop_slice (c : Fin comp.C) (s : Fin comp.Cs) :
    (natAbsDiff
      (qsum rom.Cr fun r => qsum rom.Cu fun _u =>
        let pub := worldPub comp c
        let x := input pub (comp.uniform s)
        if (evalRo (rom.table r) (A.prog pub (rom.table r x))).1 then 1 else 0)
      (qsum rom.Cr fun r => qsum rom.Cu fun u =>
        let pub := worldPub comp c
        if (evalRo (rom.table r) (A.prog pub (rom.uniform u))).1 then 1 else 0) ≤
      qsum rom.Cr fun r => qsum rom.Cu fun _u =>
        let pub := worldPub comp c
        let x := input pub (comp.uniform s)
        if x ∈ (evalRo (rom.table r) (A.prog pub (rom.table r x))).2 then 1 else 0)
    ∧
    (qsum rom.Cr fun r => qsum rom.Cu fun _u =>
        let pub := worldPub comp c
        let x := input pub (comp.uniform s)
        if x ∈ (evalRo (rom.table r) (A.prog pub (rom.table r x))).2 then 1 else 0) =
      qsum rom.Cr fun r => qsum rom.Cu fun u =>
        let pub := worldPub comp c
        let x := input pub (comp.uniform s)
        if x ∈ (evalRo (rom.table r) (A.prog pub (rom.uniform u))).2 then 1 else 0 := by
  let pub := worldPub comp c
  let x := input pub (comp.uniform s)
  let mid : Fin rom.Cr → Fin rom.Cu → Bool := fun r _u =>
    (evalRo (rom.table r) (A.prog pub (rom.table r x))).1
  let coupled : Fin rom.Cr → Fin rom.Cu → Bool := fun r u =>
    (evalRo (reprogram (rom.table r) x (rom.uniform u)) (A.prog pub (rom.table r x))).1
  let rnd : Fin rom.Cr → Fin rom.Cu → Bool := fun r u =>
    (evalRo (rom.table r) (A.prog pub (rom.uniform u))).1
  let bad : Fin rom.Cr → Fin rom.Cu → Bool := fun r _u =>
    x ∈ (evalRo (rom.table r) (A.prog pub (rom.table r x))).2
  let badCoupled : Fin rom.Cr → Fin rom.Cu → Bool := fun r u =>
    x ∈ (evalRo (reprogram (rom.table r) x (rom.uniform u)) (A.prog pub (rom.table r x))).2
  let badRandom : Fin rom.Cr → Fin rom.Cu → Bool := fun r u =>
    x ∈ (evalRo (rom.table r) (A.prog pub (rom.uniform u))).2
  have hscore := rom.uniformEntry x (fun H old =>
    if (evalRo H (A.prog pub old)).1 then 1 else 0)
  have hbad0 := rom.uniformEntry x (fun H old =>
    if x ∈ (evalRo H (A.prog pub old)).2 then 1 else 0)
  have hbadCoupled : (qsum rom.Cr fun r => qsum rom.Cu fun u =>
      if badCoupled r u then 1 else 0) = qsum rom.Cr fun r => qsum rom.Cu fun u =>
      if bad r u then 1 else 0 := by
    apply qsum_congr; intro r; apply qsum_congr; intro u
    have hm := evalRo_mem_reprogram_iff (rom.table r) x (rom.uniform u)
      (A.prog pub (rom.table r x))
    by_cases h1 : bad r u = true <;> by_cases h2 : badCoupled r u = true <;>
      simp_all [bad, badCoupled]
  have hbad : (qsum rom.Cr fun r => qsum rom.Cu fun u => if bad r u then 1 else 0) =
      qsum rom.Cr fun r => qsum rom.Cu fun u => if badRandom r u then 1 else 0 := by
    calc
      _ = qsum rom.Cr fun r => qsum rom.Cu fun u => if badCoupled r u then 1 else 0 := hbadCoupled.symm
      _ = _ := by simpa only [badCoupled, badRandom, decide_eq_true_eq] using hbad0
  refine ⟨?_, ?_⟩
  · have hslice : ∀ r, natAbsDiff (qsum rom.Cu fun u => if mid r u then 1 else 0)
        (qsum rom.Cu fun u => if coupled r u then 1 else 0) ≤
        qsum rom.Cu fun u => if bad r u then 1 else 0 := by
      intro r
      apply qsum_bool_diff_le_bad
      intro u hu
      have he := evalRo_reprogram_of_not_mem (rom.table r) x (rom.uniform u)
        (A.prog pub (rom.table r x)) (by simpa [bad] using hu)
      have hh := congrArg Prod.fst he
      simpa only [mid, coupled] using hh.symm
    have hdiff := natAbsDiff_qsum_le (n := rom.Cr)
      (fun r => qsum rom.Cu fun u => if mid r u then 1 else 0)
      (fun r => qsum rom.Cu fun u => if coupled r u then 1 else 0)
    have hle := qsum_le_qsum hslice
    have hfinal := Nat.le_trans hdiff hle
    rw [hscore] at hfinal
    simpa only [pub, x, mid, rnd, bad, decide_eq_true_eq] using hfinal
  · simpa only [pub, x, bad, badRandom, decide_eq_true_eq] using hbad

/-- In the random world, the execution is independent of the protected-secret coin. For fixed public
and ROM coins, at most `Q` injective uniform secrets can occur in its query log. -/
theorem protected_random_bad_secret_slice (project : I → S)
    (hproject : ∀ pub s, project (input pub s) = s) (c : Fin comp.C)
    (r : Fin rom.Cr) (u : Fin rom.Cu) :
    qsum comp.Cs (fun s =>
      let pub := worldPub comp c
      let x := input pub (comp.uniform s)
      if x ∈ (evalRo (rom.table r) (A.prog pub (rom.uniform u))).2 then 1 else 0) ≤ Q := by
  let pub := worldPub comp c
  let log := (evalRo (rom.table r) (A.prog pub (rom.uniform u))).2
  let projected := log.map project
  have hpoint : ∀ s, (let x := input pub (comp.uniform s)
      if x ∈ log then 1 else 0) ≤ if comp.uniform s ∈ projected then 1 else 0 := by
    intro s
    dsimp only
    by_cases hx : input pub (comp.uniform s) ∈ log
    · have hm : comp.uniform s ∈ projected := List.mem_map.mpr
        ⟨input pub (comp.uniform s), hx, hproject pub (comp.uniform s)⟩
      simp [hx, hm]
    · simp [hx]
  have hle := qsum_le_qsum hpoint
  have hmem := qsum_secret_mem_le_length comp.Cs comp.uniform comp.uniform_injective projected
  have hlen : projected.length ≤ Q := by
    exact Nat.le_trans (Nat.le_of_eq (List.length_map _))
      (evalRo_log_length_le (rom.table r) (A.prog pub (rom.uniform u)))
  exact Nat.le_trans (Nat.le_trans hle hmem) hlen

/-- The adaptive-ROM hop, with the explicit `Q / Cs` query numerator. -/
theorem protected_rom_hop (project : I → S) (hproject : ∀ pub s, project (input pub s) = s) :
    natAbsDiff (protectedCount comp rom input A .middle) (protectedCount comp rom input A .random) ≤
      comp.C * (rom.Cr * (rom.Cu * Q)) := by
  have hdiffC := natAbsDiff_qsum_le (n := comp.C)
    (fun c => qsum comp.Cs fun s => qsum rom.Cr fun r => qsum rom.Cu fun _u =>
      let pub := worldPub comp c
      let x := input pub (comp.uniform s)
      if (evalRo (rom.table r) (A.prog pub (rom.table r x))).1 then 1 else 0)
    (fun c => qsum comp.Cs fun _s => qsum rom.Cr fun r => qsum rom.Cu fun u =>
      let pub := worldPub comp c
      if (evalRo (rom.table r) (A.prog pub (rom.uniform u))).1 then 1 else 0)
  have hdiffS : ∀ c, natAbsDiff
      (qsum comp.Cs fun s => qsum rom.Cr fun r => qsum rom.Cu fun _u =>
        let pub := worldPub comp c
        let x := input pub (comp.uniform s)
        if (evalRo (rom.table r) (A.prog pub (rom.table r x))).1 then 1 else 0)
      (qsum comp.Cs fun _s => qsum rom.Cr fun r => qsum rom.Cu fun u =>
        let pub := worldPub comp c
        if (evalRo (rom.table r) (A.prog pub (rom.uniform u))).1 then 1 else 0) ≤
      qsum comp.Cs fun s => qsum rom.Cr fun r => qsum rom.Cu fun _u =>
        let pub := worldPub comp c
        let x := input pub (comp.uniform s)
        if x ∈ (evalRo (rom.table r) (A.prog pub (rom.table r x))).2 then 1 else 0 := by
    intro c
    have hd := natAbsDiff_qsum_le (n := comp.Cs)
      (fun s => qsum rom.Cr fun r => qsum rom.Cu fun _u =>
        let pub := worldPub comp c
        let x := input pub (comp.uniform s)
        if (evalRo (rom.table r) (A.prog pub (rom.table r x))).1 then 1 else 0)
      (fun _s => qsum rom.Cr fun r => qsum rom.Cu fun u =>
        let pub := worldPub comp c
        if (evalRo (rom.table r) (A.prog pub (rom.uniform u))).1 then 1 else 0)
    have hs : ∀ s, natAbsDiff
        (qsum rom.Cr fun r => qsum rom.Cu fun _u =>
          let pub := worldPub comp c
          let x := input pub (comp.uniform s)
          if (evalRo (rom.table r) (A.prog pub (rom.table r x))).1 then 1 else 0)
        (qsum rom.Cr fun r => qsum rom.Cu fun u =>
          let pub := worldPub comp c
          if (evalRo (rom.table r) (A.prog pub (rom.uniform u))).1 then 1 else 0) ≤
        qsum rom.Cr fun r => qsum rom.Cu fun _u =>
          let pub := worldPub comp c
          let x := input pub (comp.uniform s)
          if x ∈ (evalRo (rom.table r) (A.prog pub (rom.table r x))).2 then 1 else 0 :=
      fun s => (protected_rom_hop_slice comp rom input A c s).1
    exact Nat.le_trans hd (qsum_le_qsum hs)
  have hleBad := Nat.le_trans hdiffC (qsum_le_qsum hdiffS)
  have hbadEq : protectedBad comp rom input A .middle = protectedBad comp rom input A .random := by
    unfold protectedBad
    apply qsum_congr; intro c; apply qsum_congr; intro s
    exact (protected_rom_hop_slice comp rom input A c s).2
  have hbadBound : protectedBad comp rom input A .random ≤ comp.C * (rom.Cr * (rom.Cu * Q)) := by
    unfold protectedBad
    have hEach : ∀ c, qsum comp.Cs (fun s => qsum rom.Cr fun r => qsum rom.Cu fun u =>
        let pub := worldPub comp c
        let x := input pub (comp.uniform s)
        if x ∈ (evalRo (rom.table r) (A.prog pub (rom.uniform u))).2 then 1 else 0) ≤
        rom.Cr * (rom.Cu * Q) := by
      intro c
      rw [qsum_swap_qsum]
      have hswap : ∀ r, qsum comp.Cs (fun s => qsum rom.Cu fun u =>
          let pub := worldPub comp c
          let x := input pub (comp.uniform s)
          if x ∈ (evalRo (rom.table r) (A.prog pub (rom.uniform u))).2 then 1 else 0) =
          qsum rom.Cu (fun u => qsum comp.Cs fun s =>
          let pub := worldPub comp c
          let x := input pub (comp.uniform s)
          if x ∈ (evalRo (rom.table r) (A.prog pub (rom.uniform u))).2 then 1 else 0) := by
        intro r
        exact qsum_swap_qsum _ _ _
      rw [qsum_congr hswap]
      have hU : ∀ r, qsum rom.Cu (fun u => qsum comp.Cs fun s =>
          let pub := worldPub comp c
          let x := input pub (comp.uniform s)
          if x ∈ (evalRo (rom.table r) (A.prog pub (rom.uniform u))).2 then 1 else 0) ≤
          rom.Cu * Q := by
        intro r
        have hu : ∀ u, qsum comp.Cs (fun s =>
            let pub := worldPub comp c
            let x := input pub (comp.uniform s)
            if x ∈ (evalRo (rom.table r) (A.prog pub (rom.uniform u))).2 then 1 else 0) ≤ Q :=
          fun u => protected_random_bad_secret_slice comp rom input A project hproject c r u
        exact Nat.le_trans (qsum_le_qsum hu) (by simp [qsum_const])
      exact Nat.le_trans (qsum_le_qsum hU) (by simp [qsum_const])
    exact Nat.le_trans (qsum_le_qsum hEach) (by simp [qsum_const])
  have hbadLe : natAbsDiff (protectedCount comp rom input A .middle)
      (protectedCount comp rom input A .random) ≤ protectedBad comp rom input A .middle := by
    exact hleBad
  rw [hbadEq] at hbadLe
  exact Nat.le_trans hbadLe hbadBound

/-- **Generic dual-PRF/ROM combiner theorem.** A real/random distinguishing numerator is bounded by
the explicit protected-component reduction plus the exact adaptive-ROM query-union numerator. -/
theorem protected_game_advantage (project : I → S) (hproject : ∀ pub s, project (input pub s) = s) :
    natAbsDiff (protectedCount comp rom input A .real) (protectedCount comp rom input A .random) ≤
      componentAdv comp (protectedReduction rom input A comp) + comp.C * (rom.Cr * (rom.Cu * Q)) := by
  have htri := natAbsDiff_triangle (protectedCount comp rom input A .real)
    (protectedCount comp rom input A .middle) (protectedCount comp rom input A .random)
  have hcomp : natAbsDiff (protectedCount comp rom input A .real)
      (protectedCount comp rom input A .middle) = componentAdv comp (protectedReduction rom input A comp) := by
    rw [protected_real_eq_componentReal, protected_middle_eq_componentIdeal]
    rfl
  have hrom := protected_rom_hop comp rom input A project hproject
  rw [hcomp] at htri
  exact Nat.le_trans htri (Nat.add_le_add_left hrom _)

end ProtectedGame

/-! ## 4. Concrete hybrid transcript and the two asymmetric reductions -/

/-- Public transcript bound by `hybrid_secret`. `capsule` is the serialized `mlkem_ct || ephem_dh`;
`staticKemHash` and `staticDh` are exactly the two public-key fields read by the Rust combiner. -/
structure HybridTranscript (Capsule KemHash DhPublic : Type) where
  capsule : Capsule
  staticKemHash : KemHash
  staticDh : DhPublic
  deriving DecidableEq

/-- Input of the concrete dual-PRF/ROM combiner. -/
structure HybridInput (Role KemSecret DhSecret Capsule KemHash DhPublic : Type) where
  role : Role
  ssKem : KemSecret
  ssDh : DhSecret
  transcript : HybridTranscript Capsule KemHash DhPublic
  deriving DecidableEq

/-- The concrete combiner as a function of the selected KDF input. The Rust implementation hashes
this exact ordered tuple; here the ROM is explicit rather than a hidden global function. -/
def hybrid_secret {Role KemSecret DhSecret Capsule KemHash DhPublic Key : Type}
    (H : HybridInput Role KemSecret DhSecret Capsule KemHash DhPublic → Key)
    (role : Role) (ssKem : KemSecret) (ssDh : DhSecret)
    (transcript : HybridTranscript Capsule KemHash DhPublic) : Key :=
  H ⟨role, ssKem, ssDh, transcript⟩

/-- Second KDF stage: `DRGBLND1 fresh session secret v2`, including the client nonce and clock. -/
def session_secret {Hybrid Nonce Key : Type} (HSession : Hybrid → Nonce → UInt64 → Key)
    (hybrid : Hybrid) (nonce : Nonce) (unixS : UInt64) : Key :=
  HSession hybrid nonce unixS

/-- ML-KEM-protected public view: the decapsulation oracle remains available, while a quantum
CDH-breaker is explicitly given the entire DH secret. -/
structure MlKemPublic (Capsule KemHash DhPublic DhSecret KemCiphertext KemSecret : Type) where
  transcript : HybridTranscript Capsule KemHash DhPublic
  role : UInt8
  knownDhSecret : DhSecret
  decapsulate : KemCiphertext → Option KemSecret

/-- Decaf448-protected public view: catastrophic ML-KEM failure is modelled by revealing `ss_kem`. -/
structure DecafPublic (Capsule KemHash DhPublic KemSecret DhPublicPoint DhSecret : Type) where
  transcript : HybridTranscript Capsule KemHash DhPublic
  role : UInt8
  knownKemSecret : KemSecret
  gapCdh : DhPublicPoint → Option DhSecret

/-- **ML-KEM-768 survives a total classical/quantum Decaf448 break.** `componentAdv` is the explicit
ML-KEM IND-CCA reduction above; the second term is `Q / Cs` after clearing the common denominator. -/
theorem hybrid_kem_ind_cca_of_mlkem
    {Capsule KemHash DhPublic KemSecret DhSecret KemCiphertext Key : Type}
    [DecidableEq Capsule] [DecidableEq KemHash] [DecidableEq DhPublic]
    [DecidableEq KemSecret] [DecidableEq DhSecret]
    (comp : Component (MlKemPublic Capsule KemHash DhPublic DhSecret KemCiphertext KemSecret) KemSecret)
    (rom : RandomOracle (HybridInput UInt8 KemSecret DhSecret Capsule KemHash DhPublic) Key)
    {Q : Nat}
    (A : HybridAdversary (MlKemPublic Capsule KemHash DhPublic DhSecret KemCiphertext KemSecret)
      (HybridInput UInt8 KemSecret DhSecret Capsule KemHash DhPublic) Key Q) :
    let input := fun (pub : MlKemPublic Capsule KemHash DhPublic DhSecret KemCiphertext KemSecret)
      (ssKem : KemSecret) => HybridInput.mk pub.role ssKem pub.knownDhSecret pub.transcript
    natAbsDiff (protectedCount comp rom input A .real) (protectedCount comp rom input A .random) ≤
      componentAdv comp (protectedReduction rom input A comp) + comp.C * (rom.Cr * (rom.Cu * Q)) := by
  intro input
  exact protected_game_advantage comp rom input A (fun i => i.ssKem) (fun _pub _s => rfl)

/-- **Decaf448 survives catastrophic ML-KEM failure.** The same proof now protects `ss_dh`; the
public view hands `ss_kem` and a Gap-CDH interface to the classical/CDH-bounded adversary. -/
theorem hybrid_kem_ind_cca_of_decaf448
    {Capsule KemHash DhPublic KemSecret DhSecret DhPublicPoint Key : Type}
    [DecidableEq Capsule] [DecidableEq KemHash] [DecidableEq DhPublic]
    [DecidableEq KemSecret] [DecidableEq DhSecret]
    (comp : Component (DecafPublic Capsule KemHash DhPublic KemSecret DhPublicPoint DhSecret) DhSecret)
    (rom : RandomOracle (HybridInput UInt8 KemSecret DhSecret Capsule KemHash DhPublic) Key)
    {Q : Nat}
    (A : HybridAdversary (DecafPublic Capsule KemHash DhPublic KemSecret DhPublicPoint DhSecret)
      (HybridInput UInt8 KemSecret DhSecret Capsule KemHash DhPublic) Key Q) :
    let input := fun (pub : DecafPublic Capsule KemHash DhPublic KemSecret DhPublicPoint DhSecret)
      (ssDh : DhSecret) => HybridInput.mk pub.role pub.knownKemSecret ssDh pub.transcript
    natAbsDiff (protectedCount comp rom input A .real) (protectedCount comp rom input A .random) ≤
      componentAdv comp (protectedReduction rom input A comp) + comp.C * (rom.Cr * (rom.Cu * Q)) := by
  intro input
  exact protected_game_advantage comp rom input A (fun i => i.ssDh) (fun _pub _s => rfl)

/-! ## 5. Combiner and handshake-replay teeth -/

/-- Legacy combiner that omits `capsule_kem || ephem_dh` from the KDF transcript. -/
def unframedHybridSecret {Role KemSecret DhSecret Capsule KemHash DhPublic Key : Type}
    (H : Role → KemSecret → DhSecret → KemHash → DhPublic → Key)
    (role : Role) (ssKem : KemSecret) (ssDh : DhSecret) (staticKemHash : KemHash) (staticDh : DhPublic)
    (_capsule : Capsule) : Key :=
  H role ssKem ssDh staticKemHash staticDh

/-- Real-versus-random CCA replay experiment. In the real world the challenge key comes from the
original capsule; the adversary resubmits the modified capsule and compares the resulting key. In
the random world the challenge key is an independent uniform bit. -/
def unframedCcaCount {Role KemSecret DhSecret KemHash DhPublic Capsule : Type}
    (H : Role → KemSecret → DhSecret → KemHash → DhPublic → Bool)
    (role : Role) (ssKem : KemSecret) (ssDh : DhSecret) (staticKemHash : KemHash) (staticDh : DhPublic)
    (capsule₀ capsule₁ : Capsule) (randomWorld : Bool) : Nat :=
  qsum 2 fun u =>
    let replayKey := unframedHybridSecret H role ssKem ssDh staticKemHash staticDh capsule₁
    let challengeKey := if randomWorld then boolSampler u else
      unframedHybridSecret H role ssKem ssDh staticKemHash staticDh capsule₀
    if challengeKey == replayKey then 1 else 0

/-- **`#tooth` decapsulation-malleability replay.** Two different capsules decapsulating to the same
component secret produce exactly the same unframed key. With either component broken, the adversary
knows the other KDF inputs and can submit the modified capsule to its CCA oracle; no component or ROM
assumption turns this replay into a fresh key. -/
theorem tooth_unframed_combiner_cca_malleable
    {Role KemSecret DhSecret Capsule KemHash DhPublic : Type}
    (H : Role → KemSecret → DhSecret → KemHash → DhPublic → Bool)
    (role : Role) (ssKem : KemSecret) (ssDh : DhSecret) (staticKemHash : KemHash) (staticDh : DhPublic)
    (capsule₀ capsule₁ : Capsule) (hcap : capsule₀ ≠ capsule₁) :
    capsule₀ ≠ capsule₁ ∧
    unframedHybridSecret H role ssKem ssDh staticKemHash staticDh capsule₀ =
      unframedHybridSecret H role ssKem ssDh staticKemHash staticDh capsule₁ ∧
    unframedCcaCount H role ssKem ssDh staticKemHash staticDh capsule₀ capsule₁ false = 2 ∧
    unframedCcaCount H role ssKem ssDh staticKemHash staticDh capsule₀ capsule₁ true = 1 ∧
    natAbsDiff
      (unframedCcaCount H role ssKem ssDh staticKemHash staticDh capsule₀ capsule₁ false)
      (unframedCcaCount H role ssKem ssDh staticKemHash staticDh capsule₀ capsule₁ true) = 1 := by
  have hk : unframedHybridSecret H role ssKem ssDh staticKemHash staticDh capsule₀ =
      unframedHybridSecret H role ssKem ssDh staticKemHash staticDh capsule₁ := rfl
  have hreal : unframedCcaCount H role ssKem ssDh staticKemHash staticDh capsule₀ capsule₁ false = 2 := by
    simp [unframedCcaCount, qsum, hk]
  have hrandom : unframedCcaCount H role ssKem ssDh staticKemHash staticDh capsule₀ capsule₁ true = 1 := by
    cases hkval : unframedHybridSecret H role ssKem ssDh staticKemHash staticDh capsule₁ <;>
      simp [unframedCcaCount, qsum, boolSampler, hkval]
  refine ⟨hcap, hk, hreal, hrandom, ?_⟩
  rw [hreal, hrandom]
  rfl

/-- Legacy stateless session KDF that omits `client_nonce`. -/
def statelessSessionSecret {Hybrid Nonce Key : Type} (HSession : Hybrid → UInt64 → Key)
    (hybrid : Hybrid) (_nonce : Nonce) (unixS : UInt64) : Key := HSession hybrid unixS

/-- Detector result for replaying a whole hello with a different claimed nonce. -/
def replayHello {Hybrid Nonce Key : Type} [DecidableEq Key]
    (derive : Hybrid → Nonce → UInt64 → Key) (hybrid : Hybrid) (nonce₀ nonce₁ : Nonce) (unixS : UInt64) : Bool :=
  derive hybrid nonce₀ unixS == derive hybrid nonce₁ unixS

/-- **`#tooth` BS-2.** Omitting the client nonce makes the complete session key independent of the
hello nonce, so the replay detector accepts on every coin. Two distinct nonces make the exhibited
replay non-trivial; the returned count is the full one-coin mass. -/
theorem tooth_stateless_hello_replays_session_key
    {Hybrid Nonce Key : Type} [DecidableEq Key]
    (HSession : Hybrid → UInt64 → Key) (hybrid : Hybrid) (nonce₀ nonce₁ : Nonce)
    (hnonce : nonce₀ ≠ nonce₁) (unixS : UInt64) :
    nonce₀ ≠ nonce₁ ∧
    statelessSessionSecret HSession hybrid nonce₀ unixS = statelessSessionSecret HSession hybrid nonce₁ unixS ∧
    qsum 1 (fun _ => if replayHello (fun h n t => statelessSessionSecret HSession h n t)
      hybrid nonce₀ nonce₁ unixS then 1 else 0) = 1 := by
  exact ⟨hnonce, rfl, by simp [qsum, replayHello, statelessSessionSecret]⟩

/-! ## 6. DRGBLND1 two-link data/cover game -/

/-- A padded inner frame with a complete header value and a same-length body value. -/
structure FramePlain (Header Body : Type) where
  flag : Header
  payload : Body

/-- Boolean special case used by the small concrete example and falsifier. -/
def dataFrame (payload : Bool) : FramePlain Bool Bool := ⟨false, payload⟩
def coverFrame : FramePlain Bool Bool := ⟨true, false⟩

/-- Observation on the two tapped links: outer client-link ciphertext, then the egress-visible masked
header and fixed-length encrypted body. -/
structure LinkObservation (Outer Header Body : Type) where
  outer : Outer
  maskedFlag : Header
  body : Body

/-- A finite ChaCha20 real/ideal sampler. The same `C` is used in both branches to keep every
reduction numerator over the common mass. -/
structure PrfSampler (Word : Type) where
  C : Nat
  real : Fin C → Word
  ideal : Fin C → Word

/-- Ideal pads are uniform under shifts by the frame's mask operation (XOR for bit vectors). This is
the finite random-function/one-time-pad property used only after the corresponding PRF hop. -/
def UniformPad {Word : Type} (P : PrfSampler Word) (mask : Word → Word → Word) : Prop :=
  ∀ (t : Word) (G : Word → Nat),
    qsum P.C (fun j => G (mask (P.ideal j) t)) = qsum P.C (fun j => G (P.ideal j))

/-- Hybrid index: `0` all real, `1` ideal header, `2` ideal header/body, `3` all ideal. -/
def framePad {Word : Type} (P : PrfSampler Word) (idealAt : Nat) (step : Nat) (j : Fin P.C) : Word :=
  if idealAt ≤ step then P.ideal j else P.real j

/-- Four explicit games over complete header/body/outer values. Each has three independent PRF coins;
outer re-encryption, body and header pads are replaced in separate hops. -/
def frameCount {Header Body Outer : Type}
    (PH : PrfSampler Header) (PB : PrfSampler Body) (PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain : FramePlain Header Body)
    (hybrid : Nat) : Nat :=
  qsum PH.C fun h => qsum PB.C fun b => qsum PO.C fun o =>
    let outer := framePad PO 3 hybrid o
    let maskedFlag := maskH (framePad PH 1 hybrid h) plain.flag
    let body := maskB (framePad PB 2 hybrid b) plain.payload
    if A ⟨outer, maskedFlag, body⟩ then 1 else 0

/-- Generic one-component PRF advantage. -/
def prfReal {Word : Type} (P : PrfSampler Word) (B : Word → Nat) : Nat := qsum P.C fun j => B (P.real j)
def prfIdeal {Word : Type} (P : PrfSampler Word) (B : Word → Nat) : Nat := qsum P.C fun j => B (P.ideal j)
def prfAdv {Word : Type} (P : PrfSampler Word) (B : Word → Nat) : Nat :=
  natAbsDiff (prfReal P B) (prfIdeal P B)

/-- Explicit reduction for the inner-header ChaCha20 hop. -/
def headerReduction {Header Body Outer : Type}
    (_PH : PrfSampler Header) (PB : PrfSampler Body) (PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain : FramePlain Header Body)
    (pad : Header) : Nat :=
  qsum PB.C fun b => qsum PO.C fun o =>
    if A ⟨PO.real o, maskH pad plain.flag, maskB (PB.real b) plain.payload⟩ then 1 else 0

/-- Explicit reduction for the fixed-length body ChaCha20 hop. -/
def bodyReduction {Header Body Outer : Type}
    (PH : PrfSampler Header) (_PB : PrfSampler Body) (PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain : FramePlain Header Body)
    (pad : Body) : Nat :=
  qsum PH.C fun h => qsum PO.C fun o =>
    if A ⟨PO.real o, maskH (PH.ideal h) plain.flag, maskB pad plain.payload⟩ then 1 else 0

/-- Explicit reduction for the client-link outer re-encryption hop. -/
def outerReduction {Header Body Outer : Type}
    (PH : PrfSampler Header) (PB : PrfSampler Body) (_PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain : FramePlain Header Body)
    (pad : Outer) : Nat :=
  qsum PH.C fun h => qsum PB.C fun b =>
    if A ⟨pad, maskH (PH.ideal h) plain.flag, maskB (PB.ideal b) plain.payload⟩ then 1 else 0

theorem frame_hop_header {Header Body Outer : Type}
    (PH : PrfSampler Header) (PB : PrfSampler Body) (PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain : FramePlain Header Body) :
    natAbsDiff (frameCount PH PB PO maskH maskB A plain 0)
      (frameCount PH PB PO maskH maskB A plain 1) =
      prfAdv PH (headerReduction PH PB PO maskH maskB A plain) := rfl

theorem frame_hop_body {Header Body Outer : Type}
    (PH : PrfSampler Header) (PB : PrfSampler Body) (PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain : FramePlain Header Body) :
    natAbsDiff (frameCount PH PB PO maskH maskB A plain 1)
      (frameCount PH PB PO maskH maskB A plain 2) =
      prfAdv PB (bodyReduction PH PB PO maskH maskB A plain) := by
  unfold frameCount prfAdv prfReal prfIdeal bodyReduction
  simp [framePad]
  congr 1
  · exact qsum_swap_qsum PH.C PB.C _
  · exact qsum_swap_qsum PH.C PB.C _

theorem frame_hop_outer {Header Body Outer : Type}
    (PH : PrfSampler Header) (PB : PrfSampler Body) (PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain : FramePlain Header Body) :
    natAbsDiff (frameCount PH PB PO maskH maskB A plain 2)
      (frameCount PH PB PO maskH maskB A plain 3) =
      prfAdv PO (outerReduction PH PB PO maskH maskB A plain) := by
  unfold frameCount prfAdv prfReal prfIdeal outerReduction
  simp [framePad]
  congr 1
  · exact qsum_rotate_third PH.C PB.C PO.C _
  · exact qsum_rotate_third PH.C PB.C PO.C _

/-- Ideal header and body pads erase the complete kind-dependent fields by two triangular shifts. -/
theorem frame_ideal_world_independent {Header Body Outer : Type}
    (PH : PrfSampler Header) (PB : PrfSampler Body) (PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain : FramePlain Header Body)
    (hH : UniformPad PH maskH) (hB : UniformPad PB maskB) :
    frameCount PH PB PO maskH maskB A plain 3 =
      qsum PH.C (fun h => qsum PB.C fun b => qsum PO.C fun o =>
        if A ⟨PO.ideal o, PH.ideal h, PB.ideal b⟩ then 1 else 0) := by
  unfold frameCount
  simp [framePad]
  refine (hH plain.flag (fun masked => qsum PB.C fun b => qsum PO.C fun o =>
    if A ⟨PO.ideal o, masked, maskB (PB.ideal b) plain.payload⟩ then 1 else 0)).trans ?_
  apply qsum_congr
  intro h
  exact hB plain.payload (fun b => qsum PO.C fun o =>
    if A ⟨PO.ideal o, PH.ideal h, b⟩ then 1 else 0)

/-- One world's three-hop bound, kept separate to avoid elaborating a large arithmetic goal. -/
theorem frame_world_bound {Header Body Outer : Type}
    (PH : PrfSampler Header) (PB : PrfSampler Body) (PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain : FramePlain Header Body) :
    natAbsDiff (frameCount PH PB PO maskH maskB A plain 0)
      (frameCount PH PB PO maskH maskB A plain 3) ≤
      prfAdv PH (headerReduction PH PB PO maskH maskB A plain) +
        prfAdv PB (bodyReduction PH PB PO maskH maskB A plain) +
        prfAdv PO (outerReduction PH PB PO maskH maskB A plain) := by
  have h0 := natAbsDiff_triangle (frameCount PH PB PO maskH maskB A plain 0)
    (frameCount PH PB PO maskH maskB A plain 1) (frameCount PH PB PO maskH maskB A plain 3)
  have h1 := natAbsDiff_triangle (frameCount PH PB PO maskH maskB A plain 1)
    (frameCount PH PB PO maskH maskB A plain 2) (frameCount PH PB PO maskH maskB A plain 3)
  rw [frame_hop_header] at h0
  rw [frame_hop_body] at h1
  rw [frame_hop_outer] at h1
  have h := Nat.add_le_add_left h1 (prfAdv PH (headerReduction PH PB PO maskH maskB A plain))
  exact Nat.le_trans h0 (by simpa only [Nat.add_assoc] using h)

/-- **DRGBLND1 two-link decorrelation.** Against an observer of both client→ingress and
ingress→egress links, real-data versus cover distinguishing is bounded by the three explicit
ChaCha20 reductions in each world. Fixed `pad_to + 28` wire length is part of the model: only
same-type/same-length header and body values enter the observation. -/
theorem drgblnd1_link_decorrelation {Header Body Outer : Type}
    (PH : PrfSampler Header) (PB : PrfSampler Body) (PO : PrfSampler Outer)
    (maskH : Header → Header → Header) (maskB : Body → Body → Body)
    (A : LinkObservation Outer Header Body → Bool) (plain₀ plain₁ : FramePlain Header Body)
    (hH : UniformPad PH maskH) (hB : UniformPad PB maskB) :
    natAbsDiff (frameCount PH PB PO maskH maskB A plain₀ 0)
      (frameCount PH PB PO maskH maskB A plain₁ 0) ≤
      (prfAdv PH (headerReduction PH PB PO maskH maskB A plain₀) +
        prfAdv PB (bodyReduction PH PB PO maskH maskB A plain₀) +
        prfAdv PO (outerReduction PH PB PO maskH maskB A plain₀)) +
      (prfAdv PH (headerReduction PH PB PO maskH maskB A plain₁) +
        prfAdv PB (bodyReduction PH PB PO maskH maskB A plain₁) +
        prfAdv PO (outerReduction PH PB PO maskH maskB A plain₁)) := by
  have hb0 := frame_world_bound PH PB PO maskH maskB A plain₀
  have hb1 := frame_world_bound PH PB PO maskH maskB A plain₁
  have hi := frame_ideal_world_independent PH PB PO maskH maskB A plain₀ hH hB
  have hi' := frame_ideal_world_independent PH PB PO maskH maskB A plain₁ hH hB
  have hideal : frameCount PH PB PO maskH maskB A plain₀ 3 =
      frameCount PH PB PO maskH maskB A plain₁ 3 := hi.trans hi'.symm
  have htri := natAbsDiff_triangle (frameCount PH PB PO maskH maskB A plain₀ 0)
    (frameCount PH PB PO maskH maskB A plain₀ 3) (frameCount PH PB PO maskH maskB A plain₁ 0)
  have hsecond : natAbsDiff (frameCount PH PB PO maskH maskB A plain₀ 3)
      (frameCount PH PB PO maskH maskB A plain₁ 0) ≤
      prfAdv PH (headerReduction PH PB PO maskH maskB A plain₁) +
        prfAdv PB (bodyReduction PH PB PO maskH maskB A plain₁) +
        prfAdv PO (outerReduction PH PB PO maskH maskB A plain₁) := by
    rw [natAbsDiff_comm, hideal]
    exact hb1
  exact Nat.le_trans htri (Nat.add_le_add hb0 hsecond)

/-- Bit-vector mask used by the deployed header/body model. -/
def bitwiseMask {n : Nat} (x y : BitVec n) : BitVec n := x ^^^ y

/-- **Full bitwise DRGBLND1 game.** The header is all `12 * 8 = 96` bits, and the fixed-length body
and outer ciphertext have arbitrary bit widths. This is the complete bit-vector version of the
three-hop bound, not merely a Boolean flag observation. -/
theorem drgblnd1_bitwise_link_decorrelation {outerBits bodyBits : Nat}
    (PH : PrfSampler (BitVec 96)) (PB : PrfSampler (BitVec bodyBits))
    (PO : PrfSampler (BitVec outerBits))
    (A : LinkObservation (BitVec outerBits) (BitVec 96) (BitVec bodyBits) → Bool)
    (plain₀ plain₁ : FramePlain (BitVec 96) (BitVec bodyBits))
    (hH : UniformPad PH bitwiseMask) (hB : UniformPad PB bitwiseMask) :
    natAbsDiff (frameCount PH PB PO bitwiseMask bitwiseMask A plain₀ 0)
      (frameCount PH PB PO bitwiseMask bitwiseMask A plain₁ 0) ≤
      (prfAdv PH (headerReduction PH PB PO bitwiseMask bitwiseMask A plain₀) +
        prfAdv PB (bodyReduction PH PB PO bitwiseMask bitwiseMask A plain₀) +
        prfAdv PO (outerReduction PH PB PO bitwiseMask bitwiseMask A plain₀)) +
      (prfAdv PH (headerReduction PH PB PO bitwiseMask bitwiseMask A plain₁) +
        prfAdv PB (bodyReduction PH PB PO bitwiseMask bitwiseMask A plain₁) +
        prfAdv PO (outerReduction PH PB PO bitwiseMask bitwiseMask A plain₁)) :=
  drgblnd1_link_decorrelation PH PB PO bitwiseMask bitwiseMask A plain₀ plain₁ hH hB

/-- Concrete Boolean data/cover corollary. -/
theorem drgblnd1_real_data_vs_cover (PH PB PO : PrfSampler Bool)
    (A : LinkObservation Bool Bool Bool → Bool)
    (payload : Bool) (hH : UniformPad PH xor) (hB : UniformPad PB xor) :
    natAbsDiff (frameCount PH PB PO xor xor A (dataFrame payload) 0)
      (frameCount PH PB PO xor xor A coverFrame 0) ≤
      (prfAdv PH (headerReduction PH PB PO xor xor A (dataFrame payload)) +
        prfAdv PB (bodyReduction PH PB PO xor xor A (dataFrame payload)) +
        prfAdv PO (outerReduction PH PB PO xor xor A (dataFrame payload))) +
      (prfAdv PH (headerReduction PH PB PO xor xor A coverFrame) +
        prfAdv PB (bodyReduction PH PB PO xor xor A coverFrame) +
        prfAdv PO (outerReduction PH PB PO xor xor A coverFrame)) :=
  drgblnd1_link_decorrelation PH PB PO xor xor A (dataFrame payload) coverFrame hH hB

/-- Unmasked header observation: the body and outer values are irrelevant to this distinguisher. -/
def unmaskedFrameCount (PH PB PO : PrfSampler Bool) (plain : FramePlain Bool Bool) : Nat :=
  qsum PH.C fun _h => qsum PB.C fun _b => qsum PO.C fun _o => if plain.flag then 1 else 0

/-- **`#tooth` pre-BS-3 unmasked `FLAG_COVER` AAD.** The adversary reads the cover flag directly:
zero accepting coins for a data frame and the full coin mass for cover. Thus its normalized advantage
is exactly one (for non-empty coin spaces), not merely a PRF/query bound. -/
theorem tooth_unmasked_flag_cover_aad_advantage_one (PH PB PO : PrfSampler Bool) :
    unmaskedFrameCount PH PB PO (dataFrame false) = 0 ∧
    unmaskedFrameCount PH PB PO coverFrame = PH.C * (PB.C * PO.C) ∧
    natAbsDiff (unmaskedFrameCount PH PB PO (dataFrame false))
      (unmaskedFrameCount PH PB PO coverFrame) = PH.C * (PB.C * PO.C) := by
  have h0 : unmaskedFrameCount PH PB PO (dataFrame false) = 0 := by
    unfold unmaskedFrameCount
    rw [qsum_eq_zero]
    intro h; rw [qsum_eq_zero]
    intro b; rw [qsum_eq_zero]
    intro o; rfl
  have h1 : unmaskedFrameCount PH PB PO coverFrame = PH.C * (PB.C * PO.C) := by
    unfold unmaskedFrameCount
    rw [qsum_eq_const PH.C (PB.C * PO.C)]
    intro h
    rw [qsum_eq_const PB.C PO.C]
    intro b
    rw [qsum_eq_const PO.C 1, Nat.mul_one]
    intro o; rfl
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  unfold natAbsDiff
  omega

/-- The ideal uniformity hypotheses are inhabited by the uniform one-bit sampler. -/
def boolPad : PrfSampler Bool := ⟨2, boolSampler, boolSampler⟩

theorem uniformBoolPad_boolPad : UniformPad boolPad xor := by
  intro t G
  cases t <;> simp [boolPad, boolSampler, qsum, xor] <;> omega

end DragonsBreath.OnionHybridKemGame

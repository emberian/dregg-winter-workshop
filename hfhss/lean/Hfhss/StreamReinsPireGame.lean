import Dsig.Prelude.CountingGame

/-!
# StreamReinsPIRe session privacy: adaptive multi-query IND-CPA by two game hops

A `StreamReinsPIRe` session is a `KskUpload` followed by `Q` packed RLWE queries:

* the client draws a long-term key `s_ksk` and a leveled ephemeral query key `s_query`;
* `KskUpload` is the key-switching key `(A_k, A_k·s_ksk + e_k + g·s_query)`: the query key
  encrypted under the long-term key;
* query `i` is `(A_i, A_i·s_query + e_i + Δ·m_i)` for a plaintext `m_i` the adversary picks
  *adaptively*, after it has seen `KskUpload` and every earlier query.

`indCount A b` counts the coins on which the adversary `A` outputs `1` in world `b` (the
left-or-right game: query `i` encrypts the left or the right plaintext of the pair `A` chose).
All games below draw from one coin space, so every count is a numerator over the same
denominator `M = Cs · Cq · Cs · Ca · Cq^Q`, and an advantage is a `natAbsDiff` of two counts.

`stream_reins_pire_ind_cpa_two_hop`:
`Adv_IND(A) ≤ Σ_b (Adv_RLWE_Ksk(ksk_reduction A b) + Adv_RLWE_Q(query_reduction A b))`.

Teeth (both advantage `1`, i.e. numerator equal to the full mass):
* `tooth_reused_A_e_distinguishes`: two queries that reuse one `(A, e)` publish
  `B_1 − B_0 = Δ·(m_1 − m_0)`, which a two-query adversary reads off on every coin.
* `tooth_noiseless_circular_ksk_recovers_key`: a `KskUpload` with `s_ksk = s_query` and no noise
  is `(A_k, (A_k + g)·s)`; dividing recovers `s` and decrypts query `0` on every coin.
-/

namespace Hfhss.StreamReinsPireGame

open Dsig.Prelude.CountingGame

set_option autoImplicit false

/-! ## 1. Finite uniform sum helpers -/

theorem qsum_const_zero (n : Nat) : qsum n (fun _ => 0) = 0 := by
  simp [qsum_const]

theorem qsum_eq_zero (n : Nat) (f : Fin n → Nat) (h : ∀ i, f i = 0) : qsum n f = 0 := by
  rw [show f = fun _ => 0 from funext h]; exact qsum_const_zero n

theorem qsum_eq_const (n c : Nat) (f : Fin n → Nat) (h : ∀ i, f i = c) : qsum n f = n * c := by
  rw [show f = fun _ => c from funext h]; exact qsum_const n c

/-- A finite sum commutes with any additive functional (Fubini for finite uniform sums). -/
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

/-! ## 2. Vectors of per-query coins -/

/-- Sum over the `Q`-vectors of per-query coins drawn from `coin : Fin C → X`, as lists. -/
def vsum {X : Type} (C : Nat) (coin : Fin C → X) : (Q : Nat) → (List X → Nat) → Nat
  | 0, g => g []
  | Q + 1, g => qsum C (fun j => vsum C coin Q (fun v => g (coin j :: v)))

theorem vsum_add {X : Type} (C : Nat) (coin : Fin C → X) :
    ∀ (Q : Nat) (f g : List X → Nat),
      vsum C coin Q (fun v => f v + g v) = vsum C coin Q f + vsum C coin Q g
  | 0, _, _ => rfl
  | Q + 1, f, g => by
    show qsum C (fun j => vsum C coin Q (fun v => f (coin j :: v) + g (coin j :: v))) =
      qsum C (fun j => vsum C coin Q (fun v => f (coin j :: v))) +
        qsum C (fun j => vsum C coin Q (fun v => g (coin j :: v)))
    rw [← qsum_add]
    congr 1
    funext j
    exact vsum_add C coin Q (fun v => f (coin j :: v)) (fun v => g (coin j :: v))

theorem vsum_zero {X : Type} (C : Nat) (coin : Fin C → X) :
    ∀ Q : Nat, vsum C coin Q (fun _ => 0) = 0
  | 0 => rfl
  | Q + 1 => by
    show qsum C (fun _ => vsum C coin Q (fun _ => 0)) = 0
    rw [vsum_zero C coin Q, qsum_const_zero]

theorem qsum_swap_vsum {X : Type} (n C : Nat) (coin : Fin C → X) (Q : Nat)
    (F : Fin n → List X → Nat) :
    qsum n (fun i => vsum C coin Q (fun v => F i v)) =
      vsum C coin Q (fun v => qsum n (fun i => F i v)) :=
  qsum_swap (vsum C coin Q) (vsum_add C coin Q) (vsum_zero C coin Q) n F

/-! ## 3. The session, the RLWE games and the adversary -/

section Session

variable {R M : Type} [Add R] [Mul R]

/-- One coin of an RLWE sample: the public `A`, the noise `e`, and the uniform `u` an ideal
    sample uses instead of `A·s + e`. -/
abbrev SampleCoin (R : Type) := R × R × R

/-- The real sample `(A, A·s + e)` under key `s`. -/
def realSample (s : R) (c : SampleCoin R) : R × R := (c.1, c.1 * s + c.2.1)

/-- The ideal sample `(A, u)`. -/
def idealSample (c : SampleCoin R) : R × R := (c.1, c.2.2)

/-- The sample coin with its uniform part moved by `t`. -/
def shiftU (t : R) (c : SampleCoin R) : SampleCoin R := (c.1, c.2.1, c.2.2 + t)

/-- What uniformity of `u` means here: moving it by any fixed `t` does not change any count. -/
def UniformShift (Cq : Nat) (qc : Fin Cq → SampleCoin R) : Prop :=
  ∀ (t : R) (G : SampleCoin R → Nat), qsum Cq (fun j => G (shiftU t (qc j))) = qsum Cq (fun j => G (qc j))

/-- An adaptive IND-CPA adversary with `Ca` coins. -/
structure Adversary (R M : Type) (Ca : Nat) where
  choose : Fin Ca → R × R → List (R × R) → M × M
  guess : Fin Ca → R × R → List (R × R) → Bool

/-- The parameters of a session. -/
structure Params (R M : Type) where
  Cs : Nat
  sec : Fin Cs → R
  Cq : Nat
  qc : Fin Cq → SampleCoin R
  gadget : R
  encode : M → R

def pick {M : Type} (b : Bool) (mm : M × M) : M := if b then mm.2 else mm.1

def runQueries {Ca : Nat} (P : Params R M) (A : Adversary R M Ca) (ρ : Fin Ca) (ksk : R × R)
    (b : Bool) : List (R × R) → List (R × R) → List (R × R)
  | [], prev => prev
  | (a, y) :: rest, prev =>
    runQueries P A ρ ksk b rest (prev ++ [(a, y + P.encode (pick b (A.choose ρ ksk prev)))])

def accepts {Ca : Nat} (P : Params R M) (A : Adversary R M Ca) (ρ : Fin Ca) (b : Bool)
    (ksk : R × R) (ys : List (R × R)) : Nat :=
  if A.guess ρ ksk (runQueries P A ρ ksk b ys []) then 1 else 0

def kskOf (P : Params R M) (p : R × R) (sQuery : R) : R × R := (p.1, p.2 + P.gadget * sQuery)

variable {Ca : Nat}

def indCount (P : Params R M) (Q : Nat) (A : Adversary R M Ca) (b : Bool) : Nat :=
  qsum P.Cs fun sk => qsum P.Cq fun kc => qsum P.Cs fun sq => qsum Ca fun ρ =>
    vsum P.Cq P.qc Q fun v =>
      accepts P A ρ b (kskOf P (realSample (P.sec sk) (P.qc kc)) (P.sec sq)) (v.map (realSample (P.sec sq)))

def indAdv (P : Params R M) (Q : Nat) (A : Adversary R M Ca) : Nat :=
  natAbsDiff (indCount P Q A false) (indCount P Q A true)

def hybrid1 (P : Params R M) (Q : Nat) (A : Adversary R M Ca) (b : Bool) : Nat :=
  qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum P.Cs fun sq => qsum Ca fun ρ =>
    vsum P.Cq P.qc Q fun v => accepts P A ρ b (idealSample (P.qc kc)) (v.map (realSample (P.sec sq)))

def hybrid2 (P : Params R M) (Q : Nat) (A : Adversary R M Ca) (b : Bool) : Nat :=
  qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum P.Cs fun _sq => qsum Ca fun ρ =>
    vsum P.Cq P.qc Q fun v => accepts P A ρ b (idealSample (P.qc kc)) (v.map idealSample)

def rlwe1Real (P : Params R M) (B : R × R → Nat) : Nat :=
  qsum P.Cs fun i => qsum P.Cq fun j => B (realSample (P.sec i) (P.qc j))

def rlwe1Ideal (P : Params R M) (B : R × R → Nat) : Nat :=
  qsum P.Cs fun _i => qsum P.Cq fun j => B (idealSample (P.qc j))

def rlwe1Adv (P : Params R M) (B : R × R → Nat) : Nat := natAbsDiff (rlwe1Real P B) (rlwe1Ideal P B)

def rlweQReal (P : Params R M) (Q : Nat) (B : List (R × R) → Nat) : Nat :=
  qsum P.Cs fun i => vsum P.Cq P.qc Q fun v => B (v.map (realSample (P.sec i)))

def rlweQIdeal (P : Params R M) (Q : Nat) (B : List (R × R) → Nat) : Nat :=
  qsum P.Cs fun _i => vsum P.Cq P.qc Q fun v => B (v.map idealSample)

def rlweQAdv (P : Params R M) (Q : Nat) (B : List (R × R) → Nat) : Nat :=
  natAbsDiff (rlweQReal P Q B) (rlweQIdeal P Q B)

def ksk_reduction (P : Params R M) (Q : Nat) (A : Adversary R M Ca) (b : Bool) (p : R × R) : Nat :=
  qsum P.Cs fun sq => qsum Ca fun ρ => vsum P.Cq P.qc Q fun v =>
    accepts P A ρ b (kskOf P p (P.sec sq)) (v.map (realSample (P.sec sq)))

def query_reduction (P : Params R M) (A : Adversary R M Ca) (b : Bool) (ys : List (R × R)) : Nat :=
  qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) ys

/-! ## 4. The hops -/

theorem real_eq_ksk_game_real (P : Params R M) (Q : Nat) (A : Adversary R M Ca) (b : Bool) :
    indCount P Q A b = rlwe1Real P (ksk_reduction P Q A b) := rfl

theorem ksk_game_ideal_eq_hybrid1 (P : Params R M) (Q : Nat) (A : Adversary R M Ca) (b : Bool)
    (hU : UniformShift P.Cq P.qc) :
    rlwe1Ideal P (ksk_reduction P Q A b) = hybrid1 P Q A b := by
  unfold rlwe1Ideal ksk_reduction hybrid1
  congr 1
  funext _sk
  rw [qsum_swap_qsum]
  conv => rhs; rw [qsum_swap_qsum]
  congr 1
  funext sq
  exact hU (P.gadget * P.sec sq) (fun c => qsum Ca fun ρ => vsum P.Cq P.qc Q fun v =>
    accepts P A ρ b (idealSample c) (v.map (realSample (P.sec sq))))

theorem hybrid1_eq_query_game_real (P : Params R M) (Q : Nat) (A : Adversary R M Ca) (b : Bool) :
    hybrid1 P Q A b = rlweQReal P Q (query_reduction P A b) := by
  unfold hybrid1 rlweQReal query_reduction
  have e1 : (qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum P.Cs fun sq => qsum Ca fun ρ =>
      vsum P.Cq P.qc Q fun v => accepts P A ρ b (idealSample (P.qc kc)) (v.map (realSample (P.sec sq)))) =
      (qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum P.Cs fun sq => vsum P.Cq P.qc Q fun v =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map (realSample (P.sec sq)))) := by
    congr 1; funext _sk; congr 1; funext kc; congr 1; funext sq
    exact qsum_swap_vsum Ca P.Cq P.qc Q _
  have e2 : (qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum P.Cs fun sq => vsum P.Cq P.qc Q fun v =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map (realSample (P.sec sq)))) =
      (qsum P.Cs fun _sk => qsum P.Cs fun sq => vsum P.Cq P.qc Q fun v => qsum P.Cq fun kc =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map (realSample (P.sec sq)))) := by
    congr 1; funext _sk
    rw [qsum_swap_qsum]
    congr 1; funext sq
    exact qsum_swap_vsum P.Cq P.Cq P.qc Q _
  have e3 : (qsum P.Cs fun _sk => qsum P.Cs fun sq => vsum P.Cq P.qc Q fun v => qsum P.Cq fun kc =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map (realSample (P.sec sq)))) =
      (qsum P.Cs fun sq => vsum P.Cq P.qc Q fun v => qsum P.Cs fun _sk => qsum P.Cq fun kc =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map (realSample (P.sec sq)))) := by
    rw [qsum_swap_qsum]
    congr 1; funext sq
    exact qsum_swap_vsum P.Cs P.Cq P.qc Q _
  rw [e1, e2, e3]

omit [Mul R] in
theorem query_game_ideal_eq_hybrid2 (P : Params R M) (Q : Nat) (A : Adversary R M Ca) (b : Bool) :
    rlweQIdeal P Q (query_reduction P A b) = hybrid2 P Q A b := by
  unfold hybrid2 rlweQIdeal query_reduction
  have e1 : (qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum P.Cs fun _sq => qsum Ca fun ρ =>
      vsum P.Cq P.qc Q fun v => accepts P A ρ b (idealSample (P.qc kc)) (v.map idealSample)) =
      (qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum P.Cs fun _sq => vsum P.Cq P.qc Q fun v =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map idealSample)) := by
    congr 1; funext _sk; congr 1; funext kc; congr 1; funext _sq
    exact qsum_swap_vsum Ca P.Cq P.qc Q _
  have e2 : (qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum P.Cs fun _sq => vsum P.Cq P.qc Q fun v =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map idealSample)) =
      (qsum P.Cs fun _sk => qsum P.Cs fun _sq => vsum P.Cq P.qc Q fun v => qsum P.Cq fun kc =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map idealSample)) := by
    congr 1; funext _sk
    rw [qsum_swap_qsum]
    congr 1; funext _sq
    exact qsum_swap_vsum P.Cq P.Cq P.qc Q _
  have e3 : (qsum P.Cs fun _sk => qsum P.Cs fun _sq => vsum P.Cq P.qc Q fun v => qsum P.Cq fun kc =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map idealSample)) =
      (qsum P.Cs fun _sq => vsum P.Cq P.qc Q fun v => qsum P.Cs fun _sk => qsum P.Cq fun kc =>
        qsum Ca fun ρ => accepts P A ρ b (idealSample (P.qc kc)) (v.map idealSample)) := by
    rw [qsum_swap_qsum]
    congr 1; funext _sq
    exact qsum_swap_vsum P.Cs P.Cq P.qc Q _
  rw [e1, e2, e3]

omit [Mul R] in
/-- **Triangular shift.** With uniform pre-ciphertexts, adding the encodings of adaptively
    chosen plaintexts changes no count. -/
theorem uniform_adaptive_queries_absorb_plaintexts (P : Params R M) (A : Adversary R M Ca)
    (ρ : Fin Ca) (ksk : R × R) (b : Bool) (hU : UniformShift P.Cq P.qc) :
    ∀ (Q : Nat) (prev : List (R × R)) (G : List (R × R) → Nat),
      vsum P.Cq P.qc Q (fun v => G (runQueries P A ρ ksk b (v.map idealSample) prev)) =
        vsum P.Cq P.qc Q (fun v => G (prev ++ v.map idealSample))
  | 0, prev, G => by simp [vsum, runQueries]
  | Q + 1, prev, G => by
    show qsum P.Cq (fun j => vsum P.Cq P.qc Q (fun v =>
        G (runQueries P A ρ ksk b ((P.qc j :: v).map idealSample) prev))) =
      qsum P.Cq (fun j => vsum P.Cq P.qc Q (fun v => G (prev ++ (P.qc j :: v).map idealSample)))
    let t := P.encode (pick b (A.choose ρ ksk prev))
    have step : ∀ j, vsum P.Cq P.qc Q (fun v =>
        G (runQueries P A ρ ksk b ((P.qc j :: v).map idealSample) prev)) =
        (fun c => vsum P.Cq P.qc Q (fun v => G ((prev ++ [idealSample c]) ++ v.map idealSample)))
          (shiftU t (P.qc j)) := by
      intro j
      show vsum P.Cq P.qc Q (fun v => G (runQueries P A ρ ksk b (v.map idealSample)
          (prev ++ [((P.qc j).1, (P.qc j).2.2 + t)]))) = _
      rw [uniform_adaptive_queries_absorb_plaintexts P A ρ ksk b hU Q]
      rfl
    rw [show (fun j => vsum P.Cq P.qc Q (fun v =>
        G (runQueries P A ρ ksk b ((P.qc j :: v).map idealSample) prev))) =
        (fun j => (fun c => vsum P.Cq P.qc Q (fun v => G ((prev ++ [idealSample c]) ++ v.map idealSample)))
          (shiftU t (P.qc j))) from funext step]
    refine (hU t (fun c => vsum P.Cq P.qc Q (fun v =>
      G ((prev ++ [idealSample c]) ++ v.map idealSample)))).trans ?_
    congr 1; funext j
    simp [List.append_assoc]

omit [Mul R] in
theorem hybrid2_world_independent (P : Params R M) (Q : Nat) (A : Adversary R M Ca)
    (hU : UniformShift P.Cq P.qc) (b : Bool) :
    hybrid2 P Q A b =
      qsum P.Cs fun _sk => qsum P.Cq fun kc => qsum P.Cs fun _sq => qsum Ca fun ρ =>
        vsum P.Cq P.qc Q fun v =>
          if A.guess ρ (idealSample (P.qc kc)) (v.map idealSample) then 1 else 0 := by
  unfold hybrid2 accepts
  congr 1; funext _sk; congr 1; funext kc; congr 1; funext _sq; congr 1; funext ρ
  have h := uniform_adaptive_queries_absorb_plaintexts P A ρ (idealSample (P.qc kc)) b hU Q []
    (fun tr => if A.guess ρ (idealSample (P.qc kc)) tr then 1 else 0)
  simpa using h

/-- **`StreamReinsPIRe` session privacy, two hops.** -/
theorem stream_reins_pire_ind_cpa_two_hop (P : Params R M) (Q : Nat) (A : Adversary R M Ca)
    (hU : UniformShift P.Cq P.qc) :
    indAdv P Q A ≤
      rlwe1Adv P (ksk_reduction P Q A false) + rlweQAdv P Q (query_reduction P A false) +
      (rlwe1Adv P (ksk_reduction P Q A true) + rlweQAdv P Q (query_reduction P A true)) := by
  unfold indAdv rlwe1Adv rlweQAdv
  rw [real_eq_ksk_game_real P Q A false, real_eq_ksk_game_real P Q A true,
    ksk_game_ideal_eq_hybrid1 P Q A false hU, ksk_game_ideal_eq_hybrid1 P Q A true hU,
    ← hybrid1_eq_query_game_real P Q A false, ← hybrid1_eq_query_game_real P Q A true,
    query_game_ideal_eq_hybrid2 P Q A false, query_game_ideal_eq_hybrid2 P Q A true,
    hybrid2_world_independent P Q A hU false, hybrid2_world_independent P Q A hU true]
  unfold natAbsDiff
  omega

/-- **Break witness.** -/
theorem stream_reins_pire_break_witness (P : Params R M) (Q : Nat) (A : Adversary R M Ca)
    (hU : UniformShift P.Cq P.qc) (hA : 0 < indAdv P Q A) :
    0 < rlwe1Adv P (ksk_reduction P Q A false) ∨ 0 < rlweQAdv P Q (query_reduction P A false) ∨
      0 < rlwe1Adv P (ksk_reduction P Q A true) ∨ 0 < rlweQAdv P Q (query_reduction P A true) := by
  have h := stream_reins_pire_ind_cpa_two_hop P Q A hU
  omega

theorem stream_reins_pire_ind_cpa_eps (P : Params R M) (Q : Nat) (A : Adversary R M Ca)
    (hU : UniformShift P.Cq P.qc) (ε₁ εQ : Nat)
    (h1 : ∀ B, rlwe1Adv P B ≤ ε₁) (hQ : ∀ B, rlweQAdv P Q B ≤ εQ) :
    indAdv P Q A ≤ 2 * (ε₁ + εQ) := by
  have h := stream_reins_pire_ind_cpa_two_hop P Q A hU
  have a := h1 (ksk_reduction P Q A false)
  have c := h1 (ksk_reduction P Q A true)
  have d := hQ (query_reduction P A false)
  have e := hQ (query_reduction P A true)
  omega

end Session

/-! ## 5. Satisfiability witness for `UniformShift` -/

def fin2Coin : Fin 2 → SampleCoin (Fin 2) := fun j => (0, 0, j)

theorem uniformShift_fin2 : UniformShift 2 fin2Coin := by
  intro t G
  match t with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    show qsum 0 _ + G (0, 0, (0 : Fin 2) + 1) + G (0, 0, (1 : Fin 2) + 1) =
      qsum 0 _ + G (0, 0, 0) + G (0, 0, 1)
    have h0 : ((0 : Fin 2) + 1) = 1 := rfl
    have h1 : ((1 : Fin 2) + 1) = 0 := rfl
    rw [h0, h1]
    simp only [qsum]
    omega

/-! ## 6. Teeth -/

def reusedQueries (s : Int) (c : SampleCoin Int) (x0 x1 : Int) : List (Int × Int) :=
  [(c.1, c.1 * s + c.2.1 + x0), (c.1, c.1 * s + c.2.1 + x1)]

def reusedGuess : List (Int × Int) → Bool
  | [(_, b0), (_, b1)] => decide (b1 - b0 ≠ 0)
  | _ => false

def reusedCount (Cs : Nat) (sec : Fin Cs → Int) (Cq : Nat) (qc : Fin Cq → SampleCoin Int)
    (encode : Int → Int) (x y : Int) (b : Bool) : Nat :=
  qsum Cs fun i => qsum Cq fun j =>
    if reusedGuess (reusedQueries (sec i) (qc j) (encode x) (encode (if b then y else x))) then 1 else 0

theorem tooth_reused_A_e_distinguishes (Cs : Nat) (sec : Fin Cs → Int) (Cq : Nat)
    (qc : Fin Cq → SampleCoin Int) (encode : Int → Int) (x y : Int) (hxy : encode x ≠ encode y) :
    reusedCount Cs sec Cq qc encode x y false = 0 ∧
      reusedCount Cs sec Cq qc encode x y true = Cs * Cq ∧
      natAbsDiff (reusedCount Cs sec Cq qc encode x y false)
        (reusedCount Cs sec Cq qc encode x y true) = Cs * Cq := by
  have hf : ∀ i j, reusedGuess (reusedQueries (sec i) (qc j) (encode x) (encode x)) = false := by
    intro i j
    simp [reusedGuess, reusedQueries]
  have ht : ∀ i j, reusedGuess (reusedQueries (sec i) (qc j) (encode x) (encode y)) = true := by
    intro i j
    simp only [reusedGuess, reusedQueries, decide_eq_true_eq]
    generalize (qc j).1 * sec i = z
    omega
  have c0 : reusedCount Cs sec Cq qc encode x y false = 0 := by
    apply qsum_eq_zero; intro i; apply qsum_eq_zero; intro j
    simp [hf i j]
  have c1 : reusedCount Cs sec Cq qc encode x y true = Cs * Cq := by
    rw [reusedCount, qsum_eq_const Cs Cq]
    intro i
    rw [qsum_eq_const Cq 1, Nat.mul_one]
    intro j
    simp [ht i j]
  refine ⟨c0, c1, ?_⟩
  rw [c0, c1]; unfold natAbsDiff; omega

def circularKsk (s g : Int) (kc : SampleCoin Int) : Int × Int := (kc.1, kc.1 * s + g * s)

def circularQuery (s Δ : Int) (c : SampleCoin Int) (m : Int) : Int × Int := (c.1, c.1 * s + c.2.1 + Δ * m)

def circularGuess (g Δ : Int) (ksk q : Int × Int) : Bool :=
  let s := ksk.2 / (ksk.1 + g)
  decide (Δ ≤ 2 * (q.2 - q.1 * s))

def circularCount (Cs : Nat) (sec : Fin Cs → Int) (Cq : Nat) (qc : Fin Cq → SampleCoin Int)
    (g Δ : Int) (b : Bool) : Nat :=
  qsum Cs fun i => qsum Cq fun kc => qsum Cq fun j =>
    if circularGuess g Δ (circularKsk (sec i) g (qc kc)) (circularQuery (sec i) Δ (qc j) (if b then 1 else 0))
    then 1 else 0

theorem tooth_noiseless_circular_ksk_recovers_key (Cs : Nat) (sec : Fin Cs → Int) (Cq : Nat)
    (qc : Fin Cq → SampleCoin Int) (g Δ : Int)
    (hInv : ∀ j, (qc j).1 + g ≠ 0) (hNoise : ∀ j, -Δ < 2 * (qc j).2.1 ∧ 2 * (qc j).2.1 < Δ) :
    circularCount Cs sec Cq qc g Δ false = 0 ∧
      circularCount Cs sec Cq qc g Δ true = Cs * (Cq * Cq) ∧
      natAbsDiff (circularCount Cs sec Cq qc g Δ false) (circularCount Cs sec Cq qc g Δ true) =
        Cs * (Cq * Cq) := by
  have recover : ∀ i kc, (circularKsk (sec i) g (qc kc)).2 / ((circularKsk (sec i) g (qc kc)).1 + g) = sec i := by
    intro i kc
    show ((qc kc).1 * sec i + g * sec i) / ((qc kc).1 + g) = sec i
    rw [← Int.add_mul]
    exact Int.mul_ediv_cancel_left (sec i) (hInv kc)
  have guess : ∀ i kc j (b : Bool),
      circularGuess g Δ (circularKsk (sec i) g (qc kc)) (circularQuery (sec i) Δ (qc j) (if b then 1 else 0)) = b := by
    intro i kc j b
    unfold circularGuess
    simp only
    rw [recover i kc]
    have hn := hNoise j
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, circularQuery, decide_eq_false_iff_not]
      generalize (qc j).1 * sec i = z
      omega
    · simp only [↓reduceIte, circularQuery, decide_eq_true_eq]
      generalize (qc j).1 * sec i = z
      omega
  have c0 : circularCount Cs sec Cq qc g Δ false = 0 := by
    apply qsum_eq_zero; intro i; apply qsum_eq_zero; intro kc; apply qsum_eq_zero; intro j
    have h := guess i kc j false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp [h]
  have c1 : circularCount Cs sec Cq qc g Δ true = Cs * (Cq * Cq) := by
    rw [circularCount, qsum_eq_const Cs (Cq * Cq)]
    intro i
    rw [qsum_eq_const Cq Cq]
    intro kc
    rw [qsum_eq_const Cq 1, Nat.mul_one]
    intro j
    have h := guess i kc j true
    simp only [↓reduceIte] at h
    simp [h]
  refine ⟨c0, c1, ?_⟩
  rw [c0, c1]; unfold natAbsDiff; omega

end Hfhss.StreamReinsPireGame

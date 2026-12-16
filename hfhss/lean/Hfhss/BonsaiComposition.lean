import Hfhss.BonsaiTrace
import Hfhss.BonsaiCapacity
import Hfhss.BonsaiReadout

/-!
# A complete malicious transcript in the exact, public-weight, greedy model

Use the same M31 probe tuple for every matrix. Row and column counts can
be padded with zeroes. Each step takes the entire candidate token prefix
and its state, computes one field matrix product, then applies the local
transition (quantization, recurrence, nonlinearities, residual and caches).
The transition is recomputed exactly. A prefix is bound to one graph,
weights, prompt and ordering. The final readout uses the ten-bit certified
coarse head of BonsaiReadout, including monotone conversions and the tie rule.

The fixed claim consists of the WHOLE state stream, every matrix reply, the
coarse readout and all token IDs. An untrusted responder may choose its exact
head openings, send malformed data or refuse after seeing the probes. This
does not let it replace the fixed claim. Verification before exposing any
reaction is essential when probes are private. Commitment binding, correct
decryption, if used, random sampling, implementation agreement and privacy
are not consequences of this ideal arithmetic theorem.

In particular, the trunk arithmetic is *field valued*. To transfer the
theorem to a signed-integer implementation, establish that each physical
dot product decodes uniquely in its checked range and that every local
step uses the agreed rounding and state convention. Neither the Rust code
nor an accelerator or field conversion is verified here. The five-probe
fraction is one statistical error term, not a workload-wide security level.
-/

namespace Hfhss.BonsaiComposition
open Hfhss.BonsaiReadout Hfhss.DarkPouw
open Hfhss.BonsaiTrace

variable {S : Type} {n m k r d v : Nat}

abbrev Probes (v : Nat) := Fin 5 → Fin v → F
abbrev Tokens (m v : Nat) := Fin m → Fin v

/-- n ordered projection sites, m token decisions, r rows padded to the
longest stream, k contracted coordinates, d head input, v output width.
Any narrower projection uses the corresponding prefix of the probe. -/
structure Network (S : Type) (n m k r d v : Nat) where
  initial : Tokens m v → S
  input : Fin n → S → Hfhss.DarkPouw.Mat F r k
  weights : Fin n → Hfhss.DarkPouw.Mat F k v
  localStep : Fin n → S → Hfhss.DarkPouw.Mat F r v → S
  read : S → Fin m → Fin d → Int
  vocab : Fin v → Fin d → Int
  cast : S → Fin m → Fin v → Int → Int
  draw : S → Tokens m v
  headDim : d ≤ 5120
  inputRange : ∀ s i a, -511 ≤ read s i a ∧ read s i a ≤ 511
  weightRange : ∀ j a, -127 ≤ vocab j a ∧ vocab j a ≤ 127
  monotone : ∀ s i j a b, a ≤ b → cast s i j a ≤ cast s i j b
  selector : ∀ s i, Greedy (scores (read s) vocab (cast s) i) (draw s i)

variable (M : Network S n m k r d v)

/-- Trace hashes are unit because actual shared wires appear below.
No claim is made that hashing those wires binds a concrete implementation. -/
def plan : Plan n m S (Fin v) Unit where
  embed := M.initial
  step := fun i state => M.localStep i state (M.input i state * M.weights i)
  batch := fun i state => M.localStep i state (M.input i state * M.weights i)
  boundary := fun _ _ => ()
  head := fun state => (M.draw state, ())

def pins (n : Nat) (a : Tokens m v) : Pins n m (Fin v) Unit :=
  ⟨a, fun _ => (), ()⟩

structure Claim (S : Type) (n m r v : Nat) where
  answer : Tokens m v
  state : Fin (n+1) → S
  reply : Fin n → Hfhss.DarkPouw.Mat F r v
  coarse : Fin m → Fin v → Int

variable (T : Claim S n m r v)

def finalState := T.state (Fin.last n)
def x := M.read (finalState T)
def convert := M.cast (finalState T)
def port (i : Fin n) := M.input i (T.state i.castSucc)

/-- Challenge-independent local equations and range checks. -/
structure LocalChecks : Prop where
  start : T.state 0 = M.initial T.answer
  link : ∀ i, T.state i.succ = M.localStep i (T.state i.castSucc) (T.reply i)
  range : ∀ i j, bounded (T.coarse i j)

def HeadChecks (opens : Fin m → Fin v → Prop) : Prop :=
  ∀ i, Cert (scores (x M T) M.vocab (convert M T) i)
    (lower M.vocab (convert M T) T.coarse i)
    (bounds M.vocab (convert M T) T.coarse i) (T.answer i) (opens i)

def Pass (b : Probes v) : Prop :=
  LocalChecks M T ∧ (∃ opens, HeadChecks M T opens) ∧
  (∀ i, allProbes (freivaldsAccept (port M T i) (M.weights i) (T.reply i)) 5 b = true) ∧
  allProbes (Auth (x M T) M.vocab T.coarse) 5 b = true

/-- Agreement with the causal reference answer is accompanied by agreement
on every proposed boundary, trunk projection and head high-part integer. -/
def Faithful (reference : Tokens m v) : Prop :=
  T.answer = reference ∧ T.state = replay (plan M) reference ∧
  (∀ i, T.reply i = port M T i * M.weights i) ∧
  T.coarse = actual (x M T) M.vocab

private theorem greedy_eq {s : Fin v → Int} {i j : Fin v}
    (a : Greedy s i) (b : Greedy s j) : i = j := by
  have h := a j
  have g := b i
  apply Fin.ext
  unfold Ahead at *
  omega

theorem correct_products (ref : Tokens m v)
    (causal : Causal (plan M)) (honest : Exact (plan M) (pins n ref))
    (localOk : LocalChecks M T) (headOk : ∃ opens, HeadChecks M T opens)
    (products : ∀ i, T.reply i = port M T i * M.weights i)
    (coarse : T.coarse = actual (x M T) M.vocab) :
    Faithful M T ref := by
  have chain : T.state = replay (plan M) T.answer := by
    funext j
    induction j using Fin.induction with
    | zero => exact localOk.start
    | succ i ih =>
      rw [localOk.link, replay_succ, products]
      unfold port
      rw [ih]
      rfl
  obtain ⟨opens, cert⟩ := headOk
  have final : ∀ i, M.draw (finalState T) i = T.answer i := by
    intro i
    have test := cert i
    rw [coarse] at test
    apply greedy_eq (M.selector _ _)
    exact test _ (reveal_box _ _ _ (inside_head (x M T) M.vocab (convert M T)
      (M.monotone (finalState T)) i) (opens i))
  have fixed : Exact (plan M) (pins n T.answer) := by
    refine ⟨fun _ => rfl, ?_, rfl⟩
    change ∀ i, M.draw (replay (plan M) T.answer (Fin.last n)) i = T.answer i
    rw [← chain]
    exact final
  have agree : T.answer = ref := exact_unique_answer _ _ _ causal fixed honest
  exact ⟨agree, by rw [chain, agree], products, coarse⟩

/-- A range-checked wrong signed readout entry gives a genuine field error. -/
theorem head_error (ok : LocalChecks M T)
    (bad : T.coarse ≠ actual (x M T) M.vocab) :
    ∃ i j, C T.coarse i j ≠ (A (x M T) * B M.vocab) i j := by
  apply Classical.byContradiction
  intro none
  apply bad
  funext i j
  have eq : C T.coarse i j = (A (x M T) * B M.vocab) i j :=
    Classical.byContradiction (fun ne => none ⟨i,j,ne⟩)
  rw [image] at eq
  have mag := coarse_mag (x M T i) (M.vocab j) (M.inputRange _ i) (M.weightRange j)
  exact unique (ok.range _ _) (by
    unfold bounded actual
    have := M.headDim
    omega) eq

/-- The first inconsistent projection has the correct upstream state,
even if every downstream value was recomputed from its false result. -/
theorem first_mismatch (ok : LocalChecks M T)
    (bad : ¬∀ i, T.reply i = port M T i * M.weights i) :
    ∃ i : Fin n, T.state i.castSucc = replay (plan M) T.answer i.castSucc ∧
      (∀ j : Fin n, j < i → T.reply j = port M T j * M.weights j) ∧
      ∃ a b, T.reply i a b ≠ (port M T i * M.weights i) a b := by
  let good := fun i => T.reply i = port M T i * M.weights i
  have first : ∀ b : Nat, (∃ i : Fin n, i.val < b ∧ ¬good i) →
      ∃ i : Fin n, (∀ j, j < i → good j) ∧ ¬good i := by
    intro b
    induction b with
    | zero => rintro ⟨i,h,_⟩; omega
    | succ b ih =>
      intro h
      by_cases earlier : ∃ i : Fin n, i.val < b ∧ ¬good i
      · exact ih earlier
      obtain ⟨i,le,ne⟩ := h
      exact ⟨i,fun j lt => Classical.byContradiction
        (fun hj => earlier ⟨j,by omega,hj⟩),ne⟩
  obtain ⟨i,before,wrong⟩ := first n (Classical.byContradiction
    (fun h => bad (fun j => Classical.byContradiction (fun hj => h ⟨j,j.isLt,hj⟩))))
  have upto : ∀ j : Fin (n+1), j.val ≤ i.val →
      T.state j = replay (plan M) T.answer j := by
    intro j
    induction j using Fin.induction with
    | zero => exact fun _ => ok.start
    | succ j ih =>
      intro hj
      change j.val + 1 ≤ i.val at hj
      have g : T.reply j = port M T j * M.weights j := before j (by omega)
      rw [ok.link, replay_succ, g]
      unfold port
      rw [ih (show j.val ≤ i.val by omega)]
      rfl
  refine ⟨i, upto i.castSucc (Nat.le_refl _), before, ?_⟩
  apply Classical.byContradiction
  intro none
  exact wrong (mat_ext fun a b => Classical.byContradiction (fun h => none ⟨a,b,h⟩))

private theorem tsum_mono (p n : Nat) : ∀ l (f g : (Fin l → Fin n → Fin p) → Nat),
    (∀ b, f b ≤ g b) → tupleSum p n l f ≤ tupleSum p n l g
  | 0, _, _, h => h _
  | l+1, f, g, h => by
    simp only [tupleSum]
    exact vecSum_le p n _ _ (fun v => tsum_mono p n l _ _ (fun w => h (vcons v w)))

private theorem tcount_mono (a b : Probes v → Bool)
    (le : ∀ t, a t = true → b t = true) :
    tupleCount P v 5 a ≤ tupleCount P v 5 b := by
  apply tsum_mono
  intro t
  cases ht : a t with
  | false => exact Nat.zero_le _
  | true => rw [le t ht]; exact Nat.le_refl _

private theorem tsum_const (p n : Nat) : ∀ l c,
    tupleSum p n l (fun _ => c) = p^(n*l)*c
  | 0, c => by simp [tupleSum]
  | l+1, c => by
    simp only [tupleSum, tsum_const p n l c, vecSum_const]
    rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add, Nat.mul_assoc]

abbrev Space (v : Nat) := P^(v*5)

/-- Arbitrary post-challenge verdict functions, including selective abort.
The count is unconditional over all ordered probe tuples. No union bound
over sites or rows is needed, since one fixed wrong matrix suffices. -/
theorem whole (ref : Tokens m v) (causal : Causal (plan M))
    (honest : Exact (plan M) (pins n ref))
    (accept : Probes v → Bool) (ok : ∀ b, accept b = true → Pass M T b)
    (bad : ¬ Faithful M T ref) :
    tupleCount P v 5 accept * P^5 ≤ Space v := by
  by_cases wins : ∃ b, accept b = true
  · obtain ⟨t,ht⟩ := wins
    have h := ok t ht
    by_cases done : ∀ i, T.reply i = port M T i * M.weights i
    · have wrong : T.coarse ≠ actual (x M T) M.vocab :=
        fun e => bad (correct_products M T ref causal honest h.1 h.2.1 done e)
      have sub := tcount_mono accept (allProbes (Auth (x M T) M.vocab T.coarse) 5)
        (fun b hb => (ok b hb).2.2.2)
      exact Nat.le_trans (Nat.mul_le_mul_right _ sub)
        (tupleCount_allProbes_le P v _ (freivalds_count_mul_le prime _ _ _
          (head_error M T h.1 wrong)) 5)
    · obtain ⟨i,_,_,ne⟩ := first_mismatch M T h.1 done
      have sub := tcount_mono accept
        (allProbes (freivaldsAccept (port M T i) (M.weights i) (T.reply i)) 5)
        (fun b hb => (ok b hb).2.2.1 i)
      exact Nat.le_trans (Nat.mul_le_mul_right _ sub)
        (tupleCount_allProbes_le P v _ (freivalds_count_mul_le prime _ _ _ ne) 5)
  · have empty : (fun b => if accept b then 1 else 0) = (fun _ => (0:Nat)) := by
      funext b
      exact ite_eq_right (fun e => wins ⟨b,e⟩)
    rw [tupleCount, empty, tsum_const]
    simp

private theorem vsum_add (p : Nat) : ∀ n (f g : (Fin n → Fin p) → Nat),
    vecSum p n (fun b => f b + g b) = vecSum p n f + vecSum p n g
  | 0, _, _ => rfl
  | n+1, f, g => by
    simp only [vecSum]
    rw [← natSum_add]
    exact natSum_congr (fun _ => vsum_add p n _ _)

private theorem tsum_add (p n : Nat) : ∀ l (f g : (Fin l → Fin n → Fin p) → Nat),
    tupleSum p n l (fun b => f b + g b) = tupleSum p n l f + tupleSum p n l g
  | 0, _, _ => rfl
  | l+1, f, g => by
    simp only [tupleSum]
    rw [← vsum_add]
    exact Nat.le_antisymm
      (vecSum_le p n _ _ (fun _ => Nat.le_of_eq (tsum_add p n l _ _)))
      (vecSum_le p n _ _ (fun _ => Nat.le_of_eq (tsum_add p n l _ _).symm))

/-- Bad is the event of accepting *that trial's* wrong trace. A challenge
history can include every past probe, stronger than leaking past outcomes.
Current transcript fixed before the current tuple. Verification failures
that do not release a result need not count as false acceptances. -/
structure Attempt (S : Type) (n m k r d v : Nat) where
  network : Network S n m k r d v
  ref : Tokens m v
  causal : Causal (plan network)
  honest : Exact (plan network) (pins n ref)
  claim : Claim S n m r v
  bad : Probes v → Bool
  wins : ∀ b, bad b = true → Pass network claim b ∧ ¬Faithful network claim ref

theorem attempt_budget (a : Attempt S n m k r d v) :
    tupleCount P v 5 a.bad * P^5 ≤ Space v := by
  by_cases any : ∃ b, a.bad b = true
  · obtain ⟨b,hb⟩ := any
    exact whole a.network a.claim a.ref a.causal a.honest a.bad
      (fun t h => (a.wins t h).1) (a.wins b hb).2
  · have empty : (fun b => if a.bad b then 1 else 0) = (fun _ => (0:Nat)) := by
      funext b
      exact ite_eq_right (fun e => any ⟨b,e⟩)
    rw [tupleCount, empty, tsum_const]
    simp

variable (game : List (Probes v) → Attempt S n m k r d v)

/-- Count all length-t sequences containing a bad release. After the
first one every continuation counts, regardless of later behavior. -/
def badMass : Nat → List (Probes v) → Nat
  | 0, _ => 0
  | t+1, h => tupleSum P v 5 (fun b =>
      if (game h).bad b then (Space v)^t else badMass t (b::h))

/-- Fresh independent uniform probes per attempt. The false-acceptance
probability through t attempts is at most t / P^5, even if the adversary
selects the next claim based on all previous tuples. Reusing the same
probes after disclosing their values or intermediate reactions falls
outside this count. -/
theorem adaptive (t : Nat) (h : List (Probes v)) :
    P^5 * badMass game t h ≤ t * (Space v)^t := by
  induction t generalizing h with
  | zero => simp [badMass]
  | succ t ih =>
    rw [badMass, ← tupleSum_const_mul]
    let f := fun b => (P^5 * (Space v)^t) * (if (game h).bad b then 1 else 0)
    let g := fun (_ : Probes v) => t * (Space v)^t
    have cmp : ∀ b, P^5 * (if (game h).bad b then (Space v)^t
        else badMass game t (b::h)) ≤ f b + g b := by
      intro b
      unfold f g
      cases e : (game h).bad b with
      | false => simpa only [e, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
          using ih (b::h)
      | true => simp
    apply Nat.le_trans (tsum_mono P v 5 _ _ cmp)
    rw [tsum_add]
    have lim : tupleSum P v 5 f ≤ (Space v)^t * Space v := by
      unfold f
      rw [tupleSum_const_mul, Nat.mul_comm (P^5), Nat.mul_assoc, Nat.mul_comm (P^5)]
      exact Nat.mul_le_mul_left _ (attempt_budget (game h))
    have eq : tupleSum P v 5 g = Space v * (t * (Space v)^t) :=
      tsum_const P v 5 _
    rw [eq, Nat.succ_mul, Nat.pow_succ]
    have scale : Space v * (t * (Space v)^t) = t * ((Space v)^t * Space v) := by
      rw [Nat.mul_comm (Space v), Nat.mul_assoc]
    rw [scale, Nat.add_comm (t*_)]
    exact Nat.add_le_add_right lim _

#print axioms correct_products
#print axioms first_mismatch
#print axioms whole
#print axioms adaptive

/-- When the malicious responder opens a different full claim after seeing
the challenges, the arithmetic bound applies to the fixed part of the
event. The residual count is *exactly* the number of winning tuples with
a different opening. No properties of a hash are postulated. -/
theorem with_binding_cost {H : Type} (pin : Claim S n m r v → H)
    (ref : Tokens m v) (causal : Causal (plan M))
    (honest : Exact (plan M) (pins n ref))
    (live : Probes v → Claim S n m r v) (win changed : Probes v → Bool)
    (check : ∀ b, win b = true →
      pin (live b) = pin T ∧ Pass M (live b) b ∧ ¬ Faithful M (live b) ref)
    (cost : ∀ b, changed b = true ↔
      win b = true ∧ pin (live b) = pin T ∧ live b ≠ T) :
    tupleCount P v 5 win * P^5 ≤ Space v + tupleCount P v 5 changed * P^5 := by
  let clean := fun b => win b && !(changed b)
  have valid (b) (h : clean b = true) : Pass M T b ∧ ¬Faithful M T ref := by
    obtain ⟨w,c⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨e,pass,bad⟩ := check b w
    have same : live b = T := Classical.byContradiction (fun ne => by
      have yes := (cost b).mpr ⟨w,e,ne⟩
      simp [yes] at c)
    exact same ▸ And.intro pass bad
  let a : Attempt S n m k r d v := ⟨M,ref,causal,honest,T,clean,valid⟩
  have limit : tupleCount P v 5 clean * P^5 ≤ Space v := attempt_budget a
  have le : tupleCount P v 5 win ≤ tupleCount P v 5 clean + tupleCount P v 5 changed := by
    unfold tupleCount
    rw [← tsum_add]
    apply tsum_mono
    intro b
    unfold clean
    cases win b <;> cases changed b <;> decide
  exact Nat.le_trans (Nat.mul_le_mul_right _ le)
    (by rw [Nat.add_mul]; exact Nat.add_le_add_right limit _)

/-- A simple no-reaction interface for a *prefix*. The public channel is
a function of the already fixed transcript and the probe tuple only.
Neither the secret key nor decoded data is an argument to the public
tie-breaker. This is a specification of an implementation obligation.
It does not prove absence of timing or other external side channels. -/
def release {Key Payload : Type} (verify : Probes v → Bool)
    (decode : Key → Payload) (key : Key) (b : Probes v) : Option Payload :=
  if verify b then some (decode key) else none

theorem no_reaction {Key Payload : Type} (verify : Probes v → Bool)
    (decode : Key → Payload) (key key' : Key) (b : Probes v) :
    (release verify decode key b).isSome = (release verify decode key' b).isSome ∧
    (verify b = false → release verify decode key b = none) := by
  cases h : verify b <;> simp [release,h]

#print axioms with_binding_cost
#print axioms no_reaction

/-- Reversing the quantifiers breaks soundness. Once a five-probe tuple
is known, every width above 155 admits a nonzero discrepancy invisible
to all five probes. It is even the difference of two binary rows.
This is an existence result in the field, not a search complexity claim. -/
theorem exposed (b : Probes v) (width : 155 < v) :
    ∃ row : Hfhss.DarkPouw.Mat F 1 v,
    (∃ j, row 0 j ≠ 0) ∧ ∀ i, Hfhss.DarkPouw.matVec row (b i) 0 = 0 := by
  let encode : (Fin v → Fin 2) → Hfhss.DarkPouw.Mat F 1 v :=
    fun f _ j => ⟨(f j).val, Nat.lt_trans (f j).isLt (by decide : 2 < P)⟩
  let profile := fun u i => Hfhss.DarkPouw.matVec (encode u) (b i) 0
  obtain ⟨u,w,ne,same⟩ := BonsaiCapacity.subset_collision (p := P) (t := 5)
    (by decide) (BonsaiCapacity.m31_width width) profile
  refine ⟨encode u - encode w, ?_, ?_⟩
  · apply Classical.byContradiction
    intro none
    apply ne
    funext j
    have e : encode u 0 j - encode w 0 j = 0 :=
      Classical.byContradiction (fun h => none ⟨j,h⟩)
    have lifted := eq_of_sub_eq_zero' e
    have vals := congrArg Fin.val lifted
    exact Fin.ext vals
  · intro i
    have e : Hfhss.DarkPouw.matVec (encode u) (b i) 0 = Hfhss.DarkPouw.matVec (encode w) (b i) 0 := congrFun same i
    rw [matVec_sub,e]
    exact sub_self' _

#print axioms exposed

end Hfhss.BonsaiComposition

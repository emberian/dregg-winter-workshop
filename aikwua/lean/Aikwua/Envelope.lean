import Dsig.Automata.Compositional

/-! # A telemetry envelope and the automaton that checks it

A meter reports one `Sample` per interval: board power and interconnect utilisation, each one
byte in units of full scale / 255. A batch of samples is *within the envelope* for parameters `p`
(`Within p`) when

* every sample's power is at most `p.powerCap`, and
* among any `p.maxRun + 1` consecutive samples, at least one has utilisation at most
  `p.linkHigh` (no run of more than `p.maxRun` "high" intervals).

`Within` is stated over windows of the sample list (`List.IsInfix`) and does not mention the
automaton. `envDfa p` is a `FinDfa` over bytes that reads a batch as `encode` writes it (power
then utilisation, per sample) followed by any number of zero bytes. The theorems:

* `envDfa_accepts_iff`: `envDfa p` accepts `encode ss ++ zeros` exactly when `Within p ss`;
* `envDfa_wf`: the automaton is well formed (`FinDfa.WF`), as dsig's descriptor compiler requires.

Whether an envelope of this shape separates any real workloads is not a question this file
addresses; it fixes what a proof about the envelope means. -/

namespace Aikwua.Envelope

open Dsig.Automata (FinDfa finDfaAccepts finDfaRunFrom)

set_option autoImplicit false

/-- One metering interval: power and interconnect utilisation, in units of full scale / 255. -/
structure Sample where
  power : UInt8
  link : UInt8
  deriving DecidableEq, Repr

/-- The envelope's parameters. -/
structure Params where
  powerCap : Nat
  linkHigh : Nat
  maxRun : Nat
  deriving DecidableEq, Repr

/-- A sample whose utilisation is above `p.linkHigh`. -/
def high (p : Params) (s : Sample) : Bool := decide (p.linkHigh < s.link.toNat)

/-- **The envelope.** Every power at most the cap, and every window of `maxRun + 1` consecutive
samples holds a sample that is not high. -/
def Within (p : Params) (ss : List Sample) : Prop :=
  (∀ s ∈ ss, s.power.toNat ≤ p.powerCap) ∧
  ∀ w : List Sample, w <:+: ss → w.length = p.maxRun + 1 → ∃ s ∈ w, high p s = false

/-- The wire format of a batch: per sample, the power byte then the utilisation byte. -/
def encode : List Sample → List UInt8
  | [] => []
  | s :: ss => s.power :: s.link :: encode ss

theorem encode_length (ss : List Sample) : (encode ss).length = 2 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [encode, List.length_cons, ih]; omega

/-! ## Runs of high flags

`NoLongRun m bs`: every window of `m + 1` consecutive flags holds a `false`. `okRun m c bs` reads
`bs` after a run of `c` trues; `okRun_iff` is the step from one to the other. -/

def NoLongRun (m : Nat) (bs : List Bool) : Prop :=
  ∀ w : List Bool, w <:+: bs → w.length = m + 1 → false ∈ w

def okRun (m : Nat) : Nat → List Bool → Prop
  | _, [] => True
  | c, true :: bs => c + 1 ≤ m ∧ okRun m (c + 1) bs
  | _, false :: bs => okRun m 0 bs

theorem noLongRun_of_length_le {m : Nat} {bs : List Bool} (h : bs.length ≤ m) : NoLongRun m bs := by
  intro w hw hlen
  have := hw.length_le
  omega

theorem noLongRun_of_infix {m : Nat} {bs cs : List Bool} (h : NoLongRun m cs) (hbc : bs <:+: cs) :
    NoLongRun m bs :=
  fun w hw hlen => h w (hw.trans hbc) hlen

/-- A window of `A ++ false :: B` without a `false` lies inside `A` or inside `B`. -/
theorem infix_split_false {w A B : List Bool} (hw : w <:+: A ++ false :: B) (hf : false ∉ w) :
    w <:+: A ∨ w <:+: B := by
  obtain ⟨s, t, hst⟩ := hw
  -- `s ++ w ++ t = A ++ (false :: B)`
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', hA, hrest⟩ | ⟨c', hs, hrest⟩
  · -- `A = s ++ a'` and `w ++ t = a' ++ false :: B`: the false is in `t`, or `w` reaches past it
    rcases List.append_eq_append_iff.mp hrest with ⟨a'', ha', ht⟩ | ⟨c'', hw', hfb⟩
    · -- `a' = w ++ a''`: `w` is inside `A`
      exact Or.inl ⟨s, a'', by rw [hA, ha']; simp [List.append_assoc]⟩
    · -- `w = a' ++ c''` and `c'' ++ t = false :: B`
      cases c'' with
      | nil =>
        simp only [List.append_nil] at hw'
        exact Or.inl ⟨s, [], by rw [hA, hw']; simp⟩
      | cons x c'' =>
        simp only [List.cons_append, List.cons.injEq] at hfb
        obtain ⟨rfl, -⟩ := hfb
        exact absurd (by rw [hw']; simp) hf
  · -- `s = A ++ c'` and `c' ++ w ++ t = false :: B`
    cases c' with
    | nil =>
      simp only [List.nil_append] at hrest
      cases w with
      | nil => exact Or.inr List.nil_infix
      | cons x w =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, -⟩ := hrest
        exact absurd (by simp) hf
    | cons x c' =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨-, hB⟩ := hrest
      exact Or.inr ⟨c', t, by rw [hB, List.append_assoc]⟩

theorem okRun_iff (m : Nat) (bs : List Bool) (c : Nat) (hc : c ≤ m) :
    okRun m c bs ↔ NoLongRun m (List.replicate c true ++ bs) := by
  induction bs generalizing c with
  | nil =>
    simp only [okRun, List.append_nil, true_iff]
    exact noLongRun_of_length_le (by simpa using hc)
  | cons b bs ih =>
    cases b with
    | true =>
      have hrep : List.replicate c true ++ true :: bs = List.replicate (c + 1) true ++ bs := by
        rw [List.replicate_succ']; simp
      rw [hrep]
      simp only [okRun]
      by_cases hcm : c + 1 ≤ m
      · simp only [hcm, true_and]; exact ih (c + 1) hcm
      · simp only [hcm, false_and, false_iff]
        intro h
        have hm : c = m := by omega
        have := h (List.replicate (c + 1) true) (List.prefix_append _ _).isInfix (by simp [hm])
        simp at this
    | false =>
      simp only [okRun]
      rw [ih 0 (Nat.zero_le m)]
      simp only [List.replicate_zero, List.nil_append]
      constructor
      · intro h w hw hlen
        by_cases hf : false ∈ w
        · exact hf
        · rcases infix_split_false hw hf with hA | hB
          · have := hA.length_le; simp at this; omega
          · exact h w hB hlen
      · intro h
        exact noLongRun_of_infix h ((List.suffix_cons false bs).trans (List.suffix_append _ _)).isInfix

/-- `Within` through the flags: windows of samples are windows of their flags. -/
theorem within_iff (p : Params) (ss : List Sample) :
    Within p ss ↔ (∀ s ∈ ss, s.power.toNat ≤ p.powerCap) ∧ NoLongRun p.maxRun (ss.map (high p)) := by
  unfold Within NoLongRun
  apply and_congr Iff.rfl
  constructor
  · intro h w hw hlen
    obtain ⟨s, t, hst⟩ := hw
    obtain ⟨l₁, l₂, hl, h1, h2⟩ := List.map_eq_append_iff.mp hst.symm
    obtain ⟨l₀, l₃, hl1, h0, h3⟩ := List.map_eq_append_iff.mp h1
    obtain ⟨x, hx, hxf⟩ := h l₃ ⟨l₀, l₂, by rw [hl, hl1]⟩ (by rw [← h3] at hlen; simpa using hlen)
    rw [← h3]
    exact List.mem_map.mpr ⟨x, hx, hxf⟩
  · intro h w hw hlen
    have hmem := h (w.map (high p)) (hw.map _) (by simpa using hlen)
    obtain ⟨x, hx, hxf⟩ := List.mem_map.mp hmem
    exact ⟨x, hx, hxf⟩

/-! ## The automaton on structured states -/

/-- `pow c`: the next byte is a power, after a run of `c` high samples; `lnk c`: the next byte is
the utilisation of a sample whose power was in range; `bad`: rejected, for good. -/
inductive St where
  | pow (c : Nat)
  | lnk (c : Nat)
  | bad
  deriving DecidableEq, Repr

def stepS (p : Params) : St → UInt8 → St
  | .pow c, b => if b.toNat ≤ p.powerCap then .lnk c else .bad
  | .lnk c, b => if p.linkHigh < b.toNat then (if c + 1 ≤ p.maxRun then .pow (c + 1) else .bad) else .pow 0
  | .bad, _ => .bad

def runS (p : Params) (s : St) (bs : List UInt8) : St := bs.foldl (stepS p) s

theorem runS_bad (p : Params) (bs : List UInt8) : runS p .bad bs = .bad := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem runS_append (p : Params) (s : St) (xs ys : List UInt8) :
    runS p s (xs ++ ys) = runS p (runS p s xs) ys := by
  simp [runS, List.foldl_append]

/-- Zero bytes never reject. -/
theorem runS_zeros (p : Params) (s : St) (hs : s ≠ .bad) (n : Nat) : runS p s (List.replicate n 0) ≠ .bad := by
  induction n generalizing s with
  | zero => simpa [runS] using hs
  | succ n ih =>
    rw [List.replicate_succ]
    apply ih
    cases s with
    | pow c => simp [stepS]
    | lnk c => simp [stepS]
    | bad => exact absurd rfl hs

/-- The automaton reads a batch as the envelope says, from any run length. -/
theorem runS_encode (p : Params) (c : Nat) (ss : List Sample) :
    runS p (.pow c) (encode ss) ≠ .bad ↔
      (∀ s ∈ ss, s.power.toNat ≤ p.powerCap) ∧ okRun p.maxRun c (ss.map (high p)) := by
  induction ss generalizing c with
  | nil => simp [runS, encode, okRun]
  | cons s ss ih =>
    simp only [encode, List.mem_cons, forall_eq_or_imp, List.map_cons]
    show runS p (stepS p (stepS p (.pow c) s.power) s.link) (encode ss) ≠ .bad ↔ _
    by_cases hpw : s.power.toNat ≤ p.powerCap
    · simp only [stepS, hpw, ↓reduceIte, true_and]
      unfold high
      by_cases hl : p.linkHigh < s.link.toNat
      · simp only [hl, ↓reduceIte, decide_true, okRun]
        by_cases hc : c + 1 ≤ p.maxRun
        · simp only [hc, ↓reduceIte, true_and]; exact ih (c + 1)
        · simp only [hc, ↓reduceIte, false_and]
          exact ⟨fun h => absurd (runS_bad p _) h, fun h => h.2.elim⟩
      · simp only [hl, ↓reduceIte, decide_false, okRun]; exact ih 0
    · simp only [stepS, hpw, ↓reduceIte, false_and]
      exact ⟨fun h => absurd (runS_bad p _) h, fun h => h.elim⟩

/-- **The automaton decides the envelope** on structured states, with any zero padding. -/
theorem runS_iff_within (p : Params) (ss : List Sample) (n : Nat) :
    runS p (.pow 0) (encode ss ++ List.replicate n 0) ≠ .bad ↔ Within p ss := by
  have hrun : runS p (.pow 0) (encode ss) ≠ .bad ↔ Within p ss := by
    rw [runS_encode, within_iff, okRun_iff p.maxRun _ 0 (Nat.zero_le _)]
    simp
  rw [runS_append, ← hrun]
  constructor
  · intro h hb; rw [hb, runS_bad] at h; exact h rfl
  · intro h; exact runS_zeros p _ h n

/-! ## The `FinDfa`

States are numbered `pow c ↦ c`, `lnk c ↦ M + c`, `bad ↦ 2 M` with `M = maxRun + 1`. -/

def M (p : Params) : Nat := p.maxRun + 1

def enc (p : Params) : St → Nat
  | .pow c => c
  | .lnk c => M p + c
  | .bad => 2 * M p

def dec (p : Params) (q : Nat) : St :=
  if q < M p then .pow q else if q < 2 * M p then .lnk (q - M p) else .bad

/-- The states the automaton can be in: run lengths within `maxRun`. -/
def Valid (p : Params) : St → Prop
  | .pow c => c < M p
  | .lnk c => c < M p
  | .bad => True

theorem dec_valid (p : Params) (q : Nat) : Valid p (dec p q) := by
  unfold dec
  split
  · simpa [Valid]
  · split
    · simp only [Valid]; omega
    · trivial

theorem dec_enc (p : Params) (s : St) (hs : Valid p s) : dec p (enc p s) = s := by
  cases s with
  | pow c => simp only [Valid] at hs; simp [enc, dec, hs]
  | lnk c =>
    simp only [Valid] at hs
    have h1 : ¬ (M p + c < M p) := by omega
    have h2 : M p + c < 2 * M p := by omega
    simp [enc, dec, h1, h2]
  | bad =>
    have h1 : ¬ (2 * M p < M p) := by simp [M]; omega
    simp [enc, dec, h1]

theorem enc_lt (p : Params) (s : St) (hs : Valid p s) : enc p s < 2 * M p + 1 := by
  cases s <;> simp only [enc, Valid] at hs ⊢ <;> omega

theorem stepS_valid (p : Params) (s : St) (b : UInt8) (hs : Valid p s) : Valid p (stepS p s b) := by
  cases s with
  | pow c => simp only [stepS]; split <;> simp_all [Valid]
  | lnk c =>
    simp only [stepS]
    split
    · split
      · simp only [Valid, M]; omega
      · trivial
    · simp [Valid, M]
  | bad => trivial

theorem enc_eq_bad (p : Params) (s : St) (hs : Valid p s) : enc p s = 2 * M p ↔ s = .bad := by
  cases s <;> simp only [enc, Valid, reduceCtorEq, iff_false] at hs ⊢ <;> omega

/-- **The envelope automaton** over bytes. -/
def envDfa (p : Params) : FinDfa where
  numStates := 2 * M p + 1
  alphabetSize := 256
  init := enc p (.pow 0)
  acc := fun q => q != 2 * M p
  step := fun q a => enc p (stepS p (dec p q) (UInt8.ofNat a))

theorem envDfa_wf (p : Params) : (envDfa p).WF := by
  refine ⟨?_, fun q _ a _ => enc_lt p _ (stepS_valid p _ _ (dec_valid p q))⟩
  show enc p (.pow 0) < 2 * M p + 1
  exact enc_lt p _ (by simp [Valid, M])

theorem runFrom_enc (p : Params) (s : St) (hs : Valid p s) (bs : List UInt8) :
    finDfaRunFrom (envDfa p) (enc p s) (bs.map UInt8.toNat) = enc p (runS p s bs) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, finDfaRunFrom]
    have hstep : (envDfa p).step (enc p s) b.toNat = enc p (stepS p s b) := by
      simp only [envDfa, dec_enc p s hs, UInt8.ofNat_toNat]
    rw [hstep, ih _ (stepS_valid p s b hs)]
    rfl

theorem runS_valid (p : Params) (s : St) (hs : Valid p s) (bs : List UInt8) : Valid p (runS p s bs) := by
  induction bs generalizing s with
  | nil => exact hs
  | cons b bs ih => exact ih _ (stepS_valid p s b hs)

/-- **The automaton accepts a padded batch exactly when the batch is within the envelope.** -/
theorem envDfa_accepts_iff (p : Params) (ss : List Sample) (n : Nat) :
    finDfaAccepts (envDfa p) ((encode ss ++ List.replicate n 0).map UInt8.toNat) = true ↔ Within p ss := by
  have h0 : Valid p (.pow 0) := by simp [Valid, M]
  have hrun := runFrom_enc p (.pow 0) h0 (encode ss ++ List.replicate n 0)
  unfold finDfaAccepts
  show (envDfa p).acc (finDfaRunFrom (envDfa p) (enc p (.pow 0)) _) = true ↔ _
  rw [hrun, ← runS_iff_within]
  simp only [envDfa, bne_iff_ne, ne_eq]
  exact not_congr (enc_eq_bad p _ (runS_valid p _ h0 _))

end Aikwua.Envelope

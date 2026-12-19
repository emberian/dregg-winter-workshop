import Dsig.Spine.Batch
import Dsig.Spine.LinearBatch
import Dsig.BinField.GF2
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.JointOpening` — one opening for tables committed in different phases

The machine (`~/.dww-xbus/machine/design.md` section 4.10) commits in phases. Phase 1 is the
witness table. A later phase commits an auxiliary table (BitZ's partial sums, an accumulator)
after the challenges it depends on, so its root is absorbed after earlier roots and earlier
challenges. Every phase's claims go through the linear stage on that phase's table. The phases'
tables are then opened TOGETHER: after the last root, coins `γ` are drawn and ONE BaseFold opening
runs on the combined word `u = Σ_p coef(γ, p) · w_p`. That means one final polynomial, one grinding
site, and query indices shared by every tree. A later phase then costs its committed bits plus one
Merkle path per query (`jointQueryBytes`), not a second opening.

**The argument, and which part this module proves.**

1. *Words are fixed before `γ`.* A later phase's table may depend on earlier challenges, so it is
   a function of the transcript prefix. The coins `γ` come after the last root, so at the time
   `γ` is drawn every phase's word is a fixed function of fixed data. Everything below holds for
   every value of the earlier challenges. The adaptivity across phases costs nothing here; it is
   paid where those earlier challenges are used, by the stages' own soundness.
2. *The code* (`EncLinear`, `EncReads`, `CloseTo`, `JointAgree`). A code has a block of `N`
   positions and reads `k` message symbols. A message is a table `Nat → F`; two messages are the
   same when they agree on their first `k` symbols (`MsgEq k`). Words are jointly close to messages
   when they all agree with them on ONE common set of positions of the block. `comb_agree`: the
   combination of jointly close words is then close to the combination of their messages, on the
   same set.
3. *Mutual correlated agreement* (`MutualAgreement`, a hypothesis with its error `εMCA`). For all but
   `εMCA` coins, every message close to the combination is, on its first `k` symbols, the
   combination of a tuple of the joint list. The comparison has to be `MsgEq k` and not equality of
   tables: `strict_equality_unmeetable` proves that with equality the bad event holds at every coin
   as soon as the words are jointly close to anything. Who discharges it: [CWYZ26] (Thm 4.10 family; `CWYZ26_AffineBaseFoldSound` is the
   per-fold form the opening already assumes; ArkLib's formalisation is the candidate). The
   numerator for `k` words (`mcaSumAt` with the list bound for `k` words) is not yet in
   `Dsig.ConcreteSecurity`.
4. *The claims* (`ClaimLinear`, `hbat`). Phase `p` ends with `L(m_p) = v_p`; the opening proves
   `L(u) = Σ_p coef(γ, p) v_p`. A tuple of the joint list with a false claim survives the
   combination for at most `B` coins, so `l · B` over the list. This is the second batching term over
   the same coins.
5. **`joint_claims_sound`** (proved here) composes 3, 4 and the single-word opening `hopen`
   (`binPcs_opening_sound` on the combined word). If every tuple of the joint list fails some phase's
   claim, the pairs on which the joint opening accepts are at most
   `((εMCA + l · B) · den + |C| · num) · |Y| / den`.

**Different sizes.** A phase table on fewer variables does not enter the combination
at full size. A word of `2^v` symbols on its own domain joins the combined fold at the level where
the fold has shrunk the combined word to `2^v` symbols: BaseFold's staggered batching, the
opening's counterpart of the stage's zero-suffix selector. The obligation, for the Lean model of the fold, is
that entering at level `ℓ` equals entering at level 0 with the word's evaluation table extended by
zero coefficients above `2^v`. The extension is the larger code's codeword of the same polynomial,
since a polynomial with fewer coefficients is one of the larger code with zero high coefficients.
It is not yet stated in Lean: it is a fact about the additive-FFT encoding (`pcs.rs`
`encode_stage`), to be proved against the Lean model of the fold.

**Hiding.** Each phase table carries its own masks (its uniform rows and pads), so the combination
of masked words is masked. Whether a combination of masks hides the combined stage-0 fibers is a
statement for the hiding simulator (`pcs_uniform`'s general-position argument), not written here.

**What exists.** This module is a statement about an abstract linear code and an abstract
single-word opening `acc`. No receiver of a phased opening exists, in Rust or compiled; the Rust
joint opening of same-shape tables (`dsig-binfield` `pcs_forest.rs`) is not tied to it. `Rep3` at
the end instantiates every hypothesis of `joint_claims_sound` on two phases under the three-fold
repetition code over `GF(2)`, where the bound is attained. `MutualAgreement` has no instance at a
code the opening uses; `joint_claims_sound` takes its list `jl` as given and does not itself
require it to be the jointly close tuples (`Rep3.jointAgree` shows it is in the instance).

What this module does NOT state: the BaseFold query phase over the combined word (point 3 is a
hypothesis); the Merkle binding per tree (one collision event per tree, union bound); Fiat–Shamir.
-/

namespace Dsig.Spine.JointOpening

open Dsig.Piop Dsig.Spine CommRingOps LawfulCommRing

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F]

/-- The combination `Σ_p c p · w_p` at one position (words already at the combined size). -/
def combAt (c : Nat → F) (ws : List (Nat → F)) (x : Nat) : F :=
  LinearBatch.comb c (ws.map fun w => w x)

/-! ## The code, agreement, and the combination's codeword

A linear code is an encoding `enc` of message tables, linear (`EncLinear`), that reads the first
`k` symbols of a message (`EncReads`) into a block of `N` positions. A word `w` agrees with the
message `u` on a set `S` of positions when `w x = enc u x` for every `x ∈ S`; it is close to `u`
(`CloseTo N a w u`) when it agrees on a duplicate-free set of at least `a` positions of the block.
Words are **jointly close** to messages `ms` (`JointAgree`) when they all agree with them on ONE
common set: what [CWYZ26] Thm 4.10 gives, and what makes the combination's codeword the
combination's message (`comb_agree`). -/

/-- Two messages are the same on their first `k` symbols: the same message of a code that reads
`k` symbols. -/
def MsgEq (k : Nat) (u v : Nat → F) : Prop := ∀ j, j < k → u j = v j

/-- The encoding reads the first `k` message symbols and nothing else. -/
def EncReads (enc : (Nat → F) → Nat → F) (k : Nat) : Prop := ∀ u v, MsgEq k u v → enc u = enc v

/-- The combination of message tables, entry by entry. -/
def combMsg (c : Nat → F) (ms : List (Nat → F)) : Nat → F := fun j => LinearBatch.comb c (ms.map fun m => m j)

/-- The encoding is linear: it carries a combination of messages to the combination of codewords. -/
def EncLinear (enc : (Nat → F) → Nat → F) : Prop :=
  ∀ (c : Nat → F) (ms : List (Nat → F)) (x : Nat), enc (combMsg c ms) x = combAt c (ms.map enc) x

/-- `w` agrees with the codeword of `u` on `S`. -/
def AgreeOn (enc : (Nat → F) → Nat → F) (S : List Nat) (w u : Nat → F) : Prop := ∀ x ∈ S, w x = enc u x

/-- `w` is close to the codeword of `u`: agreement on at least `a` distinct positions of the block
`[0, N)`. -/
def CloseTo (enc : (Nat → F) → Nat → F) (N a : Nat) (w u : Nat → F) : Prop :=
  ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x < N) ∧ a ≤ S.length ∧ AgreeOn enc S w u

/-- The phase words `ws` agree with the messages `ms` on one common set of at least `a` positions
of the block. -/
def JointAgree (enc : (Nat → F) → Nat → F) (N a : Nat) (ws ms : List (Nat → F)) : Prop :=
  ws.length = ms.length ∧ ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x < N) ∧ a ≤ S.length ∧
    ∀ i (hi : i < ws.length) (hm : i < ms.length), AgreeOn enc S (ws[i]'hi) (ms[i]'hm)

theorem comb_congr_agree (c : Nat → F) : ∀ (ws vs : List (Nat → F)) (x : Nat), ws.length = vs.length →
    (∀ i (hi : i < ws.length) (hv : i < vs.length), (ws[i]'hi) x = (vs[i]'hv) x) →
    combAt c ws x = combAt c vs x
  | [], [], _, _, _ => rfl
  | w :: ws, v :: vs, x, hl, h => by
    unfold combAt
    simp only [List.map_cons, LinearBatch.comb]
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [h0]
    have ih := comb_congr_agree (fun i => c (i + 1)) ws vs x (by simpa using hl)
      (fun i hi hv => h (i + 1) (by simp; omega) (by simp; omega))
    unfold combAt at ih
    rw [ih]
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

/-- **The combination of jointly close words is close to the combination of their messages**, on
the same set: linearity of the code. -/
theorem comb_agree (enc : (Nat → F) → Nat → F) (hlin : EncLinear enc) (N a : Nat) (ws ms : List (Nat → F))
    (h : JointAgree enc N a ws ms) (c : Nat → F) : CloseTo enc N a (combAt c ws) (combMsg c ms) := by
  obtain ⟨hl, S, hS, hN, ha, hag⟩ := h
  refine ⟨S, hS, hN, ha, fun x hx => ?_⟩
  rw [hlin]
  exact comb_congr_agree c ws (ms.map enc) x (by simpa using hl)
    (fun i hi hv => by simpa using hag i hi (by simpa using hv) x hx)

/-! ## Why messages are compared on their first `k` symbols

A message table has entries the code never reads. Closeness sees a message only through its
codeword, so a close message stays close when those entries change, and no finite list of tables
holds all of them. -/

/-- **A close message has a close variant that is none of finitely many tables.** With `0 ≠ 1` and
an encoding that reads `k` symbols: change entry `k + i` to differ from the `i`-th candidate there. -/
theorem close_variant [DecidableEq F] (h01 : (zero : F) ≠ one) (enc : (Nat → F) → Nat → F) (k : Nat)
    (hread : EncReads enc k) (N a : Nat) (w u : Nat → F) (hu : CloseTo enc N a w u)
    (cands : List (Nat → F)) :
    ∃ v, MsgEq k v u ∧ CloseTo enc N a w v ∧ ∀ c ∈ cands, v ≠ c := by
  let v : Nat → F := fun j =>
    if j < k then u j else
      match cands[j - k]? with
      | some c => if c j = zero then one else zero
      | none => zero
  have hvu : MsgEq k v u := fun j hj => by simp only [v, hj, ↓reduceIte]
  refine ⟨v, hvu, ?_, fun c hc heq => ?_⟩
  · obtain ⟨S, hS, hN, ha, hag⟩ := hu
    exact ⟨S, hS, hN, ha, fun x hx => by rw [hread v u hvu]; exact hag x hx⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hval := congrFun heq (k + i)
    simp only [v, show ¬ k + i < k by omega, ↓reduceIte, show k + i - k = i by omega,
      List.getElem?_eq_getElem hi] at hval
    by_cases h0 : cands[i] (k + i) = zero
    · rw [ite_eq_left h0, h0] at hval; exact h01 hval.symm
    · rw [ite_eq_right h0] at hval; exact h0 hval.symm

/-- **Equality of tables cannot be asked of close messages.** If the phase words are jointly close
to some messages, then at every coin `c` and for every finite list `jl` of tuples, some message
close to the combination equals, as a table, the combination of no tuple of `jl`. So an event
"a close message is not the combination of a tuple of the list", stated with equality of tables,
holds at every coin; `MutualAgreement` states it with `MsgEq k`. -/
theorem strict_equality_unmeetable [DecidableEq F] (h01 : (zero : F) ≠ one) (enc : (Nat → F) → Nat → F)
    (hlin : EncLinear enc) (k : Nat) (hread : EncReads enc k) (N a : Nat) (ws ms : List (Nat → F))
    (h : JointAgree enc N a ws ms) (c : Nat → F) (jl : List (List (Nat → F))) :
    ∃ u, CloseTo enc N a (combAt c ws) u ∧ ∀ ms' ∈ jl, u ≠ combMsg c ms' := by
  obtain ⟨v, -, hv, hne⟩ := close_variant h01 enc k hread N a _ _ (comb_agree enc hlin N a ws ms h c)
    (jl.map (combMsg c))
  exact ⟨v, hv, fun ms' hms' => hne _ (List.mem_map.mpr ⟨ms', hms', rfl⟩)⟩

/-! ## The claims

Phase `p` ends its stages with a linear claim `L(m_p) = v_p` on its table's message at the common
point (`L` linear: the claim functional, e.g. the multilinear extension at the stage point). The
joint opening proves ONE claim, `L(u) = Σ_p coef(γ, p) v_p`, about a codeword `u` close to the
combination. The step back to every `v_p` has two parts.

1. *Mutual correlated agreement* (`MutualAgreement`, hypothesis). For all but `εMCA` coins,
   every message close to the combination is, on its first `k` symbols, the combination of one
   tuple of the joint list: tuples of messages jointly close to the words, at most `l` of them by
   list decoding. This is [CWYZ26]'s mutual correlated agreement.
2. *Batching over the same coins* (`hbat`). For a tuple of the joint list whose claims are false
   (`L(ms_p) ≠ v_p` for some `p`), the combination `Σ coef(γ, p) L(ms_p)` equals
   `Σ coef(γ, p) v_p` for at most `B` coins. Union over the list gives `l · B`.

At every other coin, every list member of the combination fails the combined claim, and the
single-word opening (`hopen`) bounds acceptance by `num / den`. -/

/-- The claim functional is linear. -/
def ClaimLinear (L : (Nat → F) → F) : Prop :=
  ∀ (c : Nat → F) (ms : List (Nat → F)), L (combMsg c ms) = LinearBatch.comb c (ms.map L)

/-- **Mutual correlated agreement** (hypothesis, [CWYZ26]): for the words `ws` and their joint list
`jl`, the coins at which some message close to the combination is, on its first `k` symbols, the
combination of no tuple of `jl` are at most `εMCA`. Instance: `Rep3.mca`. -/
def MutualAgreement {C : Type} (Cs : List C) (coef : C → Nat → F) (enc : (Nat → F) → Nat → F) (N a k : Nat)
    (ws : List (Nat → F)) (jl : List (List (Nat → F))) (εMCA : Nat) : Prop :=
  (Cs.filter fun γ => @decide (∃ u, CloseTo enc N a (combAt (coef γ) ws) u ∧
      ∀ ms ∈ jl, ¬ MsgEq k u (combMsg (coef γ) ms))
    (Classical.propDecidable _)).length ≤ εMCA

set_option linter.unusedSimpArgs false in
theorem length_filter_or {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter fun x => p x || q x).length ≤ (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;>
      simp only [hp, hq, Bool.or_self, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ite_true, ite_false,
        Bool.false_eq_true, List.length_cons] <;> omega

/-- **Soundness of the joint opening, claims included.** Words `ws` of the phases (each a fixed
function of the earlier transcript; the bound holds for every value of it), their joint list `jl`
(`l = jl.length` tuples), the phases' claimed values `vs` under the linear claim functional `L`,
coins `Cs` drawn after the last root, the single-word opening's coins `Ys` with verdict `acc γ y` on
the combined word and the combined claim `comb (coef γ) vs`.

If every tuple of the joint list fails some phase's claim (`hfalse`), the pairs on which the joint
opening accepts are at most `((εMCA + l · B) · den + |Cs| · num) · |Ys|` out of
`|Cs| · |Ys| · den`.

Who discharges each hypothesis (`Rep3.bound` meets all of them on one small instance):
- `hlinL`, `hreadL`: the claim is a linear functional of the message's first `k` symbols;
- `hmca`: [CWYZ26] mutual correlated agreement, with the `k`-word numerator in
  `Dsig.ConcreteSecurity` (to be written);
- `hbat`: the batching coins (`LinearBatch.powers_bat`, `eq_bat`);
- `hopen`: the single-word opening on the combined word (`binPcs_opening_sound`: when every list
  member fails the claim, acceptance is rare). -/
theorem joint_claims_sound {C Y : Type} [DecidableEq F] (Cs : List C) (Ys : List Y) (coef : C → Nat → F)
    (enc : (Nat → F) → Nat → F) (N a k : Nat) (L : (Nat → F) → F) (hlinL : ClaimLinear L)
    (hreadL : ∀ u v, MsgEq k u v → L u = L v)
    (ws : List (Nat → F)) (jl : List (List (Nat → F))) (vs : List F)
    (εMCA B num den : Nat)
    (hmca : MutualAgreement Cs coef enc N a k ws jl εMCA)
    (hbat : ∀ ms ∈ jl, ms.map L ≠ vs →
      (Cs.filter fun γ => decide (LinearBatch.comb (coef γ) (ms.map L) = LinearBatch.comb (coef γ) vs)).length ≤ B)
    (hfalse : ∀ ms ∈ jl, ms.map L ≠ vs)
    (acc : C → Y → Bool)
    (hopen : ∀ γ ∈ Cs, (∀ u, CloseTo enc N a (combAt (coef γ) ws) u → L u ≠ LinearBatch.comb (coef γ) vs) →
      (Ys.filter (acc γ)).length * den ≤ num * Ys.length) :
    ((coinPairs Cs Ys).filter fun p => acc p.1 p.2).length * den
      ≤ ((εMCA + jl.length * B) * den + Cs.length * num) * Ys.length := by
  let mcaBad : C → Bool := fun γ =>
    @decide (∃ u, CloseTo enc N a (combAt (coef γ) ws) u ∧ ∀ ms ∈ jl, ¬ MsgEq k u (combMsg (coef γ) ms))
      (Classical.propDecidable _)
  let batBad : C → Bool := fun γ =>
    jl.any fun ms => decide (LinearBatch.comb (coef γ) (ms.map L) = LinearBatch.comb (coef γ) vs)
  have hb : (Cs.filter batBad).length * 1 ≤ jl.length * B :=
    length_filter_any_mul_le Cs jl
      (fun ms γ => decide (LinearBatch.comb (coef γ) (ms.map L) = LinearBatch.comb (coef γ) vs)) 1 B
      (fun ms hms => by rw [Nat.mul_one]; exact hbat ms hms (hfalse ms hms))
  have h1 : (Cs.filter fun γ => mcaBad γ || batBad γ).length ≤ εMCA + jl.length * B := by
    have := length_filter_or Cs mcaBad batBad
    rw [Nat.mul_one] at hb
    have hm : (Cs.filter mcaBad).length ≤ εMCA := hmca
    omega
  refine two_stage_weighted_le Cs Ys (fun γ => mcaBad γ || batBad γ) (fun p => acc p.1 p.2)
    (εMCA + jl.length * B) num den h1 (fun γ hγ hgood => hopen γ hγ (fun u hu hv => ?_))
  simp only [Bool.or_eq_false_iff] at hgood
  obtain ⟨hm, hbt⟩ := hgood
  have hex : ∃ ms ∈ jl, MsgEq k u (combMsg (coef γ) ms) := by
    refine Classical.byContradiction fun hno => ?_
    have : mcaBad γ = true :=
      @decide_eq_true _ (Classical.propDecidable _) ⟨u, hu, fun ms hms he => hno ⟨ms, hms, he⟩⟩
    rw [hm] at this; exact absurd this (by decide)
  obtain ⟨ms, hms, hue⟩ := hex
  have hv' : L (combMsg (coef γ) ms) = LinearBatch.comb (coef γ) vs := by rw [← hreadL u _ hue]; exact hv
  have : batBad γ = true := List.any_eq_true.mpr ⟨ms, hms, by rw [← hlinL]; exact decide_eq_true hv'⟩
  rw [hbt] at this; exact absurd this (by decide)

/-! ## An instance: two phases under the three-fold repetition code over `GF(2)`

Every hypothesis of `joint_claims_sound`, met together, with the bound attained. The code repeats
one symbol three times (`k = 1`, `N = 3`); closeness is agreement on two positions. Phase `0`
commits the codeword of `0` with position `2` wrong, phase `1` the codeword of `1` with position
`2` wrong, so the two words are jointly close to `(0, 1)` on positions `0, 1`. The coin `γ ∈ GF(2)`
combines them as `w₀ + γ w₁`. The claims are the message symbols; phase `1` claims `0`, which is
false. The opening is the ideal one: it accepts when the symbol the combination decodes to is the
combined claim. Of the two coins, `γ = 0` hides the false claim and the opening accepts there:
one pair of two, which is `l · B = 1`. -/

namespace Rep3

open Dsig.BinField (GF2)

/-- The repetition code: every position holds the message's symbol. -/
def enc : (Nat → GF2) → Nat → GF2 := fun u _ => u 0
/-- Phase `0`'s word: the codeword of `0`, position `2` wrong. -/
def w0 : Nat → GF2 := fun x => (x == 2 : Bool)
/-- Phase `1`'s word: the codeword of `1`, position `2` wrong. -/
def w1 : Nat → GF2 := fun x => (x != 2 : Bool)
def m0 : Nat → GF2 := fun _ => (false : Bool)
def m1 : Nat → GF2 := fun _ => (true : Bool)
/-- The combination `w₀ + γ w₁`. -/
def coef (γ : GF2) : Nat → GF2
  | 0 => (true : Bool)
  | _ => γ
/-- The claim functional: the message's symbol. -/
def L : (Nat → GF2) → GF2 := fun u => u 0
/-- The claimed values: phase `1`'s is false. -/
def vs : List GF2 := [(false : Bool), (false : Bool)]
/-- The ideal opening of the combined word: it decodes to the symbol `γ`, and the combined claim is
`0`. -/
def acc (γ : GF2) (_ : Unit) : Bool := !γ
/-- The coins. -/
def coins : List GF2 := [(false : Bool), (true : Bool)]

theorem encLinear : EncLinear enc := fun c ms x => by
  show LinearBatch.comb c (ms.map fun m => m 0) = LinearBatch.comb c ((ms.map enc).map fun w => w x)
  rw [List.map_map]
  rfl

theorem encReads : EncReads enc 1 := fun u v h => by
  funext x
  exact h 0 (by decide)

theorem claimLinear : ClaimLinear L := fun _ _ => rfl

theorem claimReads : ∀ u v : Nat → GF2, MsgEq 1 u v → L u = L v := fun _ _ h => h 0 (by decide)

/-- The two words are jointly close to `(0, 1)`, on positions `0` and `1`. -/
theorem jointAgree : JointAgree enc 3 2 [w0, w1] [m0, m1] := by
  refine ⟨rfl, [0, 1], by decide, by decide, by decide, fun i hi hm x hx => ?_⟩
  have hi2 : i < 2 := hi
  have hi01 : i = 0 ∨ i = 1 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hi01 with rfl | rfl <;> rcases hx with rfl | rfl <;> rfl

/-- Two distinct positions of a block of three include position `0` or `1`. -/
theorem mem_zero_or_one : ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < 3) → 2 ≤ S.length → 0 ∈ S ∨ 1 ∈ S
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | x :: y :: _, hnd, hb, _ => by
    have hx := hb x (by simp)
    have hy := hb y (by simp)
    have hxy : x ≠ y := by
      intro e
      subst e
      simp at hnd
    by_cases h0 : x = 0
    · subst h0; exact Or.inl (by simp)
    by_cases h1 : x = 1
    · subst h1; exact Or.inr (by simp)
    by_cases h0' : y = 0
    · subst h0'; exact Or.inl (by simp)
    by_cases h1' : y = 1
    · subst h1'; exact Or.inr (by simp)
    omega

theorem comb_at_01 (γ : GF2) : combAt (coef γ) [w0, w1] 0 = γ ∧ combAt (coef γ) [w0, w1] 1 = γ := by
  cases γ <;> exact ⟨rfl, rfl⟩

theorem combMsg_0 (γ : GF2) : combMsg (coef γ) [m0, m1] 0 = γ := by
  cases γ <;> rfl

/-- The combination at the coin `γ` decodes to the symbol `γ` and to nothing else. -/
theorem close_symbol (γ : GF2) (u : Nat → GF2) (h : CloseTo enc 3 2 (combAt (coef γ) [w0, w1]) u) :
    u 0 = γ := by
  obtain ⟨S, hS, hN, ha, hag⟩ := h
  rcases mem_zero_or_one S hS hN ha with h0 | h1
  · have := hag 0 h0
    rw [(comb_at_01 γ).1] at this
    exact this.symm
  · have := hag 1 h1
    rw [(comb_at_01 γ).2] at this
    exact this.symm

/-- The combination at the coin `γ` is close to the message `γ`. -/
theorem close_of (γ : GF2) (u : Nat → GF2) (hu : u 0 = γ) : CloseTo enc 3 2 (combAt (coef γ) [w0, w1]) u := by
  refine ⟨[0, 1], by decide, by decide, by decide, fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [(comb_at_01 γ).1]; exact hu.symm
  · rw [(comb_at_01 γ).2]; exact hu.symm

/-- **`MutualAgreement` is met with no bad coin**: the joint list is the one tuple `(0, 1)`. -/
theorem mca : MutualAgreement coins coef enc 3 2 1 [w0, w1] [[m0, m1]] 0 := by
  unfold MutualAgreement
  refine Nat.le_of_eq (List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun γ _ hb => ?_))
  obtain ⟨u, hu, hne⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hb
  refine hne [m0, m1] (by simp) fun j hj => ?_
  have hj0 : j = 0 := by omega
  subst hj0
  rw [close_symbol γ u hu, combMsg_0]

theorem bat : ∀ ms ∈ [[m0, m1]], ms.map L ≠ vs →
    (coins.filter fun γ => decide (LinearBatch.comb (coef γ) (ms.map L) = LinearBatch.comb (coef γ) vs)).length ≤ 1 := by
  intro ms hms _
  rw [List.mem_singleton] at hms
  subst hms
  decide

theorem claims_false : ∀ ms ∈ [[m0, m1]], ms.map L ≠ vs := by
  intro ms hms
  rw [List.mem_singleton] at hms
  subst hms
  decide

/-- The ideal opening never accepts a combined claim that every close message fails. -/
theorem opening : ∀ γ ∈ coins,
    (∀ u, CloseTo enc 3 2 (combAt (coef γ) [w0, w1]) u → L u ≠ LinearBatch.comb (coef γ) vs) →
    ([()].filter (acc γ)).length * 1 ≤ 0 * [()].length := by
  intro γ _ h
  cases γ
  · exact absurd rfl (h m0 (close_of _ m0 rfl))
  · decide

/-- **Every hypothesis of `joint_claims_sound` at once**: the joint opening of the two phases
accepts on at most one of the two coin pairs. -/
theorem bound : ((coinPairs coins [()]).filter fun p => acc p.1 p.2).length * 1 ≤ 1 :=
  Nat.le_trans
    (joint_claims_sound coins [()] coef enc 3 2 1 L claimLinear claimReads [w0, w1] [[m0, m1]] vs 0 1 0 1
      mca bat claims_false acc opening)
    (by decide)

/-- The bound is attained: the coin `γ = 0` hides phase `1`'s false claim. -/
example : ((coinPairs coins [()]).filter fun p => acc p.1 p.2).length = 1 := by decide

/-- Comparing tables by equality, the same instance has a close message outside the list at every
coin (`strict_equality_unmeetable`). -/
example (γ : GF2) : ∃ u, CloseTo enc 3 2 (combAt (coef γ) [w0, w1]) u ∧
    ∀ ms' ∈ [[m0, m1]], u ≠ combMsg (coef γ) ms' :=
  strict_equality_unmeetable (by decide) enc encLinear 1 encReads 3 2 [w0, w1] [m0, m1] jointAgree
    (coef γ) [[m0, m1]]

end Rep3

/-! ## The cost line -/

/-- Query-phase bytes of a joint opening of `phases` trees: each query opens one fiber of `fiber`
bytes and one path of `path` bytes in EVERY phase's tree, plus the shared later-stage fibers and the
one final polynomial. A second phase therefore costs its committed bits at commitment and one
fiber plus one path per query here, not a second final polynomial or grinding site. -/
def jointQueryBytes (queries phases fiber path laterFibers finalPoly : Nat) : Nat :=
  queries * (phases * (fiber + path) + laterFibers) + finalPoly

/-- Against separate openings (`phases` full openings), the joint opening saves `phases - 1`
final polynomials and later-stage fiber sets. -/
theorem jointQueryBytes_le_separate (q k f p l fp : Nat) (hk : 1 ≤ k) :
    jointQueryBytes q k f p l fp ≤ k * jointQueryBytes q 1 f p l fp := by
  unfold jointQueryBytes
  have e1 : q * (k * (f + p) + l) = k * (q * (f + p)) + q * l := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  have e2 : k * (q * (1 * (f + p) + l) + fp) = k * (q * (f + p)) + k * (q * l) + k * fp := by
    rw [Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have h1 : q * l ≤ k * (q * l) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : fp ≤ k * fp := Nat.le_mul_of_pos_left _ (by omega)
  rw [e1, e2]
  omega

#assert_std_axioms comb_agree close_variant strict_equality_unmeetable joint_claims_sound
  jointQueryBytes_le_separate Rep3.mca Rep3.bound

end Dsig.Spine.JointOpening

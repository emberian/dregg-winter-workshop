import Dsig.Sidecar.Expr
import Dsig.Sidecar.Succinct
import Dsig.Curves.Fp25519

/-!
# `Dsig.Sidecar.VerifierArith` — the sidecar verifier's arithmetic on the values it reads, as a circuit

The verifier of a standalone sidecar proof (`Sidecar::verify`, `quad_gkr::verify_layers`,
`basefold::verify` in `dsig-v2/crates/dsig-sidecar`) does two kinds of work: Keccak-p permutations
(the transcript that draws every challenge, the Merkle paths of the opened leaves) and field
arithmetic over values it reads from the proof and from the transcript. This module states the
arithmetic part that carries the proof's claim from the GKR's output to the opening's last check,
as functions over those values (`Arith`), and compiles it into a layered quadratic circuit
(`circuit`) whose meaning is `Arith` (`circuit_sound`). A later prime-field proof can then carry
the previous proof's arithmetic as copies of this circuit, while a binary-field node replays the
hashing (`Dsig.Sidecar.TwoField`).

## What `Arith` is, step by step (each line is the Rust it models)

* A sum-check round with messages `p(0), p(2)` (and `p(3)` in a layer's last round when a layer
  follows) and challenge `r` maps a claim `c` to `p(r)`, with `p(1) = c - p(0)`: `roundStep`
  (`eval_deg2`, `eval_deg3`; `i2`, `i6` are the field's `2⁻¹`, `6⁻¹`). A phase folds its rounds:
  `phaseV` (`verify_phase`, `sumcheck_check_round`).
* GKR layer `j` (`layerV`): phase 1 from the incoming claim plus `s1`, phase 2 from its result plus
  `s2`; the layer leaves three mask terms `s1`, `s2`, `v2 - y_u c y_v` (with `c` the layer's wiring
  at the round's points, `eval_wiring`) and the next claim `α y_u + β y_v`. The first layer's
  claim is `0`.
* The batched linear claim (`build_final_linear_claim`): `batchV` is the input layer's claim minus
  the known part of the input's extension `kw`, plus the pins' claims `pw`, plus the mask terms
  under consecutive powers of `η` starting at `e0` (`LinearBatch::next_scale`).
* The opening (`basefold::verify`, `openOk`): `fold0` rounds from the batched claim, then
  `g = c + β mask_claim`, then every later round's sum-check rounds, and the last check
  `⟨final_poly, W_folded⟩ = g`.

The values `c` (each layer's wiring), `kw`, `pw`, `e0` and `W_folded` depend only on the circuit,
the public input and the challenges: `Arith` takes them as *weights*. Their closed forms are
`Succinct.wiringMle_stack`, `Succinct.input_claim` / `pin_one` and `Succinct.foldAll_term_le` /
`foldAll_term_gt` (`Weights` names each one's meaning), so a receiver of many proofs of the same
circuit evaluates them as claims on fixed polynomials, as the cycle evaluates its keys' weights.
What `Arith` leaves out of the verifier's arithmetic is the opening's query phase: each opened fiber
folded by the round challenges and compared along the rounds (`domain.fold_fiber`,
`eval_folded_batch`), which reads the domain's twiddles.

## The circuit

Input slot `0` is the one; `1` is `η`, `2` is `e0`, `3` is `kw`, `4` is `pw`. GKR layer `j` sits at
its base `b` (layers in order from slot `5`): `s1, y_u, s2, y_v, c, α, β` at `b .. b + 6`, then phase
1 and phase 2, each round five slots `p(0), p(2), p(3), r, out` (`out` holds the round's result,
a checkpoint the prover writes, so every residual has degree at most six). Then the `3 D` powers of
`η`, then the opening: `mask_claim, β, the batched claim`, its rounds, and the `final_poly` and
`W_folded` pairs. Every residual is `checkpoint - step` (`phaseRes`, `layerRes`), and the last is
`⟨final, W⟩ - g`. `circuit_sound`: wherever the compiled circuit holds, `Arith` holds on the values
read at those slots (`readLayers`, `readOpen`).
-/

namespace Dsig.Sidecar.VerifierArith

open Dsig.Sidecar Dsig.Sidecar.Ex

set_option autoImplicit false

variable {q : Nat} [NeZero q]

/-! ## The model verifier's arithmetic -/

/-- `eval_deg2`: the degree-2 polynomial through `(0, p0), (1, p1), (2, p2)` at `r`. -/
def deg2 (i2 p0 p1 p2 r : Fin q) : Fin q :=
  p0 * (1 - r) * (2 - r) * i2 + p1 * r * (2 - r) + p2 * r * (r - 1) * i2

/-- `eval_deg3`: the cubic through `(0, p0) .. (3, p3)` at `r`. -/
def deg3 (i2 i6 p0 p1 p2 p3 r : Fin q) : Fin q :=
  p0 * (-((r - 1) * (r - 2) * (r - 3)) * i6) + p1 * (r * (r - 2) * (r - 3) * i2) +
    p2 * (-(r * (r - 1) * (r - 3)) * i2) + p3 * (r * (r - 1) * (r - 2) * i6)

/-- One sum-check round as read: `p(0)`, `p(2)`, `p(3)` when the round is cubic, the challenge. -/
structure RoundV (q : Nat) where
  p0 : Fin q
  p2 : Fin q
  p3 : Option (Fin q)
  r : Fin q

/-- The claim after one round, from the claim before it (`p(1) = c - p(0)`). -/
def roundStep (i2 i6 : Fin q) (c : Fin q) (x : RoundV q) : Fin q :=
  match x.p3 with
  | none => deg2 i2 x.p0 (c - x.p0) x.p2 x.r
  | some p3 => deg3 i2 i6 x.p0 (c - x.p0) x.p2 p3 x.r

/-- `verify_phase`: the claim after every round. -/
def phaseV (i2 i6 : Fin q) (c : Fin q) (rs : List (RoundV q)) : Fin q := rs.foldl (roundStep i2 i6) c

/-- One GKR layer's values: its messages, the wiring weight `c`, the next layer's `α, β`. -/
structure LayerV (q : Nat) where
  s1 : Fin q
  ph1 : List (RoundV q)
  yu : Fin q
  s2 : Fin q
  ph2 : List (RoundV q)
  yv : Fin q
  c : Fin q
  alpha : Fin q
  beta : Fin q

/-- One layer from its incoming claim: its three mask terms and the next claim. -/
def layerV (i2 i6 : Fin q) (claim : Fin q) (l : LayerV q) : List (Fin q) × Fin q :=
  let v2 := phaseV i2 i6 (phaseV i2 i6 (claim + l.s1) l.ph1 + l.s2) l.ph2
  ([l.s1, l.s2, v2 - l.yu * l.c * l.yv], l.alpha * l.yu + l.beta * l.yv)

/-- Every layer in order: the mask terms of all layers and the input layer's claim. -/
def gkrV (i2 i6 : Fin q) : Fin q → List (LayerV q) → List (Fin q) × Fin q
  | claim, [] => ([], claim)
  | claim, l :: ls => ((layerV i2 i6 claim l).1 ++ (gkrV i2 i6 (layerV i2 i6 claim l).2 ls).1,
      (gkrV i2 i6 (layerV i2 i6 claim l).2 ls).2)

/-- `Σ_i e0 η^i m_i`. -/
def powSum (eta : Fin q) : Fin q → List (Fin q) → Fin q
  | _, [] => 0
  | e, m :: ms => e * m + powSum eta (e * eta) ms

/-- The batched linear claim the opening proves. -/
def batchV (eta e0 kw pw claimIn : Fin q) (ms : List (Fin q)) : Fin q :=
  claimIn - kw + pw + powSum eta e0 ms

/-- `Σ_i a_i b_i`. -/
def dot : List (Fin q) → List (Fin q) → Fin q
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- The opening's values: `fold0` rounds, `mask_claim`, `β`, the later rounds' sum-check rounds,
`final_poly` and the folded weights `W_folded`. -/
structure OpenV (q : Nat) where
  fold0 : List (RoundV q)
  mask : Fin q
  beta : Fin q
  rounds : List (RoundV q)
  final : List (Fin q)
  wf : List (Fin q)

/-- The opening's claim checks from the batched claim. -/
def openOk (i2 i6 : Fin q) (claim : Fin q) (o : OpenV q) : Prop :=
  dot o.final o.wf = phaseV i2 i6 (phaseV i2 i6 claim o.fold0 + o.beta * o.mask) o.rounds

/-- **The model verifier's arithmetic.** From the layers' values and the weights `η, e0, kw, pw`,
the batched claim the GKR leaves passes the opening's claim checks. -/
def Arith (i2 i6 : Fin q) (ls : List (LayerV q)) (eta e0 kw pw : Fin q) (o : OpenV q) : Prop :=
  openOk i2 i6 (batchV eta e0 kw pw (gkrV i2 i6 0 ls).2 (gkrV i2 i6 0 ls).1) o

/-! ## Residuals with checkpoints -/

/-- `eval_deg2` / `eval_deg3` as an expression: round `b`'s slots `p(0), p(2), p(3), r` at
`b, b + 1, b + 2, b + 3`, incoming claim `e`. -/
def stepEx (c2 c6 : Nat) (cub : Bool) (b : Nat) (e : Ex) : Ex :=
  let p0 := var b; let p1 := e - var b; let p2 := var (b + 1); let p3 := var (b + 2); let r := var (b + 3)
  if cub then
    p0 * (-((r - 1) * (r - 2) * (r - 3)) * const c6) + p1 * (r * (r - 2) * (r - 3) * const c2) +
      p2 * (-(r * (r - 1) * (r - 3)) * const c2) + p3 * (r * (r - 1) * (r - 2) * const c6)
  else p0 * (1 - r) * (2 - r) * const c2 + p1 * r * (2 - r) + p2 * r * (r - 1) * const c2

/-- A phase of `n` rounds from base `b` and incoming claim `e`: round `k`'s result `out` (slot
`b + 5 k + 4`) minus its step; the last round is cubic when `cub`. -/
def phaseRes (c2 c6 : Nat) (cub : Bool) : Nat → Nat → Ex → List Ex
  | _, 0, _ => []
  | b, n + 1, e => (var (b + 4) - stepEx c2 c6 (cub && n == 0) b e) :: phaseRes c2 c6 cub (b + 5) n (var (b + 4))

/-- The phase's result: the last round's `out`, or `e` with no rounds. -/
def phaseOut : Nat → Nat → Ex → Ex
  | _, 0, e => e
  | b, n + 1, _ => phaseOut (b + 5) n (var (b + 4))

/-- The rounds read at those slots. -/
def readPhase (V : Nat → Fin q) (cub : Bool) : Nat → Nat → List (RoundV q)
  | _, 0 => []
  | b, n + 1 => ⟨V b, V (b + 1), if cub && n == 0 then some (V (b + 2)) else none, V (b + 3)⟩ ::
      readPhase V cub (b + 5) n

theorem ev_stepEx (c2 c6 : Nat) (V : Nat → Fin q) (cub : Bool) (b : Nat) (e : Ex) (p3 : Option (Fin q))
    (hp3 : p3 = if cub then some (V (b + 2)) else none) :
    ev V (stepEx c2 c6 cub b e) =
      roundStep (Fin.ofNat q c2) (Fin.ofNat q c6) (ev V e) ⟨V b, V (b + 1), p3, V (b + 3)⟩ := by
  subst hp3
  cases cub <;> simp [stepEx, roundStep, deg2, deg3] <;> rfl

theorem phase_sound (c2 c6 : Nat) (V : Nat → Fin q) (cub : Bool) :
    ∀ (n b : Nat) (e : Ex), (∀ x ∈ phaseRes c2 c6 cub b n e, ev V x = 0) →
      ev V (phaseOut b n e) = phaseV (Fin.ofNat q c2) (Fin.ofNat q c6) (ev V e) (readPhase V cub b n)
  | 0, b, e, _ => rfl
  | n + 1, b, e, h => by
    have h0 := h _ (List.mem_cons_self ..)
    rw [ev_sub, sub_eq_zero_iff, ev_var] at h0
    have ih := phase_sound c2 c6 V cub n (b + 5) (var (b + 4)) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [phaseOut, readPhase, phaseV, List.foldl_cons] at ih ⊢
    rw [ih, ev_var, h0, ev_stepEx c2 c6 V (cub && n == 0) b e (if cub && n == 0 then some (V (b + 2)) else none) rfl]
where
  sub_eq_zero_iff {a b : Fin q} : a - b = 0 ↔ a = b := ⟨fun h => by grind, fun h => by subst h; grind⟩

/-! ## GKR layers -/

/-- Rounds a layer's phases have: `log_in`, the same for both. -/
def layerSize (n : Nat) : Nat := 7 + 10 * n

/-- Layer at base `b` with `n` rounds a phase (cubic last rounds when `cub`), incoming claim `e`:
its residuals. -/
def layerRes (c2 c6 : Nat) (b n : Nat) (cub : Bool) (e : Ex) : List Ex :=
  phaseRes c2 c6 cub (b + 7) n (e + var b) ++
    phaseRes c2 c6 cub (b + 7 + 5 * n) n (phaseOut (b + 7) n (e + var b) + var (b + 2))

/-- The layer's mask terms and next claim, as expressions. -/
def layerMasks (b n : Nat) (e : Ex) : List Ex :=
  [var b, var (b + 2),
    phaseOut (b + 7 + 5 * n) n (phaseOut (b + 7) n (e + var b) + var (b + 2)) - var (b + 1) * var (b + 4) * var (b + 3)]

def layerNext (b : Nat) : Ex := var (b + 5) * var (b + 1) + var (b + 6) * var (b + 3)

def readLayer (V : Nat → Fin q) (b n : Nat) (cub : Bool) : LayerV q :=
  ⟨V b, readPhase V cub (b + 7) n, V (b + 1), V (b + 2), readPhase V cub (b + 7 + 5 * n) n, V (b + 3), V (b + 4),
    V (b + 5), V (b + 6)⟩

theorem layer_sound (c2 c6 : Nat) (V : Nat → Fin q) (b n : Nat) (cub : Bool) (e : Ex)
    (h : ∀ x ∈ layerRes c2 c6 b n cub e, ev V x = 0) :
    (layerMasks b n e).map (ev V) = (layerV (Fin.ofNat q c2) (Fin.ofNat q c6) (ev V e) (readLayer V b n cub)).1 ∧
      ev V (layerNext b) = (layerV (Fin.ofNat q c2) (Fin.ofNat q c6) (ev V e) (readLayer V b n cub)).2 := by
  have h1 := phase_sound c2 c6 V cub n (b + 7) (e + var b) fun x hx => h x (List.mem_append_left _ hx)
  have h2 := phase_sound c2 c6 V cub n (b + 7 + 5 * n) _ fun x hx => h x (List.mem_append_right _ hx)
  simp only [ev_add, ev_var] at h1 h2
  refine ⟨?_, ?_⟩
  · simp only [layerMasks, layerV, readLayer, List.map_cons, List.map_nil, ev_var, ev_sub, ev_mul, h2, h1]
  · simp only [layerNext, layerV, readLayer, ev_add, ev_mul, ev_var]

/-- The layers' shape: rounds a phase and whether the last round is cubic (a layer follows). -/
abbrev Shape := List (Nat × Bool)

/-- Every layer from base `b` and incoming claim `e`: residuals, mask terms, the input claim. -/
def gkrRes (c2 c6 : Nat) : Nat → Ex → Shape → List Ex
  | _, _, [] => []
  | b, e, (n, cub) :: ls => layerRes c2 c6 b n cub e ++ gkrRes c2 c6 (b + layerSize n) (layerNext b) ls

def gkrMasks : Nat → Ex → Shape → List Ex
  | _, _, [] => []
  | b, e, (n, _) :: ls => layerMasks b n e ++ gkrMasks (b + layerSize n) (layerNext b) ls

def gkrOut : Nat → Ex → Shape → Ex
  | _, e, [] => e
  | b, _, (n, _) :: ls => gkrOut (b + layerSize n) (layerNext b) ls

def readLayers (V : Nat → Fin q) : Nat → Shape → List (LayerV q)
  | _, [] => []
  | b, (n, cub) :: ls => readLayer V b n cub :: readLayers V (b + layerSize n) ls

def gkrSize : Shape → Nat
  | [] => 0
  | (n, _) :: ls => layerSize n + gkrSize ls

theorem gkr_sound (c2 c6 : Nat) (V : Nat → Fin q) :
    ∀ (sh : Shape) (b : Nat) (e : Ex), (∀ x ∈ gkrRes c2 c6 b e sh, ev V x = 0) →
      (gkrMasks b e sh).map (ev V) = (gkrV (Fin.ofNat q c2) (Fin.ofNat q c6) (ev V e) (readLayers V b sh)).1 ∧
        ev V (gkrOut b e sh) = (gkrV (Fin.ofNat q c2) (Fin.ofNat q c6) (ev V e) (readLayers V b sh)).2
  | [], b, e, _ => ⟨rfl, rfl⟩
  | (n, cub) :: ls, b, e, h => by
    have hl := layer_sound c2 c6 V b n cub e fun x hx => h x (List.mem_append_left _ hx)
    have ih := gkr_sound c2 c6 V ls (b + layerSize n) (layerNext b) fun x hx => h x (List.mem_append_right _ hx)
    rw [hl.2] at ih
    simp only [gkrMasks, gkrOut, readLayers, gkrV, List.map_append, hl.1, ih.1, ih.2, and_self]

/-! ## The powers of `η` and the batched claim -/

/-- Slots `p .. p + m - 1` hold `e0 η, e0 η², …` (from `e`, the expression of `e0`): residuals. -/
def powRes : Nat → Nat → Ex → List Ex
  | _, 0, _ => []
  | p, m + 1, e => (var p - e * var 1) :: powRes (p + 1) m (var p)

/-- `Σ_i (e0 η^i) m_i` with the powers read from their slots. -/
def powSumEx : Nat → Ex → List Ex → Ex
  | _, _, [] => 0
  | p, e, m :: ms => e * m + powSumEx (p + 1) (var p) ms

theorem powSum_sound (V : Nat → Fin q) :
    ∀ (ms : List Ex) (p : Nat) (e : Ex), (∀ x ∈ powRes p ms.length e, ev V x = 0) →
      ev V (powSumEx p e ms) = powSum (V 1) (ev V e) (ms.map (ev V))
  | [], p, e, _ => by simp [powSumEx, powSum]
  | m :: ms, p, e, h => by
    have h0 := h _ (List.mem_cons_self ..)
    rw [ev_sub, phase_sound.sub_eq_zero_iff, ev_var, ev_mul, ev_var] at h0
    have ih := powSum_sound V ms (p + 1) (var p) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [powSumEx, powSum, List.map_cons, ev_add, ev_mul, ih, ev_var, h0]

/-! ## The opening -/

/-- `Σ_i var (f + 2 i) * var (f + 2 i + 1)`. -/
def dotEx : Nat → Nat → Ex
  | _, 0 => 0
  | f, L + 1 => var f * var (f + 1) + dotEx (f + 2) L

def readFinal (V : Nat → Fin q) : Nat → Nat → List (Fin q)
  | _, 0 => []
  | f, L + 1 => V f :: readFinal V (f + 2) L

def readWf (V : Nat → Fin q) : Nat → Nat → List (Fin q)
  | _, 0 => []
  | f, L + 1 => V (f + 1) :: readWf V (f + 2) L

theorem dot_sound (V : Nat → Fin q) : ∀ (L f : Nat), ev V (dotEx f L) = dot (readFinal V f L) (readWf V f L)
  | 0, f => by simp [dotEx, readFinal, readWf, dot]
  | L + 1, f => by simp only [dotEx, readFinal, readWf, dot, ev_add, ev_mul, ev_var, dot_sound V L (f + 2)]

/-- The opening's shape: `fold0` rounds, the later rounds' sum-check rounds in all, the length of
`final_poly`. -/
structure OpenShape where
  fold0 : Nat
  rounds : Nat
  finalLen : Nat

/-- The opening at base `o`: `mask_claim, β, B` at `o, o + 1, o + 2` (`B` the batched claim's
checkpoint, equal to `bEx`), the `fold0` rounds, the later rounds, the `final_poly` and `W_folded`
pairs: residuals. -/
def openRes (c2 c6 : Nat) (o : Nat) (s : OpenShape) (bEx : Ex) : List Ex :=
  (var (o + 2) - bEx) ::
    phaseRes c2 c6 false (o + 3) s.fold0 (var (o + 2)) ++
    phaseRes c2 c6 false (o + 3 + 5 * s.fold0) s.rounds (phaseOut (o + 3) s.fold0 (var (o + 2)) + var (o + 1) * var o) ++
    [dotEx (o + 3 + 5 * (s.fold0 + s.rounds)) s.finalLen -
      phaseOut (o + 3 + 5 * s.fold0) s.rounds (phaseOut (o + 3) s.fold0 (var (o + 2)) + var (o + 1) * var o)]

def readOpen (V : Nat → Fin q) (o : Nat) (s : OpenShape) : OpenV q :=
  ⟨readPhase V false (o + 3) s.fold0, V o, V (o + 1), readPhase V false (o + 3 + 5 * s.fold0) s.rounds,
    readFinal V (o + 3 + 5 * (s.fold0 + s.rounds)) s.finalLen, readWf V (o + 3 + 5 * (s.fold0 + s.rounds)) s.finalLen⟩

theorem open_sound (c2 c6 : Nat) (V : Nat → Fin q) (o : Nat) (s : OpenShape) (bEx : Ex)
    (h : ∀ x ∈ openRes c2 c6 o s bEx, ev V x = 0) :
    openOk (Fin.ofNat q c2) (Fin.ofNat q c6) (ev V bEx) (readOpen V o s) := by
  unfold openRes at h
  have hb := h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))
  rw [ev_sub, phase_sound.sub_eq_zero_iff, ev_var] at hb
  have h1 := phase_sound c2 c6 V false s.fold0 (o + 3) (var (o + 2)) fun x hx =>
    h x (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hx)))
  have h2 := phase_sound c2 c6 V false s.rounds (o + 3 + 5 * s.fold0) _ fun x hx =>
    h x (List.mem_append_left _ (List.mem_append_right _ hx))
  have hf := h _ (List.mem_append_right _ (List.mem_singleton_self _))
  rw [ev_sub, phase_sound.sub_eq_zero_iff, dot_sound, h2] at hf
  simp only [ev_add, ev_mul, ev_var, h1, hb] at hf
  simpa only [openOk, readOpen] using hf

/-! ## The whole circuit -/

/-- Slots before the opening: the one, `η, e0, kw, pw`, the layers, the `3 D` powers. -/
def openBase (sh : Shape) : Nat := 5 + gkrSize sh + 3 * sh.length

/-- The batched claim as an expression of the slots. -/
def batchEx (sh : Shape) : Ex :=
  gkrOut 5 0 sh - var 3 + var 4 + powSumEx (5 + gkrSize sh) (var 2) (gkrMasks 5 0 sh)

/-- Every residual of the verifier's arithmetic for layers `sh` and opening `s`. -/
def residuals (c2 c6 : Nat) (sh : Shape) (s : OpenShape) : List Ex :=
  gkrRes c2 c6 5 0 sh ++ powRes (5 + gkrSize sh) (3 * sh.length) (var 2) ++
    openRes c2 c6 (openBase sh) s (batchEx sh)

/-- Slots the circuit reads. -/
def inSize (sh : Shape) (s : OpenShape) : Nat := openBase sh + 3 + 5 * (s.fold0 + s.rounds) + 2 * s.finalLen

/-- **The verifier's arithmetic as a layered quadratic circuit** over `Fin q` (`2⁻¹ = c2`,
`6⁻¹ = c6` as residues), one zero-check gadget, no linked range and no public slots. -/
def circuit (q : Nat) [NeZero q] (c2 c6 : Nat) (sh : Shape) (s : OpenShape) : QCircuit q :=
  compile (fun _ _ => 0) [zeroGadget (residuals c2 c6 sh s)] (inSize sh s) (0, 0) []

theorem gkrMasks_length : ∀ (sh : Shape) (b : Nat) (e : Ex), (gkrMasks b e sh).length = 3 * sh.length
  | [], _, _ => rfl
  | (n, _) :: ls, b, e => by
    simp only [gkrMasks, List.length_append, layerMasks, List.length_cons, List.length_nil,
      gkrMasks_length ls]
    omega

/-- **What the circuit means.** Wherever the compiled circuit holds, the model verifier's
arithmetic `Arith` accepts the values at the circuit's slots: the layers `readLayers V 5 sh`, the
weights `η, e0, kw, pw` at slots `1 .. 4`, the opening `readOpen V (openBase sh) s`. -/
theorem circuit_sound (c2 c6 : Nat) (sh : Shape) (s : OpenShape) (V : Nat → Fin q)
    (h : (circuit q c2 c6 sh s).Holds V) :
    Arith (Fin.ofNat q c2) (Fin.ofNat q c6) (readLayers V 5 sh) (V 1) (V 2) (V 3) (V 4) (readOpen V (openBase sh) s) := by
  have hz := zeroGadget_sound (compile_sound _ _ _ _ _ V h _ (List.mem_singleton_self _))
  have hg := gkr_sound c2 c6 V sh 5 0 fun x hx => hz x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hp := powSum_sound V (gkrMasks 5 0 sh) (5 + gkrSize sh) (var 2) (by
    rw [gkrMasks_length]
    exact fun x hx => hz x (List.mem_append_left _ (List.mem_append_right _ hx)))
  have ho := open_sound c2 c6 V (openBase sh) s (batchEx sh) fun x hx => hz x (List.mem_append_right _ hx)
  simp only [ev_zero] at hg
  unfold Arith batchV
  simp only [batchEx, ev_add, ev_sub, ev_var, hp, hg.1, hg.2] at ho
  exact ho

/-! ## Over `2^255 - 19` -/

/-- `2⁻¹` and `6⁻¹` modulo `2^255 - 19` as residues (the verifier's `INV2`, `INV6`). -/
def inv2_25519 : Nat := (Dsig.Curves.Fp25519.p + 1) / 2
def inv6_25519 : Nat := (5 * Dsig.Curves.Fp25519.p + 1) / 6

#guard 2 * inv2_25519 % Dsig.Curves.Fp25519.p == 1 && 6 * inv6_25519 % Dsig.Curves.Fp25519.p == 1

/-- The circuit over `2^255 - 19` for a batch's shape, in the sidecar's `QCR1` bytes. -/
def artifact25519 (sh : Shape) (s : OpenShape) : ByteArray :=
  encode (circuit Dsig.Curves.Fp25519.p inv2_25519 inv6_25519 sh s)

end Dsig.Sidecar.VerifierArith

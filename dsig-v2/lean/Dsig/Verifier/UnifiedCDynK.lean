-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.UnifiedCDynInner

/-! # The compiled `dynK` is `UnifiedDyn.dyn` at the model

`Dsig.Verifier.UnifiedC.dynK` is the proof-dependent part of
`UnifiedStepCo::verify_with` as scalar code. At the model instance of
`Dsig.Verifier.UnifiedCSound` (the field's own operations, the prover's values
a stream `rs`, the challenges a stream `ch`, the static values functions
`corr` and `wt` of the coordinates they are read at), run from the scratch
list holding the prior claims, it accepts exactly when
`Dsig.Verifier.UnifiedDyn.dyn` accepts the proof the stream holds (`pfOf`, in
`UnifiedStepProof::to_fields`'s order) for the shape the statement's words
hold (`decode`), at the static values read at the coordinates it pushed; and
those coordinates are `dyn`'s `Out.coords` and its last entry is the
table value (`dynK_eq`).

* `hidHeadK_eq`, `hidK_eq`: the inner target is `UnifiedDyn.hidden`.
* `dynK_phases`: `dynK` is the outer phase, the FFT-GKR phase, the query
  draws, `hidK` and `finishK`.

That the Rust operations compute the model's, and that the transcript's draws
follow the values received, is outside this statement, as in
`Dsig.Verifier.UnifiedCSound`.
-/

namespace Dsig.Verifier.UnifiedCDyn

open Dsig.Verifier.UnifiedC Dsig.Verifier.UnifiedCSound Lean.Grind Dsig.Spine
open Dsig.Verifier.UnifiedDyn (Shape Proof Out)

set_option autoImplicit false

variable {F : Type} [CommRing F] [DecidableEq F] (env : Env F)

/-! ## The inner target -/

/-- `dynK`'s inner target before the FFT obligation's part, as it computes it from the token `t3`
    after the query draws: `e1` the length after the outer sum-check, `m` its variables, `a` the
    length after the FFT-GKR verifier. -/
def hidHeadK (t3 : Tok env) (m e1 a : UInt64) : F :=
  let nW := wd (Model env) 0
  let nE := wd (Model env) 1
  let bv := wd (Model env) 2
  let lr := wd (Model env) 4
  let np := wd (Model env) 12
  let k := nW + nE
  let fb := e1 - m - 3 * k
  let gw := a + 1
  let gb := gw + (if nW == 0 then 0 else 1)
  let tr := gb + (if nE == 0 then 0 else 1) + wd (Model env) 3 + 6
  let aIn : Model env := Ops.get (H := Model env) t3 a
  Ops.add (H := Model env) (Ops.add (H := Model env) (Ops.add (H := Model env)
    (sumK (H := Model env) np (fun i => Ops.mul (H := Model env) (powK (H := Model env) aIn i) (Ops.get (H := Model env) t3 (i * (bv + 1) + bv))))
    (sumK (H := Model env) nW (fun j => finalK (H := Model env) t3 (Ops.get (H := Model env) t3 gw) aIn fb j (np + j))))
    (sumK (H := Model env) nE (fun j => finalK (H := Model env) t3 (Ops.get (H := Model env) t3 gb) aIn (fb + 3 * nW) j (np + nW + j))))
    (Ops.mul (H := Model env) (Ops.mul (H := Model env) (powK (H := Model env) aIn (np + k)) (Ops.get (H := Model env) t3 (tr + lr + wd (Model env) 5 + wd (Model env) 6 + 1)))
      (sumK (H := Model env) (wd (Model env) 13) (fun i => Ops.mul (H := Model env) (eqAtK (H := Model env) t3 tr lr i) (Ops.gf (H := Model env) (wd (Model env) (17 + k + i))))))

/-- `dynK`'s inner target: the head, and with an FFT-GKR part its obligation's two claims. -/
def hidK (t3 : Tok env) (m d bb e1 a : UInt64) : F :=
  let k := wd (Model env) 0 + wd (Model env) 1
  let np := wd (Model env) 12
  let aIn : Model env := Ops.get (H := Model env) t3 a
  let head : Model env := hidHeadK env t3 m e1 a
  if wd (Model env) 16 == 0 then head
  else Ops.add (H := Model env) (Ops.add (H := Model env) head
    (Ops.mul (H := Model env) (Ops.get (H := Model env) t3 (e1 + d + bb)) (powK (H := Model env) aIn (np + k + 1))))
    (Ops.mul (H := Model env) (Ops.get (H := Model env) t3 (a - 1)) (powK (H := Model env) aIn (np + k + 2)))

/-- One when the count is not zero: the gamma of a kind of region is drawn when there is one. -/
def one? (n : Nat) : Nat := if n = 0 then 0 else 1

theorem one?_u (x : UInt64) : (if x == 0 then (0 : UInt64) else 1).toNat = one? x.toNat := by
  unfold one?
  by_cases h : x = 0
  · subst h; rfl
  · have : x.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.1 h')
    simp [h, this]

theorem one?_l {α : Type} (l : List α) : (if l.isEmpty then 0 else 1) = one? l.length := by cases l <;> simp [one?]

theorem one?_le (n : Nat) : one? n ≤ 1 := by unfold one?; split <;> omega

/-- The draws of the linear query after the gammas, counted from the words: `beta_t` and `beta_f`, two
    for the transcript part and one for the squeeze part. -/
theorem rest_decode (w : UInt64 → UInt64) (h14 : wn w 14 < 2) (h15 : wn w 15 < 2) :
    (decode w).rest = wn w 3 + 6 + wn w 4 + wn w 5 + wn w 6 + 2 + 2 * wn w 14 + wn w 15 := by
  have f14 : (if (decode w).transcript then 2 else 0) = 2 * wn w 14 := by
    have : wn w 14 = 0 ∨ wn w 14 = 1 := by omega
    rcases this with h | h <;> simp [decode, h]
  have f15 : (if (decode w).squeeze then 1 else 0) = wn w 15 := by
    have : wn w 15 = 0 ∨ wn w 15 = 1 := by omega
    rcases this with h | h <;> simp [decode, h]
  rw [UnifiedDyn.Shape.rest, f14, f15]; rfl

/-- The count of the query's draws does not wrap: `dynK` computes it from the position `a`. -/
theorem nq_eq (a z0 z1 w3 w4 w5 w6 w14 w15 : UInt64) (ha : a.toNat < 2 ^ 50) (h0 : z0.toNat ≤ 1) (h1 : z1.toNat ≤ 1)
    (h3 : w3.toNat < 65536) (h4 : w4.toNat < 65536) (h5 : w5.toNat < 65536) (h6 : w6.toNat < 65536)
    (h14 : w14.toNat < 2) (h15 : w15.toNat < 2) :
    (a + 1 + z0 + z1 + w3 + 6 + w4 + w5 + w6 + 2 + 2 * w14 + w15 - a).toNat =
      1 + (z0.toNat + z1.toNat) + w3.toNat + 6 + w4.toNat + w5.toNat + w6.toNat + 2 + 2 * w14.toNat + w15.toNat := by
  have e : (a + 1 + z0 + z1 + w3 + 6 + w4 + w5 + w6 + 2 + 2 * w14 + w15).toNat = a.toNat +
      (1 + (z0.toNat + z1.toNat) + w3.toNat + 6 + w4.toNat + w5.toNat + w6.toNat + 2 + 2 * w14.toNat + w15.toNat) := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e]; omega)), e]; omega

/-- The schedule's positions from `alpha_in` on, for part words that are 0 or 1 (`wordsOk_lt`). -/
theorem sched_eq (w : UInt64 → UInt64) (h14 : wn w 14 < 2) (h15 : wn w 15 < 2) :
    let sc := UnifiedDyn.schedule (decode w)
    let e := one? (wn w 0) + one? (wn w 1)
    sc.gammaW = sc.alphaIn + 1 ∧ sc.gammaBe = sc.alphaIn + 1 + one? (wn w 0) ∧
      sc.tauR = sc.alphaIn + 1 + e + wn w 3 + 6 ∧
      sc.betaF = sc.alphaIn + 1 + e + wn w 3 + 6 + wn w 4 + wn w 5 + wn w 6 + 1 ∧
      sc.inner = sc.alphaIn + (1 + e + wn w 3 + 6 + wn w 4 + wn w 5 + wn w 6 + 2 + 2 * wn w 14 + wn w 15) := by
  have h0 : (decode w).words.length = wn w 0 := by simp [decode]
  have h1 : (decode w).exts.length = wn w 1 := by simp [decode]
  simp only [UnifiedDyn.schedule, one?_l, h0, h1]
  rw [rest_decode w h14 h15]
  simp only [decode]
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩ <;> omega

/-- A region's term of the inner target. -/
theorem finalK_eq (t : Tok env) (g aIn : F) (fb j e : UInt64) (b n i : Nat) (hb : fb.toNat = b) (hj : j.toNat = n)
    (hs : b + 3 * n + 2 < 2 ^ 64)
    (h : ∀ q, q < 3 → t.s.getD (b + (3 * n + q)) 0 = env.rs (i + (3 * n + q))) :
    finalK (H := Model env) t g aIn fb j e =
      UnifiedDyn.finalTerm g aIn e.toNat (env.rs (i + 3 * n), env.rs (i + 3 * n + 1), env.rs (i + 3 * n + 2)) := by
  unfold finalK
  have p0 : (fb + 3 * j).toNat = b + (3 * n + 0) := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hb, hj]; omega
  have p1 : (fb + 3 * j + 1).toNat = b + (3 * n + 1) := by
    rw [UInt64.toNat_add, p0]; simp only [UInt64.reduceToNat]; omega
  have p2 : (fb + 3 * j + 2).toNat = b + (3 * n + 2) := by
    rw [UInt64.toNat_add, p0]; simp only [UInt64.reduceToNat]; omega
  rw [get_eq env _ _ _ p0, get_eq env _ _ _ p1, get_eq env _ _ _ p2, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    powK_eq]
  rfl

/-- **The head of `dynK`'s inner target is `UnifiedDyn.hiddenHead`**, for every token whose list
    holds the priors at its start, the finals before the outer point and the query draws from `a`
    on. -/
theorem hidHeadK_eq (hw : wordsOkK (Model env) = true) (t3 : Tok env) (m e1 a : UInt64) (priors : List (List F × F))
    (hpl : priors.length = wn env.w 12) (hm : m.toNat < 65536)
    (he : e1.toNat < 2 ^ 50) (ha : a.toNat < 2 ^ 50)
    (hme : m.toNat + 3 * (wn env.w 0 + wn env.w 1) ≤ e1.toNat)
    (hpr : ∀ q, q < wn env.w 12 → t3.s.getD (q * (wn env.w 2 + 1) + wn env.w 2) 0 = (priors.getD q ([], 0)).2)
    (hfin : ∀ q, q < 3 * (wn env.w 0 + wn env.w 1) →
      t3.s.getD (e1.toNat - m.toNat - 3 * (wn env.w 0 + wn env.w 1) + q) 0 = env.rs (3 * (decode env.w).maxOuter + q))
    (hQ : ∀ q, (UnifiedDyn.schedule (decode env.w)).alphaIn + q < (UnifiedDyn.schedule (decode env.w)).inner →
      t3.s.getD (a.toNat + q) 0 = env.ch ((UnifiedDyn.schedule (decode env.w)).alphaIn + q)) :
    hidHeadK env t3 m e1 a =
      UnifiedDyn.hiddenHead env.emb (decode env.w) priors (pinsOf env.w) (pfOf env (decode env.w)) env.ch := by
  obtain ⟨hw1, hw2, w14, w15, -⟩ := wordsOk_lt env hw
  have w0 := hw1 0 (by decide)
  have w1 := hw1 1 (by decide)
  have w2 := hw1 2 (by decide)
  have w3 := hw1 3 (by decide)
  have w4 := hw1 4 (by decide)
  have w5 := hw1 5 (by decide)
  have w6 := hw1 6 (by decide)
  have w12 := hw1 12 (by decide)
  have w13 := hw1 13 (by decide)
  clear hw1 hw2 hw
  obtain ⟨sgw, sgb, str, sbf, sin⟩ := sched_eq env.w w14 w15
  have o0 := one?_le (wn env.w 0)
  have o1 := one?_le (wn env.w 1)
  have l0 : (decode env.w).words.length = wn env.w 0 := by simp [decode]
  have l1 : (decode env.w).exts.length = wn env.w 1 := by simp [decode]
  unfold hidHeadK UnifiedDyn.hiddenHead
  dsimp only
  simp only [UnifiedDyn.Shape.regions, l0, l1, hpl, sgw, sgb, str, sbf]
  rw [sin] at hQ
  generalize (UnifiedDyn.schedule (decode env.w)).alphaIn = al at hQ ⊢
  have e0 : (wd (Model env) 0).toNat = wn env.w 0 := rfl
  have e1' : (wd (Model env) 1).toNat = wn env.w 1 := rfl
  have e2 : (wd (Model env) 2).toNat = wn env.w 2 := rfl
  have e3 : (wd (Model env) 3).toNat = wn env.w 3 := rfl
  have e4 : (wd (Model env) 4).toNat = wn env.w 4 := rfl
  have e5 : (wd (Model env) 5).toNat = wn env.w 5 := rfl
  have e6 : (wd (Model env) 6).toNat = wn env.w 6 := rfl
  have e12 : (wd (Model env) 12).toNat = wn env.w 12 := rfl
  have e13 : (wd (Model env) 13).toNat = wn env.w 13 := rfl
  have ek : (wd (Model env) 0 + wd (Model env) 1).toNat = wn env.w 0 + wn env.w 1 := by rw [u_add (by omega), e0, e1']
  have x0 := one?_u (wd (Model env) 0)
  have x1 := one?_u (wd (Model env) 1)
  rw [e0] at x0
  rw [e1'] at x1
  generalize (if wd (Model env) 0 == 0 then (0 : UInt64) else 1) = z0 at x0 ⊢
  generalize (if wd (Model env) 1 == 0 then (0 : UInt64) else 1) = z1 at x1 ⊢
  -- positions
  have pgw : (a + 1).toNat = a.toNat + 1 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have pgb : (a + 1 + z0).toNat = a.toNat + (1 + one? (wn env.w 0)) := by rw [UInt64.toNat_add, pgw, x0]; omega
  have ptr : (a + 1 + z0 + z1 + wd (Model env) 3 + 6).toNat =
      a.toNat + (1 + (one? (wn env.w 0) + one? (wn env.w 1)) + wn env.w 3 + 6) := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat, x0, x1, e3]; omega
  generalize a + 1 + z0 + z1 + wd (Model env) 3 + 6 = tr at ptr ⊢
  have pbf : (tr + wd (Model env) 4 + wd (Model env) 5 + wd (Model env) 6 + 1).toNat =
      a.toNat + (1 + (one? (wn env.w 0) + one? (wn env.w 1)) + wn env.w 3 + 6 + wn env.w 4 + wn env.w 5 + wn env.w 6 + 1) := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat, ptr, e4, e5, e6]; omega
  have pfb : (e1 - m - 3 * (wd (Model env) 0 + wd (Model env) 1)).toNat =
      e1.toNat - m.toNat - 3 * (wn env.w 0 + wn env.w 1) := by
    simp only [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.reduceToNat, ek]; omega
  generalize e1 - m - 3 * (wd (Model env) 0 + wd (Model env) 1) = fb at pfb ⊢
  have pfb' : (fb + 3 * wd (Model env) 0).toNat =
      e1.toNat - m.toNat - 3 * (wn env.w 0 + wn env.w 1) + 3 * wn env.w 0 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, pfb, e0]; omega
  have pk : (wd (Model env) 12 + (wd (Model env) 0 + wd (Model env) 1)).toNat = wn env.w 12 + (wn env.w 0 + wn env.w 1) := by
    rw [u_add (by omega), ek, e12]
  -- reads
  have raIn : Ops.get (H := Model env) t3 a = env.ch al := by
    rw [get_eq env _ _ _ rfl]; exact hQ 0 (by omega)
  have rgw : Ops.get (H := Model env) t3 (a + 1) = env.ch (al + 1) := by
    rw [get_eq env _ _ _ pgw]; exact hQ 1 (by omega)
  have rgb : Ops.get (H := Model env) t3 (a + 1 + z0) = env.ch (al + 1 + one? (wn env.w 0)) := by
    rw [get_eq env _ _ _ pgb, hQ _ (by omega), Nat.add_assoc]
  have rbf : Ops.get (H := Model env) t3 (tr + wd (Model env) 4 + wd (Model env) 5 + wd (Model env) 6 + 1) =
      env.ch (al + 1 + (one? (wn env.w 0) + one? (wn env.w 1)) + wn env.w 3 + 6 + wn env.w 4 + wn env.w 5 + wn env.w 6 + 1) := by
    rw [get_eq env _ _ _ pbf, hQ _ (by omega)]; congr 1; omega
  rw [raIn, rgw, rgb, rbf, powK_eq, pk]
  have hvt : vec t3.s tr.toNat (wn env.w 4) =
      (List.range (decode env.w).linkR).map fun i =>
        env.ch (al + 1 + (one? (wn env.w 0) + one? (wn env.w 1)) + wn env.w 3 + 6 + i) := by
    refine List.map_congr_left fun q hq => ?_
    have hq' := List.mem_range.1 hq
    rw [ptr, Nat.add_assoc, hQ _ (by omega)]; congr 1; omega
  rw [← hvt]
  have s1 := sumK_idx env (wd (Model env) 12)
    (fun i => Ops.mul (H := Model env) (powK (H := Model env) (env.ch al) i)
      (Ops.get (H := Model env) t3 (i * (wd (Model env) 2 + 1) + wd (Model env) 2)))
    (fun i (z : List F × F) => UnifiedDyn.pow (env.ch al) i * z.2) ([], 0) priors hpl fun q hq => by
      rw [e12] at hq
      have hq0 : (UInt64.ofNat q).toNat = q := u_lt (by omega)
      have hb : q * (wn env.w 2 + 1) ≤ 65536 * 65536 := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (wd (Model env) 2 + 1).toNat = wn env.w 2 + 1 := by
        simp only [UInt64.toNat_add, UInt64.reduceToNat, e2]; omega
      have h3 : (UInt64.ofNat q * (wd (Model env) 2 + 1) + wd (Model env) 2).toNat = q * (wn env.w 2 + 1) + wn env.w 2 := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, hq0, h2, e2, Nat.mod_eq_of_lt (a := q * _) (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [powK_eq, hq0, get_eq env _ _ _ h3, hpr q hq]; rfl
  have s2 := sumK_idx env (wd (Model env) 0)
    (fun j => finalK (H := Model env) t3 (env.ch (al + 1)) (env.ch al) fb j (wd (Model env) 12 + j))
    (fun j v => UnifiedDyn.finalTerm (env.ch (al + 1)) (env.ch al) (wn env.w 12 + j) v) (0, 0, 0)
    (trips env (3 * (decode env.w).maxOuter) (wn env.w 0)) (by simp [trips, e0]) fun q hq => by
      rw [e0] at hq
      have hq0 : (UInt64.ofNat q).toNat = q := u_lt (by omega)
      rw [finalK_eq env t3 _ _ fb _ _ _ q (3 * (decode env.w).maxOuter) pfb hq0 (by omega) fun c hc => hfin _ (by omega),
        u_add (by omega), hq0, e12, trips, getD_map_range _ _ hq]
  have s3 := sumK_idx env (wd (Model env) 1)
    (fun j => finalK (H := Model env) t3 (env.ch (al + 1 + one? (wn env.w 0))) (env.ch al) (fb + 3 * wd (Model env) 0) j
      (wd (Model env) 12 + wd (Model env) 0 + j))
    (fun j v => UnifiedDyn.finalTerm (env.ch (al + 1 + one? (wn env.w 0))) (env.ch al) (wn env.w 12 + wn env.w 0 + j) v)
    (0, 0, 0) (trips env (3 * (decode env.w).maxOuter + 3 * wn env.w 0) (wn env.w 1)) (by simp [trips, e1']) fun q hq => by
      rw [e1'] at hq
      have hq0 : (UInt64.ofNat q).toNat = q := u_lt (by omega)
      rw [finalK_eq env t3 _ _ _ _ _ _ q (3 * (decode env.w).maxOuter + 3 * wn env.w 0) pfb' hq0 (by omega) fun c hc => by
          rw [Nat.add_assoc, hfin _ (by omega), Nat.add_assoc (3 * _)],
        trips, getD_map_range _ _ hq]
      have : (wd (Model env) 12 + wd (Model env) 0 + UInt64.ofNat q).toNat = wn env.w 12 + wn env.w 0 + q := by
        simp only [UInt64.toNat_add, e12, e0, hq0]; omega
      rw [this]
  have s4 := sumK_idx env (wd (Model env) 13)
    (fun i => Ops.mul (H := Model env) (eqAtK (H := Model env) t3 tr (wd (Model env) 4) i)
      (Ops.gf (H := Model env) (wd (Model env) (17 + (wd (Model env) 0 + wd (Model env) 1) + i))))
    (fun i v => Sumcheck.eqAt (vec t3.s tr.toNat (wn env.w 4)) i * env.emb v) ⟨0, by decide⟩ (pinsOf env.w)
    (by simp [pinsOf, e13]) fun q hq => by
      rw [e13] at hq
      have hq0 : (UInt64.ofNat q).toNat = q := u_lt (by omega)
      have hwq : (17 : UInt64) + (wd (Model env) 0 + wd (Model env) 1) + UInt64.ofNat q =
          UInt64.ofNat (17 + (wn env.w 0 + wn env.w 1) + q) := by
        apply UInt64.toNat_inj.1
        rw [u_lt (by omega)]
        simp only [UInt64.toNat_add, UInt64.reduceToNat, e0, e1', hq0]; omega
      rw [eqAtK_eq env _ _ _ _ (by rw [ptr, e4]; omega), hq0, e4, hwq, pinsOf, getD_map_range _ _ hq]
      rfl
  rw [s1, s2, s3, s4]
  simp only [pfOf, l0, l1]
  rfl

/-- **`dynK`'s inner target is `UnifiedDyn.hidden`**, with or without an FFT obligation `ob`, for every
    token whose list holds what `hidHeadK_eq` asks and, with one, its two claims. -/
theorem hidK_eq (hw : wordsOkK (Model env) = true) (t3 : Tok env) (m d bb e1 a : UInt64) (priors : List (List F × F))
    (ob : Option (Radix4FftGkr.Obligation F))
    (hpl : priors.length = wn env.w 12) (hm : m.toNat < 65536) (hd : d.toNat < 2 ^ 17) (hbb : bb.toNat < 65536)
    (he : e1.toNat < 2 ^ 50) (ha : a.toNat < 2 ^ 50)
    (hme : m.toNat + 3 * (wn env.w 0 + wn env.w 1) ≤ e1.toNat)
    (hpr : ∀ q, q < wn env.w 12 → t3.s.getD (q * (wn env.w 2 + 1) + wn env.w 2) 0 = (priors.getD q ([], 0)).2)
    (hfin : ∀ q, q < 3 * (wn env.w 0 + wn env.w 1) →
      t3.s.getD (e1.toNat - m.toNat - 3 * (wn env.w 0 + wn env.w 1) + q) 0 = env.rs (3 * (decode env.w).maxOuter + q))
    (hQ : ∀ q, (UnifiedDyn.schedule (decode env.w)).alphaIn + q < (UnifiedDyn.schedule (decode env.w)).inner →
      t3.s.getD (a.toNat + q) 0 = env.ch ((UnifiedDyn.schedule (decode env.w)).alphaIn + q))
    (hno : (wd (Model env) 16 == 0) = true → ob = none)
    (hob : (wd (Model env) 16 == 0) = false → ∃ o, ob = some o ∧ 1 ≤ a.toNat ∧
      t3.s.getD (e1.toNat + d.toNat + bb.toNat) 0 = o.cwVal ∧ t3.s.getD (a.toNat - 1) 0 = o.coeffsVal) :
    hidK env t3 m d bb e1 a =
      UnifiedDyn.hidden env.emb (decode env.w) priors (pinsOf env.w) (pfOf env (decode env.w)) ob env.ch := by
  unfold hidK UnifiedDyn.hidden
  dsimp only
  rw [hidHeadK_eq env hw t3 m e1 a priors hpl hm he ha hme hpr hfin hQ]
  cases hb : wd (Model env) 16 == 0 with
  | true => rw [hno hb]; rfl
  | false =>
    obtain ⟨o, rfl, ha1, hcw, hv⟩ := hob hb
    obtain ⟨hw1, -, w14, w15, -⟩ := wordsOk_lt env hw
    have w0 := hw1 0 (by decide)
    have w1 := hw1 1 (by decide)
    have w12 := hw1 12 (by decide)
    obtain ⟨-, -, -, -, sin⟩ := sched_eq env.w w14 w15
    have hal := hQ 0 (by omega)
    have hreg : (decode env.w).regions = wn env.w 0 + wn env.w 1 := by simp [UnifiedDyn.Shape.regions, decode]
    have ek : (wd (Model env) 0 + wd (Model env) 1).toNat = wn env.w 0 + wn env.w 1 :=
      u_add (by show wn env.w 0 + wn env.w 1 < _; omega)
    have e12 : (wd (Model env) 12).toNat = wn env.w 12 := rfl
    have pk1 : (wd (Model env) 12 + (wd (Model env) 0 + wd (Model env) 1) + 1).toNat = wn env.w 12 + (wn env.w 0 + wn env.w 1) + 1 := by
      simp only [UInt64.toNat_add (wd (Model env) 12), UInt64.toNat_add (_ + _) 1, UInt64.reduceToNat, ek, e12]; omega
    have pk2 : (wd (Model env) 12 + (wd (Model env) 0 + wd (Model env) 1) + 2).toNat = wn env.w 12 + (wn env.w 0 + wn env.w 1) + 2 := by
      simp only [UInt64.toNat_add (wd (Model env) 12), UInt64.toNat_add (_ + _) 2, UInt64.reduceToNat, ek, e12]; omega
    have pcw : (e1 + d + bb).toNat = e1.toNat + d.toNat + bb.toNat := by simp only [UInt64.toNat_add]; omega
    have pa1 : (a - 1).toNat = a.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using ha1))
    rw [get_eq env _ _ _ pcw, hcw, get_eq env _ _ _ pa1, hv, get_eq env _ a _ rfl, ← Nat.add_zero a.toNat, hal, powK_eq,
      powK_eq, pk1, pk2, hpl, hreg]
    rfl

/-! ## `dynK` -/

/-- `dynK` in its phases. -/
theorem dynK_phases (t : Tok env) :
    dynK (H := Model env) t =
      let nW := wd (Model env) 0
      let nE := wd (Model env) 1
      let bv := wd (Model env) 2
      let fv := fftW (Model env) 9
      let bb := fftW (Model env) 11
      let m := maxOuterK (Model env) (nW + nE)
      let t1 := if nW + nE == 0 then t else outerK (H := Model env) t (nW + nE) m 17
      let e1 := Ops.len (H := Model env) t1
      let d := fv + fftW (Model env) 10
      let t2 := if wd (Model env) 16 == 0 then t1 else fftK (H := Model env) t1 d bb (wd (Model env) 7) (wd (Model env) 8 + fv) (wd (Model env) 8) (fv / 2)
      let a := Ops.len (H := Model env) t2
      let nq := a + 1 + (if nW == 0 then 0 else 1) + (if nE == 0 then 0 else 1) + wd (Model env) 3 + 6 + wd (Model env) 4 +
        wd (Model env) 5 + wd (Model env) 6 + 2 + 2 * wd (Model env) 14 + wd (Model env) 15 - a
      let t3 := draws (H := Model env) t2 nq
      finishK env t3 (hidK env t3 m d bb e1 a) (wd (Model env) 12) bv m d bb fv e1 a nq := rfl

/-- **The compiled `dynK` is `UnifiedDyn.dyn`.** At the model, from the scratch list holding the prior
    claims `priors` and the start of both streams, `dynK` leaves a list that ends in the coordinates
    `o.coords` and the table value `o.tableVal` of one output `o`, and `UnifiedDyn.dyn` for the shape
    and the pins the statement's words hold, on the proof the prover's stream holds
    (`toFields_pfOf`), at the static values read at those coordinates, returns `o` when `dynK`'s
    verdict is true and refuses when it is false. `dynK` has then read exactly that proof's values
    and drawn exactly the schedule's challenges.

    * `hw`: the check `wordsOkK` (`su_words_ok`) that the receiver makes of the words before it
      calls `su_dyn`.
    * `hpl`, `hpz`: the caller lays out the scratch list from the prior claims it encoded in the
      words: as many as word 12, each point of word 2's length. -/
theorem dynK_eq (priors : List (List F × F)) (hw : wordsOkK (Model env) = true)
    (hpl : priors.length = (env.w 12).toNat) (hpz : ∀ z ∈ priors, z.1.length = (env.w 2).toNat) :
    let sh := decode env.w
    let t := dynK (H := Model env) (⟨flat priors, 0, 0, true⟩ : Tok env)
    ∃ pre o, t.s = pre ++ o.coords ++ [o.tableVal] ∧
      o.coords.length = sh.maxOuter + sh.fftCoords + sh.bitVars +
        ((UnifiedDyn.schedule sh).inner - (UnifiedDyn.schedule sh).alphaIn) ∧
      UnifiedDyn.dyn env.node env.inv env.emb sh priors (pinsOf env.w) (pfOf env sh) env.ch
        (env.corr o.coords) (env.wt o.coords) = (if t.ok then some o else none) ∧
      t.i = sends sh ∧ t.j = (UnifiedDyn.schedule sh).inner + sh.bitVars := by
  intro sh t
  obtain ⟨hw1, -, w14, w15, -⟩ := wordsOk_lt env hw
  have w0 := hw1 0 (by decide)
  have w1 := hw1 1 (by decide)
  have w2 := hw1 2 (by decide)
  have w3 := hw1 3 (by decide)
  have w4 := hw1 4 (by decide)
  have w5 := hw1 5 (by decide)
  have w6 := hw1 6 (by decide)
  have w12 := hw1 12 (by decide)
  clear hw1
  change priors.length = wn env.w 12 at hpl
  change ∀ z ∈ priors, z.1.length = wn env.w 2 at hpz
  have hfl : (flat priors).length < 2 ^ 34 := by
    rw [flat_length _ _ hpz, hpl]
    have : wn env.w 12 * (wn env.w 2 + 1) ≤ 65536 * 65536 := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨t', ht'⟩ : ∃ t', t = t' := ⟨_, rfl⟩
  rw [ht']
  have hph : dynK (H := Model env) (⟨flat priors, 0, 0, true⟩ : Tok env) = t' := ht'
  rw [dynK_phases] at hph
  dsimp only at hph
  clear ht'
  clear t
  have ek : (wd (Model env) 0 + wd (Model env) 1).toNat = wn env.w 0 + wn env.w 1 :=
    u_add (by show wn env.w 0 + wn env.w 1 < _; omega)
  have em := maxOuterK_eq env _ ek
  generalize maxOuterK (Model env) (wd (Model env) 0 + wd (Model env) 1) = m at em hph
  -- the outer sum-check
  obtain ⟨x, tau, alpha, rO, ok1, h1, hxl, hOl, hmlt, hout⟩ := outerPhase_eq env hw (flat priors) (by omega) _ m ek em
  rw [h1] at hph
  clear h1
  rw [ek] at hph
  obtain ⟨R, hR⟩ : ∃ R, (List.range (3 * (wn env.w 0 + wn env.w 1))).map (fun j => env.rs (3 * m.toNat + j)) = R := ⟨_, rfl⟩
  have hRl : R.length = 3 * (wn env.w 0 + wn env.w 1) := by rw [← hR]; simp
  rw [hR] at hph
  obtain ⟨S1, hS1⟩ : ∃ S1, flat priors ++ x ++ R ++ rO = S1 := ⟨_, rfl⟩
  have hS1l : S1.length = (flat priors).length + x.length + 3 * (wn env.w 0 + wn env.w 1) + m.toNat := by
    rw [← hS1]; simp only [List.length_append, hRl, hOl]
  rw [hS1] at hph
  generalize hi1 : 3 * m.toNat + 3 * (wn env.w 0 + wn env.w 1) = i1 at hph
  obtain ⟨j1, hj1⟩ : ∃ j1, (UnifiedDyn.schedule sh).fft = j1 := ⟨_, rfl⟩
  rw [show (UnifiedDyn.schedule (decode env.w)).fft = j1 from hj1] at hph
  have he1 : (Ops.len (H := Model env) (⟨S1, i1, j1, ok1⟩ : Tok env)).toNat = S1.length := u_lt (by show S1.length < _; omega)
  generalize Ops.len (H := Model env) (⟨S1, i1, j1, ok1⟩ : Tok env) = e1 at he1 hph
  -- the FFT-GKR verifier
  obtain ⟨fv, hfv⟩ : ∃ fv, fv = fftW (Model env) 9 := ⟨_, rfl⟩
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = fftW (Model env) 11 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = fv + fftW (Model env) 10 := ⟨_, rfl⟩
  obtain ⟨W, ob, ok2, h2, hWl, hdl, hbl, hfl', hdim, hdW, hfW, hpts, hno, hob, hver⟩ :=
    fftPhase_eq env hw S1 (by omega) i1 j1 ok1 d bb fv hfv hbb hd
  rw [← hfv, ← hbb, ← hd] at hph
  clear hfv hbb hd
  rw [h2] at hph
  clear h2
  have hal : (UnifiedDyn.schedule sh).alphaIn = j1 + sh.fftDraws := by rw [← hj1]; rfl
  obtain ⟨j2, hj2⟩ : ∃ j2, j1 + (decode env.w).fftDraws = j2 := ⟨_, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ i2, i1 + fftSendsOf (decode env.w) = i2 := ⟨_, rfl⟩
  rw [show j1 + sh.fftDraws = j2 from hj2] at hal
  rw [hi2, hj2] at hph
  obtain ⟨S2, hS2⟩ : ∃ S2, S1 ++ W = S2 := ⟨_, rfl⟩
  have hS2l : S2.length = S1.length + W.length := by rw [← hS2, List.length_append]
  rw [hS2] at hph hpts hob
  have ha : (Ops.len (H := Model env) (⟨S2, i2, j2, ok2⟩ : Tok env)).toNat = S2.length :=
    u_lt (by show S2.length < _; omega)
  generalize Ops.len (H := Model env) (⟨S2, i2, j2, ok2⟩ : Tok env) = a at ha hph
  -- the query draws
  obtain ⟨-, -, -, -, sin⟩ := sched_eq env.w w14 w15
  have o0 := one?_le (wn env.w 0)
  have o1 := one?_le (wn env.w 1)
  change (UnifiedDyn.schedule sh).inner = (UnifiedDyn.schedule sh).alphaIn + _ at sin
  obtain ⟨nq, hnq⟩ : ∃ nq, 1 + (one? (wn env.w 0) + one? (wn env.w 1)) + wn env.w 3 + 6 + wn env.w 4 + wn env.w 5 +
    wn env.w 6 + 2 + 2 * wn env.w 14 + wn env.w 15 = nq := ⟨_, rfl⟩
  rw [hnq] at sin
  have enq : (a + 1 + (if wd (Model env) 0 == 0 then 0 else 1) + (if wd (Model env) 1 == 0 then 0 else 1) +
      wd (Model env) 3 + 6 + wd (Model env) 4 + wd (Model env) 5 + wd (Model env) 6 + 2 + 2 * wd (Model env) 14 + wd (Model env) 15 - a).toNat = nq := by
    have x0 : (if wd (Model env) 0 == 0 then (0 : UInt64) else 1).toNat = one? (wn env.w 0) := one?_u _
    have x1 : (if wd (Model env) 1 == 0 then (0 : UInt64) else 1).toNat = one? (wn env.w 1) := one?_u _
    rw [nq_eq a _ _ (wd (Model env) 3) (wd (Model env) 4) (wd (Model env) 5) (wd (Model env) 6) (wd (Model env) 14)
      (wd (Model env) 15) (by omega) (by rw [x0]; exact o0) (by rw [x1]; exact o1) w3 w4 w5 w6 w14 w15, x0, x1]
    exact hnq
  generalize (a + 1 + (if wd (Model env) 0 == 0 then 0 else 1) + (if wd (Model env) 1 == 0 then 0 else 1) +
      wd (Model env) 3 + 6 + wd (Model env) 4 + wd (Model env) 5 + wd (Model env) 6 + 2 + 2 * wd (Model env) 14 + wd (Model env) 15 - a) = NQ at enq hph
  rw [draws_eq, enq] at hph
  obtain ⟨Q, hQ⟩ : ∃ Q, (List.range nq).map (fun k => env.ch (j2 + k)) = Q := ⟨_, rfl⟩
  have hQl : Q.length = nq := by rw [← hQ]; simp
  rw [hQ] at hph
  obtain ⟨S3, hS3⟩ : ∃ S3, S2 ++ Q = S3 := ⟨_, rfl⟩
  have hS3l : S3.length = S2.length + nq := by rw [← hS3, List.length_append, hQl]
  rw [hS3] at hph
  -- the segments of the list
  have full : S3 = flat priors ++ (x ++ R ++ rO ++ W ++ Q) := by rw [← hS3, ← hS2, ← hS1]; simp
  have rpr := flat_read (wn env.w 2) priors hpz S3 _ full
  have rR : ∀ q, q < 3 * (wn env.w 0 + wn env.w 1) →
      S3.getD (e1.toNat - m.toNat - 3 * (wn env.w 0 + wn env.w 1) + q) 0 = env.rs (3 * sh.maxOuter + q) := by
    intro q hq
    rw [seg_get S3 (flat priors ++ x) R (rO ++ W ++ Q) _ q
      (by rw [full]; simp) (by rw [he1, hS1l, List.length_append]; omega) (by omega), ← hR, getD_map_range _ _ hq, em]
  have rO' : vec S3 (e1.toNat - m.toNat) m.toNat = rO :=
    seg_vec S3 (flat priors ++ x ++ R) rO (W ++ Q) _ _
      (by rw [full]; simp) (by rw [he1, hS1l]; simp only [List.length_append, hRl]; omega) hOl.symm
  have rB' : vec S3 e1.toNat (d.toNat + bb.toNat) = vec S2 S1.length (d.toNat + bb.toNat) := by
    rw [← hS3, he1, vec_pre _ _ _ _ (by omega)]
  have rC' : (List.range fv.toNat).map (fun k => S3.getD (a.toNat - 2 - k) 0) =
      (List.range fv.toNat).map (fun k => S2.getD (S2.length - 2 - k) 0) := by
    refine List.map_congr_left fun q hq => ?_
    have hq' := List.mem_range.1 hq
    have := hfW q hq'
    rw [← hS3, ha, getD_pre (by omega)]
  have hob' : (wd (Model env) 16 == 0) = false → ∃ o, ob = some o ∧ 1 ≤ a.toNat ∧
      S3.getD (e1.toNat + d.toNat + bb.toNat) 0 = o.cwVal ∧ S3.getD (a.toNat - 1) 0 = o.coeffsVal := fun hb => by
    obtain ⟨o, h1, h2, h3, h4⟩ := hob hb
    refine ⟨o, h1, by omega, ?_, ?_⟩
    · rw [← hS3, he1, getD_pre (by omega), h3]
    · rw [← hS3, ha, getD_pre (by omega), h4]
  have rQ : vec S3 a.toNat NQ.toNat = Q :=
    seg_vec S3 S2 Q [] _ _ (by rw [← hS3]; simp) ha (by rw [enq, hQl])
  have rQ' : ∀ q, (UnifiedDyn.schedule sh).alphaIn + q < (UnifiedDyn.schedule sh).inner →
      S3.getD (a.toNat + q) 0 = env.ch ((UnifiedDyn.schedule sh).alphaIn + q) := by
    intro q hq
    rw [seg_get S3 S2 Q [] _ q (by rw [← hS3]; simp) (by rw [ha]) (by omega), ← hQ, getD_map_range _ _ (by omega), hal]
  -- the inner target and the rest
  rw [hidK_eq env hw (⟨S3, i2, j2 + nq, ok2⟩ : Tok env) m d bb e1 a priors ob hpl hmlt hdl hbl (by omega) (by omega)
    (by omega) (fun q hq => (rpr q (by omega)).2.2) rR rQ' hno hob'] at hph
  obtain ⟨X, hX⟩ := finishK_eq env S3 i2 (j2 + nq) ok2
    (UnifiedDyn.hidden env.emb (decode env.w) priors (pinsOf env.w) (pfOf env (decode env.w)) ob env.ch)
    (wd (Model env) 12) (wd (Model env) 2) m d bb fv e1 a NQ priors rO _ _ Q
    (by show wn env.w 2 < _; omega) (by show wn env.w 12 < _; omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hpl (fun q hq => ⟨(rpr q (hpl ▸ hq)).1, (rpr q (hpl ▸ hq)).2.1⟩)
    (by omega) (by omega) (by omega) (fun k h => by have := hfW k h; omega) rO' rB' rC' rQ
  rw [hX] at hph
  clear hX
  subst hph
  change ∃ pre o, _
  have haI : S3.getD a.toNat 0 = env.ch (UnifiedDyn.schedule sh).alphaIn := rQ' 0 (by omega)
  have hin : (UnifiedDyn.schedule sh).inner = j2 + nq := by rw [sin, hal]
  have hsub : (UnifiedDyn.schedule sh).inner - (UnifiedDyn.schedule sh).alphaIn = nq := by omega
  have hsi : i1 + fftSendsOf sh = i2 := hi2
  have hi1' : 3 * sh.maxOuter + 3 * sh.regions = i1 := by
    rw [← hi1, em]; simp [sh, UnifiedDyn.Shape.regions, decode]
  refine ⟨S3 ++ X, ⟨tau, alpha, rO, ob, Q,
    (List.range sh.bitVars).map (fun k => env.ch ((UnifiedDyn.schedule sh).inner + k)),
    env.rs (i2 + 2 * sh.bitVars)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [UnifiedDyn.Out.coords, hin, hpts, List.append_assoc]; rfl
  · have hpl' : (UnifiedDyn.fftPoints ob).length = sh.fftCoords := by
      rw [hpts, ← hdim]; simp [vec]
    simp only [UnifiedDyn.Out.coords, List.length_append, List.length_map, List.length_range, hOl, hpl', hQl, hsub, em]
    rfl
  · have hC : rO ++ vec S2 S1.length (d.toNat + bb.toNat) ++ (List.range fv.toNat).map (fun k => S2.getD (S2.length - 2 - k) 0) ++
        (List.range (wd (Model env) 2).toNat).map (fun k => env.ch (j2 + nq + k)) ++ Q =
        rO ++ UnifiedDyn.fftPoints ob ++ (List.range sh.bitVars).map (fun k => env.ch (j2 + nq + k)) ++ Q := by
      rw [hpts]; simp only [List.append_assoc]; rfl
    simp only [UnifiedDyn.Out.coords, hC, haI, hin]
    generalize env.corr _ = c
    generalize env.wt _ = w
    unfold UnifiedDyn.dyn
    dsimp only
    rw [hout]
    have hfp : (pfOf env sh).fft = sh.fft.map fun s => fftOf env s i1 := by rw [← hi1']; rfl
    have hinn : (pfOf env sh).inner = quadMsgs env i2 sh.bitVars := by rw [← hsi, ← hi1']; rfl
    have htv : (pfOf env sh).tableVal = env.rs (i2 + 2 * sh.bitVars) := by rw [← hsi, ← hi1']; rfl
    rw [hfp, hinn, htv, hj1, hsub, hal, hin, hQ]
    cases ok1
    · simp only [Bool.false_eq_true, ite_false] at hver ⊢
      cases ok2
      · rfl
      · simp at hver
    · simp only [ite_true] at hver ⊢
      rw [hver]
      cases ok2
      · rfl
      · have hlen : (quadMsgs env i2 sh.bitVars).length = sh.bitVars := by simp [quadMsgs]
        simp only [ite_true, Sumcheck.verifyQuad, hlen, ne_eq, not_true_eq_false, ite_false, Bool.true_and,
          decide_eq_true_eq, quadRounds_add]
        rfl
  · show i2 + 2 * sh.bitVars + 1 = _
    rw [sends, hi1', hsi]
  · rw [hin]; rfl

#assert_std_axioms rest_decode nq_eq sched_eq finalK_eq hidHeadK_eq hidK_eq dynK_phases dynK_eq

end Dsig.Verifier.UnifiedCDyn

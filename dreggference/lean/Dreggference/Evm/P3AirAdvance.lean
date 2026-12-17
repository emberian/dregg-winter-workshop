-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3AirMaskTable

/-!
# One sumcheck round of the AIR verifiers

`P3AirCommon.advance stride load` reduces the running claim `σ` (at `sigma`) with the compact
packet whose `K` words sit at `pos, pos + stride, …` (`c₀, c₂, …, c_d`; the linear coefficient is
left out) and the challenge `t`: it recovers `c₁ = σ + c₂ + … + c_d`, evaluates by Horner from the
top coefficient, and leaves `(expand ⟨c₀, [c₂ … c_d]⟩ σ).eval t` at `sigma` and `pos + K·stride`
at `pos`. The outer and inner reductions (`load = readF`, 24-byte words) and the masks' rounds
(`load = eMload`, 32-byte words) run the same code.

* `advance_spec`: for any `load` that pushes word `k`'s field element when the slot it reads
  holds `pos + stride·k` (`LoadOk`), on memory where that stays true while the round writes its
  slots (`Stays`).

Partial correctness: any exceptional halt is allowed.
-/

namespace Dreggference.Evm.P3AirAdvance
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3WideRead (hp hq)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3WideLine (Fx Ln Good Agree ln_spec fx_spec good_iff assign hoare_and')
open Dreggference.Evm.P3AirMaskTable (small_mod big)
open Dreggference.Evm.NativePaymentSound (Packet expand)
open Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-! ## A store of a field expression -/

theorem all_contains (l : List Nat) : l.all (l.contains ·) = true :=
  List.all_eq_true.2 fun _ ha => List.contains_iff_mem.2 ha

/-- A single store of a field expression that pushes no constant: its value lands at `dst` and
nothing else from 96 on changes. -/
theorem put_fx (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (dst : Nat) (x : Fx) (ρ : Nat → F) (hS : ∀ a ∈ x.reads, Good a = true) (hd : Good dst = true)
    (hk : x.consts = []) {G : Nat → UInt8} (hA : ∀ a ∈ x.reads, val G a = rep (ρ a)) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ val G' dst = rep (x.eval ρ) ∧
        ∀ q, 96 ≤ q → (q < dst ∨ dst + 32 ≤ q) → G' q = G q) R (Ln.put dst x).stmt := by
  have hok : (Ln.put dst x).ok x.reads = true := by
    simp only [P3WideLine.Ln.ok, all_contains, hk, List.all_nil, Bool.true_and, hd]
  refine hoare_weaken (fun _ h => h) (fun t ⟨G', ht, ha, hf⟩ => ⟨G', ht, ?_, fun q h1 h2 => hf q h1 ?_⟩)
    (fun _ h => h) (ln_spec hR hfn hrank (Ln.put dst x) x.reads hS hok hA)
  · rw [ha dst List.mem_cons_self]
    show rep (if dst = dst then _ else _) = _
    rw [ite_eq_left rfl]
  · intro a ha; rw [List.mem_singleton.1 ha]; omega

/-! ## Straight-line steps -/

section Steps
open Dreggference.Evm.P3AirCommon
variable (cd : Bytes) (G : Nat → UInt8)

theorem init_run (stride p bb : Nat) (hp : val G 0x420 = p) (hb : val G 0x440 = bb) (h1 : p + bb < 2 ^ 64)
    (_h2 : stride ≤ bb) :
    prun cd (put 0x500 (EvmDsl.eSub (EvmDsl.eAdd (g 0x420) (g 0x440)) (c stride))) (G, []) =
      some (upd G 0x500 (word (p + bb - stride)), []) := by
  simp only [put, g, c, EvmDsl.mstore, EvmDsl.eSub, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, P3AirMaskTable.pstep_sub, P3RoundShifts.pstep_add',
    small_mod (x := 0x500) (by decide), small_mod (x := 0x420) (by decide),
    small_mod (x := 0x440) (by decide), hp, hb, small_mod (x := stride) (by omega),
    small_mod (x := p + bb) h1]
  rw [show 2 ^ 256 + (p + bb) - stride = (p + bb - stride) + 2 ^ 256 by omega, Nat.add_mod_right,
    small_mod (by omega)]

theorem cond_run (stride p q : Nat) (hp : val G 0x420 = p) (hq : val G 0x500 = q) (h1 : p + stride < 2 ^ 64)
    (_h2 : q < 2 ^ 64) :
    prun cd (EvmDsl.eGt (g 0x500) (EvmDsl.eAdd (g 0x420) (c stride))) (G, []) =
      some (G, [if p + stride < q then 1 else 0]) := by
  simp only [g, c, EvmDsl.eGt, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3RoundShifts.pstep_add', small_mod (x := 0x500) (by decide), small_mod (x := 0x420) (by decide),
    hp, hq, small_mod (x := stride) (by omega), small_mod (x := p + stride) h1]
  rfl

theorem pos_run (p bb : Nat) (hp : val G 0x420 = p) (hb : val G 0x440 = bb) (h1 : p + bb < 2 ^ 64) :
    prun cd (put 0x420 (EvmDsl.eAdd (g 0x420) (g 0x440))) (G, []) =
      some (upd G 0x420 (word (p + bb)), []) := by
  simp only [put, g, c, EvmDsl.mstore, EvmDsl.eAdd, EvmDsl.binOp, EvmDsl.eMload,
    EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mload,
    P3OrdinaryProg.pstep_mstore, P3RoundShifts.pstep_add', small_mod (x := 0x420) (by decide),
    small_mod (x := 0x440) (by decide), hp, hb, small_mod (x := p + bb) h1]

theorem store_run (dst v : Nat) (hd : dst < 2 ^ 64) :
    prun cd (.seq (EvmDsl.pushNat dst) (.prim (.coreOp 0x52))) (G, [v]) = some (upd G dst (word v), []) := by
  simp only [prun, prun_pushNat, Option.bind_some, P3OrdinaryProg.pstep_mstore, small_mod hd]

end Steps

/-- A store of what `X` pushes. -/
theorem put_push (hR : HaltOk R) {X : EvmStmt} {dst : Nat} (hd : dst < 2 ^ 64) {G : Nat → UInt8} {v : Nat}
    (hX : EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [v] s ∧ ∀ q, 96 ≤ q → G' q = G q) R X) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w (upd G' dst (word v)) [] s ∧ ∀ q, 96 ≤ q → G' q = G q) R
      (P3AirCommon.put dst X) := by
  show EvmHoare _ _ _ _ _ _ _ (.seq X (.seq (EvmDsl.pushNat dst) (.prim (.coreOp 0x52))))
  refine hoare_seq hX (P3OrdinaryRun.hoare_ex fun G' => hoare_and' fun hG => ?_)
  exact hq hR (store_run ctx.calldata G' dst v hd) fun t ht => ⟨G', ht, hG⟩

/-! ## Horner over the packet -/

/-- The packet words `m … K - 1`. -/
def ws (W : Nat → F) (K m : Nat) : List F := (List.range (K - m)).map fun r => W (m + r)

theorem ws_cons (W : Nat → F) (K m : Nat) (h : m < K) : ws W K m = W m :: ws W K (m + 1) := by
  unfold ws
  rw [show K - m = (K - (m + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => by show W (m + (r + 1)) = W (m + 1 + r); rw [Nat.add_assoc, Nat.add_comm 1 r]

theorem ws_last (W : Nat → F) (K : Nat) (h : 1 ≤ K) : ws W K (K - 1) = [W (K - 1)] := by
  unfold ws; rw [show K - (K - 1) = 1 by omega]; rfl

theorem ev_single (x y : F) : UniPoly.evalCoeffs [x] y = x := by
  show add x (mul y zero) = x
  rw [mul_zero, add_zero]

/-! ## The round -/

/-- Outside the slots `ptr`, `poly`, `linear`, `coef`. -/
def Scr (q : Nat) : Prop := q < 0x500 ∨ 0x580 ≤ q

/-- Outside every slot a round writes (`Scr`, `pos`, `sigma`). -/
def AdvOut (q : Nat) : Prop := Scr q ∧ (q < 0x420 ∨ 0x440 ≤ q) ∧ (q < 0x480 ∨ 0x4a0 ≤ q)

section Round
variable (load : EvmStmt → EvmStmt) (stride pos0 K : Nat) (W : Nat → F) (Inv : (Nat → UInt8) → Prop)

/-- `load` pushes packet word `k`'s field element when the slot it reads (`ptr` or `pos`) holds
the word's address `pos0 + stride k`, on memory where `Inv` holds, and changes nothing from 96
on. -/
def LoadOk (fns : Array EvmFn) (ctx : CallContext) (rank hidden : Nat) (R : Except Fault Frame.Exit → Prop)
    (w : World) : Prop :=
  ∀ sl, (sl = 0x500 ∨ sl = 0x420) → ∀ (G : Nat → UInt8) (st : List Nat) (k : Nat),
    Inv G → k < K → val G sl = pos0 + stride * k →
    EvmHoare fns ctx rank hidden (Line w G st)
      (fun s => ∃ G', Line w G' (rep (W k) :: st) s ∧ ∀ q, 96 ≤ q → G' q = G q) R
      (load (P3AirCommon.g sl))

/-- `Inv` survives the round's own stores. -/
def Stays : Prop := ∀ G G' : Nat → UInt8, Inv G → (∀ q, 96 ≤ q → AdvOut q → G' q = G q) → Inv G'

/-- The Horner loop after the words `m … K - 1`. -/
structure LIn (G0 G : Nat → UInt8) (s tt : F) (m : Nat) : Prop where
  m1 : 1 ≤ m
  m2 : m < K
  vptr : val G 0x500 = pos0 + stride * m
  vpoly : val G 0x520 = rep (UniPoly.evalCoeffs (ws W K m) tt)
  vlin : val G 0x540 = rep (add s (UniPoly.evalCoeffs (ws W K m) one))
  keep : ∀ q, 96 ≤ q → Scr q → G q = G0 q

variable {load stride pos0 K W Inv}

open Dreggference.Evm.P3AirCommon in
theorem advance_eq : advance stride load = EvmDsl.seqList [
    put 0x500 (EvmDsl.eSub (EvmDsl.eAdd (g 0x420) (g 0x440)) (c stride)),
    put 0x520 (load (g 0x500)), (Ln.put 0x540 (.xor (.ld 0x480) (.ld 0x520))).stmt,
    EvmDsl.whileDo (EvmDsl.eGt (g 0x500) (EvmDsl.eAdd (g 0x420) (c stride))) (EvmDsl.seqList [
      dec 0x500 stride, put 0x560 (load (g 0x500)),
      (Ln.put 0x540 (.xor (.ld 0x540) (.ld 0x560))).stmt,
      (Ln.put 0x520 (.xor (.ld 0x560) (.mul (.ld 0x520) (.ld 0x460)))).stmt]),
    (Ln.put 0x520 (.xor (.ld 0x540) (.mul (.ld 0x520) (.ld 0x460)))).stmt,
    EvmDsl.mstore (c 0x480) (EvmDsl.eXor (load (g 0x420)) (Fx.mul (.ld 0x460) (.ld 0x520)).stmt),
    put 0x420 (EvmDsl.eAdd (g 0x420) (g 0x440))] := rfl

/-- **One pass of the Horner loop** takes the words `m + 1 …` to `m …`. -/
theorem horner_pass (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (hL : LoadOk load stride pos0 K W Inv fns ctx rank hidden R w) (hI : Stays Inv)
    (hb : pos0 + stride * K < 2 ^ 64) {G0 : Nat → UInt8} (hInv : Inv G0) {s tt : F}
    (vt : val G0 0x460 = rep tt) {G : Nat → UInt8} {m : Nat} (h : LIn stride pos0 K W G0 G s tt (m + 1))
    (hm : 1 ≤ m) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun st => ∃ G', Line w G' [] st ∧ LIn stride pos0 K W G0 G' s tt m) R
      (EvmDsl.seqList [
        P3AirCommon.dec 0x500 stride, P3AirCommon.put 0x560 (load (P3AirCommon.g 0x500)),
        (Ln.put 0x540 (.xor (.ld 0x540) (.ld 0x560))).stmt,
        (Ln.put 0x520 (.xor (.ld 0x560) (.mul (.ld 0x520) (.ld 0x460)))).stmt]) := by
  have hm2 := h.m2
  have hsm : stride * (m + 1) = stride * m + stride := Nat.mul_succ stride m
  have bnd : pos0 + stride * (m + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) hb
  -- `ptr ← ptr - stride`
  let G1 := upd G 0x500 (word (pos0 + stride * m))
  have e1 : prun ctx.calldata (P3AirCommon.dec 0x500 stride) (G, []) = some (G1, []) := by
    rw [P3AirMaskTable.sub_run _ _ (by decide) (Nat.lt_of_le_of_lt (by rw [Nat.mul_add, Nat.mul_one] at bnd; omega) big),
      h.vptr, show 2 ^ 256 + (pos0 + stride * (m + 1)) - stride = (pos0 + stride * m) + 2 ^ 256 by
        rw [Nat.mul_add, Nat.mul_one]; omega, Nat.add_mod_right, small_mod (by omega)]
  have k1 : ∀ q, 96 ≤ q → Scr q → G1 q = G q := fun q h1 h2 => up_apart _ _ _ _ (by unfold Scr at h2; omega)
  have i1 : Inv G1 := hI G0 G1 hInv fun q h1 h2 => (k1 q h1 h2.1).trans (h.keep q h1 h2.1)
  have p1 : val G1 0x500 = pos0 + stride * m := val_word _ _ (Nat.lt_of_lt_of_le (by omega) big)
  refine hp hR e1 ?_
  -- `coef ← word m`
  refine hoare_seq (put_push hR (by decide) (hL 0x500 (.inl rfl) G1 [] m i1 (by omega) p1))
    (P3OrdinaryRun.hoare_ex fun G2' => hoare_and' fun h2 => ?_)
  let G2 := upd G2' 0x560 (word (rep (W m)))
  have k2 : ∀ q, 96 ≤ q → Scr q → G2 q = G q := fun q h1 h2' => by
    show upd G2' 0x560 _ q = G q
    rw [up_apart _ _ _ _ (by unfold Scr at h2'; omega), h2 q h1, k1 q h1 h2']
  have v2 : ∀ q, q = 0x540 ∨ q = 0x520 ∨ q = 0x460 → val G2 q = val G q := fun q hq => by
    show val (upd G2' 0x560 _) q = _
    rw [ap32 _ _ _ _ (by omega), val_congr fun r r1 r2 => (h2 r (by omega)).trans (up_apart _ _ _ _ (by omega))]
  have c2 : val G2 0x560 = rep (W m) := val_word _ _ (rep_lt _)
  -- `linear ← linear + coef`
  let ρ3 : Nat → F := fun q => if q = 0x540 then add s (UniPoly.evalCoeffs (ws W K (m + 1)) one) else W m
  refine hoare_seq (put_fx hR hfn hrank 0x540 (.xor (.ld 0x540) (.ld 0x560)) ρ3 (by decide) (by decide) rfl
    (G := G2) (fun a ha => by
      simp only [Fx.reads, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [v2 _ (.inl rfl), h.vlin]; rfl
      · rw [c2]; rfl))
    (P3OrdinaryRun.hoare_ex fun G3 => hoare_and' fun h3 => ?_)
  -- `poly ← coef + poly · t`
  have f3 : ∀ q, q = 0x560 ∨ q = 0x520 ∨ q = 0x460 ∨ q = 0x500 → val G3 q = val G2 q := fun q hq =>
    val_congr fun r r1 r2 => h3.2 r (by omega) (by omega)
  let P := UniPoly.evalCoeffs (ws W K (m + 1)) tt
  let ρ4 : Nat → F := fun q => if q = 0x560 then W m else if q = 0x520 then P else tt
  have vt3 : val G3 0x460 = rep tt := by
    rw [f3 _ (.inr (.inr (.inl rfl))), v2 _ (.inr (.inr rfl)),
      val_congr fun r r1 r2 => h.keep r (by omega) (by unfold Scr; omega), vt]
  refine hoare_weaken (fun _ h => h) (fun st ⟨G4, ht, hv4, hf4⟩ => ⟨G4, ht, ?_⟩) (fun _ h => h)
    (put_fx hR hfn hrank 0x520 (.xor (.ld 0x560) (.mul (.ld 0x520) (.ld 0x460))) ρ4 (by decide) (by decide) rfl
      (G := G3) (fun a ha => by
        simp only [Fx.reads, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · rw [f3 _ (.inl rfl), c2]; rfl
        · rw [f3 _ (.inr (.inl rfl)), v2 _ (.inr (.inl rfl)), h.vpoly]; rfl
        · rw [vt3]; rfl))
  have hc := ws_cons W K m (by omega)
  refine ⟨hm, by omega, ?_, ?_, ?_, fun q h1 h2 => ?_⟩
  · rw [val_congr fun r r1 r2 => hf4 r (by omega) (by omega), f3 _ (.inr (.inr (.inr rfl))),
      show val G2 0x500 = val G1 0x500 from val_congr fun r r1 r2 =>
        (up_apart _ _ _ _ (by omega)).trans (h2 r (by omega)), p1]
  · rw [hv4, hc]
    show rep (add (W m) (mul P tt)) = rep (add (W m) (mul tt P))
    rw [mul_comm P tt]
  · rw [val_congr fun r r1 r2 => hf4 r (by omega) (by omega), h3.1, hc]
    show rep (add (add s (UniPoly.evalCoeffs (ws W K (m + 1)) one)) (W m)) =
      rep (add s (add (W m) (mul one (UniPoly.evalCoeffs (ws W K (m + 1)) one))))
    rw [LawfulCommRing.one_mul, add_assoc, add_comm (UniPoly.evalCoeffs _ one) (W m)]
  · have h2' := h2; unfold Scr at h2'
    rw [hf4 q h1 (by omega), h3.2 q h1 (by omega), k2 q h1 h2, h.keep q h1 h2]

/-- **One round**: from the claim `s` at `sigma`, the challenge `tt` at `t`, `pos = pos0` and
`bytes = stride K`, the round leaves `(expand ⟨W 0, [W 1 … W (K-1)]⟩ s).eval tt` at `sigma` and
`pos0 + stride K` at `pos`, and changes nothing from 96 on outside its slots. -/
theorem advance_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hL : LoadOk load stride pos0 K W Inv fns ctx rank hidden R w) (hI : Stays Inv)
    (hK : 2 ≤ K) (hst : 1 ≤ stride) (hb : pos0 + stride * K < 2 ^ 64) {G0 : Nat → UInt8} (hInv : Inv G0)
    {s tt : F} (vpos : val G0 0x420 = pos0) (vbytes : val G0 0x440 = stride * K)
    (vsig : val G0 0x480 = rep s) (vt : val G0 0x460 = rep tt) :
    EvmHoare fns ctx rank hidden (Line w G0 [])
      (fun st => ∃ G, Line w G [] st ∧ val G 0x480 = rep ((expand ⟨W 0, ws W K 1⟩ s).eval tt) ∧
        val G 0x420 = pos0 + stride * K ∧ ∀ q, 96 ≤ q → AdvOut q → G q = G0 q) R
      (P3AirCommon.advance stride load) := by
  have hKm : stride * K = stride * (K - 1) + stride := by
    rw [← Nat.mul_succ, show (K - 1).succ = K by omega]
  rw [advance_eq]
  -- `ptr ← pos + bytes - stride`
  let G1 := upd G0 0x500 (word (pos0 + stride * (K - 1)))
  have e1 := init_run ctx.calldata G0 stride pos0 (stride * K) vpos vbytes hb (by omega)
  rw [show pos0 + stride * K - stride = pos0 + stride * (K - 1) by omega] at e1
  have k1 : ∀ q, 96 ≤ q → Scr q → G1 q = G0 q := fun q h1 h2 => up_apart _ _ _ _ (by unfold Scr at h2; omega)
  have i1 : Inv G1 := hI G0 G1 hInv fun q h1 h2 => k1 q h1 h2.1
  refine hp hR e1 ?_
  -- `poly ← word K-1`
  refine hoare_seq (put_push hR (by decide) (hL 0x500 (.inl rfl) G1 [] (K - 1) i1 (by omega)
    (val_word _ _ (Nat.lt_of_lt_of_le (by omega) big))))
    (P3OrdinaryRun.hoare_ex fun G2' => hoare_and' fun h2 => ?_)
  let G2 := upd G2' 0x520 (word (rep (W (K - 1))))
  have k2 : ∀ q, 96 ≤ q → Scr q → G2 q = G0 q := fun q h1 h2' => by
    show upd G2' 0x520 _ q = G0 q
    rw [up_apart _ _ _ _ (by unfold Scr at h2'; omega), h2 q h1]; exact k1 q h1 h2'
  have v2 : val G2 0x480 = rep s := by
    rw [val_congr fun r r1 r2 => k2 r (by omega) (by unfold Scr; omega), vsig]
  -- `linear ← sigma + poly`
  let ρ3 : Nat → F := fun q => if q = 0x480 then s else W (K - 1)
  refine hoare_seq (put_fx hR hfn hrank 0x540 (.xor (.ld 0x480) (.ld 0x520)) ρ3 (by decide) (by decide) rfl
    (G := G2) (fun a ha => by
      simp only [Fx.reads, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [v2]; rfl
      · exact (val_word _ _ (rep_lt _)).trans rfl))
    (P3OrdinaryRun.hoare_ex fun G3 => hoare_and' fun h3 => ?_)
  have l0 : LIn stride pos0 K W G0 G3 s tt (K - 1) := by
    have hl := ws_last W K (by omega)
    refine ⟨by omega, by omega, ?_, ?_, ?_, fun q q1 q2 => ?_⟩
    · rw [val_congr fun r r1 r2 => h3.2 r (by omega) (by omega)]
      show val (upd G2' 0x520 _) 0x500 = _
      rw [ap32 _ _ _ _ (by omega), val_congr fun r r1 r2 => h2 r (by omega),
        val_word _ _ (Nat.lt_of_lt_of_le (by omega) big)]
    · rw [val_congr fun r r1 r2 => h3.2 r (by omega) (by omega), hl, ev_single]
      exact val_word _ _ (rep_lt _)
    · rw [h3.1, hl, ev_single]; rfl
    · have q2' := q2; unfold Scr at q2'
      rw [h3.2 q q1 (by omega), k2 q q1 q2]
  -- the Horner loop
  refine hoare_seq (M := fun st => ∃ G, Line w G [] st ∧ LIn stride pos0 K W G0 G s tt 1) ?_ ?_
  · refine hoare_weaken (P := fun st => ∃ G m, Line w G [] st ∧ LIn stride pos0 K W G0 G s tt m)
      (fun st hs => ⟨G3, K - 1, hs, l0⟩) (fun _ h => h) (fun _ h => h) ?_
    refine hoare_while hR hE
      (Ib := fun st => ∃ G m, Line w G [] st ∧ LIn stride pos0 K W G0 G s tt (m + 1) ∧ 1 ≤ m)
      (fun st t' ⟨G, m, hs, ha⟩ k e => ⟨G, m, line_stable w G [] st t' hs k e, ha⟩) ?_ ?_
    · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun m => ?_
      intro st ⟨hs, hd⟩
      have hm1 := hd.m1
      have hm2 := hd.m2
      have hpm : val G 0x420 = pos0 := by
        rw [val_congr fun r r1 r2 => hd.keep r (by omega) (by unfold Scr; omega), vpos]
      have hsm : stride * m ≤ stride * K := Nat.mul_le_mul_left _ (by omega)
      have hs1 : stride * 1 ≤ stride * m := Nat.mul_le_mul_left _ hm1
      refine P3OrdinaryNibble.cond_branch hR (cond_run ctx.calldata G stride pos0 (pos0 + stride * m) hpm hd.vptr
        (by omega) (by omega)) (fun hc t' ht => ⟨G, m - 1, ht, ?_, ?_⟩) (fun hc t' ht => ⟨G, ht, ?_⟩) st hs
      · rw [show m - 1 + 1 = m by
          rcases Nat.lt_or_ge (pos0 + stride) (pos0 + stride * m) with c | c
          · omega
          · rw [ite_eq_right (by omega)] at hc; exact absurd rfl hc]
        exact hd
      · rcases Nat.lt_or_ge (pos0 + stride) (pos0 + stride * m) with c | c
        · rcases Nat.lt_or_ge m 2 with c2 | c2
          · have : m = 1 := by omega
            subst this; omega
          · omega
        · rw [ite_eq_right (by omega)] at hc; exact absurd rfl hc
      · rcases Nat.lt_or_ge (pos0 + stride) (pos0 + stride * m) with c | c
        · rw [ite_eq_left c] at hc; exact absurd hc (by decide)
        · have : m = 1 := by
            rcases Nat.lt_or_ge m 2 with c2 | c2
            · omega
            · have : stride * 2 ≤ stride * m := Nat.mul_le_mul_left _ c2
              omega
          subst this; exact hd
    · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun m => ?_
      intro st ⟨hs, hd, hm⟩
      exact hoare_weaken (fun _ h => h) (fun t' ⟨G', ht, hg⟩ => ⟨G', m, ht, hg⟩) (fun _ h => h)
        (horner_pass hR hfn hrank hL hI hb hInv vt hd hm) st hs
  refine P3OrdinaryRun.hoare_ex fun G4 => hoare_and' fun h4 => ?_
  have hp4 : val G4 0x420 = pos0 := by
    rw [val_congr fun r r1 r2 => h4.keep r (by omega) (by unfold Scr; omega), vpos]
  have hb4 : val G4 0x440 = stride * K := by
    rw [val_congr fun r r1 r2 => h4.keep r (by omega) (by unfold Scr; omega), vbytes]
  have ht4 : val G4 0x460 = rep tt := by
    rw [val_congr fun r r1 r2 => h4.keep r (by omega) (by unfold Scr; omega), vt]
  -- `poly ← linear + poly · t`
  let E1 := UniPoly.evalCoeffs (ws W K 1) one
  let P1 := UniPoly.evalCoeffs (ws W K 1) tt
  let ρ5 : Nat → F := fun q => if q = 0x540 then add s E1 else if q = 0x520 then P1 else tt
  refine hoare_seq (put_fx hR hfn hrank 0x520 (.xor (.ld 0x540) (.mul (.ld 0x520) (.ld 0x460))) ρ5 (by decide)
    (by decide) rfl (G := G4) (fun a ha => by
      simp only [Fx.reads, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [h4.vlin]; rfl
      · rw [h4.vpoly]; rfl
      · rw [ht4]; rfl))
    (P3OrdinaryRun.hoare_ex fun G5 => hoare_and' fun h5 => ?_)
  let poly' := add (add s E1) (mul P1 tt)
  have v5 : val G5 0x520 = rep poly' := h5.1
  have k5 : ∀ q, 96 ≤ q → Scr q → G5 q = G0 q := fun q q1 q2 => by
    have q2' := q2; unfold Scr at q2'
    rw [h5.2 q q1 (by omega)]; exact h4.keep q q1 q2
  -- `sigma ← word 0 + t · poly`
  let ρ6 : Nat → F := fun q => if q = 0x460 then tt else poly'
  have hA6 : Agree G5 ρ6 [0x460, 0x520] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [val_congr fun r r1 r2 => k5 r (by omega) (by unfold Scr; omega), vt]; rfl
    · rw [v5]; rfl
  let V := add (W 0) (mul tt poly')
  show EvmHoare _ _ _ _ _ _ _ (.seq (.seq (.seq (Fx.mul (.ld 0x460) (.ld 0x520)).stmt
    (.seq (load (P3AirCommon.g 0x420)) (.prim (.coreOp 0x18))))
    (.seq (EvmDsl.pushNat 0x480) (.prim (.coreOp 0x52)))) (P3AirCommon.put 0x420
      (EvmDsl.eAdd (P3AirCommon.g 0x420) (P3AirCommon.g 0x440))))
  refine hoare_seq (M := fun st => ∃ G, Line w G [] st ∧ val G 0x480 = rep V ∧
    ∀ q, 96 ≤ q → Scr q → (q < 0x480 ∨ 0x4a0 ≤ q) → G q = G0 q) ?_ ?_
  · refine hoare_seq (M := fun st => ∃ G, Line w G [rep V] st ∧ ∀ q, 96 ≤ q → Scr q → G q = G0 q) ?_
      (P3OrdinaryRun.hoare_ex fun G7 => hoare_and' fun h7 => hq hR (store_run ctx.calldata G7 0x480 _ (by decide))
        fun st ht => ⟨_, ht, val_word _ _ (rep_lt _), fun q q1 q2 q3 => (up_apart _ _ _ _ (by omega)).trans (h7 q q1 q2)⟩)
    refine hoare_seq (fx_spec hR hfn hrank (S := [0x460, 0x520]) (by decide)
      (Fx.mul (.ld 0x460) (.ld 0x520)) (by decide) rfl (st := []) hA6)
      (P3OrdinaryRun.hoare_ex fun G6 => hoare_and' fun h6 => ?_)
    have i6 : Inv G6 := hI G0 G6 hInv fun q q1 q2 => (h6 q q1).trans (k5 q q1 q2.1)
    have p6 : val G6 0x420 = pos0 + stride * 0 := by
      rw [val_congr fun r r1 r2 => h6 r (by omega), val_congr fun r r1 r2 => k5 r (by omega) (by unfold Scr; omega),
        vpos, Nat.mul_zero, Nat.add_zero]
    refine hoare_seq (hL 0x420 (.inr rfl) G6 [rep (Fx.eval ρ6 (.mul (.ld 0x460) (.ld 0x520)))] 0 i6 (by omega) p6)
      (P3OrdinaryRun.hoare_ex fun G7 => hoare_and' fun h7 => ?_)
    refine hq hR (F' := G7) (st' := [rep V]) ?_
      fun t' ht => ⟨G7, ht, fun q q1 q2 => (h7 q q1).trans ((h6 q q1).trans (k5 q q1 q2))⟩
    show pstep ctx.calldata (.coreOp 0x18) (G7, [rep (W 0), rep (mul tt poly')]) = _
    rw [P3AirMaskTable.pstep_xor, ← rep_add]
  refine P3OrdinaryRun.hoare_ex fun G8 => hoare_and' fun h8 => ?_
  have hp8 : val G8 0x420 = pos0 := by
    rw [val_congr fun r r1 r2 => h8.2 r (by omega) (by unfold Scr; omega) (by omega), vpos]
  have hb8 : val G8 0x440 = stride * K := by
    rw [val_congr fun r r1 r2 => h8.2 r (by omega) (by unfold Scr; omega) (by omega), vbytes]
  refine hq hR (pos_run ctx.calldata G8 pos0 (stride * K) hp8 hb8 hb) fun st ht => ⟨_, ht, ?_, ?_, ?_⟩
  · rw [ap32 _ _ _ _ (by omega), h8.1]
    show rep (add (W 0) (mul tt (add (add s E1) (mul P1 tt)))) =
      rep (add (W 0) (mul tt (add (add s E1) (mul tt P1))))
    rw [mul_comm P1 tt]
  · exact val_word _ _ (Nat.lt_of_lt_of_le hb big)
  · intro q q1 q2
    have q2' := q2; unfold AdvOut at q2'
    rw [up_apart _ _ _ _ (by omega)]
    exact h8.2 q q1 q2.1 (by omega)

#assert_std_axioms horner_pass advance_spec

end Round

/-! ## Packets in memory -/

/-- Packet word `k` in memory at `pos0 + 32 k`. -/
def InMem (pos0 K : Nat) (W : Nat → F) (G : Nat → UInt8) : Prop :=
  ∀ k, k < K → val G (pos0 + 32 * k) = rep (W k)

/-- `eMload` loads a packet held in memory. -/
theorem mload_ok (hR : HaltOk R) (pos0 K : Nat) (W : Nat → F) :
    LoadOk EvmDsl.eMload 32 pos0 K W (InMem pos0 K W) fns ctx rank hidden R w := by
  intro sl hsl G st k hI hk hv
  refine hq hR (P3ExitRoundsLoop.ld_ind ctx.calldata G sl (by rcases hsl with rfl | rfl <;> decide) st)
    fun t ht => ⟨G, ?_, fun _ _ => rfl⟩
  rw [hv, hI k hk] at ht; exact ht

/-- A packet above the round's slots survives the round's stores. -/
theorem mem_stays (pos0 K : Nat) (W : Nat → F) (h : 0x580 ≤ pos0) : Stays (InMem pos0 K W) :=
  fun G G' hI hk k hk' => by
    rw [val_congr fun r r1 r2 => hk r (by omega) ⟨by unfold Scr; omega, by omega, by omega⟩]
    exact hI k hk'

/-- **A mask round**: `advance 32 eMload` over a packet held in memory above the slots. -/
theorem mask_round (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) {pos0 K : Nat} {W : Nat → F} (hK : 2 ≤ K) (hp : 0x580 ≤ pos0)
    (hb : pos0 + 32 * K < 2 ^ 64) {G0 : Nat → UInt8} (hW : InMem pos0 K W G0) {s tt : F}
    (vpos : val G0 0x420 = pos0) (vbytes : val G0 0x440 = 32 * K)
    (vsig : val G0 0x480 = rep s) (vt : val G0 0x460 = rep tt) :
    EvmHoare fns ctx rank hidden (Line w G0 [])
      (fun st => ∃ G, Line w G [] st ∧ val G 0x480 = rep ((expand ⟨W 0, ws W K 1⟩ s).eval tt) ∧
        val G 0x420 = pos0 + 32 * K ∧ ∀ q, 96 ≤ q → AdvOut q → G q = G0 q) R
      (P3AirCommon.advance 32 EvmDsl.eMload) :=
  advance_spec hR hE hfn hrank (mload_ok hR pos0 K W) (mem_stays pos0 K W hp) hK (by decide) hb hW
    vpos vbytes vsig vt

#assert_std_axioms mload_ok mem_stays mask_round


end Dreggference.Evm.P3AirAdvance

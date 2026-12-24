-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Later

/-!
# All accounts are written back

`write_all`: after both loops over the caller's copies the buffer is the memory over regions, with the data that its regions get next, uncut.
-/

namespace SolanaLift.Layout
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Path
open Cpi (exec)

set_option autoImplicit false
attribute [local irreducible] near

/-- What the writes of headers and of the caller's lengths leave of a memory over regions: each region's place, length and writability, and the accounts' data. -/
structure Evo (regions : Array RegionDesc) (b b' : Memory) : Prop where
  count : b'.input.size = b.input.size
  parts : ∀ (i : Nat) (r : InputRegion), b.input[i]? = some r → ∃ r' : InputRegion, b'.input[i]? = some r' ∧ r'.writable = r.writable ∧ r'.data.size = r.data.size ∧ ((∃ d j, regions[i]? = some d ∧ d.account = some j) → r' = r)
  sizes : ∀ g, (b'.bytes g).size = (b.bytes g).size
  delta : b'.resizeDelta = b.resizeDelta

namespace Evo
variable {regions : Array RegionDesc} {b b' b'' : Memory} {P : Plan}

theorem refl (b : Memory) : Evo regions b b := ⟨rfl, fun _ r h => ⟨r, h, rfl, rfl, fun _ => rfl⟩, fun _ => rfl, rfl⟩
theorem trans (h : Evo regions b b') (g : Evo regions b' b'') : Evo regions b b'' :=
  ⟨g.count.trans h.count, fun i r hr => by
    obtain ⟨r1, h1, w1, s1, e1⟩ := h.parts i r hr
    obtain ⟨r2, h2, w2, s2, e2⟩ := g.parts i r1 h1
    exact ⟨r2, h2, w2.trans w1, s2.trans s1, fun x => (e2 x).trans (e1 x)⟩, fun x => (g.sizes x).trans (h.sizes x), g.delta.trans h.delta⟩

theorem good (h : Evo regions b b') {w : Bool} {n : Nat} {l : Loc} (g : Sim.Good P w n l b) : Sim.Good P w n l b' := by
  refine ⟨?_, g.there, fun e i r hi hr => ?_⟩
  · unfold Fits; rw [h.sizes]; exact g.fits
  · have hs : i < b.input.size := by rw [← h.count]; exact (Array.getElem?_eq_some_iff.1 hr).1
    obtain ⟨r', h1, h2, -⟩ := h.parts i _ (Array.getElem?_eq_getElem hs)
    rw [hr] at h1; cases h1
    exact h2.trans (g.write e i _ hi (Array.getElem?_eq_getElem hs))

/-- A write into a header, or outside of the input. -/
theorem set (b : Memory) (g : RegionId) (d : ByteArray) (sz : d.size = (b.bytes g).size) (no : ∀ i, g = .input i → ¬ ∃ d j, regions[i]? = some d ∧ d.account = some j) : Evo regions b (b.setBytes g d) := by
  have sizes : ∀ x, ((b.setBytes g d).bytes x).size = (b.bytes x).size := fun x => by
    by_cases c : x = g
    · subst c
      rw [Cpi.bytes_setBytes, ite_eq_left rfl]
      cases x with
      | input i =>
        dsimp only
        split
        · exact sz
        · rename_i c; simp [Memory.bytes, Array.getElem?_eq_none (Nat.le_of_not_lt c)]
      | stack => exact sz
      | heap => exact sz
      | _ => rfl
    · rw [Cpi.bytes_setBytes, ite_eq_right c]
  cases g with
  | input j =>
    refine ⟨by simp [Memory.setBytes], fun i r hr => ?_, sizes, rfl⟩
    simp only [Memory.setBytes, Array.getElem?_modify, hr]
    by_cases c : j = i
    · subst c
      rw [bytes_input hr] at sz
      exact ⟨{ r with data := d }, by simp, rfl, sz, fun x => absurd x (no j rfl)⟩
    · exact ⟨r, by simp [c], rfl, rfl, fun _ => rfl⟩
  | _ => exact ⟨rfl, fun _ r h => ⟨r, h, rfl, rfl, fun _ => rfl⟩, sizes, rfl⟩

theorem store (b : Memory) (l : Loc) (n : Nat) (v : U64) (no : ∀ i, l.region = .input i → ¬ ∃ d j, regions[i]? = some d ∧ d.account = some j) : Evo regions b (b.store l n v) := set b _ _ (by simp [storeLE64]) no

end Evo

theorem set_delta (m : Memory) (g : RegionId) (d : ByteArray) : (m.setBytes g d).resizeDelta = m.resizeDelta := by cases g <;> rfl

/-- A word that is read where nothing was written. -/
theorem load_other {b : Memory} {l : Loc} {g : RegionId} {d : ByteArray} (h : g ≠ l.region) (n : Nat) : (b.setBytes g d).load l n = b.load l n := by unfold Memory.load; rw [bytes_set _ _ _ _ h]

theorem load_apart {b : Memory} {l l' : Loc} {n m : Nat} {v : U64} (h : l'.region ≠ l.region ∨ l.off + n ≤ l'.off ∨ l'.off + m ≤ l.off) : (b.store l' m v).load l n = b.load l n := by
  by_cases c : l'.region = l.region
  · have h := h.resolve_left (fun x => x c)
    unfold Memory.load loadLE64 Memory.store
    rw [c, Cpi.bytes_setBytes, ite_eq_left rfl]
    cases hg : l.region with
    | input i =>
      dsimp only
      split
      · exact congrArg UInt64.ofNat (loadLE_congr n _ _ fun k hk => by unfold storeLE64; rw [Refine.storeLE_get!, ite_eq_right (by omega)])
      · rename_i c; simp [Memory.bytes, Array.getElem?_eq_none (Nat.le_of_not_lt c)]
    | stack => dsimp only; exact congrArg UInt64.ofNat (loadLE_congr n _ _ fun k hk => by unfold storeLE64; rw [Refine.storeLE_get!, ite_eq_right (by omega)])
    | heap => dsimp only; exact congrArg UInt64.ofNat (loadLE_congr n _ _ fun k hk => by unfold storeLE64; rw [Refine.storeLE_get!, ite_eq_right (by omega)])
    | _ => rfl
  · exact load_other c n

section
variable {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {f f' : FeatureSet} {ch : Chained regions} {ne : 0 < regions.size} {s t : SysState}

/-- **One account is written back.** Today's runtime writes the header, and the older one the header and the data; when the region gets the data too, it is the buffer, cut again. -/
theorem write_one (ix : s.ctx.instr = instr ∧ t.ctx.instr = instr) (dep : s.ctx.isDeprecated = false ∧ t.ctx.isDeprecated = false) (v1 : s.ctx.features.active .virtual_address_space_adjustments = false)
    (v2 : t.ctx.features.active .virtual_address_space_adjustments = true) (v3 : t.ctx.features.active .account_data_direct_mapping = true) (old : s.memCfg.vasAdjust = false) (small : (planOf regions ch ne).end_ ≤ 2 ^ 32)
    {G : Nat → Option ByteArray} {a b : Memory} (C : Cut (planOf regions ch ne) a (later G b)) {U U' : TxnCtx} {x y : Account} {j m n lenAt : Nat} {h d : RegionDesc} (hj : j < instr.accounts.size) (p : Placed T₀ instr regions j m h d)
    (hG : G m = none ∧ G (m + 1) = none) (ex : U.accounts[idxOf instr j]? = some x) (ey : U'.accounts[idxOf instr j]? = some y) (same : x.lamports = y.lamports ∧ x.owner = y.owner ∧ x.data = y.data) {ca ca' : CallerAccount} {t₀ : SysState}
    (cp : Copy (planOf regions ch ne) T₀ instr regions lenAt j n true ca ca' t₀) (gl : Sim.Good (planOf regions ch ne) true 8 ca'.lamports b) (go : Sim.Good (planOf regions ch ne) true 32 ca'.owner b) (gn : Sim.Good (planOf regions ch ne) true 8 ca'.len b)
    (says : (b.load ca'.len 8).toNat = n) {rh rd : InputRegion} (hrh : b.input[m]? = some rh ∧ rh.data.size = h.regionSz ∧ rh.writable = true) (hrd : b.input[m + 1]? = some rd) (tidy : ∀ k, n ≤ k → k < rd.data.size → rd.data.get! k = 0)
    (al : near T₀ instr j % 8 = 0) (lo : h.vaddrOffset ≤ near T₀ instr j) (c : Nat) (u : Unit) (t' : SysState) (run : exec (Sys.updateCallerAccount ca') (at_ t c U' b) = (.ok u, t')) :
    ∃ a' b', t' = at_ t c U' b' ∧ exec (Sys.updateCallerAccount ca) (at_ s c U a) = (.ok (), at_ s c U a') ∧ Cut (planOf regions ch ne) a' (later (fun i => if i = m + 1 then some y.data else G i) b') ∧ a'.resizeDelta = a.resizeDelta ∧
      Evo regions b b' ∧ y.data.size ≤ (acctOf T₀ instr j).data.size + 10240 ∧
      ∀ l : Loc, (∀ i, l.region ≠ .input i) → (ca'.len.region ≠ l.region ∨ l.off + 8 ≤ ca'.len.off ∨ ca'.len.off + 8 ≤ l.off) → b'.load l 8 = b.load l 8 := by
  obtain ⟨sl, so, sd⟩ := same
  rw [todays_eq ix.2 dep.2 v2 v3 hj ey cp.index.2, cp.orig.2] at run
  rw [olders_eq ix.1 dep.1 v1 hj ex cp.index.1, cp.orig.1]
  unfold todays at run
  unfold olders
  rw [sl, so, sd]
  have fl : Free G ca'.lamports := fun i hi => by rw [cp.lamports m h d p] at hi; cases hi; exact hG.1
  have fo : Free G ca'.owner := fun i hi => by rw [cp.owner m h d p] at hi; cases hi; exact hG.1
  have os : y.owner.bytes.size = 32 := y.owner.size_eq
  have noacc : ¬ ∃ d j, regions[m]? = some d ∧ d.account = some j := fun ⟨d', j', h1, h2⟩ => by rw [p.head] at h1; cases h1; rw [p.headBuf.2.1] at h2; cases h2
  have C1 := C.later_store (by decide) fl gl (UInt64.ofNat y.lamports)
  have E1 : Evo regions b (b.store ca'.lamports 8 (UInt64.ofNat y.lamports)) := .store _ _ _ _ fun i hi => by rw [cp.lamports m h d p] at hi; cases hi; exact noacc
  have lo1 : ∀ l : Loc, (∀ i, l.region ≠ .input i) → (b.store ca'.lamports 8 (UInt64.ofNat y.lamports)).load l 8 = b.load l 8 := fun l nl => load_apart (.inl (by rw [cp.lamports m h d p]; exact fun e => nl _ e.symm))
  rw [exec_step (at_storeU64 t c U' b _ _)] at run
  rw [exec_step (at_storeU64 s c U a _ _), cp.lamports'.1]
  have k1 : (a.store ((planOf regions ch ne).flat ca'.lamports) 8 (UInt64.ofNat y.lamports)).resizeDelta = a.resizeDelta := set_delta _ _ _
  generalize b.store ca'.lamports 8 (UInt64.ofNat y.lamports) = b1 at *
  generalize a.store ((planOf regions ch ne).flat ca'.lamports) 8 (UInt64.ofNat y.lamports) = a1 at *
  have C2 := C1.later_write fo y.owner.bytes (by rw [os]; exact E1.good go)
  have E2 : Evo regions b1 (b1.setBytes ca'.owner.region (y.owner.bytes.copySlice 0 (b1.bytes ca'.owner.region) ca'.owner.off y.owner.bytes.size)) := by
    have g := (E1.good go).fits.resolve_left (by decide)
    refine .set _ _ _ (by rw [Cpi.size_copy _ _ _ (by omega), os]; omega) fun i hi => by rw [cp.owner m h d p] at hi; cases hi; exact noacc
  have lo2 : ∀ l : Loc, (∀ i, l.region ≠ .input i) → (b1.setBytes ca'.owner.region (y.owner.bytes.copySlice 0 (b1.bytes ca'.owner.region) ca'.owner.off y.owner.bytes.size)).load l 8 = b1.load l 8 :=
    fun l nl => load_other (by rw [cp.owner m h d p]; exact fun e => nl _ e.symm) 8
  rw [exec_step (at_writeBytes t c U' b1 _ _)] at run
  rw [exec_step (at_writeBytes s c U a1 _ _), cp.owner'.1]
  have k2 : (a1.setBytes ((planOf regions ch ne).flat ca'.owner).region (y.owner.bytes.copySlice 0 (a1.bytes ((planOf regions ch ne).flat ca'.owner).region) ((planOf regions ch ne).flat ca'.owner).off y.owner.bytes.size)).resizeDelta = a1.resizeDelta := set_delta _ _ _
  generalize b1.setBytes ca'.owner.region (y.owner.bytes.copySlice 0 (b1.bytes ca'.owner.region) ca'.owner.off y.owner.bytes.size) = b2 at *
  generalize a1.setBytes ((planOf regions ch ne).flat ca'.owner).region (y.owner.bytes.copySlice 0 (a1.bytes ((planOf regions ch ne).flat ca'.owner).region) ((planOf regions ch ne).flat ca'.owner).off y.owner.bytes.size) = a2 at *
  have E := E1.trans E2
  have says2 : (b2.load ca'.len 8).toNat = n := by rw [lo2 _ cp.len.2.1, lo1 _ cp.len.2.1]; exact says
  have gn2 := E.good gn
  have fn : Free G ca'.len := fun i hi => absurd hi (cp.len.2.1 i)
  have says2' : (a2.load ca.len 8).toNat = n := by
    have := C2.load (later_good fn gn2).fits
    rw [show (planOf regions ch ne).flat ca'.len = ca.len by rw [cp.len.1]; exact Plan.flat_other _ cp.len.2.1] at this
    rw [this, ← says2]
    unfold Memory.load; rw [later_bytes fn]
  rw [exec_step (at_loadU64 t c U' b2 _), says2] at run
  rw [exec_step (at_loadU64 s c U a2 _), says2']
  by_cases big : y.data.size > (acctOf T₀ instr j).data.size + 10240
  · rw [ite_eq_left big] at run; cases run
  rw [ite_eq_right big] at run ⊢
  obtain ⟨rh', hr1, hr2, hr3, -⟩ := E.parts _ _ hrh.1
  obtain ⟨rd', hd1, -, -, hd4⟩ := E.parts _ _ hrd
  obtain rfl := hd4 ⟨d, j, p.data, p.dataOf.2.1⟩
  obtain ⟨a', b', q1, q2, q3, q4, q5⟩ := rest_one (s := s) old small C2 U U' p hG cp gn2 ⟨hr1, hr3.trans hrh.2.1, hr2.trans hrh.2.2⟩ hd1 tidy al lo dep.2 c t' (by omega) run
  have sd4 : a2.resizeDelta = a.resizeDelta := k2.trans k1
  have E3 : Evo regions b2 b' ∧ ∀ l : Loc, (∀ i, l.region ≠ .input i) → (ca'.len.region ≠ l.region ∨ l.off + 8 ≤ ca'.len.off ∨ ca'.len.off + 8 ≤ l.off) → b'.load l 8 = b2.load l 8 := by
    rcases q5 with rfl | rfl
    · exact ⟨.refl _, fun _ _ _ => rfl⟩
    · refine ⟨(Evo.store _ _ _ _ fun i hi => absurd hi (cp.len.2.1 i)).trans (.store _ _ _ _ fun i hi => by cases hi; exact noacc), fun l nl ap => ?_⟩
      rw [load_apart (.inl (fun e => nl _ e.symm)), load_apart ap]
  exact ⟨a', b', q1, q2, q3, q4.trans sd4, E.trans E3.1, by omega, fun l nl ap => by rw [E3.2 l nl ap, lo2 l nl, lo1 l nl]⟩

open Classical in
/-- What the regions get when the first `q` of the accounts were written back, those that the callee could write. -/
noncomputable def soon (regions : Array RegionDesc) (instr : InstrInfo) (U' : TxnCtx) (es : Array Entry) (q : Nat) : Nat → Option ByteArray := fun i =>
  match regions[i]? with
  | some d => match d.account with
    | some j => if ∃ (p : Nat) (e : Entry), p < q ∧ es[p]? = some e ∧ e.j = j ∧ e.w = true then some (acctOf U' instr j).data else none
    | none => none
  | none => none

/-- A loop that writes to both memories. -/
theorem loop_two {a b : Memory} {c : Nat} {U U' : TxnCtx} {xs ys : Array CallerAccount} (sz : xs.size = ys.size) (I : Nat → Memory → Memory → Prop) {x y : CallerAccount → SysM Unit}
    (step : ∀ (q : Nat) ca ca' a b, xs[q]? = some ca → ys[q]? = some ca' → I q a b → ∀ t', exec (y ca') (at_ t c U' b) = (.ok (), t') → ∃ a' b', t' = at_ t c U' b' ∧ exec (x ca) (at_ s c U a) = (.ok (), at_ s c U a') ∧ I (q + 1) a' b') (h : I 0 a b) (t' : SysState)
    (run : exec (forIn ys PUnit.unit fun ca _ => y ca >>= fun _ => pure (ForInStep.yield PUnit.unit)) (at_ t c U' b) = (.ok PUnit.unit, t')) :
    ∃ a' b', t' = at_ t c U' b' ∧ exec (forIn xs PUnit.unit fun ca _ => x ca >>= fun _ => pure (ForInStep.yield PUnit.unit)) (at_ s c U a) = (.ok PUnit.unit, at_ s c U a') ∧ I xs.size a' b' := by
  rw [← Array.forIn_toList] at run ⊢
  have go : ∀ (l l' : List CallerAccount) (q : Nat) (a b : Memory) (t' : SysState), q + l.length = xs.size → l.length = l'.length → (∀ (i : Nat) c, l[i]? = some c → xs[q + i]? = some c) → (∀ (i : Nat) c, l'[i]? = some c → ys[q + i]? = some c) → I q a b →
      exec (forIn l' PUnit.unit fun ca _ => y ca >>= fun _ => pure (ForInStep.yield PUnit.unit)) (at_ t c U' b) = (.ok PUnit.unit, t') →
      ∃ a' b', t' = at_ t c U' b' ∧ exec (forIn l PUnit.unit fun ca _ => x ca >>= fun _ => pure (ForInStep.yield PUnit.unit)) (at_ s c U a) = (.ok PUnit.unit, at_ s c U a') ∧ I xs.size a' b' := by
    intro l
    induction l with
    | nil =>
      intro l' q a b t' e e' _ _ h run
      obtain rfl : l' = [] := List.length_eq_zero_iff.1 e'.symm
      simp only [List.length_nil, Nat.add_zero] at e; subst e
      cases run; exact ⟨a, b, rfl, rfl, h⟩
    | cons z l ih =>
      intro l' q a b t' e e' m m' h run
      cases l' with
      | nil => cases e'
      | cons z' l' =>
        rw [List.forIn_cons] at run ⊢
        rw [bind_assoc] at run ⊢
        obtain ⟨⟨⟩, t1, e1, e2⟩ := Cpi.Kept.ok_bind run
        obtain ⟨a1, b1, rfl, h1, h2⟩ := step q z z' a b (m 0 z rfl) (m' 0 z' rfl) h t1 e1
        rw [exec_step h1]
        simp only [pure_bind] at e2 ⊢
        exact ih l' (q + 1) a1 b1 t' (by simp only [List.length_cons] at e; omega) (by simpa using e') (fun i c hc => by rw [show q + 1 + i = q + (i + 1) by omega]; exact m (i + 1) c hc) (fun i c hc => by rw [show q + 1 + i = q + (i + 1) by omega]; exact m' (i + 1) c hc) h2 e2
  exact go xs.toList ys.toList 0 a b t' (by simp) (by simpa using sz) (fun i c hc => by simpa using hc) (fun i c hc => by simpa using hc) h run

/-- What the first `q` turns of the loop have done: `a` and `b` are the memories now, `b₀` the one over regions before. -/
structure Turns (P : Plan) (T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (U' : TxnCtx) (es : Array Entry) (cas' : Array CallerAccount) (d₀ : Int) (b₀ : Memory) (q : Nat) (a b : Memory) : Prop where
  cut : Cut P a (later (soon regions instr U' es q) b)
  evo : Evo regions b₀ b
  says : ∀ (p : Nat) (e : Entry) (ca' : CallerAccount), q ≤ p → es[p]? = some e → cas'[p]? = some ca' → (b.load ca'.len 8).toNat = e.n
  delta : a.resizeDelta = d₀
  fits : ∀ (p : Nat) (e : Entry), p < q → es[p]? = some e → e.w = true → (acctOf U' instr e.j).data.size ≤ (acctOf T₀ instr e.j).data.size + 10240

theorem soon_free {es : Array Entry} {U' : TxnCtx} {q m : Nat} {d : RegionDesc} (h : regions[m]? = some d) (hd : d.account = none) : soon regions instr U' es q m = none := by simp only [soon, h, hd]

theorem soon_new {es : Array Entry} {U' : TxnCtx} {q j m : Nat} {h d : RegionDesc} (p : Placed T₀ instr regions j m h d) (no : ∀ (p : Nat) (e : Entry), p < q → es[p]? = some e → e.j ≠ j) : soon regions instr U' es q (m + 1) = none := by
  simp only [soon, p.data, p.dataOf.2.1]
  rw [ite_eq_right]
  rintro ⟨x, e, h1, h2, h3, -⟩; exact no x e h1 h2 h3

open Classical in
theorem soon_next (K : Known T₀ instr regions metas) {es : Array Entry} {U' : TxnCtx} {q j m : Nat} {h d : RegionDesc} {e : Entry} (p : Placed T₀ instr regions j m h d) (he : es[q]? = some e) (ej : e.j = j) :
    soon regions instr U' es (q + 1) = if e.w = true then fun i => if i = m + 1 then some (acctOf U' instr j).data else soon regions instr U' es q i else soon regions instr U' es q := by
  have split_ : ∀ j', (∃ (p : Nat) (e' : Entry), p < q + 1 ∧ es[p]? = some e' ∧ e'.j = j' ∧ e'.w = true) ↔ (∃ (p : Nat) (e' : Entry), p < q ∧ es[p]? = some e' ∧ e'.j = j' ∧ e'.w = true) ∨ (j = j' ∧ e.w = true) := fun j' => by
    constructor
    · rintro ⟨x, e', h1, h2, h3, h4⟩
      by_cases c : x = q
      · subst c; rw [he] at h2; cases h2; exact .inr ⟨ej.symm.trans h3, h4⟩
      · exact .inl ⟨x, e', by omega, h2, h3, h4⟩
    · rintro (⟨x, e', h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨x, e', by omega, h2⟩
      · exact ⟨q, e, by omega, he, ej.trans h1, h2⟩
  funext i
  unfold soon
  by_cases w : e.w = true
  · rw [ite_eq_left w]
    cases hi : regions[i]? with
    | none => dsimp only; rw [ite_eq_right]; intro c; subst c; rw [p.data] at hi; cases hi
    | some d' =>
      dsimp only
      cases ha : d'.account with
      | none => dsimp only; rw [ite_eq_right]; intro c; subst c; rw [p.data] at hi; cases hi; rw [p.dataOf.2.1] at ha; cases ha
      | some j' =>
        dsimp only
        by_cases c : i = m + 1
        · subst c; rw [p.data] at hi; cases hi; rw [p.dataOf.2.1] at ha; cases ha
          rw [ite_eq_left rfl, ite_eq_left ((split_ j).2 (.inr ⟨rfl, w⟩))]
        · have : j ≠ j' := fun x => by subst x; exact c (K.table.one _ _ _ _ _ hi p.data ha p.dataOf.2.1)
          rw [ite_eq_right c]
          exact ite_congr (propext ((split_ j').trans ⟨fun h => h.resolve_right fun x => this x.1, .inl⟩)) (fun _ => rfl) fun _ => rfl
  · rw [ite_eq_right w]
    split
    · split
      · exact ite_congr (propext ((split_ _).trans ⟨fun h => h.resolve_right fun x => w x.2, .inl⟩)) (fun _ => rfl) fun _ => rfl
      · rfl
    · rfl

/-- Where an account's header is. -/
theorem header_facts (K : Known T₀ instr regions metas) {j m : Nat} {h d : RegionDesc} (p : Placed T₀ instr regions j m h d) : near T₀ instr j % 8 = 0 ∧ h.vaddrOffset ≤ near T₀ instr j := by
  have q := p.headAt
  refine ⟨?_, by omega⟩
  rcases K.table.of_ _ _ p.data with x | ⟨j', m', h', _, _, e, p', r⟩
  · rw [p.dataOf.1] at x; cases x.1
  · rw [p.dataAt.1] at r; omega

/-- **All accounts are written back.** -/
theorem write_all (S : Seen T₀ instr regions metas ch ne f f' s t) {infosVa cnt : Nat} {callee : InstrInfo} {i : Nat} {es : Array Entry} {cas cas' : Array CallerAccount} (C : Copies (planOf regions ch ne) T₀ instr regions infosVa cnt callee t i es cas cas') {U U' : TxnCtx}
    (same : ∀ (p : Nat) (e : Entry), es[p]? = some e → ∃ x y, U.accounts[idxOf instr e.j]? = some x ∧ U'.accounts[idxOf instr e.j]? = some y ∧ x.lamports = y.lamports ∧ x.owner = y.owner ∧ x.data = y.data)
    (tidy : ∀ (p : Nat) (e : Entry) m h d (r : InputRegion), es[p]? = some e → e.w = true → Placed T₀ instr regions e.j m h d → t.vm.mem.input[m + 1]? = some r → ∀ k, e.n ≤ k → k < r.data.size → r.data.get! k = 0)
    (apart : ∀ (p q : Nat) (c c' : CallerAccount), cas'[p]? = some c → cas'[q]? = some c' → p ≠ q → c.len.region ≠ c'.len.region ∨ c'.len.off + 8 ≤ c.len.off ∨ c.len.off + 8 ≤ c'.len.off) (c : Nat) (t' : SysState)
    (run : exec (forIn cas' PUnit.unit fun ca _ => (if ca.writable = true then Sys.updateCallerAccount ca else pure ()) >>= fun _ => pure (ForInStep.yield PUnit.unit)) (at_ t c U' t.vm.mem) = (.ok PUnit.unit, t')) :
    ∃ a' b', t' = at_ t c U' b' ∧ exec (forIn cas PUnit.unit fun ca _ => (if ca.writable = true then Sys.updateCallerAccount ca else pure ()) >>= fun _ => pure (ForInStep.yield PUnit.unit)) (at_ s c U s.vm.mem) = (.ok PUnit.unit, at_ s c U a') ∧
      Turns (planOf regions ch ne) T₀ instr regions U' es cas' s.vm.mem.resizeDelta t.vm.mem es.size a' b' := by
  have K := S.caller.known
  have sz : cas.size = cas'.size := C.size.1.trans C.size.2.symm
  rw [← C.size.1]
  have ix : s.ctx.instr = instr ∧ t.ctx.instr = instr := ⟨S.rel.ctx.instr.trans S.caller.ix, S.caller.ix⟩
  have dep : s.ctx.isDeprecated = false ∧ t.ctx.isDeprecated = false := ⟨S.rel.ctx.deprecated.trans S.notDeprecated, S.notDeprecated⟩
  have v1 : s.ctx.features.active .virtual_address_space_adjustments = false := by rw [S.caller.feats.1]; exact S.caller.layouts.older
  have v2 : t.ctx.features.active .virtual_address_space_adjustments = true := by rw [S.caller.feats.2]; exact S.caller.layouts.regions
  have v3 : t.ctx.features.active .account_data_direct_mapping = true := by rw [S.caller.feats.2]; exact S.caller.layouts.direct
  refine loop_two sz (Turns (planOf regions ch ne) T₀ instr regions U' es cas' s.vm.mem.resizeDelta t.vm.mem) (fun q ca ca' a b hc hc' I t1 r => ?_) ⟨?_, .refl _, fun p e ca' _ he hc => ?_, rfl, fun p _ h => absurd h (Nat.not_lt_zero p)⟩ t' run
  · have hq : q < es.size := by rw [← C.size.1]; exact (Array.getElem?_eq_some_iff.1 hc).1
    have he := Array.getElem?_eq_getElem hq
    generalize es[q] = e at he
    obtain ⟨hj, fj, -, c1, c2, z1, z2, cp⟩ := C.copy q e he
    rw [hc] at z1; rw [hc'] at z2; cases z1; cases z2
    obtain ⟨m, h, d, p, -⟩ := K.table.placed e.j hj fj
    have nx := soon_next K (U' := U') p he rfl
    rw [cp.writable.2] at r
    rw [cp.writable.1]
    by_cases w : e.w = true
    · rw [ite_eq_left w] at r ⊢ nx
      obtain ⟨x, y, hx, hy, sm⟩ := same q e he
      have ho := (Array.getElem?_eq_some_iff.1 p.head).1
      have hs1 : m < t.vm.mem.input.size := by rw [S.rel.mem.count]; exact ho
      have hs2 : m + 1 < t.vm.mem.input.size := by rw [S.rel.mem.count]; exact (Array.getElem?_eq_some_iff.1 p.data).1
      obtain ⟨rh, h1, h2, h3, -⟩ := I.evo.parts m _ (Array.getElem?_eq_getElem hs1)
      obtain ⟨rd, d1, -, -, d4⟩ := I.evo.parts (m + 1) _ (Array.getElem?_eq_getElem hs2)
      obtain rfl := d4 ⟨d, e.j, p.data, p.dataOf.2.1⟩
      obtain ⟨al, lo⟩ := header_facts K p
      have cp' := cp
      rw [w] at cp'
      obtain ⟨a', b', q1, q2, q3, q4, q5, q6, q7⟩ := write_one ix dep v1 v2 v3 S.rel.older S.small I.cut hj p ⟨soon_free p.head p.headBuf.2.1, soon_new p fun x e' lt hx' c => C.oneJ x q e' e hx' he (by omega) c⟩ hx hy sm cp'
        (I.evo.good cp.lamports'.2) (I.evo.good cp.owner'.2) (I.evo.good cp.len.2.2.1) (I.says q e _ (Nat.le_refl _) he hc') ⟨h1, h3.trans (S.plain m h _ p.head (Array.getElem?_eq_getElem hs1) p.headBuf.2.1), h2.trans (S.headers m h _ p.head (Array.getElem?_eq_getElem hs1) p.headBuf.2.1)⟩ d1
        (tidy q e m h d _ he w p (Array.getElem?_eq_getElem hs2)) al lo c _ t1 r
      have ay : (acctOf U' instr e.j) = y := get_acct hy
      refine ⟨a', b', q1, q2, by rw [nx, ay]; exact q3, I.evo.trans q5, fun x e' ca2 hx' he' hc2 => ?_, q4.trans I.delta, fun x e' hx' he' hw => ?_⟩
      · rw [q7 _ ?_ (apart q x _ _ hc' hc2 (by omega))]
        · exact I.says x e' ca2 (by omega) he' hc2
        · obtain ⟨_, _, _, _, _, _, w2, cp2⟩ := C.copy x e' he'
          rw [hc2] at w2; cases w2; exact cp2.len.2.1
      · by_cases c : x = q
        · subst c; rw [he] at he'; cases he'; rw [ay]; exact q6
        · exact I.fits x e' (by omega) he' hw
    · rw [ite_eq_right w] at r ⊢ nx
      cases r
      refine ⟨a, b, rfl, rfl, by rw [nx]; exact I.cut, I.evo, fun x e' ca2 hx' => I.says x e' ca2 (by omega), I.delta, fun x e' hx' he' hw => ?_⟩
      by_cases c : x = q
      · subst c; rw [he] at he'; cases he'; exact absurd hw w
      · exact I.fits x e' (by omega) he' hw
  · have : soon regions instr U' es 0 = fun _ => none := by
      funext i
      unfold soon
      split
      · split
        · rw [ite_eq_right]; rintro ⟨x, _, h, _⟩; exact absurd h (Nat.not_lt_zero x)
        · rfl
      · rfl
    rw [this, later_none]; exact S.rel.mem
  · obtain ⟨_, _, _, _, _, _, z2, cp⟩ := C.copy p e he
    rw [hc] at z2; cases z2; exact cp.says

end
end SolanaLift.Layout

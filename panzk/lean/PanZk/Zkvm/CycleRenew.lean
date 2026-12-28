-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewLeaf

/-! # A D12 Renew through one verified Cycle Step

The 41 state words and the two word programs follow wallet-wasm's
tests/cycle_renew/step.rs. The Step consumes the repeated binding, publishes
it and preserves the spend's 37 public words. Its output cannot be used as
the input to this Step again. This local fact says nothing about reuse of
a nullifier in another receipt, which the ledger must prevent.
-/
namespace PanZk.Zkvm.CycleRenew

open CycleSound CycleCounter CycleWork CycleVerifiedStep
open WordCompile (WordCircuit WordAndRow WordLin)
open CycleRenewLeaf (recording)

set_option autoImplicit false

private def orRow (a b : WordLin) (i : Nat) : WordAndRow :=
  ⟨a, b, (a.xor b).xor (.word i)⟩

private def scan (i : Nat) (k : UInt8) : WordAndRow :=
  orRow (.word i) (.shift i (.srl k)) (i+1)

private def nz (v : Nat → WordLin) (i : Nat) : List WordAndRow :=
  [orRow (v 0) (v 1) i, orRow (.word i) (v 2) (i+1), orRow (.word (i+1)) (v 3) (i+2),
   scan (i+2) 1, scan (i+3) 2, scan (i+4) 4, scan (i+5) 8, scan (i+6) 16, scan (i+7) 32,
   ⟨.word (i+8), .const 1#64, .const 1#64⟩]

private def limbs (base : Nat) (j : Nat) := WordLin.word (base+j)
private def diff (j : Nat) := (limbs 8 j).xor (limbs 12 j)
private def bindRows := (List.range 4).map fun i => WordAndRow.eqLin (limbs 33 i) (limbs 37 i)

def step : WordCircuit :=
  { numWords := 81, inputWords := 41, outputOffset := 0, outputWords := 41,
    andRows := bindRows ++ nz (limbs 8) 45 ++ nz (limbs 12) 54 ++ nz diff 63 ++ nz (limbs 33) 72
    mulRows := [] }

def ports : Ports :=
  ⟨List.range 41, List.range 37 ++ [41,42,43,44], [37,38,39,40],
    [28,29,30,31,32,41,42,43,44].map fun i => (i, 0)⟩

def equalJoin : WordCircuit :=
  { numWords := 82, inputWords := 82, outputOffset := 0, outputWords := 41,
    andRows := (List.range 41).map fun i => WordAndRow.eqLin (.word i) (.word (41+i))
    mulRows := [] }

def joinPorts : Ports := ⟨List.range 82, List.range 41, [], []⟩

theorem rows : step.andRows.length = 44 ∧ equalJoin.andRows.length = 41 := by decide

private theorem or_zero {a b : WordLin} {w : Nat → Word} {i : Nat}
    (h : (orRow a b i).Sat w) (ha : a.eval w = 0) (hb : b.eval w = 0) : w i = 0 := by
  have eq := (WordAndRow.sat_iff _ _).mp h
  simpa [orRow, WordLin.eval_xor, ha, hb] using eq.symm

private theorem scan_zero {w : Nat → Word} {i : Nat} {k : UInt8}
    (h : (scan i k).Sat w) (ha : w i = 0) : w (i+1) = 0 := by
  refine or_zero h (by simpa using ha) ?_
  simp [WordCompile.ShiftOp.eval, ha]

private theorem nonzero {w : Nat → Word} {v : Nat → WordLin} {i : Nat}
    (h : ∀ r ∈ nz v i, r.Sat w)
    (h0 : (v 0).eval w = 0) (h1 : (v 1).eval w = 0)
    (h2 : (v 2).eval w = 0) (h3 : (v 3).eval w = 0) : False := by
  simp only [nz, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const] at h
  obtain ⟨a,b,c,d,e,f,g,j,k,last,_⟩ := h
  have x := or_zero a h0 h1
  have y := or_zero b (by simpa using x) h2
  have z := or_zero c (by simpa using y) h3
  have fin := scan_zero k (scan_zero j (scan_zero g (scan_zero f (scan_zero e (scan_zero d z)))))
  have fin' : w (i+8) = 0 := fin
  simp [WordAndRow.sat_iff, fin'] at last

def zero4 : List Word := [0,0,0,0]
def group (s : List Word) (i : Nat) : List Word := (s.drop i).take 4

structure Consumed (s x t : List Word) : Prop where
  size : s.length = 41
  recover : s = t.take 37 ++ x
  publish : s.drop 37 = x
  binding : group s 33 = x
  nonempty : x ≠ zero4
  cleared : t.drop 37 = zero4
  noOut : (s.drop 28).take 5 = [0,0,0,0,0]
  first : group s 8 ≠ zero4
  second : group s 12 ≠ zero4
  distinct : group s 8 ≠ group s 12

/-- The four nonzero checks use all limbs. In particular two nonzero but
equal nullifiers fail the third check even with fresh auxiliary words. -/
theorem consume {s x t : List Word} (run : Relation step ports s x t) : Consumed s x t := by
  obtain ⟨w, ⟨h, _⟩, fixed, rfl, rfl, rfl⟩ := run
  simp only [step, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨bind, n0⟩, n1⟩, ne⟩, bn⟩ := h
  simp only [ports, List.map_cons, List.map_nil, List.forall_mem_cons] at fixed
  obtain ⟨a,b,c,d,e,f,g,i,j,_⟩ := fixed
  have eq (q : Nat) (hq : q < 4) : w (33+q) = w (37+q) := by
    have r := bind _ (List.mem_map_of_mem (List.mem_range.mpr hq))
    simpa [WordAndRow.sat_eqLin_iff, limbs] using r
  have ctx : [w 33,w 34,w 35,w 36] = [w 37,w 38,w 39,w 40] := by
    simp only [List.cons.injEq, and_true]
    exact ⟨eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide)⟩
  refine ⟨by simp [ports], rfl, rfl, ctx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change [w 37,w 38,w 39,w 40] ≠ zero4
    rw [← ctx]
    intro bad
    simp [zero4] at bad
    apply nonzero bn <;> simp [limbs, bad]
  · change [w 41,w 42,w 43,w 44] = zero4
    rw [f,g,i,j]; rfl
  · change [w 28,w 29,w 30,w 31,w 32] = [0,0,0,0,0]
    rw [a,b,c,d,e]
  · change [w 8,w 9,w 10,w 11] ≠ zero4
    intro bad
    simp [zero4] at bad
    apply nonzero n0 <;> simp [limbs, bad]
  · change [w 12,w 13,w 14,w 15] ≠ zero4
    intro bad
    simp [zero4] at bad
    apply nonzero n1 <;> simp [limbs, bad]
  · change [w 8,w 9,w 10,w 11] ≠ [w 12,w 13,w 14,w 15]
    intro bad
    simp at bad
    apply nonzero ne <;> simp [diff, limbs, WordLin.eval_xor, bad]

theorem no_replay {s x t : List Word} (h : Consumed s x t) (pub after : List Word) :
    ¬ Relation step ports t pub after := by
  intro run
  have h' := consume run
  exact h'.nonempty (h'.publish.symm.trans h.cleared)

/-- Positive control with two distinct nullifiers. The high limbs may
all be zero. Auxiliary words 63 through 65 accumulate 1 xor 3. -/
private def sample (i : Nat) : Word :=
  if i = 8 ∨ i = 33 ∨ i = 37 then 1
  else if i = 12 then 3
  else if i < 45 then 0
  else if i < 54 then 1
  else if i < 63 then 3
  else if i < 66 then 2
  else if i < 72 then 3 else 1

theorem inhabited :
    Relation step ports (ports.stateIn.map sample) (ports.pub.map sample) (ports.stateOut.map sample) :=
  ⟨sample, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

#assert_std_axioms rows consume no_replay inhabited

variable {A : Type}

/-- Registration facts still checked from the four keys. Query lengths
158 and 165 with lift 16 give the selector at 182 and the ladder start at 183. -/
structure Installed (u : Setup A) (header : List UInt64) (expanded : Bool := false) : Prop where
  headerSize : header.length = 102
  contextLength : header.getD 92 0 = 32
  query : u.P.g.nq = if expanded then 165 else 158
  lift : u.P.g.lift = 16
  ladders : u.P.g.taps = 183
  distinct : CycleJoin.Distinct (u.keys (recording header))
  found : ∀ κ, u.lookup κ
  leaf : u.b.leaf.getD 4 0 = 0
  base : u.b.p = ports
  program : u.sk.c = step
  stepPorts : u.sk.p = ports
  padding : u.sk.y.pad = 0
  hashes : u.sk.hs = []
  copies : u.sk.y.copies = 1
  joining : u.tree.j2.c = equalJoin
  joiningPorts : u.tree.j2.p = joinPorts
  joiningHashes : u.tree.j2.hs = []
  binary : u.tree.j2.y.copies = 1
  shared : u.tree.j4.y.copies = 1
  gs : u.sk.geo = u.P.g
  gj : u.tree.j2.geo = u.P.g
  gp : u.tree.j4.geo = u.P.g

/-- Populate the program-dependent fields of the four keys, retaining
the receiver's segment layouts, child query slots and opening log. The
counter words are Gate::Step.{kind_word,new_word,join_word,shared_word}.
The work statement occupies 41 + 4 + 4 words. -/
def install (raw : Setup A) (counterVars lineVars : Nat) : Setup A :=
  let j := fun k : CycleJoin.JoinKey =>
    { k with c := equalJoin, p := joinPorts, hs := [], y := {k.y with copies := 1, pad := 4} }
  { raw with
    b := {raw.b with c := step, p := ports, start := [], checkpoint := [], pos := 0, pad := 0, leaf := [counterVars,46,41,lineVars,0,49,1,7,14]}
    sk := {raw.sk with c := step, p := ports, hs := [], y := {raw.sk.y with copies := 1, pad := 0}}
    tree := ⟨j raw.tree.j2, j raw.tree.j4, rfl, rfl, rfl⟩ }

open KeyWeightCSound (Env Model decKey)

/-- One registered key, from its digest lookup and the three return
values of the compiled code. -/
theorem key_checked (u : Setup A) (κ : Kind) (sh : Dsig.Verifier.UnifiedDyn.Shape)
    (env : Env) (hk : u.P.key (u.ds κ.index) = some (sh, decKey env.w))
    (tap : (decKey env.w).taps = u.P.g.taps3)
    (ok : (Dsig.Sheetpan.KeyWeightC.small (Model env) &&
      decide ((Dsig.Sheetpan.KeyWeightC.draws (Model env)).toNat = u.P.g.nq) &&
      decide (Dsig.Sheetpan.KeyWeightC.refusal (Model env) (UInt64.ofNat u.P.g.lift) = 0)) = true) :
    u.lookup κ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨sh, env, hk, tap, ok.1.1, ok.1.2, ok.2⟩

/-- The receiver supplies four tapes. Validate the compiled refusal
checks against the same digest lookups used by the terminal verifier. -/
theorem installed (expanded : Bool) (raw : Setup A) (cv lv : Nat) (header : List UInt64)
    (hs : header.length = 102) (ctx : header.getD 92 0 = 32)
    (query : raw.P.g.nq = if expanded then 165 else 158) (lift : raw.P.g.lift = 16) (ladder : raw.P.g.taps = 183)
    (gs : raw.sk.geo = raw.P.g) (gj : raw.tree.j2.geo = raw.P.g) (gp : raw.tree.j4.geo = raw.P.g)
    (unique : [raw.ds 0, raw.ds 1, raw.ds 2, raw.ds 3].Nodup)
    (shape : Kind → Dsig.Verifier.UnifiedDyn.Shape) (env : Kind → Env)
    (key : ∀ κ, raw.P.key (raw.ds κ.index) = some (shape κ, decKey (env κ).w))
    (taps : ∀ κ, (decKey (env κ).w).taps = raw.P.g.taps3)
    (small : ∀ κ, Dsig.Sheetpan.KeyWeightC.small (Model (env κ)) = true)
    (draws : ∀ κ, (Dsig.Sheetpan.KeyWeightC.draws (Model (env κ))).toNat = if expanded then 165 else 158)
    (pass : ∀ κ, Dsig.Sheetpan.KeyWeightC.refusal (Model (env κ)) 16 = 0) :
    Installed (install raw cv lv) header expanded := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at unique
  obtain ⟨⟨bs,bj,bp⟩,⟨sj,sp⟩,jp,_⟩ := unique
  have found (κ : Kind) : (install raw cv lv).lookup κ := by
    apply key_checked _ κ (shape κ) (env κ) (key κ) (taps κ)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨small κ, (draws κ).trans query.symm⟩, ?_⟩
    change Dsig.Sheetpan.KeyWeightC.refusal (Model (env κ)) (UInt64.ofNat raw.P.g.lift) = 0
    rw [lift]
    exact pass κ
  exact ⟨hs, ctx, query, lift, ladder, ⟨bs,bj,bp,sj,sp,jp⟩, found, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, gs, gj, gp⟩

variable {u : Setup A} {header : List UInt64}

theorem Installed.geometry {expanded : Bool} (h : Installed u header expanded) : Geometry u.P.g := by
  obtain ⟨_, env, _, taps, small, draws, _⟩ := h.found .base
  have hd := (KeyWeightCSound.draws_eq (env := env) (KeyWeightCSound.small_sound small)).symm.trans draws
  refine ⟨by rw [h.lift]; decide, by rw [h.lift, h.ladders],
    by rw [h.lift, h.query]; cases expanded <;> decide, ?_⟩
  have lt (k : KeyWeight.Key) :
      k.taps.1 < k.draws ∧ k.taps.2.1 < k.draws ∧ k.taps.2.2 < k.draws := by
    simp only [KeyWeight.Key.taps, KeyWeight.Key.draws]
    split <;> split <;> omega
  have t := lt (KeyWeightCSound.decKey env.w)
  rw [taps, hd] at t
  exact t

theorem Installed.layout {expanded : Bool} (h : Installed u header expanded) : u.Layout (recording header) :=
  ⟨h.geometry, CycleRenewLeaf.short _ _ h.geometry, h.distinct, h.found, h.leaf,
   by rw [h.base]; decide, h.base.trans h.stepPorts.symm, h.copies,
   by rw [h.program]; rfl, by rw [h.stepPorts]; decide, by simp [h.hashes],
   by rw [h.joiningPorts, h.base]; decide, by rw [h.joiningPorts]; decide,
   by rw [h.joining]; rfl, by simp [h.joiningHashes], h.binary, h.shared, h.gs, h.gj, h.gp⟩

def expected (publicWords context : List Word) : Frame :=
  ⟨publicWords ++ zero4, context,
    stepDigest keccakP12 (leafDigest keccakP12 (publicWords ++ context)) context (publicWords ++ zero4)⟩

/-- The caller supplies its own spend words and binding. The input state
is recovered exactly, without cancelling or inverting a hash. -/
theorem renew (h : Installed u header) (ext : u.Extraction (recording header))
    {a : A} {kind : Kind} {count : Counter} {b t : LineFold.E}
    {pub ctx : List Word} (len : pub.length = 37)
    (ok : u.accepted (recording header) a (expected pub ctx) kind count b t)
    (good : ¬ u.bad) (clean : ¬ u.lineBad (recording header) b t) :
    kind = .step ∧ value count = 1 ∧ Consumed (pub ++ ctx) ctx (pub ++ zero4) ∧
    (∀ x y, ¬ Relation step ports (pub ++ zero4) x y) ∧
    ∃ w, CycleRenewLeaf.tape (CycleRenewLeaf.absorb header (pub ++ ctx) w) w CycleRenewLeaf.calls {} 0 0 ∧
      (w (CycleRenewLeaf.draw 110 0) &&& 1048575) = 0 ∧ CycleRenewLeaf.cleanSlots w ∧
      CycleRenewLeaf.slot w 608 = CycleRenewLeaf.pack
        (CycleRenewLeaf.reduce (CycleRenewLeaf.lane w) (CycleRenewLeaf.challenge w) 6 0) := by
  obtain ⟨s, start, run, _⟩ := u.first_step _ h.layout ext ok good clean
  unfold Setup.step at run
  rw [h.program, h.stepPorts, h.hashes, CycleLanes.Hashed.relation_nil] at run
  have got : Consumed s ctx (pub ++ zero4) := consume run
  have same := got.recover
  rw [← len, List.take_left] at same
  subst s
  exact ⟨ok.1, by rw [ok.2.1]; exact one_value, got, no_replay got,
    CycleRenewLeaf.verified header u.P.g h.geometry start⟩

set_option exponentiation.threshold 321 in
theorem renew_line_count (h : Installed u header) :
    failures A u.step u.join (leafDigest keccakP12) (stepDigest keccakP12) (joinDigest keccakP12)
      (u.keys (recording header)) u.play .step one 2 Dsig.BinField.BinExt320.elems * 2^320 ≤
      164 * (2^320)^2 :=
  u.line_count _ h.layout (CycleRenewLeaf.degree.le (by decide))

#assert_std_axioms key_checked installed Installed.geometry Installed.layout renew renew_line_count

end PanZk.Zkvm.CycleRenew

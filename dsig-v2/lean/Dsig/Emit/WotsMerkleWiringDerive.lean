import Dsig.Emit.WotsMerkleWiringStmt

/-! # The aggregate's wiring derivation as an executable function

`deriveWiring s` is the run-wise pass of the aggregate's wiring verifier written out byte by byte:
it resolves the `digest_copy` and `sponge_copy` pointers of the statement `s` (by sorting the
named byte keys against the active byte keys), refuses malformed runs, and derives one
`WiringPermInfo` per permutation (`deriveInfoRaw`: with previous-permutation sources in the chain
term, else with every source a lane copy), refusing every byte the sumcheck layout cannot express. `deriveWiring_accepted` proves that whatever it returns meets `WiringStmtAccepted`, so
`deriveWiring_sound` is `wiringStmt_sound` for the derivation's own output: a table satisfying
the derived equations has the extracted witness `stmtWitness` satisfying the descriptor.

The Rust pass (`Relation::for_each_perm` in `crates/dsig-agg/src/wiring/relation.rs`) is tied to
this function by a differential KAT (`crates/dsig-agg/tests/kat/wiring_derive.txt`): on every
statement there, Rust returns the same per-permutation equations or refuses exactly when this
function does. -/

namespace Dsig.Emit

open Dsig.Piop
open Dsig.Ir

set_option autoImplicit false

/-! ## Per permutation -/

/-- The sources of input byte `c` that are not the previous permutation's same byte. -/
def nonChainSrcs (allow : Bool) (s : WiringStmt) (p c : Nat) : List (Nat × Nat) :=
  (s.srcs p c).filter (fun q => !isChainSrc allow p c q)

/-- The parity of the previous-permutation sources of input byte `c`. -/
def chainParity (allow : Bool) (s : WiringStmt) (p c : Nat) : Bool :=
  ((s.srcs p c).filter (isChainSrc allow p c)).length % 2 == 1

/-- A byte from its eight bits. -/
def byteOfBits (f : Nat → Bool) : Nat :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) + (if f 3 then 8 else 0) +
  (if f 4 then 16 else 0) + (if f 5 then 32 else 0) + (if f 6 then 64 else 0) + (if f 7 then 128 else 0)

/-- Lane `l` copies `(q, sc / 8)` when its first byte has the one non-chain source `(q, sc)`. -/
def laneCopy (allow : Bool) (s : WiringStmt) (p l : Nat) : Option (Nat × Nat × Nat) :=
  match nonChainSrcs allow s p (8 * l) with
  | [(q, sc)] => some (l, q, sc / 8)
  | _ => none

/-- The derived equations of permutation `p` in one mode (meaningful when `deriveOkIn` holds). -/
def deriveInfoIn (allow : Bool) (s : WiringStmt) (p : Nat) : WiringPermInfo :=
  { perm := p
    chain := match (List.range 200).find? (s.anchored p) with
      | some c => chainParity allow s p c
      | none => false
    masks := fun l => byteOfBits (fun k => s.anchored p (8 * l + k))
    consts := fun c => if s.isConst p c then (s.byte true p c).bits else 0
    copies := (List.range 25).filterMap (laneCopy allow s p)
    expect := if (List.range 200).any (s.isRoot p) then some (fun c => (s.byte false p c).bits) else none
    expectLanes := ((List.range (digestBytes / 8)).filter (fun l => s.isRoot p (8 * l))).length }

/-- The checks of permutation `p` in one mode: no constant copy byte; on every anchored byte the
    chain parity is the permutation's and the other sources are one lane-aligned listed copy at
    most; copies are whole lanes; an expected digest is the first `expectLanes` whole lanes of
    the output, inside its first `digestBytes`. -/
def deriveOkIn (allow : Bool) (s : WiringStmt) (p : Nat) : Bool :=
  let info := deriveInfoIn allow s p
  (List.range 200).all (fun c => !(s.isConst p c && s.isCopy p c)) &&
  (List.range 200).all (fun c => !s.anchored p c ||
    (chainParity allow s p c == info.chain && copyOk info.copies c (nonChainSrcs allow s p c))) &&
  info.copies.all (fun e => decide (e.1 < 25) && (List.range 8).all (fun k =>
    s.anchored p (8 * e.1 + k) && nonChainSrcs allow s p (8 * e.1 + k) == [(e.2.1, 8 * e.2.2 + k)])) &&
  (List.range 200).all (fun c => !s.isRoot p c || decide (c < digestBytes)) &&
  (!(List.range 200).any (s.isRoot p) || (decide (8 * info.expectLanes ≤ digestBytes) &&
    (List.range digestBytes).all (fun c => s.isRoot p c == decide (c < 8 * info.expectLanes))))

/-- First with previous-permutation sources in the chain term; if that fails, with every source
    a lane copy (a permutation whose message starts with the previous call's digest). -/
def deriveOk (s : WiringStmt) (p : Nat) : Bool := deriveOkIn true s p || deriveOkIn false s p

def deriveInfoRaw (s : WiringStmt) (p : Nat) : WiringPermInfo :=
  if deriveOkIn true s p then deriveInfoIn true s p else deriveInfoIn false s p

/-! ## Pointer resolution -/

/-- Byte key `200 p + c`. -/
def byteKeys (s : WiringStmt) (f : Nat → Nat → Bool) : List Nat :=
  (List.range (200 * s.perms)).filter (fun k => f (k / 200) (k % 200))

/-- Insertion sort (structural, so the kernel evaluates it; linear on the nearly sorted key
    lists statements produce). -/
def insertKey (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertKey x ys

def sortKeys : List Nat → List Nat
  | [] => []
  | x :: xs => insertKey x (sortKeys xs)

/-- The `digest_copy` pointers: every copy byte names an in-range output byte, and the named keys
    are, as a multiset, exactly the copied-digest keys. -/
def digestCoverB (s : WiringStmt) : Bool :=
  let copies := byteKeys s s.isCopy
  copies.all (fun k => decide ((s.byte true (k / 200) (k % 200)).link < s.perms) &&
      decide ((s.byte true (k / 200) (k % 200)).linkByte < 200)) &&
    sortKeys (copies.map (fun k => 200 * (s.byte true (k / 200) (k % 200)).link +
        (s.byte true (k / 200) (k % 200)).linkByte)) ==
      sortKeys (byteKeys s s.isDigest)

/-- The `sponge_copy` pointers: every `next` byte names an in-range input byte, and the named keys
    are exactly the continuation keys. -/
def spongeCoverB (s : WiringStmt) : Bool :=
  let nexts := byteKeys s s.isNext
  nexts.all (fun k => decide ((s.byte false (k / 200) (k % 200)).link < s.perms)) &&
    sortKeys (nexts.map (fun k => 200 * (s.byte false (k / 200) (k % 200)).link + k % 200)) ==
      sortKeys (byteKeys s s.isSponge)

/-- Sorted, nonempty, within the state: the run shape the Rust pass requires. -/
def runsShapeOk (rs : List WiringRun) : Bool :=
  rs.all (fun r => decide (0 < r.len) && decide (r.start + r.len ≤ 200)) &&
    (rs.zip rs.tail).all (fun ab => decide (ab.1.start + ab.1.len ≤ ab.2.start))

/-- The derivation: `none` if the verifier refuses the statement, else the equations of every
    permutation. -/
def deriveWiring (s : WiringStmt) : Option (Nat → WiringPermInfo) :=
  if (List.range s.perms).all (fun p => runsShapeOk (s.kin p) && runsShapeOk (s.kout p)) &&
      digestCoverB s && spongeCoverB s && (List.range s.perms).all (deriveOk s)
  then some (deriveInfoRaw s) else none

/-! ## The derivation meets `PermInfoOf` -/

theorem testBit_byteOfBits (f : Nat → Bool) (j : Nat) (hj : j < 8) : (byteOfBits f).testBit j = f j := by
  unfold byteOfBits
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> cases f 6 <;>
    cases f 7 <;> decide

theorem deriveInfoIn_spec (allow : Bool) (s : WiringStmt) (p : Nat) (h : deriveOkIn allow s p = true) :
    PermInfoOfIn allow s p (deriveInfoIn allow s p) := by
  unfold deriveOkIn at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨hKC, hEq⟩, hCopies⟩, hRoot⟩, hExp⟩ := h
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc ⟨hK, hC⟩
    have := hKC c hc
    rw [hK, hC] at this
    exact absurd this (by decide)
  · intro c _
    show (byteOfBits (fun k => s.anchored p (8 * (c / 8) + k))).testBit (c % 8) = _
    rw [testBit_byteOfBits _ _ (by omega), show 8 * (c / 8) + c % 8 = c by omega]
  · intro c _ _ j _
    show (if s.isConst p c then (s.byte true p c).bits else 0).testBit j = _
    cases s.isConst p c <;> simp
  · intro c hc ha
    rcases hEq c hc with h | h
    · rw [h] at ha; exact absurd ha (by decide)
    · exact h.1.symm
  · intro hn
    show (match (List.range 200).find? (s.anchored p) with
      | some c => chainParity allow s p c | none => false) = false
    rw [List.find?_eq_none.mpr (fun c hc => by rw [hn c (List.mem_range.mp hc)]; decide)]
  · intro c hc ha
    rcases hEq c hc with h | h
    · rw [h] at ha; exact absurd ha (by decide)
    · exact h.2
  · show ((List.range 25).filterMap (laneCopy allow s p)).Pairwise (fun a b => a.1 ≠ b.1)
    rw [List.pairwise_filterMap]
    have hl : ∀ l e, laneCopy allow s p l = some e → e.1 = l := by
      intro l e he
      unfold laneCopy at he
      split at he
      · cases he; rfl
      · cases he
    refine (List.nodup_range).imp ?_
    intro a b hab e he e' he'
    rw [hl a e he, hl b e' he']; exact hab
  · intro e he
    have := hCopies e he
    refine ⟨this.1, fun k hk => ?_⟩
    have h2 := this.2 k hk
    exact ⟨h2.1, h2.2⟩
  · intro c hc hR
    rcases hRoot c hc with h | h
    · rw [h] at hR; exact absurd hR (by decide)
    · exact h
  · show (match (if (List.range 200).any (s.isRoot p) then some (fun c => (s.byte false p c).bits) else none) with
      | none => ∀ c, c < 200 → s.isRoot p c = false
      | some e => 8 * (deriveInfoIn allow s p).expectLanes ≤ digestBytes ∧
          (∀ c, c < digestBytes → s.isRoot p c = decide (c < 8 * (deriveInfoIn allow s p).expectLanes)) ∧
          ∀ c, c < 8 * (deriveInfoIn allow s p).expectLanes → ∀ j, j < 8 →
            (e c).testBit j = (s.byte false p c).bits.testBit j)
    cases hany : (List.range 200).any (s.isRoot p)
    · simp only [Bool.false_eq_true, ite_false]
      intro c hc
      have := List.any_eq_false.mp hany c (List.mem_range.mpr hc)
      simpa using this
    · simp only [ite_true]
      rcases hExp with h | h
      · rw [hany] at h; exact absurd h (by decide)
      · exact ⟨h.1, h.2, fun _ _ _ _ => trivial⟩

theorem deriveInfo_spec (s : WiringStmt) (p : Nat) (h : deriveOk s p = true) :
    PermInfoOf s p (deriveInfoRaw s p) := by
  unfold deriveOk at h
  unfold deriveInfoRaw
  cases h1 : deriveOkIn true s p
  · rw [h1, Bool.false_or] at h
    exact ⟨false, by simp only [Bool.false_eq_true, ite_false]; exact deriveInfoIn_spec false s p h⟩
  · exact ⟨true, by simp only [ite_true]; exact deriveInfoIn_spec true s p h1⟩

/-! ## The pointer checks meet the covers -/

theorem mem_byteKeys {s : WiringStmt} {f : Nat → Nat → Bool} {k : Nat} :
    k ∈ byteKeys s f ↔ k < 200 * s.perms ∧ f (k / 200) (k % 200) = true := by
  unfold byteKeys; rw [List.mem_filter, List.mem_range]

theorem key_mem_byteKeys {s : WiringStmt} {f : Nat → Nat → Bool} {p c : Nat} (hp : p < s.perms)
    (hc : c < 200) (h : f p c = true) : 200 * p + c ∈ byteKeys s f := by
  rw [mem_byteKeys]
  refine ⟨by omega, ?_⟩
  rw [show (200 * p + c) / 200 = p by omega, show (200 * p + c) % 200 = c by omega]; exact h

theorem byteKeys_nodup (s : WiringStmt) (f : Nat → Nat → Bool) : (byteKeys s f).Nodup :=
  List.filter_sublist.nodup List.nodup_range

theorem inj_of_nodup_map {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    intro x hx y hy hxy
    rcases List.mem_cons.mp hx with hxa | hx' <;> rcases List.mem_cons.mp hy with hya | hy'
    · rw [hxa, hya]
    · subst hxa; exact absurd (by rw [hxy]; exact List.mem_map_of_mem hy') h.1
    · subst hya; exact absurd (by rw [← hxy]; exact List.mem_map_of_mem hx') h.1
    · exact inj_of_nodup_map f l h.2 x hx' y hy' hxy

theorem insertKey_perm (x : Nat) : ∀ l : List Nat, (insertKey x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertKey
    split
    · exact List.Perm.refl _
    · exact ((insertKey_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem sortKeys_perm : ∀ l : List Nat, (sortKeys l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertKey_perm x _).trans ((sortKeys_perm xs).cons x)

theorem perm_of_sortKeys_eq {a b : List Nat} (h : (sortKeys a == sortKeys b) = true) : a.Perm b :=
  (sortKeys_perm a).symm.trans ((beq_iff_eq.mp h) ▸ sortKeys_perm b)

theorem digestCoverB_spec (s : WiringStmt) (h : digestCoverB s = true) : DigestCover s := by
  unfold digestCoverB at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hR, hS⟩ := h
  have hP := perm_of_sortKeys_eq hS
  let nm : Nat → Nat := fun k => 200 * (s.byte true (k / 200) (k % 200)).link +
    (s.byte true (k / 200) (k % 200)).linkByte
  have hND : ((byteKeys s s.isCopy).map nm).Nodup := hP.nodup_iff.mpr (byteKeys_nodup _ _)
  have dk : ∀ p c, (200 * p + c) / 200 = p ∧ (200 * p + c) % 200 = c ∨ ¬ c < 200 := by
    intro p c; by_cases hc : c < 200
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr hc
  have dec : ∀ p c, c < 200 → (200 * p + c) / 200 = p ∧ (200 * p + c) % 200 = c := by
    intro p c hc; exact ⟨by omega, by omega⟩
  have range : ∀ p, p < s.perms → ∀ c, c < 200 → s.isCopy p c = true →
      (s.byte true p c).link < s.perms ∧ (s.byte true p c).linkByte < 200 := by
    intro p hp c hc hC
    have := hR _ (key_mem_byteKeys hp hc hC)
    rw [(dec p c hc).1, (dec p c hc).2] at this
    exact this
  refine ⟨range, ?_, ?_, ?_⟩
  · intro p hp c hc hC
    have hm : nm (200 * p + c) ∈ byteKeys s s.isDigest :=
      hP.mem_iff.mp (List.mem_map_of_mem (key_mem_byteKeys hp hc hC))
    obtain ⟨_, hb⟩ := range p hp c hc hC
    rw [mem_byteKeys] at hm
    have e := dec p c hc
    dsimp only [nm] at hm
    rw [e.1, e.2, (dec _ _ hb).1, (dec _ _ hb).2] at hm
    exact hm.2
  · intro p₀ hp₀ c₀ hc₀ p₁ hp₁ c₁ hc₁ a₀ a₁ hl hb
    have := inj_of_nodup_map nm _ hND _ (key_mem_byteKeys hp₀ hc₀ a₀) _ (key_mem_byteKeys hp₁ hc₁ a₁) (by
      simp only [nm, (dec p₀ c₀ hc₀).1, (dec p₀ c₀ hc₀).2, (dec p₁ c₁ hc₁).1, (dec p₁ c₁ hc₁).2, hl, hb])
    exact ⟨by omega, by omega⟩
  · intro q hq d hd hD
    have hm := hP.mem_iff.mpr (key_mem_byteKeys hq hd hD)
    obtain ⟨k, hk, hkn⟩ := List.mem_map.mp hm
    obtain ⟨hk1, hk2⟩ := mem_byteKeys.mp hk
    have hkp : k / 200 < s.perms := by omega
    have hkc : k % 200 < 200 := by omega
    obtain ⟨_, hb⟩ := range _ hkp _ hkc hk2
    exact ⟨k / 200, hkp, k % 200, hkc, hk2, by omega, by omega⟩

theorem spongeCoverB_spec (s : WiringStmt) (h : spongeCoverB s = true) : SpongeCover s := by
  unfold spongeCoverB at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hR, hS⟩ := h
  have hP := perm_of_sortKeys_eq hS
  let nm : Nat → Nat := fun k => 200 * (s.byte false (k / 200) (k % 200)).link + k % 200
  have hND : ((byteKeys s s.isNext).map nm).Nodup := hP.nodup_iff.mpr (byteKeys_nodup _ _)
  have dec : ∀ p c, c < 200 → (200 * p + c) / 200 = p ∧ (200 * p + c) % 200 = c := by
    intro p c hc; exact ⟨by omega, by omega⟩
  have range : ∀ p, p < s.perms → ∀ c, c < 200 → s.isNext p c = true →
      (s.byte false p c).link < s.perms := by
    intro p hp c hc hN
    have := hR _ (key_mem_byteKeys hp hc hN)
    rw [(dec p c hc).1, (dec p c hc).2] at this
    exact this
  refine ⟨range, ?_, ?_, ?_⟩
  · intro p hp c hc hN
    have hm : nm (200 * p + c) ∈ byteKeys s s.isSponge :=
      hP.mem_iff.mp (List.mem_map_of_mem (key_mem_byteKeys hp hc hN))
    rw [mem_byteKeys] at hm
    dsimp only [nm] at hm
    rw [(dec p c hc).1, (dec p c hc).2, (dec _ _ hc).1, (dec _ _ hc).2] at hm
    exact hm.2
  · intro p₀ hp₀ p₁ hp₁ c hc a₀ a₁ hl
    have := inj_of_nodup_map nm _ hND _ (key_mem_byteKeys hp₀ hc a₀) _ (key_mem_byteKeys hp₁ hc a₁) (by
      simp only [nm, (dec p₀ c hc).1, (dec p₀ c hc).2, (dec p₁ c hc).1, (dec p₁ c hc).2, hl])
    omega
  · intro p hp c hc hS'
    have hm := hP.mem_iff.mpr (key_mem_byteKeys hp hc hS')
    obtain ⟨k, hk, hkn⟩ := List.mem_map.mp hm
    obtain ⟨hk1, hk2⟩ := mem_byteKeys.mp hk
    have hkp : k / 200 < s.perms := by omega
    have hkc : k % 200 = c := by omega
    have hl : (s.byte false (k / 200) (k % 200)).link = p := by omega
    refine ⟨k / 200, hkp, ?_⟩
    simp only [spongeNames, Bool.and_eq_true, beq_iff_eq]
    rw [← hkc]; exact ⟨hk2, hl⟩

/-! ## The derivation is accepted, hence sound -/

/-- **What the derivation returns, the verifier's model accepts.** -/
theorem deriveWiring_accepted (s : WiringStmt) (infos : Nat → WiringPermInfo)
    (h : deriveWiring s = some infos) : WiringStmtAccepted s infos := by
  unfold deriveWiring at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨⟨_, hD⟩, hS⟩, hOk⟩ := hc
    exact ⟨digestCoverB_spec s hD, spongeCoverB_spec s hS, fun p hp => deriveInfo_spec s p (hOk p hp)⟩
  · cases h

/-- **Soundness of the derivation.** If the derivation accepts `s` and the boundary table
    satisfies the equations it derives, the extracted witness `stmtWitness s tin tout` has that
    table, satisfies the descriptor, and has exact digest copies, exact chaining, and the
    statement's constants and roots. -/
theorem deriveWiring_sound (s : WiringStmt) (logRows : Nat) (hRows : 2048 * s.perms ≤ 1 <<< logRows)
    (hp : s.perms < p61) (infos : Nat → WiringPermInfo) (tin tout : Nat → Nat → Bool)
    (h : deriveWiring s = some infos) (hH : ∀ p, p < s.perms → PermInfoHolds tin tout (infos p)) :
    (∀ r, stmtWitness s tin tout "kin" "bit" r = bitOf (tableRow tin r)) ∧
    (∀ r, stmtWitness s tin tout "kout" "bit" r = bitOf (tableRow tout r)) ∧
    Sat (compileWotsMerkleWiringDescriptor logRows) (stmtPub s) (stmtWitness s tin tout) ∧
    DigestCopiesCorrect logRows (stmtPub s) (stmtWitness s tin tout) ∧
    SpongeCopiesCorrect logRows (stmtPub s) (stmtWitness s tin tout) ∧
    BoundaryBitsCorrect logRows (stmtPub s) (stmtWitness s tin tout) :=
  wiringStmt_sound s logRows hRows hp infos tin tout (deriveWiring_accepted s infos h) hH

/-! ## The derivation on the model's examples -/

/-- The derivation accepts the digest-copy and continuation examples of `WotsMerkleWiringStmt`. -/
theorem deriveWiring_accepts_examples :
    (deriveWiring oneCopyStmt).isSome = true ∧ (deriveWiring chainStmt).isSome = true := by
  constructor <;> decide +kernel

/-- The derivation refuses two input lanes naming one digest lane: the statement of
    `falsifier_wiring_stmt_needs_one_to_one_pointers`, which no witness satisfies. -/
theorem deriveWiring_refuses_duplicate_pointers : deriveWiring dupCopyStmt = none := by
  unfold deriveWiring
  rw [if_neg (by decide +kernel)]

end Dsig.Emit

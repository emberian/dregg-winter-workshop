-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanClosedWorld
import SolanaLift.Vault.Inline
import SolanaLift.Vault.Records

/-!
# The roots of a settlement in the seven-instruction vault

Read the two checks numbered 311 from the unchanged accounts. Then run the
remaining statements on symbols, including the optional rotation and outbox
creation. The receipt, vault, payer and outbox may be repeated accounts.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false
set_option maxRecDepth 6000

/-- Four little-endian words in an account, at a byte offset in its data. -/
def rootWords (g : GuestMem) (a o : Nat) : List UInt64 :=
  (List.range 4).map fun j => (wd g (a + (aData + o + 8 * j))).getD 0

structure SettledRoots (g m : GuestMem) (A : Nat → Nat) : Prop where
  matched : rootWords g (A 2) 168 = rootWords g (A 1) v3StateRoot
  advanced : rootWords g (A 2) 200 ≠ rootWords g (A 2) 168
  stored : rootWords m (A 1) v3StateRoot = rootWords g (A 2) 200
  tag : wd m tagAt = wd g tagAt
  vaultLen : (Acc.mk g (A 1)).len = vaultV3Len
  receiptLen : receiptMinLen ≤ (Acc.mk g (A 2)).len
  vaultLenAfter : (Acc.mk m (A 1)).len = vaultV3Len
  status : wd g (A 2 + aData) = some 2
  owner : (wd g lenAt).getD 0 < UInt64.ofNat vkPathLen → ∀ j, j < 4 → wd g (A 2 + (aOwner + 8*j)) = wd g (A 1 + (aData + v3Decider + 8*j))
  scope : ∀ j, j < 4 → wd g (A 2 + (aData + 136 + 8*j)) = wd g (A 1 + (aKey + 8*j))
  readable : ∀ j, j < 4 → ∃ pre post,
    wd g (A 2 + (aData + 168 + 8*j)) = some pre ∧ wd g (A 2 + (aData + 200 + 8*j)) = some post

theorem SettledRoots.no_replay {g m : GuestMem} {A : Nat → Nat} (h : SettledRoots g m A) :
    rootWords g (A 2) 168 ≠ rootWords m (A 1) v3StateRoot ∧
    rootWords g (A 1) v3StateRoot ≠ rootWords m (A 1) v3StateRoot := by
  rw [h.stored]
  exact CleanClosedWorld.no_immediate_receipt_replay h.matched h.advanced

namespace RootProof

def checks := Stm.all (settle.list.take 32)
def writes := Stm.all (settle.list.drop 32)

/-- Forget which side of an if was taken. The symbolic pass follows
`unless` itself and handles the shared `createF` as a System call. -/
def paths : Stm → List (List Stm)
  | .seq a b => (paths a).flatMap fun u => (paths b).map (u ++ ·)
  | .ite _ a b => paths a ++ paths b
  | s => [[s]]

def accountsUsed := [0, 1, 2, 3]

def emptyReceipt (who : Nat → Nat) : Fact :=
  ⟨.eq, .old .b8 (who 2 + 1) aLen, .lit 0, true⟩

/-- Only the successful creation of the receipt itself could overwrite it.
The creation checks that the account was empty. -/
def result (who : Nat → Nat) (s : Sym) : Bool :=
  decide ([emptyReceipt who] ∈ s.facts) ||
    (decide (Sym.look .b8 0 (tagAt - heap) s.cells = some (.old .b8 0 (tagAt - heap))) &&
    decide (Sym.look .b8 (who 1 + 1) aLen s.cells = some (.old .b8 (who 1 + 1) aLen)) &&
    (List.range 4).all fun j => decide (Sym.look .b8 (who 1 + 1) (aData + v3StateRoot + 8*j) s.cells =
      some (.old .b8 (who 2 + 1) (aData + 200 + 8*j))))

def allPaths (who : Nat → Nat) : Bool :=
  decide (who 1 = who 2) || (paths writes).all fun ss =>
    match sweep (regionsOf accountsUsed who) [] 200 ⟨⟨begins accountsUsed who, [], ss⟩, []⟩ with
    | some outs => outs.all fun o => result who o.at_.sym
    | none => false

theorem checks_quiet : checks.quiet = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem all_shapes : (shapes accountsUsed.length).all
    (fun w => allPaths (whoAt accountsUsed w)) = true := by decide +kernel

section
variable {S : Runtime} {g0 g u m : GuestMem} {A L : Nat → Nat} {n d D l : Nat}

theorem splitAtChecks (r : settle.eval S statements (n + 1) d g = .ok m) :
    ∃ u, checks.eval S statements (n + 1) d g = .ok u ∧
      writes.eval S statements (n + 1) d u = .ok m := by
  have cut : ∀ (xs ys : List Stm) {g m : GuestMem},
      (Stm.all (xs ++ ys)).eval S statements (n + 1) d g = .ok m →
      ∃ u, (Stm.all xs).eval S statements (n + 1) d g = .ok u ∧
        (Stm.all ys).eval S statements (n + 1) d u = .ok m := by
    intro xs
    induction xs with
    | nil => intro ys g m h; exact ⟨g, rfl, h⟩
    | cons x xs ih =>
      intro ys g m h
      cases ys with
      | nil => rw [List.append_nil] at h; exact ⟨m, h, rfl⟩
      | cons y ys =>
        obtain ⟨p, hx, hr⟩ := all_cut (a := x) (l := xs ++ y :: ys) (by simp) h
        cases xs with
        | nil => exact ⟨_, hx, hr⟩
        | cons z zs =>
          obtain ⟨u, hu, hm⟩ := ih _ hr
          refine ⟨u, ?_, hm⟩
          show (x.eval S statements (n + 1) d g).bind _ = _
          rw [hx]
          exact hu
  apply cut (settle.list.take 32) (settle.list.drop 32)
  rw [List.take_append_drop]
  exact r

/-- Every successful execution of the suffix takes one of these paths. -/
theorem path_taken {s : Stm} (h : s.eval S Vault.statements (n + 1) d g = .ok m) :
    ∃ ss ∈ paths s, Runs S Vault.statements ss g m := by
  induction s generalizing g m with
  | seq a b ha hb =>
    obtain ⟨p, r1, r2⟩ := Res.bind_ok (show (a.eval S Vault.statements (n + 1) d g).bind
      (fun p => b.eval S Vault.statements (n + 1) d p) = _ from h)
    obtain ⟨l, hl, rl⟩ := ha r1
    obtain ⟨r, hr, rr⟩ := hb r2
    exact ⟨l ++ r, List.mem_flatMap.2 ⟨l, hl, List.mem_map.2 ⟨r, hr, rfl⟩⟩, rl.join rr⟩
  | ite t a b ha hb =>
    change (match t.val g with
      | none => Res.no
      | some true => a.eval S Vault.statements (n + 1) d g
      | some false => b.eval S Vault.statements (n + 1) d g) = _ at h
    split at h
    · cases h
    · obtain ⟨l, hl, r⟩ := ha h; exact ⟨l, List.mem_append_left _ hl, r⟩
    · obtain ⟨l, hl, r⟩ := hb h; exact ⟨l, List.mem_append_right _ hl, r⟩
  | _ => exact ⟨_, List.mem_singleton_self _, Runs.one h⟩

theorem write_path (h : writes.eval S statements (n + 1) d g = .ok m) :
    ∃ ss ∈ paths writes, Runs S Vault.statements ss g m := by
  have sh : Shares (fun f => f == fCreate) statements Vault.statements := by
    intro f hf b hb
    have h : f = fCreate := beq_iff_eq.mp hf
    subst f
    have e : b = createF := Option.some.inj (hb.symm.trans rfl)
    subst b
    exact ⟨rfl, by decide +kernel⟩
  exact path_taken (inl_ok sh (n + 1) 0 writes
    (show writes.inl (fun f => f == fCreate) statements 0 = some writes by decide +kernel)
    (Nat.le_refl d) h)

theorem receipt_differs (F : Flat g) (T : Tidy S) (w : Walked g 7 A L D l)
    (h : checks.eval S statements (n + 1) d g = .ok u) :
    rootWords g (A 2) 200 ≠ rootWords g (A 2) 168 := by
  have mem : differ 311 32 (acct 2) (acct 2) (aData + 200) (aData + 168) ∈ checks.atoms := by
    decide +kernel
  obtain ⟨m, m', fm, _, e⟩ := atoms_held T checks_quiet F h mem
  obtain ⟨t, ht, tv⟩ := need_held e
  obtain ⟨⟨width, o⟩, hp, rfl⟩ := List.mem_map.1 ht
  obtain ⟨j, hj, he⟩ : ∃ j, j < 4 ∧ (width, o) = (MemWidth.b8, 8 * j) := by
    rw [show pieces 32 = (List.range 4).map (fun j => (MemWidth.b8, 8 * j)) from rfl] at hp
    obtain ⟨j, hj, he⟩ := List.mem_map.1 hp
    exact ⟨j, List.mem_range.1 hj, he.symm⟩
  cases he
  obtain ⟨x, y, hx, hy, hne⟩ := ne_held tv
  have p := w.acct_points (i := 2) (by decide)
  have read : ∀ o, o < 32768 → (E.ld .b8 (acct 2) o).val m = wd g (A 2 + o) := by
    intro o ho
    rw [acct, OrderFill.sees_val fm F (p.sees_ld .b8 ho), p.ld, ofNat_off _ ho]
    rfl
  have ad : aData = 88 := rfl
  rw [read _ (by omega)] at hx hy
  intro eqn
  have neq := congrArg (fun xs : List UInt64 => xs[j]?) eqn
  simp only [rootWords, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    hx, hy, Option.getD_some, Option.some.injEq] at neq
  exact hne neq

theorem lengths (T : Tidy S) (F : Flat g) (w : Walked g 7 A L D l)
    (h : checks.eval S statements (n + 1) d g = .ok u) :
    (Acc.mk g (A 1)).len = vaultV3Len ∧
    receiptMinLen ≤ (Acc.mk g (A 2)).len := by
  have v := w.acct_points (i := 1) (by decide)
  have p := w.acct_points (i := 2) (by decide)
  have vl := OrderFill.must_given T checks_quiet F h
    (r := 11) (t := eq (w8 (acct 1) aLen) (lit vaultV3Len))
    (v.sees_ld .b8 (by decide)) trivial (by decide +kernel)
  have rl := OrderFill.must_given T checks_quiet F h
    (r := 306) (t := .mk .ge (w8 (acct 2) aLen) (lit receiptMinLen))
    (p.sees_ld .b8 (by decide)) trivial (by decide +kernel)
  obtain ⟨x, hv, hx⟩ := eq_held vl
  obtain ⟨y, z, hr, hz, ge⟩ := Test.held rl
  cases hx
  cases hz
  change (w8 (acct 2) aLen).val g = some y at hr
  change evalJcc64 .ge y (.ofNat receiptMinLen) = true at ge
  rw [w8, acct, v.ld, ofNat_off _ (by decide)] at hv
  rw [w8, acct, p.ld, ofNat_off _ (by decide)] at hr
  simp only [evalJcc64, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at ge
  simp only [Acc.len, Acc.hw, wd, hv, hr, Option.getD_some]
  exact ⟨rfl, ge⟩

/-- Checks 310 and 311 compare the vault address and state root. -/
theorem linked_words (T : Tidy S) (F : Flat g) (w : Walked g 7 A L D l)
    (h : checks.eval S statements (n + 1) d g = .ok u)
    {r a b : Nat} (ha : a < 32000) (hb : b < 32000)
    (mem : same r 32 (acct 2) (acct 1) a b ∈ checks.atoms) :
    ∀ j, j < 4 → ∃ x, wd g (A 2 + (a + 8 * j)) = some x ∧
                       wd g (A 1 + (b + 8 * j)) = some x := by
  intro j hj
  obtain ⟨x, h1, h2⟩ := OrderFill.same_given T checks_quiet F h
    (w.acct_points (i := 2) (by decide)) (w.acct_points (i := 1) (by decide))
    ha hb mem j hj
  rw [OrderFill.at8, ofNat_off _ (by omega)] at h1 h2
  exact ⟨x, h1, h2⟩

theorem checked (T : Tidy S) (F : Flat g) (w : Walked g 7 A L D l)
    (h : checks.eval S statements (n + 1) d g = .ok u) :
    wd g (A 2 + aData) = some 2 ∧
    ∀ j, j < 4 → ∃ x, wd g (A 2 + (aData + 200 + 8 * j)) = some x := by
  have p := w.acct_points (i := 2) (by decide)
  have r := OrderFill.must_given T checks_quiet F h
    (r := 307) (t := eq (w8 (acct 2) aData) 2)
    (p.sees_ld .b8 (by decide)) trivial (by decide +kernel)
  have pad := OrderFill.must_given T checks_quiet F h
    (r := 308) (t := eq (w8 (acct 2) (aData + 392)) 0)
    (p.sees_ld .b8 (by decide)) trivial (by decide +kernel)
  obtain ⟨x, hx, h2⟩ := eq_held r
  obtain ⟨z, hz, _⟩ := eq_held pad
  cases h2
  rw [w8, acct, p.ld, ofNat_off _ (by decide)] at hx hz
  refine ⟨hx, fun j hj => ?_⟩
  have := w.walk.top 2 (by decide)
  have := w.high
  have := w.walk.low 2 (by decide)
  have ad : aData = 88 := rfl
  exact load_below F (q := A 2 + (aData + 392)) hz (by omega)
    (by simp only [size]; omega) (.inl (by omega))

/-- The quiet part also avoids the opcode word. -/
theorem kept (T : Tidy S) (F : Flat g) (w : Walked g 7 A L D l)
    (h : checks.eval S statements (n + 1) d g = .ok u) :
    Began u u 7 A L D l ∧ wd u tagAt = wd g tagAt ∧
    ∀ i, i < 7 → ∀ o, o < 32768 → wd u (A i + o) = wd g (A i + o) := by
  have props : ∃ W, checks.foot = some W ∧
      (∀ x ∈ W, heap + 288 ≤ x.1 ∧ x.1 + x.2 ≤ input) ∧ Off W tagAt 8 := by
    exact ⟨(checks.foot.getD []), by decide +kernel⟩
  obtain ⟨W, fp, good, ot⟩ := props
  have K := foot_keeps T _ _ _ _ fp _ _ F h
  refine ⟨⟨K.flat, w.keeps F K good, .refl K.flat⟩, K.wd F (by decide) ot, ?_⟩
  intro i hi o ho
  have := w.walk.top i hi
  have := w.high
  have := w.walk.low i hi
  exact K.wd F (by omega) fun x hx => .inr (by have := good x hx; omega)

theorem region_eq {who : Nat → Nat} {ε : Env}
    (q : SameOf accountsUsed A who) (eb : ε.base = baseOf A D l)
    {i : Nat} (hi : i ∈ accountsUsed) :
    ε.base (who i + 1) = A i ∧ who i + 1 ∈ regionsOf accountsUsed who ∧ who i < 32 := by
  obtain ⟨hw, hw', he⟩ := q.first i hi
  have h : who i < 32 := by
    simp [accountsUsed] at hw
    omega
  exact ⟨by rw [eb, base_acct h, ← he],
    mem_regionsOf.2 (.inr (.inr (.inr ⟨_, hw, hw', rfl⟩))), h⟩

theorem result_ok {who : Nat → Nat} {ε : Env} {s : Sym}
    (q : SameOf accountsUsed A who) (eb : ε.base = baseOf A D l)
    (e0 : ε.g0 = u) (H : Holds ε (regionsOf accountsUsed who) s m)
    (nz : (wd u (A 2 + aLen)).getD 0 ≠ 0)
    (vl : wd u (A 1 + aLen) = some (.ofNat vaultV3Len))
    (read : ∀ j, j < 4 → ∃ x, wd u (A 1 + (aData + v3StateRoot + 8 * j)) = some x)
    (ok : result who s = true) :
    wd m (A 1 + aLen) = some (.ofNat vaultV3Len) ∧
    wd m tagAt = wd u tagAt ∧ rootWords m (A 1) v3StateRoot = rootWords u (A 2) 200 := by
  obtain ⟨bv, hv, lv⟩ := region_eq q eb (i := 1) (by decide)
  obtain ⟨br, _, _⟩ := region_eq q eb (i := 2) (by decide)
  simp only [result, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with empty | ⟨⟨tag, len⟩, words⟩
  · have f := H.fact empty
    simp only [emptyReceipt, Fact.holds, evalJcc64, beq_iff_eq, V.val, Env.at_, br, e0] at f
    exact absurd f nz
  refine ⟨?_, ?_, ?_⟩
  · have ho : aLen + size .b8 ≤ room (who 1 + 1) := by
      unfold room
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      decide
    have len' := H.field hv ho len (y := .ofNat vaultV3Len) (by rw [Env.at_, bv, e0]; exact vl)
    simp only [V.val, Env.at_, bv, e0] at len'
    unfold wd at vl
    rw [vl, Option.getD_some] at len'
    exact len'
  · cases t : wd u tagAt with
    | some x => exact tag_kept H List.mem_cons_self tag (by rw [e0]; exact t)
    | none =>
      apply load_none H.flat
      intro r
      unfold Readable at r
      rw [H.frame.rd, e0] at r
      have := load_word (w := .b8) (e0 ▸ H.flat0) r
      unfold wd at t
      rw [t] at this
      cases this
  · apply List.map_congr_left
    intro j hj
    have seen := of_decide_eq_true (List.all_eq_true.mp words j hj)
    obtain ⟨x, hx⟩ := read j (List.mem_range.1 hj)
    have ho : aData + v3StateRoot + 8 * j + size .b8 ≤ room (who 1 + 1) := by
      unfold room
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have := List.mem_range.1 hj
      simp only [v3StateRoot, growth, size]
      omega
    have write := H.field hv ho seen (y := x) (by rw [Env.at_, bv, e0]; exact hx)
    simp only [V.val, Env.at_, bv, br, e0] at write
    unfold wd
    rw [write, Option.getD_some]

theorem after_writes (T : Tidy' S) (Y : SystemDoes S) (B : Began u u 7 A L D l)
    (ne : A 1 ≠ A 2) (nz : (wd u (A 2 + aLen)).getD 0 ≠ 0)
    (vl : wd u (A 1 + aLen) = some (.ofNat vaultV3Len))
    (read : ∀ j, j < 4 → ∃ x, wd u (A 1 + (aData + v3StateRoot + 8 * j)) = some x)
    (r : writes.eval S statements (n + 1) d u = .ok m) :
    wd m (A 1 + aLen) = some (.ofNat vaultV3Len) ∧
    wd m tagAt = wd u tagAt ∧ rootWords m (A 1) v3StateRoot = rootWords u (A 2) 200 := by
  obtain ⟨w, hw, q⟩ := shapedOf A (K := accountsUsed) (by decide)
  obtain ⟨ss, hs, rs⟩ := write_path r
  have all := List.all_eq_true.mp all_shapes w hw
  rw [allPaths, Bool.or_eq_true, decide_eq_true_eq] at all
  rcases all with eqn | all
  · have a := (q.first 1 (by decide)).2.2
    rw [eqn] at a
    exact absurd (a.trans (q.first 2 (by decide)).2.2.symm) ne
  have ev := List.all_eq_true.mp all ss hs
  split at ev
  · rename_i outs h
    have lt : ∀ i ∈ accountsUsed, i < 7 := by decide
    obtain ⟨o, ho, ε, eb, _, e0, H, _, _⟩ := sweepOf_ran T Y B lt q h rs
    exact result_ok q eb e0 H nz vl read (List.all_eq_true.mp ev o ho)
  · cases ev

end
end RootProof

open RootProof in
/-- The only runtime hypotheses are the standard bounds on syscall writes
and the System program contracts. Both root comparisons concern the inputs,
and all four words of the post-root are in the final vault. -/
theorem settled_roots {S : Runtime} {g0 g m : GuestMem} {A L : Nat → Nat} {n d c D l : Nat}
    (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l)
    (r : settle.eval S statements (n + 1) d g = .ok m) :
    c = 7 ∧ SettledRoots g m A := by
  obtain ⟨u, h, r⟩ := splitAtChecks r
  have count := counted (r := 300) (N := 7) T.tidy checks_quiet B h (by decide) (by decide +kernel)
  subst c
  have eqs := linked_words T.tidy B.flat B.walked h (r := 311) (a := aData + 168) (b := aData + v3StateRoot)
    (by decide) (by decide) (by decide +kernel)
  have scope := linked_words T.tidy B.flat B.walked h (r := 310) (a := aData + 136) (b := aKey)
    (by decide) (by decide) (by decide +kernel)
  obtain ⟨status, readable⟩ := checked T.tidy B.flat B.walked h
  obtain ⟨vl, rl⟩ := lengths T.tidy B.flat B.walked h
  have ne : A 1 ≠ A 2 := by
    intro alias
    rw [alias] at vl
    rw [vl] at rl
    exact absurd rl (by decide)
  have nz : (wd g (A 2 + aLen)).getD 0 ≠ 0 := by
    intro z
    change receiptMinLen ≤ ((wd g (A 2 + aLen)).getD 0).toNat at rl
    rw [z] at rl
    revert rl
    decide
  obtain ⟨Bu, tg, k⟩ := kept T.tidy B.flat B.walked h
  rw [← k 2 (by decide) aLen (by decide)] at nz
  have read : ∀ j, j < 4 → ∃ x, wd u (A 1 + (aData + v3StateRoot + 8 * j)) = some x := by
    intro j hj
    obtain ⟨x, _, hx⟩ := eqs j hj
    rw [k 1 (by decide) _ (by simp only [aData, v3StateRoot]; omega)]
    exact ⟨x, hx⟩
  have vl' : wd u (A 1 + aLen) = some (.ofNat vaultV3Len) := by
    rw [k 1 (by decide) aLen (by decide)]
    change ((wd g (A 1 + aLen)).getD 0).toNat = vaultV3Len at vl
    rw [← vl, UInt64.ofNat_toNat, B.walked.walk.len 1 (by decide)]
    rfl
  obtain ⟨len', tag, stored⟩ := after_writes T Y Bu ne nz vl' read r
  have len : (Acc.mk m (A 1)).len = vaultV3Len := by
    change ((wd m (A 1 + aLen)).getD 0).toNat = vaultV3Len
    rw [len']
    rfl
  refine ⟨rfl, ?_, receipt_differs B.flat T.tidy B.walked h, stored.trans ?_, tag.trans tg, vl, rl, len, status, ?_, ?_, ?_⟩
  · apply List.map_congr_left
    intro j hj
    obtain ⟨x, h1, h2⟩ := eqs j (List.mem_range.1 hj)
    rw [h1, h2]
  · apply List.map_congr_left
    intro j hj
    have := List.mem_range.1 hj
    rw [k 2 (by decide) _ (by simp only [aData]; omega)]
  · intro short j hj
    obtain ⟨a, b, f, _, e⟩ := atoms_held T.tidy checks_quiet B.flat h (a := vkPath) (by decide +kernel)
    have len : ixl.val a = wd g lenAt := by
      rw [ixl, at_val]
      exact f.load B.flat (a := .ofNat lenAt) (w := .b8) (by unfold Given; decide)
    have yes : (lt ixl (lit vkPathLen)).val a = some true := by
      rw [B.walked.long, Option.getD_some] at short
      rw [B.walked.long] at len
      show (ixl.val a).bind (fun x => some (evalJcc64 .lt x (.ofNat vkPathLen))) = _
      rw [len, Option.bind_some]
      simp [evalJcc64, short]
    have cmp : (same 305 32 (acct 2) (acct 1) aOwner (aData + v3Decider)).eval S statements (n + 1) d a = .ok b := by
      unfold vkPath at e
      rw [Stm.eval, Stm.evalWith, yes] at e
      exact e
    have v := B.walked.acct_points (i := 1) (by decide)
    have p := B.walked.acct_points (i := 2) (by decide)
    obtain ⟨_, h1, h2⟩ := (same_words cmp).2 j hj
    have oa : aOwner + 8*j < 32768 := by unfold aOwner; omega
    have ob : aData + v3Decider + 8*j < 32768 := by unfold aData v3Decider; omega
    rw [w8, acct, OrderFill.sees_val f B.flat (p.sees_ld .b8 oa), p.ld, ofNat_off _ oa] at h1
    rw [w8, acct, OrderFill.sees_val f B.flat (v.sees_ld .b8 ob), v.ld, ofNat_off _ ob] at h2
    exact h1.trans h2.symm
  · intro j hj
    obtain ⟨_, h1, h2⟩ := scope j hj
    exact h1.trans h2.symm
  · intro j hj
    obtain ⟨x, hx, _⟩ := eqs j hj
    obtain ⟨y, hy⟩ := readable j hj
    exact ⟨x, y, hx, hy⟩

/-- Two consecutive settlements, possibly with different account addresses.
If the vault state is carried forward, the second call cannot use the
first receipt's pre-root. -/
theorem SettledRoots.next_receipt {g m g' m' : GuestMem} {A A' : Nat → Nat}
    (first : SettledRoots g m A) (second : SettledRoots g' m' A')
    (carry : rootWords g' (A' 1) v3StateRoot = rootWords m (A 1) v3StateRoot) :
    rootWords g' (A' 2) 168 ≠ rootWords g (A 2) 168 := by
  rw [second.matched, carry]
  exact first.no_replay.1.symm

#assert_std_axioms settled_roots SettledRoots.no_replay SettledRoots.next_receipt
end SolanaLift.Vault.Clean

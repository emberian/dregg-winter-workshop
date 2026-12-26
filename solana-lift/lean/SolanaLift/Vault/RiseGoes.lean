-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Leaves
import SolanaLift.Vault.Progress

/-!
# An opening that is whole goes through

`Rise` says what climbing leaves where it goes through. Here it goes through (`account_goes`): where the data have the record, a count of trees from one to eight, and that many times 1,024 bytes, `accountF` comes to the root that it
compares. How many trees there are is nobody's choice who is paid, so it is shown for each number of them.

Each piece is a short text whose memory is the heap and one stretch of the data, and nothing is assumed of the rest (`bare_piece`): the ways through them are decided once, and used for every tree and every handler.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing

set_option autoImplicit false

/-! ## Facts -/

section
variable {ε : Env} {a b : V}
theorem eq_fact (h : a.val ε = b.val ε) : (⟨.eq, a, b, true⟩ : Fact).holds ε := by show (_ == _) = true; rw [beq_iff_eq]; exact h
theorem ne_fact (h : a.val ε ≠ b.val ε) : (⟨.ne, a, b, true⟩ : Fact).holds ε := by show (_ != _) = true; rw [bne_iff_ne]; exact h
theorem le_fact (h : (a.val ε).toNat ≤ (b.val ε).toNat) : (⟨.le, a, b, true⟩ : Fact).holds ε := decide_eq_true (UInt64.le_iff_toNat_le.2 h)
theorem ge_fact (h : (b.val ε).toNat ≤ (a.val ε).toNat) : (⟨.ge, a, b, true⟩ : Fact).holds ε := decide_eq_true (UInt64.le_iff_toNat_le.2 h)
theorem lt_fact (h : (a.val ε).toNat < (b.val ε).toNat) : (⟨.lt, a, b, true⟩ : Fact).holds ε := decide_eq_true (UInt64.lt_iff_toNat_lt.2 h)
theorem and_facts {l m : List (List Fact)} (h : ∀ c ∈ l, ∃ f ∈ c, f.holds ε) (k : ∀ c ∈ m, ∃ f ∈ c, f.holds ε) : ∀ c ∈ l ++ m, ∃ f ∈ c, f.holds ε := fun c hc => (List.mem_append.1 hc).elim (h c) (k c)
end

/-- A state stands where less is taken to be readable. -/
theorem Stood.within {S : Runtime} {ε : Env} {U : List Nat} {C C' : Nat → Nat} {a : Way} {m : GuestMem} (st : Stood S ε U C a m) (le : ∀ r, C' r ≤ C r) : Stood S ε U C' a m :=
  ⟨st.holds, st.ground, fun r hr p w h => st.reach r hr p w (Nat.le_trans h (le r)), st.log, st.evs, st.tight⟩

/-! ## The heap and a stretch of the data -/

def bareU : List Nat := [0, rData]
def bareCap (cap r : Nat) : Nat := if r = rData then cap else 32768
def bareEnv (p : Nat) (m : GuestMem) : Env := ⟨fun r => if r = 0 then heap else p, fun r => if r = 0 then 32768 else 65536, fun _ => 0, m⟩
/-- What the heap has at `p`. -/
def had (p : Nat) : V := .old .b8 0 (p - heap)

/-- The text goes through where what it asks is as `ok` says, and leaves the words `ws'`. -/
def bareFits (cap : Nat) (ss : List Stm) (picks : List Bool) (ws ws' : List (Nat × V)) (ok : Need → Bool) : Bool := match walks bareU (bareCap cap) 400 2 ss ⟨words ws, [], [], picks⟩ with
  | some x => x.2.all ok && ws'.all fun y => decide (heap ≤ y.1 ∧ y.1 + 8 ≤ heap + 32768) && y.2.before 0 && decide (Sym.look .b8 0 (y.1 - heap) x.1.sym.cells = some y.2)
  | none => false

/-- What a piece begins with and leaves of the memory as a whole. -/
structure Bare (m m' : GuestMem) : Prop where
  flat : Flat m'
  roomy : Roomy 32768 m'
  rd : (memOf m').rd = (memOf m).rd

theorem Bare.refl {m : GuestMem} (F : Flat m) (R : Roomy 32768 m) : Bare m m := ⟨F, R, rfl⟩
theorem Bare.trans {a b c : GuestMem} (h : Bare a b) (k : Bare b c) : Bare a c := ⟨k.flat, k.roomy, k.rd.trans h.rd⟩

section
variable {S : Runtime} {m : GuestMem} {p : Nat}

theorem had_val (R : Roomy 32768 m) (F : Flat m) {q : Nat} (h : heap ≤ q ∧ q + 8 ≤ heap + 32768) : wd m q = some ((had q).val (bareEnv p m)) := by
  obtain ⟨y, hy⟩ := R.word F h.1 h.2
  show _ = some ((m.load .b8 (.ofNat (heap + (q - heap)))).getD 0)
  rw [show heap + (q - heap) = q by omega, show m.load .b8 (.ofNat q) = some y from hy]; exact hy

theorem before_same {p : Nat} {ε : Env} : ∀ {v : V}, v.before 0 = true → (bareEnv p m).Grows ε 0 → v.val ε = v.val (bareEnv p m) := fun h G => G.val h

/-- **A piece goes through**, from words that are known to words that are. -/
theorem bare_piece (T : Tidy' S) (Y : SystemDoes S) {cap : Nat} (F : Flat m) (R : Roomy 32768 m) (hp : input ≤ p ∧ p < 2 ^ 41 + 2 ^ 21) (rd : Readable m (.ofNat p) cap) {ss : List Stm} {picks : List Bool} {ws ws' : List (Nat × V)} {ok : Need → Bool}
    (hw : ∀ x ∈ ws, heap ≤ x.1 ∧ x.2.before 0 = true ∧ wd m x.1 = some (x.2.val (bareEnv p m))) (e : bareFits cap ss picks ws ws' ok = true)
    (met : ∀ ε, (bareEnv p m).Grows ε 0 → ∀ x : Need, ok x = true → x.met S ε bareU) :
    ∃ m', Thrus S 2 ss m m' ∧ Bare m m' ∧ ∀ x ∈ ws', wd m' x.1 = some (x.2.val (bareEnv p m)) := by
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have two : ∀ {r : Nat}, r ∈ bareU → r = 0 ∨ r = rData := fun h => by simpa [bareU] using h
  have lay : Lay (bareEnv p m).base (bareEnv p m).ext bareU := by
    refine ⟨rfl, fun r hr => ?_, fun r hr => ?_, fun r hr q hq ne le => ?_⟩
    · rcases two hr with rfl | rfl
      · show room 0 ≤ 32768; decide
      · show room rData ≤ 65536; decide
    · rcases two hr with rfl | rfl
      · show heap + 32768 < 2 ^ 42; decide
      · show p + 65536 < 2 ^ 42; omega
    · rcases two hr with rfl | rfl <;> rcases two hq with rfl | rfl
      · exact absurd rfl ne
      · left; show heap + 32768 ≤ p; omega
      · exact absurd le (by decide)
      · exact absurd rfl ne
  have reach : Reach (bareEnv p m) bareU (bareCap cap) := fun r hr o w h => by
    rcases two hr with rfl | rfl
    · have h : o + size w ≤ 32768 := h
      show Readable m (.ofNat (heap + o)) _
      exact heap_there R (by rw [lit_toNat (by omega)]; omega)
    · have h : o + size w ≤ cap := h
      show Readable m (.ofNat (p + o)) _
      intro k hk
      have := rd (o + k) (by omega)
      rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this
  have H := fresh (ε := bareEnv p m) F lay (ws := ws.map fun x => (x.1 - heap, x.2)) (fun x hx y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, -, h2⟩ := hw z hz
    have hy : wd m (heap + (z.1 - heap)) = some y := hy
    rw [show heap + (z.1 - heap) = z.1 by omega, h2] at hy; cases hy; rfl)
  have e' : (⟨(ws.map fun x => (x.1 - heap, x.2)).map fun x => .word .b8 0 x.1 x.2, [], 0⟩ : Sym) = words ws := by simp only [words, List.map_map]; rfl
  rw [e'] at H
  have st : Stood S (bareEnv p m) bareU (bareCap cap) ⟨words ws, [], [], picks⟩ m := by
    refine ⟨H, ⟨fun r hr h1 h2 => ?_, fun r hr h1 h2 => ?_⟩, reach, fun _ h => (by cases h), fun _ h => (by cases h), ?_⟩
    · rcases two hr with rfl | rfl
      · omega
      · exact absurd h2 (by decide)
    · rcases two hr with rfl | rfl
      · omega
      · exact absurd h2 (by decide)
    · simp only [Trail.tight, Sym.scoped, words, List.all_map, List.all_nil, Bool.and_true, List.all_eq_true]
      exact fun x hx => (hw x hx).2.1
  unfold bareFits at e
  split at e
  case h_2 => cases e
  rename_i x hx
  obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
  obtain ⟨ε, m', G, -, r, st'⟩ := walks_goes T Y ss (b := x.1) (l := x.2) hx st fun ε G y hy => met ε G y (List.all_eq_true.mp e1 y hy)
  have rd' : (memOf m').rd = (memOf m).rd := st'.holds.frame.rd.trans (by rw [G.g0]; rfl)
  refine ⟨m', r, ⟨st'.holds.flat, fun q a b => by rw [rd']; exact R q a b, rd'⟩, fun y hy => ?_⟩
  have := List.all_eq_true.mp e2 y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨a, b⟩, bf⟩, l⟩ := this
  exact (st'.holds.hword st'.reach (by decide) rfl a b l).trans (congrArg some (G.val bf))

/-! ## The pieces -/

/-- The side of the place at level `l`, asked twice. -/
def sideFact (l : Nat) (v : UInt64) (c : Bool) : Fact := ⟨.ne, .bin .and (.bin .rsh (had zPlace) (.lit (.ofNat l))) (.lit 1), .lit v, c⟩
/-- What is noted beside the climbing. -/
def besides : List (Nat × V) := [(zOpening, had zOpening), (xAt, had xAt), (xLeft, had xLeft)]
def levelWs (l : Nat) : List (Nat × V) := [(zSibs, .ptr rData 0), (zPlace, had zPlace), (zLevel, .lit (.ofNat l)), (zTree, had zTree)] ++ besides
def more (n : Nat) : List (List Fact) := [[⟨.ge, had xLeft, .lit (.ofNat n), true⟩]]
def past (n : Nat) : List (Nat × V) := [(xAt, .ptr rData n), (xLeft, .bin .sub (had xLeft) (.lit (.ofNat n)))]
def treeHead : List Stm := tree.list.take 4
def treeLast : Stm := .all [zero 32 (lit xDigest), compress fPermute (lit xNode) (lit xDigest) (lit xNode)]

theorem level_fits : (List.range 32).all (fun l => [true, false].all fun c => bareFits 1024 [level] [c, !c] (levelWs l) (levelWs (l + 1)) (·.plain ([[sideFact l 0 c]] ++ [[sideFact l 1 (!c)]]))) = true := by decide +kernel
theorem tree_fits : (List.range 8).all (fun k => bareFits 1024 treeHead [] [(zTree, .lit (.ofNat (k + 1))), (xAt, .ptr rData 0), (zOpening, had zOpening)]
    ([(zTree, .lit (.ofNat k)), (zSibs, .ptr rData 0), (zLevel, .lit 0), (zOpening, had zOpening)] ++ past 1024) (·.plain (more 1024))) = true := by decide +kernel
theorem last_fits : bareFits 0 [treeLast] [] ((zTree, had zTree) :: besides) ((zTree, had zTree) :: besides) (fun _ => false) = true := by decide +kernel
theorem count_fits : bareFits 8 (rise.list.take 4) [] [(xAt, .ptr rData 0), (zOpening, had zOpening)] ([(zTree, .old .b8 rData 0), (zOpening, had zOpening)] ++ past 8)
    (·.plain (more 8 ++ [[⟨.ne, .old .b8 rData 0, .lit 0, true⟩]] ++ [[⟨.le, .old .b8 rData 0, .lit 8, true⟩]])) = true := by decide +kernel
theorem record_fits : bareFits 288 (accountF.list.take 5) [] [(xAt, .ptr rData 0)] ((zOpening, .ptr rData 0) :: past 288) (·.plain (more 288)) = true := by decide +kernel
theorem root_fits : bareFits 96 ((accountF.list.drop 6).take 13) [] [(zOpening, .ptr rData 0)] [] (fun _ => false) = true := by decide +kernel

/-! ## All of an opening -/

theorem side_ok {ε : Env} {f : V} {x : UInt64} {v : UInt64} {c : Bool} (h : f.val ε = x) (e : (x != v) = c) : ∀ l ∈ ([[⟨.ne, f, .lit v, c⟩]] : List (List Fact)), ∃ g ∈ l, g.holds ε := one_holds (by
  show evalJcc64 .ne (f.val ε) v = c; rw [h]; exact e)

theorem levels_go (T : Tidy' S) (Y : SystemDoes S) (hp : input ≤ p ∧ p < 2 ^ 41 + 2 ^ 21) : ∀ (k l : Nat) {m : GuestMem}, l + (k + 1) = 32 → Flat m → Roomy 32768 m → Readable m (.ofNat p) 1024 → wd m zSibs = some (.ofNat p) →
    wd m zLevel = some (.ofNat l) → ∃ m', Thru S 2 (.loop level (Kit.lt (at_ zLevel) 32)) m m' ∧ Bare m m' ∧ ∀ q ∈ [zTree, zOpening, xAt, xLeft], wd m' q = wd m q := by
  have one : ∀ {l : Nat} {m : GuestMem}, l < 32 → Flat m → Roomy 32768 m → Readable m (.ofNat p) 1024 → wd m zSibs = some (.ofNat p) → wd m zLevel = some (.ofNat l) →
      ∃ m', Thru S 2 level m m' ∧ Bare m m' ∧ (∀ q ∈ [zTree, zOpening, xAt, xLeft], wd m' q = wd m q) ∧ wd m' zSibs = some (.ofNat p) ∧ wd m' zLevel = some (.ofNat (l + 1)) := by
    intro l m hl F R rd s1 s2
    obtain ⟨pl, hpl⟩ : ∃ pl, (had zPlace).val (bareEnv p m) = pl := ⟨_, rfl⟩
    have h := List.all_eq_true.mp (List.all_eq_true.mp level_fits l (List.mem_range.2 hl)) (((pl >>> (UInt64.ofNat l &&& 63)) &&& 1) != 0) (by
      cases ((pl >>> (UInt64.ofNat l &&& 63)) &&& 1) != 0 <;> simp)
    obtain ⟨m', ⟨_, r, rfl⟩, B, w⟩ := bare_piece T Y F R hp rd (fun x hx => by
      simp only [levelWs, besides, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, rfl, s1⟩
      · exact ⟨by decide, rfl, had_val R F (by decide)⟩
      · exact ⟨show heap ≤ zLevel by decide, rfl, s2⟩
      all_goals exact ⟨by decide, rfl, had_val R F (by decide)⟩) h fun ε G x hx => plain_met (by
        have pv : (had zPlace).val ε = pl := (G.val rfl).trans hpl
        have v : (V.bin .and (.bin .rsh (had zPlace) (.lit (.ofNat l))) (.lit 1)).val ε = (pl >>> (UInt64.ofNat l &&& 63)) &&& 1 := by
          show ((had zPlace).val ε >>> (UInt64.ofNat l &&& 63)) &&& 1 = _; rw [pv]
        have two : ∀ x : UInt64, x &&& 1 = 0 ∨ x &&& 1 = 1 := fun x => by
          have := Nat.mod_two_eq_zero_or_one x.toNat
          have e : (x &&& 1).toNat = x.toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
          rcases this with h | h
          · left; apply UInt64.toNat_inj.mp; rw [e, h]; rfl
          · right; apply UInt64.toNat_inj.mp; rw [e, h]; rfl
        exact and_facts (side_ok v rfl) (side_ok v (by rcases two (pl >>> (UInt64.ofNat l &&& 63)) with e | e <;> rw [e] <;> rfl))) hx
    refine ⟨m', r, B, fun q hq => ?_, w (zSibs, .ptr rData 0) (by simp [levelWs]), w (zLevel, .lit (.ofNat (l + 1))) (by simp [levelWs])⟩
    have in_ : (q, had q) ∈ levelWs (l + 1) ∧ heap ≤ q ∧ q + 8 ≤ heap + 32768 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by simp [levelWs, besides], by decide⟩
    rw [w _ in_.1, had_val R F (p := p) in_.2]
  intro k
  induction k with
  | zero =>
    intro l m hl F R rd s1 s2
    obtain ⟨m', r, B, keep, -, z⟩ := one (l := l) (by omega) F R rd s1 s2
    refine ⟨m', r.last ?_, B, keep⟩
    show ((at_ zLevel).val m').bind (fun a => some (evalJcc64 .lt a 32)) = _
    rw [at_val, z, show l + 1 = 32 by omega]; rfl
  | succ k ih =>
    intro l m hl F R rd s1 s2
    obtain ⟨u, r, B, keep, y, z⟩ := one (l := l) (by omega) F R rd s1 s2
    obtain ⟨m', r', B', keep'⟩ := ih (l + 1) (by omega) B.flat B.roomy (by unfold Readable; rw [B.rd]; exact rd) y z
    refine ⟨m', r.round ?_ r', B.trans B', fun q hq => (keep' q hq).trans (keep q hq)⟩
    show ((at_ zLevel).val u).bind (fun a => some (evalJcc64 .lt a 32)) = _
    rw [at_val, z]
    exact congrArg some (decide_eq_true (by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega)]; show l + 1 < 32; omega))

/-- `k` trees are to climb, whose siblings begin at `a`, and there are `e` bytes of the data. -/
structure ToClimb (m : GuestMem) (a k : Nat) (e o : UInt64) : Prop where
  tree : wd m zTree = some (.ofNat k)
  at_ : wd m xAt = some (.ofNat a)
  left : wd m xLeft = some e
  opening : wd m zOpening = some o
  enough : 1024 * k ≤ e.toNat
  data : Readable m (.ofNat a) (1024 * k)

theorem tree_goes (T : Tidy' S) (Y : SystemDoes S) {a k : Nat} {e o : UInt64} (hk : k < 8) (ha : input ≤ a ∧ a < 2 ^ 41 + 2 ^ 21) (F : Flat m) (R : Roomy 32768 m) (C : ToClimb m a (k + 1) e o) :
    ∃ m', Thru S 2 tree m m' ∧ Bare m m' ∧ ToClimb m' (a + 1024) k (e - 1024) o := by
  have en := C.enough
  have lf : (had xLeft).val (bareEnv a m) = e := Option.some.inj ((had_val R F (by decide)).symm.trans C.left)
  have of_ : (had zOpening).val (bareEnv a m) = o := Option.some.inj ((had_val R F (by decide)).symm.trans C.opening)
  obtain ⟨m1, r1, B1, w1⟩ := bare_piece T Y (p := a) F R ha (cap := 1024) (fun i hi => C.data i (by omega)) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨show heap ≤ zTree by decide, rfl, C.tree⟩
      · exact ⟨by decide, rfl, C.at_⟩
      · exact ⟨by decide, rfl, had_val R F (by decide)⟩) (List.all_eq_true.mp tree_fits k (List.mem_range.2 hk)) fun ε G x hx => plain_met (one_holds (ge_fact (by
        rw [show (had xLeft).val ε = _ from G.val rfl, lf]; show 1024 ≤ _; omega))) hx
  have t1 := w1 (zTree, .lit (.ofNat k)) (by simp)
  have x1 : wd m1 xAt = some (.ofNat (a + 1024)) := w1 (xAt, .ptr rData 1024) (by simp [past])
  have l1 : wd m1 xLeft = some (e - 1024) := (w1 (xLeft, .bin .sub (had xLeft) (.lit (.ofNat 1024))) (by simp [past])).trans (congrArg some (by show (had xLeft).val _ - _ = _; rw [lf]; rfl))
  have o1 : wd m1 zOpening = some o := (w1 (zOpening, had zOpening) (by simp)).trans (congrArg some of_)
  obtain ⟨m2, r2, B2, w2⟩ := levels_go T Y ha 31 0 rfl B1.flat B1.roomy (by unfold Readable; rw [B1.rd]; exact fun i hi => C.data i (by omega)) (w1 (zSibs, .ptr rData 0) (by simp)) (w1 (zLevel, .lit 0) (by simp))
  have sub : (e - 1024).toNat = e.toNat - 1024 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 1024 ≤ _; omega))
  have fin : ∀ {m' : GuestMem}, Bare m m' → (∀ q ∈ [zTree, zOpening, xAt, xLeft], wd m' q = wd m1 q) → ToClimb m' (a + 1024) k (e - 1024) o := fun {m'} B w =>
    ⟨(w _ (by simp)).trans t1, (w _ (by simp)).trans x1, (w _ (by simp)).trans l1, (w _ (by simp)).trans o1, by rw [sub]; omega, by
      unfold Readable; rw [B.rd]; intro i hi
      have := C.data (1024 + i) (by omega)
      rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this⟩
  have text : tree.list = treeHead ++ [.loop level (Kit.lt (SolanaLift.Vault.at_ zLevel) 32), .unless (Kit.eq (SolanaLift.Vault.at_ zTree) 0) treeLast] := rfl
  have ez : (Kit.eq (SolanaLift.Vault.at_ zTree) 0).val m2 = some (decide (k = 0)) := by
    show ((SolanaLift.Vault.at_ zTree).val m2).bind (fun x => some (evalJcc64 .eq x 0)) = _
    rw [at_val, (w2 _ (by simp)).trans t1]
    refine congrArg some ?_
    show (UInt64.ofNat k == 0) = _
    rw [Bool.beq_eq_decide_eq]
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    have := congrArg UInt64.toNat h; rwa [lit_toNat (by omega)] at this
  by_cases k0 : k = 0
  · exact ⟨m2, Thru.of_list (by rw [text]; exact r1.append ⟨m2, r2, m2, .held (by rw [ez, decide_eq_true k0]), rfl⟩), B1.trans B2, fin (B1.trans B2) w2⟩
  · obtain ⟨m3, ⟨_, r3, rfl⟩, B3, w3⟩ := bare_piece T Y (p := a) B2.flat B2.roomy ha (cap := 0) (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun x hx => by
      simp only [besides, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl, had_val B2.roomy B2.flat (by decide)⟩) last_fits fun _ _ _ h => Bool.noConfusion h
    refine ⟨m3, Thru.of_list (by rw [text]; exact r1.append ⟨m2, r2, m3, .other (by rw [ez, decide_eq_false k0]) r3, rfl⟩), (B1.trans B2).trans B3, fin ((B1.trans B2).trans B3) fun q hq => ?_⟩
    have in_ : (q, had q) ∈ (zTree, had zTree) :: besides ∧ heap ≤ q ∧ q + 8 ≤ heap + 32768 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by simp [besides], by decide⟩
    rw [w3 _ in_.1, ← had_val B2.roomy B2.flat (p := a) in_.2]; exact w2 q hq

theorem trees_go (T : Tidy' S) (Y : SystemDoes S) : ∀ (k : Nat) {a : Nat} {e o : UInt64} {m : GuestMem}, k < 8 → input ≤ a ∧ a + 1024 * k < 2 ^ 41 + 2 ^ 21 → Flat m → Roomy 32768 m → ToClimb m a (k + 1) e o →
    ∃ m', Thru S 2 (.loop tree (Kit.ne (at_ zTree) 0)) m m' ∧ Bare m m' ∧ wd m' zOpening = some o
  | k, a, e, o, m, hk, ha, F, R, C => by
    obtain ⟨u, r, B, C'⟩ := tree_goes T Y hk ⟨ha.1, by omega⟩ F R C
    have tv : (Kit.ne (at_ zTree) 0).val u = some (decide (k ≠ 0)) := by
      show ((at_ zTree).val u).bind (fun x => some (evalJcc64 .ne x 0)) = _
      rw [at_val, C'.tree]
      refine congrArg some ?_
      show (UInt64.ofNat k != 0) = _
      rw [bne, Bool.beq_eq_decide_eq, ← decide_not]
      refine decide_eq_decide.mpr (not_congr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩)
      have := congrArg UInt64.toNat h; rwa [lit_toNat (by omega)] at this
    cases k with
    | zero => exact ⟨u, r.last tv, B, C'.opening⟩
    | succ k =>
      obtain ⟨m', r', B', o'⟩ := trees_go T Y k (by omega) ⟨by omega, by omega⟩ B.flat B.roomy C'
      exact ⟨m', r.round tv r', B.trans B', o'⟩

set_option maxRecDepth 4000 in
/-- **An opening that is whole comes to a root**: the record is there, the count `M` of its trees is one to eight, and there are so many. -/
theorem account_goes (T : Tidy' S) (Y : SystemDoes S) {o M : Nat} {e : UInt64} (F : Flat m) (R : Roomy 32768 m) (ho : input ≤ o ∧ o < 2 ^ 41) (hM : 1 ≤ M ∧ M ≤ 8) (data : Readable m (.ofNat o) (296 + 1024 * M))
    (ha : wd m xAt = some (.ofNat o)) (hl : wd m xLeft = some e) (enough : 296 + 1024 * M ≤ e.toNat) (cnt : wd m (o + 288) = some (.ofNat M)) : ∃ m', Thrus S 2 (accountF.list.take 19) m m' := by
  have part : ∀ {g : GuestMem} {i n : Nat}, (memOf g).rd = (memOf m).rd → i + n ≤ 296 + 1024 * M → Readable g (.ofNat (o + i)) n := fun {g i n} e h j hj => by
    rw [e]
    have := data (i + j) (by omega)
    rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at this
  -- The record.
  have l0 : (had xLeft).val (bareEnv o m) = e := Option.some.inj ((had_val R F (by decide)).symm.trans hl)
  obtain ⟨m1, r1, B1, w1⟩ := bare_piece T Y (p := o) F R ⟨ho.1, by omega⟩ (cap := 288) (part (i := 0) rfl (by omega)) (fun x hx => by cases List.mem_singleton.1 hx; exact ⟨by decide, rfl, ha⟩) record_fits
    fun ε G x hx => plain_met (one_holds (ge_fact (by rw [show (had xLeft).val ε = _ from G.val rfl, l0]; show 288 ≤ _; omega))) hx
  have o1 : wd m1 zOpening = some (.ofNat o) := w1 (zOpening, .ptr rData 0) (by simp)
  have x1 : wd m1 xAt = some (.ofNat (o + 288)) := w1 (xAt, .ptr rData 288) (by simp [past])
  have l1 : wd m1 xLeft = some (e - 288) := (w1 (xLeft, .bin .sub (had xLeft) (.lit (.ofNat 288))) (by simp [past])).trans (congrArg some (by show (had xLeft).val _ - _ = _; rw [l0]; rfl))
  have s1 : (e - 288).toNat = e.toNat - 288 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 288 ≤ _; omega))
  -- How many trees. The data are as they were, for the record's hashes are in the heap.
  have cnt1 : wd m1 (o + 288) = some (.ofNat M) := by
    obtain ⟨N, hN⟩ := Thru.of_all r1
    obtain ⟨u, h1, h⟩ := all_ok (hN (N + 1) (Nat.le_succ N))
    obtain ⟨o', -, -, k1⟩ := bytes_next (out := zOpening) F (by decide) (by decide) (by decide) ha h1
    obtain ⟨u2, h2, h⟩ := all_ok h
    obtain ⟨-, k2⟩ := zeros_ok (p := xNode) (by decide) k1.flat h2
    obtain ⟨u3, h3, h⟩ := all_ok h
    have k3 := record_foot (k := 0) (i := 0) h3 k2.flat ((k2.wd k1.flat (by decide) (by decide)).trans o') ho (by decide)
    obtain ⟨u4, h4, h5⟩ := all_ok h
    have k4 := foot_keeps T.tidy (N + 1) 2 _ _ (show (copy 32 (lit zHome) (lit xNode)).foot = some _ from rfl) u3 u4 k3.flat h4
    have k5 := record_foot (k := 4) (i := 1) h5 k4.flat (((k4.wd k3.flat (by decide) (by decide)).trans (k3.wd k2.flat (by decide) (by decide))).trans ((k2.wd k1.flat (by decide) (by decide)).trans o')) ho (by decide)
    have i0 : input = 17179869184 := rfl
    have far : ∀ {W : List (Nat × Nat)}, (∀ w ∈ W, w.1 + w.2 ≤ input) → Off W (o + 288) 8 := fun h w hw => by have := h w hw; omega
    rw [k5.wd k4.flat (by omega) (far (by decide)), k4.wd k3.flat (by omega) (far (by decide)), k3.wd k2.flat (by omega) (far (by decide)), k2.wd k1.flat (by omega) (far (by decide)), k1.wd F (by omega) (far (by decide))]
    exact cnt
  have cv : (V.old .b8 rData 0).val (bareEnv (o + 288) m1) = .ofNat M := by
    show (m1.load .b8 (.ofNat (o + 288 + 0))).getD 0 = _; rw [Nat.add_zero, show m1.load .b8 _ = _ from cnt1]; rfl
  have l1' : (had xLeft).val (bareEnv (o + 288) m1) = e - 288 := Option.some.inj ((had_val B1.roomy B1.flat (by decide)).symm.trans l1)
  have o1' : (had zOpening).val (bareEnv (o + 288) m1) = .ofNat o := Option.some.inj ((had_val B1.roomy B1.flat (by decide)).symm.trans o1)
  obtain ⟨m2, r2, B2, w2⟩ := bare_piece T Y (p := o + 288) B1.flat B1.roomy ⟨by omega, by omega⟩ (cap := 8) (part (i := 288) B1.rd (by omega)) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by decide, rfl, x1⟩
      · exact ⟨by decide, rfl, had_val B1.roomy B1.flat (by decide)⟩) count_fits fun ε G x hx => plain_met (by
        have v : (V.old .b8 rData 0).val ε = .ofNat M := (G.val rfl).trans cv
        refine and_facts (and_facts (one_holds (ge_fact ?_)) (one_holds (ne_fact fun h => ?_))) (one_holds (le_fact ?_))
        · rw [show (had xLeft).val ε = _ from G.val rfl, l1', s1]; show 8 ≤ _; omega
        · rw [v] at h
          have := congrArg UInt64.toNat h
          rw [lit_toNat (by omega)] at this
          have : M = 0 := this
          omega
        · rw [v, lit_toNat (by omega)]; exact hM.2) hx
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have s2 : (e - 288 - 8).toNat = e.toNat - 296 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [s1]; show 8 ≤ _; omega)), s1]; show _ - 8 = _; omega
  obtain ⟨m3, r3, B3, o3⟩ := trees_go T Y k (a := o + 296) (e := e - 288 - 8) (o := .ofNat o) (by omega) ⟨by omega, by omega⟩ B2.flat B2.roomy
    ⟨(w2 (zTree, .old .b8 rData 0) (by simp)).trans (congrArg some cv), w2 (xAt, .ptr rData 8) (by simp [past]), (w2 (xLeft, .bin .sub (had xLeft) (.lit (.ofNat 8))) (by simp [past])).trans (congrArg some (by show (had xLeft).val _ - _ = _; rw [l1']; rfl)),
      (w2 (zOpening, had zOpening) (by simp)).trans (congrArg some o1'), by rw [s2]; omega, part (i := 296) (B2.rd.trans B1.rd) (by omega)⟩
  have up : Thru S 2 rise m1 m3 := Thru.of_list (by rw [show rise.list = rise.list.take 4 ++ [.loop tree (Kit.ne (at_ zTree) 0)] from rfl]; exact r2.append ⟨m3, r3, rfl⟩)
  -- The root.
  obtain ⟨m4, r4, -, -⟩ := bare_piece T Y (p := o) B3.flat B3.roomy ⟨ho.1, by omega⟩ (cap := 96) (part (i := 0) (B3.rd.trans (B2.rd.trans B1.rd)) (by omega)) (fun x hx => by cases List.mem_singleton.1 hx; exact ⟨by decide, rfl, o3⟩) root_fits
    fun _ _ _ h => Bool.noConfusion h
  exact ⟨m4, by rw [show accountF.list.take 19 = accountF.list.take 5 ++ ([rise] ++ (accountF.list.drop 6).take 13) from rfl]; exact r1.append (Thrus.append ⟨m3, up, rfl⟩ r4)⟩
end

#assert_std_axioms account_goes
end SolanaLift.Vault

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Leaves

/-!
# What a settlement is about

* `Told`: an account is a check that was told some exits. `exitsRoot_ok`: the root that the handler computes from the subtrees in the check is that of the tree over them (`lev`), which `claim` asks of a batch's
  record (`IsBatch`).
* `settledPort`, `patient`: the port after a batch, and one whose entries wait for their keys.

That a settlement is the model's and keeps the vault's records is `SettledKept`, and what a check was told `ToldKept`.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing

set_option autoImplicit false

section
variable {S : Runtime}

/-- A statement of these writes only what is told of it. -/
theorem runs_foot (T : Tidy S) {W : List (Nat × Nat)} : ∀ {ss : List Stm} {a b : GuestMem}, (∀ s ∈ ss, ∃ V, s.foot = some V ∧ ∀ v ∈ V, ∃ w ∈ W, w.1 ≤ v.1 ∧ v.1 + v.2 ≤ w.1 + w.2) → Flat a →
    Runs S statements ss a b → Keeps W a b
  | [], a, _, _, F, h => by cases h; exact .refl F
  | s :: ss, a, b, f, F, ⟨n, d, u, e, r⟩ => by
    obtain ⟨V, hV, hW⟩ := f s List.mem_cons_self
    have k := (foot_keeps T n d s V hV a u F e).widen hW
    exact k.trans (runs_foot T (fun s hs => f s (List.mem_cons_of_mem _ hs)) k.flat r)

end

/-! ## The root over the exits that a check was told -/

/-- The node `i` of level `l` over the leaves `f`. -/
def lev (H : Comp) (f : Nat → Dg) : Nat → Nat → Dg
  | 0, i => f i
  | l + 1, i => H (lev H f l (2 * i)) (lev H f l (2 * i + 1))

theorem lev_up {H : Comp} {f : Nat → Dg} : ∀ (l i : Nat), lev H (up H f) l i = lev H f (l + 1) i
  | 0, _ => rfl
  | l + 1, i => by show H _ _ = H _ _; rw [lev_up l, lev_up l]

theorem tree_lev {H : Comp} : ∀ (n : Nat) (f : Nat → Dg), treeRoot H n f = lev H f n 0
  | 0, _ => rfl
  | n + 1, f => by rw [treeRoot, tree_lev n, lev_up]

/-- A subtree where nothing is. -/
def nul (H : Comp) : Nat → Dg
  | 0 => Dg.zero
  | l + 1 => H (nul H l) (nul H l)

theorem lev_nul {H : Comp} {f : Nat → Dg} {c : Nat} (z : ∀ i, c ≤ i → f i = Dg.zero) : ∀ (l i : Nat), c ≤ i * 2 ^ l → lev H f l i = nul H l
  | 0, i, h => z i (by simpa using h)
  | l + 1, i, h => by
    rw [Nat.pow_succ] at h
    have e1 : 2 * i * 2 ^ l = i * (2 ^ l * 2) := by rw [Nat.mul_comm 2 i, Nat.mul_assoc, Nat.mul_comm 2]
    show H _ _ = H _ _
    rw [lev_nul z l (2 * i) (by omega), lev_nul z l (2 * i + 1) (by rw [Nat.add_mul]; omega)]

open Settle in
/-- **The account at `a` is a check that was told the exits `es`** of its batch: how many, their lamports, and the full subtrees over them, one for each bit of their number. -/
structure Told (K : List UInt8 → Nat → UInt64) (g : GuestMem) (a : Nat) (es : List Exit) : Prop where
  few : es.length ≤ 256
  count : wd g (a + bw bCount) = some (.ofNat es.length)
  total : ∃ x, wd g (a + bw bTotal) = some x ∧ x.toNat = amt (Life.flows es)
  front : ∀ i, i ≤ 8 → es.length / 2 ^ i % 2 = 1 →
    dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) (leaves K (dgOf g (.ofNat (a + bw bVault))) (wAt g (.ofNat (a + bw bSeq))) es) i (es.length / 2 ^ i - 1)

section
open Settle
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {n d : Nat} {g m m' : GuestMem}

/-- Where the root is computed. -/
def exitsW : List (Nat × Nat) := [(slices, 192), (nameAt 1, 8), (zRoot, 32), (zNul, 32), (yI, 8), (yLeft, 8), (yFound, 8)]

def nodeStm (a b out : E) : Stm := slicesOf [(lit (nameAt 1), 8), (a, 32), (b, 32)] ++ .sys sysKeccak [lit slices, 3, out]

theorem node_over (T : Tidy S) (H : Hashes S K) (F : Flat m) (nm : wd m (nameAt 1) = some (word "SSQENOD1")) {a b : E} {pa pb out : Nat} (ho : out < 2 ^ 60)
    (ha : ∀ q, Keeps [(slices, 192)] m q → a.val q = some (.ofNat pa)) (hb : ∀ q, Keeps [(slices, 192)] m q → b.val q = some (.ofNat pb)) (sa : pa + 32 < 2 ^ 60) (sb : pb + 32 < 2 ^ 60)
    (oa : Off [(slices, 192)] pa 32) (ob : Off [(slices, 192)] pb 32) (h : (nodeStm a b (lit out)).eval S statements (n + 1) d m = .ok m') :
    dgOf m' (.ofNat out) = nodeH K (dgOf m (.ofNat pa)) (dgOf m (.ofNat pb)) ∧ Keeps [(slices, 192), (out, 32)] m m' := by
  obtain ⟨u, h1, h2⟩ := Res.bind_ok (show ((slicesOf [(lit (nameAt 1), 8), (a, 32), (b, 32)]).eval S statements (n + 1) d m).bind (fun g => (Stm.sys sysKeccak [lit slices, lit 3, lit out]).eval S statements (n + 1) d g) = .ok m' from h)
  obtain ⟨k, w, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 1), 8), (.ofNat pa, 32), (.ofNat pb, 32)] rfl (by simp) (fun j x y hx hy q kq => by
    match j, hx, hy with
    | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
    | 1, hx, hy => cases hx; cases hy; exact ⟨ha q kq, rfl⟩
    | 2, hx, hy => cases hx; cases hy; exact ⟨hb q kq, rfl⟩
    | j + 3, hx, hy => simp at hx) m u (.refl F) h1
  obtain ⟨e, k2⟩ := keccak_ok T H k.flat (out := out) ho (fun i x hx => by simpa using w i x hx) (k := 3) rfl h2
  refine ⟨?_, (k.mono (by simp)).trans (k2.mono (by simp))⟩
  rw [e]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl, bytes_word, wAt_load k.flat (show wd u (nameAt 1) = _ by rw [k.wd F (by decide) (by decide)]; exact nm),
    bytes_dg, bytes_dg, k.dg (by rw [lit_toNat (by omega)]; exact oa) (by rw [lit_toNat (by omega)]; omega), k.dg (by rw [lit_toNat (by omega)]; exact ob) (by rw [lit_toNat (by omega)]; omega)]
  simp only [nodeH, List.append_assoc]; rfl

/-- After `i` levels: `c` exits, of the leaves `f`. -/
structure Rising (K : List UInt8 → Nat → UInt64) (g m : GuestMem) (a c : Nat) (f : Nat → Dg) (i : Nat) : Prop where
  keeps : Keeps exitsW g m
  name : wd m (nameAt 1) = some (word "SSQENOD1")
  check : wd m yCheck = some (.ofNat a)
  level : wd m yI = some (.ofNat i)
  left : wd m yLeft = some (.ofNat (c / 2 ^ i))
  root : dgOf m (.ofNat zRoot) = lev (nodeH K) f i (c / 2 ^ i)
  nul : dgOf m (.ofNat zNul) = nul (nodeH K) i

def frontE (e : E) : E := check + lit (bw bFrontier) + .bin .lsh e 5
def riseStm : Stm := .all [
  put yFound (.bin .and (at_ yLeft) 1),
  .unless (Kit.ne (at_ yFound) 1) <| nodeStm (frontE (at_ yI)) (lit zRoot) (lit zRoot),
  .unless (Kit.ne (at_ yFound) 0) <| nodeStm (lit zRoot) (lit zNul) (lit zRoot),
  nodeStm (lit zNul) (lit zNul) (lit zNul), put yLeft (.bin .rsh (at_ yLeft) 1), put yI (at_ yI + 1)]

theorem odd_half {x : Nat} (q : x % 2 = 1) : 2 * (x / 2) = x - 1 ∧ x - 1 + 1 = x := by omega

theorem rise_ok (T : Tidy S) (H : Hashes S K) {a c i : Nat} {f : Nat → Dg} (ha : input ≤ a ∧ a < 2 ^ 41) (hc : c ≤ 256) (hi : i < 8) (z : ∀ j, c ≤ j → f j = Dg.zero)
    (front : c / 2 ^ i % 2 = 1 → dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) f i (c / 2 ^ i - 1)) (I : Rising K g m a c f i)
    (h : riseStm.eval S statements (n + 1) d m = .ok m') : Rising K g m' a c f (i + 1) := by
  have i0 : input = 17179869184 := rfl
  have cb : bw bFrontier = 824 := rfl
  have small : c / 2 ^ i ≤ 256 := Nat.le_trans (Nat.div_le_self _ _) hc
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h6⟩ := all_ok h
  obtain ⟨v, hv, w1, k1⟩ := put_word (by decide) I.keeps.flat h1
  have hv : v = .ofNat (c / 2 ^ i % 2) := by
    have : some (UInt64.ofNat (c / 2 ^ i) &&& 1) = some v := by rw [← hv]; show _ = ((at_ yLeft).val m).bind fun a => some (a &&& 1); rw [at_val, I.left]; rfl
    rw [← Option.some.inj this]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, lit_toNat (by omega), lit_toNat (by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  subst hv
  have F1 := k1.flat
  have oneV : ∀ {x : GuestMem} (z : Nat), wd x yFound = some (.ofNat (c / 2 ^ i % 2)) → z < 2 → ∀ {b}, (Kit.ne (at_ yFound) (.lit (.ofNat z))).val x = some b → b = (c / 2 ^ i % 2 != z) := fun {x} z e hz b h => by
    simp only [Test.val, Kit.ne, at_val, e, E.val, Option.bind_some, Option.map_some, Option.some.injEq, evalJcc64] at h
    rw [← h]
    rcases (by omega : c / 2 ^ i % 2 = 0 ∨ c / 2 ^ i % 2 = 1) with q | q <;> rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> rw [q] <;> decide
  have c1 : wd m1 yCheck = some (.ofNat a) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.check
  have l1 : wd m1 yI = some (.ofNat i) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.level
  have f1 : wd m1 yLeft = some (.ofNat (c / 2 ^ i)) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.left
  have n1 : wd m1 (nameAt 1) = some (word "SSQENOD1") := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.name
  have r1 : dgOf m1 (.ofNat zRoot) = dgOf m (.ofNat zRoot) := k1.dg (by decide) (by decide)
  have u1 : dgOf m1 (.ofNat zNul) = dgOf m (.ofNat zNul) := k1.dg (by decide) (by decide)
  have K1 : Keeps exitsW g m1 := I.keeps.trans (k1.mono (by decide))
  have half : c / 2 ^ (i + 1) = c / 2 ^ i / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have fr : ∀ q, Keeps [(slices, 192)] m1 q → (frontE (at_ yI)).val q = some (.ofNat (a + (bw bFrontier + 32 * i))) := fun q k => by
    show ((((at_ yCheck).val q).bind fun x => some (x + .ofNat (bw bFrontier))).bind fun x => (((at_ yI).val q).bind fun y => some (y <<< ((5 : UInt64) &&& 63))).map (x + ·)) = _
    rw [at_val, at_val, k.wd F1 (by decide) (by decide), k.wd F1 (by decide) (by decide), c1, l1]
    have : UInt64.ofNat i <<< ((5 : UInt64) &&& 63) = .ofNat (32 * i) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega
    simp only [Option.bind_some, Option.map_some, this, ofNat_add, Nat.add_assoc]
  have far : ∀ {W : List (Nat × Nat)} {p : Nat}, (∀ w ∈ W, w.1 + w.2 ≤ input) → input ≤ p → Off W p 32 := fun hW hp w hw => .inr (Nat.le_trans (hW w hw) hp)
  -- One of the two nodes.
  have mid : Keeps [(slices, 192), (zRoot, 32)] m1 m3 ∧ dgOf m3 (.ofNat zRoot) = lev (nodeH K) f (i + 1) (c / 2 ^ (i + 1)) := by
    rcases (by omega : c / 2 ^ i % 2 = 0 ∨ c / 2 ^ i % 2 = 1) with q | q
    · rcases unless_ok h2 with ⟨-, e2⟩ | ⟨t, -⟩
      · rw [e2] at h3
        rcases unless_ok h3 with ⟨t, -⟩ | ⟨-, h3⟩
        · have := oneV 0 w1 (by decide) t; rw [q] at this; cases this
        obtain ⟨e, k⟩ := node_over (pa := zRoot) (pb := zNul) T H F1 n1 (by decide) (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by decide) h3
        refine ⟨k, ?_⟩
        rw [e, r1, u1, I.root, I.nul, half]
        show _ = nodeH K _ _
        rw [show 2 * (c / 2 ^ i / 2) = c / 2 ^ i by omega, lev_nul z i (c / 2 ^ i + 1) (Nat.le_of_lt (by have := Nat.lt_div_mul_add (a := c) (b := 2 ^ i) (Nat.two_pow_pos i); rw [Nat.add_mul, Nat.one_mul]; exact this))]
      · have := oneV 1 w1 (by decide) t; rw [q] at this; cases this
    · rcases unless_ok h2 with ⟨t, -⟩ | ⟨-, h2⟩
      · have := oneV 1 w1 (by decide) t; rw [q] at this; cases this
      obtain ⟨e, k⟩ := node_over (pa := a + (bw bFrontier + 32 * i)) (pb := zRoot) T H F1 n1 (by decide) fr (fun _ _ => rfl) (by omega) (by decide) (far (by decide) (by omega)) (by decide) h2
      have w2 : wd m2 yFound = some (.ofNat (c / 2 ^ i % 2)) := by rw [k.wd F1 (by decide) (by decide)]; exact w1
      rcases unless_ok h3 with ⟨-, e3⟩ | ⟨t, -⟩
      · rw [e3]
        refine ⟨k, ?_⟩
        rw [e, r1, I.root, half, K1.dg (by rw [lit_toNat (by omega)]; exact far (by decide) (by omega)) (by rw [lit_toNat (by omega)]; omega), front q]
        show _ = nodeH K _ _
        rw [(odd_half q).1, (odd_half q).2]
      · have := oneV 0 w2 (by decide) t; rw [q] at this; cases this
  obtain ⟨k3, r3⟩ := mid
  have F3 := k3.flat
  obtain ⟨e4, k4⟩ := node_over (pa := zNul) (pb := zNul) T H F3 (by rw [k3.wd F1 (by decide) (by decide)]; exact n1) (by decide) (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by decide) h4
  obtain ⟨v, hv, w5, k5⟩ := put_word (by decide) k4.flat h5
  have hv : v = .ofNat (c / 2 ^ (i + 1)) := by
    have : some (UInt64.ofNat (c / 2 ^ i) >>> ((1 : UInt64) &&& 63)) = some v := by
      rw [← hv]; show _ = ((at_ yLeft).val m4).bind fun a => some (a >>> ((1 : UInt64) &&& 63))
      rw [at_val, k4.wd F3 (by decide) (by decide), k3.wd F1 (by decide) (by decide), f1]; rfl
    rw [← Option.some.inj this, half]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, show ((1 : UInt64) &&& 63).toNat % 64 = 1 from by decide, lit_toNat (by omega),
      lit_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) small) (by decide)), Nat.shiftRight_eq_div_pow]
  subst hv
  obtain ⟨v, hv, w6, k6⟩ := put_word (by decide) k5.flat h6
  have hv : v = .ofNat (i + 1) := by
    have : some (UInt64.ofNat i + 1) = some v := by
      rw [← hv]; show _ = ((at_ yI).val m5).bind fun a => some (a + 1)
      rw [at_val, k5.wd k4.flat (by decide) (by decide), k4.wd F3 (by decide) (by decide), k3.wd F1 (by decide) (by decide), l1]; rfl
    rw [← Option.some.inj this, show (1 : UInt64) = .ofNat 1 from rfl, ofNat_add]
  subst hv
  refine ⟨(((K1.trans (k3.mono (by decide))).trans (k4.mono (by decide))).trans (k5.mono (by decide))).trans (k6.mono (by decide)), ?_, ?_, w6, ?_, ?_, ?_⟩
  · rw [k6.wd k5.flat (by decide) (by decide), k5.wd k4.flat (by decide) (by decide), k4.wd F3 (by decide) (by decide), k3.wd F1 (by decide) (by decide)]; exact n1
  · rw [k6.wd k5.flat (by decide) (by decide), k5.wd k4.flat (by decide) (by decide), k4.wd F3 (by decide) (by decide), k3.wd F1 (by decide) (by decide)]; exact c1
  · rw [k6.wd k5.flat (by decide) (by decide)]; exact w5
  · rw [k6.dg (by decide) (by decide), k5.dg (by decide) (by decide), k4.dg (by decide) (by decide)]; exact r3
  · rw [k6.dg (by decide) (by decide), k5.dg (by decide) (by decide), e4, k3.dg (by decide) (by decide), u1, I.nul]; rfl

theorem rises_ok (T : Tidy S) (H : Hashes S K) (F : Flat g) {a c : Nat} {f : Nat → Dg} (ha : input ≤ a ∧ a < 2 ^ 41) (hc : c ≤ 256) (z : ∀ j, c ≤ j → f j = Dg.zero)
    (front : ∀ i, i < 8 → c / 2 ^ i % 2 = 1 → dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) f i (c / 2 ^ i - 1)) : ∀ (n d i : Nat) {m : GuestMem}, i < 8 → Rising K g m a c f i →
    (Stm.loop riseStm (Kit.lt (at_ yI) 8)).eval S statements n d m = .ok m' → Rising K g m' a c f 8
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, d, i, m, hi, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have J := rise_ok T H ha hc hi z (front i hi) I h1
    have tv : (Kit.lt (at_ yI) 8).val u = some (decide (i + 1 < 8)) := by
      simp only [Test.val, Kit.lt, at_val, J.level, Option.bind_some]
      exact congrArg some (decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega)]; exact Iff.rfl))
    rw [tv] at h2
    by_cases q : i + 1 < 8
    · rw [decide_eq_true q] at h2; exact rises_ok T H F ha hc z front n d (i + 1) q J h2
    · rw [decide_eq_false q] at h2; cases h2
      rwa [show i + 1 = 8 by omega] at J

/-- Four words from the input to a place of the heap. -/
theorem copied_ok {out : Nat} {e : E} {b oe : Nat} (F : Flat m) (hp : heap ≤ out ∧ out + 32 ≤ input) (he : ∀ q, Keeps [(out, 32)] m q → e.val q = some (.ofNat b)) (hb : input ≤ b ∧ b < 2 ^ 41) (ho : oe + 32 < 32768)
    (h : (copy 32 (lit out) e 0 oe).eval S statements (n + 1) d m = .ok m') : dgOf m' (.ofNat out) = dgOf m (.ofNat (b + oe)) ∧ Keeps [(out, 32)] m m' := by
  have i0 : input = 17179869184 := rfl
  rw [copy32] at h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have one : ∀ {x y : GuestMem} (i : Nat), i < 4 → Keeps [(out, 32)] m x → (Stm.st .b8 (lit out) (0 + 8 * i) (.ld .b8 e (oe + 8 * i))).eval S statements (n + 1) d x = .ok y →
      wAt y (.ofNat out + .ofNat (8 * i)) = wAt m (.ofNat (b + oe) + .ofNat (8 * i)) ∧ Keeps [(out + 8 * i, 8)] x y := fun {x y} i hi kx e' => by
    obtain ⟨v, hv, l, k⟩ := put_ok kx.flat e'
    rw [off_nat (by omega), ofNat_add, Nat.zero_add] at l k
    rw [lit_toNat (by omega)] at k
    refine ⟨?_, k⟩
    have hv : x.load .b8 (.ofNat (b + oe + 8 * i)) = some v := by
      rw [← hv]; show _ = ((e.val x).bind fun a => x.load .b8 (a + off (.ofNat (oe + 8 * i))))
      rw [he x kx]; show _ = x.load .b8 (.ofNat b + off (.ofNat (oe + 8 * i))); rw [off_nat (by omega), ofNat_add, Nat.add_assoc]
    rw [kx.load F (fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; exact .inr (by dsimp only; omega))] at hv
    rw [ofNat_add, ofNat_add, wAt_load k.flat l, wAt_load F hv]
  have wide : ∀ {x y : GuestMem} {i : Nat}, i < 4 → Keeps [(out + 8 * i, 8)] x y → Keeps [(out, 32)] x y := fun hi k => k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; dsimp only; omega⟩
  obtain ⟨a0, k0⟩ := one 0 (by decide) (.refl F) h1
  have K0 := wide (i := 0) (by decide) k0
  obtain ⟨a1, k1⟩ := one 1 (by decide) K0 h2
  have K1 := K0.trans (wide (by decide) k1)
  obtain ⟨a2, k2⟩ := one 2 (by decide) K1 h3
  have K2 := K1.trans (wide (by decide) k2)
  obtain ⟨a3, k3⟩ := one 3 (by decide) K2 h4
  refine ⟨?_, K2.trans (wide (by decide) k3)⟩
  have still : ∀ {x y : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Keeps [(out + 8 * j, 8)] x y → wAt y (.ofNat out + .ofNat (8 * i)) = wAt x (.ofNat out + .ofNat (8 * i)) := fun {x y i j} hi hj ne k => by
    have := k.bytes (a := .ofNat out + .ofNat (8 * i)) (n := 8) (fun w hw => by cases List.mem_singleton.1 hw; rw [ofNat_add, lit_toNat (by omega)]; dsimp only; omega) (by rw [ofNat_add, lit_toNat (by omega)]; omega)
    rw [bytes_word, bytes_word] at this; exact leB_inj this
  refine Life.dg4_congr fun i hi => ?_
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [still (by decide) (by decide) (by decide) k3, still (by decide) (by decide) (by decide) k2, still (by decide) (by decide) (by decide) k1]; exact a0
  · rw [still (by decide) (by decide) (by decide) k3, still (by decide) (by decide) (by decide) k2]; exact a1
  · rw [still (by decide) (by decide) (by decide) k3]; exact a2
  · exact a3

/-- **The root that the settlement computes is that of the tree over the exits.** -/
theorem exitsRoot_ok (T : Tidy S) (H : Hashes S K) (F : Flat g) {a c : Nat} {f : Nat → Dg} (ha : input ≤ a ∧ a < 2 ^ 41) (hc : c ≤ 256) (z : ∀ j, c ≤ j → f j = Dg.zero)
    (front : ∀ i, i ≤ 8 → c / 2 ^ i % 2 = 1 → dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) f i (c / 2 ^ i - 1)) (hy : wd g yCheck = some (.ofNat a)) (hn : wd g (a + bw bCount) = some (.ofNat c))
    (h : exitsRoot.eval S statements (n + 1) d g = .ok m') : Keeps exitsW g m' ∧ dgOf m' (.ofNat zRoot) = treeRoot (nodeH K) 8 f := by
  have i0 : input = 17179869184 := rfl
  have cc : bw bCount = 808 := rfl
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨m6, h6, h7⟩ := all_ok h
  obtain ⟨z1, k1⟩ := zeros_ok (p := zRoot) (by decide) F h1
  obtain ⟨z2, k2⟩ := zeros_ok (p := zNul) (by decide) k1.flat h2
  obtain ⟨v, hv, w3, k3⟩ := put_word (by decide) k2.flat h3
  cases hv
  obtain ⟨v, hv, w4, k4⟩ := put_word (by decide) k3.flat h4
  cases hv
  have K4_ : Keeps exitsW g m4 := (((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))).trans (k4.mono (by decide))
  have y4 : wd m4 yCheck = some (.ofNat a) := by rw [K4_.wd F (by decide) (by decide)]; exact hy
  obtain ⟨v, hv, w5, k5⟩ := put_word (by decide) k4.flat h5
  have far : ∀ {W : List (Nat × Nat)} {p k : Nat}, (∀ w ∈ W, w.1 + w.2 ≤ input) → input ≤ p → Off W p k := fun hW hp w hw => .inr (Nat.le_trans (hW w hw) hp)
  have hv : v = .ofNat c := by
    rw [w8, show check = at_ yCheck from rfl, ld_at y4, off_nat (by decide), ofNat_add] at hv
    have : wd m4 (a + bw bCount) = some v := hv
    rw [K4_.wd F (by omega) (far (by decide) (by omega)), hn] at this; exact (Option.some.inj this).symm
  subst hv
  have K5 := K4_.trans (k5.mono (W' := exitsW) (by decide))
  have dz : ∀ {x : GuestMem} {p : Nat}, Flat x → p < 2 ^ 41 → (∀ i, i < 4 → wd x (p + 8 * i) = some 0) → dgOf x (.ofNat p) = Dg.zero := fun Fx _ h => (dgOf_load Fx (x := fun _ => 0) fun i hi => by rw [ofNat_add]; exact h i hi).trans rfl
  have r5 : dgOf m5 (.ofNat zRoot) = Dg.zero := by
    rw [k5.dg (by decide) (by decide), k4.dg (by decide) (by decide), k3.dg (by decide) (by decide), k2.dg (by decide) (by decide)]; exact dz k1.flat (by decide) z1
  have u5 : dgOf m5 (.ofNat zNul) = Dg.zero := by
    rw [k5.dg (by decide) (by decide), k4.dg (by decide) (by decide), k3.dg (by decide) (by decide)]; exact dz k2.flat (by decide) z2
  have tv : ∀ {x : GuestMem}, wd x yLeft = some (.ofNat c) → (Kit.ne (at_ yLeft) 256).val x = some (c != 256) ∧ (Kit.eq (at_ yLeft) 256).val x = some (c == 256) := fun {x} e => by
    simp only [Test.val, Kit.ne, Kit.eq, at_val, e, Option.bind_some]
    have : UInt64.ofNat c = 256 ↔ c = 256 := ⟨fun h => by have := congrArg UInt64.toNat h; rw [lit_toNat (by omega)] at this; exact this, fun h => by rw [h]; rfl⟩
    refine ⟨?_, ?_⟩
    · show some (UInt64.ofNat c != 256) = _
      by_cases q : c = 256
      · subst q; rfl
      · have : UInt64.ofNat c ≠ 256 := fun h => q (this.1 h)
        rw [show (UInt64.ofNat c != 256) = true from bne_iff_ne.mpr this, show (c != 256) = true from bne_iff_ne.mpr q]
    · show some (UInt64.ofNat c == 256) = _
      by_cases q : c = 256
      · subst q; rfl
      · have : UInt64.ofNat c ≠ 256 := fun h => q (this.1 h)
        rw [show (UInt64.ofNat c == 256) = false from beq_eq_false_iff_ne.mpr this, show (c == 256) = false from beq_eq_false_iff_ne.mpr q]
  rw [tree_lev]
  by_cases q : c = 256
  · rcases unless_ok h6 with ⟨t, -⟩ | ⟨-, h6⟩
    · rw [(tv w5).1, q] at t; cases t
    have y5 : ∀ x, Keeps [(zRoot, 32)] m5 x → check.val x = some (.ofNat a) := fun x k => by
      rw [show check = at_ yCheck from rfl, at_val, k.wd K5.flat (by decide) (by decide), k5.wd k4.flat (by decide) (by decide)]; exact y4
    obtain ⟨e, k6⟩ := copied_ok K5.flat (by decide) y5 ha (by decide) h6
    have w6 : wd m6 yLeft = some (.ofNat c) := by rw [k6.wd K5.flat (by decide) (by decide)]; exact w5
    rcases unless_ok h7 with ⟨-, e7⟩ | ⟨t, -⟩
    · rw [e7]
      refine ⟨K5.trans (k6.mono (by decide)), ?_⟩
      have cf : bw (bFrontier + 32) = 1080 := rfl
      rw [e, K5.dg (by rw [lit_toNat (by omega)]; exact far (by decide) (by omega)) (by rw [lit_toNat (by omega)]; omega)]
      have := front 8 (Nat.le_refl _) (by rw [q])
      rw [q] at this; exact this
    · rw [(tv w6).2, q] at t; cases t
  · rcases unless_ok h6 with ⟨-, e6⟩ | ⟨t, -⟩
    · rw [e6] at h7
      rcases unless_ok h7 with ⟨t, -⟩ | ⟨-, h7⟩
      · rw [(tv w5).2] at t; simp [q] at t
      have J := rises_ok T H F ha hc z (fun i hi => front i (Nat.le_of_lt hi)) _ _ 0 (by decide)
        ⟨K5, by rw [k5.wd k4.flat (by decide) (by decide), k4.wd k3.flat (by decide) (by decide)]; exact w3, by rw [k5.wd k4.flat (by decide) (by decide)]; exact y4,
          by rw [k5.wd k4.flat (by decide) (by decide)]; exact w4, by rw [Nat.pow_zero, Nat.div_one]; exact w5, by rw [r5, Nat.pow_zero, Nat.div_one]; exact (z c (Nat.le_refl _)).symm, u5⟩ h7
      refine ⟨J.keeps, ?_⟩
      rw [J.root, show c / 2 ^ 8 = 0 by omega]
    · rw [(tv w5).1] at t; simp [q] at t
end

namespace Settle
open Life (was)

/-! ## The settlement's words -/

/-- A word of the header, and one of the check. -/
def hd (o : Nat) : V := .old .b8 rData o
def ck (o : Nat) : V := .old .b8 8 o

/-- The number of the last entry that is taken. -/
def lastV : V := .bin .sub (hd hInbox) (.lit 1)
/-- What the address of a batch's record is found from. -/
def batchWs : List (Nat × V) := [(nameAt 0, .lit (word "SSQBATCH")), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr 2 aKey), (slices + 24, .lit 32), (slices + 32, .ptr 2 (aData + vSeq)), (slices + 40, .lit 8)]
/-- The vault's words that a settlement writes anew. -/
def moved_ : List Nat := [vInbox, vTaken, vExited, vSettled, vState, vState + 8, vState + 16, vState + 24]

theorem gone_none {m : List Nat} : ∀ {l : List (Dg × Nat)} {i : Nat}, (∀ j ∈ m, j < i) → gone l i m = 0
  | [], _, _ => rfl
  | e :: l, i, h => by
    simp only [gone, gone_none (l := l) (i := i + 1) fun j hj => Nat.lt_succ_of_lt (h j hj), ite_eq_right (fun x : i ∈ m => Nat.lt_irrefl _ (h i x))]

/-- The port after a batch that took entries in up to `inbox`, with the exits `es` and the state `root`, in slot `now`. -/
def settledPort (P : Port) (inbox : Nat) (es : List Exit) (root : Dg) (now : Nat) : Port :=
  ⟨{ P.v with inbox := inbox, exits := P.v.exits ++ Life.flows es, root := root, settledAt := now }, P.sent, P.window, P.gap⟩

/-- The port whose entries wait `more` slots longer than its own window says. -/
def patient (P : Port) (more : Nat) : Port := ⟨P.v, P.sent, P.window + more, P.gap⟩

#assert_std_axioms runs_foot exitsRoot_ok gone_none
end Settle

end SolanaLift.Vault

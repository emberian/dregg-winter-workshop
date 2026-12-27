-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.AlpenglowOpening

/-!
# From five shreds to the BlockId

`tree_wp`: the call data holds the BlockId tree's levels, 20 bytes a node, the first the FEC sets' roots and the parent's
leaf, and the two loops of `treeC` recompute every node of every upper level from the level below. Going on, the last
hash is `upRoot` of the leaves. `open_wp`: the five shreds, the tree, the footer and the final tick; going on, some
witness `w` has `AlpenglowBlock.opens slot version block w = some o`, and the bank hash read is `o.bank`.
-/

namespace Dreggference.Evm.AlpenglowOpening
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.Erc8551.Verifier (swapE)
open Dreggference.Evm.P3OrdinaryRun (toNat_append)
open Solana.AlpenglowBlock (Packet Witness Opening nodePrefix tr pair packet upLevel upRoot
  link linkPreimage leaves fields opens le16At byteAt leNat maxFecSets nodePrefix_length sha256_length pair_length upLevel_length)
open PanZk.Solana (leBytes leBytes_length)
open Dsig.Sha256 (sha256)
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop} {L : List Nat}

/-! ## One level of the tree -/

/-- The left and right child of node `j`. -/
def kids (l : List Bytes) (j : Nat) : Bytes × Bytes :=
  (l.getD (2 * j) [], if 2 * j + 1 < l.length then l.getD (2 * j + 1) [] else l.getD (2 * j) [])

theorem upLevel_get : ∀ (l : List Bytes) (j : Nat), j < (l.length + 1) / 2 → (upLevel l)[j]? = some (pair (kids l j).1 (kids l j).2)
  | [], j, h => by simp at h
  | [a], j, h => by
    obtain rfl : j = 0 := by simp at h; omega
    rfl
  | a :: b :: t, 0, _ => by simp [upLevel, kids]
  | a :: b :: t, j + 1, h => by
    have := upLevel_get t j (by simp at h; omega)
    rw [upLevel, List.getElem?_cons_succ, this]
    have e1 : (a :: b :: t).getD (2 * (j + 1)) [] = t.getD (2 * j) [] := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; rfl
    have e2 : (a :: b :: t).getD (2 * (j + 1) + 1) [] = t.getD (2 * j + 1) [] := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega]; rfl
    have e3 : (2 * (j + 1) + 1 < (a :: b :: t).length) ↔ (2 * j + 1 < t.length) := by simp only [List.length_cons]; omega
    simp only [kids, e1, e2, e3]

/-- The nodes of the level `l`, cut to 20 bytes, are the call data's from `a` on. -/
def Shown (ctx : CallContext) (a : Nat) (l : List Bytes) (n : Nat) : Prop := ∀ i, i < n → cdRange ctx (a + 20 * i) 20 = tr (l.getD i [])

theorem ev_mul (a b : Exp) (σ : St) : (a * b).ev ctx σ = a.ev ctx σ * b.ev ctx σ % 2 ^ 256 := rfl

/-- Node `v 37` of the level above the `v 36` nodes at `v 35`. -/
def nodeC : Cmd := .block [
  .raw 2 [const nodePrefix, .data 20 (v 35 + .lit 40 * v 37),
    .data 20 (v 35 + (.lit 40 * v 37 + .lit 20 * lt (.lit 2 * v 37 + .lit 1) (v 36)))] [38] 10,
  .require (eq (cdN (v 35 + .lit 20 * (v 36 + v 37)) 20) (shr (v 38) 96)) 30,
  .set 37 (v 37 + .lit 1)]

/-- One level after another, until a level has one node. -/
def treeC : Cmd := .loop (lt (.lit 1) (v 36)) (.block [
  .set 37 (.lit 0),
  .loop (lt (v 37) (shr (v 36 + .lit 1) 1)) nodeC,
  .set 35 (v 35 + .lit 20 * v 36),
  .set 36 (shr (v 36 + .lit 1) 1)])

theorem top20 {b : Bytes} (h : b.length = 32) : Bytes.toNat b / 2 ^ 96 = Bytes.toNat (tr b) := by
  have e : b = b.take 20 ++ b.drop 20 := (List.take_append_drop 20 b).symm
  have hd : (b.drop 20).length = 12 := by rw [List.length_drop, h]
  have lt := num_lt hd
  conv => lhs; rw [e, toNat_append, hd]
  show _ = Bytes.toNat (b.take 20)
  omega

theorem node_wp {σ : St} (nat : Natives ctx L σ.w) (h2 : 2 ∈ L) {a n j : Nat} {l : List Bytes} (ha : a < 2 ^ 65) (hn : n < 2 ^ 32)
    (hl : l.length = n) (h35 : σ.v 35 = a) (h36 : σ.v 36 = n) (h37 : σ.v 37 = j) (hj : j < (n + 1) / 2) (sh : Shown ctx a l n)
    {Q : St → Prop} (h : ∀ x, (upLevel l)[j]? = some x → x.length = 32 → cdRange ctx (a + 20 * n + 20 * j) 20 = tr x →
      Q ((σ.set 38 (Bytes.toNat x)).set 37 (j + 1))) : wp ctx Z True nodeC Q σ := by
  simp only [nodeC, Cmd.block]
  have m1 : (Exp.lit 40 * v 37).ev ctx σ = 40 * j := by rw [ev_mul, ev_lit, ev_v, h37]; omega
  have bit : (lt (.lit 2 * v 37 + .lit 1) (v 36)).ev ctx σ = if 2 * j + 1 < n then 1 else 0 := by
    rw [ev_lt, ev_add, ev_mul, ev_lit, ev_lit, ev_v, ev_v, h37, h36,
      show (2 % 2 ^ 256 * j % 2 ^ 256 + 1 % 2 ^ 256) % 2 ^ 256 = 2 * j + 1 by omega]
  have e1 : (v 35 + .lit 40 * v 37).ev ctx σ = a + 20 * (2 * j) := by rw [ev_add, m1, ev_v, h35]; omega
  have e2 : (v 35 + (.lit 40 * v 37 + .lit 20 * lt (.lit 2 * v 37 + .lit 1) (v 36))).ev ctx σ =
      a + 20 * (if 2 * j + 1 < n then 2 * j + 1 else 2 * j) := by
    rw [ev_add, ev_add, m1, ev_mul, bit, ev_v, h35, ev_lit]
    split <;> omega
  have hin : rawInput ctx σ [const nodePrefix, .data 20 (v 35 + .lit 40 * v 37),
      .data 20 (v 35 + (.lit 40 * v 37 + .lit 20 * lt (.lit 2 * v 37 + .lit 1) (v 36)))] =
      nodePrefix ++ tr (kids l j).1 ++ tr (kids l j).2 := by
    rw [raw_cons, raw_cons, raw_cons, raw_nil, const_ev (by decide), data_ev 20 e1, data_ev 20 e2, sh _ (by omega), sh _ (by split <;> omega),
      List.append_nil, List.append_assoc]
    simp only [kids, hl]
    split <;> rfl
  have len : (nodePrefix ++ tr (kids l j).1 ++ tr (kids l j).2).length < 2 ^ 256 := by
    simp only [List.length_append, nodePrefix_length, tr, List.length_take]; omega
  refine sha_wp nat h2 hin len ?_
  refine wp_req (fun _ => trivial) fun c => ?_
  let x := pair (kids l j).1 (kids l j).2
  have xl : x.length = 32 := pair_length _ _
  have hx : shaN (nodePrefix ++ tr (kids l j).1 ++ tr (kids l j).2) = Bytes.toNat x := rfl
  rw [hx] at c ⊢
  have e3 : (v 35 + .lit 20 * (v 36 + v 37)).ev ctx (σ.set 38 (Bytes.toNat x)) = a + 20 * n + 20 * j := by
    rw [ev_add, ev_mul, ev_add, ev_v, ev_v, ev_v, ev_lit, St.set_v, St.set_v, St.set_v, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), h35, h36, h37]
    omega
  rw [ev_eq, cdN_ev e3 (by decide), ev_shr _ _ (by decide), ev_v, set_same, top20 xl] at c
  have c := bytes_inj (by rw [cdRange_length, tr, List.length_take, xl]; rfl) (bit_ne.mp c)
  have e4 : (v 37 + .lit 1).ev ctx (σ.set 38 (Bytes.toNat x)) = j + 1 := by
    rw [ev_add, ev_v, St.set_v, ite_eq_right (by decide), h37, ev_lit]; omega
  refine wp_put e4 ?_
  exact h x (upLevel_get l j (by rw [hl]; exact hj)) xl c

/-- **The loops go on only when the last node is the root over the first level.** -/
theorem tree_wp {σ : St} (nat : Natives ctx L σ.w) (h2 : 2 ∈ L) {a0 n0 : Nat} {l0 : List Bytes} (ha : a0 < 2 ^ 64) (hn : 2 ≤ n0) (hn' : n0 < 2 ^ 32)
    (hl : l0.length = n0) (h35 : σ.v 35 = a0) (h36 : σ.v 36 = n0) (sh : Shown ctx a0 l0 n0) {Q : St → Prop}
    (h : ∀ τ, Same [35, 36, 37, 38] σ τ → τ.v 38 = Bytes.toNat (upRoot l0) → (upRoot l0).length = 32 → Q τ) :
    wp ctx Z True treeC Q σ := by
  unfold treeC
  refine wp_loop (fun τ => ∃ a n l, Same [35, 36, 37, 38] σ τ ∧ τ.v 35 = a ∧ τ.v 36 = n ∧ l.length = n ∧ 1 ≤ n ∧ n ≤ n0 ∧ a + 60 * n ≤ a0 + 60 * n0 ∧
      Shown ctx a l n ∧ upRoot l = upRoot l0 ∧ (n = 1 → τ.v 38 = Bytes.toNat (l.getD 0 []) ∧ (l.getD 0 []).length = 32))
    ⟨a0, n0, l0, Same.refl _ _, h35, h36, hl, by omega, Nat.le_refl _, Nat.le_refl _, sh, rfl, fun e => by omega⟩ ?_ ?_
  · rintro τ ⟨a, n, l, sm, t35, t36, tl, n1, n2, bd, ts, tr0, -⟩ c
    rw [ev_lt, ev_lit, ev_v, t36] at c
    have c : 1 < n := bit_ne.mp c
    have nat' : Natives ctx L τ.w := by rw [sm.1]; exact nat
    have half : ∀ υ : St, υ.v 36 = n → (shr (v 36 + .lit 1) 1).ev ctx υ = (n + 1) / 2 := by
      intro υ hυ; rw [ev_shr _ _ (by decide), ev_add, ev_v, hυ, ev_lit]; omega
    simp only [Cmd.block]
    refine wp_set fun z hz => ?_
    obtain rfl : z = 0 := hz
    refine wp_seq (wp_loop (fun υ => ∃ j, Same [35, 36, 37, 38] τ υ ∧ υ.v 35 = a ∧ υ.v 36 = n ∧ υ.v 37 = j ∧ j ≤ (n + 1) / 2 ∧
        (∀ i, i < j → ∃ x, (upLevel l)[i]? = some x ∧ x.length = 32 ∧ cdRange ctx (a + 20 * n + 20 * i) 20 = tr x ∧ (i + 1 = j → υ.v 38 = Bytes.toNat x)))
      ⟨0, (Same.refl _ τ).set (by decide) _, t35, t36, set_same _ _ _, by omega, fun i hi => by omega⟩ ?_ ?_)
    · rintro υ ⟨j, su, u35, u36, u37, uj, ui⟩ d
      rw [ev_lt, half υ u36, ev_v, u37] at d
      have d := bit_ne.mp d
      refine node_wp (by rw [su.1]; exact nat') h2 (by omega) (by omega) tl u35 u36 u37 d ts fun x hx xl hc => ?_
      refine ⟨j + 1, (su.set (by decide) _).set (by decide) _, u35, u36, set_same _ _ _, by omega, fun i hi => ?_⟩
      by_cases e : i = j
      · subst e
        exact ⟨x, hx, xl, hc, fun _ => by rw [St.set_v, ite_eq_right (by decide)]; exact set_same _ _ _⟩
      · obtain ⟨y, y1, y2, y3, -⟩ := ui i (by omega)
        exact ⟨y, y1, y2, y3, fun e' => by omega⟩
    · rintro υ ⟨j, su, u35, u36, u37, uj, ui⟩ d
      rw [ev_lt, half υ u36, ev_v, u37] at d
      have d := bit_eq.mp d
      obtain rfl : j = (n + 1) / 2 := by omega
      have e1 : (v 35 + .lit 20 * v 36).ev ctx υ = a + 20 * n := by rw [ev_add, ev_mul, ev_v, ev_v, u35, u36, ev_lit]; omega
      have e2 : (shr (v 36 + .lit 1) 1).ev ctx (υ.set 35 (a + 20 * n)) = (n + 1) / 2 :=
        half _ (by rw [St.set_v, ite_eq_right (by decide)]; exact u36)
      refine wp_set fun x hx => ?_
      obtain rfl : x = a + 20 * n := hx.trans e1
      refine wp_put e2 ?_
      refine ⟨a + 20 * n, (n + 1) / 2, upLevel l, ((sm.trans su (by decide)).set (by decide) _).set (by decide) _, ?_, set_same _ _ _, ?_,
        by omega, by omega, by omega, fun i hi => ?_, ?_, fun e => ?_⟩
      · rw [St.set_v, ite_eq_right (by decide)]; exact set_same _ _ _
      · rw [upLevel_length, tl]
      · obtain ⟨x, x1, -, x3, -⟩ := ui i hi
        rw [x3, List.getD_eq_getElem?_getD, x1]; rfl
      · rw [← tr0, upRoot.eq_def l]
        simp only [show ¬ l.length ≤ 1 by omega, ↓reduceDIte]
      · obtain ⟨x, x1, x2, -, x4⟩ := ui 0 (by omega)
        have g : (upLevel l).getD 0 [] = x := by rw [List.getD_eq_getElem?_getD, x1]; rfl
        rw [g]
        refine ⟨?_, x2⟩
        rw [St.set_v, ite_eq_right (by decide), St.set_v, ite_eq_right (by decide)]
        exact x4 (by omega)
  · rintro τ ⟨a, n, l, sm, t35, t36, tl, n1, n2, bd, ts, tr0, one⟩ c
    rw [ev_lt, ev_lit, ev_v, t36] at c
    have c := bit_eq.mp c
    obtain rfl : n = 1 := by omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp tl
    have r : upRoot [x] = x := by rw [upRoot.eq_def]; rfl
    rw [r] at tr0
    obtain ⟨o1, o2⟩ := one rfl
    exact h τ sm (by rw [o1, ← tr0]; rfl) (by rw [← tr0]; exact o2)


/-! ## The statements -/

/-- Word `k` of the call data after the selector. -/
def hdr (k : Nat) : Exp := .cd (.lit (4 + 32 * k))
def arg (ctx : CallContext) (k : Nat) : Nat := Bytes.toNat (cdRange ctx (4 + 32 * k) 32)

theorem hdr_ev {k : Nat} (hk : k < 1000) (σ : St) : (hdr k).ev ctx σ = arg ctx k := by
  rw [hdr, ev_cd, ev_lit, Nat.mod_eq_of_lt (by omega)]; rfl

/-- The shred whose offset is word `k`, at index `32 * v 23 + c`. -/
def shredC (version : Nat) (r : Fin 48) (k c f pos : Nat) : List Cmd :=
  [.set 26 (hdr k), .require (lt (v 26) (.lit (2 ^ 64))) 25, .set 27 (.lit 32 * v 23 + .lit c)] ++ packetC version r f pos

/-- The block's opening. Words of the call data: 22 the offset of the BlockId tree's levels, 23 the number `m` of FEC sets before the last
three, 24 to 28 the offsets of the shreds `before`, `first`, `stop`, `tick`, `last`, 29 and 30 the parent's slot and BlockId. The slot is
in `v 1`, its little-endian bytes in `v 3`, the BlockId in `v 2`. The bank hash goes to `v 16`. -/
def openC (version : Nat) : List Cmd :=
  [.set 23 (hdr 23), .require (le (v 23) (.lit 1021)) 31] ++
  (shredC version 28 24 31 0x40 31 ++ (shredC version 29 25 32 0 0 ++ ([.set 33 (v 24)] ++ (shredC version 30 26 63 0x40 31 ++
  (shredC version 31 27 64 0 0 ++ ([.set 34 (v 24)] ++ (shredC version 32 28 95 0xc0 31 ++ [
  .require (eq (v 29) (v 30)) 32,
  .require (eq (v 31) (v 32)) 32,
  .set 40 (hdr 29),
  .require (lt (v 40) (v 1)) 33,
  .raw 2 [numP 8 (swapE (v 40) 0 8), .data 32 (.lit 964), numP 4 (ixLE (v 23 + .lit 3))] [39] 10,
  .set 35 (hdr 22),
  .require (lt (v 35) (.lit (2 ^ 64))) 25,
  .require (eq (cdN (v 35 + .lit 20 * v 23) 20) (shr (v 28) 96)) 34,
  .require (eq (cdN (v 35 + .lit 20 * (v 23 + .lit 1)) 20) (shr (v 29) 96)) 34,
  .require (eq (cdN (v 35 + .lit 20 * (v 23 + .lit 2)) 20) (shr (v 31) 96)) 34,
  .require (eq (cdN (v 35 + .lit 20 * (v 23 + .lit 3)) 20) (shr (v 39) 96)) 34,
  .set 36 (v 23 + .lit 4),
  treeC,
  .require (eq (v 38) (v 2)) 35,
  .set 26 (hdr 25),
  .require (le (.lit 146) (v 33)) 36,
  .require (eq (cdN (at' 26 176) 11) (.lit 0x010000)) 36,
  .require (eq (le16 187 + .lit 101) (v 33)) 36,
  .require (eq (cdN (at' 26 189) 1) (.lit 1)) 36,
  .set 16 (.cd (at' 26 190)),
  .set 26 (hdr 27),
  .require (eq (v 34) (.lit 144)) 37,
  .require (eq (cdN (at' 26 176) 16) (.lit 0x01000000000000000100000000000000)) 37,
  .require (.isz (cdN (at' 26 224) 8)) 37])))))))

theorem shred_wp {version : Nat} {r : Fin 48} (hr : 28 ≤ r.val) {k c f pos m : Nat} (hk : k < 1000) (hf : f < 256) (hc : c < 100) (hp : c % 32 = pos)
    {d : Cmd} {Q : St → Prop} {σ : St} (nat : Natives ctx L σ.w) (h2 : 2 ∈ L) {slot : Nat} (h1 : σ.v 1 = slot)
    (h3 : σ.v 3 = Bytes.toNat (leBytes 8 slot)) (h23 : σ.v 23 = m) (hm : m ≤ 1021)
    (h : ∀ τ root s, Same [24, 26, 27, r.val] σ τ → arg ctx k < 2 ^ 64 → s < 65536 → 88 ≤ s →
      packet slot version (32 * m + c) (some f) (packetAt ctx (arg ctx k) (s - 88)) = some (root, cdRange ctx (arg ctx k + 176) (s - 88)) →
      root.length = 32 → τ.v r = Bytes.toNat root → τ.v 24 = s → wp ctx Z True d Q τ) :
    wp ctx Z True ((shredC version r k c f pos).foldr .seq d) Q σ := by
  have r1 : (1 : Fin 48) ≠ r := fun e => by rw [← e] at hr; exact absurd hr (by decide)
  simp only [shredC, List.cons_append, List.nil_append, List.foldr_cons]
  refine wp_set fun a ha => wp_req (fun _ => trivial) fun c1 => wp_set fun ix hx => ?_
  rw [hdr_ev hk] at ha
  subst ha
  rw [ev_lt, ev_v, set_same, ev_lit] at c1
  have c1 : arg ctx k < 2 ^ 64 := bit_ne.mp c1
  obtain rfl : ix = 32 * m + c := by
    rw [hx, ev_add, ev_mul, ev_v, St.set_v, ite_eq_right (by decide), h23, ev_lit, ev_lit]; omega
  refine packet_wp hr hf (a := arg ctx k) (ix := 32 * m + c) (slot := slot) nat h2 ?_ c1 ?_ ?_ (set_same _ _ _) (by omega) (by omega) fun τ root s sm s1 s2 hpk rl t1 t2 => ?_
  · rw [St.set_v, ite_eq_right (by decide)]; exact set_same _ _ _
  · rw [St.set_v, ite_eq_right (by decide), St.set_v, ite_eq_right (by decide)]; exact h1
  · rw [St.set_v, ite_eq_right (by decide), St.set_v, ite_eq_right (by decide)]; exact h3
  · refine h τ root s ?_ c1 s1 s2 hpk rl t1 t2
    exact (((Same.refl [24, 26, 27, r.val] σ).set (List.mem_cons_of_mem _ List.mem_cons_self) _).set
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _).trans (sm.mono (T := [24, 26, 27, r.val]) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega) fun _ h => h

/-- The words that the opening writes. -/
def openVars : List Nat := [16, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]

theorem fields_of {a b s t ps : Nat} {parent : Bytes} (hs : 146 ≤ s) (ht : t = 144)
    (e1 : Bytes.toNat (cdRange ctx (a + 176) 11) = 0x010000) (e2 : le16At (cdRange ctx (a + 176) (s - 88)) 11 + 101 = s)
    (e3 : Bytes.toNat (cdRange ctx (a + 189) 1) = 1) (e4 : Bytes.toNat (cdRange ctx (b + 176) 16) = 0x01000000000000000100000000000000)
    (e5 : Bytes.toNat (cdRange ctx (b + 224) 8) = 0) :
    fields ps parent (cdRange ctx (a + 176) (s - 88)) (cdRange ctx (b + 176) (t - 88)) =
      some ⟨cdRange ctx (a + 190) 32, cdRange ctx (b + 192) 32, leNat (cdRange ctx (a + 222) 8), ps, parent⟩ := by
  subst ht
  have q1 : (cdRange ctx (a + 176) (s - 88)).take 11 = [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] := by
    rw [take_range (by omega)]; exact bytes_inj (cdRange_length _ _) (e1.trans (by decide))
  have q3 : byteAt (cdRange ctx (a + 176) (s - 88)) 13 = 1 := by rw [byteAt_range (by omega)]; exact e3
  have q4 : cdRange ctx (b + 176) 16 = leBytes 8 1 ++ leBytes 8 1 := bytes_inj (by rw [cdRange_length]; rfl) (e4.trans (by decide))
  rw [show (16 : Nat) = 8 + 8 from rfl, cdRange_split] at q4
  obtain ⟨q4, q5⟩ := List.append_inj q4 (by rw [cdRange_length, leBytes_length])
  have q6 : (cdRange ctx (b + 176) 56).drop 48 = List.replicate 8 0 := by
    rw [drop_range (by decide)]; exact bytes_inj (by rw [cdRange_length]; rfl) (e5.trans (by decide))
  unfold fields
  rw [show 144 - 88 = 56 from rfl, q1, q3, q6, take_range (by omega), q4, sub_range (by omega), q5, sub_range (by omega), sub_range (by omega),
    sub_range (by omega), cdRange_length, cdRange_length]
  have q2 : le16At (cdRange ctx (a + 176) (s - 88)) 11 + 13 = s - 88 := by omega
  simp only [q2, beq_self_eq_true, Bool.and_true, decide_eq_true_eq, show 58 ≤ s - 88 by omega, ite_true]

/-- **Going on past the opening, some witness opens the BlockId**, and its bank hash is in `v 16`. -/
theorem open_wp {version : Nat} {d : Cmd} {Q : St → Prop} {σ : St} (nat : Natives ctx L σ.w) (h2 : 2 ∈ L) {slot : Nat} (h1 : σ.v 1 = slot)
    (hslot : slot < 2 ^ 64) (h3 : σ.v 3 = Bytes.toNat (leBytes 8 slot))
    (h : ∀ τ (block : Bytes) (w : Witness) (o : Opening), Same openVars σ τ → block.length = 32 → Bytes.toNat block = σ.v 2 →
      opens slot version block w = some o → o.bank.length = 32 → τ.v 16 = Bytes.toNat o.bank → wp ctx Z True d Q τ) :
    wp ctx Z True ((openC version).foldr .seq d) Q σ := by
  simp only [openC, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  refine wp_set fun m hm => wp_req (fun _ => trivial) fun c0 => ?_
  rw [ev_le, ev_v, set_same, ev_lit] at c0
  have c0 : m ≤ 1021 := bit_ne.mp c0
  have s0 : Same openVars σ (σ.set 23 m) := (Same.refl _ _).set (by decide) _
  refine shred_wp (by decide) (by decide) (by decide) (by decide) (by decide) nat h2 (s0.2 1 (by decide) |>.trans h1) (s0.2 3 (by decide) |>.trans h3) (set_same _ _ _) c0
    fun τ1 prev z1 m1 _ _ _ p1 l1 r1 _ => ?_
  have s1 : Same openVars σ τ1 := s0.trans (m1.mono (by decide)) fun _ h => h
  have k1 : τ1.v 23 = m := (m1.2 23 (by decide)).trans (set_same _ _ _)
  refine shred_wp (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s1.1]; exact nat) h2 (s1.2 1 (by decide) |>.trans h1) (s1.2 3 (by decide) |>.trans h3) k1 c0
    fun τ2 mr z2 m2 a2 sz2 sy2 p2 l2 r2 t2 => ?_
  have s2 : Same openVars σ τ2 := s1.trans (m2.mono (by decide)) fun _ h => h
  refine wp_set fun sF hsF => ?_
  obtain rfl : sF = z2 := hsF.trans t2
  have s2' : Same openVars σ (τ2.set 33 sF) := s2.set (by decide) _
  refine shred_wp (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s2'.1]; exact nat) h2 (s2'.2 1 (by decide) |>.trans h1) (s2'.2 3 (by decide) |>.trans h3)
    (by rw [St.set_v, ite_eq_right (by decide)]; exact (m2.2 23 (by decide)).trans k1) c0 fun τ3 er z3 m3 _ _ _ p3 l3 r3 _ => ?_
  have s3 : Same openVars σ τ3 := s2'.trans (m3.mono (by decide)) fun _ h => h
  have k3 : τ3.v 23 = m := (m3.2 23 (by decide)).trans (by rw [St.set_v, ite_eq_right (by decide)]; exact (m2.2 23 (by decide)).trans k1)
  refine shred_wp (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s3.1]; exact nat) h2 (s3.2 1 (by decide) |>.trans h1) (s3.2 3 (by decide) |>.trans h3) k3 c0
    fun τ4 tk z4 m4 a4 sz4 sy4 p4 l4 r4 t4 => ?_
  have s4 : Same openVars σ τ4 := s3.trans (m4.mono (by decide)) fun _ h => h
  refine wp_set fun sT hsT => ?_
  obtain rfl : sT = z4 := hsT.trans t4
  have s4' : Same openVars σ (τ4.set 34 sT) := s4.set (by decide) _
  refine shred_wp (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s4'.1]; exact nat) h2 (s4'.2 1 (by decide) |>.trans h1) (s4'.2 3 (by decide) |>.trans h3)
    (by rw [St.set_v, ite_eq_right (by decide)]; exact (m4.2 23 (by decide)).trans k3) c0 fun τ lr z5 m5 _ _ _ p5 l5 r5 _ => ?_
  have s5 : Same openVars σ τ := s4'.trans (m5.mono (by decide)) fun _ h => h
  -- what the words hold after the five shreds
  have g34 : τ.v 34 = sT := (m5.2 34 (by decide)).trans (set_same _ _ _)
  have g31 : τ.v 31 = Bytes.toNat tk := (m5.2 31 (by decide)).trans (by rw [St.set_v, ite_eq_right (by decide)]; exact r4)
  have g30 : τ.v 30 = Bytes.toNat er := (m5.2 30 (by decide)).trans (by rw [St.set_v, ite_eq_right (by decide)]; exact (m4.2 30 (by decide)).trans r3)
  have g33 : τ.v 33 = sF := (m5.2 33 (by decide)).trans (by
    rw [St.set_v, ite_eq_right (by decide)]; exact (m4.2 33 (by decide)).trans ((m3.2 33 (by decide)).trans (set_same _ _ _)))
  have g29 : τ.v 29 = Bytes.toNat mr := (m5.2 29 (by decide)).trans (by
    rw [St.set_v, ite_eq_right (by decide)]
    exact (m4.2 29 (by decide)).trans ((m3.2 29 (by decide)).trans (by rw [St.set_v, ite_eq_right (by decide)]; exact r2)))
  have g28 : τ.v 28 = Bytes.toNat prev := (m5.2 28 (by decide)).trans (by
    rw [St.set_v, ite_eq_right (by decide)]
    exact (m4.2 28 (by decide)).trans ((m3.2 28 (by decide)).trans (by rw [St.set_v, ite_eq_right (by decide)]; exact (m2.2 28 (by decide)).trans r1)))
  have g23 : τ.v 23 = m := (m5.2 23 (by decide)).trans (by rw [St.set_v, ite_eq_right (by decide)]; exact (m4.2 23 (by decide)).trans k3)
  clear m1 m2 m3 m4 m5 s1 s2 s2' s3 s4 s4' k1 k3 r1 r2 r3 r4
  refine wp_req (fun _ => trivial) fun d1 => wp_req (fun _ => trivial) fun d2 => wp_set fun ps hps => wp_req (fun _ => trivial) fun d3 => ?_
  rw [ev_eq, ev_v, ev_v, g29, g30] at d1
  obtain rfl : mr = er := bytes_inj (l2.trans l3.symm) (bit_ne.mp d1)
  rw [ev_eq, ev_v, ev_v, g31, r5] at d2
  obtain rfl : tk = lr := bytes_inj (l4.trans l5.symm) (bit_ne.mp d2)
  have e1 : (τ.set 40 ps).v 1 = slot := by rw [St.set_v, ite_eq_right (by decide)]; exact (s5.2 1 (by decide)).trans h1
  rw [ev_lt, ev_v, ev_v, set_same, e1] at d3
  have d3 : ps < slot := bit_ne.mp d3
  -- the parent's leaf
  let parent := cdRange ctx 964 32
  let lk := link ps parent (m + 3)
  have lkl : lk.length = 32 := sha256_length _
  have m3e : ∀ (υ : St) (c : Nat), c < 100 → υ.v 23 = m → (v 23 + .lit c).ev ctx υ = m + c := fun υ c hc hυ => by
    rw [ev_add, ev_v, hυ, ev_lit]; omega
  refine sha_wp (b := linkPreimage ps parent (m + 3)) (by rw [St.set_w, s5.1]; exact nat) h2 ?_ (by simp [linkPreimage, parent, cdRange_length]) ?_
  · rw [raw_cons, raw_cons, raw_cons, raw_nil, List.append_nil,
      numP_ev (leBytes_length 8 ps) (by decide) (swap8_le (by rw [ev_v]; exact set_same _ _ _) (by omega)),
      data_ev 32 (show (Exp.lit 964).ev ctx _ = 964 from rfl),
      numP_ev (leBytes_length 4 (m + 3)) (by decide) (ixLE_ev (m3e _ 3 (by decide) (by rw [St.set_v, ite_eq_right (by decide)]; exact g23)) (by omega))]
    simp only [linkPreimage, parent, List.append_assoc]
  rw [show shaN (linkPreimage ps parent (m + 3)) = Bytes.toNat lk from rfl]
  refine wp_set fun a ha => wp_req (fun _ => trivial) fun d4 => ?_
  rw [ev_lt, ev_v, set_same, ev_lit] at d4
  have d4 : a < 2 ^ 64 := bit_ne.mp d4
  let υ := ((τ.set 40 ps).set 39 (Bytes.toNat lk)).set 35 a
  have ue : ∀ i : Fin 48, i ≠ 40 → i ≠ 39 → i ≠ 35 → υ.v i = τ.v i := fun i q1 q2 q3 => by
    show (((τ.set 40 ps).set 39 (Bytes.toNat lk)).set 35 a).v i = _
    rw [St.set_v, ite_eq_right q3, St.set_v, ite_eq_right q2, St.set_v, ite_eq_right q1]
  have u35 : υ.v 35 = a := set_same _ _ _
  have u23 : υ.v 23 = m := (ue 23 (by decide) (by decide) (by decide)).trans g23
  have u39 : υ.v 39 = Bytes.toNat lk := by
    show (((τ.set 40 ps).set 39 (Bytes.toNat lk)).set 35 a).v 39 = _
    rw [St.set_v, ite_eq_right (by decide)]; exact set_same _ _ _
  have su : Same openVars σ υ := ((s5.set (by decide) _).set (by decide) _).set (by decide) _
  have leafE : ∀ (e : Exp) (c : Nat) (b : Bytes) (r : Fin 48), e.ev ctx υ = m + c → c < 100 → b.length = 32 → υ.v r = Bytes.toNat b →
      (eq (cdN (v 35 + .lit 20 * e) 20) (shr (v r) 96)).ev ctx υ ≠ 0 → cdRange ctx (a + 20 * (m + c)) 20 = tr b := by
    intro e c b r he hc hb hr q
    have e1 : (v 35 + .lit 20 * e).ev ctx υ = a + 20 * (m + c) := by rw [ev_add, ev_mul, ev_v, u35, he, ev_lit]; omega
    rw [ev_eq, cdN_ev e1 (by decide), ev_shr _ _ (by decide), ev_v, hr, top20 hb] at q
    exact bytes_inj (by rw [cdRange_length, tr, List.length_take, hb]; rfl) (bit_ne.mp q)
  refine wp_req (fun _ => trivial) fun f1 => wp_req (fun _ => trivial) fun f2 => wp_req (fun _ => trivial) fun f3 => wp_req (fun _ => trivial) fun f4 => ?_
  have f1 := leafE (v 23) 0 prev 28 u23 (by decide) l1 ((ue 28 (by decide) (by decide) (by decide)).trans g28) f1
  have f2 := leafE _ 1 mr 29 (m3e υ 1 (by decide) u23) (by decide) l2 ((ue 29 (by decide) (by decide) (by decide)).trans g29) f2
  have f3 := leafE _ 2 tk 31 (m3e υ 2 (by decide) u23) (by decide) l4 ((ue 31 (by decide) (by decide) (by decide)).trans g31) f3
  have f4 := leafE _ 3 lk 39 (m3e υ 3 (by decide) u23) (by decide) lkl u39 f4
  let w : Witness := ⟨(List.range m).map fun i => cdRange ctx (a + 20 * i) 20, packetAt ctx (arg ctx 24) (z1 - 88), packetAt ctx (arg ctx 25) (sF - 88),
    packetAt ctx (arg ctx 26) (z3 - 88), packetAt ctx (arg ctx 27) (sT - 88), packetAt ctx (arg ctx 28) (z5 - 88), ps, parent⟩
  have wl : w.fecRoots.length = m := by simp [w]
  have lv : leaves w prev mr tk = w.fecRoots ++ [prev, mr, tk, lk] := by simp only [leaves, wl]; rfl
  have ll : (leaves w prev mr tk).length = m + 4 := by rw [lv, List.length_append, wl]; rfl
  have sh : Shown ctx a (leaves w prev mr tk) (m + 4) := by
    intro i hi
    rw [lv, List.getD_eq_getElem?_getD]
    by_cases q : i < m
    · rw [List.getElem?_append_left (by rw [wl]; exact q)]
      simp only [w, List.getElem?_map, List.getElem?_range q, Option.map_some, Option.getD_some]
      exact (tr_range _).symm
    · rw [List.getElem?_append_right (by rw [wl]; omega), wl]
      obtain q | q | q | q : i = m + 0 ∨ i = m + 1 ∨ i = m + 2 ∨ i = m + 3 := by omega
      · rw [show i - m = 0 by omega, q]; exact f1
      · rw [show i - m = 1 by omega, q]; exact f2
      · rw [show i - m = 2 by omega, q]; exact f3
      · rw [show i - m = 3 by omega, q]; exact f4
  refine wp_set fun n0 hn0 => ?_
  obtain rfl : n0 = m + 4 := hn0.trans (m3e υ 4 (by decide) u23)
  refine wp_seq (tree_wp (σ := υ.set 36 (m + 4)) (by rw [St.set_w, su.1]; exact nat) h2 d4 (by omega) (by omega) ll
    (by rw [St.set_v, ite_eq_right (by decide)]; exact u35) (set_same _ _ _) sh fun φ sf f38 bl => ?_)
  have sφ : Same openVars σ φ := (su.set (by decide) _).trans (sf.mono (by decide)) fun _ h => h
  have p33 : φ.v 33 = sF := (sf.2 33 (by decide)).trans (by rw [St.set_v, ite_eq_right (by decide)]; exact (ue 33 (by decide) (by decide) (by decide)).trans g33)
  have p34 : φ.v 34 = sT := (sf.2 34 (by decide)).trans (by rw [St.set_v, ite_eq_right (by decide)]; exact (ue 34 (by decide) (by decide) (by decide)).trans g34)
  refine wp_req (fun _ => trivial) fun d5 => ?_
  rw [ev_eq, ev_v, ev_v, f38, sφ.2 2 (by decide)] at d5
  have d5 := bit_ne.mp d5
  -- the footer
  refine wp_set fun x hx => ?_
  rw [hdr_ev (by decide)] at hx
  subst hx
  have q26 : (φ.set 26 (arg ctx 25)).v 26 = arg ctx 25 := set_same _ _ _
  have q33 : (φ.set 26 (arg ctx 25)).v 33 = sF := by rw [St.set_v, ite_eq_right (by decide)]; exact p33
  refine wp_req (fun _ => trivial) fun i1 => wp_req (fun _ => trivial) fun i2 => wp_req (fun _ => trivial) fun i3 => wp_req (fun _ => trivial) fun i4 => ?_
  rw [ev_le, ev_lit, ev_v, q33] at i1
  have i1 : 146 ≤ sF := bit_ne.mp i1
  rw [ev_eq, cdN_ev (at'_ev q26 (by omega) (by decide)) (by decide), ev_lit] at i2
  have i2 : _ = 0x010000 := bit_ne.mp i2
  have i3 : le16At (cdRange ctx (arg ctx 25 + 176) (sF - 88)) 11 + 101 = sF := by
    have b0 := byte_lt (ctx := ctx) (arg ctx 25 + 187)
    have b1 := byte_lt (ctx := ctx) (arg ctx 25 + 188)
    rw [ev_eq, ev_v, q33, ev_add, le16_ev (n := 189) q26 a2 (by decide) (by decide), ev_lit, le16At, byteAt_range (by decide), byteAt_range (by decide)] at i3
    rw [le16At, byteAt_range (by omega), byteAt_range (by omega)]
    have i3 := bit_ne.mp i3
    rw [show arg ctx 25 + 176 + 11 = arg ctx 25 + 187 by omega, show arg ctx 25 + 176 + (11 + 1) = arg ctx 25 + 188 by omega]
    rw [show arg ctx 25 + (187 + 1) = arg ctx 25 + 188 by omega] at i3
    omega
  rw [ev_eq, cdN_ev (at'_ev q26 (by omega) (by decide)) (by decide), ev_lit] at i4
  have i4 : _ = 1 := bit_ne.mp i4
  refine wp_set fun bank hb => wp_set fun y hy => ?_
  rw [hdr_ev (by decide)] at hy
  subst hy
  rw [ev_cd, at'_ev q26 (by omega) (by decide)] at hb
  let ψ := ((φ.set 26 (arg ctx 25)).set 16 bank).set 26 (arg ctx 27)
  have w26 : ψ.v 26 = arg ctx 27 := set_same _ _ _
  have w34 : ψ.v 34 = sT := by
    show (((φ.set 26 (arg ctx 25)).set 16 bank).set 26 (arg ctx 27)).v 34 = _
    rw [St.set_v, ite_eq_right (by decide), St.set_v, ite_eq_right (by decide), St.set_v, ite_eq_right (by decide)]; exact p34
  have w16 : ψ.v 16 = bank := by
    show (((φ.set 26 (arg ctx 25)).set 16 bank).set 26 (arg ctx 27)).v 16 = _
    rw [St.set_v, ite_eq_right (by decide)]; exact set_same _ _ _
  refine wp_req (fun _ => trivial) fun j1 => wp_req (fun _ => trivial) fun j2 => wp_req (fun _ => trivial) fun j3 => ?_
  rw [ev_eq, ev_v, w34, ev_lit] at j1
  have j1 : sT = 144 := bit_ne.mp j1
  rw [ev_eq, cdN_ev (at'_ev w26 (by omega) (by decide)) (by decide), ev_lit] at j2
  have j2 : _ = 0x01000000000000000100000000000000 := bit_ne.mp j2
  rw [ev_isz, cdN_ev (at'_ev w26 (by omega) (by decide)) (by decide)] at j3
  have j3 := bit_ne.mp j3
  have fl := fields_of (ctx := ctx) (ps := ps) (parent := parent) i1 j1 i2 i3 i4 j2 j3
  refine h ψ (upRoot (leaves w prev mr tk)) w ⟨cdRange ctx (arg ctx 25 + 190) 32, cdRange ctx (arg ctx 27 + 192) 32, leNat (cdRange ctx (arg ctx 25 + 222) 8), ps, parent⟩
    (((sφ.set (by decide) _).set (by decide) _).set (by decide) _) bl d5 ?_ (cdRange_length _ _) (w16.trans hb)
  unfold opens
  simp only [wl]
  rw [show (m + 3 - 2) * 32 - 1 = 32 * m + 31 by omega, show (m + 3 - 2) * 32 = 32 * m + 32 by omega, show 32 * m + 32 + 31 = 32 * m + 63 by omega,
    show 32 * m + 32 + 32 = 32 * m + 64 by omega, show 32 * m + 32 + 63 = 32 * m + 95 by omega]
  simp only [w, p1, p2, p3, p4, p5]
  rw [ite_eq_left]
  · exact fl
  · refine ⟨by unfold maxFecSets; omega, fun x hx => ?_, d3, by omega, cdRange_length _ _, trivial, trivial, trivial⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact cdRange_length _ _

#assert_std_axioms tree_wp open_wp

end Dreggference.Evm.AlpenglowOpening

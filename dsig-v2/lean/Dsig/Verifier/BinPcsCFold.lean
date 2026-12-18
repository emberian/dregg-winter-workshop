import Dsig.Verifier.BinPcsCMerkle

/-! # The compiled fold of an opened fiber is `BinPcsVerify.foldFiber`

At the model instance (`BinPcsCModel.instModel`), with the twiddle table `rowWords d L` on the
word list (`BinPcsCTwiddle.twTable_model`):

* `foldLayer_model`: one compiled layer pushes `layerAt` of its entries: `fold_pair` of the two
  entries below at the twiddle and point the table gives (`twiddleC_model`, `pointC_model`);
* `foldGo_step`, `foldGo_model`: the compiled layers from layer `loc` push `foldFiberGo`'s
  layers (`nextLayer`), the last one last;
* `foldFiberC_model`: the compiled fold of a fiber (`2^k` symbols on the scratch list, the fold
  challenges of its rounds among the coins at `c0`) pushes `BinPcsVerify.foldFiber` of it last.
  The bounds are the code's own (`k ≤ 16`, `q 2^k < 2^64`: `wordsOk`'s `fold ≤ 16` and `d0 < 64`)
  and list lengths below `2^40`. -/

namespace Dsig.Verifier.BinPcsCFold

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCClimb (ofNat_lin ofNat_p1)
open Dsig.Verifier.BinPcsCTwiddle (gw gw_toNat rowWords twiddleC_model pointC_model)
open Dsig.Verifier.BinPcsCFrob (ofNat_val)
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

/-- Entry `u` of a fold layer at the model: `fold_pair` of entries `2u`, `2u + 1` of the layer
before (at `src` of `S`) at the twiddle and point of `baseJ + u` at round `st`. -/
def layerAt (tws : Subspaces) (S : List E) (src baseJ st : Nat) (a b : E) (u : Nat) : E :=
  foldPair (S.getD (src + 2 * u) zero) (S.getD (src + 2 * u + 1) zero) (twiddle tws st (baseJ + u))
    (point tws (st + 1) (baseJ + u)) a b

section model

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

/-- The entry `foldLayer` pushes at `u`, as the compiled code computes it. -/
def layerC (t0 : Tok) (tb d steps src baseJ st : UInt64) (a b : W) (u : UInt64) : E :=
  let lo := Ops.get (H := W) t0 (src + 2 * u)
  let hi := Ops.get (H := W) t0 (src + 2 * u + 1)
  let x := twiddleC (H := W) t0 tb d steps st (baseJ + u)
  let y := pointC (H := W) t0 tb d steps (st + 1) (baseJ + u)
  Ops.add (H := W) lo (Ops.mul (H := W) (Ops.add (H := W) (Ops.add (H := W) (Ops.ofG (H := W) x) a) (Ops.mulG (H := W) b y))
    (Ops.add (H := W) lo hi))

/-- **One compiled fold layer** pushes `layerAt` of entries `u, …, u + n - 1`. -/
theorem foldLayer_model (t0 : Tok) (d : Nat) (hd : d < 2 ^ 20) (L : List (GF2_64 × List GF2_64))
    (hL : ∀ p ∈ L, p.2.length ≤ d) (hLn : L.length < 2 ^ 20) (pre X : List UInt64)
    (hws : t0.ws = pre ++ rowWords d L ++ X) (hb : pre.length < 2 ^ 40) (src baseJ st : Nat)
    (hst : st + 1 < 2 ^ 20) (a b : W) (u n : Nat) (hsrc : src + 2 * (u + n) < 2 ^ 40)
    (hj : baseJ + u + n < 2 ^ 64) (tk : Tok) :
    foldLayer (H := W) t0 (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length) (UInt64.ofNat src)
        (UInt64.ofNat baseJ) (UInt64.ofNat st) a b (UInt64.ofNat u) (UInt64.ofNat n) tk =
      { tk with s := tk.s ++ (List.range' u n).map (layerAt L.toArray t0.s src baseJ st a b) } := by
  have hF : ∀ i n (t : Tok), foldLayer (H := W) t0 (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
        (UInt64.ofNat src) (UInt64.ofNat baseJ) (UInt64.ofNat st) a b i n t =
      if 0 < n then foldLayer (H := W) t0 (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
        (UInt64.ofNat src) (UInt64.ofNat baseJ) (UInt64.ofNat st) a b (i + 1) (n - 1)
        { t with s := t.s ++ [(layerC words pf claims t0 (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
          (UInt64.ofNat src) (UInt64.ofNat baseJ) (UInt64.ofNat st) a b i)] }
      else t := by
    intro i n t; rw [foldLayer]; rfl
  rw [acc_loop _ _ hF n (UInt64.ofNat u) tk (by rw [toNat_small (by omega)]; omega), toNat_small (by omega),
    foldl_push (fun j => (layerC words pf claims t0 (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
      (UInt64.ofNat src) (UInt64.ofNat baseJ) (UInt64.ofNat st) a b (UInt64.ofNat j)))]
  congr 2
  apply List.map_congr_left
  intro j hjm
  rw [List.mem_range'_1] at hjm
  unfold layerC layerAt
  rw [ofNat_lin, ofNat_p1, ofNat_add, ofNat_p1, m_get, m_get, toNat_small (by omega), toNat_small (by omega),
    twiddleC_model words pf claims t0 d hd L hL hLn pre X hws hb st (by omega),
    pointC_model words pf claims t0 d hd L hL hLn pre X hws hb (st + 1) hst, toNat_small (by omega)]
  show add _ (mul (add (add (Dsig.Crypto.RingSwitchSubfield.ofLimb0 (GF2_64.ofNat (gw _).toNat)) _)
    (Spine.BinPcsVerify.mulG _ (GF2_64.ofNat (gw _).toNat))) _) = _
  rw [gw_toNat, gw_toNat, ofNat_val, ofNat_val]
  rfl

omit [Permutation] in
theorem sub1_ofNat {a : Nat} (h1 : 1 ≤ a) (ha : a < 2 ^ 64) : UInt64.ofNat a - 1 = UInt64.ofNat (a - 1) :=
  BinPcsCClimb.sub_ofNat (b := 1) h1 ha

/-- The layer `foldFiberGo` computes from `cur`, as a list: `layerAt` of its entries, when the
scratch list holds `cur` from `src`. -/
theorem layer_toList (tws : Subspaces) (S : List E) (src baseJ st : Nat) (a b : E) (cur : Array E)
    (hcur : ∀ i < cur.size, S.getD (src + i) zero = cur.getD i zero) :
    ((List.range (cur.size / 2)).toArray.map fun u => foldPair (cur.getD (2 * u) zero) (cur.getD (2 * u + 1) zero)
        (twiddle tws st (baseJ + u)) (point tws (st + 1) (baseJ + u)) a b).toList =
      (List.range' 0 (cur.size / 2)).map (layerAt tws S src baseJ st a b) := by
  rw [Array.toList_map, List.toList_toArray, List.range_eq_range']
  apply List.map_congr_left
  intro u hu
  rw [List.mem_range'_1] at hu
  unfold layerAt
  rw [hcur (2 * u) (by omega), show src + 2 * u + 1 = src + (2 * u + 1) by omega, hcur (2 * u + 1) (by omega)]

/-- The fiber's layer `loc` at the model, from `cur` (`foldFiberGo`'s step). -/
def nextLayer (tws : Subspaces) (fc : Array (E × E)) (q k step loc : Nat) (cur : Array E) : Array E :=
  (List.range (cur.size / 2)).toArray.map fun u =>
    foldPair (cur.getD (2 * u) zero) (cur.getD (2 * u + 1) zero) (twiddle tws (step + loc) (q <<< (k - 1 - loc) + u))
      (point tws (step + loc + 1) (q <<< (k - 1 - loc) + u)) (fc.getD (step + loc) (zero, zero)).1
      (fc.getD (step + loc) (zero, zero)).2

omit [Permutation] in
theorem foldFiberGo_succ (tws : Subspaces) (fc : Array (E × E)) (q k step n loc : Nat) (cur : Array E) :
    foldFiberGo tws fc q k step (n + 1) loc cur = foldFiberGo tws fc q k step n (loc + 1) (nextLayer tws fc q k step loc cur) := by
  rw [foldFiberGo]
  rfl

/-- One compiled layer of a fiber's fold, then the rest. -/
theorem foldGo_step (d : Nat) (hd : d < 2 ^ 20) (L : List (GF2_64 × List GF2_64))
    (hL : ∀ p ∈ L, p.2.length ≤ d) (hLn : L.length < 2 ^ 20) (pre X : List UInt64) (hb : pre.length < 2 ^ 40)
    (c0 q k step : Nat) (fc : Array (E × E)) (hk : k ≤ 16) (hq : q * 2 ^ k < 2 ^ 64)
    (hstep : step + k + 1 < 2 ^ 20) (hc0 : c0 + 3 + 2 * (step + k) < 2 ^ 40)
    (n loc src : Nat) (cur : Array E) (t : Tok) (hkl : loc + n + 1 = k) (hws : t.ws = pre ++ rowWords d L ++ X)
    (hsz : cur.size = 2 ^ (n + 1)) (hcur : ∀ i < cur.size, t.s.getD (src + i) zero = cur.getD i zero)
    (hsrc : src + cur.size ≤ t.s.length) (hroom : t.s.length + 2 ^ (n + 2) < 2 ^ 40)
    (hfc : c0 + 3 + 2 * (step + loc) < t.s.length ∧
        t.s.getD (c0 + 2 + 2 * (step + loc)) zero = (fc.getD (step + loc) (zero, zero)).1 ∧
        t.s.getD (c0 + 3 + 2 * (step + loc)) zero = (fc.getD (step + loc) (zero, zero)).2) :
    foldGo (H := W) (UInt64.ofNat c0) (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
        (UInt64.ofNat q) (UInt64.ofNat k) (UInt64.ofNat step) (UInt64.ofNat loc) (UInt64.ofNat (n + 1))
        (UInt64.ofNat src) t =
      foldGo (H := W) (UInt64.ofNat c0) (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
        (UInt64.ofNat q) (UInt64.ofNat k) (UInt64.ofNat step) (UInt64.ofNat (loc + 1)) (UInt64.ofNat n)
        (UInt64.ofNat t.s.length) { t with s := t.s ++ (nextLayer L.toArray fc q k step loc cur).toList } := by
  obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
  have h2 : 2 ^ (n + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsh : q <<< (k - 1 - loc) = q * 2 ^ (k - 1 - loc) := Nat.shiftLeft_eq q _
  have hqs : q * 2 ^ (k - 1 - loc) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide) (by omega))) hq
  have hkl2 : 2 ^ (k - loc) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hn : k - 1 - loc = n := by omega
  have hm : 2 ^ (k - loc) / 2 = 2 ^ n := by rw [show k - loc = n + 1 by omega, Nat.pow_succ]; omega
  have hX : 2 ^ n ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
  have hqk : q * 2 ^ (n + 1) ≤ q * 2 ^ k := Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide) (by omega))
  have hs1 : q * 2 ^ (n + 1) = 2 * (q * 2 ^ n) := by rw [Nat.pow_succ', Nat.mul_left_comm]
  have hs2 : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
  have hsrc' : src + 2 * 2 ^ n ≤ t.s.length := by rw [← hs2, ← hsz]; exact hsrc
  have hT : t.s.length < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hroom
  rw [foldGo]
  simp only [hp, ↓reduceDIte]
  rw [hs, ofNat_add step loc, ofNat_p1 loc, BinPcsCClimb.ofNat_p2 c0, ofNat_lin, BinPcsCClimb.ofNat_p3 c0, ofNat_lin,
    m_get, m_get, toNat_small (by omega), toNat_small (by omega), hfc.2.1, hfc.2.2, m_len,
    sub1_ofNat (by omega) (by omega), BinPcsCClimb.sub_ofNat (by omega) (by omega),
    BinPcsCMerkle.shl_ofNat' (by omega) hqs, BinPcsCClimb.sub_ofNat (by omega) (by omega),
    BinPcsCClimb.shl_ofNat (by omega), BinPcsCClimb.shr_ofNat hkl2]
  have hl := foldLayer_model words pf claims t d hd L hL hLn pre X hws hb src (q * 2 ^ (k - 1 - loc)) (step + loc)
    (by omega) (fc.getD (step + loc) (zero, zero)).1 (fc.getD (step + loc) (zero, zero)).2 0 (2 ^ (k - loc) / 2)
    (by rw [hm, Nat.zero_add]; omega) (by rw [hn, hm, Nat.add_zero]; omega) t
  rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hl
  rw [hl]
  congr 3
  rw [show k - loc = n + 1 by omega, ← hsz, ← hsh]
  exact (layer_toList L.toArray t.s src (q <<< (k - 1 - loc)) (step + loc) _ _ cur hcur).symm

/-- **The compiled layers of a fiber's fold are `foldFiberGo`'s**: from layer `loc` on (`n + 1`
layers, `loc + n + 1 = k`), the layer `cur` on the scratch list from `src`, the fold challenges of
the rounds `step + loc, …` at `c0 + 2 + 2 r`, `c0 + 3 + 2 r`, the twiddle table `rowWords d L` on
the word list: `foldGo` pushes some entries, then `foldFiberGo`'s last layer. -/
theorem foldGo_model (d : Nat) (hd : d < 2 ^ 20) (L : List (GF2_64 × List GF2_64))
    (hL : ∀ p ∈ L, p.2.length ≤ d) (hLn : L.length < 2 ^ 20) (pre X : List UInt64) (hb : pre.length < 2 ^ 40)
    (c0 q k step : Nat) (fc : Array (E × E)) (hk : k ≤ 16) (hq : q * 2 ^ k < 2 ^ 64)
    (hstep : step + k + 1 < 2 ^ 20) (hc0 : c0 + 3 + 2 * (step + k) < 2 ^ 40) :
    ∀ (n loc src : Nat) (cur : Array E) (t : Tok), loc + n + 1 = k → t.ws = pre ++ rowWords d L ++ X →
      cur.size = 2 ^ (n + 1) → (∀ i < cur.size, t.s.getD (src + i) zero = cur.getD i zero) →
      src + cur.size ≤ t.s.length → t.s.length + 2 ^ (n + 2) < 2 ^ 40 →
      (∀ r, step + loc ≤ r → r ≤ step + loc + n → c0 + 3 + 2 * r < t.s.length ∧
        t.s.getD (c0 + 2 + 2 * r) zero = (fc.getD r (zero, zero)).1 ∧
        t.s.getD (c0 + 3 + 2 * r) zero = (fc.getD r (zero, zero)).2) →
      ∃ mid, foldGo (H := W) (UInt64.ofNat c0) (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
          (UInt64.ofNat q) (UInt64.ofNat k) (UInt64.ofNat step) (UInt64.ofNat loc) (UInt64.ofNat (n + 1))
          (UInt64.ofNat src) t =
        { t with s := t.s ++ mid ++ (foldFiberGo L.toArray fc q k step (n + 1) loc cur).toList } := by
  intro n
  induction n with
  | zero =>
    intro loc src cur t hkl hws hsz hcur hsrc hroom hfc
    rw [foldGo_step words pf claims d hd L hL hLn pre X hb c0 q k step fc hk hq hstep hc0 0 loc src cur t hkl hws hsz
      hcur hsrc hroom (hfc (step + loc) (by omega) (by omega)), foldGo]
    simp only [not_lt_zero', ↓reduceDIte]
    rw [foldFiberGo_succ, foldFiberGo]
    exact ⟨[], by simp⟩
  | succ n ih =>
    intro loc src cur t hkl hws hsz hcur hsrc hroom hfc
    rw [foldGo_step words pf claims d hd L hL hLn pre X hb c0 q k step fc hk hq hstep hc0 (n + 1) loc src cur t hkl hws hsz
      hcur hsrc (by have : 2 ^ (n + 1 + 1) ≤ 2 ^ (n + 1 + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega)
      (hfc (step + loc) (by omega) (by omega)), foldFiberGo_succ]
    generalize hN : nextLayer L.toArray fc q k step loc cur = N
    have hNs : N.size = 2 ^ (n + 1) := by
      rw [← hN, nextLayer, Array.size_map, List.size_toArray, List.length_range, hsz, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hs3 : 2 ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) := Nat.pow_succ'
    have hs4 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := Nat.pow_succ'
    obtain ⟨mid, hmid⟩ := ih (loc + 1) t.s.length N { t with s := t.s ++ N.toList } (by omega) hws hNs
      (fun i hi => by
        simp only
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD])
      (by simp [hNs]) (by simp [hNs]; omega)
      (fun r h1 h2 => by
        obtain ⟨h0, ha, hb'⟩ := hfc r (by omega) (by omega)
        refine ⟨by simp; omega, ?_, ?_⟩
        · simp only; rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega), ha]
        · simp only; rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega), hb'])
    rw [hmid]
    exact ⟨N.toList ++ mid, by simp⟩

omit [Permutation] in
theorem foldFiberGo_size (tws : Subspaces) (fc : Array (E × E)) (q k step : Nat) :
    ∀ (n loc : Nat) (cur : Array E), (foldFiberGo tws fc q k step n loc cur).size = cur.size / 2 ^ n
  | 0, _, _ => by simp [foldFiberGo]
  | n + 1, loc, cur => by
    rw [foldFiberGo_succ, foldFiberGo_size tws fc q k step n, nextLayer, Array.size_map, List.size_toArray,
      List.length_range, Nat.div_div_eq_div_mul, Nat.pow_succ']

omit [Permutation] in
theorem toList_single (a : Array E) (h : a.size = 1) : a.toList = [a.getD 0 zero] := by
  rcases a with ⟨l⟩
  match l, h with
  | [x], _ => rfl

/-- **The compiled fold of a fiber is `BinPcsVerify.foldFiber`**: fiber index `q`'s `2^k` symbols
on the scratch list from `src`, the fold challenges of rounds `step, …, step + k - 1` at
`c0 + 2 + 2 r`, `c0 + 3 + 2 r`, the twiddle table `rowWords d L` on the word list: `foldFiberC`
pushes some entries, then `foldFiber L.toArray fc q k step fiber`. -/
theorem foldFiberC_model (d : Nat) (hd : d < 2 ^ 20) (L : List (GF2_64 × List GF2_64))
    (hL : ∀ p ∈ L, p.2.length ≤ d) (hLn : L.length < 2 ^ 20) (pre X : List UInt64) (hb : pre.length < 2 ^ 40)
    (c0 q k step : Nat) (fc : Array (E × E)) (hk : k ≤ 16) (hq : q * 2 ^ k < 2 ^ 64)
    (hstep : step + k + 1 < 2 ^ 20) (hc0 : c0 + 3 + 2 * (step + k) < 2 ^ 40) (src : Nat) (fiber : List E) (t : Tok)
    (hws : t.ws = pre ++ rowWords d L ++ X) (hlen : fiber.length = 2 ^ k)
    (hcur : ∀ i < 2 ^ k, t.s.getD (src + i) zero = fiber.getD i zero) (hsrc : src + 2 ^ k ≤ t.s.length)
    (hroom : t.s.length + 2 ^ (k + 1) < 2 ^ 40)
    (hfc : ∀ r, step ≤ r → r < step + k → c0 + 3 + 2 * r < t.s.length ∧
        t.s.getD (c0 + 2 + 2 * r) zero = (fc.getD r (zero, zero)).1 ∧
        t.s.getD (c0 + 3 + 2 * r) zero = (fc.getD r (zero, zero)).2) :
    ∃ mid, foldFiberC (H := W) (UInt64.ofNat c0) (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
        (UInt64.ofNat q) (UInt64.ofNat k) (UInt64.ofNat step) (UInt64.ofNat src) t =
      { t with s := t.s ++ mid ++ [foldFiber L.toArray fc q k step fiber] } := by
  unfold foldFiberC foldFiber
  rw [BinPcsCClimb.beq0_ofNat (by omega)]
  match k, hk, hq, hstep, hc0, hlen, hcur, hsrc, hroom, hfc with
  | 0, _, _, _, _, hlen, hcur, hsrc, _, _ =>
    simp only [beq_self_eq_true, ↓reduceIte, foldFiberGo]
    refine ⟨[], ?_⟩
    rw [m_push, m_get, toNat_small (by omega)]
    have h0 := hcur 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [h0]
    simp [Array.getD_eq_getD_getElem?]
  | n + 1, hk, hq, hstep, hc0, hlen, hcur, hsrc, hroom, hfc =>
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte]
    have hg := foldGo_model words pf claims d hd L hL hLn pre X hb c0 q (n + 1) step fc hk hq hstep hc0 n 0 src
      fiber.toArray t (by omega) hws (by simp [hlen])
      (fun i hi => by
        rw [hcur i (by simpa [hlen] using hi)]
        simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD])
      (by simp [hlen]; omega) (by simpa using hroom)
      (fun r h1 h2 => hfc r (by omega) (by omega))
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hg
    obtain ⟨mid, hmid⟩ := hg
    rw [hmid, toList_single _ (by rw [foldFiberGo_size]; simp [hlen]; exact Nat.div_self (Nat.two_pow_pos _))]
    exact ⟨mid, rfl⟩

end model

#assert_std_axioms foldLayer_model layer_toList foldFiberGo_succ foldGo_step foldGo_model foldFiberGo_size foldFiberC_model

end Dsig.Verifier.BinPcsCFold

import Dsig.Compiler.ArxReloc
import Dsig.Emit.RealCryptoDescriptors

/-!
# `Dsig.Curves.Sha256Arx` — the SHA-256 compression function as an `Arx` program

`prog : Arx.Prog 32` computes FIPS 180-4 section 6.2.2 for one block. Its inputs are registers
`0 .. 7` (the state `H`) and `8 .. 23` (the block `M`); its outputs are registers `1160 .. 1167`.
It is laid out like `Sha512.compressProg`:

* 48 schedule blocks of five ops (`schedBlock`): `σ1(W_{t-2})` and `σ0(W_{t-15})` as `lin` ops, then
  three additions; block `j` writes `W_{16+j}` to register `24 + 5 j + 4` (`wreg`);
* 64 round blocks of fourteen ops (`roundBlock`), starting at register `264`: `Σ1(e)`, `f ⊕ g`,
  `Σ0(a)`, `a ⊕ b`, `b ⊕ c` as `lin` ops, `Ch(e, f, g) = (e ∧ (f ⊕ g)) ⊕ g` and
  `Maj(a, b, c) = ((a ⊕ b) ∧ (b ⊕ c)) ⊕ b` as one AND-XOR each, `K_t` as an `addc`, and six more
  additions; `streg r` are the registers of the working variables after `r` rounds;
* eight final additions (`finalOps`).

`prog_eval`: on every state `H` and block `M` the outputs are `sha256Compress H M`, the
specification in `Dsig.Emit.RealCrypto`, read as bit vectors. With `Arx.rel_sound`, a committed
instance of the `ArxCo` relation for `prog` carries the compression in its output words. Advice
words per block: `prog.adviceWords = 728` (three additions per schedule step, nine advised ops per
round, eight final additions).
-/

namespace Dsig.Curves.Sha256Arx

open Dsig.Compiler.Arx
open Dsig.Emit.RealCrypto (rotr bigSigma0 bigSigma1 smallSigma0 smallSigma1 chF majF shaK
  schedPrefix scheduleList roundStep roundState sha256Compress shaH0 abcBlock)

set_option autoImplicit false

abbrev W32 := BitVec 32

/-! ## The word functions on bit vectors -/

def Sig0 (x : W32) : W32 := (x.rotateRight 2 ^^^ x.rotateRight 13) ^^^ x.rotateRight 22
def Sig1 (x : W32) : W32 := (x.rotateRight 6 ^^^ x.rotateRight 11) ^^^ x.rotateRight 25
def sig0 (x : W32) : W32 := (x.rotateRight 7 ^^^ x.rotateRight 18) ^^^ (x >>> 3)
def sig1 (x : W32) : W32 := (x.rotateRight 17 ^^^ x.rotateRight 19) ^^^ (x >>> 10)

theorem toBitVec_rotr (x r : UInt32) (h0 : 0 < r.toNat) (h : r.toNat < 32) :
    (rotr x r).toBitVec = x.toBitVec.rotateRight r.toNat := by
  unfold rotr
  rw [UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft, BitVec.rotateRight_def,
    BitVec.ushiftRight_eq', BitVec.shiftLeft_eq']
  have e1 : (r.toBitVec % 32).toNat = r.toNat % 32 := by
    simp [BitVec.toNat_umod]
  have e2 : ((32 - r).toBitVec % 32).toNat = 32 - r.toNat % 32 := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub]; omega
  rw [e1, e2]

theorem toBitVec_shr (x r : UInt32) (h : r.toNat < 32) : (x >>> r).toBitVec = x.toBitVec >>> r.toNat := by
  rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq']
  congr 1
  simp [BitVec.toNat_umod]; omega

theorem toBitVec_bigSigma0 (x : UInt32) : (bigSigma0 x).toBitVec = Sig0 x.toBitVec := by
  simp only [bigSigma0, UInt32.toBitVec_xor]
  rw [toBitVec_rotr _ _ (by decide) (by decide), toBitVec_rotr _ _ (by decide) (by decide),
    toBitVec_rotr _ _ (by decide) (by decide)]
  rfl

theorem toBitVec_bigSigma1 (x : UInt32) : (bigSigma1 x).toBitVec = Sig1 x.toBitVec := by
  simp only [bigSigma1, UInt32.toBitVec_xor]
  rw [toBitVec_rotr _ _ (by decide) (by decide), toBitVec_rotr _ _ (by decide) (by decide),
    toBitVec_rotr _ _ (by decide) (by decide)]
  rfl

theorem toBitVec_smallSigma0 (x : UInt32) : (smallSigma0 x).toBitVec = sig0 x.toBitVec := by
  simp only [smallSigma0, UInt32.toBitVec_xor]
  rw [toBitVec_rotr _ _ (by decide) (by decide), toBitVec_rotr _ _ (by decide) (by decide),
    toBitVec_shr _ _ (by decide)]
  rfl

theorem toBitVec_smallSigma1 (x : UInt32) : (smallSigma1 x).toBitVec = sig1 x.toBitVec := by
  simp only [smallSigma1, UInt32.toBitVec_xor]
  rw [toBitVec_rotr _ _ (by decide) (by decide), toBitVec_rotr _ _ (by decide) (by decide),
    toBitVec_shr _ _ (by decide)]
  rfl

theorem toBitVec_chF (e f g : UInt32) :
    (chF e f g).toBitVec = (e.toBitVec &&& (f.toBitVec ^^^ g.toBitVec)) ^^^ g.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [chF, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases e.toBitVec.getLsbD i <;> cases f.toBitVec.getLsbD i <;> cases g.toBitVec.getLsbD i <;> rfl

theorem toBitVec_majF (a b c : UInt32) :
    (majF a b c).toBitVec = ((a.toBitVec ^^^ b.toBitVec) &&& (b.toBitVec ^^^ c.toBitVec)) ^^^ b.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [majF, UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl

/-! ## The specification on bit vectors -/

/-- `W_0 .. W_{15 + n}` as bit vectors. -/
def schedB (M : Vector UInt32 16) (n : Nat) : List W32 := (schedPrefix M n).map UInt32.toBitVec

/-- One round on the working variables `[a, b, c, d, e, f, g, h]`, with `Ch` and `Maj` in the
forms the program computes. -/
def roundSpec (s : List W32) (k w : W32) : List W32 :=
  let a := s.getD 0 0; let b := s.getD 1 0; let c := s.getD 2 0; let d := s.getD 3 0
  let e := s.getD 4 0; let f := s.getD 5 0; let g := s.getD 6 0; let h := s.getD 7 0
  let t1 := h + Sig1 e + ((e &&& (f ^^^ g)) ^^^ g) + k + w
  let t2 := Sig0 a + (((a ^^^ b) &&& (b ^^^ c)) ^^^ b)
  [t1 + t2, a, b, c, d + t1, e, f, g]

/-- `K_r` as a bit vector. -/
def kB (r : Nat) : W32 := BitVec.ofNat 32 (shaK.getD r 0)

/-- The working variables entering round `r`, as bit vectors. -/
def stB (H : Vector UInt32 8) (M : Vector UInt32 16) (r : Nat) : List W32 :=
  (roundState H (fun t => (scheduleList M).getD t 0) r).toList.map UInt32.toBitVec

theorem getD_map_toBitVec (l : List UInt32) (i : Nat) :
    (l.map UInt32.toBitVec).getD i 0 = (l.getD i 0).toBitVec := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem schedPrefix_length (M : Vector UInt32 16) : ∀ n, (schedPrefix M n).length = 16 + n
  | 0 => by simp [schedPrefix]
  | n + 1 => by simp [schedPrefix, schedPrefix_length M n]; omega

theorem schedB_length (M : Vector UInt32 16) (n : Nat) : (schedB M n).length = 16 + n := by
  simp [schedB, schedPrefix_length]

theorem schedB_stable (M : Vector UInt32 16) (n t : Nat) (ht : t < 16 + n) :
    (schedB M (n + 1)).getD t 0 = (schedB M n).getD t 0 := by
  simp only [schedB, schedPrefix, List.map_append]
  exact getD_append_lt (by rw [List.length_map, schedPrefix_length]; exact ht)

theorem schedB_last (M : Vector UInt32 16) (n : Nat) :
    (schedB M (n + 1)).getD (16 + n) 0 =
      sig1 ((schedB M n).getD (n + 14) 0) + (schedB M n).getD (n + 9) 0 +
        sig0 ((schedB M n).getD (n + 1) 0) + (schedB M n).getD n 0 := by
  simp only [schedB, schedPrefix, List.map_append, List.map_cons, List.map_nil]
  have hl : ((schedPrefix M n).map UInt32.toBitVec).length = 16 + n := by
    rw [List.length_map, schedPrefix_length]
  rw [show 16 + n = ((schedPrefix M n).map UInt32.toBitVec).length + 0 by rw [hl, Nat.add_zero], getD_append_len]
  simp only [List.getD_cons_zero, UInt32.toBitVec_add, toBitVec_smallSigma0, toBitVec_smallSigma1,
    getD_map_toBitVec]

theorem stB_length (H : Vector UInt32 8) (M : Vector UInt32 16) (r : Nat) : (stB H M r).length = 8 := by
  simp [stB]

theorem getD_vec_toBitVec (st : Vector UInt32 8) (i : Nat) (hi : i < 8) :
    (st.toList.map UInt32.toBitVec).getD i 0 = st[i].toBitVec := by
  rw [getD_map_toBitVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi),
    Option.getD_some, Vector.getElem_toList]

theorem toBitVec_roundStep (st : Vector UInt32 8) (k w : UInt32) :
    (roundStep st k w).toList.map UInt32.toBitVec =
      roundSpec (st.toList.map UInt32.toBitVec) k.toBitVec w.toBitVec := by
  have e : (roundStep st k w).toList =
      [st[7] + bigSigma1 st[4] + chF st[4] st[5] st[6] + k + w + (bigSigma0 st[0] + majF st[0] st[1] st[2]),
        st[0], st[1], st[2], st[3] + (st[7] + bigSigma1 st[4] + chF st[4] st[5] st[6] + k + w),
        st[4], st[5], st[6]] := rfl
  rw [e]
  simp only [roundSpec, getD_vec_toBitVec st _ (by decide : 0 < 8), getD_vec_toBitVec st _ (by decide : 1 < 8),
    getD_vec_toBitVec st _ (by decide : 2 < 8), getD_vec_toBitVec st _ (by decide : 3 < 8),
    getD_vec_toBitVec st _ (by decide : 4 < 8), getD_vec_toBitVec st _ (by decide : 5 < 8),
    getD_vec_toBitVec st _ (by decide : 6 < 8), getD_vec_toBitVec st _ (by decide : 7 < 8),
    List.map_cons, List.map_nil, UInt32.toBitVec_add, toBitVec_bigSigma0, toBitVec_bigSigma1,
    toBitVec_chF, toBitVec_majF]

theorem stB_succ (H : Vector UInt32 8) (M : Vector UInt32 16) (r : Nat) :
    stB H M (r + 1) = roundSpec (stB H M r) (kB r) ((schedB M 48).getD r 0) := by
  have hk : (UInt32.ofNat (shaK.getD r 0)).toBitVec = kB r := rfl
  have hw : scheduleList M = schedPrefix M 48 := rfl
  simp only [stB, roundState]
  rw [toBitVec_roundStep, hk, schedB, getD_map_toBitVec, hw]

/-! ## The program -/

/-- Inputs `0: W_{t-2}, 1: W_{t-7}, 2: W_{t-15}, 3: W_{t-16}`; `W_t` in register 8. -/
def schedBlock : List (Op 32) :=
  [ .lin 0 [(0, .rotr 17), (0, .rotr 19), (0, .shr 10)], .lin 0 [(2, .rotr 7), (2, .rotr 18), (2, .shr 3)],
    .add 4 1, .add 6 5, .add 7 3 ]

/-- Inputs `0..7: a..h, 8: W_t`; new `a` in register 22, new `e` in register 21. -/
def roundBlock (k : W32) : List (Op 32) :=
  [ .lin 0 [(4, .rotr 6), (4, .rotr 11), (4, .rotr 25)], .lin 0 [(5, .id), (6, .id)], .andx 4 10 6,
    .add 7 9, .add 12 11, .addc 13 k, .add 14 8,
    .lin 0 [(0, .rotr 2), (0, .rotr 13), (0, .rotr 22)], .lin 0 [(0, .id), (1, .id)],
    .lin 0 [(1, .id), (2, .id)], .andx 17 18 1, .add 16 19, .add 3 15, .add 15 20 ]

theorem schedBlock_wf : OpsWF 4 schedBlock := by decide
theorem roundBlock_wf (k : W32) : OpsWF 9 (roundBlock k) := by
  simp only [roundBlock, OpsWF, Op.WF]; decide

theorem schedBlock_eval (x0 x1 x2 x3 : W32) :
    (evalOps [x0, x1, x2, x3] schedBlock).getD 8 0 = sig1 x0 + x1 + sig0 x2 + x3 := by
  simp [evalOps, evalOp, schedBlock, linVal, Sh.eval, sig0, sig1, List.getD_eq_getElem?_getD]

theorem roundBlock_eval (k : W32) (s : List W32) (w : W32) (hs : s.length = 8) :
    let vs := evalOps (s ++ [w]) (roundBlock k)
    vs.getD 22 0 = (roundSpec s k w).getD 0 0 ∧ vs.getD 21 0 = (roundSpec s k w).getD 4 0 := by
  match s, hs with
  | [a, b, c, d, e, f, g, h], _ =>
    simp [evalOps, evalOp, roundBlock, linVal, Sh.eval, roundSpec, Sig0, Sig1, List.getD_eq_getElem?_getD]

/-- Register of `W_t`: the message words are registers `8..23`, schedule block `j` writes `W_{16+j}`
to register `24 + 5 j + 4`. -/
def wreg (t : Nat) : Nat := if t < 16 then 8 + t else 24 + 5 * (t - 16) + 4

def schedOps : Nat → List (Op 32)
  | 0 => []
  | n + 1 => schedOps n ++ relocate [wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n] (24 + 5 * n) schedBlock

/-- Registers of the working variables after `r` rounds. -/
def streg : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7]
  | r + 1 =>
    let s := streg r
    let n := 264 + 14 * r
    [n + 13, s.getD 0 0, s.getD 1 0, s.getD 2 0, n + 12, s.getD 4 0, s.getD 5 0, s.getD 6 0]

def roundOps : Nat → List (Op 32)
  | 0 => []
  | r + 1 => roundOps r ++ relocate (streg r ++ [wreg r]) (264 + 14 * r) (roundBlock (kB r))

def finalOps : List (Op 32) := (List.range 8).map fun i => .add i ((streg 64).getD i 0)

def compressOps : List (Op 32) := schedOps 48 ++ roundOps 64 ++ finalOps

/-- SHA-256's compression as an `Arx` program: inputs `H ++ M` (24 words), outputs the eight
words of `sha256Compress H M`. -/
def prog : Prog 32 := ⟨24, compressOps, (List.range 8).map (1160 + ·)⟩

/-! ## The schedule -/

theorem wreg_lt (n t : Nat) (ht : t < 16 + n) : wreg t < 24 + 5 * n := by
  unfold wreg; split <;> omega

theorem schedOps_eval (Hb : List W32) (M : Vector UInt32 16) (hH : Hb.length = 8) :
    ∀ n, (∃ t, evalOps (Hb ++ schedB M 0) (schedOps n) = Hb ++ schedB M 0 ++ t) ∧
      (evalOps (Hb ++ schedB M 0) (schedOps n)).length = 24 + 5 * n ∧
      ∀ t, t < 16 + n → (evalOps (Hb ++ schedB M 0) (schedOps n)).getD (wreg t) 0 = (schedB M n).getD t 0
  | 0 => by
    refine ⟨⟨[], by simp [schedOps, evalOps]⟩, by simp [schedOps, evalOps, hH, schedB_length], ?_⟩
    intro t ht
    simp only [schedOps, evalOps, wreg, ht, ↓reduceIte]
    rw [show 8 + t = Hb.length + t by omega, getD_append_len]
  | n + 1 => by
    obtain ⟨⟨t0, ht0⟩, hlen, hv⟩ := schedOps_eval Hb M hH n
    generalize hvs : evalOps (Hb ++ schedB M 0) (schedOps n) = vs at ht0 hlen hv
    have hins : ∀ i ∈ [wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n], i < vs.length := by
      intro i hi; simp at hi; rw [hlen]
      rcases hi with rfl | rfl | rfl | rfl <;> exact wreg_lt n _ (by omega)
    have hrel := evalOps_relocate hins schedBlock [] (by simpa using schedBlock_wf)
    simp only [List.append_nil] at hrel
    rw [hlen] at hrel
    have hstep : evalOps (Hb ++ schedB M 0) (schedOps (n + 1)) = vs ++
        (evalOps ([wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n].map fun i => vs.getD i 0)
          schedBlock).drop 4 := by
      rw [schedOps, evalOps_append, hvs, hrel]; rfl
    have hl2 : (evalOps ([wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n].map fun i => vs.getD i 0)
        schedBlock).length = 9 := by simp [evalOps_length, schedBlock]
    refine ⟨⟨t0 ++ _, by rw [hstep, ht0, List.append_assoc]⟩,
      by rw [hstep, List.length_append, List.length_drop, hl2, hlen]; omega, ?_⟩
    intro t ht
    rw [hstep]
    by_cases hlt : t < 16 + n
    · rw [getD_append_lt (by rw [hlen]; exact wreg_lt n t hlt), hv t hlt, schedB_stable M n t hlt]
    · have ht' : t = 16 + n := by omega
      subst ht'
      have hw : wreg (16 + n) = vs.length + 4 := by rw [hlen]; simp [wreg]; omega
      rw [hw, getD_append_len, getD_drop, schedB_last M n]
      simp only [List.map_cons, List.map_nil]
      rw [hv _ (by omega), hv _ (by omega), hv _ (by omega), hv _ (by omega)]
      exact schedBlock_eval _ _ _ _

/-! ## The rounds -/

theorem roundSpec_length (s : List W32) (k w : W32) : (roundSpec s k w).length = 8 := rfl

theorem list8_ext {xs : List Nat} {vs : List W32} {ys : List W32} (hx : xs.length = 8) (hy : ys.length = 8)
    (h : ∀ i, i < 8 → vs.getD (xs.getD i 0) 0 = ys.getD i 0) : xs.map (fun i => vs.getD i 0) = ys := by
  apply List.ext_getElem (by simp [hx, hy])
  intro i h1 h2
  have hi : i < 8 := by simp only [List.length_map, hx] at h1; exact h1
  have := h i hi
  have e1 : xs.getD i 0 = xs[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have e2 : ys.getD i 0 = ys[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [e1, e2] at this
  rw [List.getElem_map, this]

theorem roundOps_eval (H : Vector UInt32 8) (M : Vector UInt32 16) (V : List W32)
    (hV : evalOps (H.toList.map UInt32.toBitVec ++ schedB M 0) (schedOps 48) = V) :
    ∀ r, r ≤ 64 → (∃ t, evalOps V (roundOps r) = V ++ t) ∧ (evalOps V (roundOps r)).length = 264 + 14 * r ∧
      (streg r).length = 8 ∧ (∀ x ∈ streg r, x < 264 + 14 * r) ∧
      ∀ i, i < 8 → (evalOps V (roundOps r)).getD ((streg r).getD i 0) 0 = (stB H M r).getD i 0 := by
  have hH : (H.toList.map UInt32.toBitVec).length = 8 := by simp
  obtain ⟨⟨tV, htV⟩, hVlen, hVw⟩ := schedOps_eval _ M hH 48
  rw [hV] at htV hVlen hVw
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨⟨[], by simp [roundOps, evalOps]⟩, by simp [roundOps, evalOps, hVlen], rfl, ?_, ?_⟩
    · intro x hx; simp [streg] at hx; omega
    · intro i hi
      simp only [roundOps, evalOps]
      have hs : (streg 0).getD i 0 = i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hs, htV, List.append_assoc, getD_append_lt (by rw [hH]; exact hi)]
      rfl
  | succ r ih =>
    intro hr
    obtain ⟨⟨t0, ht0⟩, hlen, hsl, hslt, hv⟩ := ih (by omega)
    generalize hvs : evalOps V (roundOps r) = vs at ht0 hlen hv
    have hwr : wreg r < 264 := by unfold wreg; split <;> omega
    have hins : ∀ i ∈ streg r ++ [wreg r], i < vs.length := by
      intro i hi; rw [hlen]; simp at hi
      rcases hi with hi | rfl
      · exact hslt i hi
      · omega
    have hrel := evalOps_relocate hins (roundBlock (kB r)) [] (by simpa [hsl] using roundBlock_wf _)
    simp only [List.append_nil] at hrel
    rw [hlen] at hrel
    have hw : vs.getD (wreg r) 0 = (schedB M 48).getD r 0 := by
      rw [ht0, getD_append_lt (by rw [hVlen]; omega)]; exact hVw r (by omega)
    have hst := stB_length H M r
    have hv' := hv
    rw [stB_succ]
    generalize stB H M r = st at hv' hst ⊢
    generalize (schedB M 48).getD r 0 = wr at hw ⊢
    have hmap : (streg r ++ [wreg r]).map (fun i => vs.getD i 0) = st ++ [wr] := by
      rw [List.map_append, list8_ext hsl hst hv', List.map_cons, List.map_nil, hw]
    have hl9 : (streg r ++ [wreg r]).length = 9 := by simp [hsl]
    rw [hmap, hl9] at hrel
    have hstep : evalOps V (roundOps (r + 1)) = vs ++ (evalOps (st ++ [wr]) (roundBlock (kB r))).drop 9 := by
      rw [roundOps, evalOps_append, hvs, hrel]
    have hl2 : (evalOps (st ++ [wr]) (roundBlock (kB r))).length = 23 := by
      rw [evalOps_length]; simp [hst, roundBlock]
    obtain ⟨ea, ee⟩ := roundBlock_eval (kB r) st wr hst
    refine ⟨⟨t0 ++ _, by rw [hstep, ht0, List.append_assoc]⟩,
      by rw [hstep, List.length_append, List.length_drop, hl2, hlen]; omega, rfl, ?_, ?_⟩
    · intro x hx
      simp only [streg, List.mem_cons, List.mem_nil_iff, or_false] at hx
      have hs : ∀ j, j < 8 → (streg r).getD j 0 < 264 + 14 * r := by
        intro j hj; apply hslt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | (have := hs 0 (by decide); omega) | (have := hs 1 (by decide); omega) | (have := hs 2 (by decide); omega) | (have := hs 4 (by decide); omega) | (have := hs 5 (by decide); omega) | (have := hs 6 (by decide); omega)
    · intro i hi
      rw [hstep]
      have old : ∀ j, j < 8 → (vs ++ (evalOps (st ++ [wr]) (roundBlock (kB r))).drop 9).getD
          ((streg r).getD j 0) 0 = st.getD j 0 := by
        intro j hj
        rw [getD_append_lt (by rw [hlen]; apply hslt; rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _), hv' j hj]
      have new : ∀ k, (vs ++ (evalOps (st ++ [wr]) (roundBlock (kB r))).drop 9).getD
          (264 + 14 * r + k) 0 = (evalOps (st ++ [wr]) (roundBlock (kB r))).getD (9 + k) 0 := by
        intro k; rw [← hlen, getD_append_len, getD_drop]
      have hrs : ∀ j, j < 8 → j ≠ 0 → j ≠ 4 →
          (roundSpec st (kB r) wr).getD j 0 = st.getD (j - 1) 0 := by
        intro j hj h0 h4
        rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show _ = _; simp only [streg, List.getD_cons_zero]; rw [new 13]; exact ea
      · simp only [streg, List.getD_cons_succ, List.getD_cons_zero]; rw [old 0 (by decide)]; rw [hrs 1 (by decide) (by decide) (by decide)]
      · simp only [streg, List.getD_cons_succ, List.getD_cons_zero]; rw [old 1 (by decide)]; rw [hrs 2 (by decide) (by decide) (by decide)]
      · simp only [streg, List.getD_cons_succ, List.getD_cons_zero]; rw [old 2 (by decide)]; rw [hrs 3 (by decide) (by decide) (by decide)]
      · simp only [streg, List.getD_cons_succ, List.getD_cons_zero]; rw [new 12]; exact ee
      · simp only [streg, List.getD_cons_succ, List.getD_cons_zero]; rw [old 4 (by decide)]; rw [hrs 5 (by decide) (by decide) (by decide)]
      · simp only [streg, List.getD_cons_succ, List.getD_cons_zero]; rw [old 5 (by decide)]; rw [hrs 6 (by decide) (by decide) (by decide)]
      · simp only [streg, List.getD_cons_succ, List.getD_cons_zero]; rw [old 6 (by decide)]; rw [hrs 7 (by decide) (by decide) (by decide)]

/-! ## The whole compression -/

/-- Registers `1160 + i` hold word `i` of the compression. -/
theorem compressOps_eval (H : Vector UInt32 8) (M : Vector UInt32 16) :
    ∀ i, i < 8 → (evalOps (H.toList.map UInt32.toBitVec ++ M.toList.map UInt32.toBitVec) compressOps).getD
      (1160 + i) 0 = (H.toList.map UInt32.toBitVec).getD i 0 + (stB H M 64).getD i 0 := by
  intro i hi
  have hM0 : M.toList.map UInt32.toBitVec = schedB M 0 := rfl
  have hH : (H.toList.map UInt32.toBitVec).length = 8 := by simp
  rw [hM0]
  obtain ⟨⟨tV, htV⟩, hVlen, _⟩ := schedOps_eval _ M hH 48
  generalize hV : evalOps (H.toList.map UInt32.toBitVec ++ schedB M 0) (schedOps 48) = V at htV hVlen
  obtain ⟨⟨t0, ht0⟩, hlen, hsl, hslt, hv⟩ := roundOps_eval H M V hV 64 (Nat.le_refl _)
  generalize hvs : evalOps V (roundOps 64) = vs at ht0 hlen hv
  have hwf : ∀ op ∈ finalOps, op.WF vs.length := by
    intro op hop
    simp only [finalOps, List.mem_map, List.mem_range] at hop
    obtain ⟨j, hj, rfl⟩ := hop
    refine ⟨by rw [hlen]; omega, ?_⟩
    rw [hlen]; apply hslt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have heval : evalOps (H.toList.map UInt32.toBitVec ++ schedB M 0) compressOps =
      vs ++ finalOps.map (evalOp vs) := by
    rw [compressOps, evalOps_append, evalOps_append, hV, hvs]
    have := evalOps_local vs finalOps [] hwf
    simpa using this
  rw [heval, show 1160 = vs.length + 0 by rw [hlen], Nat.add_assoc, Nat.zero_add, getD_append_len]
  have hH0 : vs.getD i 0 = (H.toList.map UInt32.toBitVec).getD i 0 := by
    rw [ht0, htV, List.append_assoc, List.append_assoc, getD_append_lt (by rw [hH]; exact hi)]
  have hS := hv i hi
  simp only [finalOps, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, evalOp] at hH0 hS ⊢
  rw [hH0, hS]

theorem sha256Compress_toBitVec (H : Vector UInt32 8) (M : Vector UInt32 16) :
    (sha256Compress H M).toList.map UInt32.toBitVec =
      (List.range 8).map fun i => (H.toList.map UInt32.toBitVec).getD i 0 + (stB H M 64).getD i 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < 8 := by simpa using h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, Vector.getElem_toList]
  simp only [sha256Compress, Vector.getElem_ofFn, UInt32.toBitVec_add, stB]
  rw [getD_vec_toBitVec _ _ hi, getD_vec_toBitVec _ _ hi]
  rfl

/-- **`prog` computes the SHA-256 compression function** on every state and block. -/
theorem prog_eval (H : Vector UInt32 8) (M : Vector UInt32 16) :
    prog.eval (H.toList.map UInt32.toBitVec ++ M.toList.map UInt32.toBitVec) =
      (sha256Compress H M).toList.map UInt32.toBitVec := by
  rw [sha256Compress_toBitVec]
  simp only [Prog.eval, prog, List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [Function.comp_apply]
  exact compressOps_eval H M i (List.mem_range.1 hi)

/-! ## Well-formedness and advice words -/

theorem streg_length : ∀ r, (streg r).length = 8
  | 0 => rfl
  | _ + 1 => rfl

theorem streg_lt : ∀ r, ∀ x ∈ streg r, x < 264 + 14 * r
  | 0 => by intro x hx; simp [streg] at hx; omega
  | r + 1 => by
    intro x hx
    have ih := streg_lt r
    have hs : ∀ j, j < 8 → (streg r).getD j 0 < 264 + 14 * r := by
      intro j hj; apply ih
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [streg_length]; omega)]
      exact List.getElem_mem _
    simp only [streg, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (have := hs 0 (by decide); omega) | (have := hs 1 (by decide); omega) | (have := hs 2 (by decide); omega) | (have := hs 4 (by decide); omega) | (have := hs 5 (by decide); omega) | (have := hs 6 (by decide); omega)

theorem schedOps_wf : ∀ n, OpsWF 24 (schedOps n) ∧ (schedOps n).length = 5 * n
  | 0 => ⟨trivial, rfl⟩
  | n + 1 => by
    obtain ⟨hw, hl⟩ := schedOps_wf n
    have hb : OpsWF (24 + 5 * n) (relocate [wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n] (24 + 5 * n)
        schedBlock) := by
      simpa using relocate_wf (n := 24 + 5 * n)
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> exact wreg_lt n _ (by omega))
        schedBlock 0 (by simpa using schedBlock_wf)
    refine ⟨OpsWF.append hw (by rw [hl]; exact hb), ?_⟩
    simp [schedOps, hl, relocate, schedBlock]; omega

theorem roundOps_wf : ∀ r, r ≤ 64 → OpsWF 264 (roundOps r) ∧ (roundOps r).length = 14 * r
  | 0, _ => ⟨trivial, rfl⟩
  | r + 1, hr => by
    obtain ⟨hw, hl⟩ := roundOps_wf r (by omega)
    have hb : OpsWF (264 + 14 * r) (relocate (streg r ++ [wreg r]) (264 + 14 * r) (roundBlock (kB r))) := by
      have := relocate_wf (n := 264 + 14 * r) (ins := streg r ++ [wreg r])
        (by
          intro i hi; simp at hi
          rcases hi with hi | rfl
          · exact streg_lt r i hi
          · have : wreg r < 264 := by unfold wreg; split <;> omega
            omega)
        (roundBlock (kB r)) 0 (by simpa [streg_length] using roundBlock_wf _)
      simpa using this
    refine ⟨OpsWF.append hw (by rw [hl]; exact hb), ?_⟩
    simp [roundOps, hl, relocate, roundBlock]; omega

theorem compressOps_wf : OpsWF 24 compressOps ∧ compressOps.length = 1144 := by
  obtain ⟨hs, hsl⟩ := schedOps_wf 48
  obtain ⟨hr, hrl⟩ := roundOps_wf 64 (Nat.le_refl _)
  have hf : OpsWF 1160 finalOps := by
    apply OpsWF.of_forall (n := 1160) _ _ (Nat.le_refl _)
    intro op hop
    simp only [finalOps, List.mem_map, List.mem_range] at hop
    obtain ⟨j, hj, rfl⟩ := hop
    refine ⟨by omega, ?_⟩
    have := streg_lt 64 ((streg 64).getD j 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [streg_length]; omega)]
      exact List.getElem_mem _)
    omega
  refine ⟨OpsWF.append (OpsWF.append hs ?_) ?_, ?_⟩
  · rw [hsl]; exact hr
  · rw [List.length_append, hsl, hrl]; exact hf
  · rw [compressOps, List.length_append, List.length_append, hsl, hrl]; rfl

theorem prog_wf : prog.WF := by
  refine ⟨compressOps_wf.1, ?_⟩
  intro o ho
  simp only [prog, List.mem_map, List.mem_range] at ho
  obtain ⟨i, hi, rfl⟩ := ho
  simp only [prog, compressOps_wf.2]
  omega

theorem schedOps_advice : ∀ n, adviceCount (schedOps n) = 3 * n
  | 0 => rfl
  | n + 1 => by
    rw [schedOps, adviceCount_append, schedOps_advice n, adviceCount_relocate]
    show 3 * n + 3 = 3 * (n + 1)
    omega

theorem roundOps_advice : ∀ r, adviceCount (roundOps r) = 9 * r
  | 0 => rfl
  | r + 1 => by
    rw [roundOps, adviceCount_append, roundOps_advice r, adviceCount_relocate]
    show 9 * r + 9 = 9 * (r + 1)
    omega

/-- Advice words per block: `3` per schedule step, `9` per round, `8` final additions. -/
theorem prog_adviceWords : prog.adviceWords = 3 * 48 + 9 * 64 + 8 := by
  rw [Prog.adviceWords_eq]
  show adviceCount (schedOps 48 ++ roundOps 64 ++ finalOps) = _
  rw [adviceCount_append, adviceCount_append, schedOps_advice, roundOps_advice]
  rfl

example : prog.adviceWords = 728 := prog_adviceWords

-- FIPS 180-2 appendix B.1: the `"abc"` block from the initial hash value.
#guard prog.eval (shaH0.toList.map UInt32.toBitVec ++ abcBlock.toList.map UInt32.toBitVec) ==
  (sha256Compress shaH0 abcBlock).toList.map UInt32.toBitVec

end Dsig.Curves.Sha256Arx

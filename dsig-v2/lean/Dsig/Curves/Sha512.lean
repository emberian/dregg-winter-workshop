import Dsig.Curves.WordProg

/-!
# `Dsig.Curves.Sha512` — the SHA-512 compression function as a word program

`compress H M` is FIPS 180-4 section 6.4.2 for one 1024-bit block: the message schedule
`specW`, eighty rounds `roundSpec` with the functions of section 4.1.3, and the final
addition. `compressProg` is the same computation as a `WordProg` program (64 schedule blocks of
five instructions, 80 round blocks of fourteen, eight final additions); `compressProg_eval`
states that its output registers hold `compress H M`, so with `WordProg.compile_sound` the
emitted rows compute SHA-512's compression.
-/

namespace Dsig.Curves.Sha512

open Dsig.Compiler.SlabCircuit Dsig.Curves Dsig.Curves.WordProg

set_option autoImplicit false

/-! ## Specification (FIPS 180-4) -/

def K : List W64 := [
    0x428a2f98d728ae22#64, 0x7137449123ef65cd#64, 0xb5c0fbcfec4d3b2f#64, 0xe9b5dba58189dbbc#64,
    0x3956c25bf348b538#64, 0x59f111f1b605d019#64, 0x923f82a4af194f9b#64, 0xab1c5ed5da6d8118#64,
    0xd807aa98a3030242#64, 0x12835b0145706fbe#64, 0x243185be4ee4b28c#64, 0x550c7dc3d5ffb4e2#64,
    0x72be5d74f27b896f#64, 0x80deb1fe3b1696b1#64, 0x9bdc06a725c71235#64, 0xc19bf174cf692694#64,
    0xe49b69c19ef14ad2#64, 0xefbe4786384f25e3#64, 0x0fc19dc68b8cd5b5#64, 0x240ca1cc77ac9c65#64,
    0x2de92c6f592b0275#64, 0x4a7484aa6ea6e483#64, 0x5cb0a9dcbd41fbd4#64, 0x76f988da831153b5#64,
    0x983e5152ee66dfab#64, 0xa831c66d2db43210#64, 0xb00327c898fb213f#64, 0xbf597fc7beef0ee4#64,
    0xc6e00bf33da88fc2#64, 0xd5a79147930aa725#64, 0x06ca6351e003826f#64, 0x142929670a0e6e70#64,
    0x27b70a8546d22ffc#64, 0x2e1b21385c26c926#64, 0x4d2c6dfc5ac42aed#64, 0x53380d139d95b3df#64,
    0x650a73548baf63de#64, 0x766a0abb3c77b2a8#64, 0x81c2c92e47edaee6#64, 0x92722c851482353b#64,
    0xa2bfe8a14cf10364#64, 0xa81a664bbc423001#64, 0xc24b8b70d0f89791#64, 0xc76c51a30654be30#64,
    0xd192e819d6ef5218#64, 0xd69906245565a910#64, 0xf40e35855771202a#64, 0x106aa07032bbd1b8#64,
    0x19a4c116b8d2d0c8#64, 0x1e376c085141ab53#64, 0x2748774cdf8eeb99#64, 0x34b0bcb5e19b48a8#64,
    0x391c0cb3c5c95a63#64, 0x4ed8aa4ae3418acb#64, 0x5b9cca4f7763e373#64, 0x682e6ff3d6b2b8a3#64,
    0x748f82ee5defb2fc#64, 0x78a5636f43172f60#64, 0x84c87814a1f0ab72#64, 0x8cc702081a6439ec#64,
    0x90befffa23631e28#64, 0xa4506cebde82bde9#64, 0xbef9a3f7b2c67915#64, 0xc67178f2e372532b#64,
    0xca273eceea26619c#64, 0xd186b8c721c0c207#64, 0xeada7dd6cde0eb1e#64, 0xf57d4f7fee6ed178#64,
    0x06f067aa72176fba#64, 0x0a637dc5a2c898a6#64, 0x113f9804bef90dae#64, 0x1b710b35131c471b#64,
    0x28db77f523047d84#64, 0x32caab7b40c72493#64, 0x3c9ebe0a15c9bebc#64, 0x431d67c49c100d4c#64,
    0x4cc5d4becb3e42b6#64, 0x597f299cfc657e2a#64, 0x5fcb6fab3ad6faec#64, 0x6c44198c4a475817#64 ]

def Sig0 (x : W64) : W64 := (x.rotateRight 28 ^^^ x.rotateRight 34) ^^^ x.rotateRight 39
def Sig1 (x : W64) : W64 := (x.rotateRight 14 ^^^ x.rotateRight 18) ^^^ x.rotateRight 41
def sig0 (x : W64) : W64 := (x.rotateRight 1 ^^^ x.rotateRight 8) ^^^ (x >>> 7)
def sig1 (x : W64) : W64 := (x.rotateRight 19 ^^^ x.rotateRight 61) ^^^ (x >>> 6)
def ch (e f g : W64) : W64 := (e &&& f) ^^^ (~~~e &&& g)
def maj (a b c : W64) : W64 := ((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c)

/-- The message schedule after `n` steps: `W_0 .. W_{15 + n}`, each new word
`W_t = σ1(W_{t-2}) + W_{t-7} + σ0(W_{t-15}) + W_{t-16}`. -/
def schedN (M : List W64) : Nat → List W64
  | 0 => M
  | n + 1 =>
    let ws := schedN M n
    ws ++ [sig1 (ws.getD (n + 14) 0) + ws.getD (n + 9) 0 + sig0 (ws.getD (n + 1) 0) + ws.getD n 0]

/-- `W_t`. -/
def specW (M : List W64) (t : Nat) : W64 := (schedN M 64).getD t 0

/-- One round on the working variables `[a, b, c, d, e, f, g, h]`. -/
def roundSpec (s : List W64) (k w : W64) : List W64 :=
  let a := s.getD 0 0; let b := s.getD 1 0; let c := s.getD 2 0; let d := s.getD 3 0
  let e := s.getD 4 0; let f := s.getD 5 0; let g := s.getD 6 0; let h := s.getD 7 0
  let t1 := h + Sig1 e + ch e f g + k + w
  let t2 := Sig0 a + maj a b c
  [t1 + t2, a, b, c, d + t1, e, f, g]

def stAfter (H M : List W64) : Nat → List W64
  | 0 => H
  | r + 1 => roundSpec (stAfter H M r) (K.getD r 0) (specW M r)

/-- The compression function: eight words of state `H`, sixteen words of block `M`. -/
def compress (H M : List W64) : List W64 :=
  (List.range 8).map fun i => H.getD i 0 + (stAfter H M 80).getD i 0

/-- The rounds over a schedule `ws` given once (`stAfter` reads `specW M r`, which rebuilds the
whole schedule every round). -/
def stAfterW (H ws : List W64) : Nat → List W64
  | 0 => H
  | r + 1 => roundSpec (stAfterW H ws r) (K.getD r 0) (ws.getD r 0)

theorem stAfter_eq_W (H M : List W64) (r : Nat) : stAfter H M r = stAfterW H (schedN M 64) r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [stAfter, stAfterW, ih, specW]

/-- `compress` with the schedule and the 80 rounds computed once; compiled code runs this
(`compress_eq_fast`). -/
def compressFast (H M : List W64) : List W64 :=
  let st := stAfterW H (schedN M 64) 80
  (List.range 8).map fun i => H.getD i 0 + st.getD i 0

@[csimp] theorem compress_eq_fast : @compress = @compressFast := by
  funext H M
  simp only [compress, compressFast, stAfter_eq_W]

theorem ch_eq (e f g : W64) : ch e f g = (e &&& (f ^^^ g)) ^^^ g := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> simp_all

theorem maj_eq (a b c : W64) : maj a b c = ((a ^^^ b) &&& (b ^^^ c)) ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- SHA-512 initial hash value (FIPS 180-4 section 5.3.5). -/
def IV : List W64 := [0x6a09e667f3bcc908#64, 0xbb67ae8584caa73b#64, 0x3c6ef372fe94f82b#64,
  0xa54ff53a5f1d36f1#64, 0x510e527fade682d1#64, 0x9b05688c2b3e6c1f#64, 0x1f83d9abfb41bd6b#64,
  0x5be0cd19137e2179#64]

-- FIPS 180-2 appendix C.1: `SHA-512("abc")`, one padded block.
#guard compress IV
    [0x6162638000000000#64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18#64] ==
  [0xddaf35a193617aba#64, 0xcc417349ae204131#64, 0x12e6fa4e89a97ea2#64, 0x0a9eeee64b55d39a#64,
   0x2192992a274fc1a8#64, 0x36ba3c23a3feebbd#64, 0x454d4423643ce80e#64, 0x2a9ac94fa54ca49f#64]

/-! ## The program -/

def r64 (n : Nat) : SlabShiftOp := .rotr64 (UInt8.ofNat n)
def s64 (n : Nat) : SlabShiftOp := .srl (UInt8.ofNat n)

/-- Inputs `0: W_{t-2}, 1: W_{t-7}, 2: W_{t-15}, 3: W_{t-16}`; `W_t` in register 8. -/
def schedBlock : List WOp :=
  [ .lin [(0, r64 19), (0, r64 61), (0, s64 6)], .lin [(2, r64 1), (2, r64 8), (2, s64 7)],
    .add 4 1, .add 6 5, .add 7 3 ]

/-- Inputs `0..7: a..h, 8: W_t`; new `a` in register 22, new `e` in register 21. -/
def roundBlock (k : W64) : List WOp :=
  [ .lin [(4, r64 14), (4, r64 18), (4, r64 41)], .lin [(5, .id), (6, .id)], .andx 4 10 6,
    .add 7 9, .add 12 11, .addc 13 k, .add 14 8,
    .lin [(0, r64 28), (0, r64 34), (0, r64 39)], .lin [(0, .id), (1, .id)], .lin [(1, .id), (2, .id)],
    .andx 17 18 1, .add 16 19, .add 3 15, .add 15 20 ]

theorem schedBlock_wf : ProgWF 4 schedBlock := by decide
theorem roundBlock_wf (k : W64) : ProgWF 9 (roundBlock k) := by
  simp only [roundBlock, ProgWF, WOp.WF]; decide

theorem schedBlock_eval (x0 x1 x2 x3 : W64) :
    (evalProg [x0, x1, x2, x3] schedBlock).getD 8 0 = sig1 x0 + x1 + sig0 x2 + x3 := by
  simp [evalProg, evalOp, schedBlock, linVal, r64, s64, sig0, sig1, SlabShiftOp.eval,
    List.getD_eq_getElem?_getD]

theorem roundBlock_eval (k : W64) (s : List W64) (w : W64) (hs : s.length = 8) :
    let vs := evalProg (s ++ [w]) (roundBlock k)
    vs.getD 22 0 = (roundSpec s k w).getD 0 0 ∧ vs.getD 21 0 = (roundSpec s k w).getD 4 0 := by
  match s, hs with
  | [a, b, c, d, e, f, g, h], _ =>
    simp [evalProg, evalOp, roundBlock, linVal, r64, SlabShiftOp.eval, roundSpec, Sig0, Sig1, ch_eq,
      maj_eq, List.getD_eq_getElem?_getD]

/-! ## The whole compression -/

/-- Register of `W_t`: the message words are registers `8..23`, schedule block `j` writes `W_{16+j}`
to register `24 + 5 j + 4`. -/
def wreg (t : Nat) : Nat := if t < 16 then 8 + t else 24 + 5 * (t - 16) + 4

def schedOps : Nat → List WOp
  | 0 => []
  | n + 1 => schedOps n ++ relocate [wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n] (24 + 5 * n) schedBlock

/-- Registers of the working variables after `r` rounds. -/
def streg : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7]
  | r + 1 =>
    let s := streg r
    let n := 344 + 14 * r
    [n + 13, s.getD 0 0, s.getD 1 0, s.getD 2 0, n + 12, s.getD 4 0, s.getD 5 0, s.getD 6 0]

def roundOps : Nat → List WOp
  | 0 => []
  | r + 1 => roundOps r ++ relocate (streg r ++ [wreg r]) (344 + 14 * r) (roundBlock (K.getD r 0))

def finalOps : List WOp := (List.range 8).map fun i => .add i ((streg 80).getD i 0)

/-- Inputs: registers `0..7` the state `H`, `8..23` the block `M`. Output registers `1464..1471`. -/
def compressProg : List WOp := schedOps 64 ++ roundOps 80 ++ finalOps

theorem schedN_length (M : List W64) (hM : M.length = 16) : ∀ n, (schedN M n).length = 16 + n
  | 0 => by simp [schedN, hM]
  | n + 1 => by simp [schedN, schedN_length M hM n]; omega

theorem schedN_stable (M : List W64) (hM : M.length = 16) (n t : Nat) (ht : t < 16 + n) :
    (schedN M (n + 1)).getD t 0 = (schedN M n).getD t 0 := by
  simp only [schedN]
  exact getD_append_lt (by rw [schedN_length M hM]; exact ht)

theorem schedN_last (M : List W64) (hM : M.length = 16) (n : Nat) :
    (schedN M (n + 1)).getD (16 + n) 0 =
      sig1 ((schedN M n).getD (n + 14) 0) + (schedN M n).getD (n + 9) 0 +
        sig0 ((schedN M n).getD (n + 1) 0) + (schedN M n).getD n 0 := by
  simp only [schedN]
  have := getD_append_len (schedN M n)
    [sig1 ((schedN M n).getD (n + 14) 0) + (schedN M n).getD (n + 9) 0 +
      sig0 ((schedN M n).getD (n + 1) 0) + (schedN M n).getD n 0] 0
  rw [schedN_length M hM] at this
  simpa using this

theorem wreg_lt (n t : Nat) (ht : t < 16 + n) : wreg t < 24 + 5 * n := by
  unfold wreg; split <;> omega

theorem schedOps_eval (H M : List W64) (hH : H.length = 8) (hM : M.length = 16) :
    ∀ n, (∃ t, evalProg (H ++ M) (schedOps n) = H ++ M ++ t) ∧
      (evalProg (H ++ M) (schedOps n)).length = 24 + 5 * n ∧
      ∀ t, t < 16 + n → (evalProg (H ++ M) (schedOps n)).getD (wreg t) 0 = (schedN M n).getD t 0
  | 0 => by
    refine ⟨⟨[], by simp [schedOps, evalProg]⟩, by simp [schedOps, evalProg, hH, hM], ?_⟩
    intro t ht
    simp only [schedOps, evalProg, schedN, wreg, if_pos ht]
    rw [show 8 + t = H.length + t by omega, getD_append_len]
  | n + 1 => by
    obtain ⟨⟨t0, ht0⟩, hlen, hv⟩ := schedOps_eval H M hH hM n
    generalize hvs : evalProg (H ++ M) (schedOps n) = vs at ht0 hlen hv
    have hins : ∀ i ∈ [wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n], i < vs.length := by
      intro i hi; simp at hi; rw [hlen]
      rcases hi with rfl | rfl | rfl | rfl <;> exact wreg_lt n _ (by omega)
    have hrel := evalProg_relocate hins schedBlock [] (by simpa using schedBlock_wf)
    simp only [List.append_nil] at hrel
    rw [hlen] at hrel
    have hstep : evalProg (H ++ M) (schedOps (n + 1)) = vs ++
        (evalProg ([wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n].map fun i => vs.getD i 0)
          schedBlock).drop 4 := by
      rw [schedOps, evalProg_append, hvs, relocate, hrel]; rfl
    have hl2 : (evalProg ([wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n].map fun i => vs.getD i 0)
        schedBlock).length = 9 := by simp [evalProg_length, schedBlock]
    refine ⟨⟨t0 ++ _, by rw [hstep, ht0, List.append_assoc]⟩,
      by rw [hstep, List.length_append, List.length_drop, hl2, hlen]; omega, ?_⟩
    intro t ht
    rw [hstep]
    by_cases hlt : t < 16 + n
    · rw [getD_append_lt (by rw [hlen]; exact wreg_lt n t hlt), hv t hlt, schedN_stable M hM n t hlt]
    · have ht' : t = 16 + n := by omega
      subst ht'
      have hw : wreg (16 + n) = vs.length + 4 := by rw [hlen]; simp [wreg]; omega
      rw [hw, getD_append_len, getD_drop, schedN_last M hM n]
      simp only [List.map_cons, List.map_nil]
      rw [hv _ (by omega), hv _ (by omega), hv _ (by omega), hv _ (by omega)]
      exact schedBlock_eval _ _ _ _

theorem roundSpec_length (s : List W64) (k w : W64) : (roundSpec s k w).length = 8 := rfl

theorem stAfter_length (H M : List W64) (hH : H.length = 8) : ∀ r, (stAfter H M r).length = 8
  | 0 => hH
  | _ + 1 => roundSpec_length _ _ _

theorem list8_ext {xs : List Nat} {vs : List W64} {ys : List W64} (hx : xs.length = 8) (hy : ys.length = 8)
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

theorem roundOps_eval (H M V : List W64) (hH : H.length = 8) (hM : M.length = 16)
    (hV : evalProg (H ++ M) (schedOps 64) = V) :
    ∀ r, r ≤ 80 → (∃ t, evalProg V (roundOps r) = V ++ t) ∧ (evalProg V (roundOps r)).length = 344 + 14 * r ∧
      (streg r).length = 8 ∧ (∀ x ∈ streg r, x < 344 + 14 * r) ∧
      ∀ i, i < 8 → (evalProg V (roundOps r)).getD ((streg r).getD i 0) 0 = (stAfter H M r).getD i 0 := by
  obtain ⟨⟨tV, htV⟩, hVlen, hVw⟩ := schedOps_eval H M hH hM 64
  rw [hV] at htV hVlen hVw
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨⟨[], by simp [roundOps, evalProg]⟩, by simp [roundOps, evalProg, hVlen], rfl, ?_, ?_⟩
    · intro x hx; simp [streg] at hx; omega
    · intro i hi
      simp only [roundOps, evalProg, stAfter]
      have hs : (streg 0).getD i 0 = i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hs, htV, List.append_assoc, getD_append_lt (by rw [hH]; exact hi)]
  | succ r ih =>
    intro hr
    obtain ⟨⟨t0, ht0⟩, hlen, hsl, hslt, hv⟩ := ih (by omega)
    generalize hvs : evalProg V (roundOps r) = vs at ht0 hlen hv
    have hwr : wreg r < 344 := by unfold wreg; split <;> omega
    have hins : ∀ i ∈ streg r ++ [wreg r], i < vs.length := by
      intro i hi; rw [hlen]; simp at hi
      rcases hi with hi | rfl
      · exact hslt i hi
      · omega
    have hrel := evalProg_relocate hins (roundBlock (K.getD r 0)) [] (by simpa [hsl] using roundBlock_wf _)
    simp only [List.append_nil] at hrel
    rw [hlen] at hrel
    have hw : vs.getD (wreg r) 0 = (schedN M 64).getD r 0 := by
      rw [ht0, getD_append_lt (by rw [hVlen]; omega)]; exact hVw r (by omega)
    have hsw : specW M r = (schedN M 64).getD r 0 := rfl
    rw [← hsw] at hw
    have hst := stAfter_length H M hH r
    have hv' := hv
    simp only [stAfter]
    generalize stAfter H M r = st at hv' hst ⊢
    generalize specW M r = wr at hw ⊢
    have hmap : (streg r ++ [wreg r]).map (fun i => vs.getD i 0) = st ++ [wr] := by
      rw [List.map_append, list8_ext hsl hst hv', List.map_cons, List.map_nil, hw]
    have hl9 : (streg r ++ [wreg r]).length = 9 := by simp [hsl]
    rw [hmap, hl9] at hrel
    have hstep : evalProg V (roundOps (r + 1)) = vs ++ (evalProg (st ++ [wr]) (roundBlock (K.getD r 0))).drop 9 := by
      rw [roundOps, evalProg_append, hvs, relocate, hrel]
    have hl2 : (evalProg (st ++ [wr]) (roundBlock (K.getD r 0))).length = 23 := by
      rw [evalProg_length]; simp [hst, roundBlock]
    obtain ⟨ea, ee⟩ := roundBlock_eval (K.getD r 0) st wr hst
    refine ⟨⟨t0 ++ _, by rw [hstep, ht0, List.append_assoc]⟩,
      by rw [hstep, List.length_append, List.length_drop, hl2, hlen]; omega, rfl, ?_, ?_⟩
    · intro x hx
      simp only [streg, List.mem_cons, List.mem_nil_iff, or_false] at hx
      have hs : ∀ j, j < 8 → (streg r).getD j 0 < 344 + 14 * r := by
        intro j hj; apply hslt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | (have := hs 0 (by decide); omega) | (have := hs 1 (by decide); omega) | (have := hs 2 (by decide); omega) | (have := hs 4 (by decide); omega) | (have := hs 5 (by decide); omega) | (have := hs 6 (by decide); omega)
    · intro i hi
      rw [hstep]
      have old : ∀ j, j < 8 → (vs ++ (evalProg (st ++ [wr]) (roundBlock (K.getD r 0))).drop 9).getD
          ((streg r).getD j 0) 0 = st.getD j 0 := by
        intro j hj
        rw [getD_append_lt (by rw [hlen]; apply hslt; rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _), hv' j hj]
      have new : ∀ k, (vs ++ (evalProg (st ++ [wr]) (roundBlock (K.getD r 0))).drop 9).getD
          (344 + 14 * r + k) 0 = (evalProg (st ++ [wr]) (roundBlock (K.getD r 0))).getD (9 + k) 0 := by
        intro k; rw [← hlen, getD_append_len, getD_drop]
      have hrs : ∀ j, j < 8 → j ≠ 0 → j ≠ 4 →
          (roundSpec st (K.getD r 0) wr).getD j 0 = st.getD (j - 1) 0 := by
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

/-- **The program computes the compression function.** Registers `1464 + i` hold word `i` of
`compress H M`. -/
theorem compressProg_eval (H M : List W64) (hH : H.length = 8) (hM : M.length = 16) :
    ∀ i, i < 8 → (evalProg (H ++ M) compressProg).getD (1464 + i) 0 = (compress H M).getD i 0 := by
  intro i hi
  obtain ⟨⟨tV, htV⟩, hVlen, _⟩ := schedOps_eval H M hH hM 64
  generalize hV : evalProg (H ++ M) (schedOps 64) = V at htV hVlen
  obtain ⟨⟨t0, ht0⟩, hlen, hsl, hslt, hv⟩ := roundOps_eval H M V hH hM hV 80 (Nat.le_refl _)
  generalize hvs : evalProg V (roundOps 80) = vs at ht0 hlen hv
  have hwf : ∀ op ∈ finalOps, op.WF vs.length := by
    intro op hop
    simp only [finalOps, List.mem_map, List.mem_range] at hop
    obtain ⟨j, hj, rfl⟩ := hop
    refine ⟨by rw [hlen]; omega, ?_⟩
    rw [hlen]; apply hslt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have heval : evalProg (H ++ M) compressProg = vs ++ finalOps.map (evalOp vs) := by
    rw [compressProg, evalProg_append, evalProg_append, hV, hvs]
    have := evalProg_local vs finalOps [] hwf
    simpa using this
  rw [heval, show 1464 = vs.length + 0 by rw [hlen], Nat.add_assoc, Nat.zero_add, getD_append_len]
  have hH0 : vs.getD i 0 = H.getD i 0 := by
    rw [ht0, htV, List.append_assoc, List.append_assoc, getD_append_lt (by rw [hH]; exact hi)]
  have hS := hv i hi
  simp only [finalOps, compress, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, Function.comp, evalOp] at hH0 hS ⊢
  rw [hH0, hS]

end Dsig.Curves.Sha512

namespace Dsig.Curves.Sha512
open Dsig.Curves.WordProg
theorem streg_length : ∀ r, (streg r).length = 8
  | 0 => rfl
  | _ + 1 => rfl

theorem streg_lt : ∀ r, ∀ x ∈ streg r, x < 344 + 14 * r
  | 0 => by intro x hx; simp [streg] at hx; omega
  | r + 1 => by
    intro x hx
    have ih := streg_lt r
    have hs : ∀ j, j < 8 → (streg r).getD j 0 < 344 + 14 * r := by
      intro j hj; apply ih
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [streg_length]; omega)]
      exact List.getElem_mem _
    simp only [streg, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (have := hs 0 (by decide); omega) | (have := hs 1 (by decide); omega) | (have := hs 2 (by decide); omega) | (have := hs 4 (by decide); omega) | (have := hs 5 (by decide); omega) | (have := hs 6 (by decide); omega)

theorem schedOps_wf : ∀ n, ProgWF 24 (schedOps n) ∧ (schedOps n).length = 5 * n
  | 0 => ⟨trivial, rfl⟩
  | n + 1 => by
    obtain ⟨hw, hl⟩ := schedOps_wf n
    have hb : ProgWF (24 + 5 * n) (relocate [wreg (n + 14), wreg (n + 9), wreg (n + 1), wreg n] (24 + 5 * n)
        schedBlock) := by
      simpa using relocate_wf (n := 24 + 5 * n)
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> exact wreg_lt n _ (by omega))
        schedBlock 0 (by simpa using schedBlock_wf)
    refine ⟨ProgWF.append hw (by rw [hl]; exact hb), ?_⟩
    simp [schedOps, hl, relocate, schedBlock]; omega

theorem roundOps_wf : ∀ r, r ≤ 80 → ProgWF 344 (roundOps r) ∧ (roundOps r).length = 14 * r
  | 0, _ => ⟨trivial, rfl⟩
  | r + 1, hr80 => by
    obtain ⟨hw, hl⟩ := roundOps_wf r (by omega)
    have hb : ProgWF (344 + 14 * r) (relocate (streg r ++ [wreg r]) (344 + 14 * r) (roundBlock (K.getD r 0))) := by
      have := relocate_wf (n := 344 + 14 * r) (ins := streg r ++ [wreg r])
        (by
          intro i hi; simp at hi
          rcases hi with hi | rfl
          · exact streg_lt r i hi
          · have : wreg r < 344 := by unfold wreg; split <;> omega
            omega)
        (roundBlock (K.getD r 0)) 0 (by simpa [streg_length] using roundBlock_wf _)
      simpa using this
    refine ⟨ProgWF.append hw (by rw [hl]; exact hb), ?_⟩
    simp [roundOps, hl, relocate, roundBlock]; omega

theorem compressProg_wf : ProgWF 24 compressProg := by
  obtain ⟨hs, hsl⟩ := schedOps_wf 64
  obtain ⟨hr, hrl⟩ := roundOps_wf 80 (Nat.le_refl _)
  have hf : ProgWF 1464 finalOps := by
    have hloc : ∀ (ops : List WOp) (n : Nat), (∀ op ∈ ops, op.WF 1464) → 1464 ≤ n → ProgWF n ops := by
      intro ops
      induction ops with
      | nil => intro _ _ _; trivial
      | cons o os ih =>
        intro n h hn
        refine ⟨?_, ih (n + 1) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) (by omega)⟩
        have := h o (List.mem_cons_self ..)
        cases o with
        | add a b => exact ⟨by have := this.1; omega, by have := this.2; omega⟩
        | addc a c => exact (by have := this; simp only [WOp.WF] at this ⊢; omega)
        | lin ts => intro t ht; have := this t ht; omega
        | andx a b c => exact ⟨by have := this.1; omega, by have := this.2.1; omega, by have := this.2.2; omega⟩
    apply hloc _ _ _ (Nat.le_refl _)
    intro op hop
    simp only [finalOps, List.mem_map, List.mem_range] at hop
    obtain ⟨j, hj, rfl⟩ := hop
    refine ⟨by omega, ?_⟩
    have := streg_lt 80 ((streg 80).getD j 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [streg_length]; omega)]
      exact List.getElem_mem _)
    omega
  refine ProgWF.append (ProgWF.append hs ?_) ?_
  · rw [hsl]; exact hr
  · rw [List.length_append, hsl, hrl]; exact hf
end Dsig.Curves.Sha512

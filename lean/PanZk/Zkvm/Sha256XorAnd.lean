import PanZk.Zkvm.XorAnd
import Dsig.Emit.RealCryptoDescriptors

/-! # `PanZk.Zkvm.Sha256XorAnd` — the SHA-256 compression as AND constraints over `GF(2)`

`compressW` builds FIPS 180-4 §6.2.2 on words of forms (`PanZk.Zkvm.XorAnd`): the input wires
are `H_in` (word `i`, bit `j` at wire `32 i + j`) and the block (word `i`, bit `j` at
`256 + 32 i + j`); `Σ0, Σ1, σ0, σ1` are forms; `Ch` and `Maj` are one AND row per bit, by

    Ch(e, f, g) = g + e (f + g)        Maj(a, b, c) = b + (a + b)(b + c)

and every addition modulo `2^32` is `addW` (32 rows, no committed carry).

`sha256_xorand_sound`: if an assignment satisfies `shaCircuit` and its input wires hold `hin`
and `m`, its output forms hold `Dsig.Emit.RealCrypto.sha256Compress hin m`, the specification
that `Dsig.Emit.RealCrypto.Sound.sha256Compress_sound` proves the `F_p` descriptor against. Any
assignment of the input wires holds some `hin` and `m` (`Denotes.input`), so a satisfying
assignment certifies a block that compresses its `H_in` to its outputs. -/

namespace PanZk.Zkvm.Sha256XorAnd

open PanZk.Zkvm.XorAnd
open Dsig.Emit.RealCrypto (rotr bigSigma0 bigSigma1 smallSigma0 smallSigma1 chF majF shaK
  schedPrefix scheduleList roundStep roundState sha256Compress)

set_option autoImplicit false

/-! ## The circuit -/

def zeroW : Word := constW 0

def bigS0W (x : Word) : Word := xorW (xorW (rotrW x 2) (rotrW x 13)) (rotrW x 22)
def bigS1W (x : Word) : Word := xorW (xorW (rotrW x 6) (rotrW x 11)) (rotrW x 25)
def smallS0W (x : Word) : Word := xorW (xorW (rotrW x 7) (rotrW x 18)) (shrW x 3)
def smallS1W (x : Word) : Word := xorW (xorW (rotrW x 17) (rotrW x 19)) (shrW x 10)

def chW (e f g : Word) : B Word := do
  let t ← andW e (xorW f g)
  pure (xorW g t)

def majW (a b c : Word) : B Word := do
  let t ← andW (xorW a b) (xorW b c)
  pure (xorW b t)

/-- `W_0 .. W_(15 + n)`, as `schedPrefix`. -/
def schedW (m : Vector Word 16) : Nat → B (List Word)
  | 0 => pure m.toList
  | n + 1 => do
    let ws ← schedW m n
    let s1 ← addW (smallS1W (ws.getD (n + 14) zeroW)) (ws.getD (n + 9) zeroW)
    let s2 ← addW s1 (smallS0W (ws.getD (n + 1) zeroW))
    let s3 ← addW s2 (ws.getD n zeroW)
    pure (ws ++ [s3])

/-- One round, as `roundStep`. -/
def roundW (s : Vector Word 8) (k : UInt32) (wt : Word) : B (Vector Word 8) := do
  let t1a ← addW s[7] (bigS1W s[4])
  let ch ← chW s[4] s[5] s[6]
  let t1b ← addW t1a ch
  let t1c ← addW t1b (constW k)
  let t1 ← addW t1c wt
  let maj ← majW s[0] s[1] s[2]
  let t2 ← addW (bigS0W s[0]) maj
  let a ← addW t1 t2
  let e ← addW s[3] t1
  pure #v[a, s[0], s[1], s[2], e, s[4], s[5], s[6]]

/-- The working variables entering round `t`, as `roundState`. -/
def roundsW (hin : Vector Word 8) (ws : List Word) : Nat → B (Vector Word 8)
  | 0 => pure hin
  | t + 1 => do
    let s ← roundsW hin ws t
    roundW s (UInt32.ofNat (shaK.getD t 0)) (ws.getD t zeroW)

/-- `H_out[i] = H_in[i] + v[i]` for `i < 8`, the result listing `H_out[i] .. H_out[7]`. -/
def feedW (hin v : Vector Word 8) (i : Nat) : B (List Word) :=
  if h : i < 8 then do
    let o ← addW hin[i] v[i]
    let os ← feedW hin v (i + 1)
    pure (o :: os)
  else pure []
termination_by 8 - i

def compressW (hin : Vector Word 8) (m : Vector Word 16) : B (List Word) := do
  let ws ← schedW m 48
  let v ← roundsW hin ws 64
  feedW hin v 0

def hinW : Vector Word 8 := Vector.ofFn fun i => inputW (32 * i.val)
def blockW : Vector Word 16 := Vector.ofFn fun i => inputW (256 + 32 * i.val)

/-- The builder's run from the 768 input wires. -/
def shaRun : Out (List Word) := (compressW hinW blockW).run 768

/-- The circuit: 768 inputs, the rows of `shaRun`, and its 256 output forms (word `i`, bit `j` at
position `32 i + j`). -/
def shaCircuit : Circuit :=
  circuit 768 (compressW hinW blockW) fun out => out.flatMap fun x => x.toList

/-! ## Bit lemmas for the specification's word functions -/

theorem rotr_bit (u : UInt32) (r : Nat) (h : r < 32) (i : Nat) (hi : i < 32) :
    (rotr u (UInt32.ofNat r)).toBitVec.getLsbD i = u.toBitVec.getLsbD ((i + r) % 32) := by
  unfold rotr
  have e1 : ((UInt32.ofNat r).toBitVec % 32).toNat = r := by
    simp [BitVec.toNat_umod]; omega
  have e2 : ((32 - UInt32.ofNat r).toBitVec % 32).toNat = (32 - r) % 32 := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub]; omega
  rw [UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft, BitVec.getLsbD_or,
    BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', e1, e2, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  by_cases hc : i + r < 32
  · rw [Nat.mod_eq_of_lt hc, Nat.add_comm r i]
    by_cases h0 : r = 0
    · subst h0; simp [hi]
    · have : i < (32 - r) % 32 := by omega
      simp [this]
  · rw [BitVec.getLsbD_of_ge _ (r + i) (by omega)]
    have : (i + r) % 32 = i - (32 - r) % 32 := by omega
    have : ¬ i < (32 - r) % 32 := by omega
    simp_all

theorem shr_bit (u : UInt32) (r : Nat) (h : r < 32) (i : Nat) :
    (u >>> UInt32.ofNat r).toBitVec.getLsbD i = u.toBitVec.getLsbD (r + i) := by
  have e1 : ((UInt32.ofNat r).toBitVec % 32).toNat = r := by
    simp [BitVec.toNat_umod]; omega
  rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', e1, BitVec.getLsbD_ushiftRight]

theorem chF_eq (e f g : UInt32) : chF e f g = g ^^^ (e &&& (f ^^^ g)) := by
  unfold chF; apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases e.toBitVec.getLsbD i <;> cases f.toBitVec.getLsbD i <;> cases g.toBitVec.getLsbD i <;> rfl

theorem majF_eq (a b c : UInt32) : majF a b c = b ^^^ ((a ^^^ b) &&& (b ^^^ c)) := by
  unfold majF; apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl

/-! ## Soundness of the word functions -/

section
variable {w : Nat → Bool}

theorem Denotes.rotrS {x : Word} {u : UInt32} (hx : Denotes w x u) (r : Nat) (h : r < 32) :
    Denotes w (rotrW x r) (rotr u (UInt32.ofNat r)) := by
  intro i hi
  simp only [rotrW, Vector.getElem_ofFn]
  rw [hx _ (Nat.mod_lt _ (by decide)), rotr_bit u r h i hi]

theorem Denotes.shrS {x : Word} {u : UInt32} (hx : Denotes w x u) (r : Nat) (h : r < 32) :
    Denotes w (shrW x r) (u >>> UInt32.ofNat r) := by
  intro i hi
  simp only [shrW, Vector.getElem_ofFn]
  rw [shr_bit u r h i]
  split
  · rw [hx _ (by omega), Nat.add_comm]
  · rw [Lin.val_const, BitVec.getLsbD_of_ge _ _ (by omega)]

theorem Denotes.bigS0 {x : Word} {u : UInt32} (hx : Denotes w x u) : Denotes w (bigS0W x) (bigSigma0 u) :=
  ((Denotes.rotrS hx 2 (by decide)).xor (Denotes.rotrS hx 13 (by decide))).xor (Denotes.rotrS hx 22 (by decide))

theorem Denotes.bigS1 {x : Word} {u : UInt32} (hx : Denotes w x u) : Denotes w (bigS1W x) (bigSigma1 u) :=
  ((Denotes.rotrS hx 6 (by decide)).xor (Denotes.rotrS hx 11 (by decide))).xor (Denotes.rotrS hx 25 (by decide))

theorem Denotes.smallS0 {x : Word} {u : UInt32} (hx : Denotes w x u) :
    Denotes w (smallS0W x) (smallSigma0 u) :=
  ((Denotes.rotrS hx 7 (by decide)).xor (Denotes.rotrS hx 18 (by decide))).xor (Denotes.shrS hx 3 (by decide))

theorem Denotes.smallS1 {x : Word} {u : UInt32} (hx : Denotes w x u) :
    Denotes w (smallS1W x) (smallSigma1 u) :=
  ((Denotes.rotrS hx 17 (by decide)).xor (Denotes.rotrS hx 19 (by decide))).xor (Denotes.shrS hx 10 (by decide))

end

theorem chW_sound (e f g : Word) (E F G : UInt32) :
    Sound (chW e f g) fun w z => Denotes w e E → Denotes w f F → Denotes w g G → Denotes w z (chF E F G) := by
  refine Sound.bind (Denotes.and (u := E) (v := F ^^^ G)) fun t => Sound.pure _ ?_
  intro w ht he hf hg
  rw [chF_eq]
  exact hg.xor (ht he (hf.xor hg))

theorem majW_sound (a b c : Word) (A Bv C : UInt32) :
    Sound (majW a b c) fun w z => Denotes w a A → Denotes w b Bv → Denotes w c C → Denotes w z (majF A Bv C) := by
  refine Sound.bind (Denotes.and (u := A ^^^ Bv) (v := Bv ^^^ C)) fun t => Sound.pure _ ?_
  intro w ht ha hb hc
  rw [majF_eq]
  exact hb.xor (ht (ha.xor hb) (hb.xor hc))

/-- Every word of `s` denotes the matching word of `S`. -/
def Denotes8 (w : Nat → Bool) (s : Vector Word 8) (S : Vector UInt32 8) : Prop :=
  ∀ (i : Nat) (h : i < 8), Denotes w s[i] S[i]

theorem roundW_sound (s : Vector Word 8) (S : Vector UInt32 8) (k : UInt32) (wt : Word) (W : UInt32) :
    Sound (roundW s k wt) fun w s' => Denotes8 w s S → Denotes w wt W → Denotes8 w s' (roundStep S k W) := by
  unfold roundW
  refine Sound.bind (Denotes.add (u := S[7]) (v := bigSigma1 S[4])) fun t1a => ?_
  refine Sound.bind (chW_sound s[4] s[5] s[6] S[4] S[5] S[6]) fun ch => ?_
  refine Sound.bind (Denotes.add (u := S[7] + bigSigma1 S[4]) (v := chF S[4] S[5] S[6])) fun t1b => ?_
  refine Sound.bind (Denotes.add (u := S[7] + bigSigma1 S[4] + chF S[4] S[5] S[6]) (v := k)) fun t1c => ?_
  refine Sound.bind (Denotes.add (u := S[7] + bigSigma1 S[4] + chF S[4] S[5] S[6] + k) (v := W)) fun t1 => ?_
  refine Sound.bind (majW_sound s[0] s[1] s[2] S[0] S[1] S[2]) fun maj => ?_
  refine Sound.bind (Denotes.add (u := bigSigma0 S[0]) (v := majF S[0] S[1] S[2])) fun t2 => ?_
  refine Sound.bind (Denotes.add (u := S[7] + bigSigma1 S[4] + chF S[4] S[5] S[6] + k + W)
    (v := bigSigma0 S[0] + majF S[0] S[1] S[2])) fun a => ?_
  refine Sound.bind (Denotes.add (u := S[3]) (v := S[7] + bigSigma1 S[4] + chF S[4] S[5] S[6] + k + W))
    fun e => Sound.pure _ ?_
  intro w he ha ht2 hmaj ht1 ht1c ht1b hch ht1a hs hW
  have h := fun i (hi : i < 8) => hs i hi
  have vt1a := ht1a (h 7 (by decide)) (Denotes.bigS1 (h 4 (by decide)))
  have vch := hch (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide))
  have vt1 := ht1 (ht1c (ht1b vt1a vch) (Denotes.const w k)) hW
  have vt2 := ht2 (Denotes.bigS0 (h 0 (by decide))) (hmaj (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)))
  have va := ha vt1 vt2
  have ve := he (h 3 (by decide)) vt1
  intro i hi
  match i, hi with
  | 0, _ => exact va
  | 1, _ => exact h 0 (by decide)
  | 2, _ => exact h 1 (by decide)
  | 3, _ => exact h 2 (by decide)
  | 4, _ => exact ve
  | 5, _ => exact h 4 (by decide)
  | 6, _ => exact h 5 (by decide)
  | 7, _ => exact h 6 (by decide)

theorem roundsW_sound (hin : Vector Word 8) (H : Vector UInt32 8) (ws : List Word) (Ws : Nat → UInt32) :
    ∀ t, Sound (roundsW hin ws t) fun w s => Denotes8 w hin H → (∀ j, Denotes w (ws.getD j zeroW) (Ws j)) →
      Denotes8 w s (roundState H Ws t)
  | 0 => Sound.pure _ fun _ hh _ => hh
  | t + 1 => by
    refine Sound.bind (roundsW_sound hin H ws Ws t) fun s => ?_
    refine (roundW_sound s (roundState H Ws t) (UInt32.ofNat (shaK.getD t 0)) (ws.getD t zeroW) (Ws t)).mono ?_
    intro w s' hs' hs hh hw
    exact hs' (hs hh hw) (hw t)

theorem getD_append_left {α : Type} {l r : List α} {j : Nat} {d : α} (h : j < l.length) :
    (l ++ r).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {α : Type} {l r : List α} {j : Nat} {d : α} (h : l.length ≤ j) :
    (l ++ r).getD j d = r.getD (j - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_of_length_le {α : Type} {l : List α} {j : Nat} {d : α} (h : l.length ≤ j) : l.getD j d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem schedPrefix_length (m : Vector UInt32 16) : ∀ n, (schedPrefix m n).length = 16 + n
  | 0 => by simp [schedPrefix]
  | n + 1 => by simp [schedPrefix, schedPrefix_length m n]; omega

theorem schedW_sound (mw : Vector Word 16) (M : Vector UInt32 16) :
    ∀ n, Sound (schedW mw n) fun w l => (∀ (j : Nat) (h : j < 16), Denotes w mw[j] M[j]) →
      l.length = 16 + n ∧ ∀ j, j < 16 + n → Denotes w (l.getD j zeroW) ((schedPrefix M n).getD j 0)
  | 0 => by
    refine Sound.pure _ fun w hm => ⟨by simp, fun j hj => ?_⟩
    have := hm j (by omega)
    simpa [schedPrefix, List.getD_eq_getElem?_getD, hj] using this
  | n + 1 => by
    refine Sound.bind (schedW_sound mw M n) fun ws => ?_
    refine Sound.bind (Denotes.add (u := smallSigma1 ((schedPrefix M n).getD (n + 14) 0))
      (v := (schedPrefix M n).getD (n + 9) 0)) fun s1 => ?_
    refine Sound.bind (Denotes.add (u := smallSigma1 ((schedPrefix M n).getD (n + 14) 0) +
      (schedPrefix M n).getD (n + 9) 0) (v := smallSigma0 ((schedPrefix M n).getD (n + 1) 0))) fun s2 => ?_
    refine Sound.bind (Denotes.add (u := smallSigma1 ((schedPrefix M n).getD (n + 14) 0) +
      (schedPrefix M n).getD (n + 9) 0 + smallSigma0 ((schedPrefix M n).getD (n + 1) 0))
      (v := (schedPrefix M n).getD n 0)) fun s3 => Sound.pure _ ?_
    intro w hs3 hs2 hs1 hws hm
    obtain ⟨hlen, hden⟩ := hws hm
    have v3 := hs3 (hs2 (hs1 (Denotes.smallS1 (hden _ (by omega))) (hden _ (by omega)))
      (Denotes.smallS0 (hden _ (by omega)))) (hden _ (by omega))
    have hlen' := schedPrefix_length M n
    refine ⟨by simp [hlen]; omega, fun j hj => ?_⟩
    simp only [schedPrefix]
    by_cases hj' : j < 16 + n
    · rw [getD_append_left (by omega), getD_append_left (by omega)]
      exact hden j hj'
    · have hj16 : j = 16 + n := by omega
      subst hj16
      rw [getD_append_right (by omega), getD_append_right (by omega)]
      simp only [hlen, hlen', Nat.sub_self]
      simpa using v3

theorem feedW_sound (hin v : Vector Word 8) (H V : Vector UInt32 8) (i : Nat) :
    Sound (feedW hin v i) fun w l => Denotes8 w hin H → Denotes8 w v V →
      ∀ j, i ≤ j → (hj : j < 8) → Denotes w (l.getD (j - i) zeroW) (H[j] + V[j]) := by
  unfold feedW
  split
  · rename_i h
    refine Sound.bind (Denotes.add (u := H[i]) (v := V[i])) fun o => ?_
    refine Sound.bind (feedW_sound hin v H V (i + 1)) fun os => Sound.pure _ ?_
    intro w hos ho hh hv j hij hj
    by_cases hji : j = i
    · subst hji; simpa using ho (hh j h) (hv j h)
    · have hk : j - i = (j - (i + 1)) + 1 := by omega
      rw [hk, List.getD_cons_succ]
      exact hos hh hv j (by omega) hj
  · refine Sound.pure _ fun _ _ _ j hij hj => absurd hj (by omega)
termination_by 8 - i

theorem compressW_sound (hin : Vector Word 8) (mw : Vector Word 16) (H : Vector UInt32 8) (M : Vector UInt32 16) :
    Sound (compressW hin mw) fun w out => Denotes8 w hin H → (∀ (j : Nat) (h : j < 16), Denotes w mw[j] M[j]) →
      ∀ (i : Nat) (hi : i < 8), Denotes w (out.getD i zeroW) (sha256Compress H M)[i] := by
  unfold compressW
  refine Sound.bind (schedW_sound mw M 48) fun ws => ?_
  refine Sound.bind (roundsW_sound hin H ws (fun t => (scheduleList M).getD t 0) 64) fun v => ?_
  refine (feedW_sound hin v H (roundState H (fun t => (scheduleList M).getD t 0) 64) 0).mono ?_
  intro w out hout hv hws hh hm i hi
  obtain ⟨hlen, hden⟩ := hws hm
  have hall : ∀ j, Denotes w (ws.getD j zeroW) ((scheduleList M).getD j 0) := by
    intro j
    by_cases hj : j < 64
    · exact hden j (by omega)
    · have l2 : (scheduleList M).length = 64 := schedPrefix_length M 48
      rw [getD_of_length_le (by omega), getD_of_length_le (by omega)]
      exact Denotes.const w 0
  have := hout hh (hv hh hall) i (Nat.zero_le _) hi
  simpa [sha256Compress] using this

/-! ## The circuit's theorem -/

/-- **Soundness.** An assignment that satisfies `shaCircuit` and whose input wires hold `hin`
(word `i`, bit `j` at wire `32 i + j`) and `m` (at `256 + 32 i + j`) has output forms holding
`sha256Compress hin m`: output `32 i + j` is bit `j` of word `i`. -/
theorem sha256_xorand_sound (w : Nat → Bool) (hsat : Sat shaCircuit w) (hin : Vector UInt32 8)
    (m : Vector UInt32 16)
    (hH : ∀ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32), w (32 * i + j) = hin[i].toBitVec.getLsbD j)
    (hM : ∀ (i : Nat) (_ : i < 16) (j : Nat) (_ : j < 32), w (256 + 32 * i + j) = m[i].toBitVec.getLsbD j) :
    ∀ (i : Nat) (_ : i < 8) (j : Nat) (_ : j < 32),
      (shaRun.val.getD i zeroW)[j].val w = (sha256Compress hin m)[i].toBitVec.getLsbD j := by
  have h := (compressW_sound hinW blockW hin m).circuit 768 _ w hsat
  intro i hi j hj
  refine h (fun i hi j hj => ?_) (fun i hi j hj => ?_) i hi j hj
  · simpa [hinW, inputW] using hH i hi j hj
  · simpa [blockW, inputW, Nat.add_assoc] using hM i hi j hj


end PanZk.Zkvm.Sha256XorAnd

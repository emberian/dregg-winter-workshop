import Dsig.Emit.MlDsa.Spec

/-! # The Keccak state as 1600 bits

`laneBit st n` is bit `n mod 64` of lane `n / 64`, the layout of the `keccak24` calls of the
descriptor (`dsig-piop` packs bit `j` of an instance into `s[j / 64]` at position `j mod 64`).
`ofBits` packs 1600 bits into a state, `ofBits_laneBit` / `laneBit_ofBits` are the two round
trips, and `laneBit_xorBytes`, `stateByte_testBit` are absorbing and squeezing at bit level.
-/
namespace Dsig.Emit.MlDsa

set_option autoImplicit false

def laneBit (st : Array UInt64) (n : Nat) : Bool := (st.getD (n / 64) 0).toNat.testBit (n % 64)

/-- `Σ_{b < k} 2^b [g b]`. -/
def natOfBits (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => natOfBits g k + (if g k then 2 ^ k else 0)

theorem natOfBits_lt (g : Nat → Bool) : ∀ k, natOfBits g k < 2 ^ k
  | 0 => by simp [natOfBits]
  | k + 1 => by
    have := natOfBits_lt g k
    simp only [natOfBits, Nat.pow_succ]
    split <;> omega

theorem natOfBits_testBit (g : Nat → Bool) : ∀ k m, (natOfBits g k).testBit m = (decide (m < k) && g m)
  | 0, m => by simp [natOfBits, Nat.zero_testBit]
  | k + 1, m => by
    have ih := natOfBits_testBit g k
    have hlt := natOfBits_lt g k
    have e : natOfBits g (k + 1) = 2 ^ k * (if g k then 1 else 0) + natOfBits g k := by
      simp only [natOfBits]; split <;> omega
    rw [e, Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_trichotomy m k with h | h | h
    · simp only [h, ite_true, ih, decide_true, Bool.true_and, show m < k + 1 by omega]
    · subst h
      simp only [Nat.lt_irrefl, ite_false, Nat.sub_self, show m < m + 1 by omega, decide_true,
        Bool.true_and]
      cases g m <;> simp
    · simp only [show ¬ m < k by omega, ite_false, show ¬ m < k + 1 by omega, decide_false,
        Bool.false_and]
      have : m - k ≥ 1 := by omega
      split
      · exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      · simp [Nat.zero_testBit]

/-- The state with bits `f 0 .. f 1599`. -/
def ofBits (f : Nat → Bool) : Array UInt64 :=
  Array.ofFn (n := 25) fun l => UInt64.ofNat (natOfBits (fun b => f (64 * l.val + b)) 64)

theorem ofBits_size (f : Nat → Bool) : (ofBits f).size = 25 := by simp [ofBits]

theorem laneBit_ofBits (f : Nat → Bool) (n : Nat) (hn : n < 1600) : laneBit (ofBits f) n = f n := by
  unfold laneBit ofBits
  have hl : n / 64 < 25 := by omega
  simp [Array.getD, hl, natOfBits_testBit, Nat.mod_eq_of_lt (natOfBits_lt _ 64),
    Nat.mod_lt _ (by decide : 64 > 0)]
  congr 1
  omega

theorem natOfBits_congr (g g' : Nat → Bool) : ∀ k, (∀ b, b < k → g b = g' b) →
    natOfBits g k = natOfBits g' k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [natOfBits, natOfBits_congr g g' k (fun b hb => h b (by omega)), h k (by omega)]

theorem ofBits_congr (f g : Nat → Bool) (h : ∀ n, n < 1600 → f n = g n) : ofBits f = ofBits g := by
  unfold ofBits
  congr 1
  funext l
  rw [natOfBits_congr _ _ 64 (fun b hb => h _ (by have := l.isLt; omega))]

theorem get!_eq (a : Array UInt64) (i : Nat) : a[i]! = a.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, getElem!_def]; cases a[i]? <;> rfl

theorem toNat_toUInt64 (n : Nat) : n.toUInt64.toNat = n % 2 ^ 64 := UInt64.toNat_ofNat'

theorem ofBits_laneBit (st : Array UInt64) (h : st.size = 25) : ofBits (laneBit st) = st := by
  apply Array.ext
  · rw [ofBits_size, h]
  · intro i h1 h2
    simp only [ofBits, Array.getElem_ofFn]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (natOfBits_lt _ 64)]
    apply Nat.eq_of_testBit_eq
    intro m
    rw [natOfBits_testBit]
    by_cases hm : m < 64
    · simp only [hm, decide_true, Bool.true_and, laneBit]
      rw [show (64 * i + m) / 64 = i by omega, show (64 * i + m) % 64 = m by omega]
      simp [Array.getD, show i < st.size by omega]
    · simp only [hm, decide_false, Bool.false_and]
      symm
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (st[i]).toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))

theorem laneBit_set! (st : Array UInt64) (l : Nat) (v : UInt64) (n : Nat) :
    laneBit (st.set! l v) n =
      if n / 64 = l ∧ l < st.size then v.toNat.testBit (n % 64) else laneBit st n := by
  unfold laneBit
  simp only [Array.set!, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hl : l = n / 64
  · subst hl
    by_cases hs : n / 64 < st.size <;> simp [hs]
  · simp only [hl, ite_false]
    have : ¬ (n / 64 = l ∧ l < st.size) := fun h => hl h.1.symm
    simp only [this, ite_false]

/-- One absorbed byte. -/
def xorStep (st : Array UInt64) (bi : UInt8 × Nat) : Array UInt64 :=
  st.set! (bi.2 / 8) (st[bi.2 / 8]! ^^^ (bi.1.toUInt64 <<< (8 * (bi.2 % 8)).toUInt64))

theorem xorBytes_eq (st : Array UInt64) (bs : List UInt8) : xorBytes st bs = bs.zipIdx.foldl xorStep st := rfl

theorem laneBit_xorStep (st : Array UInt64) (hs : st.size = 25) (b : UInt8) (L : Nat) (hL : L < 200)
    (n : Nat) :
    laneBit (xorStep st (b, L)) n = (laneBit st n ^^ (decide (n / 8 = L) && b.toNat.testBit (n % 8))) := by
  unfold xorStep
  rw [laneBit_set!]
  simp only [hs, show L / 8 < 25 by omega, and_true]
  by_cases hl : n / 64 = L / 8
  · simp only [hl, ite_true, get!_eq, UInt64.toNat_xor, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      toNat_toUInt64, Nat.testBit_xor]
    unfold laneBit
    rw [hl]
    congr 1
    have h8 : 8 * (L % 8) % 2 ^ 64 % 64 = 8 * (L % 8) := by omega
    rw [h8, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    have hb := b.toNat_lt
    by_cases hnl : n / 8 = L
    · simp only [hnl, decide_true, Bool.true_and, show n % 64 < 64 by omega,
        show n % 64 ≥ 8 * (L % 8) by omega]
      congr 1; omega
    · simp only [hnl, decide_false, Bool.false_and, show n % 64 < 64 by omega, decide_true,
        Bool.true_and]
      by_cases hge : n % 64 ≥ 8 * (L % 8)
      · simp only [hge, decide_true, Bool.true_and]
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
      · simp [hge]
  · simp only [hl, ite_false]
    have : ¬ n / 8 = L := by omega
    simp [this]

theorem xorStep_size (st : Array UInt64) (bi : UInt8 × Nat) : (xorStep st bi).size = st.size := by
  simp [xorStep]

/-- **Absorbing at bit level.** Any block that fits the 25 lanes, at either SHAKE rate. -/
theorem laneBit_xorBytes (st : Array UInt64) (hs : st.size = 25) (bs : List UInt8) (hb : bs.length ≤ 200)
    (n : Nat) :
    laneBit (xorBytes st bs) n =
      (laneBit st n ^^ (decide (n / 8 < bs.length) && (bs.getD (n / 8) 0).toNat.testBit (n % 8))) := by
  have key : ∀ k, k ≤ bs.length →
      ((bs.take k).zipIdx.foldl xorStep st).size = 25 ∧
      laneBit ((bs.take k).zipIdx.foldl xorStep st) n =
        (laneBit st n ^^ (decide (n / 8 < k) && (bs.getD (n / 8) 0).toNat.testBit (n % 8))) := by
    intro k
    induction k with
    | zero => intro _; simp [hs]
    | succ k ih =>
      intro hk
      obtain ⟨hsz, hbit⟩ := ih (by omega)
      have hget : bs[k]? = some (bs.getD k 0) := by
        simp [List.getD, List.getElem?_eq_getElem (show k < bs.length by omega)]
      rw [List.take_succ, hget, Option.toList_some, List.zipIdx_append, List.foldl_append]
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add,
        List.length_take, show min k bs.length = k by omega]
      refine ⟨by rw [xorStep_size, hsz], ?_⟩
      rw [laneBit_xorStep _ hsz _ _ (by omega) n, hbit]
      by_cases hnk : n / 8 = k
      · simp only [hnk, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.xor_false, decide_true,
          Bool.true_and, show k < k + 1 by omega]
      · by_cases hlt : n / 8 < k
        · simp only [hnk, decide_false, Bool.false_and, Bool.xor_false, hlt, decide_true,
            show n / 8 < k + 1 by omega]
        · simp only [hnk, decide_false, Bool.false_and, Bool.xor_false, hlt,
            show ¬ n / 8 < k + 1 by omega]
  have := (key bs.length (Nat.le_refl _)).2
  rw [List.take_length] at this
  rw [xorBytes_eq]
  exact this

theorem xorBytes_size (st : Array UInt64) (bs : List UInt8) : (xorBytes st bs).size = st.size := by
  rw [xorBytes_eq]
  generalize bs.zipIdx = L
  induction L generalizing st with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, xorStep_size]

/-- **Squeezing at bit level.** -/
theorem stateByte_testBit (st : Array UInt64) (i b : Nat) :
    (stateByte st i).toNat.testBit b = (decide (b < 8) && laneBit st (8 * i + b)) := by
  unfold stateByte laneBit
  rw [UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow, UInt64.toNat_shiftRight, toNat_toUInt64,
    Nat.testBit_shiftRight, get!_eq]
  by_cases hb : b < 8
  · simp only [hb, decide_true, Bool.true_and]
    rw [show (8 * i + b) / 64 = i / 8 by omega, show (8 * i + b) % 64 = 8 * (i % 8) % 2 ^ 64 % 64 + b by
      omega]
  · simp [hb]

theorem keccakRound_size (a : Array UInt64) (rc : UInt64) : (keccakRound a rc).size = 25 := by
  dsimp only [keccakRound]; rw [Array.size_set!, Array.size_ofFn]

theorem foldl_keccakRound_size (L : List UInt64) :
    ∀ (a : Array UInt64), L ≠ [] → (L.foldl keccakRound a).size = 25 := by
  induction L with
  | nil => intro _ h; exact absurd rfl h
  | cons x xs ih =>
    intro a _
    rw [List.foldl_cons]
    by_cases hx : xs = []
    · subst hx; rw [List.foldl_nil]; exact keccakRound_size a x
    · exact ih _ hx

theorem keccakF_size (a : Array UInt64) : (keccakF a).size = 25 := by
  have h : keccakF a = keccakRC.toList.foldl keccakRound a := (Array.foldl_toList _).symm
  rw [h]
  exact foldl_keccakRound_size _ a (List.ne_nil_of_length_pos (by decide))

end Dsig.Emit.MlDsa

import SolanaLift.Path.LowerWord
import SolanaLift.Path.Lift

/-!
# Bytes: input reads, byte selects, concatenations, endianness

The atoms of a lowered expression are words the circuit already holds (`Inputs`): the input
bytes (`byte j`), and the free parameters (`var i`); any other expression may be given as a held
word as well. Everything a path does with bytes is wiring over them:

* `catW` assembles a little-endian value from parts, each part's low byte at its position. A
  part already known to be a byte (`byteValued`) whose form has bare-word terms costs nothing; any
  other part costs one AND row and one word (its byte mask).
* An input read `rd w o` of the bytes `o, …, o + n - 1` is `catW` of their held words: no word
  and no row (`readBytes_val`).
* A byte select `bsel i v` is a shift of `v` and one AND row (`bselW`).
* `le16`/`le32` are one AND row, `le64` nothing (`endianW`). The byte swaps `be16`/`be32`/`be64`
  are not lowered yet: they are the concatenation of `2`/`4`/`8` byte selects in reverse order,
  and what is missing is the bit-level proof that `bswap16`/`bswap32`/`bswap64` equal it.

`catVal_bit` is the one bit-level fact the rest reduce to.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## Held words -/

/-- Expressions the circuit already holds, each with a form holding its value: the atoms'
public words, and every node already lowered. -/
abbrev Inputs := List (E × SlabLin)

def Inputs.find (ins : Inputs) (e : E) : Option SlabLin :=
  (ins.find? (fun p => decide (p.1 = e))).map (·.2)

/-- Every held form holds its expression's value. -/
def InputsHold (w : Nat → BitVec 64) (ρ : Env) (ins : Inputs) : Prop :=
  ∀ e l, (e, l) ∈ ins → l.eval w = (e.eval ρ).toBitVec

theorem Inputs.find_mem {ins : Inputs} {e : E} {i : SlabLin} (h : ins.find e = some i) :
    (e, i) ∈ ins := by
  unfold Inputs.find at h
  obtain ⟨⟨e', i'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [decide_eq_true_eq] at hp
  subst hp
  exact hm

theorem Inputs.not_mem_of_find {ins : Inputs} {e : E} (h : ins.find e = none) :
    e ∉ ins.map Prod.fst := by
  unfold Inputs.find at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  intro hm
  obtain ⟨⟨e', i⟩, hm2, he⟩ := List.mem_map.mp hm
  simp only at he
  subst he
  exact absurd (decide_eq_true rfl) (h _ hm2)

theorem Inputs.find_of_mem {ins : Inputs} {e : E} (h : e ∈ ins.map Prod.fst) :
    ∃ i : SlabLin, ins.find e = some i := by
  cases hf : ins.find e with
  | some i => exact ⟨i, rfl⟩
  | none => exact absurd h (Inputs.not_mem_of_find hf)

theorem InputsHold.find {w : Nat → BitVec 64} {ρ : Env} {ins : Inputs} (h : InputsHold w ρ ins)
    {e : E} {i : SlabLin} (hf : ins.find e = some i) : i.eval w = (e.eval ρ).toBitVec :=
  h e i (Inputs.find_mem hf)

/-! ## Little-endian assembly -/

/-- The value whose byte `k + j` is the low byte of the `j`-th entry. -/
def catVal : Nat → List (BitVec 64) → BitVec 64
  | _, [] => 0#64
  | k, v :: vs => ((v &&& 0xFF#64) <<< (8 * k)) ^^^ catVal (k + 1) vs

theorem catVal_bit : ∀ (vs : List (BitVec 64)) (k t : Nat), t < 64 →
    (catVal k vs).getLsbD t =
      (decide (8 * k ≤ t) && decide (t < 8 * (k + vs.length)) &&
        (vs.getD (t / 8 - k) 0#64).getLsbD (t % 8))
  | [], k, t, _ => by simp [catVal]
  | v :: vs, k, t, ht => by
    rw [catVal, BitVec.getLsbD_xor, catVal_bit vs (k + 1) t ht, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and]
    have h255 : ∀ j, (0xFF#64).getLsbD j = decide (j < 8) := by
      intro j
      rw [show (0xFF#64) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 8
      · simp [hj, show j < 64 by omega]
      · simp [hj]
    rw [h255]
    simp only [List.length_cons]
    by_cases h1 : t < 8 * k
    · simp [h1, show ¬ 8 * k ≤ t by omega, show ¬ 8 * (k + 1) ≤ t by omega]
    by_cases h2 : t < 8 * (k + 1)
    · have e1 : t / 8 - k = 0 := by omega
      have e2 : t - 8 * k = t % 8 := by omega
      simp [h1, ht, e1, e2, show ¬ 8 * (k + 1) ≤ t by omega, show 8 * k ≤ t by omega,
        show t % 8 < 8 by omega, show t < 8 * (k + (vs.length + 1)) by omega]
    · have e1 : t / 8 - k = (t / 8 - (k + 1)) + 1 := by omega
      simp [h1, e1, show 8 * k ≤ t by omega, show 8 * (k + 1) ≤ t by omega,
        show ¬ t - 8 * k < 8 by omega, show (k + (vs.length + 1)) = (k + 1 + vs.length) by omega]

theorem catVal_congr (g : BitVec 64 → BitVec 64) (hg : ∀ v, g v &&& 0xFF#64 = v &&& 0xFF#64) :
    ∀ (k : Nat) (vs : List (BitVec 64)), catVal k (vs.map g) = catVal k vs
  | _, [] => rfl
  | k, v :: vs => by simp only [List.map_cons, catVal, hg, catVal_congr g hg (k + 1) vs]

theorem and255_of_lt {v : BitVec 64} (h : v.toNat < 256) : v &&& 0xFF#64 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xFF#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt h

/-- Part `k` of a concatenation: the low byte of `p.1` at byte `k`. `p.2` says `p.1` is already a
byte. -/
def partW (k : Nat) (p : SlabLin × Bool) : SlabM SlabLin :=
  if p.1.terms = [] then pure (SlabLin.const ((p.1.constWord &&& 0xFF#64) <<< (8 * k)))
  else if p.2 then shiftW (.sll (UInt8.ofNat (8 * k))) p.1
  else do
    let u ← shiftW (.sll (UInt8.ofNat (8 * k))) p.1
    andL u (SlabLin.const (0xFF#64 <<< (8 * k)))

theorem partW_noPub (k : Nat) (p : SlabLin × Bool) : NoPub (partW k p) := by
  unfold partW
  split
  · exact NoPub.pure _
  split
  · exact shiftW_noPub _ _
  · exact NoPub.bind (shiftW_noPub _ _) fun _ => andL_noPub _ _

theorem eval_of_terms_nil (w : Nat → BitVec 64) {l : SlabLin} (h : l.terms = []) :
    l.eval w = l.constWord := by
  rw [eval_eq, h]; exact BitVec.xor_zero

theorem partW_sound (w : Nat → BitVec 64) (k : Nat) (hk : k < 8) (p : SlabLin × Bool)
    (hb : p.2 = true → (p.1.eval w).toNat < 256) :
    SlabSound w (partW k p) (fun r => r.eval w = (p.1.eval w &&& 0xFF#64) <<< (8 * k)) := by
  unfold partW
  split
  · rename_i h
    exact SlabSound.pure w _ (by rw [eval_const, eval_of_terms_nil w h])
  split
  · rename_i _ h
    refine (shiftW_sound w _ (sll_linear _) _).weaken fun r hr => ?_
    rw [hr, eval_sll' (by omega), and255_of_lt (hb h)]
  · apply (shiftW_sound w _ (sll_linear _) _).step; intro u hu
    refine (andL_sound w _ _).weaken fun r hr => ?_
    rw [hr, hu, eval_sll' (by omega), eval_const, BitVec.shiftLeft_and_distrib]

/-- The concatenation of the low bytes of `ps`, the first at byte `k`. -/
def catW : Nat → List (SlabLin × Bool) → SlabM SlabLin
  | _, [] => pure SlabLin.zero
  | k, p :: ps => do
    let x ← partW k p
    let r ← catW (k + 1) ps
    return x.xor r

theorem catW_noPub : ∀ (k : Nat) (ps : List (SlabLin × Bool)), NoPub (catW k ps)
  | _, [] => NoPub.pure _
  | k, _ :: ps => NoPub.bind (partW_noPub _ _) fun _ =>
      NoPub.bind (catW_noPub (k + 1) ps) fun _ => NoPub.pure _

theorem catW_sound (w : Nat → BitVec 64) : ∀ (k : Nat) (ps : List (SlabLin × Bool)),
    k + ps.length ≤ 8 → (∀ p ∈ ps, p.2 = true → (p.1.eval w).toNat < 256) →
    SlabSound w (catW k ps) (fun r => r.eval w = catVal k (ps.map (·.1.eval w)))
  | _, [], _, _ => SlabSound.pure w _ rfl
  | k, p :: ps, hl, hb => by
    simp only [List.length_cons] at hl
    unfold catW
    apply (partW_sound w k (by omega) p (hb p List.mem_cons_self)).step; intro x hx
    apply (catW_sound w (k + 1) ps (by omega) fun q hq => hb q (List.mem_cons_of_mem _ hq)).step
    intro r hr
    apply SlabSound.pure
    rw [eval_xor, hx, hr]
    rfl

/-! ## Input reads -/

/-- The held words of input bytes `o, …, o + n - 1`, when all are held. -/
def bytesFrom (ins : Inputs) (o : Nat) : Nat → Option (List SlabLin)
  | 0 => some []
  | n + 1 => do
    let i ← ins.find (.byte o)
    let r ← bytesFrom ins (o + 1) n
    pure (i :: r)

theorem bytesFrom_spec {ins : Inputs} : ∀ {o n : Nat} {is : List SlabLin}, bytesFrom ins o n = some is →
    is.length = n ∧ ∀ k, k < n → ins.find (.byte (o + k)) = some (is.getD k SlabLin.zero)
  | _, 0, is, h => by
    simp only [bytesFrom, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | o, n + 1, is, h => by
    simp only [bytesFrom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨i, hi, r, hr, rfl⟩ := h
    obtain ⟨hl, hk⟩ := bytesFrom_spec hr
    refine ⟨by simp [hl], fun k hk' => ?_⟩
    match k with
    | 0 => simpa using hi
    | k + 1 =>
      have := hk k (by omega)
      rw [show o + 1 + k = o + (k + 1) by omega] at this
      simpa using this

/-- Every byte `o, …, o + n - 1` is among `keys`. -/
def bytesHeld (keys : List E) (o n : Nat) : Bool :=
  (List.range n).all fun k => decide (E.byte (o + k) ∈ keys)

theorem bytesFrom_of_held {ins : Inputs} : ∀ {o n : Nat}, bytesHeld (ins.map Prod.fst) o n = true →
    ∃ is, bytesFrom ins o n = some is
  | _, 0, _ => ⟨[], rfl⟩
  | o, n + 1, h => by
    simp only [bytesHeld, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    obtain ⟨i, hi⟩ := Inputs.find_of_mem (h 0 (by omega))
    obtain ⟨r, hr⟩ := bytesFrom_of_held (o := o + 1) (n := n) (by
      simp only [bytesHeld, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro k hk
      have := h (k + 1) (by omega)
      rwa [show o + (k + 1) = o + 1 + k by omega] at this)
    refine ⟨i :: r, ?_⟩
    simp only [bytesFrom, Nat.add_zero] at hi ⊢
    rw [hi, hr]
    rfl

/-- The parts of an input read: the bytes' held words, each a byte. -/
def byteParts (is : List SlabLin) : List (SlabLin × Bool) := is.map fun i => (i, true)

theorem byte_lt (x : UInt8) : x.toUInt64.toBitVec.toNat < 256 := by
  rw [UInt8.toBitVec_toUInt64, BitVec.toNat_setWidth]
  have := x.toBitVec.isLt
  omega

theorem readBytes_val (w : Nat → BitVec 64) (ρ : Env) (ins : Inputs) (hins : InputsHold w ρ ins)
    (wd : MemWidth) (o : Nat) (is : List SlabLin) (h : bytesFrom ins o wd.bytes.toNat = some is) :
    catVal 0 ((byteParts is).map (·.1.eval w)) = (readInput ρ.input wd o).toBitVec ∧
      ∀ p ∈ byteParts is, p.2 = true → (p.1.eval w).toNat < 256 := by
  obtain ⟨hl, hk⟩ := bytesFrom_spec h
  have hn : wd.bytes.toNat ≤ 8 := by cases wd <;> decide
  have hval : ∀ k, k < wd.bytes.toNat →
      ((byteParts is).map (·.1.eval w)).getD k 0#64 = (ρ.input.get! (o + k)).toUInt64.toBitVec := by
    intro k hk'
    have hkl : k < is.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, byteParts, List.getElem?_map,
      List.getElem?_eq_getElem hkl]
    simp only [Option.map_some, Option.getD_some]
    have := hins.find (hk k hk')
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl] at this
    simp only [Option.getD_some] at this
    rw [this]
    rfl
  refine ⟨BitVec.eq_of_getLsbD_eq fun t ht => ?_, ?_⟩
  · rw [catVal_bit _ 0 t ht, readInput_bit]
    unfold byteBit
    simp only [Nat.mul_zero, Nat.zero_le, decide_true, Bool.true_and, Nat.zero_add, Nat.sub_zero,
      List.length_map, byteParts, hl]
    by_cases h1 : t < 8 * wd.bytes.toNat
    · simp only [h1, decide_true, Bool.true_and]
      rw [show List.map (fun p => p.1.eval w) (List.map (fun i => (i, true)) is) =
        (byteParts is).map (·.1.eval w) from rfl, hval (t / 8) (by omega), u8_to64_bit]
      simp [show t % 8 < 8 by omega]
    · simp [h1]
  · intro p hp _
    simp only [byteParts, List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hi
    have := hins.find (hk k (by omega))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] at this
    simp only [Option.getD_some] at this
    rw [this]
    simp only [E.eval]
    exact byte_lt _

/-! ## Byte selects -/

/-- Byte `i` of `x`: a shift and one AND row. -/
def bselW (i : Nat) (x : SlabLin) : SlabM SlabLin := do
  let u ← shiftW (.srl (UInt8.ofNat (8 * i))) x
  andL u (SlabLin.const 255#64)

theorem bselW_noPub (i : Nat) (x : SlabLin) : NoPub (bselW i x) :=
  NoPub.bind (shiftW_noPub _ _) fun _ => andL_noPub _ _

theorem bsel_toBitVec (v : UInt64) (i : Nat) (hi : i < 8) :
    ((v >>> (8 * i).toUInt64) &&& 255).toBitVec = (v.toBitVec >>> (8 * i)) &&& 255#64 := by
  rw [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]
  have h := shift8 i hi
  have h2 : ((8 * i).toUInt64).toBitVec.toNat = 8 * i := h
  rw [h2]
  have h3 : 8 * i % (64 : BitVec 64).toNat = 8 * i := by
    show 8 * i % 64 = 8 * i
    omega
  rw [h3]
  rfl

theorem bselW_sound (w : Nat → BitVec 64) (i : Nat) (hi : i < 8) (x : SlabLin) :
    SlabSound w (bselW i x) (fun r => r.eval w = (x.eval w >>> (8 * i)) &&& 255#64) := by
  unfold bselW
  apply (shiftW_sound w _ (srl_linear _) x).step; intro u hu
  refine (andL_sound w _ _).weaken fun r hr => ?_
  rw [hr, hu, eval_srl' (by omega), eval_const]

/-! ## Expressions that are bytes -/

/-- Expressions whose value is below `256`. -/
def byteValued : E → Bool
  | .byte _ => true
  | .bsel _ _ => true
  | .k c => decide (c.toNat < 256)
  | _ => false

theorem byteValued_lt (ρ : Env) : ∀ e : E, byteValued e = true → (e.eval ρ).toBitVec.toNat < 256
  | .byte j, _ => byte_lt _
  | .bsel i v, _ => by
    simp only [E.eval, UInt64.toBitVec_and, BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  | .k c, h => by
    simp only [byteValued, decide_eq_true_eq] at h
    exact h
  | .var _, h | .cat .., h | .alu .., h | .endian .., h | .rd .., h => by simp [byteValued] at h

/-- The bytes of a concatenation of width `wd`, all eight given. -/
theorem cat_val (ρ : Env) (wd : MemWidth) (bs : List E) (hl : bs.length = 8) :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] →
    ((E.cat wd b0 b1 b2 b3 b4 b5 b6 b7).eval ρ).toBitVec =
      catVal 0 ((bs.take wd.bytes.toNat).map fun b => (b.eval ρ).toBitVec) := by
  intro b0 b1 b2 b3 b4 b5 b6 b7 hbs
  subst hbs
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [E.eval, window_bit, catVal_bit _ 0 t ht]
  have hn : wd.bytes.toNat ≤ 8 := by cases wd <;> decide
  simp only [Nat.mul_zero, Nat.zero_le, decide_true, Bool.true_and, Nat.zero_add, Nat.sub_zero,
    List.length_map, List.length_take, List.length_cons, List.length_nil]
  rw [show min wd.bytes.toNat 8 = wd.bytes.toNat from Nat.min_eq_left hn]
  by_cases h1 : t < 8 * wd.bytes.toNat
  · simp only [h1, decide_true, Bool.true_and]
    have hj : t / 8 < wd.bytes.toNat := by omega
    have hr : t % 8 < 8 := by omega
    generalize t / 8 = j at hj ⊢
    generalize t % 8 = r at hr ⊢
    have hj8 : j < 8 := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_take, ite_eq_left hj]
    match j, hj8 with
    | 0, _ => simp [hr]
    | 1, _ => simp [hr]
    | 2, _ => simp [hr]
    | 3, _ => simp [hr]
    | 4, _ => simp [hr]
    | 5, _ => simp [hr]
    | 6, _ => simp [hr]
    | 7, _ => simp [hr]
  · simp [h1]

/-! ## Endianness -/

/-- An endianness conversion to little-endian of `x`; the big-endian ones are not lowered. -/
def endianW (k : EndianKind) (x : SlabLin) : SlabM SlabLin :=
  match k with
  | .le16 => andL x (SlabLin.const 0xFFFF#64)
  | .le32 => andL x (SlabLin.const 0xFFFFFFFF#64)
  | _ => pure x

/-- The conversions `endianW` lowers. -/
def endianLowered : EndianKind → Bool
  | .le16 | .le32 | .le64 => true
  | _ => false

theorem endianW_noPub (k : EndianKind) (x : SlabLin) : NoPub (endianW k x) := by
  unfold endianW
  split
  · exact andL_noPub _ _
  · exact andL_noPub _ _
  · exact NoPub.pure _

theorem endianW_sound (w : Nat → BitVec 64) (k : EndianKind) (hk : endianLowered k = true)
    (x : SlabLin) (v : UInt64) (hx : x.eval w = v.toBitVec) :
    SlabSound w (endianW k x) (fun r => r.eval w = (evalEndian k v).toBitVec) := by
  cases k with
  | le16 => exact (andL_sound w _ _).weaken fun r h => by rw [h, hx, eval_const]; rfl
  | le32 => exact (andL_sound w _ _).weaken fun r h => by rw [h, hx, eval_const]; rfl
  | le64 => exact SlabSound.pure w _ hx
  | be16 | be32 | be64 => simp [endianLowered] at hk

end SolanaLift.Path

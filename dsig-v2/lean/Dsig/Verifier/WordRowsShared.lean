import Dsig.Verifier.WordRowsBlocks
import Dsig.Piop.TwistMultilinear

/-! # `Dsig.Verifier.WordRowsShared`: blocks with one template, contracted together

`Dsig.Verifier.WordRowsBlocks.block_eq` states a block's step weight in closed form,
`Block.weightAt = hi · Σ_c refCoeff c · refSum c`: `refCoeff` is the template's coefficient of
reference code `c` (its terms with that code, weighted by row, side and shift), `refSum` the
instances' sum of the words that code reads. A banked circuit places the same template in several
sub-banks (the banked JoinSplit key: ten Keccak chunk templates, each in three blocks of 32, 4 and
2 instances), so the Solana verifier contracts the template once for all of them
(`dsig-solana-wire` `slab.rs`: `crank_rotation_classes`, `contract_class`).

* `classAt_eq`: for blocks that share their rows and their template variables, the sum of their
  weights is one template contraction, `Σ_c refCoeff c · Σ_m hi_m · refSum_m c`, the instance
  sums of each code first added across the blocks with each block's sub-cube selector `hi_m`. The
  references may be anything; codes past a block's own references contribute nothing.
* `strideSum_tile`: when a reference's stride is `2^L · s` (the verifier's 16-word tiles,
  `L = 4`), its instance sum is the low factor of its first word, `eq(ρ_w[..L], off mod 2^L)`,
  times the instance sum of the word's high part, `strideSum r_k ρ_w[L..] (off / 2^L) s count`.
* `classSum_tile`: for a class whose code `c` reads word `o_m + c` of member `m` at stride
  `2^L · s_m`, all `o_m` equal modulo `2^L` (`l0`): the summed instance sums of code `c` are the
  low factor `eq(ρ_w[..L], (l0 + c) mod 2^L)` times `Ŝ((l0 + c) / 2^L)`, with
  `Ŝ j = Σ_m hi_m · strideSum r_k,m ρ_w[L..] (o_m / 2^L + j) s_m count_m` one sum per 16-word strip
  `j`: the verifier's strip sums (`strip_sum`, a slot's window), combined across the class, times
  one low factor per reference.
* `constClass_eq`: the static part of `Block.constAt` (template constants times the instances'
  prefix sum, `constBase · eqPrefixSum`) of blocks whose rows carry the same constants is the
  leader's `constBase` once times the summed `hi_m · eqPrefixSum_m` (`crank_slir_const`: a static
  block's sum covers every later static block with equal `consts` and `tpl_vars`).
* `rotTable_eq_kernel`: the rotation table every class reads, built once per proof by the
  verifier's `rotation_kernel` (high bit first, doubling the table at each lower bit:
  `rotTable`), holds at `s < 64` the shift bilinear `kernel (Rotr64 s) r_j ρ_j`
  (`Σ_{dst < 64} eq(r_j, dst) · eq(ρ_j, (dst + s) mod 64)`), in characteristic two.

Who discharges the hypotheses: the verifier's class test (`joins_class`: equal `tpl_vars`, rows
and terms, so equal `rows`; `rotation_refs`: consecutive `.affine (o + c) stride` codes with a
16-aligned stride; first words equal modulo 16), and the placement (`WordSys.placed_facts`) for
the per-block `block_eq` this module adds up. -/

namespace Dsig.Verifier.WordRowsSpec

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_append eqVec_add_pow eqVec_cons_even
  eqVec_cons_odd eqPrefixSum)
open Dsig.Sheetpan (srcBit)
open Dsig.Verifier.WiringSpec (sumList)
open Dsig.Verifier.WiringSums (strideSum)

set_option autoImplicit false

section Shared

variable {F : Type} [LawfulCommRing F]

/-- A block of a class with its placement. -/
abbrev Member := Block × Placed

/-- The template coefficient depends on a block only through its rows. -/
theorem refCoeff_of_rows (B C : Block) (h : B.rows = C.rows) (sides rJ ρJ rT : List F) (c : Nat) :
    B.refCoeff sides rJ ρJ rT c = C.refCoeff sides rJ ρJ rT c := by
  unfold Block.refCoeff
  rw [h]

/-- The members' instance sums of code `c`, each times its sub-cube selector. -/
def classRefSum (ms : List Member) (rI ρW : List F) (c : Nat) : F :=
  sumList (ms.map fun m => mul (m.2.hi rI) (m.1.refSum (m.2.rK rI) ρW c))

/-- One template contraction against the summed instance sums of `N` codes. -/
def classAt (L : Block) (tv N : Nat) (ms : List Member) (sides rJ rI ρJ ρW : List F) : F :=
  sumTo (fun c => mul (L.refCoeff sides rJ ρJ (rI.take tv) c) (classRefSum ms rI ρW c)) N

/-- A sum over `n` codes extends to `N ≥ n` when the codes from `n` on contribute nothing. -/
theorem sumTo_extend (f : Nat → F) (n N : Nat) (hn : n ≤ N) (hz : ∀ c, n ≤ c → f c = zero) :
    sumTo f n = sumTo f N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sumTo_add_len, sumTo_eq_zero k (fun l _ => hz (n + l) (Nat.le_add_right n l)), add_zero]

/-- A code past a block's references reads nothing. -/
theorem refSum_past (B : Block) (rK ρW : List F) (c : Nat) (hc : B.refs.length ≤ c) :
    B.refSum rK ρW c = zero := by
  simp only [Block.refSum, List.getElem?_eq_none hc]

/-- One member's weight as a contraction over `N` codes with the leader's coefficients. -/
theorem weightAt_as_class (L : Block) (tv N : Nat) (m : Member) (sides rJ rI ρJ ρW : List F)
    (hrows : m.1.rows = L.rows) (htv : m.2.tv = tv) (hN : m.1.refs.length ≤ N) :
    m.1.weightAt m.2 sides rJ rI ρJ ρW =
      sumTo (fun c => mul (L.refCoeff sides rJ ρJ (rI.take tv) c)
        (mul (m.2.hi rI) (m.1.refSum (m.2.rK rI) ρW c))) N := by
  unfold Block.weightAt
  rw [sumTo_extend _ m.1.refs.length N hN (fun c hc => by rw [refSum_past m.1 _ _ c hc, mul_zero]),
    ← sumTo_mul_left]
  apply sumTo_congr
  intro c _
  have hT : m.2.rT rI = rI.take tv := by simp only [Placed.rT, htv]
  rw [hT, refCoeff_of_rows m.1 L hrows]
  field_alg

/-- **Blocks with one template contract together.** For members that share the leader's rows and
template variables and have at most `N` references each, the sum of their closed-form weights is
one template contraction against the summed instance sums. Who discharges the hypotheses: the
verifier's class test `joins_class` (equal `tpl_vars`, rows and terms). -/
theorem classAt_eq (L : Block) (tv N : Nat) (sides rJ rI ρJ ρW : List F) :
    ∀ (ms : List Member), (∀ m ∈ ms, m.1.rows = L.rows) → (∀ m ∈ ms, m.2.tv = tv) →
      (∀ m ∈ ms, m.1.refs.length ≤ N) →
      sumList (ms.map fun m => m.1.weightAt m.2 sides rJ rI ρJ ρW) =
        classAt L tv N ms sides rJ rI ρJ ρW
  | [], _, _, _ => by
    simp only [List.map_nil, classAt, classRefSum]
    exact (sumTo_eq_zero N fun c _ => mul_zero _).symm
  | m :: ms, hrows, htv, hN => by
    simp only [List.map_cons, sumList]
    rw [classAt_eq L tv N sides rJ rI ρJ ρW ms (fun x hx => hrows x (List.mem_cons_of_mem m hx))
      (fun x hx => htv x (List.mem_cons_of_mem m hx)) (fun x hx => hN x (List.mem_cons_of_mem m hx)),
      weightAt_as_class L tv N m sides rJ rI ρJ ρW (hrows m List.mem_cons_self)
        (htv m List.mem_cons_self) (hN m List.mem_cons_self)]
    unfold classAt classRefSum
    rw [← sumTo_add]
    apply sumTo_congr
    intro c _
    simp only [List.map_cons, sumList]
    field_alg

/-- **The 16-word tile split of an instance sum.** At a stride `2^L · s`, every instance reads a
word with the low `L` bits of the first one: the low factor comes out of the sum. -/
theorem strideSum_tile (z ρ : List F) (L off s count : Nat) (hL : L ≤ ρ.length) :
    strideSum z ρ off (2 ^ L * s) count =
      mul (eqVec (ρ.take L) (off % 2 ^ L)) (strideSum z (ρ.drop L) (off / 2 ^ L) s count) := by
  unfold strideSum
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro k _
  have hlen : (ρ.take L).length = L := List.length_take_of_le hL
  have hsplit := eqVec_append (ρ.take L) (ρ.drop L) (off + k * (2 ^ L * s))
  rw [List.take_append_drop, hlen] at hsplit
  rw [hsplit]
  have hlo : eqVec (ρ.take L) (off + k * (2 ^ L * s)) = eqVec (ρ.take L) (off % 2 ^ L) := by
    have h1 : off + k * (2 ^ L * s) = off % 2 ^ L + 2 ^ (ρ.take L).length * (off / 2 ^ L + k * s) := by
      rw [hlen, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
      congr 1
      rw [Nat.mul_comm k, Nat.mul_assoc, Nat.mul_comm s k]
    rw [h1, eqVec_add_pow]
  have hhi : (off + k * (2 ^ L * s)) / 2 ^ L = off / 2 ^ L + k * s := by
    rw [show k * (2 ^ L * s) = 2 ^ L * (k * s) by
      rw [Nat.mul_comm k, Nat.mul_assoc, Nat.mul_comm s k]]
    exact Nat.add_mul_div_left off (k * s) (Nat.two_pow_pos L)
  rw [hlo, hhi]
  field_alg

/-- **A class's summed instance sums, strip by strip.** Member `m` reads word `o m + c` at code
`c`, stride `2^L · s m`, every `o m` equal to `l0` modulo `2^L`: the summed instance sums of code
`c` are its low factor times the members' strip sums at strip `(l0 + c) / 2^L` past their first. -/
theorem classRefSum_tile (ms : List Member) (rI ρW : List F) (L l0 c : Nat) (o s : Member → Nat)
    (hL : L ≤ ρW.length)
    (href : ∀ m ∈ ms, m.1.refs[c]? = some (.affine (o m + c) (2 ^ L * s m)))
    (hlow : ∀ m ∈ ms, o m % 2 ^ L = l0) :
    classRefSum ms rI ρW c =
      mul (eqVec (ρW.take L) ((l0 + c) % 2 ^ L))
        (sumList (ms.map fun m => mul (m.2.hi rI)
          (strideSum (m.2.rK rI) (ρW.drop L) (o m / 2 ^ L + (l0 + c) / 2 ^ L) (s m) m.1.count))) := by
  induction ms with
  | nil => simp only [classRefSum, List.map_nil, sumList, mul_zero]
  | cons m ms ih =>
    have hm := href m List.mem_cons_self
    have hrest := ih (fun x hx => href x (List.mem_cons_of_mem m hx))
      (fun x hx => hlow x (List.mem_cons_of_mem m hx))
    unfold classRefSum at hrest ⊢
    simp only [List.map_cons, sumList]
    rw [hrest]
    have hword : o m + c = 2 ^ L * (o m / 2 ^ L) + (l0 + c) := by
      have := Nat.div_add_mod (o m) (2 ^ L)
      rw [hlow m List.mem_cons_self] at this
      omega
    have hmod : (o m + c) % 2 ^ L = (l0 + c) % 2 ^ L := by
      rw [hword, Nat.mul_add_mod]
    have hdiv : (o m + c) / 2 ^ L = o m / 2 ^ L + (l0 + c) / 2 ^ L := by
      rw [hword, Nat.mul_add_div (Nat.two_pow_pos L)]
    simp only [Block.refSum, hm]
    rw [strideSum_tile _ ρW L _ _ _ hL, hmod, hdiv]
    field_alg

/-! ## Shared template constants -/

/-- `Block.constBase` reads a block's rows only through their constants. -/
theorem constBase_of_consts (B C : Block) (hlen : B.rows.length = C.rows.length)
    (hc : ∀ t s, ((B.rows.getD t {}).side s).const = ((C.rows.getD t {}).side s).const)
    (sides rJ rT : List F) : B.constBase sides rJ rT = C.constBase sides rJ rT := by
  unfold Block.constBase rowConst
  rw [hlen]
  apply sumTo_congr
  intro t _
  congr 1
  apply sumTo_congr
  intro s _
  rw [hc t s]

/-- **Blocks with the same constants share one constant sum.** For members whose rows carry the
leader's constants and whose template variables are `tv`, the members' static constant parts
`hi_m · (constBase_m · eqPrefixSum_m)` sum to the leader's `constBase` times the summed
`hi_m · eqPrefixSum_m`. Who discharges the hypotheses: `crank_slir_const` (equal `consts` bytes
and `tpl_vars`). -/
theorem constClass_eq (L : Block) (tv : Nat) (sides rJ rI : List F) :
    ∀ (ms : List Member), (∀ m ∈ ms, m.1.rows.length = L.rows.length) →
      (∀ m ∈ ms, ∀ t s, ((m.1.rows.getD t {}).side s).const = ((L.rows.getD t {}).side s).const) →
      (∀ m ∈ ms, m.2.tv = tv) →
      sumList (ms.map fun m => mul (m.2.hi rI)
          (mul (m.1.constBase sides rJ (m.2.rT rI)) (eqPrefixSum (m.2.rK rI) m.1.count))) =
        mul (L.constBase sides rJ (rI.take tv))
          (sumList (ms.map fun m => mul (m.2.hi rI) (eqPrefixSum (m.2.rK rI) m.1.count)))
  | [], _, _, _ => by simp only [List.map_nil, sumList, mul_zero]
  | m :: ms, hlen, hc, htv => by
    simp only [List.map_cons, sumList]
    rw [constClass_eq L tv sides rJ rI ms (fun x hx => hlen x (List.mem_cons_of_mem m hx))
      (fun x hx => hc x (List.mem_cons_of_mem m hx)) (fun x hx => htv x (List.mem_cons_of_mem m hx)),
      constBase_of_consts m.1 L (hlen m List.mem_cons_self) (hc m List.mem_cons_self)]
    have hT : m.2.rT rI = rI.take tv := by simp only [Placed.rT, htv m List.mem_cons_self]
    rw [hT]
    field_alg

/-! ## The rotation table -/

/-- `rotation_kernel`: the cyclic-shift bilinears of every amount, one bit at a time. Over the
bit challenges `u0 :: u`, `v0 :: v` (low bit first), an even amount `2 s` keeps the low bits
equal, an odd one `2 s + 1` reads the low bit flipped and, where it carries, the higher part at
`s + 1`. The Rust computes the same table from the highest bit down. -/
def rotTable : List F → List F → Nat → F
  | [], _, _ => one
  | _ :: _, [], _ => zero
  | u0 :: u, v0 :: v, s =>
    if s % 2 = 0 then mul (add one (add u0 v0)) (rotTable u v (s / 2))
    else add (mul (mul (add one u0) v0) (rotTable u v (s / 2)))
      (mul (mul u0 (add one v0)) (rotTable u v ((s / 2 + 1) % 2 ^ u.length)))

/-- `(2 a + e) mod 2 b` for a bit `e`. -/
theorem two_mul_add_mod (a b e : Nat) (he : e < 2) (hb : 0 < b) :
    (2 * a + e) % (2 * b) = 2 * (a % b) + e := by
  have hdm := Nat.div_add_mod a b
  have hlt := Nat.mod_lt a hb
  have h : 2 * a + e = 2 * b * (a / b) + (2 * (a % b) + e) := by
    rw [Nat.mul_assoc]
    omega
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- **The rotation table is the sum it stands for.** For bit challenges of one length `m` and an
amount `s < 2^m`: `rotTable u v s = Σ_{x < 2^m} eq(u, x) · eq(v, (x + s) mod 2^m)`. -/
theorem rotTable_sound (h2 : Char2 F) : ∀ (u v : List F), u.length = v.length → ∀ s, s < 2 ^ u.length →
    rotTable u v s = sumTo (fun x => mul (eqVec u x) (eqVec v ((x + s) % 2 ^ u.length))) (2 ^ u.length)
  | [], [], _, s, hs => by
    have : s = 0 := by simpa using hs
    subst this
    show one = add zero (mul one one)
    rw [zero_add, one_mul]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | u0 :: u, v0 :: v, hlen, s, hs => by
    have hl : u.length = v.length := by simpa using hlen
    have hm : 0 < 2 ^ u.length := Nat.two_pow_pos _
    simp only [List.length_cons, Nat.pow_succ] at hs ⊢
    rw [Nat.mul_comm (2 ^ u.length) 2, sumTo_double]
    have hsd := Nat.div_add_mod s 2
    have hs2 : s / 2 < 2 ^ u.length := by omega
    have ih := rotTable_sound h2 u v hl
    unfold rotTable
    split
    · next he =>
      -- `s = 2 s'`: the low bits agree.
      have hx0 : ∀ x, (2 * x + s) % (2 * 2 ^ u.length) = 2 * ((x + s / 2) % 2 ^ u.length) := by
        intro x
        rw [← Nat.add_zero (2 * ((x + s / 2) % 2 ^ u.length)), ← two_mul_add_mod _ _ 0 (by decide) hm]
        congr 1
        omega
      have hx1 : ∀ x, (2 * x + 1 + s) % (2 * 2 ^ u.length) = 2 * ((x + s / 2) % 2 ^ u.length) + 1 := by
        intro x
        rw [← two_mul_add_mod _ _ 1 (by decide) hm]
        congr 1
        omega
      simp only [hx0, hx1, eqVec_cons_even, eqVec_cons_odd]
      rw [ih (s / 2) hs2, ← sumTo_add, ← sumTo_mul_left]
      apply sumTo_congr
      intro x _
      have hE := add_self_char2 h2
        (mul (mul u0 v0) (mul (eqVec u x) (eqVec v ((x + s / 2) % 2 ^ u.length))))
      calc mul (add one (add u0 v0)) (mul (eqVec u x) (eqVec v ((x + s / 2) % 2 ^ u.length)))
          = add (mul (add one (add u0 v0)) (mul (eqVec u x) (eqVec v ((x + s / 2) % 2 ^ u.length))))
              (add (mul (mul u0 v0) (mul (eqVec u x) (eqVec v ((x + s / 2) % 2 ^ u.length))))
                (mul (mul u0 v0) (mul (eqVec u x) (eqVec v ((x + s / 2) % 2 ^ u.length))))) := by
            rw [hE, add_zero]
        _ = _ := by field_alg
    · next ho =>
      -- `s = 2 s' + 1`: the low bit flips; a set low bit carries into the higher part.
      have hx0 : ∀ x, (2 * x + s) % (2 * 2 ^ u.length) = 2 * ((x + s / 2) % 2 ^ u.length) + 1 := by
        intro x
        rw [← two_mul_add_mod _ _ 1 (by decide) hm]
        congr 1
        omega
      have hx1 : ∀ x, (2 * x + 1 + s) % (2 * 2 ^ u.length) =
          2 * ((x + (s / 2 + 1) % 2 ^ u.length) % 2 ^ u.length) := by
        intro x
        rw [Nat.add_mod_mod, ← Nat.add_zero (2 * ((x + (s / 2 + 1)) % 2 ^ u.length)),
          ← two_mul_add_mod _ _ 0 (by decide) hm]
        congr 1
        omega
      simp only [hx0, hx1, eqVec_cons_even, eqVec_cons_odd]
      rw [ih (s / 2) hs2, ih ((s / 2 + 1) % 2 ^ u.length) (Nat.mod_lt _ hm), ← sumTo_mul_left,
        ← sumTo_mul_left]
      congr 1 <;> apply sumTo_congr <;> intro x _ <;> field_alg

/-- **The rotation table holds the shift bilinears.** At six bit challenges each and `s < 64`,
`rotTable r_j ρ_j s` is `kernel (Rotr64 s) r_j ρ_j` (`ShiftOp::pack` of `Rotr64(s)` is
`5 + 256 s`), the shift bilinear `WordRowsSpec.kernel` defines. -/
theorem rotTable_eq_kernel (h2 : Char2 F) (rJ ρJ : List F) (hr : rJ.length = 6) (hρ : ρJ.length = 6)
    (s : Nat) (hs : s < 64) : rotTable rJ ρJ s = kernel (5 + 256 * s) rJ ρJ := by
  rw [rotTable_sound h2 rJ ρJ (hr.trans hρ.symm) s (by rw [hr]; exact hs), hr]
  unfold kernel
  apply sumTo_congr
  intro dst _
  have h1 : (5 + 256 * s) % 256 = 5 := by omega
  have h2' : (5 + 256 * s) / 256 % 256 = s := by omega
  have h3 : (5 + 256 * s) / 65536 = 0 := by omega
  have hsrc : srcBit (5 + 256 * s) dst = some ((dst + s) % 64) := by
    simp only [srcBit, h1, h2', h3, Nat.mod_eq_of_lt hs]
    rfl
  rw [hsrc]

end Shared

end Dsig.Verifier.WordRowsSpec

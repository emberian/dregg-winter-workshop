import RvLift.Arx.Port

/-!
# Twist's trace as the memory port's accesses

Twist's memory (`Dsig.Piop.Twist.Shared`) is `2^κ` words at the indices `0 … 2^κ - 1`; the port's
keys are addresses. A `PageMap` is a page table: the low `low` bits of an index are a cell of a page
of `2^low` cells, the bits above are the page's number `p`, and `pages[p]` is where the page starts.
A page starts at a multiple of its size, so an address is the XOR of its page's start and `8` times
the cell's number, and every bit of an address is a sum of indicators of the index's digits when the
page number is one digit: `Σ_p [digit = p] · bit(pages[p])`, whatever the table holds.

`portValid_of_reads`: when each access of a trace reads its index's state from the image's cells
(`MemTwist.Reads`, what `Dsig.Piop.Twist.Shared.twist_shared_reads_field` gives of an accepted proof),
the accesses at those addresses meet the port's contract `PortValid`; the trace may go on after the
accesses (the cycles that fill it to a power of two). The receiver checks the table (`PageMap.ok`):
all `2^high` pages are given, aligned and distinct, and no page meets a segment that is not writable
(`Elf.pageFree`: two comparisons per page and segment), so the map is injective (`addr_inj`) and every
address is a key the port holds (`portKey_addr`). A page no segment meets is zero memory, so a
table is filled up with any unused pages. An ELF with read-only and writable bytes in one page of the
chosen size has no table holding that page: `guests/link.x` starts the writable sections on their
own page.
-/

namespace RvLift

open RvLift.Isa

/-- No byte of the `2^s` from `t` is in a segment that is not writable. -/
def Elf.pageFree (e : Elf) (t : Word) (s : Nat) : Bool :=
  e.segments.all fun g => g.flags &&& PF_W != 0 || t.toNat + 2 ^ s ≤ g.vaddr.toNat || g.vaddr.toNat + g.memsz.toNat ≤ t.toNat

theorem Elf.romByte_none {e : Elf} {t : Word} {s : Nat} (h : e.pageFree t s = true) {a : Word}
    (h1 : t.toNat ≤ a.toNat) (h2 : a.toNat < t.toNat + 2 ^ s) : e.romByte a = none := by
  unfold Elf.romByte
  rw [ite_eq_right]
  intro hc
  obtain ⟨g, hg, hh⟩ := List.any_eq_true.1 hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  have hf := List.all_eq_true.1 h g hg
  simp only [hh.1, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hf
  have hb := hh.2
  unfold Segment.byteAt at hb
  split at hb
  · omega
  · cases hb

end RvLift

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Piop.MemTwist

set_option autoImplicit false

/-- A page table: pages of `2^low` cells, `2^high` of them, `pages[p]` the address of page `p`. -/
structure PageMap where
  low : Nat
  high : Nat
  pages : List Word
  deriving Repr, DecidableEq

/-- The number of cells is `2^m.bits`. -/
def PageMap.bits (m : PageMap) : Nat := m.low + m.high

/-- The address of the cell of index `k`. -/
def PageMap.addr (m : PageMap) (k : Nat) : Word :=
  m.pages.getD (k / 2 ^ m.low) 0 ^^^ BitVec.ofNat 64 (8 * (k % 2 ^ m.low))

/-- The receiver's check of a page table. -/
def PageMap.ok (e : Elf) (m : PageMap) : Bool :=
  m.pages.length == 2 ^ m.high && decide (m.low + 3 ≤ 64) && decide m.pages.Nodup &&
    m.pages.all fun t => t.toNat % 2 ^ (m.low + 3) == 0 && e.pageFree t (m.low + 3)

theorem xor_low {t : Word} {s x : Nat} (ht : t.toNat % 2 ^ s = 0) (hs : s ≤ 64) (hx : x < 2 ^ s) :
    (t ^^^ BitVec.ofNat 64 x).toNat = t.toNat + x := by
  have hx64 : x < 2 ^ 64 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hs)
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ht
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64, hq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul]
  by_cases hi : i < s
  · simp [hi, Nat.not_le.2 hi]
  · simp [hi, Nat.le_of_not_lt hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]

section Ok

variable {e : Elf} {m : PageMap} (h : m.ok e = true)
include h

theorem PageMap.ok_parts : m.pages.length = 2 ^ m.high ∧ m.low + 3 ≤ 64 ∧ m.pages.Nodup ∧
    ∀ t ∈ m.pages, t.toNat % 2 ^ (m.low + 3) = 0 ∧ e.pageFree t (m.low + 3) = true := by
  simp only [PageMap.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Index `k`'s page, and its address as page start plus offset. -/
theorem PageMap.addr_at {k : Nat} (hk : k < 2 ^ m.bits) : ∃ hp : k / 2 ^ m.low < m.pages.length,
    (m.addr k).toNat = (m.pages[k / 2 ^ m.low]'hp).toNat + 8 * (k % 2 ^ m.low) := by
  obtain ⟨h1, h2, -, h4⟩ := m.ok_parts h
  have hp : k / 2 ^ m.low < m.pages.length := by
    rw [h1, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_add]; exact hk
  refine ⟨hp, ?_⟩
  have hx : 8 * (k % 2 ^ m.low) < 2 ^ (m.low + 3) := by
    have := Nat.mod_lt k (Nat.two_pow_pos m.low); rw [Nat.pow_add]; omega
  rw [PageMap.addr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  exact xor_low (h4 _ (List.getElem_mem hp)).1 h2 hx

/-- **Distinct indices have distinct addresses.** -/
theorem PageMap.addr_inj {a b : Nat} (ha : a < 2 ^ m.bits) (hb : b < 2 ^ m.bits) (he : m.addr a = m.addr b) :
    a = b := by
  obtain ⟨-, -, h3, h4⟩ := m.ok_parts h
  obtain ⟨pa, ea⟩ := m.addr_at h ha
  obtain ⟨pb, eb⟩ := m.addr_at h hb
  have hs : 2 ^ (m.low + 3) = 8 * 2 ^ m.low := by rw [Nat.pow_add]; omega
  have ta := (h4 _ (List.getElem_mem pa)).1
  have tb := (h4 _ (List.getElem_mem pb)).1
  have la := Nat.mod_lt a (Nat.two_pow_pos m.low)
  have lb := Nat.mod_lt b (Nat.two_pow_pos m.low)
  have hsum := congrArg BitVec.toNat he
  rw [ea, eb] at hsum
  rw [hs] at ta tb
  have hmod := congrArg (· % (8 * 2 ^ m.low)) hsum
  simp only [Nat.add_mod, ta, tb, Nat.zero_add, Nat.mod_eq_of_lt (show 8 * (a % 2 ^ m.low) < 8 * 2 ^ m.low by omega),
    Nat.mod_eq_of_lt (show 8 * (b % 2 ^ m.low) < 8 * 2 ^ m.low by omega)] at hmod
  have hpg : m.pages[a / 2 ^ m.low] = m.pages[b / 2 ^ m.low] := BitVec.eq_of_toNat_eq (by omega)
  have hdiv := h3.getElem_inj.1 hpg
  rw [← Nat.div_add_mod a (2 ^ m.low), ← Nat.div_add_mod b (2 ^ m.low), hdiv]
  omega

/-- **Every address of a checked table is a key the port holds.** -/
theorem PageMap.portKey_addr {k : Nat} (hk : k < 2 ^ m.bits) : e.portKey (m.addr k) = true := by
  obtain ⟨-, h2, -, h4⟩ := m.ok_parts h
  obtain ⟨hp, he⟩ := m.addr_at h hk
  obtain ⟨ht, hf⟩ := h4 _ (List.getElem_mem hp)
  have hl := Nat.mod_lt k (Nat.two_pow_pos m.low)
  have hs : 2 ^ (m.low + 3) = 8 * 2 ^ m.low := by rw [Nat.pow_add]; omega
  have hd : 2 ^ (m.low + 3) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 h2
  have hlt := (m.pages[k / 2 ^ m.low]).isLt
  have hfit : (m.pages[k / 2 ^ m.low]).toNat + 2 ^ (m.low + 3) ≤ 2 ^ 64 := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ht
    obtain ⟨r, hr⟩ := hd
    rw [hq] at hlt ⊢
    rw [hr] at hlt ⊢
    have := Nat.lt_of_mul_lt_mul_left hlt
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ this
  simp only [Elf.portKey, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none]
  refine ⟨?_, fun i hi => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, he]
    rw [hs] at ht
    have : (m.pages[k / 2 ^ m.low]).toNat % 8 = 0 := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ht
      rw [hq, Nat.mul_assoc]; exact Nat.mul_mod_right _ _
    show _ = 0
    omega
  · have hn : (m.addr k + BitVec.ofNat 64 i).toNat = (m.addr k).toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact Elf.romByte_none hf (by omega) (by omega)

end Ok

/-- An access at an index as the port's access at the index's address. -/
def PageMap.pw (m : PageMap) (o : TOp Nat 64) : PW := ⟨m.addr o.key, o.rd, o.wr⟩

/-- The memory at an index's address is the index's memory, for an injective map of the indices. -/
theorem val_addr {m : PageMap} (hinj : ∀ a b, a < 2 ^ m.bits → b < 2 ^ m.bits → m.addr a = m.addr b → a = b) {k : Nat}
    (hk : k < 2 ^ m.bits) : ∀ (ops : List (TOp Nat 64)), (∀ o ∈ ops, o.key < 2 ^ m.bits) →
      ∀ x : Word, ops.foldl (fun v o => if o.key = k then v ^^^ o.inc else v) x =
        ((ops.map m.pw).map PW.top).foldl (fun v o => if o.key = m.addr k then v ^^^ o.inc else v) x
  | [], _, _ => rfl
  | o :: t, h, x => by
    have ho := h o (List.mem_cons_self ..)
    have e1 : (m.addr o.key = m.addr k) = (o.key = k) :=
      propext ⟨fun h => hinj _ _ ho hk h, fun h => by rw [h]⟩
    simp only [List.map_cons, List.foldl_cons, PageMap.pw, PW.top, TOp.inc, e1]
    exact val_addr hinj hk t (fun o' h' => h o' (List.mem_cons_of_mem _ h')) _

/-- Reads by index are reads by address. -/
theorem reads_addr {m : PageMap} (hinj : ∀ a b, a < 2 ^ m.bits → b < 2 ^ m.bits → m.addr a = m.addr b → a = b)
    (f : Word → Word) : ∀ (rest pre : List (TOp Nat 64)), (∀ o ∈ pre ++ rest, o.key < 2 ^ m.bits) →
      Reads (fun k => f (m.addr k)) pre rest →
      Reads f ((pre.map m.pw).map PW.top) ((rest.map m.pw).map PW.top)
  | [], _, _, _ => trivial
  | o :: t, pre, h, hr => by
    obtain ⟨h1, h2⟩ := hr
    have ho : o.key < 2 ^ m.bits := h o (by simp)
    refine ⟨?_, ?_⟩
    · show o.rd = _
      rw [h1]
      exact val_addr hinj ho pre (fun o' h' => h o' (List.mem_append_left _ h')) _
    · have := reads_addr hinj f t (pre ++ [o]) (by simpa using h) h2
      simpa using this

theorem reads_append {K : Type} [DecidableEq K] {w : Nat} (f : K → BitVec w) :
    ∀ (a b pre : List (TOp K w)), Reads f pre (a ++ b) → Reads f pre a
  | [], _, _, _ => trivial
  | _ :: a, b, _, h => ⟨h.1, reads_append f a b _ h.2⟩

/-- **An accepted Twist trace meets the port's contract.** If every access of `tr` reads its index's
state from the image's cells (`hr`) at an index the table has (`hk`), the table is checked (`hm`), and
`ops` are the first accesses of `tr` at their addresses (`ht`; `pad` fills the trace), then `ops` are
`PortValid`. Who discharges the hypotheses: `hr` and `hk` are `twist_shared_reads_field`; `hm` the
receiver runs; `ht` is the claim that ties the trace's columns to the access words. -/
theorem portValid_of_reads {e : Elf} {m : PageMap} (hm : m.ok e = true)
    {tr pad : List (TOp Nat 64)} {ops : List PW} (hr : Reads (fun k => e.cell (m.addr k)) [] (tr ++ pad))
    (hk : ∀ o ∈ tr ++ pad, o.key < 2 ^ m.bits) (ht : ops = tr.map m.pw) : PortValid e ops := by
  subst ht
  have hk' : ∀ o ∈ tr, o.key < 2 ^ m.bits := fun o ho => hk o (List.mem_append_left _ ho)
  refine ⟨(List.range (2 ^ m.bits)).map m.addr, _, ?_, valid_of_reads e.cell _ _ 0
    (reads_addr (fun a b ha hb => m.addr_inj hm ha hb) e.cell tr [] (by simpa using hk') (reads_append _ tr pad [] hr)) ?_⟩
  · intro k h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact m.portKey_addr hm (List.mem_range.1 hi)
  · intro o ho
    simp only [List.map_map, List.mem_map] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    exact List.mem_map.2 ⟨x.key, List.mem_range.2 (hk' x hx), rfl⟩

/-! ## The `framebuffer` guest's table -/

/-- A segment's address, size and flags. -/
def segHead (g : Segment) : UInt64 × UInt64 × UInt32 := (g.vaddr, g.memsz, g.flags)

/-- `PageMap.ok` reads the segments' heads only. -/
theorem pageFree_heads (e : Elf) (t : Word) (s : Nat) : e.pageFree t s =
    (e.segments.map segHead).all fun g => g.2.2 &&& Elf.PF_W != 0 || t.toNat + 2 ^ s ≤ g.1.toNat || g.1.toNat + g.2.1.toNat ≤ t.toNat := by
  rw [List.all_map]; rfl

/-- Sixteen pages of 4 KB: the eight of the picture, and the eight below the initial stack pointer. -/
def framebufferMap : PageMap :=
  ⟨9, 4, (List.range 8).map (fun i => 0x201000 + BitVec.ofNat 64 (4096 * i)) ++
    (List.range 8).map (fun i => 0x7feff000 - BitVec.ofNat 64 (4096 * i))⟩

/-- **The guest `framebuffer` has a table**: its program headers as `readelf -l` shows them (the ELF's
own, read-only data, text, the picture in `.bss`), whatever the file's bytes. -/
theorem framebuffer_ok (e : Elf) (h : e.segments.map segHead =
    [(0x200000, 0x1c8, 4), (0x200800, 0x2fc, 5), (0x200b00, 0x19, 4), (0x201000, 0x8000, 6)]) :
    framebufferMap.ok e = true := by
  simp only [PageMap.ok, pageFree_heads, h]
  decide +kernel

#assert_std_axioms framebuffer_ok xor_low PageMap.addr_inj PageMap.portKey_addr reads_addr reads_append portValid_of_reads

end RvLift.Arx

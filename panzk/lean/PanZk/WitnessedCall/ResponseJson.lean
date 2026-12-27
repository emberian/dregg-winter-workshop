import PanZk.WitnessedCall.ResponseTree

/-! # `PanZk.WitnessedCall.ResponseJson` — a hidden JSON document checked against its tree

The regions that check a parse tree laid in the arena (`ResponseTree.lean`) against the plaintext
stream. Every position is a word the prover chose; nothing about the document's shape is in the
statement.

* `json_val` (`ids.val`) on `(node, pos)`, carried `[sb, tb, tb2]` (the stream, the string
  automaton's table, the second automaton's table): reads the node's kind and calls the
  region of that kind, `ids.kind + kind`: `null`, `true`, `false` (the literal's bytes), a number
  (the second automaton over its bytes ends in an accepting state), a string (quotes around a run
  the string scanner accepts), an array or an object (the bracket, then `json_tail` or
  `json_members` over the list cells). Each returns the node's end and requires that the node
  starts at `pos`.
* `json_tail` (`ids.tail`) and `json_members` (`ids.members`) on `(cell, pos)`, carried
  `[sb, tb, tb2, first]`: one lane a list cell, the separator, the member's key, the element's
  value by `json_val`, then the next cell.

Contracts (`valC`, `tailC`, `membersC`): a lane that ends with status `0` has a `Tree` at
its node whose bytes are the stream's from `pos` to the returned end; so (`tree_parse`) those
bytes parse to the value the tree holds. They hold for every book and contract table that gives
these regions these contracts (`JsonIds.Agrees`). -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text

set_option autoImplicit false

/-! ## 1. Word programs the regions share -/

/-- `2 ^ 60` as a word. -/
def limit : BitVec 64 := BitVec.ofNat 64 posLimit

theorem limit_toNat : limit.toNat = posLimit := by decide

/-- The mask of "the `cs.length` bytes from `pos` of the stream at `base` are `cs`". -/
def mW (base pos : W .u64) (cs : List Nat) : SemM (W .mask) := do
  let t ← trueW
  matchW false base pos cs t

theorem bwp_mW' {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {base pos : W .u64} (cs : List Nat)
    (hb : base.id < n) (hp : pos.id < n) (hok : ConstOk false cs) :
    SemBWP mem sponge CallOk V g true n es (mW base pos cs) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧ ((V pos.id).toNat + cs.length < 2 ^ 64 →
      (V out.id).getLsbD 0 = decide (streamBytes mem (V base.id) (V pos.id).toNat cs.length = cs))) := by
  unfold mW
  refine (SemBWP.of_semWP wp_trueW).step ?_
  intro t n1 es1 _ ⟨hn1, ht, _, htv⟩
  refine (bwp_matchW false cs pos t n1 es1 (by omega) (by omega) ht hok).weaken ?_
  intro out n' _ _ ⟨hn', hout, hov⟩
  refine ⟨by omega, hout, fun hlen => ?_⟩
  rw [hov hlen, htv]
  simp [normBytes]

theorem bwp_mW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {base pos : W .u64} (cs : List Nat)
    (hb : base.id < n) (hp : pos.id < n) (hok : ConstOk false cs)
    (hlen : (V pos.id).toNat + cs.length < 2 ^ 64) :
    SemBWP mem sponge CallOk V g true n es (mW base pos cs) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      (V out.id).getLsbD 0 = decide (streamBytes mem (V base.id) (V pos.id).toNat cs.length = cs)) :=
  (bwp_mW' cs hb hp hok).weaken fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 hlen⟩

/-- Read node `t`: require that it starts at `pos`, has kind `k` and ends at or after `pos` below
`2 ^ 60`. Its end and its child. -/
def nodeChkW (t pos : W .u64) (k : Nat) : SemM (W .u64 × W .u64) := do
  let (s, e) ← consReadW t.toConsPtr
  let t1 ← addKW t 1#64
  let (kw, c) ← consReadW t1.toConsPtr
  requireEqW s pos
  let kc ← constW (BitVec.ofNat 64 k)
  requireEqW kw kc
  requireLeW pos e
  let l ← constW limit
  requireLtW e l
  pure (e, c)

theorem bwp_nodeChkW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {t pos : W .u64} (k : Nat)
    (ht : t.id < n) (hp : pos.id < n) :
    SemBWP mem sponge CallOk V g true n es (nodeChkW t pos k) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      mem (V t.id) = (V pos.id, V out.1.id) ∧ mem (V t.id + 1#64) = (BitVec.ofNat 64 k, V out.2.id) ∧
      (V pos.id).toNat ≤ (V out.1.id).toNat ∧ (V out.1.id).toNat < posLimit) := by
  unfold nodeChkW
  refine (bwp_consReadW (p := t.toConsPtr) (by exact ht)).step ?_
  intro w n1 _ _ ⟨hn1, hw0, hw1, hwT, _⟩
  obtain ⟨hw0v, hw1v⟩ := hwT rfl
  change V w.1.id = (mem (V t.id)).1 at hw0v
  change V w.2.id = (mem (V t.id)).2 at hw1v
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro t1 n2 _ _ ⟨hn2, ht1, _, ht1v⟩
  refine (bwp_consReadW (p := t1.toConsPtr) (by exact ht1)).step ?_
  intro u n3 _ _ ⟨hn3, hu0, hu1, huT, _⟩
  obtain ⟨hu0v, hu1v⟩ := huT rfl
  change V u.1.id = (mem (V t1.id)).1 at hu0v
  change V u.2.id = (mem (V t1.id)).2 at hu1v
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n4 _ _ ⟨hn4, _, hs⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro kc n5 _ _ ⟨hn5, hkc, _, hkcv⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n6 _ _ ⟨hn6, _, hk⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ n7 _ _ ⟨hn7, _, hle⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n8 _ _ ⟨hn8, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n9 _ _ ⟨hn9, _, hlt⟩
  refine SemBWP.pure (fun _ _ _ => ⟨by omega, by show w.2.id < n9; omega, by show u.2.id < n9; omega, ?_, ?_, hle rfl, ?_⟩)
  · show mem (V t.id) = (V pos.id, V w.2.id)
    rw [← hs rfl, hw0v, hw1v]
  · show mem (V t.id + 1#64) = (BitVec.ofNat 64 k, V u.2.id)
    rw [← ht1v, ← hkcv, ← hk rfl, hu0v, hu1v]
  · have := hlt rfl
    rwa [hlv, limit_toNat] at this

/-- The state a sixteen-state byte automaton whose table is at cell `tbl` reaches from `s0` over
the `len` bytes from `pos` of the stream at `base` (one call of the scanner). -/
def scanW (tx : TextIds) (base tbl pos len : W .u64) (s0 : Nat) : SemM (W .u64) := do
  let q ← shrW pos 4
  let p ← addW base q
  let m15 ← constW 15#64
  let lo ← andW pos m15
  let pid ← constW (BitVec.ofNat 64 tx.part)
  let sw ← constW (BitVec.ofNat 64 s0)
  callW pid p len [tbl, sw, lo]

theorem bwp_scanW {book : SemBook} {C : BookContracts book} {mem : Heap} {sponge : SpongeRel}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} (tx : TextIds) (htx : tx.part < 2 ^ 64)
    (hC : C tx.part = partC) (step : Nat → Nat → Nat) (hstep : ∀ s b, step s b < 16)
    {base tbl pos len : W .u64} (s0 : Nat) (hs0 : s0 < 16)
    (hb : base.id < n) (ht : tbl.id < n) (hp : pos.id < n) (hl : len.id < n)
    (htab : TableFor step mem (V tbl.id)) :
    SemBWP mem sponge (ContractCallOk C mem) V g true n es (scanW tx base tbl pos len s0)
      (fun out n' _ => n < n' ∧ out.id < n' ∧ ((V len.id).toNat < 2 ^ 62 →
        V out.id = BitVec.ofNat 64 (scanRun step s0
          (streamBytes mem (V base.id) (V pos.id).toNat (V len.id).toNat)))) := by
  unfold scanW
  refine (SemBWP.of_semWP (wp_shrW hp)).step ?_
  intro q n1 _ _ ⟨hn1, hq, _, hqv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro p n2 _ _ ⟨hn2, hpp, _, hpv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m15 n3 _ _ ⟨hn3, hm15, _, hm15v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lo n4 _ _ ⟨hn4, hlo, _, hlov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro pid n5 _ _ ⟨hn5, hpid, _, hpidv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sw n6 _ _ ⟨hn6, hsw, _, hswv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> omega)).weaken ?_
  intro r n7 _ _ ⟨hn7, hr, hrT, _⟩
  refine ⟨by omega, hr, fun hlen => ?_⟩
  have hc := hrT rfl rfl
  simp only [hpidv, toNat_ofNat_lt _ htx, hC, partC, List.map_cons, List.map_nil] at hc
  have hsN : (V sw.id).toNat = s0 := by rw [hswv]; exact toNat_ofNat_lt _ (by omega)
  have hloN : (V lo.id).toNat = (V pos.id).toNat % 16 := by
    rw [hlov, hm15v, BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hpE : V p.id = V base.id + BitVec.ofNat 64 ((V pos.id).toNat / 16) := by
    rw [hpv, hqv, show (4 : UInt8).toNat = 4 from rfl, shr4_eq]
  have hrv := hc step hstep htab (by rw [hsN]; exact hs0) (by rw [hloN]; omega) hlen
  rw [hsN, hloN, hpE, ← streamBytes_cell] at hrv
  exact hrv

/-- The mask of "that automaton, from `s0` over those bytes, ends in `s0`". -/
def scanOkW (tx : TextIds) (base tbl pos len : W .u64) (s0 : Nat) : SemM (W .mask) := do
  let r ← scanW tx base tbl pos len s0
  let sw ← constW (BitVec.ofNat 64 s0)
  eqW r sw

theorem bwp_scanOkW {book : SemBook} {C : BookContracts book} {mem : Heap} {sponge : SpongeRel}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} (tx : TextIds) (htx : tx.part < 2 ^ 64)
    (hC : C tx.part = partC) (step : Nat → Nat → Nat) (hstep : ∀ s b, step s b < 16)
    {base tbl pos len : W .u64} (s0 : Nat) (hs0 : s0 < 16)
    (hb : base.id < n) (ht : tbl.id < n) (hp : pos.id < n) (hl : len.id < n)
    (htab : TableFor step mem (V tbl.id)) :
    SemBWP mem sponge (ContractCallOk C mem) V g true n es (scanOkW tx base tbl pos len s0)
      (fun out n' _ => n < n' ∧ out.id < n' ∧ ((V len.id).toNat < 2 ^ 62 →
        (V out.id).getLsbD 0 = decide (scanRun step s0
          (streamBytes mem (V base.id) (V pos.id).toNat (V len.id).toNat) = s0))) := by
  unfold scanOkW
  refine (bwp_scanW tx htx hC step hstep s0 hs0 hb ht hp hl htab).step ?_
  intro r n1 _ _ ⟨hn1, hr, hrv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sw n2 _ _ ⟨hn2, hsw, _, hswv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).weaken ?_
  intro out n' _ _ ⟨hn', hout, _, hov⟩
  refine ⟨by omega, hout, fun hlen => ?_⟩
  rw [hov, maskOf_getLsbD_zero, hrv hlen, hswv]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_scanRun step hstep s0 hs0, toNat_ofNat_lt _ (by omega)] at this
  · intro h; rw [h]

theorem not_bit (x : BitVec 64) : (~~~x).getLsbD 0 = !x.getLsbD 0 := by simp

/-- What `sepW` reads at a list cell. -/
structure Sep where
  /-- The cell ends the list. -/
  isNil : W .mask
  cons : W .mask
  /-- Where the element starts: after the separator, if one is due. -/
  p : W .u64
  /-- The position after the closing bracket, when the cell ends the list. -/
  p1 : W .u64
  node : W .u64
  next : W .u64

/-- Read list cell `c` at position `pos` (required below `2 ^ 60`): at the end of the list the
byte at `pos` is `closer`; before an element that is not the first (`first = 0`) it is a comma. -/
def sepW (sb c pos first : W .u64) (closer : Nat) : SemM Sep := do
  let l ← constW limit
  requireLtW pos l
  let cell ← consReadW c.toConsPtr
  let isNil ← isZeroW cell.1
  let cons ← notW isNil
  let okNil ← mW sb pos [closer]
  let okComma ← mW sb pos [44]
  let notFirst ← isZeroW first
  let needComma ← andW cons notFirst
  let a1 ← orW cons okNil
  requireW a1
  let nn ← notW needComma
  let a2 ← orW nn okComma
  requireW a2
  let p1 ← addKW pos 1#64
  let p ← muxW needComma p1 pos
  pure ⟨isNil, cons, p, p1, cell.1, cell.2⟩

theorem bwp_sepW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {sb c pos first : W .u64}
    (closer : Nat) (hcl : closer < 256)
    (hsb : sb.id < n) (hc : c.id < n) (hp : pos.id < n) (hf : first.id < n) :
    SemBWP mem sponge CallOk V g true n es (sepW sb c pos first closer) (fun o n' _ =>
      n < n' ∧ o.isNil.id < n' ∧ o.cons.id < n' ∧ o.p.id < n' ∧ o.p1.id < n' ∧ o.node.id < n' ∧
      o.next.id < n' ∧ (V pos.id).toNat < 2 ^ 60 ∧
      V o.node.id = (mem (V c.id)).1 ∧ V o.next.id = (mem (V c.id)).2 ∧
      (V o.isNil.id).getLsbD 0 = decide ((mem (V c.id)).1 = 0#64) ∧
      (V o.cons.id).getLsbD 0 = (!decide ((mem (V c.id)).1 = 0#64)) ∧
      (V o.p1.id).toNat = (V pos.id).toNat + 1 ∧
      ((mem (V c.id)).1 = 0#64 → streamBytes mem (V sb.id) (V pos.id).toNat 1 = [closer]) ∧
      ((mem (V c.id)).1 ≠ 0#64 →
        (V o.p.id).toNat = (V pos.id).toNat + (if V first.id = 0#64 then 1 else 0) ∧
        (V first.id = 0#64 → streamBytes mem (V sb.id) (V pos.id).toNat 1 = [44]))) := by
  unfold sepW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n2 _ _ ⟨hn2, _, hposlt⟩
  have hpos : (V pos.id).toNat < 2 ^ 60 := by
    have := hposlt rfl; rw [hlv, limit_toNat] at this; exact this
  refine (bwp_consReadW (p := c.toConsPtr) (by show c.id < _; omega)).step ?_
  intro cell n3 _ _ ⟨hn3, hc0, hc1, hcT, _⟩
  obtain ⟨hc0v, hc1v⟩ := hcT rfl
  change V cell.1.id = (mem (V c.id)).1 at hc0v
  change V cell.2.id = (mem (V c.id)).2 at hc1v
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro isNil n4 _ _ ⟨hn4, hisNil, _, hisNilv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro cons n5 _ _ ⟨hn5, hcons, _, hconsv⟩
  refine (bwp_mW [closer] (by omega) (by omega)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact ⟨hcl, by simp⟩)
    (by simp only [List.length_cons, List.length_nil]; omega)).step ?_
  intro okNil n6 _ _ ⟨hn6, hokNil, hokNilv⟩
  refine (bwp_mW [44] (by omega) (by omega) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega)).step ?_
  intro okComma n7 _ _ ⟨hn7, hokComma, hokCommav⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro notFirst n8 _ _ ⟨hn8, hnotFirst, _, hnotFirstv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro needComma n9 _ _ ⟨hn9, hneedComma, _, hneedCommav⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro q1 n10 _ _ ⟨hn10, hq1, _, hq1v⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n11 _ _ ⟨hn11, _, hreq1⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nn n12 _ _ ⟨hn12, hnn, _, hnnv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro q2 n13 _ _ ⟨hn13, hq2, _, hq2v⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n14 _ _ ⟨hn14, _, hreq2⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p1 n15 _ _ ⟨hn15, hp1, _, hp1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro p n16 _ _ ⟨hn16, hpp, _, hpv⟩
  simp only [List.length_cons, List.length_nil] at hokNilv hokCommav
  have hp1N : (V p1.id).toNat = (V pos.id).toNat + 1 := by
    rw [hp1v]; exact toNat_addK _ 1 (by omega)
  have hnilb : (V isNil.id).getLsbD 0 = decide ((mem (V c.id)).1 = 0#64) := by
    rw [hisNilv, maskOf_getLsbD_zero, hc0v]
  have hconsb : (V cons.id).getLsbD 0 = (!decide ((mem (V c.id)).1 = 0#64)) := by
    rw [hconsv, not_bit, hnilb]
  have hneedb : (V needComma.id).getLsbD 0 = ((V cons.id).getLsbD 0 && decide (V first.id = 0#64)) := by
    rw [hneedCommav, BitVec.getLsbD_and, hnotFirstv, maskOf_getLsbD_zero]
  refine SemBWP.pure (fun _ _ _ => ⟨by omega, by show isNil.id < _; omega, by show cons.id < _; omega,
    by show p.id < _; omega, by show p1.id < _; omega, by show cell.1.id < _; omega,
    by show cell.2.id < _; omega, hpos, hc0v, hc1v, hnilb, hconsb, hp1N, ?_, ?_⟩)
  · intro hz
    have := hreq1 rfl
    rw [hq1v, BitVec.getLsbD_or, hconsb, hokNilv] at this
    simpa [hz] using this
  · intro hz
    have hcb : (V cons.id).getLsbD 0 = true := by rw [hconsb]; simpa using hz
    refine ⟨?_, fun hf0 => ?_⟩
    · show (V p.id).toNat = _
      rw [hpv, hneedb, hcb, Bool.true_and]
      by_cases hf0 : V first.id = 0#64 <;> simp [hf0, hp1N]
    · have := hreq2 rfl
      rw [hq2v, BitVec.getLsbD_or, hnnv, not_bit, hneedb, hcb, hokCommav] at this
      simpa [hf0] using this

/-- A member's key at position `p`, named by the cell after member cell `c` as `(start,
length)`: the mask of `"`, the key's escaped bytes, `":`; and the position after the colon. -/
def keyW (tx : TextIds) (sb tb c p : W .u64) : SemM (W .mask × W .u64) := do
  let l ← constW limit
  let c1 ← addKW c 1#64
  let key ← consReadW c1.toConsPtr
  let okQ ← mW sb p [34]
  let kp ← addKW p 1#64
  let okKp ← eqW key.1 kp
  let okKl ← ltW key.2 l
  let okKey ← scanOkW tx sb tb key.1 key.2 0
  let ke ← addW key.1 key.2
  let okQc ← mW sb ke [34, 58]
  let b1 ← andW okQ okKp
  let b2 ← andW b1 okKl
  let b3 ← andW b2 okKey
  let b4 ← andW b3 okQc
  let vp ← addKW ke 2#64
  pure (b4, vp)

theorem bwp_keyW {book : SemBook} {C : BookContracts book} {mem : Heap} {sponge : SpongeRel}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} (tx : TextIds) (htx : tx.part < 2 ^ 64)
    (hCp : C tx.part = partC) {sb tb c p : W .u64}
    (hsb : sb.id < n) (ht : tb.id < n) (hc : c.id < n) (hp : p.id < n)
    (htab : TableOk mem (V tb.id)) :
    SemBWP mem sponge (ContractCallOk C mem) V g true n es (keyW tx sb tb c p) (fun o n' _ =>
      n < n' ∧ o.1.id < n' ∧ o.2.id < n' ∧
      ((V p.id).toNat ≤ 2 ^ 60 → (V o.1.id).getLsbD 0 = true →
        ∃ k, streamBytes mem (V sb.id) (mem (V c.id + 1#64)).1.toNat (mem (V c.id + 1#64)).2.toNat = esc k ∧
          streamBytes mem (V sb.id) (V p.id).toNat ((mem (V c.id + 1#64)).2.toNat + 3) =
            34 :: esc k ++ [34, 58] ∧
          (V o.2.id).toNat = (V p.id).toNat + (mem (V c.id + 1#64)).2.toNat + 3)) := by
  unfold keyW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro c1 n2 _ _ ⟨hn2, hc1id, _, hc1wv⟩
  refine (bwp_consReadW (p := c1.toConsPtr) (by exact hc1id)).step ?_
  intro key n3 _ _ ⟨hn3, hk0, hk1, hkT, _⟩
  obtain ⟨hk0v, hk1v⟩ := hkT rfl
  change V key.1.id = (mem (V c1.id)).1 at hk0v
  change V key.2.id = (mem (V c1.id)).2 at hk1v
  rw [hc1wv] at hk0v hk1v
  refine (bwp_mW' [34] (by omega) (by omega) (by decide)).step ?_
  intro okQ n4 _ _ ⟨hn4, hokQ, hokQv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro kp n5 _ _ ⟨hn5, hkp, _, hkpv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro okKp n6 _ _ ⟨hn6, hokKp, _, hokKpv⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro okKl n7 _ _ ⟨hn7, hokKl, _, hokKlv⟩
  refine (bwp_scanOkW tx htx hCp strScanStep strScanStep_lt 0 (by decide) (by omega)
    (by omega) (by omega) (by omega) htab).step ?_
  intro okKey n8 _ _ ⟨hn8, hokKey, hokKeyv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro ke n9 _ _ ⟨hn9, hke, _, hkev⟩
  refine (bwp_mW' [34, 58] (by omega) (by omega) (by decide)).step ?_
  intro okQc n10 _ _ ⟨hn10, hokQc, hokQcv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b1 n11 _ _ ⟨hn11, hb1, _, hb1v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b2 n12 _ _ ⟨hn12, hb2, _, hb2v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b3 n13 _ _ ⟨hn13, hb3, _, hb3v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b4 n14 _ _ ⟨hn14, hb4, _, hb4v⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro vp n15 _ _ ⟨hn15, hvp, _, hvpv⟩
  refine SemBWP.pure (fun _ _ _ => ⟨by omega, by show b4.id < _; omega, hvp, fun hpN hall => ?_⟩)
  change (V b4.id).getLsbD 0 = true at hall
  simp only [List.length_cons, List.length_nil] at hokQv hokQcv
  rw [hb4v, BitVec.getLsbD_and, hb3v, BitVec.getLsbD_and, hb2v, BitVec.getLsbD_and, hb1v,
    BitVec.getLsbD_and, hokKpv, hokKlv, maskOf_getLsbD_zero, maskOf_getLsbD_zero] at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨hQ, hKp⟩, hKl⟩, hKey⟩, hQc⟩ := hall
  obtain ⟨P, hP⟩ : ∃ P, P = (V p.id).toNat := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (V key.2.id).toNat := ⟨_, rfl⟩
  rw [← hP] at hpN hokQv ⊢
  have hkpN : (V kp.id).toNat = P + 1 := by
    rw [hkpv, hP]; exact toNat_addK _ 1 (by omega)
  have hKl' : L < 2 ^ 60 := by
    rw [hlv, limit_toNat, ← hL] at hKl; exact hKl
  have hk0N : (V key.1.id).toNat = P + 1 := by rw [hKp, hkpN]
  have hkeN : (V ke.id).toNat = P + 1 + L := by
    rw [hkev, toNat_add_lt _ _ (by omega), hk0N, hL]
  have hq : streamBytes mem (V sb.id) P 1 = [34] := by
    rw [hokQv (by omega)] at hQ; exact of_decide_eq_true hQ
  have hqc : streamBytes mem (V sb.id) (P + 1 + L) 2 = [34, 58] := by
    rw [hokQcv (by omega), hkeN] at hQc; exact of_decide_eq_true hQc
  have hrun : strScanRun 0 (streamBytes mem (V sb.id) (P + 1) L) = 0 := by
    rw [hokKeyv (by omega), hk0N, ← hL] at hKey; exact of_decide_eq_true hKey
  obtain ⟨k, hk, _⟩ := (strScan_iff _ (streamBytes_byteRange _ _ _ _)).mp hrun
  rw [← hk0v, ← hk1v, hk0N, ← hL]
  refine ⟨k, hk, ?_, ?_⟩
  · rw [show L + 3 = 1 + (L + 2) by omega, streamBytes_add, streamBytes_add, hq, hk, hqc]
    simp
  · show (V vp.id).toNat = _
    rw [hvpv, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, toNat_addK _ 2 (by omega), hkeN]
    omega

/-! ## 2. Ids and contracts -/

/-- The region ids of the JSON check in a book: `kind .. kind + 6` are the seven kinds. -/
structure JsonIds where
  val : Nat
  kind : Nat
  tail : Nat
  members : Nat

def JsonIds.Small (ids : JsonIds) : Prop :=
  ids.val < 2 ^ 63 ∧ ids.kind < 2 ^ 63 ∧ ids.tail < 2 ^ 63 ∧ ids.members < 2 ^ 63

/-- `json_val` and each kind's region on `(node, pos)`, carried `[sb, tb, tb2]`: the node holds a value
whose bytes start at `pos` and end at the returned position. -/
def valC : RegionContract
  | mem, t, pos, [sb, tb, tb2], ret =>
    TableOk mem tb → TableFor respStep mem tb2 → ∃ v, Tree mem sb v t ∧ mem t = (pos, ret)
  | _, _, _, _, _ => True

/-- `json_tail` on `(cell, pos)`, carried `[sb, tb, tb2, first]`: the list cell holds elements whose
serialization through `]` (after a first element when `first` is not `0`) is the bytes from `pos`
to the returned position. -/
def tailC : RegionContract
  | mem, c, pos, [sb, tb, tb2, first], ret =>
    TableOk mem tb → TableFor respStep mem tb2 →
      ∃ xs, LTree mem sb xs c ∧ pos.toNat ≤ ret.toNat ∧
        streamBytes mem sb pos.toNat (ret.toNat - pos.toNat) =
          (if first = 0#64 then serTail xs else serTail1 xs)
  | _, _, _, _, _ => True

/-- `json_members`, as `json_tail` for an object's members through `}`. -/
def membersC : RegionContract
  | mem, c, pos, [sb, tb, tb2, first], ret =>
    TableOk mem tb → TableFor respStep mem tb2 →
      ∃ ms, OTree mem sb ms c ∧ pos.toNat ≤ ret.toNat ∧
        streamBytes mem sb pos.toNat (ret.toNat - pos.toNat) =
          (if first = 0#64 then serMembers ms else serMembers1 ms)
  | _, _, _, _, _ => True

/-- A book's contract table gives the JSON regions these contracts at their ids. -/
def JsonIds.Agrees (ids : JsonIds) (C : Nat → RegionContract) : Prop :=
  C ids.val = valC ∧ (∀ i < 7, C (ids.kind + i) = valC) ∧
    C ids.tail = tailC ∧ C ids.members = membersC

/-- Assign `valC`, `tailC`, and `membersC` to `ids` on top of a base contract table. -/
def JsonIds.assign (ids : JsonIds) (base : Nat → RegionContract) (r : Nat) : RegionContract :=
  if r = ids.tail then tailC
  else if r = ids.members then membersC
  else if r = ids.val ∨ (ids.kind ≤ r ∧ r < ids.kind + 7) then valC
  else base r

/-- Executable disjointness check on `ids`. -/
def JsonIds.checkDisjoint (ids : JsonIds) : Bool :=
  decide (ids.val ≠ ids.tail) && decide (ids.val ≠ ids.members) &&
  decide (ids.tail ≠ ids.members) &&
  decide (ids.tail < ids.kind ∨ ids.kind + 7 ≤ ids.tail) &&
  decide (ids.members < ids.kind ∨ ids.kind + 7 ≤ ids.members)

theorem JsonIds.assign_agrees (ids : JsonIds) (base : Nat → RegionContract)
    (h : ids.checkDisjoint = true) : ids.Agrees (ids.assign base) := by
  simp only [JsonIds.checkDisjoint, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hvt, hvm⟩, htm⟩, htk⟩, hmk⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [JsonIds.assign, hvt, hvm]
  · intro i hi
    have h1 : ids.kind + i ≠ ids.tail := by omega
    have h2 : ids.kind + i ≠ ids.members := by omega
    have h3 : ids.kind ≤ ids.kind + i ∧ ids.kind + i < ids.kind + 7 := by omega
    simp [JsonIds.assign, h1, h2, h3.1, h3.2]
  · simp [JsonIds.assign]
  · simp [JsonIds.assign, Ne.symm htm]

/-! ## 3. The regions -/

/-- `json_val`. -/
def valProg (ids : JsonIds) : SemM (W .u64) := do
  let t ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let tb ← carryInW 1
  let tb2 ← carryInW 2
  let t1 ← addKW t 1#64
  let k ← consReadW t1.toConsPtr
  let seven ← constW 7#64
  requireLtW k.1 seven
  let kb ← constW (BitVec.ofNat 64 ids.kind)
  let callee ← addW kb k.1
  callW callee t pos [sb, tb, tb2]

/-- A literal (`null`, `true`, `false`): kind `k`, bytes `bs`. -/
def litProg (k : Nat) (bs : List Nat) : SemM (W .u64) := do
  let t ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let ec ← nodeChkW t pos k
  let m ← mW sb pos bs
  requireW m
  let e' ← addKW pos (BitVec.ofNat 64 bs.length)
  requireEqW ec.1 e'
  pure ec.1

/-- A number: the second automaton accepts the node's bytes. -/
def numProg (tx : TextIds) : SemM (W .u64) := do
  let t ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let tb2 ← carryInW 2
  let ec ← nodeChkW t pos 3
  let len ← subW ec.1 pos
  let r ← scanW tx sb tb2 pos len 0
  let q ← shrW r 2
  let two ← constW 2#64
  requireEqW q two
  pure ec.1

/-- A string: quotes around a run the string scanner accepts. -/
def strProg (tx : TextIds) : SemM (W .u64) := do
  let t ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let tb ← carryInW 1
  let ec ← nodeChkW t pos 4
  let p2 ← addKW pos 2#64
  requireLeW p2 ec.1
  let m1 ← mW sb pos [34]
  requireW m1
  let e1 ← subKW ec.1 1#64
  let m2 ← mW sb e1 [34]
  requireW m2
  let p1 ← addKW pos 1#64
  let len ← subW e1 p1
  let ok ← scanOkW tx sb tb p1 len 0
  requireW ok
  pure ec.1

/-- An array (`open = 91`, the tail region) or an object (`open = 123`, the members region):
kind `k`. -/
def boxProg (k opener callee : Nat) : SemM (W .u64) := do
  let t ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let tb ← carryInW 1
  let tb2 ← carryInW 2
  let ec ← nodeChkW t pos k
  let m ← mW sb pos [opener]
  requireW m
  let p1 ← addKW pos 1#64
  let one ← constW 1#64
  let cid ← constW (BitVec.ofNat 64 callee)
  let r ← callW cid ec.2 p1 [sb, tb, tb2, one]
  requireEqW r ec.1
  pure ec.1

/-- `json_tail`. -/
def tailProg (ids : JsonIds) : SemM (W .u64) := do
  let c ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let tb ← carryInW 1
  let tb2 ← carryInW 2
  let first ← carryInW 3
  let o ← sepW sb c pos first 93
  let vid ← constW (BitVec.ofNat 64 ids.val)
  let tid ← constW (BitVec.ofNat 64 ids.tail)
  let z ← constW 0#64
  let r ← withGuard o.cons (callW vid o.node o.p [sb, tb, tb2])
  let r2 ← withGuard o.cons (callW tid o.next r [sb, tb, tb2, z])
  muxW o.isNil o.p1 r2

/-- `json_members`. -/
def membersProg (tx : TextIds) (ids : JsonIds) : SemM (W .u64) := do
  let c ← arg0W
  let pos ← arg1W
  let sb ← carryInW 0
  let tb ← carryInW 1
  let tb2 ← carryInW 2
  let first ← carryInW 3
  let o ← sepW sb c pos first 125
  let km ← keyW tx sb tb c o.p
  let a3 ← orW o.isNil km.1
  requireW a3
  let vid ← constW (BitVec.ofNat 64 ids.val)
  let mid ← constW (BitVec.ofNat 64 ids.members)
  let z ← constW 0#64
  let r ← withGuard o.cons (callW vid o.node km.2 [sb, tb, tb2])
  let r2 ← withGuard o.cons (callW mid o.next r [sb, tb, tb2, z])
  muxW o.isNil o.p1 r2

def valSrc (ids : JsonIds) : SemSrc := SemM.regionC ids.val "json_val" 1 3 (valProg ids)
def nullSrc (ids : JsonIds) : SemSrc :=
  SemM.regionC ids.kind "json_null" 1 3 (litProg 0 [110, 117, 108, 108])
def trueSrc (ids : JsonIds) : SemSrc :=
  SemM.regionC (ids.kind + 1) "json_true" 1 3 (litProg 1 [116, 114, 117, 101])
def falseSrc (ids : JsonIds) : SemSrc :=
  SemM.regionC (ids.kind + 2) "json_false" 1 3 (litProg 2 [102, 97, 108, 115, 101])
def numSrc (tx : TextIds) (ids : JsonIds) : SemSrc := SemM.regionC (ids.kind + 3) "json_num" 1 3 (numProg tx)
def strSrc (tx : TextIds) (ids : JsonIds) : SemSrc := SemM.regionC (ids.kind + 4) "json_str" 1 3 (strProg tx)
def arrSrc (ids : JsonIds) : SemSrc :=
  SemM.regionC (ids.kind + 5) "json_arr" 1 3 (boxProg 5 91 ids.tail)
def objSrc (ids : JsonIds) : SemSrc :=
  SemM.regionC (ids.kind + 6) "json_obj" 1 3 (boxProg 6 123 ids.members)
def tailSrc (ids : JsonIds) : SemSrc := SemM.regionC ids.tail "json_tail" 1 4 (tailProg ids)
def membersSrc (tx : TextIds) (ids : JsonIds) : SemSrc :=
  SemM.regionC ids.members "json_members" 1 4 (membersProg tx ids)

/-! ## 4. The regions satisfy their contracts -/

/-- A region with three carried inputs, read through its words. -/
theorem region3 (book : SemBook) (sponge : SpongeRel) (C : BookContracts book) (id : Nat) (name : String)
    (prog : SemM (W .u64))
    (h : ∀ (mem : Heap) (a0 a1 c0 c1 c2 : BitVec 64) (V : Nat → BitVec 64) (es : ESt),
      V 0 = a0 → V 1 = a1 → V 2 = c0 → V 3 = c1 → V 4 = c2 →
      SemBWP mem sponge (ContractCallOk C mem) V ⟨5⟩ true 6 es prog
        (fun retW _ _ => C id mem a0 a1 [c0, c1, c2] (V retW.id))) :
    RegionSatisfiesContract book sponge C (SemM.regionC id name 1 3 prog) := by
  refine regionSatisfiesContract_of_bwp book sponge C id name 1 3 prog ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨c0, c1, c2, rfl⟩ : ∃ c0 c1 c2, cs = [c0, c1, c2] := by
    match cs, hcs with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  exact h mem a0 a1 c0 c1 c2 V es₁ h0 h1 (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide))

/-- A region with four carried inputs, read through its words. -/
theorem region4 (book : SemBook) (sponge : SpongeRel) (C : BookContracts book) (id : Nat) (name : String)
    (prog : SemM (W .u64))
    (h : ∀ (mem : Heap) (a0 a1 c0 c1 c2 c3 : BitVec 64) (V : Nat → BitVec 64) (es : ESt),
      V 0 = a0 → V 1 = a1 → V 2 = c0 → V 3 = c1 → V 4 = c2 → V 5 = c3 →
      SemBWP mem sponge (ContractCallOk C mem) V ⟨6⟩ true 7 es prog
        (fun retW _ _ => C id mem a0 a1 [c0, c1, c2, c3] (V retW.id))) :
    RegionSatisfiesContract book sponge C (SemM.regionC id name 1 4 prog) := by
  refine regionSatisfiesContract_of_bwp book sponge C id name 1 4 prog ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨c0, c1, c2, c3, rfl⟩ : ∃ c0 c1 c2 c3, cs = [c0, c1, c2, c3] := by
    match cs, hcs with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  exact h mem a0 a1 c0 c1 c2 c3 V es₁ h0 h1 (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide))
    (hvc 3 (by decide))

theorem val_satisfies (book : SemBook) (ids : JsonIds) (hids : ids.Small) (C : BookContracts book)
    (hC : ids.Agrees C) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (valSrc ids) := by
  obtain ⟨hCv, hCk, _, _⟩ := hC
  refine region3 book sponge C ids.val "json_val" (valProg ids) ?_
  intro mem a0 a1 sb tb tb2 V es h0 h1 h2 h3 h4
  simp only [valProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd]
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro t1 n1 _ _ ⟨hn1, ht1, _, ht1v⟩
  refine (bwp_consReadW (p := t1.toConsPtr) (by exact ht1)).step ?_
  intro k n2 _ _ ⟨hn2, hk0, hk1, hkT, _⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro seven n3 _ _ ⟨hn3, hseven, _, hsevenv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ n4 _ _ ⟨hn4, _, hlt⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro kb n5 _ _ ⟨hn5, hkb, _, hkbv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro callee n6 _ _ ⟨hn6, hcallee, _, hcalleev⟩
  refine (bwp_callW (by omega) (by dsimp only; omega) (by dsimp only; omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> (dsimp only; omega))).weaken ?_
  intro ret n7 _ _ ⟨hn7, hret, hrT, _⟩
  have hc := hrT rfl rfl
  have hk7 : (V k.1.id).toNat < 7 := by have := hlt rfl; rwa [hsevenv] at this
  have hcal : (V callee.id).toNat = ids.kind + (V k.1.id).toNat := by
    rw [hcalleev, hkbv, toNat_add_lt _ _ (by rw [toNat_ofNat_lt _ (by have := hids.2.1; omega)]; have := hids.2.1; omega),
      toNat_ofNat_lt _ (by have := hids.2.1; omega)]
  simp only [hcal, hCk _ hk7, List.map_cons, List.map_nil] at hc
  rw [hCv]
  simpa [h0, h1, h2, h3, h4] using hc

theorem streamBytes_one (mem : Heap) (base : BitVec 64) (off : Nat) :
    streamBytes mem base off 1 = [streamByte mem base off] := by
  simp [streamBytes]

/-- A literal's region: kind `k` and bytes `bs` are how the value `v` is held (`hv`). -/
theorem lit_satisfies (book : SemBook) (C : BookContracts book) (sponge : SpongeRel)
    (id : Nat) (name : String) (k : Nat) (bs : List Nat) (v : JVal) (hCi : C id = valC)
    (hbs : ConstOk false bs) (hlen : bs.length < 2 ^ 32)
    (hv : ∀ (mem : Heap) (sb t : BitVec 64), (∃ c, Ext mem sb t k bs c) → Tree mem sb v t) :
    RegionSatisfiesContract book sponge C (SemM.regionC id name 1 3 (litProg k bs)) := by
  refine region3 book sponge C id name (litProg k bs) ?_
  intro mem a0 a1 sb tb tb2 V es h0 h1 h2 h3 h4
  simp only [litProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd, hCi]
  refine (bwp_nodeChkW k (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro ec n1 _ _ ⟨hn1, he, hc, hm0, hm1, hle, hlim⟩
  simp only [h0, h1] at hm0 hm1 hle
  have hlim' : (V ec.1.id).toNat < 2 ^ 60 := hlim
  refine (bwp_mW bs (by dsimp only; omega) (by dsimp only; omega) hbs
    (by simp only [h1]; omega)).step ?_
  intro m n2 _ _ ⟨hn2, hm, hmv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n3 _ _ ⟨hn3, _, hreq⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro e' n4 _ _ ⟨hn4, he', _, he'v⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n5 _ _ ⟨hn5, _, heq⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  intro _ _
  simp only [h1, h2] at hmv he'v
  have hbytes : streamBytes mem sb a1.toNat bs.length = bs := by
    have := hreq rfl; rw [hmv] at this; exact of_decide_eq_true this
  have heN : (V ec.1.id).toNat = a1.toNat + bs.length := by
    rw [heq rfl, he'v]; exact toNat_addK _ _ (by omega)
  refine ⟨v, hv mem sb a0 ⟨V ec.2.id, a1, V ec.1.id, hm0, hm1, hle, hlim, ?_⟩, hm0⟩
  rw [heN, Nat.add_sub_cancel_left]; exact hbytes

theorem null_satisfies (book : SemBook) (ids : JsonIds) (C : BookContracts book) (hC : ids.Agrees C)
    (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (nullSrc ids) :=
  lit_satisfies book C sponge ids.kind "json_null" 0 _ .null (hC.2.1 0 (by decide)) (by decide) (by decide)
    (fun _ _ _ h => by unfold Tree; exact h)

theorem true_satisfies (book : SemBook) (ids : JsonIds) (C : BookContracts book) (hC : ids.Agrees C)
    (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (trueSrc ids) :=
  lit_satisfies book C sponge (ids.kind + 1) "json_true" 1 _ (.bool true) (hC.2.1 1 (by decide)) (by decide)
    (by decide) (fun _ _ _ h => by unfold Tree; exact h)

theorem false_satisfies (book : SemBook) (ids : JsonIds) (C : BookContracts book) (hC : ids.Agrees C)
    (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (falseSrc ids) :=
  lit_satisfies book C sponge (ids.kind + 2) "json_false" 2 _ (.bool false) (hC.2.1 2 (by decide)) (by decide)
    (by decide) (fun _ _ _ h => by unfold Tree; exact h)

theorem num_satisfies (book : SemBook) (tx : TextIds) (htx : tx.part < 2 ^ 64) (ids : JsonIds)
    (C : BookContracts book) (hCt : C tx.part = partC) (hC : ids.Agrees C) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (numSrc tx ids) := by
  refine region3 book sponge C _ "json_num" (numProg tx) ?_
  intro mem a0 a1 sb tb tb2 V es h0 h1 h2 h3 h4
  simp only [numProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd, hC.2.1 3 (by decide)]
  refine (Classical.em (TableFor respStep mem tb2)).elim (fun htab => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun _ h => absurd h hn⟩)
  refine (bwp_nodeChkW 3 (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro ec n1 _ _ ⟨hn1, he, hc, hm0, hm1, hle, hlim⟩
  simp only [h0, h1] at hm0 hm1 hle
  have hlim' : (V ec.1.id).toNat < 2 ^ 60 := hlim
  refine (SemBWP.of_semWP (wp_subW (by omega) (by dsimp only; omega))).step ?_
  intro len n2 _ _ ⟨hn2, hlen, _, hlenv⟩
  simp only [h1] at hlenv
  have hlenN : (V len.id).toNat = (V ec.1.id).toNat - a1.toNat := by
    rw [hlenv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle)]
  refine (bwp_scanW tx htx hCt respStep respStep_lt 0 (by decide) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by omega) (by simpa [h4] using htab)).step ?_
  intro r n3 _ _ ⟨hn3, hr, hrv⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro q n4 _ _ ⟨hn4, hq, _, hqv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro two n5 _ _ ⟨hn5, htwo, _, htwov⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n6 _ _ ⟨hn6, _, heq⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  intro _ _
  have hrv' := hrv (by rw [hlenN]; omega)
  simp only [h1, h2, hlenN] at hrv'
  obtain ⟨l, hl⟩ : ∃ l, l = streamBytes mem sb a1.toNat ((V ec.1.id).toNat - a1.toNat) := ⟨_, rfl⟩
  rw [← hl] at hrv'
  have hacc : respRun 0 l / 4 = 2 := by
    have h := congrArg BitVec.toNat (heq rfl)
    rw [hqv, htwov, hrv', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      toNat_scanRun respStep respStep_lt 0 (by decide)] at h
    exact h
  have hlex := numLexOk_of_respRun l (hl ▸ streamBytes_byteRange _ _ _ _) hacc
  refine ⟨.num l, ?_, hm0⟩
  unfold Tree
  exact ⟨hlex, V ec.2.id, a1, V ec.1.id, hm0, hm1, hle, hlim, hl.symm⟩

theorem str_satisfies (book : SemBook) (tx : TextIds) (htx : tx.part < 2 ^ 64) (ids : JsonIds)
    (C : BookContracts book) (hCt : C tx.part = partC) (hC : ids.Agrees C) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (strSrc tx ids) := by
  refine region3 book sponge C _ "json_str" (strProg tx) ?_
  intro mem a0 a1 sb tb tb2 V es h0 h1 h2 h3 h4
  simp only [strProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd, hC.2.1 4 (by decide)]
  refine (Classical.em (TableOk mem tb)).elim (fun htab => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun h _ => absurd h hn⟩)
  refine (bwp_nodeChkW 4 (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro ec n1 _ _ ⟨hn1, he, hc, hm0, hm1, hle, hlim⟩
  simp only [h0, h1] at hm0 hm1 hle
  have hlim' : (V ec.1.id).toNat < 2 ^ 60 := hlim
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro p2 n2 _ _ ⟨hn2, hp2, _, hp2v⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ n3 _ _ ⟨hn3, _, hle2⟩
  refine (bwp_mW [34] (by dsimp only; omega) (by dsimp only; omega) (by decide)
    (by simp only [h1, List.length_cons, List.length_nil]; omega)).step ?_
  intro m1 n4 _ _ ⟨hn4, hm1', hm1v⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n5 _ _ ⟨hn5, _, hreq1⟩
  refine (SemBWP.of_semWP (wp_subKW (by omega))).step ?_
  intro e1 n6 _ _ ⟨hn6, he1, _, he1v⟩
  have hp2N : (V p2.id).toNat = a1.toNat + 2 := by
    rw [hp2v]; simp only [h1]; exact toNat_addK _ 2 (by omega)
  have hle2' : a1.toNat + 2 ≤ (V ec.1.id).toNat := by have := hle2 rfl; rwa [hp2N] at this
  have he1N : (V e1.id).toNat = (V ec.1.id).toNat - 1 := by
    rw [he1v, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 1 ≤ _; omega)]; rfl
  refine (bwp_mW [34] (by dsimp only; omega) (by omega) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega)).step ?_
  intro m2 n7 _ _ ⟨hn7, hm2', hm2v⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n8 _ _ ⟨hn8, _, hreq2⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro p1 n9 _ _ ⟨hn9, hp1, _, hp1v⟩
  have hp1N : (V p1.id).toNat = a1.toNat + 1 := by
    rw [hp1v]; simp only [h1]; exact toNat_addK _ 1 (by omega)
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro len n10 _ _ ⟨hn10, hlen, _, hlenv⟩
  have hlenN : (V len.id).toNat = (V ec.1.id).toNat - a1.toNat - 2 := by
    rw [hlenv, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), he1N, hp1N]; omega
  refine (bwp_scanOkW tx htx hCt strScanStep strScanStep_lt 0 (by decide) (by dsimp only; omega)
    (by dsimp only; omega) (by omega) (by omega) (by simpa [h3] using htab)).step ?_
  intro ok n11 _ _ ⟨hn11, hok, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n12 _ _ ⟨hn12, _, hreq3⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  intro _ _
  simp only [h1, h2, List.length_cons, List.length_nil] at hm1v hm2v
  have hq1 : streamBytes mem sb a1.toNat 1 = [34] := by
    have := hreq1 rfl; rw [hm1v] at this; exact of_decide_eq_true this
  have hq2 : streamBytes mem sb ((V ec.1.id).toNat - 1) 1 = [34] := by
    have := hreq2 rfl; rw [hm2v, he1N] at this; exact of_decide_eq_true this
  have hrun : strScanRun 0 (streamBytes mem sb (a1.toNat + 1) ((V ec.1.id).toNat - a1.toNat - 2)) = 0 := by
    have := hreq3 rfl
    rw [hokv (by rw [hlenN]; omega)] at this
    simp only [h2, hp1N, hlenN] at this
    exact of_decide_eq_true this
  obtain ⟨s, hs, hu⟩ := (strScan_iff _ (streamBytes_byteRange _ _ _ _)).mp hrun
  refine ⟨.str s, ?_, hm0⟩
  unfold Tree
  refine ⟨hu, V ec.2.id, a1, V ec.1.id, hm0, hm1, hle, hlim, ?_⟩
  have hsplit : (V ec.1.id).toNat - a1.toNat = 1 + (((V ec.1.id).toNat - a1.toNat - 2) + 1) := by omega
  rw [hsplit, streamBytes_add, streamBytes_add, hq1, hs,
    show a1.toNat + 1 + ((V ec.1.id).toNat - a1.toNat - 2) = (V ec.1.id).toNat - 1 by omega, hq2]
  simp

/-- A container's region: the bracket, then the callee over the node's cells (`hcallee` reads the
callee's contract: the bytes after the bracket, and the value a node over them holds). -/
theorem box_satisfies (book : SemBook) (C : BookContracts book) (sponge : SpongeRel)
    (id : Nat) (name : String) (k opener callee : Nat) (hcal : callee < 2 ^ 64) (hop : opener < 256)
    (hCi : C id = valC)
    (hcallee : ∀ (mem : Heap) (c p1 sb tb tb2 r : BitVec 64), C callee mem c p1 [sb, tb, tb2, 1#64] r →
      TableOk mem tb → TableFor respStep mem tb2 →
      ∃ rest : Bytes, p1.toNat ≤ r.toNat ∧ streamBytes mem sb p1.toNat (r.toNat - p1.toNat) = rest ∧
        ∀ t, Ext mem sb t k (opener :: rest) c → ∃ v, Tree mem sb v t) :
    RegionSatisfiesContract book sponge C (SemM.regionC id name 1 3 (boxProg k opener callee)) := by
  refine region3 book sponge C id name (boxProg k opener callee) ?_
  intro mem a0 a1 sb tb tb2 V es h0 h1 h2 h3 h4
  simp only [boxProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd, hCi]
  refine (bwp_nodeChkW k (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro ec n1 _ _ ⟨hn1, he, hc, hm0, hm1, hle, hlim⟩
  simp only [h0, h1] at hm0 hm1 hle
  have hlim' : (V ec.1.id).toNat < 2 ^ 60 := hlim
  refine (bwp_mW [opener] (by dsimp only; omega) (by dsimp only; omega)
    (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact ⟨hop, by simp⟩)
    (by simp only [h1, List.length_cons, List.length_nil]; omega)).step ?_
  intro m n2 _ _ ⟨hn2, hm, hmv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n3 _ _ ⟨hn3, _, hreq⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro p1 n4 _ _ ⟨hn4, hp1, _, hp1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n5 _ _ ⟨hn5, hone, _, honev⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cid n6 _ _ ⟨hn6, hcid, _, hcidv⟩
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega))).step ?_
  intro r n7 _ _ ⟨hn7, hr, hrT, _⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ n8 _ _ ⟨hn8, _, heq⟩
  refine SemBWP.pure (fun _ _ _ => ?_)
  intro htab htab2
  have hc' := hrT rfl rfl
  simp only [hcidv, toNat_ofNat_lt _ hcal, List.map_cons, List.map_nil, h2, h3, h4, honev] at hc'
  obtain ⟨rest, hpr, hbytes, htree⟩ := hcallee mem _ _ sb tb tb2 _ hc' htab htab2
  have hp1N : (V p1.id).toNat = a1.toNat + 1 := by
    rw [hp1v]; simp only [h1]; exact toNat_addK _ 1 (by omega)
  rw [heq rfl, hp1N] at hpr hbytes
  simp only [h1, h2, List.length_cons, List.length_nil] at hmv
  have hq : streamBytes mem sb a1.toNat 1 = [opener] := by
    have := hreq rfl; rw [hmv] at this; exact of_decide_eq_true this
  obtain ⟨v, hv⟩ := htree a0 ⟨a1, V ec.1.id, hm0, hm1, hle, hlim, by
    rw [show (V ec.1.id).toNat - a1.toNat = 1 + ((V ec.1.id).toNat - (a1.toNat + 1)) by omega,
      streamBytes_add, hq, hbytes]; rfl⟩
  exact ⟨v, hv, hm0⟩

theorem arr_satisfies (book : SemBook) (ids : JsonIds) (hids : ids.Small) (C : BookContracts book)
    (hC : ids.Agrees C) (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (arrSrc ids) :=
  box_satisfies book C sponge (ids.kind + 5) "json_arr" 5 91 ids.tail (by have := hids.2.2.1; omega) (by decide)
    (hC.2.1 5 (by decide)) (by
      intro mem c p1 sb tb tb2 r hc htab htab2
      rw [hC.2.2.1] at hc
      obtain ⟨xs, hxs, hle, hb⟩ := hc htab htab2
      rw [iteF (by decide)] at hb
      exact ⟨_, hle, hb, fun t ht => ⟨.arr xs, by unfold Tree; exact ⟨c, ht, hxs⟩⟩⟩)

theorem obj_satisfies (book : SemBook) (ids : JsonIds) (hids : ids.Small) (C : BookContracts book)
    (hC : ids.Agrees C) (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (objSrc ids) :=
  box_satisfies book C sponge (ids.kind + 6) "json_obj" 6 123 ids.members (by have := hids.2.2.2; omega) (by decide)
    (hC.2.1 6 (by decide)) (by
      intro mem c p1 sb tb tb2 r hc htab htab2
      rw [hC.2.2.2] at hc
      obtain ⟨ms, hms, hle, hb⟩ := hc htab htab2
      rw [iteF (by decide)] at hb
      exact ⟨_, hle, hb, fun t ht => ⟨.obj ms, by unfold Tree; exact ⟨c, ht, hms⟩⟩⟩)

theorem tail_satisfies (book : SemBook) (ids : JsonIds) (hids : ids.Small) (C : BookContracts book)
    (hC : ids.Agrees C) (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (tailSrc ids) := by
  obtain ⟨hCv, _, hCt, _⟩ := hC
  refine region4 book sponge C ids.tail "json_tail" (tailProg ids) ?_
  intro mem a0 a1 sb tb tb2 first V es h0 h1 h2 h3 h4 h5
  simp only [tailProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd, hCt]
  refine (bwp_sepW 93 (by decide) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega)).step ?_
  intro o n1 _ _ ⟨hn1, hoNil, hoCons, hoP, hoP1, hoNode, hoNext, hpos, hnodev, hnextv, hnilb, hconsb,
    hp1N, hnilF, hconsF⟩
  simp only [h0, h1, h2, h5] at hpos hnodev hnextv hnilb hconsb hp1N hnilF hconsF
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro vid n2 _ _ ⟨hn2, hvid, _, hvidv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro tid n3 _ _ ⟨hn3, htid, _, htidv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n4 _ _ ⟨hn4, hz, _, hzv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> (dsimp only; omega)) ?_
  intro r n5 _ hn5 hr hrT _
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r2 n6 _ hn6 hr2 hr2T _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro ret n7 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro htab htab2
  rw [hretv]
  by_cases hz : (mem a0).1 = 0#64
  · have hnb : (V o.isNil.id).getLsbD 0 = true := by rw [hnilb]; simpa using hz
    rw [iteT hnb]
    refine ⟨.nil, by unfold LTree; exact hz, by rw [hp1N]; omega, ?_⟩
    rw [hp1N, Nat.add_sub_cancel_left, hnilF hz]
    split <;> rfl
  · have hnb : (V o.isNil.id).getLsbD 0 = false := by rw [hnilb]; simpa using hz
    have hcb : (V o.cons.id).getLsbD 0 = true := by rw [hconsb]; simpa using hz
    rw [iteF (by rw [hnb]; decide)]
    obtain ⟨hpP, hcomma⟩ := hconsF hz
    have hv := hrT hcb
    simp only [hvidv, toNat_ofNat_lt _ (show ids.val < 2 ^ 64 by have := hids.1; omega), hCv, valC,
      List.map_cons, List.map_nil, h2, h3, h4] at hv
    obtain ⟨v, hvt, hvm⟩ := hv htab htab2
    have ht := hr2T hcb
    simp only [htidv, toNat_ofNat_lt _ (show ids.tail < 2 ^ 64 by have := hids.2.2.1; omega), hCt, tailC,
      List.map_cons, List.map_nil, h2, h3, h4, hzv] at ht
    obtain ⟨xs, hxs, hrr2, hxb⟩ := ht htab htab2
    rw [iteT trivial] at hxb
    obtain ⟨c', s, e, hm, _, hse, he, hsb⟩ := tree_ser mem sb v _ hvt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hvm.symm.trans hm)
    have hlt : LTree mem sb (.cons v xs) a0 := by
      unfold LTree
      exact ⟨hz, by rw [← hnodev]; exact hvt, by rw [← hnextv]; exact hxs⟩
    obtain ⟨P, hP⟩ : ∃ P, P = (V o.p.id).toNat := ⟨_, rfl⟩
    rw [← hP] at hse hsb hpP
    have hval : streamBytes mem sb P ((V r2.id).toNat - P) = ser v ++ serTail xs := by
      rw [show (V r2.id).toNat - P = ((V r.id).toNat - P) + ((V r2.id).toNat - (V r.id).toNat) by omega,
        streamBytes_add, hsb, show P + ((V r.id).toNat - P) = (V r.id).toNat by omega, hxb]
    by_cases hf : first = 0#64
    · have hpE : P = a1.toNat + 1 := by rw [hpP, iteT hf]
      refine ⟨.cons v xs, hlt, by omega, ?_⟩
      rw [iteT hf, show (V r2.id).toNat - a1.toNat = 1 + ((V r2.id).toNat - (a1.toNat + 1)) by omega,
        streamBytes_add, hcomma hf, ← hpE, hval]
      simp [serTail]
    · have hpE : P = a1.toNat := by rw [hpP, iteF hf]; rfl
      refine ⟨.cons v xs, hlt, by omega, ?_⟩
      rw [iteF hf, ← hpE, hval]
      simp [serTail1]

theorem members_satisfies (book : SemBook) (tx : TextIds) (htx : tx.part < 2 ^ 64) (ids : JsonIds)
    (hids : ids.Small) (C : BookContracts book) (hCp : C tx.part = partC) (hC : ids.Agrees C)
    (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (membersSrc tx ids) := by
  obtain ⟨hCv, _, _, hCm⟩ := hC
  refine region4 book sponge C ids.members "json_members" (membersProg tx ids) ?_
  intro mem a0 a1 sb tb tb2 first V es h0 h1 h2 h3 h4 h5
  simp only [membersProg, arg0W, arg1W, carryInW, sem_pure_bind, Nat.reduceAdd, hCm]
  refine (Classical.em (TableOk mem tb)).elim (fun htab => ?_)
    (fun hn => ⟨fun _ _ _ _ _ _ => fun h _ => absurd h hn⟩)
  refine (bwp_sepW 125 (by decide) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega)).step ?_
  intro o n1 _ _ ⟨hn1, hoNil, hoCons, hoP, hoP1, hoNode, hoNext, hpos, hnodev, hnextv, hnilb, hconsb,
    hp1N, hnilF, hconsF⟩
  simp only [h0, h1, h2, h5] at hpos hnodev hnextv hnilb hconsb hp1N hnilF hconsF
  refine (bwp_keyW tx htx hCp (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by omega) (by simpa [h3] using htab)).step ?_
  intro km n2 _ _ ⟨hn2, hkm1, hkm2, hkey⟩
  simp only [h0, h2] at hkey
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro a3 n3 _ _ ⟨hn3, ha3, _, ha3v⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n4 _ _ ⟨hn4, _, hreq3⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro vid n5 _ _ ⟨hn5, hvid, _, hvidv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro mid n6 _ _ ⟨hn6, hmid, _, hmidv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n7 _ _ ⟨hn7, hz, _, hzv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> (dsimp only; omega)) ?_
  intro r n8 _ hn8 hr hrT _
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r2 n9 _ hn9 hr2 hr2T _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro ret n10 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  intro _ htab2
  rw [hretv]
  by_cases hz : (mem a0).1 = 0#64
  · have hnb : (V o.isNil.id).getLsbD 0 = true := by rw [hnilb]; simpa using hz
    rw [iteT hnb]
    refine ⟨.nil, by unfold OTree; exact hz, by rw [hp1N]; omega, ?_⟩
    rw [hp1N, Nat.add_sub_cancel_left, hnilF hz]
    split <;> rfl
  · have hnb : (V o.isNil.id).getLsbD 0 = false := by rw [hnilb]; simpa using hz
    have hcb : (V o.cons.id).getLsbD 0 = true := by rw [hconsb]; simpa using hz
    rw [iteF (by rw [hnb]; decide)]
    obtain ⟨hpP, hcomma⟩ := hconsF hz
    have hb4 : (V km.1.id).getLsbD 0 = true := by
      have := hreq3 rfl
      rw [ha3v, BitVec.getLsbD_or, hnb, Bool.false_or] at this
      exact this
    obtain ⟨k, hk, hkb, hvpN⟩ := hkey (by rw [hpP]; split <;> omega) hb4
    have hv := hrT hcb
    simp only [hvidv, toNat_ofNat_lt _ (show ids.val < 2 ^ 64 by have := hids.1; omega), hCv, valC,
      List.map_cons, List.map_nil, h2, h3, h4] at hv
    obtain ⟨v, hvt, hvm⟩ := hv htab htab2
    have ht := hr2T hcb
    simp only [hmidv, toNat_ofNat_lt _ (show ids.members < 2 ^ 64 by have := hids.2.2.2; omega), hCm,
      membersC, List.map_cons, List.map_nil, h2, h3, h4, hzv] at ht
    obtain ⟨ms, hms, hrr2, hxb⟩ := ht htab htab2
    rw [iteT trivial] at hxb
    obtain ⟨c', s, e, hm, _, hse, he, hsb⟩ := tree_ser mem sb v _ hvt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hvm.symm.trans hm)
    rw [hvpN] at hse hsb
    have hot : OTree mem sb (.cons k v ms) a0 := by
      unfold OTree
      exact ⟨hz, hk, by rw [← hnodev]; exact hvt, by rw [← hnextv]; exact hms⟩
    obtain ⟨P, hP⟩ : ∃ P, P = (V o.p.id).toNat := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = (mem (a0 + 1#64)).2.toNat := ⟨_, rfl⟩
    rw [← hP] at hkb hse hsb hpP
    rw [← hL] at hkb hse hsb
    have hmember : streamBytes mem sb P ((V r2.id).toNat - P) =
        34 :: esc k ++ 34 :: 58 :: ser v ++ serMembers ms := by
      rw [show (V r2.id).toNat - P = (L + 3) + (((V r.id).toNat - (P + L + 3)) +
          ((V r2.id).toNat - (V r.id).toNat)) by omega,
        streamBytes_add mem sb P (L + 3), hkb, show P + (L + 3) = P + L + 3 by omega,
        streamBytes_add mem sb (P + L + 3), hsb,
        show P + L + 3 + ((V r.id).toNat - (P + L + 3)) = (V r.id).toNat by omega, hxb]
      simp
    by_cases hf : first = 0#64
    · have hpE : P = a1.toNat + 1 := by rw [hpP, iteT hf]
      refine ⟨.cons k v ms, hot, by omega, ?_⟩
      rw [iteT hf, show (V r2.id).toNat - a1.toNat = 1 + ((V r2.id).toNat - (a1.toNat + 1)) by omega,
        streamBytes_add, hcomma hf, ← hpE, hmember]
      simp [serMembers]
    · have hpE : P = a1.toNat := by rw [hpP, iteF hf]; rfl
      refine ⟨.cons k v ms, hot, by omega, ?_⟩
      rw [iteF hf, ← hpE, hmember]
      simp [serMembers1]

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.val_satisfies PanZk.WitnessedCall.Resp.null_satisfies
  PanZk.WitnessedCall.Resp.true_satisfies PanZk.WitnessedCall.Resp.false_satisfies
  PanZk.WitnessedCall.Resp.num_satisfies PanZk.WitnessedCall.Resp.str_satisfies
  PanZk.WitnessedCall.Resp.arr_satisfies PanZk.WitnessedCall.Resp.obj_satisfies
  PanZk.WitnessedCall.Resp.tail_satisfies PanZk.WitnessedCall.Resp.members_satisfies
  PanZk.WitnessedCall.Resp.JsonIds.assign_agrees

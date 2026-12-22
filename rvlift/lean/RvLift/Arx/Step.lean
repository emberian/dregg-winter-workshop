import RvLift.Arx.Tier

/-!
# The one-instruction tier

A plan whose lifter refuses one stretch of a run would lose the whole run. The one-instruction
tier is a second tier over the same interface (`iface`): a region is one instruction, the one at
the abstract state's pc, lifted by the same lifter (`lift`) as a region of length `1` whose input
words are read off the decoded instruction (`stepSeg`): every register it reads that the abstract
state holds as a constant is a known constant (except a conditional branch's operands, which are
input words, so its condition is a register the plan pins), every other register it reads is an
input word, and a load at a constant address whose bytes the abstract state does not know as
constants but links reads the eight bytes at its address as an input word. A region carries the
direction a conditional branch takes. Its `sound` is the segment tier's, at the segment `stepSeg`
computes (`stepLiftTier`).

**Port accesses.** A load or store whose address is not a constant of the abstract state, or a
load at a constant address whose bytes it neither knows nor links (`portAccess`), goes through the
memory port: the region carries every store record of the abstract state into the port
(`Seg.carry`: their ranges, each written into its cell with its entry bytes, known constants or
the eight bytes at its address as an input word) and makes its access, so it has one port read
per record and one more (`Seg.nport`). The lifter's first attempt, before the flush, refuses the
access (the port is not ready), and its retry after `St.flush` makes it (`liftInstr`). For privileged
code, where pointers are not constants, this is the main path.

Everything about the instruction is read off its meaning (`RvLift.Isa.sem`): `covers i` is
`(sem i).liftable` (every operator of its terms one the lifter takes, `Op1.total` / `Op2.total`; a
branch on registers), and `operandsOk` asks that its jump and
branch targets be aligned constants of the abstract state (`Term.cval`), a load's address be a
constant whose bytes are known or linked or the load be a port access, and a store's address be
a constant whose bytes are not the instruction's or the store be a port access (`portOk`: the
instruction falls through and its bytes are non-writable, every store record lies in one cell of
writable bytes with its entry bytes known or linked (`carryOk`), and the access lies inside its
cell at the offset its immediate gives; whether the base register's value is aligned is left to the
port's key set). `liftSem_step` is the lifter's step on every such meaning from a start state
before or after the flush, one proof from the operators' laws (`Op1.sym_plain`, `Op2.sym_plain`,
constant folding in `Term.sym`) and the port's readiness (`portLoad_some`, `portStore_some`,
`flush_some`). `stepNext_some` says it at every abstract state: if the pc holds an instruction with
`covers = true`, the pc is aligned, no store of the abstract state covers the instruction, its bytes
are non-writable once the plan made a port access, the output written so far fits the public
output, and `operandsOk`, then `next` gives the next abstract state and the instance.

`covers` leaves out quotients and remainders (each needs a free input word, which this tier's
template does not have), and `ecall` and `ebreak` (the exit call ends the plan; `write` needs its
arguments as constants and its bytes checked against the public output). `operandsOk` leaves out a
jump through a register that holds an output word (the abstract pc is a constant), an access that
straddles two cells, and a port access while a store record of the abstract state cannot be
carried (it straddles two cells, its cell holds a non-writable byte, or its entry bytes are neither
known nor one linked eight-byte word: a store narrower than eight bytes of an output word).

`mixedTier` is `Tier.sumLib segTier stepTier`: a plan may use a one-instruction region wherever the
lifter refuses a segment. `mixed_received` is `tier_received` at it, with the node's memory argument
(`MemAccepted`) and the key `rvKey`.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx
open Dsig.Compiler.SlabKey (Rels Key)
open Dsig.Compiler.SlabPlan (AVal Outs Inst Iface Tier Tmpl libRel planKey)

set_option autoImplicit false

/-! ## Operations on values the lifter holds in a register or as a constant -/

/-- A constant or a program register: what an operand of a one-instruction region is. -/
def Sym.plain : Sym → Bool
  | .const _ | .reg _ _ => true
  | _ => false

theorem Sym.plain_cases {y : Sym} (h : y.plain = true) : (∃ c, y = .const c) ∨ ∃ i m, y = .reg i m := by
  cases y with
  | const c => exact .inl ⟨c, rfl⟩
  | reg i m => exact .inr ⟨i, m, rfl⟩
  | _ => simp [Sym.plain] at h

theorem Sym.plain_noOff {y : Sym} (h : y.plain = true) : y.isOff = false := by
  rcases Sym.plain_cases h with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;> rfl

/-- The lifter's operation gives a constant or a register. -/
def POk (o : Option (B × Sym)) : Prop := ∃ p, o = some p ∧ p.2.plain = true

theorem B.addc_plain (b : B) (i : Nat) (m c : Word) : (b.addc i m c).2.plain = true := by
  unfold B.addc; split
  · rfl
  · split <;> rfl

theorem B.orc_plain (b : B) (i : Nat) (m c : Word) : (b.orc i m c).2.plain = true := by
  unfold B.orc; split
  · rfl
  · split <;> rfl

theorem B.andc_plain (b : B) (i : Nat) (m c : Word) : (b.andc i m c).2.plain = true := by
  unfold B.andc; split
  · rfl
  · split <;> rfl

section ops
variable (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true)
include hx hy

theorem B.add_ok : POk (b.add x y) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, B.addc_plain ..⟩
  · exact ⟨_, rfl, B.addc_plain ..⟩
  · simp only [B.add]; split <;> exact ⟨_, rfl, rfl⟩

theorem B.op2_ok (mk : Nat → Nat → AOp) (nz : Word) : POk (b.op2 x y mk nz) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩ <;> exact ⟨_, rfl, rfl⟩

theorem B.sub_ok : POk (b.sub x y) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact B.op2_ok b rfl rfl _ _
  · exact ⟨_, rfl, B.addc_plain ..⟩
  · exact B.op2_ok b rfl rfl _ _

theorem B.xor_ok : POk (b.xor x y) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · simp only [B.xor]; split <;> exact ⟨_, rfl, rfl⟩
  · simp only [B.xor]; split <;> exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

theorem B.or_ok : POk (b.or x y) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, B.orc_plain ..⟩
  · exact ⟨_, rfl, B.orc_plain ..⟩
  · simp only [B.or]; split <;> exact ⟨_, rfl, rfl⟩

theorem B.and_ok : POk (b.and x y) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, B.andc_plain ..⟩
  · exact ⟨_, rfl, B.andc_plain ..⟩
  · simp only [B.and]; split <;> exact ⟨_, rfl, rfl⟩

theorem B.ltu_ok : POk (b.ltu x y) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  all_goals exact B.op2_ok b (by rfl) (by rfl) _ _

theorem B.mulPair_some : ∃ q, b.mulPair x y = some q := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩ <;> exact ⟨_, rfl⟩

theorem B.mul_ok : POk (b.mul x y) := by
  obtain ⟨q, hq⟩ := B.mulPair_some b hx hy
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩ <;>
    first | exact ⟨_, rfl, rfl⟩ | exact ⟨_, by simp only [B.mul, hq, Option.map_some], rfl⟩

theorem B.mulhu_ok : POk (b.mulhu x y) := by
  obtain ⟨q, hq⟩ := B.mulPair_some b hx hy
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;>
    rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩ <;>
    first | exact ⟨_, rfl, rfl⟩ | exact ⟨_, by simp only [B.mulhu, hq, Option.map_some], rfl⟩

end ops

section ops1
variable (b : B) {x : Sym} (hx : x.plain = true)
include hx

theorem B.shl_ok (k : Nat) : POk (b.shl k x) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · simp only [B.shl]; split <;> exact ⟨_, rfl, rfl⟩

theorem B.shr_ok (k : Nat) : POk (b.shr k x) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · simp only [B.shr]; split <;> exact ⟨_, rfl, rfl⟩

theorem B.sar_ok (k : Nat) : POk (b.sar k x) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · simp only [B.sar]; split <;> exact ⟨_, rfl, rfl⟩

theorem B.shlSar_ok (k j : Nat) : POk (b.shlSar k j x) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;> exact ⟨_, rfl, rfl⟩

theorem B.shlShr_ok (k : Nat) : POk (b.shlShr k x) := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;> exact ⟨_, rfl, rfl⟩

theorem B.ext_ok (op : LOp) : POk (b.ext op x) := by
  cases op with
  | ld => exact ⟨_, rfl, hx⟩
  | lw => exact B.shlSar_ok b hx 0 0
  | lh =>
    obtain ⟨p, hp, hp2⟩ := B.shl_ok b hx 48
    simp only [B.ext, hp, Option.bind_some]; exact B.sar_ok _ hp2 _
  | lb =>
    obtain ⟨p, hp, hp2⟩ := B.shl_ok b hx 56
    simp only [B.ext, hp, Option.bind_some]; exact B.sar_ok _ hp2 _
  | lwu => exact B.and_ok b hx rfl
  | lhu => exact B.and_ok b hx rfl
  | lbu => exact B.and_ok b hx rfl

end ops1

theorem POk.bind {o : Option (B × Sym)} {f : B × Sym → Option (B × Sym)} (h : POk o)
    (hf : ∀ p, p.2.plain = true → POk (f p)) : POk (o.bind f) := by
  obtain ⟨p, rfl, hp⟩ := h
  exact hf p hp

theorem B.slt_ok (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true) : POk (b.slt x y) :=
  POk.bind (B.xor_ok b hx rfl) fun p hp => POk.bind (B.xor_ok p.1 hy rfl) fun q hq => B.ltu_ok q.1 hp hq

theorem B.shC_ok (b : B) {x : Sym} (hx : x.plain = true) (op : SOp) (k : Nat) : POk (b.shC op k x) := by
  cases op
  · exact B.shl_ok b hx k
  · exact B.shr_ok b hx k
  · exact B.sar_ok b hx k

theorem B.sel_ok (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true) (s : Nat) : POk (b.sel s y x) :=
  POk.bind (B.xor_ok b hx hy) fun p hp => POk.bind (B.and_ok p.1 hp rfl) fun q hq => B.xor_ok q.1 hx hq

theorem B.barrel_ok (op : SOp) (j : Nat) (m : Word) : ∀ (ks : List Nat) (b : B) {x : Sym}, x.plain = true →
    POk (b.barrel op j m ks x)
  | [], b, x, hx => ⟨_, rfl, hx⟩
  | k :: ks, b, x, hx => by
    simp only [B.barrel]
    split
    · exact POk.bind (B.shC_ok _ hx op _) fun p hp => POk.bind (B.sel_ok p.1 hx hp _) fun q hq =>
        B.barrel_ok op j m ks q.1 hq
    · exact B.barrel_ok op j m ks b hx

theorem B.shR_ok (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true) (op : SOp) (ks : List Nat) :
    POk (b.shR op ks x y) := by
  rcases Sym.plain_cases hy with ⟨c, rfl⟩ | ⟨j, m, rfl⟩
  · exact B.shC_ok b hx op _
  · exact B.barrel_ok op j m ks b hx

theorem B.shRW_ok (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true) (op : SOp) :
    POk (b.shRW op x y) := by
  have hr : ∀ op, POk ((b.shl 32 x).bind fun p => (p.1.shR op [0, 1, 2, 3, 4] p.2 y).bind fun q => q.1.sar 32 q.2) :=
    fun op => POk.bind (B.shl_ok b hx 32) fun p hp => POk.bind (B.shR_ok p.1 hp hy op _) fun q hq => B.sar_ok q.1 hq 32
  cases op
  · exact POk.bind (B.shR_ok b hx hy _ _) fun p hp => B.shlSar_ok p.1 hp 0 0
  · exact hr .srli
  · exact hr .srai

theorem B.subNeg_ok (b : B) {t x y : Sym} (ht : t.plain = true) (hx : x.plain = true) (hy : y.plain = true) :
    POk (b.subNeg t x y) :=
  POk.bind (B.sar_ok b hx 63) fun s hs => POk.bind (B.and_ok s.1 hs hy) fun m hm => B.sub_ok m.1 ht hm

theorem B.mulhs_ok (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true) (both : Bool) :
    POk (b.mulhs both x y) :=
  POk.bind (B.mulhu_ok b hx hy) fun h hh => POk.bind (B.subNeg_ok h.1 hh hx hy) fun p hp => by
    cases both
    · exact ⟨p, rfl, hp⟩
    · exact B.subNeg_ok p.1 hp hy hx

theorem B.cond_ok (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true) {op : BOp} :
    POk (b.cond op x y) := by
  have hne : ∀ b : B, POk (b.ne x y) := fun b =>
    POk.bind (B.xor_ok b hx hy) fun p hp => B.ltu_ok p.1 rfl hp
  cases op
  · exact POk.bind (hne b) fun p hp => B.xor_ok p.1 hp rfl
  · exact hne b
  · exact B.slt_ok b hx hy
  · exact POk.bind (B.slt_ok b hx hy) fun p hp => B.xor_ok p.1 hp rfl
  · exact B.ltu_ok b hx hy
  · exact POk.bind (B.ltu_ok b hx hy) fun p hp => B.xor_ok p.1 hp rfl

theorem B.dirCond_ok (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true) {op : BOp}
    (d : Bool) : POk (b.dirCond op x y d) := by
  unfold B.dirCond
  refine POk.bind (B.cond_ok b hx hy) fun p hp => ?_
  cases d
  · exact B.xor_ok p.1 hp rfl
  · exact ⟨p, rfl, hp⟩


/-! ## Forcing every lazy sum -/

theorem B.force_some (b : B) (y : Sym) : ∃ p, b.force y = some p ∧ p.2.isOff = false := by
  cases y with
  | off r m c w =>
    have hp := B.addc_plain b r m c
    cases w
    · exact ⟨_, rfl, Sym.plain_noOff hp⟩
    · obtain ⟨q, hq, hq2⟩ := B.shlSar_ok _ hp 0 0
      exact ⟨q, hq, Sym.plain_noOff hq2⟩
  | const c => exact ⟨_, rfl, rfl⟩
  | reg i m => exact ⟨_, rfl, rfl⟩
  | init r => exact ⟨_, rfl, rfl⟩

/-- What `St.force` keeps, and that every slot holding `y` holds a symbol that is not a lazy sum. -/
theorem St.force_spec (σ : St) (y : Sym) : ∃ σ', σ.force y = some σ' ∧ σ'.pcs = σ.pcs ∧
    σ'.roms = σ.roms ∧ σ'.pend = σ.pend ∧ σ'.out.size = σ.out.size ∧ σ'.log.length = σ.log.length ∧
    (∀ r, ((σ.rd r).isOff = false ∨ σ.rd r = y) → (σ'.rd r).isOff = false) ∧
    (∀ j (h : j < σ.log.length) (h' : j < σ'.log.length),
      ((σ.log[j]).y.isOff = false ∨ (σ.log[j]).y = y) → (σ'.log[j]).y.isOff = false) := by
  unfold St.force
  split
  · rename_i hoff
    obtain ⟨p, hp, hp2⟩ := B.force_some σ.b y
    refine ⟨{ σ.subst y p.2 with b := p.1 }, by rw [hp]; rfl, rfl, rfl, rfl, by simp [St.subst],
      by simp [St.subst], ?_, ?_⟩
    · intro r hr
      show ((σ.subst y p.2).rd r).isOff = false
      rw [subst_rd hoff]
      split
      · exact hp2
      · rcases hr with hr | hr
        · exact hr
        · contradiction
    · intro j h h' hj
      simp only [St.subst, List.getElem_map]
      split
      · exact hp2
      · rcases hj with hj | hj
        · exact hj
        · contradiction
  · rename_i hoff
    refine ⟨σ, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro r hr
      rcases hr with hr | hr
      · exact hr
      · rw [hr]; simpa using hoff
    · intro j h h' hj
      rcases hj with hj | hj
      · exact hj
      · rw [hj]; simpa using hoff

theorem St.forceRegs_spec : ∀ (rs : List Reg) (σ : St), ∃ σ', σ.forceRegs rs = some σ' ∧
    σ'.pcs = σ.pcs ∧ σ'.roms = σ.roms ∧ σ'.pend = σ.pend ∧ σ'.out.size = σ.out.size ∧
    σ'.log.length = σ.log.length ∧
    (∀ r, ((σ.rd r).isOff = false ∨ r ∈ rs) → (σ'.rd r).isOff = false) ∧
    (∀ j (h : j < σ.log.length) (h' : j < σ'.log.length),
      (σ.log[j]).y.isOff = false → (σ'.log[j]).y.isOff = false)
  | [], σ => ⟨σ, rfl, rfl, rfl, rfl, rfl, rfl, fun r hr => by simpa using hr, fun _ _ _ h => h⟩
  | r :: rs, σ => by
    obtain ⟨σ1, h1, p1, r1, e1, o1, l1, g1, k1⟩ := St.force_spec σ (σ.rd r)
    obtain ⟨σ2, h2, p2, r2, e2, o2, l2, g2, k2⟩ := St.forceRegs_spec rs σ1
    refine ⟨σ2, by simp [St.forceRegs, h1, h2], p2.trans p1, r2.trans r1, e2.trans e1, o2.trans o1,
      l2.trans l1, fun r' hr' => ?_, fun j h h' hj => ?_⟩
    · rcases hr' with hr' | hr'
      · exact g2 r' (.inl (g1 r' (.inl hr')))
      · rcases List.mem_cons.1 hr' with rfl | hr'
        · exact g2 _ (.inl (g1 _ (.inr rfl)))
        · exact g2 r' (.inr hr')
    · exact k2 j (by omega) h' (k1 j h (by omega) (.inl hj))

theorem St.forceLog_spec : ∀ (n k : Nat) (σ : St), ∃ σ', σ.forceLog n k = some σ' ∧
    σ'.pcs = σ.pcs ∧ σ'.roms = σ.roms ∧ σ'.pend = σ.pend ∧ σ'.out.size = σ.out.size ∧
    σ'.log.length = σ.log.length ∧
    (∀ r, (σ.rd r).isOff = false → (σ'.rd r).isOff = false) ∧
    (∀ j (h : j < σ.log.length) (h' : j < σ'.log.length),
      ((σ.log[j]).y.isOff = false ∨ (k ≤ j ∧ j < k + n)) → (σ'.log[j]).y.isOff = false)
  | 0, k, σ => ⟨σ, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun j _ _ hj => by
      rcases hj with hj | hj
      · exact hj
      · omega⟩
  | n + 1, k, σ => by
    simp only [St.forceLog]
    split
    · rename_i e he
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 he
      obtain ⟨σ1, h1, p1, r1, e1, o1, l1, g1, k1⟩ := St.force_spec σ (σ.log[k]).y
      obtain ⟨σ2, h2, p2, r2, e2, o2, l2, g2, k2⟩ := St.forceLog_spec n (k + 1) σ1
      refine ⟨σ2, by rw [h1]; exact h2, p2.trans p1, r2.trans r1, e2.trans e1, o2.trans o1,
        l2.trans l1, fun r hr => g2 r (g1 r (.inl hr)), fun j h h' hj => ?_⟩
      apply k2 j (by omega) h'
      rcases hj with hj | ⟨hj1, hj2⟩
      · exact .inl (k1 j h (by omega) (.inl hj))
      · by_cases hjk : j = k
        · subst hjk; exact .inl (k1 _ h (by omega) (.inr rfl))
        · exact .inr ⟨by omega, by omega⟩
    · rename_i he
      refine ⟨σ, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun j h _ hj => ?_⟩
      rcases hj with hj | ⟨hj1, _⟩
      · exact hj
      · have := List.getElem?_eq_none_iff.1 he
        omega

/-- **`St.finish` succeeds on a region with no pending conditions and no output bytes**, keeping
its fetched pcs and read-only addresses. -/
theorem St.finish_some (σ : St) (hp : σ.pend = []) (ho : σ.out.size = 0) :
    ∃ σf, σ.finish = some σf ∧ σf.pcs = σ.pcs ∧ σf.roms = σ.roms ∧ σf.out.size = 0 := by
  obtain ⟨σ2, h2, p2, r2, -, o2, l2, g2, -⟩ := St.forceRegs_spec (List.finRange 32)
    { σ with b := (σ.b.chks (checksOf σ.pend)).1,
             conds := σ.conds ++ (σ.b.chks (checksOf σ.pend)).2.toArray }
  obtain ⟨σ3, h3, p3, r3, -, o3, l3, g3, k3⟩ := St.forceLog_spec σ2.log.length 0 σ2
  have hregs : ∀ r, (σ3.rd r).isOff = false := fun r => g3 r (g2 r (.inr (List.mem_finRange r)))
  have hlog : ∀ e ∈ σ3.log, e.y.isOff = false := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact k3 j (by omega) hj (.inr ⟨Nat.zero_le _, by omega⟩)
  have hout : σ3.out.size = 0 := by rw [o3, o2]; exact ho
  have hc : (((List.finRange 32).all fun r => !(σ3.rd r).isOff) && σ3.log.all (fun e => !e.y.isOff) &&
      σ3.out.all (fun e => !e.isOff)) = true := by
    rw [Array.eq_empty_of_size_eq_zero hout]
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    exact ⟨⟨fun r _ => hregs r, hlog⟩, by simp⟩
  have hcov : ((σ.pend.all fun e => (checksOf σ.pend).any (·.covers e)) &&
      (checksOf σ.pend).all (fun k => k.K != 0 && decide (k.r < σ.b.nin + σ.b.ops.size))) = true := by
    rw [hp]; rfl
  refine ⟨σ3, ?_, by rw [p3, p2], by rw [r3, r2], hout⟩
  unfold St.finish
  dsimp only
  simp only [hcov, ite_true, h2, Option.bind_some, h3, hc]

/-! ## Whether the stores went into the port, through the forcing and the region's end -/

theorem St.force_flushed {σ σ' : St} {y : Sym} (h : σ.force y = some σ') : σ'.flushed = σ.flushed := by
  unfold St.force at h
  split at h
  · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · obtain rfl := Option.some.inj h; rfl

theorem St.forceRegs_flushed : ∀ (rs : List Reg) {σ σ' : St}, σ.forceRegs rs = some σ' →
    σ'.flushed = σ.flushed
  | [], _, _, h => by obtain rfl := Option.some.inj h; rfl
  | r :: rs, σ, σ', h => by
    simp only [St.forceRegs] at h
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [St.forceRegs_flushed rs h2, St.force_flushed h1]

theorem St.forceLog_flushed : ∀ (n k : Nat) {σ σ' : St}, σ.forceLog n k = some σ' →
    σ'.flushed = σ.flushed
  | 0, _, _, _, h => by obtain rfl := Option.some.inj h; rfl
  | n + 1, k, σ, σ', h => by
    simp only [St.forceLog] at h
    split at h
    · obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      rw [St.forceLog_flushed n (k + 1) h2, St.force_flushed h1]
    · obtain rfl := Option.some.inj h; rfl

theorem St.finish_flushed {σ σf : St} (h : σ.finish = some σf) : σf.flushed = σ.flushed := by
  unfold St.finish at h
  dsimp only at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨σ2, h2, σ3, h3, h4⟩ := h
    split at h4
    · obtain rfl := Option.some.inj h4
      rw [St.forceLog_flushed _ _ h3, St.forceRegs_flushed _ h2]
    · cases h4
  · cases h

/-! ## The lifter's state after one instruction -/

@[simp] theorem St.wr_eq (σ : St) (len : Word) (rd : Reg) (b : B) (y : Sym) : σ.wr len rd b y = σ.wrTo rd b y (σ.pc + len) := rfl

theorem St.forceRegs_id : ∀ (rs : List Reg) (σ : St), (∀ r ∈ rs, (σ.rd r).isOff = false) →
    σ.forceRegs rs = some σ
  | [], _, _ => rfl
  | r :: rs, σ, h => by
    have h1 : σ.force (σ.rd r) = some σ := by
      unfold St.force; simp [h r (List.mem_cons_self ..)]
    simp only [St.forceRegs, h1, Option.bind_some]
    exact St.forceRegs_id rs σ fun r' hr' => h r' (List.mem_cons_of_mem _ hr')

/-- A lazy step from a state with no lazy sum: an addition of a constant, which writes one register
and keeps everything else. -/
theorem St.lazy_frame {cfg : Cfg} {σ σ' : St} {len : Word} {i : Instr} {dirs dirs' : List Bool}
    (hno : ∀ r, (σ.rd r).isOff = false) (h : σ.lazy cfg len i dirs = some (σ', dirs')) :
    (∀ op rs1 rs2 imm, i ≠ .branch op rs1 rs2 imm) ∧ dirs' = dirs ∧ σ'.pend = σ.pend ∧ σ'.out = σ.out ∧
      σ'.pcs = σ.pcs ∧ σ'.roms = σ.roms ∧ σ'.log = σ.log ∧ σ'.flushed = σ.flushed := by
  unfold St.lazy at h
  split at h
  · split at h <;> first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp)
      | cases h
  · rename_i rs1 _
    split at h
    · rename_i heq; have := hno rs1; rw [heq] at this; cases this
    · cases h
  · split at h <;> first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp)
      | cases h
  · split at h <;> first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp)
      | cases h
  · rename_i rs1 _ _
    split at h
    · split at h
      · split at h
        · rename_i heq; have := hno rs1; rw [heq] at this; cases this
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Which meanings the lifter takes, and constants -/

/-- The operators the lifter takes on every pair of constants and registers. -/
def _root_.RvLift.Isa.Op1.total : Op1 → Bool
  | _ => true

def _root_.RvLift.Isa.Op2.total : Op2 → Bool
  | .r _ | .rw _ => true
  | .m op => op == .mul || op == .mulhu || op == .mulh || op == .mulhsu
  | .mw op => op == .mulw

/-- A term of taken operators, without loads. -/
def _root_.RvLift.Isa.Term.total : Term → Bool
  | .reg _ | .pc | .imm _ => true
  | .un f a => f.total && a.total
  | .bin f a b => f.total && a.total && b.total
  | .load .. => false

/-- **A meaning the one-instruction tier lifts**: its written value a term of taken operators or a
load at one, its store's address and value such terms, and it falls through, jumps to such a
term, or branches on two registers to such a term. -/
def _root_.RvLift.Isa.Sem.liftable (m : Sem) : Bool :=
  (match m.write with
    | some (_, .load _ a) => a.total
    | some (_, t) => t.total
    | none => true) &&
  (match m.store with
    | some (_, a, v) => a.total && v.total
    | none => true) &&
  (match m.next with
    | .fall => true
    | .jump t => t.total
    | .branch _ (.reg _) (.reg _) t => t.total
    | _ => false)

/-- The instructions the one-instruction tier lifts: those whose meaning it takes. -/
def covers (i : Instr) : Bool := (sem i).liftable

/-- A term's value when every register it reads is a constant of `κ`, by the semantics' own
operators; `none` when one is not, or the term loads. -/
def _root_.RvLift.Isa.Term.cval (κ : Reg → Option Word) (pc : Word) : Term → Option Word
  | .reg r => κ r
  | .pc => some pc
  | .imm c => some c
  | .un f a => (a.cval κ pc).map f.eval
  | .bin f a b => (a.cval κ pc).bind fun x => (b.cval κ pc).map fun y => f.eval x y
  | .load .. => none

/-- The registers the abstract state holds as constants. -/
def AState.konst (A : AState) (r : Reg) : Option Word :=
  match A.reg r with
  | .const c => some c
  | .out .. => none

/-! ## The region of one instruction -/

/-- The registers an instruction reads, without `x0`, each once. -/
def readRegs (i : Instr) : List Reg := ((instrReads i).filter (· ≠ 0)).eraseDups

/-- The instruction's meaning branches. -/
def isBranch (i : Instr) : Bool :=
  match (sem i).next with
  | .branch .. => true
  | _ => false

/-- `x0` is the only register the start of a branch's region holds as a constant. -/
def zeroK (r : Reg) : Option Word := if r = 0 then some 0 else none

/-- The direction list of the one-instruction region: the region's direction for a conditional
branch, except that a branch whose operands are constants goes the one way its condition does. -/
def stepDir (A : AState) (i : Instr) (d : Bool) : List Bool :=
  match (sem i).next with
  | .branch op a b _ =>
    [match a.cval zeroK A.pc, b.cval zeroK A.pc with
      | some x, some y => op.cond x y
      | _, _ => d]
  | _ => []

/-- The registers the instruction reads that the abstract state holds as constants, with their
values; none for a conditional branch, whose operands are input words. -/
def stepKnown (A : AState) (i : Instr) : List (Reg × Word) :=
  if isBranch i then []
  else (readRegs i).filterMap fun r => (A.konst r).map (r, ·)

/-- A load's width and address when its address is a constant of the abstract state. -/
def loadAddr (A : AState) (i : Instr) : Option (LOp × Word) :=
  match (sem i).write with
  | some (_, .load op a) => (a.cval A.konst A.pc).map (op, ·)
  | _ => none

/-- The `n` bytes from `a` are constants the abstract state knows. -/
def bytesKnown (e : Elf) (A : AState) (a : Word) (n : Nat) : Bool :=
  (List.range n).all fun j => (A.byteC e (a + BitVec.ofNat 64 j)).isSome

/-- The address of an input word that holds the `n` bytes at `x`: `x` itself when the eight bytes there
are linked (`AState.srcOf`), else that of a store record whose eight bytes are and hold them. -/
def AState.inputAt (e : Elf) (A : AState) (x : Word) (n : Nat) : Option Word :=
  if (A.srcOf e (.mem x)).isSome then some x
  else A.log.findSome? fun r =>
    if (x - r.a).toNat + n ≤ 8 ∧ (A.srcOf e (.mem r.a)).isSome = true then some r.a else none

theorem AState.inputAt_spec {e : Elf} {A : AState} {x m : Word} {n : Nat} (hn : n ≤ 8)
    (h : A.inputAt e x n = some m) : (A.srcOf e (.mem m)).isSome = true ∧ (x - m).toNat + n ≤ 8 := by
  unfold AState.inputAt at h
  split at h
  · rename_i hs; simp only [Option.some.injEq] at h; subst h; exact ⟨hs, by simpa using hn⟩
  · obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
    split at hr
    · rename_i hc; simp only [Option.some.injEq] at hr; subst hr; exact ⟨hc.2, hc.1⟩
    · cases hr

/-- No input word holds the bytes: no record's linked eight bytes do. -/
theorem AState.inputAt_none {e : Elf} {A : AState} {x : Word} {n : Nat} (h : (A.inputAt e x n).isSome = false)
    {r : Rec AVal} (hr : r ∈ A.log) (hs : (A.srcOf e (.mem r.a)).isSome = true) : ¬ (x - r.a).toNat + n ≤ 8 := by
  intro hc
  unfold AState.inputAt at h
  split at h
  · cases h
  · rw [List.isSome_findSome?, List.any_eq_false] at h
    exact h r hr (by rw [ite_eq_left ⟨hc, hs⟩]; rfl)

/-- The address term of a load or store as the semantics writes it, `rs1 + imm` (`Term.addr`): the
base register and the constant. -/
def _root_.RvLift.Isa.Term.addrBase : Term → Option (Reg × Word)
  | .un (.i .addi imm) (.reg r) => some (r, imm.signExtend 64)
  | _ => none

/-- The four bytes from `p` lie in non-writable segments, which no port write reaches. -/
def codeRo (e : Elf) (p : Word) : Bool :=
  (List.range 4).all fun j => (e.romByte (p + BitVec.ofNat 64 j)).isSome

/-- A store record of the abstract state that a region's first port access can write into the
port: it lies inside one cell, its cell holds no byte of a non-writable segment, and its bytes at
the region's entry are constants the abstract state knows or an input word it links. -/
def carryOk (e : Elf) (A : AState) (r : Rec AVal) : Bool :=
  decide ((r.a &&& 7).toNat + r.w.bytes ≤ 8) &&
    ((List.range 8).all fun j => (e.romByte ((r.a &&& ~~~7) + BitVec.ofNat 64 j)).isNone) &&
    (bytesKnown e A r.a r.w.bytes || (A.srcOf e (.mem r.a)).isSome)

/-- The instruction's load goes through the port: its address is not a constant of the abstract
state, or its bytes are neither constants the abstract state knows nor in an input word it links. -/
def loadPort (e : Elf) (A : AState) (i : Instr) : Bool :=
  match (sem i).write with
  | some (_, .load op a) => match a.cval A.konst A.pc with
    | some x => !(bytesKnown e A x op.width.bytes || (A.inputAt e x op.width.bytes).isSome)
    | none => true
  | _ => false

/-- The instruction's store goes through the port: its address is not a constant of the abstract
state. -/
def storePort (A : AState) (i : Instr) : Bool :=
  match (sem i).store with
  | some (_, a, _) => (a.cval A.konst A.pc).isNone
  | none => false

/-- The instruction makes a port access. -/
def portAccess (e : Elf) (A : AState) (i : Instr) : Bool := loadPort e A i || storePort A i

/-- The region's input words: each register it reads that is not a known constant; for a load at
a constant address whose bytes are not all constants the abstract state knows but which lie in a word it
links (`AState.inputAt`), that word; and when the instruction makes a port access, the eight bytes at
each store record whose bytes the abstract state does not know (what the flush writes into the
port for it). -/
def stepSrcs (e : Elf) (A : AState) (i : Instr) : List Src :=
  ((readRegs i).filter fun r => !(stepKnown A i).any (·.1 == r)).map Src.reg ++
    (match loadAddr A i with
      | some (op, a) => if bytesKnown e A a op.width.bytes then [] else (A.inputAt e a op.width.bytes).toList.map .mem
      | none => []) ++
    if portAccess e A i then (A.log.filter fun r => !bytesKnown e A r.a r.w.bytes).map (Src.mem ·.a) else []

/-- The segment of the one instruction `i` at the abstract state's pc. When it makes a port access,
the region carries the abstract state's store records into the port (`carry`, one port read each)
and makes its access (one more). -/
def stepSeg (e : Elf) (A : AState) (i : Instr) (d : Bool) : Seg :=
  { pc := A.pc, n := 1, dirs := stepDir A i d, reps := 1, srcs := stepSrcs e A i,
    known := stepKnown A i, drop := [],
    nport := if portAccess e A i then A.log.length + 1 else 0,
    carry := if portAccess e A i then A.log.map fun r => (r.a, r.w) else [] }

/-- **The one-instruction tier's `next`**: the instruction at the abstract state's pc, as the
segment `stepSeg` (lifted once, one instance). `none` when no instruction decodes there or the
lifter refuses it. -/
def stepNext (e : Elf) (pub : List (BitVec 8)) (A : AState) (k : Nat) (d : Bool) :
    Option (AState × List (Inst (Prog 64 × Nat))) :=
  match decode (e.codeWord A.pc) with
  | some i => segNext e pub A k (stepSeg e A i d)
  | none => none

/-- A port access of `n` bytes at the address term `a` that a one-instruction region can make:
the instruction falls through, its bytes lie in non-writable segments, every store record of the
abstract state can be carried into the port (`carryOk`), and the address is `rs1 + imm` with the
access inside the cell at byte `imm mod 8`. Whether the cell's key is aligned (the base register's
value) is left to the port's key set. -/
def portOk (e : Elf) (A : AState) (m : Sem) (a : Term) (n : Nat) : Bool :=
  m.next == .fall && codeRo e A.pc && A.log.all (carryOk e A) &&
    match a.addrBase with
    | some (_, c) => decide ((c &&& 7).toNat + n ≤ 8)
    | none => false

/-- The instruction's operands are ones the abstract state names: a jump's target is a constant
and aligned; a load's address is a constant whose bytes are constants or the value of one
eight-byte store, or the load is a port access (`portOk`); a store's address is a constant whose
bytes are not the instruction's, or the store, writing no register, is a port access. -/
def operandsOk (e : Elf) (A : AState) (i : Instr) : Bool :=
  (match (sem i).next with
    | .jump t | .branch _ _ _ t => (t.cval A.konst A.pc).any aligned4
    | _ => true) &&
  (match (sem i).write with
    | some (_, .load op a) => match a.cval A.konst A.pc with
      | some x => bytesKnown e A x op.width.bytes || (A.inputAt e x op.width.bytes).isSome ||
          portOk e A (sem i) a op.width.bytes
      | none => portOk e A (sem i) a op.width.bytes
    | _ => true) &&
  (match (sem i).store with
    | some (w, a, _) => match a.cval A.konst A.pc with
      | some x => !(⟨x, w, ()⟩ : Rec Unit).overlaps A.pc 4
      | none => (sem i).write.isNone && portOk e A (sem i) a w.bytes
    | none => true)

/-! ## The start state of a one-instruction region -/

theorem start_rd (cfg : Cfg) (pc : Word) (r : Reg) : (St.start cfg pc).rd r =
    if r = 0 then .const 0 else match cfg.knownOf r with
      | some c => .const c
      | none => if Src.reg r ∈ cfg.srcs then .reg (cfg.srcs.idxOf (.reg r)) ones else .init r := by
  unfold St.rd St.start
  by_cases h : r = 0
  · simp [h]
  · simp only [h, ite_false]
    cases cfg.knownOf r <;> rfl

theorem knownOf_const {cfg : Cfg} {A : AState} (hk : ∀ p ∈ cfg.known, A.reg p.1 = .const p.2) {r : Reg}
    {c : Word} (h : cfg.knownOf r = some c) : A.reg r = .const c := by
  unfold Cfg.knownOf at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hp
  simp only [decide_eq_true_eq] at this
  rw [← this]
  exact hk p (List.mem_of_find?_eq_some hp)

theorem knownOf_of_mem {cfg : Cfg} {r : Reg} {c : Word} (h : (r, c) ∈ cfg.known) :
    ∃ c', cfg.knownOf r = some c' := by
  unfold Cfg.knownOf
  cases hf : cfg.known.find? (·.1 = r) with
  | some p => exact ⟨p.2, rfl⟩
  | none =>
    have := List.find?_eq_none.1 hf _ h
    simp at this

theorem knownOf_none {cfg : Cfg} {r : Reg} (h : cfg.knownOf r = none) : ∀ p ∈ cfg.known, p.1 ≠ r := by
  intro p hp hpr
  obtain ⟨c', hc'⟩ := knownOf_of_mem (cfg := cfg) (r := r) (c := p.2) (by rw [← hpr]; exact hp)
  rw [h] at hc'
  cases hc'

theorem stepKnown_const (A : AState) (i : Instr) : ∀ p ∈ stepKnown A i, A.reg p.1 = .const p.2 := by
  intro p hp
  unfold stepKnown at hp
  split at hp
  · cases hp
  · obtain ⟨r, -, hr⟩ := List.mem_filterMap.1 hp
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hr
    unfold AState.konst at hc
    split at hc
    · rename_i c' hc'; simp only [Option.some.injEq] at hc; rw [hc', hc]
    · cases hc

theorem mem_readRegs {i : Instr} {r : Reg} (hr : r ∈ instrReads i) (h0 : r ≠ 0) : r ∈ readRegs i := by
  unfold readRegs
  rw [List.mem_eraseDups]
  exact List.mem_filter.2 ⟨hr, by simpa using h0⟩

section start
variable {e : Elf} {A : AState} {i : Instr} {d : Bool}

/-- The configuration of the one-instruction segment. -/
abbrev stepCfg (e : Elf) (A : AState) (i : Instr) (d : Bool) : Cfg := segCfg e A (stepSeg e A i d)

theorem stepCfg_known : (stepCfg e A i d).known = stepKnown A i := rfl
theorem stepCfg_srcs : (stepCfg e A i d).srcs = stepSrcs e A i := rfl

theorem stepCfg_rom (x : Word) : (stepCfg e A i d).rom x = A.byteC e x := by
  rw [byteC_map]
  rfl

/-- Every register the instruction reads is a constant or an input word at the region's start. -/
theorem start_plain {r : Reg} (hr : r ∈ instrReads i) (pc : Word) :
    ((St.start (stepCfg e A i d) pc).rd r).plain = true := by
  rw [start_rd]
  split
  · rfl
  · rename_i h0
    split
    · rfl
    · rename_i hn
      have hsrc : Src.reg r ∈ (stepCfg e A i d).srcs := by
        rw [stepCfg_srcs, stepSrcs]
        refine List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨mem_readRegs hr h0, ?_⟩, rfl⟩))
        have := knownOf_none hn
        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        intro p hp
        exact this p hp
      simp [hsrc, Sym.plain]

/-- A register the abstract state holds as the constant `c` is the constant `c` at the start of a
region that is not a conditional branch. -/
theorem start_const (hb : isBranch i = false) {r : Reg} (hr : r ∈ instrReads i) {c : Word}
    (hc : A.reg r = .const c) (pc : Word) : (St.start (stepCfg e A i d) pc).rd r = .const c := by
  rw [start_rd]
  split
  · rename_i h0
    subst h0
    simp only [AState.reg, ite_true, AVal.const.injEq] at hc
    rw [hc]
  · rename_i h0
    have hmem : (r, c) ∈ (stepCfg e A i d).known := by
      rw [stepCfg_known, stepKnown, hb]
      exact List.mem_filterMap.2 ⟨r, mem_readRegs hr h0, by simp [AState.konst, hc]⟩
    obtain ⟨c', hc'⟩ := knownOf_of_mem hmem
    have := knownOf_const (stepKnown_const A i) hc'
    rw [hc] at this
    cases this
    simp [hc']

/-- A conditional branch's operand that is not `x0` is an input word at the region's start. -/
theorem start_branch (hb : isBranch i = true) {r : Reg} (hr : r ∈ instrReads i) (h0 : r ≠ 0) (pc : Word) :
    ∃ j, (St.start (stepCfg e A i d) pc).rd r = .reg j ones := by
  have hkn : (stepCfg e A i d).knownOf r = none := by
    simp [Cfg.knownOf, stepCfg_known, stepKnown, hb]
  have hsrc : Src.reg r ∈ (stepCfg e A i d).srcs := by
    rw [stepCfg_srcs, stepSrcs]
    refine List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨mem_readRegs hr h0, ?_⟩, rfl⟩))
    simp [stepKnown, hb]
  exact ⟨(stepCfg e A i d).srcs.idxOf (.reg r), by rw [start_rd]; simp [h0, hkn, hsrc]⟩

/-- A register the instruction reads that the abstract state does not hold as a constant is an
input word at the region's start. -/
theorem start_reg {r : Reg} (hr : r ∈ instrReads i) (hk : A.konst r = none) (pc : Word) :
    ∃ j, (St.start (stepCfg e A i d) pc).rd r = .reg j ones := by
  have h0 : r ≠ 0 := by rintro rfl; simp [AState.konst, AState.reg] at hk
  have hkn : (stepCfg e A i d).knownOf r = none := by
    unfold Cfg.knownOf
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro p hp hpr
    simp only [decide_eq_true_eq] at hpr
    have := stepKnown_const A i p hp
    rw [hpr] at this
    simp [AState.konst, this] at hk
  have hsrc : Src.reg r ∈ (stepCfg e A i d).srcs := by
    rw [stepCfg_srcs, stepSrcs]
    refine List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨mem_readRegs hr h0, ?_⟩, rfl⟩))
    have := knownOf_none hkn
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    intro p hp
    exact this p hp
  exact ⟨(stepCfg e A i d).srcs.idxOf (.reg r), by rw [start_rd]; simp [h0, hkn, hsrc]⟩

theorem start_noOff (cfg : Cfg) (pc : Word) (r : Reg) : ((St.start cfg pc).rd r).isOff = false := by
  rw [start_rd]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

end start

/-- A register written by one operation is a program register. -/
def RegRes (o : Option (B × Sym)) : Prop := ∃ b j m, o = some (b, .reg j m)

theorem B.xor_reg (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true)
    (h : (∃ j m, x = .reg j m) ∨ ∃ j m, y = .reg j m) : RegRes (b.xor x y) := by
  rcases h with ⟨i, m, rfl⟩ | ⟨j, n, rfl⟩
  · rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩
    · simp only [B.xor]; split <;> exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  · rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩
    · simp only [B.xor]; split <;> exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩

theorem B.ltu_reg (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true)
    (h : (∃ j m, x = .reg j m) ∨ ∃ j m, y = .reg j m) : RegRes (b.ltu x y) := by
  rcases h with ⟨i, m, rfl⟩ | ⟨j, n, rfl⟩
  · rcases Sym.plain_cases hy with ⟨d, rfl⟩ | ⟨j, n, rfl⟩ <;> exact ⟨_, _, _, rfl⟩
  · rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;> exact ⟨_, _, _, rfl⟩

theorem RegRes.not1 {o : Option (B × Sym)} (h : RegRes o) : RegRes (o.bind fun p => p.1.not1 p.2) := by
  obtain ⟨b, j, m, rfl⟩ := h
  simp only [Option.bind_some, B.not1, B.xor]
  exact ⟨_, _, _, rfl⟩

theorem B.ne_reg (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true)
    (h : (∃ j m, x = .reg j m) ∨ ∃ j m, y = .reg j m) : RegRes (b.ne x y) := by
  obtain ⟨b1, j, m, h1⟩ := B.xor_reg b hx hy h
  unfold B.ne
  rw [h1]
  exact B.ltu_reg b1 (x := .const 0) rfl rfl (.inr ⟨j, m, rfl⟩)

theorem B.slt_reg (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true)
    (h : (∃ j m, x = .reg j m) ∨ ∃ j m, y = .reg j m) : RegRes (b.slt x y) := by
  unfold B.slt
  rcases h with h | h
  · obtain ⟨b1, j, m, h1⟩ := B.xor_reg b hx (y := .const (BitVec.intMin 64)) rfl (.inl h)
    obtain ⟨⟨b2, z⟩, h2, hz⟩ := B.xor_ok b1 hy (y := .const (BitVec.intMin 64)) rfl
    rw [h1, Option.bind_some, h2, Option.bind_some]
    exact B.ltu_reg b2 rfl hz (.inl ⟨j, m, rfl⟩)
  · obtain ⟨⟨b1, z⟩, h1, hz⟩ := B.xor_ok b hx (y := .const (BitVec.intMin 64)) rfl
    obtain ⟨b2, j, m, h2⟩ := B.xor_reg b1 hy (y := .const (BitVec.intMin 64)) rfl (.inl h)
    rw [h1, Option.bind_some, h2, Option.bind_some]
    exact B.ltu_reg b2 hz rfl (.inr ⟨j, m, rfl⟩)

theorem B.dirCond_reg (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true)
    (h : (∃ j m, x = .reg j m) ∨ ∃ j m, y = .reg j m) {op : BOp}
    (d : Bool) : RegRes (b.dirCond op x y d) := by
  have hc : RegRes (b.cond op x y) := by
    cases op
    · obtain ⟨b1, j, m, h1⟩ := B.ne_reg b hx hy h
      simp only [B.cond]
      rw [h1]
      exact RegRes.not1 ⟨b1, j, m, rfl⟩
    · exact B.ne_reg b hx hy h
    · exact B.slt_reg b hx hy h
    · obtain ⟨b1, j, m, h1⟩ := B.slt_reg b hx hy h
      simp only [B.cond]
      rw [h1]
      exact RegRes.not1 ⟨b1, j, m, rfl⟩
    · exact B.ltu_reg b hx hy h
    · obtain ⟨b1, j, m, h1⟩ := B.ltu_reg b hx hy h
      simp only [B.cond]
      rw [h1]
      exact RegRes.not1 ⟨b1, j, m, rfl⟩
  unfold B.dirCond
  obtain ⟨b1, j, m, h1⟩ := hc
  rw [h1]
  cases d
  · exact RegRes.not1 ⟨b1, j, m, rfl⟩
  · exact ⟨b1, j, m, rfl⟩


/-! ## The lifter's step is defined on a taken meaning -/

/-- A taken operator on constants and registers gives a constant or a register. -/
theorem Op1.sym_plain {f : Op1} (hf : f.total = true) (b : B) {x : Sym} (hx : x.plain = true) :
    POk (f.sym b x) := by
  cases f with
  | i op imm =>
    cases op <;> simp only [Op1.sym]
    · exact B.add_ok b hx rfl
    · exact B.slt_ok b hx rfl
    · exact B.ltu_ok b hx rfl
    · exact B.xor_ok b hx rfl
    · exact B.or_ok b hx rfl
    · exact B.and_ok b hx rfl
  | s op sh =>
    cases op <;> simp only [Op1.sym]
    · exact B.shl_ok b hx _
    · exact B.shr_ok b hx _
    · exact B.sar_ok b hx _
  | sw op sh =>
    cases op <;> simp only [Op1.sym]
    · exact B.shlSar_ok b hx _ _
    · split
      · exact B.shlSar_ok b hx _ _
      · exact B.shlShr_ok b hx _
    · exact B.shlSar_ok b hx _ _
  | addiw imm =>
    simp only [Op1.sym]
    exact POk.bind (B.add_ok b hx rfl) fun p hp => B.shlSar_ok _ hp 0 0

theorem Op2.sym_plain {f : Op2} (hf : f.total = true) (b : B) {x y : Sym} (hx : x.plain = true)
    (hy : y.plain = true) : POk (f.sym b x y) := by
  cases f with
  | r op =>
    cases op <;> simp only [Op2.sym]
    · exact B.add_ok b hx hy
    · exact B.sub_ok b hx hy
    · exact B.shR_ok b hx hy _ _
    · exact B.slt_ok b hx hy
    · exact B.ltu_ok b hx hy
    · exact B.xor_ok b hx hy
    · exact B.shR_ok b hx hy _ _
    · exact B.shR_ok b hx hy _ _
    · exact B.or_ok b hx hy
    · exact B.and_ok b hx hy
  | rw op =>
    cases op <;> simp only [Op2.sym]
    · exact POk.bind (B.add_ok b hx hy) fun p hp => B.shlSar_ok _ hp 0 0
    · exact POk.bind (B.sub_ok b hx hy) fun p hp => B.shlSar_ok _ hp 0 0
    · exact B.shRW_ok b hx hy _
    · exact B.shRW_ok b hx hy _
    · exact B.shRW_ok b hx hy _
  | m op =>
    cases op <;> simp [Op2.total] at hf <;> simp only [Op2.sym]
    · exact B.mul_ok b hx hy
    · exact B.mulhs_ok b hx hy _
    · exact B.mulhs_ok b hx hy _
    · exact B.mulhu_ok b hx hy
  | mw op =>
    cases op <;> simp [Op2.total] at hf
    simp only [Op2.sym]
    exact POk.bind (B.mul_ok b hx hy) fun p hp => B.shlSar_ok _ hp 0 0

/-- A term of taken operators over constant and register operands gives a constant or a register,
and changes only the ops. -/
theorem Term.sym_plain (cfg : Cfg) : ∀ (t : Term) (σ : St), t.total = true →
    (∀ r ∈ t.regs, (σ.rd r).plain = true) →
    ∃ b' y, t.sym cfg σ = some ({ σ with b := b' }, y) ∧ y.plain = true
  | .reg r, σ, _, hr => ⟨σ.b, σ.rd r, rfl, hr r (by simp [Term.regs])⟩
  | .pc, σ, _, _ => ⟨σ.b, _, rfl, rfl⟩
  | .imm c, σ, _, _ => ⟨σ.b, _, rfl, rfl⟩
  | .un f a, σ, ht, hr => by
    simp only [Term.total, Bool.and_eq_true] at ht
    obtain ⟨b1, x, h1, hx⟩ := Term.sym_plain cfg a σ ht.2 hr
    rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩
    · exact ⟨b1, .const (f.eval c), by simp only [Term.sym, h1, Option.bind_some], rfl⟩
    · obtain ⟨q, hq, hq2⟩ := Op1.sym_plain ht.1 b1 (x := .reg i m) rfl
      exact ⟨q.1, q.2, by simp only [Term.sym, h1, Option.bind_some, hq, Option.map_some], hq2⟩
  | .bin f a c, σ, ht, hr => by
    simp only [Term.total, Bool.and_eq_true] at ht
    obtain ⟨b1, x, h1, hx⟩ := Term.sym_plain cfg a σ ht.1.2 fun r h => hr r (List.mem_append_left _ h)
    obtain ⟨b2, z, h2, hz⟩ := Term.sym_plain cfg c { σ with b := b1 } ht.2
      fun r h => hr r (List.mem_append_right _ h)
    obtain ⟨q, hq, hq2⟩ := Op2.sym_plain ht.1.1 b2 hx hz
    rcases Sym.plain_cases hx with ⟨c1, rfl⟩ | ⟨i, m, rfl⟩ <;>
      rcases Sym.plain_cases hz with ⟨c2, rfl⟩ | ⟨j, n, rfl⟩
    · exact ⟨b2, .const (f.eval c1 c2), by simp only [Term.sym, h1, Option.bind_some, h2], rfl⟩
    all_goals exact ⟨q.1, q.2, by simp only [Term.sym, h1, Option.bind_some, h2, hq, Option.map_some], hq2⟩
  | .load .., _, ht, _ => by simp [Term.total] at ht

/-- A term whose registers are constants folds to its constant value (`Term.cval`), changing
nothing. -/
theorem Term.sym_cval (cfg : Cfg) (κ : Reg → Option Word) : ∀ (t : Term) (σ : St) (v : Word),
    t.cval κ σ.pc = some v → (∀ r ∈ t.regs, ∀ c, κ r = some c → σ.rd r = .const c) →
    t.sym cfg σ = some (σ, .const v)
  | .reg r, σ, v, hv, hk => by
    simp only [Term.cval] at hv
    simp only [Term.sym, hk r (by simp [Term.regs]) v hv]
  | .pc, σ, v, hv, _ => by
    simp only [Term.cval, Option.some.injEq] at hv
    subst hv; rfl
  | .imm c, σ, v, hv, _ => by
    simp only [Term.cval, Option.some.injEq] at hv
    subst hv; rfl
  | .un f a, σ, v, hv, hk => by
    simp only [Term.cval] at hv
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hv
    simp only [Term.sym, Term.sym_cval cfg κ a σ x hx hk, Option.bind_some]
  | .bin f a c, σ, v, hv, hk => by
    simp only [Term.cval] at hv
    obtain ⟨x, hx, hv2⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hv2
    have h1 := Term.sym_cval cfg κ a σ x hx fun r h => hk r (List.mem_append_left _ h)
    have h2 := Term.sym_cval cfg κ c σ y hy fun r h => hk r (List.mem_append_right _ h)
    simp only [Term.sym, h1, Option.bind_some, h2]
  | .load .., _, _, hv, _ => by simp [Term.cval] at hv

/-- A taken branch condition on two constants is the semantics' condition, writing no op. -/
theorem B.cond_const (b : B) {op : BOp} (x y : Word) : b.cond op (.const x) (.const y) = some (b, .const (bit (op.cond x y))) := by
  have h0 : ∀ z : Word, bit ((0 : Word).ult z) = bit (z != 0) := fun z => by rw [zero_ult]
  have h1 : ∀ c : Bool, bit c ^^^ (1 : Word) = bit (!c) := bit_xor_one
  cases op <;>
    simp only [B.cond, B.ne, B.slt, ← slt_eq_flip, B.not1, B.xor, B.ltu, BOp.cond, bind, Option.bind, h0, xor_ne_zero, h1]
  · simp [bne]

/-- A branch on two constants along its condition's way has the condition register `1`. -/
theorem B.dirCond_const (b : B) {op : BOp} (x y : Word) : b.dirCond op (.const x) (.const y) (op.cond x y) = some (b, .const 1) := by
  unfold B.dirCond
  rw [B.cond_const b]
  cases op.cond x y <;> simp [B.not1, B.xor, bit]

/-! ## Port accesses and the flush, from a region's start -/

/-- The `n` bytes from `v` are read-only bytes `cfg` knows. -/
def romAll (cfg : Cfg) (v : Word) (n : Nat) : Bool :=
  (List.range n).all fun j => (cfg.rom (v + BitVec.ofNat 64 j)).isSome

/-- A port access of `n` bytes whose address has the constant part `c` can be made from `σ`: the
stores went into the port, a port read is left for it, and it lies inside its cell. -/
structure PortReady (cfg : Cfg) (σ : St) (c : Word) (n : Nat) : Prop where
  flushed : σ.flushed = true
  room : σ.acc.size < cfg.nport
  cell : (c &&& 7).toNat + n ≤ 8

/-- The lifter's state before the one instruction's meaning: nothing pending or written, no store
record, the instruction's pc fetched, read-only addresses the configuration knows, and no lazy
sum. -/
structure Start (cfg : Cfg) (pc : Word) (σ : St) : Prop where
  atPc : σ.pc = pc
  pend : σ.pend = []
  out : σ.out = #[]
  pcs : σ.pcs = #[pc]
  roms : ∀ x ∈ σ.roms.toList, (cfg.rom x).isSome
  log : σ.log = []
  noOff : ∀ r, (σ.rd r).isOff = false

/-- The lifter's state during the one instruction's terms: the start state with ops and port
accesses appended and read-only addresses the configuration knows added. -/
structure Mid (cfg : Cfg) (σ0 σ : St) : Prop where
  regs : σ.regs = σ0.regs
  pc : σ.pc = σ0.pc
  log : σ.log = σ0.log
  pend : σ.pend = σ0.pend
  out : σ.out = σ0.out
  pcs : σ.pcs = σ0.pcs
  conds : σ.conds = σ0.conds
  flushed : σ.flushed = σ0.flushed
  roms : ∀ x ∈ σ.roms.toList, x ∈ σ0.roms.toList ∨ (cfg.rom x).isSome

theorem Mid.refl (cfg : Cfg) (σ : St) : Mid cfg σ σ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .inl h⟩

theorem Mid.withB {cfg : Cfg} {σ0 σ : St} (h : Mid cfg σ0 σ) (b : B) : Mid cfg σ0 { σ with b := b } :=
  ⟨h.regs, h.pc, h.log, h.pend, h.out, h.pcs, h.conds, h.flushed, h.roms⟩

theorem Mid.withAcc {cfg : Cfg} {σ0 σ : St} (h : Mid cfg σ0 σ) (b : B) (acc : Array PA) :
    Mid cfg σ0 { σ with b := b, acc := acc } :=
  ⟨h.regs, h.pc, h.log, h.pend, h.out, h.pcs, h.conds, h.flushed, h.roms⟩

theorem Mid.trans {cfg : Cfg} {σ0 σ1 σ2 : St} (h1 : Mid cfg σ0 σ1) (h2 : Mid cfg σ1 σ2) : Mid cfg σ0 σ2 :=
  ⟨h2.regs.trans h1.regs, h2.pc.trans h1.pc, h2.log.trans h1.log, h2.pend.trans h1.pend,
    h2.out.trans h1.out, h2.pcs.trans h1.pcs, h2.conds.trans h1.conds, h2.flushed.trans h1.flushed,
    fun x hx => (h2.roms x hx).elim (fun h => h1.roms x h) .inr⟩

theorem Mid.rd {cfg : Cfg} {σ0 σ : St} (h : Mid cfg σ0 σ) (r : Reg) : σ.rd r = σ0.rd r := by
  simp only [St.rd, h.regs]

/-- Read-only addresses `cfg` knows appended. -/
theorem Mid.addRoms (cfg : Cfg) (σ : St) (xs : List Word) (hx : ∀ x ∈ xs, (cfg.rom x).isSome = true) :
    Mid cfg σ { σ with roms := σ.roms ++ xs.toArray } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x h => ?_⟩
  simp only [Array.toList_append, List.mem_append] at h
  exact h.imp id (hx x)

theorem Start.mid {cfg : Cfg} {pc : Word} {σ σ' : St} (hs : Start cfg pc σ) (hm : Mid cfg σ σ') :
    Start cfg pc σ' :=
  ⟨hm.pc.trans hs.atPc, hm.pend.trans hs.pend, hm.out.trans hs.out, hm.pcs.trans hs.pcs,
    fun x hx => (hm.roms x hx).elim (hs.roms x) id, hm.log.trans hs.log,
    fun r => by rw [hm.rd]; exact hs.noOff r⟩

theorem B.asReg_some (b : B) {x : Sym} (hx : x.plain = true) : ∃ q, b.asReg x = some q := by
  rcases Sym.plain_cases hx with ⟨c, rfl⟩ | ⟨i, m, rfl⟩ <;> exact ⟨_, rfl⟩

theorem B.portKey_some (b : B) {base : Sym} (hb : base.plain = true) (c : Word) :
    ∃ q, b.portKey base c = some q := by
  obtain ⟨⟨b1, y⟩, hp, hp2⟩ := B.add_ok b hb (y := .const c) rfl
  unfold B.portKey
  rw [hp, Option.bind_some]
  rcases Sym.plain_cases hp2 with ⟨x, rfl⟩ | ⟨i, m, rfl⟩
  · exact B.asReg_some b1 rfl
  · exact B.asReg_some b1 rfl

theorem B.merge_some (b : B) (rd : Nat) {v : Sym} (hv : v.plain = true) (d : Nat) (w : SWidth) :
    ∃ q, b.merge rd v d w = some q := by
  unfold B.merge
  split
  · exact B.asReg_some b hv
  · obtain ⟨p2, hp2, hp22⟩ := B.shl_ok (b.andc rd ones (~~~(cellMask d w))).1 hv (8 * d)
    obtain ⟨p3, hp3, hp32⟩ := B.and_ok p2.1 hp22 (y := .const (cellMask d w)) rfl
    obtain ⟨p4, hp4, hp42⟩ := B.xor_ok p3.1 (B.andc_plain b rd ones (~~~(cellMask d w))) hp32
    simp only [hp2, Option.bind_some, hp3, hp4]
    exact B.asReg_some _ hp42

/-- **A load through the port** is made when the port is ready: some state with the access appended. -/
theorem portLoad_some {cfg : Cfg} {σ : St} {op : LOp} {base : Sym} {c : Word}
    (hr : PortReady cfg σ c op.width.bytes) (hl : σ.log = []) (hb : base.plain = true) :
    ∃ σ' y, σ.portLoad cfg op base c = some (σ', y) ∧ Mid cfg σ σ' := by
  obtain ⟨pk, hpk⟩ := B.portKey_some σ.b hb (c &&& ~~~7)
  obtain ⟨p1, hp1, hp12⟩ := B.shr_ok pk.1 (x := .reg (cfg.srcs.length + σ.acc.size) ones) rfl
    (8 * (c &&& 7).toNat)
  obtain ⟨p2, hp2, -⟩ := B.ext_ok p1.1 hp12 op
  have hready : (σ.portReady cfg && decide ((c &&& 7).toNat + op.width.bytes ≤ 8)) = true := by
    unfold St.portReady
    rw [hr.flushed, hl, decide_eq_true hr.room, decide_eq_true hr.cell]
    rfl
  refine ⟨{ σ with b := p2.1, acc := σ.acc.push ⟨pk.2, cfg.srcs.length + σ.acc.size, none⟩ }, p2.2, ?_,
    (Mid.refl cfg σ).withAcc _ _⟩
  unfold St.portLoad
  rw [ite_eq_left hready, hpk, Option.bind_some]
  simp only [hp1, Option.bind_some, hp2, Option.map_some]

/-- **A store through the port** is made when the port is ready. -/
theorem portStore_some {cfg : Cfg} {σ : St} {base : Sym} {c : Word} {w : SWidth} {v : Sym}
    (hr : PortReady cfg σ c w.bytes) (hl : σ.log = []) (hb : base.plain = true) (hv : v.plain = true) :
    ∃ σ', σ.portStore cfg base c w v = some σ' ∧ Mid cfg σ σ' := by
  obtain ⟨pk, hpk⟩ := B.portKey_some σ.b hb (c &&& ~~~7)
  obtain ⟨q, hq⟩ := B.merge_some pk.1 (cfg.srcs.length + σ.acc.size) hv (c &&& 7).toNat w
  have hready : (σ.portReady cfg && decide ((c &&& 7).toNat + w.bytes ≤ 8)) = true := by
    unfold St.portReady
    rw [hr.flushed, hl, decide_eq_true hr.room, decide_eq_true hr.cell]
    rfl
  refine ⟨{ σ with b := q.1, acc := σ.acc.push ⟨pk.2, cfg.srcs.length + σ.acc.size, some q.2⟩ }, ?_,
    (Mid.refl cfg σ).withAcc _ _⟩
  unfold St.portStore
  rw [ite_eq_left hready, hpk, Option.bind_some]
  simp only [hq, Option.map_some]

theorem portLoad_none {cfg : Cfg} {σ : St} (h : σ.flushed = false) (op : LOp) (base : Sym) (c : Word) :
    σ.portLoad cfg op base c = none := by
  simp [St.portLoad, St.portReady, h]

theorem portStore_none {cfg : Cfg} {σ : St} (h : σ.flushed = false) (base : Sym) (c : Word) (w : SWidth)
    (v : Sym) : σ.portStore cfg base c w v = none := by
  simp [St.portStore, St.portReady, h]

theorem inputAt_of_mem {cfg : Cfg} {v m : Word} {n : Nat} (hm : Src.mem m ∈ cfg.srcs) (hc : (v - m).toNat + n ≤ 8) :
    (cfg.inputAt v n).isSome = true := by
  unfold Cfg.inputAt
  rw [List.isSome_findSome?, List.any_eq_true]
  exact ⟨_, hm, by dsimp only; rw [ite_eq_left hc]; rfl⟩

/-- Before the stores went into the port, with no store record, the bytes at `v` are read-only bytes
the configuration knows or in an input word when they are either. -/
theorem bytesAt_unflushed {cfg : Cfg} {σ : St} (hl : σ.log = []) (hf : σ.flushed = false) {v : Word}
    {n : Nat} (h : romAll cfg v n = true ∨ (cfg.inputAt v n).isSome = true) :
    ∃ σ' y d, σ.bytesAt cfg v n = some (σ', y, d) ∧ y.plain = true ∧ Mid cfg σ σ' := by
  have hro : ((List.range n).all fun i => σ.romOk cfg (v + BitVec.ofNat 64 i)) = romAll cfg v n := by
    simp [St.romOk, hf, romAll]
  unfold St.bytesAt
  split
  · rename_i r hr; simp [hl] at hr
  by_cases hr : romAll cfg v n = true
  · rw [ite_eq_left (hro.trans hr)]
    refine ⟨_, _, _, rfl, rfl, Mid.addRoms cfg σ _ fun x hx => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact List.all_eq_true.1 hr j (List.mem_range.2 hj)
  · rw [ite_eq_right (by rw [hro]; exact hr)]
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (h.resolve_left hr)
    simp only [hf, Bool.false_eq_true, ↓reduceIte, hm, Option.map_some]
    exact ⟨_, _, _, rfl, rfl, Mid.refl cfg σ⟩

/-- Before the stores went into the port, with no store record, bytes that are neither read-only
bytes the configuration knows nor in an input word are not forwarded. -/
theorem bytesAt_unflushed_none {cfg : Cfg} {σ : St} (hl : σ.log = []) (hf : σ.flushed = false) {v : Word}
    {n : Nat} (hr : romAll cfg v n = false) (hs : cfg.inputAt v n = none) : σ.bytesAt cfg v n = none := by
  have hro : ((List.range n).all fun i => σ.romOk cfg (v + BitVec.ofNat 64 i)) = romAll cfg v n := by
    simp [St.romOk, hf, romAll]
  unfold St.bytesAt
  split
  · rename_i r hr; simp [hl] at hr
  rw [ite_eq_right (by rw [hro, hr]; decide)]
  simp [hs]

/-- After the stores went into the port, with no store record, the bytes at `v` are read-only bytes
no store reaches, or not forwarded. -/
theorem bytesAt_flushed {cfg : Cfg} {σ : St} (hl : σ.log = []) (hf : σ.flushed = true) (v : Word)
    (n : Nat) : σ.bytesAt cfg v n = none ∨
      ∃ σ' y, σ.bytesAt cfg v n = some (σ', y, 0) ∧ y.plain = true ∧ Mid cfg σ σ' := by
  unfold St.bytesAt
  split
  · rename_i r hr; simp [hl] at hr
  split
  · rename_i hr
    refine .inr ⟨_, _, rfl, rfl, Mid.addRoms cfg σ _ fun x hx => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have := List.all_eq_true.1 hr j (List.mem_range.2 hj)
    simp only [St.romOk, Bool.and_eq_true] at this
    exact this.1
  · exact .inl (by simp [hf])

/-- A carried range the flush writes into the port: its bytes at entry are read-only bytes `cfg`
knows or an input word, it lies inside one cell, and its cell holds no byte no store reaches. -/
def CarryReady (cfg : Cfg) (p : Word × SWidth) : Prop :=
  (romAll cfg p.1 p.2.bytes = true ∨ Src.mem p.1 ∈ cfg.srcs) ∧ (p.1 &&& 7).toNat + p.2.bytes ≤ 8 ∧
    cellFree cfg p.1 = true

theorem entryVal_some {cfg : Cfg} {σ : St} {a : Word} {n : Nat}
    (h : romAll cfg a n = true ∨ Src.mem a ∈ cfg.srcs) :
    ∃ σ' y, σ.entryVal cfg a n = some (σ', y) ∧ y.plain = true ∧ Mid cfg σ σ' ∧ σ'.acc = σ.acc := by
  unfold St.entryVal
  by_cases hr : romAll cfg a n = true
  · rw [ite_eq_left (show ((List.range n).all fun i => (cfg.rom (a + BitVec.ofNat 64 i)).isSome) = true from hr)]
    refine ⟨_, _, rfl, rfl, Mid.addRoms cfg σ _ fun x hx => ?_, rfl⟩
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact List.all_eq_true.1 hr j (List.mem_range.2 hj)
  · rw [ite_eq_right (show ¬((List.range n).all fun i => (cfg.rom (a + BitVec.ofNat 64 i)).isSome) = true from hr),
      ite_eq_left (h.resolve_left hr)]
    exact ⟨_, _, rfl, rfl, Mid.refl cfg σ, rfl⟩

theorem flushOne_some {cfg : Cfg} {σ : St} {r : Rec Sym} (h1 : σ.acc.size < cfg.nport)
    (h2 : (r.a &&& 7).toNat + r.w.bytes ≤ 8) (h3 : cellFree cfg r.a = true) (hy : r.y.plain = true) :
    ∃ σ', σ.flushOne cfg r = some σ' ∧ Mid cfg σ σ' ∧ σ'.acc.size = σ.acc.size + 1 := by
  obtain ⟨pk, hpk⟩ := B.portKey_some σ.b (base := .const (r.a &&& ~~~7)) rfl 0
  obtain ⟨q, hq⟩ := B.merge_some pk.1 (cfg.srcs.length + σ.acc.size) hy (r.a &&& 7).toNat r.w
  let a' : PA := ⟨pk.2, cfg.srcs.length + σ.acc.size, some q.2⟩
  refine ⟨{ σ with b := q.1, acc := σ.acc.push a', nflr := σ.nflr + 1 }, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => .inl hx⟩, by simp⟩
  unfold St.flushOne
  rw [ite_eq_left (by rw [decide_eq_true h1, decide_eq_true h2, h3]; rfl), hpk, Option.bind_some]
  simp only [hq, Option.map_some]
  rfl

theorem flushCarry_some {cfg : Cfg} : ∀ (ps : List (Word × SWidth)) (σ : St), (∀ p ∈ ps, CarryReady cfg p) →
    σ.acc.size + ps.length ≤ cfg.nport →
    ∃ σ', St.flushCarry cfg ps σ = some σ' ∧ Mid cfg σ σ' ∧ σ'.acc.size = σ.acc.size + ps.length
  | [], σ, _, _ => ⟨σ, rfl, Mid.refl cfg σ, rfl⟩
  | (a, w) :: ps, σ, hp, hn => by
    obtain ⟨h1, h2, h3⟩ := hp (a, w) (List.mem_cons_self ..)
    obtain ⟨σ1, y, he, hy, m1, a1⟩ := entryVal_some (σ := σ) h1
    simp only [List.length_cons] at hn
    obtain ⟨σ2, hf, m2, a2⟩ := flushOne_some (σ := σ1) (r := ⟨a, w, y⟩) (by rw [a1]; omega) h2 h3 hy
    obtain ⟨σ3, hc, m3, a3⟩ := flushCarry_some ps σ2 (fun p h => hp p (List.mem_cons_of_mem _ h))
      (by rw [a2, a1]; omega)
    refine ⟨σ3, ?_, m1.trans (m2.trans m3), by rw [a3, a2, a1, List.length_cons]; omega⟩
    simp only [St.flushCarry, he, Option.bind_some, hf, hc]

/-- **The flush from a region's start**: with the carried ranges ready and a port read left after
them, the stores go into the port, and the state is again a start state, with the same registers. -/
theorem flush_some {cfg : Cfg} {pc : Word} {σ : St} (hs : Start cfg pc σ) (hf : σ.flushed = false)
    (hc : ∀ p ∈ cfg.carry, CarryReady cfg p) (hn : σ.acc.size + cfg.carry.length < cfg.nport) :
    ∃ σF, σ.flush cfg = some σF ∧ Start cfg pc σF ∧ σF.regs = σ.regs ∧ σF.flushed = true ∧
      σF.acc.size < cfg.nport := by
  obtain ⟨σ1, hc1, m1, a1⟩ := flushCarry_some cfg.carry σ hc (by omega)
  refine ⟨{ σ1 with log := [], flushed := true, nfl := σ1.nfl + 1 }, ?_,
    ⟨m1.pc.trans hs.atPc, m1.pend.trans hs.pend, m1.out.trans hs.out, m1.pcs.trans hs.pcs,
      fun x hx => (m1.roms x hx).elim (hs.roms x) id, rfl,
      fun r => by show (σ1.rd r).isOff = false; rw [m1.rd]; exact hs.noOff r⟩,
    m1.regs, rfl, by show σ1.acc.size < cfg.nport; omega⟩
  unfold St.flush
  rw [hs.log]
  show (some σ).bind _ = _
  simp only [Option.bind_some, hf, Bool.false_eq_true, ite_false, hc1, m1.log, hs.log]
  rfl

/-! ## One instruction's meaning from a start state -/

/-- What a lifter's step must give for a one-instruction region: every direction used, no pending
condition, no output byte, the one fetched pc, read-only addresses the configuration knows, stores
that miss the instruction, and `F` once the stores went into the port. -/
def StepRes (cfg : Cfg) (pc : Word) (F : Prop) (o : Option (St × List Bool)) : Prop :=
  ∃ σ, o = some (σ, []) ∧ σ.pend = [] ∧ σ.out.size = 0 ∧ σ.pcs = #[pc] ∧
    (∀ x ∈ σ.roms.toList, (cfg.rom x).isSome) ∧ (∀ r ∈ σ.log, r.overlaps pc 4 = false) ∧
    (σ.flushed = true → F)

/-- The registers of the meaning's address terms: a load's, a store's address and a jump or
branch target. -/
def _root_.RvLift.Isa.Sem.addrRegs (m : Sem) : List Reg :=
  (match m.write with | some (_, .load _ a) => a.regs | _ => []) ++
  (match m.store with | some (_, a, _) => a.regs | none => []) ++
  match m.next with
  | .jump t | .branch _ _ _ t => t.regs
  | _ => []

/-- What a one-instruction region asks of its start state and of the abstract state's constants:
a load at a constant address whose bytes are read-only or an input word before the stores went
into the port, or at `rs1 + imm` through a ready port; a store at a constant address missing the
instruction, or, writing no register and falling through, at `rs1 + imm` with `rs1` a register of
the program through a ready port. -/
structure StepOk (cfg : Cfg) (pc : Word) (σ : St) (m : Sem) (κ : Reg → Option Word) (dirs : List Bool) :
    Prop where
  start : Start cfg pc σ
  liftable : m.liftable = true
  plain : ∀ r ∈ m.readRegs, (σ.rd r).plain = true
  konst : ∀ r ∈ m.addrRegs, ∀ c, κ r = some c → σ.rd r = .const c
  jump : ∀ t, (m.next = .jump t ∨ ∃ op a b, m.next = .branch op a b t) →
    ∃ v, t.cval κ pc = some v ∧ aligned4 v = true
  load : ∀ rd op a, m.write = some (rd, .load op a) →
    (∃ v, a.cval κ pc = some v ∧ σ.flushed = false ∧
      (romAll cfg v op.width.bytes = true ∨ (cfg.inputAt v op.width.bytes).isSome = true)) ∨
    ∃ r c, a.addrBase = some (r, c) ∧ PortReady cfg σ c op.width.bytes
  store : ∀ w a v, m.store = some (w, a, v) →
    (∃ x, a.cval κ pc = some x ∧ (⟨x, w, ()⟩ : Rec Unit).overlaps pc 4 = false) ∨
    ∃ r c j n, a.addrBase = some (r, c) ∧ σ.rd r = .reg j n ∧ m.write = none ∧ m.next = .fall ∧
      PortReady cfg σ c w.bytes
  nodirs : (∀ op a b t, m.next ≠ .branch op a b t) → dirs = []
  branch : ∀ op ra rb t, m.next = .branch op (.reg ra) (.reg rb) t → ∃ d, dirs = [d] ∧
    (((∃ j n, σ.rd ra = .reg j n) ∨ ∃ j n, σ.rd rb = .reg j n) ∨
      ∃ x y, σ.rd ra = .const x ∧ σ.rd rb = .const y ∧ d = op.cond x y)

theorem Term.addrBase_some {a : Term} {r : Reg} {c : Word} (h : a.addrBase = some (r, c)) :
    ∃ imm : BitVec 12, a = .un (.i .addi imm) (.reg r) ∧ c = imm.signExtend 64 := by
  unfold Term.addrBase at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  · cases h

theorem addrSym_base (cfg : Cfg) (σ : St) (imm : BitVec 12) (r : Reg) :
    (Term.un (.i .addi imm) (.reg r)).addrSym cfg σ = some (σ, σ.rd r, imm.signExtend 64) := rfl

/-- An address term whose registers are constants is a constant base and a constant part. -/
theorem addrSym_cval (cfg : Cfg) (κ : Reg → Option Word) {a : Term} {σ : St} {v : Word}
    (hv : a.cval κ σ.pc = some v) (hk : ∀ r ∈ a.regs, ∀ c, κ r = some c → σ.rd r = .const c) :
    ∃ x c, a.addrSym cfg σ = some (σ, .const x, c) ∧ x + c = v := by
  rcases addrSym_cases cfg a σ with ⟨imm, a', rfl, he⟩ | he
  · simp only [Term.cval] at hv
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hv
    rw [he, Term.sym_cval cfg κ a' σ x hx (fun r h => hk r (by simpa [Term.regs] using h))]
    exact ⟨x, _, rfl, rfl⟩
  · rw [he, Term.sym_cval cfg κ a σ v hv hk]
    exact ⟨v, 0, rfl, BitVec.add_zero v⟩

section stepOk
variable {cfg : Cfg} {pc : Word} {σ : St} {m : Sem} {κ : Reg → Option Word} {dirs : List Bool}

theorem mem_readRegs_of {t : Term} (ht : t ∈ m.terms) {r : Reg} (hr : r ∈ t.regs) : r ∈ m.readRegs :=
  List.mem_flatMap.2 ⟨t, ht, hr⟩

/-- The read after a load's address: from the bytes `bytesAt` forwards, else through the port. -/
theorem loadRead_step {op : LOp} {a : Term} {x c : Word} (ha : a.addrSym cfg σ = some (σ, .const x, c))
    (hb : σ.bytesAt cfg (x + c) op.width.bytes = none →
      ∃ σ' y, σ.portLoad cfg op (.const x) c = some (σ', y) ∧ Mid cfg σ σ')
    (hs : ∀ σ' y d, σ.bytesAt cfg (x + c) op.width.bytes = some (σ', y, d) → y.plain = true ∧ Mid cfg σ σ') :
    ∃ σ1 y, Term.sym cfg (.load op a) σ = some (σ1, y) ∧ Mid cfg σ σ1 := by
  rw [load_sym, ha, Option.bind_some]
  dsimp only
  rcases hby : σ.bytesAt cfg (x + c) op.width.bytes with _ | ⟨σ', y, d⟩
  · exact hb hby
  · obtain ⟨hy, hm⟩ := hs σ' y d hby
    obtain ⟨q, hq, -⟩ := POk.bind (B.shr_ok σ'.b hy (8 * d)) fun p hp => B.ext_ok p.1 hp op
    exact ⟨{ σ' with b := q.1 }, q.2, by simp only [hq, Option.map_some], hm.withB _⟩

/-- The written value, from the start state. -/
theorem writeSym_step (h : StepOk cfg pc σ m κ dirs) :
    ∃ σ1 w, σ.writeSym cfg m = some (σ1, w) ∧ Mid cfg σ σ1 ∧ (m.write = none → σ1 = σ) := by
  have hl := h.liftable
  simp only [Sem.liftable, Bool.and_eq_true] at hl
  obtain ⟨⟨hw, -⟩, -⟩ := hl
  unfold St.writeSym
  rcases hmw : m.write with _ | ⟨rd, t⟩
  · exact ⟨σ, none, rfl, Mid.refl _ _, fun _ => rfl⟩
  · have ht : t ∈ m.terms := by simp [Sem.terms, hmw]
    simp only [hmw] at hw
    suffices ∃ σ1 y, t.sym cfg σ = some (σ1, y) ∧ Mid cfg σ σ1 by
      obtain ⟨σ1, y, hy, hm⟩ := this
      exact ⟨σ1, some (rd, y), by simp only [hy, Option.map_some], hm, fun h' => by cases h'⟩
    have hs := h.start
    cases t with
    | load op a =>
      rcases h.load rd op a hmw with ⟨v, hv, hfl, hb⟩ | ⟨r, c, hab, hr⟩
      · -- a constant address, before the port
        have hk : ∀ r ∈ a.regs, ∀ c, κ r = some c → σ.rd r = .const c := fun r hr c hc =>
          h.konst r (by simp [Sem.addrRegs, hmw, hr]) c hc
        obtain ⟨x, c, ha, rfl⟩ := addrSym_cval cfg κ (by rw [hs.atPc]; exact hv) hk
        obtain ⟨σ', y, d, hby, hy, hm⟩ := bytesAt_unflushed hs.log hfl hb
        exact loadRead_step ha (fun h' => by rw [hby] at h'; cases h') fun σ'' y' d h' => by
          rw [hby] at h'; cases h'; exact ⟨hy, hm⟩
      · -- through the port
        obtain ⟨imm, rfl, rfl⟩ := Term.addrBase_some hab
        have hp : (σ.rd r).plain = true :=
          h.plain r (mem_readRegs_of ht (by simp [Term.regs]))
        rcases Sym.plain_cases hp with ⟨x, hx⟩ | ⟨j, n, hx⟩
        · refine loadRead_step (x := x) (by rw [addrSym_base, hx]) (fun _ => portLoad_some hr hs.log rfl) ?_
          intro σ' y d h'
          rcases bytesAt_flushed (cfg := cfg) hs.log hr.flushed (x + imm.signExtend 64) op.width.bytes with
            h0 | ⟨σ'', y', h1, hy', hm⟩
          · rw [h0] at h'; cases h'
          · rw [h1] at h'; cases h'; exact ⟨hy', hm⟩
        · obtain ⟨σ', y, hl', hm⟩ := portLoad_some (base := .reg j n) hr hs.log rfl
          refine ⟨σ', y, ?_, hm⟩
          rw [load_sym, addrSym_base, Option.bind_some]
          dsimp only
          rw [hx]
          exact hl'
    | _ =>
      obtain ⟨b', y, hy, -⟩ := Term.sym_plain cfg _ σ hw fun r hr => h.plain r (mem_readRegs_of ht hr)
      exact ⟨_, _, hy, (Mid.refl _ _).withB b'⟩

/-- The store, after the written value: none, a record missing the instruction, or a port store
of a fall-through meaning, made at once. -/
theorem storeSym_step (h : StepOk cfg pc σ m κ dirs) {σ1 : St} (hm : Mid cfg σ σ1)
    (h0 : m.write = none → σ1 = σ) :
    ∃ σ2 f, σ1.storeSym cfg m = some (σ2, f) ∧ Mid cfg σ σ2 ∧
      (f = .none ∨ (∃ r0, f = .record r0 ∧ r0.overlaps pc 4 = false) ∨
        (m.next = .fall ∧ ∃ σ3, σ2.storeAct cfg f = some (σ3, none) ∧ Mid cfg σ σ3)) := by
  have hl := h.liftable
  simp only [Sem.liftable, Bool.and_eq_true] at hl
  obtain ⟨⟨-, hst⟩, -⟩ := hl
  unfold St.storeSym
  rcases hms : m.store with _ | ⟨w, a, v⟩
  · exact ⟨σ1, .none, rfl, hm, .inl rfl⟩
  · simp only [hms, Bool.and_eq_true] at hst
    have hvt : v ∈ m.terms := by simp [Sem.terms, hms]
    rcases h.store w a v hms with ⟨x, hx, hov⟩ | ⟨r, c, j, n, hab, hrj, hw0, hnx, hr⟩
    · have hk : ∀ r ∈ a.regs, ∀ c, κ r = some c → σ1.rd r = .const c := fun r hr c hc => by
        rw [hm.rd]; exact h.konst r (by simp [Sem.addrRegs, hms, hr]) c hc
      obtain ⟨x', c', ha, rfl⟩ := addrSym_cval cfg κ (by rw [hm.pc, h.start.atPc]; exact hx) hk
      obtain ⟨b', y, hy, -⟩ := Term.sym_plain cfg v σ1 hst.2 fun r hr => by
        rw [hm.rd]; exact h.plain r (mem_readRegs_of hvt hr)
      refine ⟨{ σ1 with b := b' }, .record ⟨x' + c', w, y⟩,
        by simp only [ha, Option.bind_some, hy, Option.map_some], hm.withB b', .inr (.inl ⟨_, rfl, ?_⟩)⟩
      simpa [Rec.overlaps] using hov
    · obtain rfl := h0 hw0
      obtain ⟨imm, rfl, rfl⟩ := Term.addrBase_some hab
      obtain ⟨b', y, hy, hyp⟩ := Term.sym_plain cfg v σ1 hst.2 fun r hr => h.plain r (mem_readRegs_of hvt hr)
      obtain ⟨σ3, h3, m3⟩ := portStore_some (σ := { σ1 with b := b' }) (base := .reg j n)
        ⟨hr.flushed, hr.room, hr.cell⟩ h.start.log rfl hyp
      refine ⟨{ σ1 with b := b' }, .port (.reg j n) (imm.signExtend 64) w y, ?_, (Mid.refl _ _).withB b',
        .inr (.inr ⟨hnx, σ3, by simp [St.storeAct, h3], ((Mid.refl _ _).withB b').trans m3⟩)⟩
      simp only [addrSym_base, hrj, Option.bind_some, hy, Option.map_some]

/-- A meaning this tier takes writes no division. -/
theorem divWrite_none {cfg : Cfg} {σ : St} {m : Sem} (h : m.liftable = true) : σ.divWrite cfg m = none := by
  unfold St.divWrite
  split
  · rename_i rd f r1 r2 len
    have hf : f.total = true := by simpa [Sem.liftable, Term.total] using h
    have : f.divOp = none := by
      cases f with
      | r op => rfl
      | rw op => rfl
      | m op => cases op <;> first | rfl | simp [Op2.total] at hf
      | mw op => cases op <;> first | rfl | simp [Op2.total] at hf
    rw [this]; rfl
  · rfl

/-- **A taken meaning lifts at the start of its region**: from the start state, with the meaning's
operands constants or registers, its address terms constants of the abstract state, its targets
aligned, its load's bytes read-only or an input word or its load through a ready port, its store
missing the instruction or through a ready port, and the directions it takes, `St.liftSem` uses
every direction and leaves no pending condition or output byte. One proof for every meaning
(`writeSym_step`, `storeSym_step`, `Term.sym_cval` for the target, `B.dirCond` on registers or
constants for the condition). -/
theorem liftSem_step (h : StepOk cfg pc σ m κ dirs) {F : Prop} (hF : σ.flushed = true → F) :
    StepRes cfg pc F (σ.liftSem cfg m dirs) := by
  have hs := h.start
  obtain ⟨σ1, w, hw, m1, h01⟩ := writeSym_step h
  obtain ⟨σ2, f, hr, m2, hf⟩ := storeSym_step h m1 h01
  have he : σ.effects cfg m = some (σ2, w, f) := by
    simp only [St.effects, hw, Option.bind_some, hr, Option.map_some]
  -- the store made
  obtain ⟨σ3, r, h3, m3, hr3⟩ : ∃ σ3 r, σ2.storeAct cfg f = some (σ3, r) ∧ Mid cfg σ σ3 ∧
      ∀ r0, r = some r0 → r0.overlaps pc 4 = false := by
    rcases hf with rfl | ⟨r0, rfl, hov⟩ | ⟨-, σ3, h3, m3⟩
    · exact ⟨σ2, none, rfl, m2, fun _ h => by cases h⟩
    · exact ⟨σ2, some r0, rfl, m2, fun _ h => by cases h; exact hov⟩
    · exact ⟨σ3, none, h3, m3, fun _ h => by cases h⟩
  -- the committed state
  have hc : ∀ pc', (σ3.commit w r pc').pend = [] ∧ (σ3.commit w r pc').out.size = 0 ∧
      (σ3.commit w r pc').pcs = #[pc] ∧ (∀ x ∈ (σ3.commit w r pc').roms.toList, (cfg.rom x).isSome) ∧
      (∀ e ∈ (σ3.commit w r pc').log, e.overlaps pc 4 = false) ∧ (σ3.commit w r pc').b = σ3.b ∧
      (σ3.commit w r pc').conds = σ3.conds ∧ ((σ3.commit w r pc').flushed = true → F) := by
    intro pc'
    have hS : (σ3.storeRec r).pend = σ3.pend ∧ (σ3.storeRec r).out = σ3.out ∧
        (σ3.storeRec r).pcs = σ3.pcs ∧ (σ3.storeRec r).roms = σ3.roms ∧ (σ3.storeRec r).b = σ3.b ∧
        (σ3.storeRec r).conds = σ3.conds ∧ (σ3.storeRec r).flushed = σ3.flushed ∧
        ∀ e ∈ (σ3.storeRec r).log, e.overlaps pc 4 = false := by
      cases r with
      | none =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun e he => ?_⟩
        simp [St.storeRec, m3.log, hs.log] at he
      | some r0 =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun e he => ?_⟩
        simp only [St.storeRec, m3.log, hs.log, List.filter_nil, List.nil_append, List.mem_singleton] at he
        rw [he]
        exact hr3 r0 rfl
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hS
    have hroms : ∀ x ∈ σ3.roms.toList, (cfg.rom x).isSome := fun x hx =>
      (m3.roms x hx).elim (hs.roms x) id
    have hfl : σ3.flushed = true → F := fun h' => hF (m3.flushed ▸ h')
    cases w with
    | none =>
      exact ⟨by simp [St.commit, s1, m3.pend, hs.pend], by simp [St.commit, s2, m3.out, hs.out],
        by simp [St.commit, s3, m3.pcs, hs.pcs], by simpa [St.commit, s4] using hroms,
        by simpa [St.commit] using s8, by simp [St.commit, s5], by simp [St.commit, s6],
        by simpa [St.commit, s7] using hfl⟩
    | some p =>
      obtain ⟨rd, y⟩ := p
      simp only [St.commit, St.set]
      split <;> exact ⟨by simp [s1, m3.pend, hs.pend], by simp [s2, m3.out, hs.out],
        by simp [s3, m3.pcs, hs.pcs], by simpa [s4] using hroms, by simpa using s8, by simp [s5],
        by simp [s6], by simpa [s7] using hfl⟩
  have hl := h.liftable
  simp only [Sem.liftable, Bool.and_eq_true] at hl
  obtain ⟨-, hn⟩ := hl
  unfold St.liftSem
  rcases hnx : m.next with _ | t | ⟨op, a, b, t⟩ | _ | _ <;> simp only [hnx] at hn ⊢
  · -- fall through
    rw [divWrite_none h.liftable, h.nodirs fun _ _ _ _ h' => by simp [hnx] at h', he]
    simp only [Option.bind_some, h3, Option.map_some]
    obtain ⟨c1, c2, c3, c4, c5, -, -, c8⟩ := hc (σ.pc + m.len)
    exact ⟨_, rfl, c1, c2, c3, c4, c5, c8⟩
  · -- jump
    obtain ⟨v, hv, hal4⟩ := h.jump t (.inl hnx)
    have hal := aligned2_of_aligned4 hal4
    have hk : ∀ r ∈ t.regs, ∀ c, κ r = some c → σ2.rd r = .const c := fun r hr c hc' => by
      rw [m2.rd]; exact h.konst r (by simp [Sem.addrRegs, hnx, hr]) c hc'
    have ht := Term.sym_cval cfg κ t σ2 v (by rw [m2.pc, hs.atPc]; exact hv) hk
    rw [h.nodirs fun _ _ _ _ h' => by simp [hnx] at h', he]
    simp only [Option.bind_some, ht, hal, ↓reduceIte, h3, Option.map_some]
    obtain ⟨c1, c2, c3, c4, c5, -, -, c8⟩ := hc v
    exact ⟨_, rfl, c1, c2, c3, c4, c5, c8⟩
  · -- branch
    cases a with
    | reg ra =>
      cases b with
      | reg rb =>
        have htt := hn
        obtain ⟨d, rfl, hcase⟩ := h.branch op ra rb t hnx
        obtain ⟨v, hv, hal4⟩ := h.jump t (.inr ⟨op, .reg ra, .reg rb, hnx⟩)
        have hal := aligned2_of_aligned4 hal4
        have hk : ∀ r ∈ t.regs, ∀ c, κ r = some c → σ2.rd r = .const c := fun r hr c hc' => by
          rw [m2.rd]; exact h.konst r (by simp [Sem.addrRegs, hnx, hr]) c hc'
        have ht := Term.sym_cval cfg κ t σ2 v (by rw [m2.pc, hs.atPc]; exact hv) hk
        simp only [he, Option.bind_some, Term.sym, ht, hal, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, m2.rd ra, m2.rd rb, h3]
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc σ.pc
        have hpx : (σ.rd ra).plain = true := h.plain ra (by simp [Sem.readRegs, Sem.terms, hnx, Term.regs])
        have hpy : (σ.rd rb).plain = true := h.plain rb (by simp [Sem.readRegs, Sem.terms, hnx, Term.regs])
        have hq : ∃ q, σ3.b.dirCond op (σ.rd ra) (σ.rd rb) d = some q ∧
            (σ3.commit w r σ.pc).branchTo q (if d then v else σ.pc + m.len) ≠ none := by
          rcases hcase with hreg | ⟨x, y, hx, hy, rfl⟩
          · obtain ⟨b1, j, n, hb⟩ := B.dirCond_reg σ3.b hpx hpy hreg d
            exact ⟨_, hb, by simp [St.branchTo]⟩
          · rw [hx, hy]
            exact ⟨_, B.dirCond_const σ3.b x y, by simp [St.branchTo]⟩
        obtain ⟨q, hq1, hq2⟩ := hq
        rw [hq1, Option.bind_some]
        obtain ⟨σ', hσ'⟩ := Option.ne_none_iff_exists'.1 hq2
        rw [hσ', Option.map_some]
        obtain ⟨-, -, k3, k4, -⟩ : True ∧ True ∧ σ'.pcs = (σ3.commit w r σ.pc).pcs ∧
            σ' = { σ3.commit w r σ.pc with b := q.1, pc := (if d then v else σ.pc + m.len), conds := σ'.conds } ∧
            True := by
          unfold St.branchTo at hσ'
          split at hσ'
          · split at hσ'
            · simp only [Option.some.injEq] at hσ'; subst hσ'; exact ⟨trivial, trivial, rfl, rfl, trivial⟩
            · cases hσ'
          · simp only [Option.some.injEq] at hσ'; subst hσ'; exact ⟨trivial, trivial, rfl, rfl, trivial⟩
          · cases hσ'
        rw [k4]
        exact ⟨_, rfl, c1, c2, c3, c4, c5, c8⟩
      | _ => simp at hn
    | _ => simp at hn
  · simp at hn
  · simp at hn

end stepOk

theorem liftInstr_step {cfg : Cfg} {pc : Word} {σ : St} (hs : Start cfg pc σ) {F : Prop}
    (hF : σ.flushed = true → F) {i : Instr} {dirs : List Bool} (hnb : isBranch i = false → dirs = [])
    (hcore : StepRes cfg pc F (liftCore cfg σ 4 i dirs) ∨
      (liftCore cfg σ 4 i dirs = none ∧ σ.acc.size < cfg.nport ∧ σ.flushed = false ∧
        ∃ σF, σ.flush cfg = some σF ∧ StepRes cfg pc F (liftCore cfg σF 4 i dirs))) :
    StepRes cfg pc F (liftInstr cfg σ 4 i dirs) := by
  unfold liftInstr
  split
  · rename_i p hp
    obtain ⟨σ', dirs'⟩ := p
    obtain ⟨hnbr, rfl, hpe, hou, hpc, hro, hlo, hfl⟩ := St.lazy_frame hs.noOff hp
    have hb : isBranch i = false := by
      cases i <;> first | rfl | exact absurd rfl (hnbr _ _ _ _)
    rw [hnb hb]
    refine ⟨σ', rfl, by rw [hpe, hs.pend], by rw [hou, hs.out]; rfl, by rw [hpc, hs.pcs], ?_, ?_,
      fun h' => hF (hfl ▸ h')⟩
    · intro x hx; rw [hro] at hx; exact hs.roms x hx
    · intro r hr; rw [hlo, hs.log] at hr; simp at hr
  · rw [St.forceRegs_id _ σ fun r _ => hs.noOff r, Option.bind_some]
    rcases hcore with ⟨σ', h', rest⟩ | ⟨hnone, hacc, hfl, σF, hflush, hres⟩
    · rw [h']
      exact ⟨σ', rfl, rest⟩
    · rw [hnone]
      simp only [hacc, decide_true, hfl, Bool.false_and, Bool.not_false, Bool.and_self, ite_true, hflush,
        Option.bind_some]
      exact hres

/-- **A one-instruction region lifts.** From the start state of `cfg` at `pc`, if the pc is aligned,
the code there decodes to `i`, and the instruction lifts from the start state with its pc fetched
(`StepRes` of `liftCore`), or lifts only after the stores went into the port (the first attempt
refused, a port read left), and when the stores went into the port `F` gives that the
instruction's bytes are ones no store reaches, then `lift` gives a region whose final state fetched
exactly `pc`, wrote no output byte, read only read-only bytes `cfg` knows, and gives `F` if the
stores went into the port. -/
theorem lift_step {cfg : Cfg} {pc : Word} {i : Instr} {dirs : List Bool} {F : Prop}
    (hal : aligned4 pc = true) (hdec : decode (cfg.code pc) = some i) (hnb : isBranch i = false → dirs = [])
    (hcore : StepRes cfg pc F (liftCore cfg { St.start cfg pc with pcs := #[pc] } 4 i dirs) ∨
      (liftCore cfg { St.start cfg pc with pcs := #[pc] } 4 i dirs = none ∧ 0 < cfg.nport ∧
        ∃ σF, St.flush cfg { St.start cfg pc with pcs := #[pc] } = some σF ∧
          StepRes cfg pc F (liftCore cfg σF 4 i dirs)))
    (hro : F → (List.range 4).all (fun j => cfg.ro (pc + BitVec.ofNat 64 j)) = true) :
    ∃ L, lift cfg pc 1 dirs = some L ∧ L.fin.pcs = #[pc] ∧ L.fin.out.size = 0 ∧
      (∀ x ∈ L.fin.roms.toList, (cfg.rom x).isSome) ∧ (L.fin.flushed = true → F) := by
  have hs : Start cfg pc { St.start cfg pc with pcs := #[pc] } :=
    ⟨rfl, rfl, rfl, rfl, fun x hx => by simp [St.start] at hx, rfl, fun r => start_noOff cfg pc r⟩
  have hF : ({ St.start cfg pc with pcs := #[pc] } : St).flushed = true → F := fun h => by
    simp [St.start] at h
  obtain ⟨σ, hσ, hpe, hou, hpc, hrm, hlo, hfl⟩ := liftInstr_step hs hF hnb (by
    rcases hcore with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨h1, by simpa [St.start] using h2, rfl, h3⟩)
  have h1 : liftN cfg 1 (St.start cfg pc) dirs = some (σ, []) := by
    simp only [liftN, liftOne]
    have : (St.start cfg pc).pc = pc := rfl
    rw [this, aligned2_of_aligned4 hal]
    simp only [↓reduceIte]
    rw [decodeWord_of_decode hdec]
    show (liftInstr cfg { St.start cfg pc with pcs := #[].push pc } 4 i dirs).bind _ = _
    rw [show (#[] : Array Word).push pc = #[pc] from rfl, hσ]
    rfl
  have hca : codeApart cfg σ = true := by
    simp only [codeApart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hpc, List.all_eq_true]
    refine ⟨fun r hr => ?_, ?_⟩
    · simp [hlo r hr]
    · cases hf : σ.flushed
      · exact .inl rfl
      · exact .inr (by simpa using hro (hfl hf))
  obtain ⟨σf, hf, fp, fr, fo⟩ := St.finish_some σ hpe hou
  refine ⟨⟨cfg, σf, ⟨cfg.srcs.length + cfg.nport, σf.b.ops.toList, outputsOf σf⟩⟩, ?_, fp.trans hpc, fo,
    fun x hx => hrm x (by rw [← fr]; exact hx), fun h => hfl (by rw [← St.finish_flushed hf]; exact h)⟩
  unfold lift
  rw [h1]
  simp only [hca, ite_true, hf, Option.map_some]

/-! ## The one-instruction tier -/

theorem codeSpan_one (p : Word) : codeSpan #[p] = (p, 4) := by
  simp [codeSpan]

theorem mem_outputsOf {σ : St} {r : Reg} {j : Nat} {m : Word} (h : σ.rd r = .reg j m) :
    j ∈ outputsOf σ := by
  simp only [outputsOf, List.mem_append, Array.mem_toList_iff, List.mem_eraseDups]
  exact .inr (.inl (.inl (.inl (List.mem_flatMap.2 ⟨r, List.mem_finRange r, by simp [symOut, h]⟩))))

theorem mem_outputsOf_log {σ : St} {e : Rec Sym} (he : e ∈ σ.log) {j : Nat} {m : Word}
    (h : e.y = .reg j m) : j ∈ outputsOf σ := by
  simp only [outputsOf, List.mem_append, Array.mem_toList_iff, List.mem_eraseDups]
  exact .inr (.inl (.inl (.inr (List.mem_flatMap.2 ⟨e, he, by simp [symOut, h]⟩))))

/-- A port access's key and written registers are among the program's outputs. -/
theorem mem_outputsOf_acc {σ : St} {x : PA} (hx : x ∈ σ.acc.toList) {j : Nat}
    (hj : j = x.key ∨ x.wr = some j) : j ∈ outputsOf σ := by
  simp only [outputsOf, List.mem_append, Array.mem_toList_iff, List.mem_eraseDups]
  refine .inr (.inr (List.mem_flatMap.2 ⟨x, hx, ?_⟩))
  rcases hj with rfl | hj
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (by simp [hj])

/-- A branch's meaning has no address term but its target, which reads no register. -/
theorem addrRegs_branch {i : Instr} (hb : isBranch i = true) : (sem i).addrRegs = [] := by
  cases i with
  | utype op => cases op <;> simp [isBranch, semAt] at hb
  | _ => simp_all [isBranch, semAt, Sem.addrRegs, Term.regs, Term.pcPlus]

theorem addrRegs_reads {m : Sem} {r : Reg} (h : r ∈ m.addrRegs) : r ∈ m.readRegs := by
  unfold Sem.addrRegs at h
  unfold Sem.readRegs
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · split at h
      · rename_i op a hw
        exact List.mem_flatMap.2 ⟨.load op a, by simp [Sem.terms, hw], by simpa [Term.regs] using h⟩
      · cases h
    · split at h
      · rename_i w a v hs
        exact List.mem_flatMap.2 ⟨a, by simp [Sem.terms, hs], h⟩
      · cases h
  · split at h
    · rename_i t hn
      exact List.mem_flatMap.2 ⟨t, by simp [Sem.terms, hn], h⟩
    · rename_i op a b t hn
      exact List.mem_flatMap.2 ⟨t, by simp [Sem.terms, hn], h⟩
    · cases h

/-! ## What `operandsOk` gives for loads, stores and port accesses -/

theorem portOk_parts {e : Elf} {A : AState} {m : Sem} {a : Term} {n : Nat} (h : portOk e A m a n = true) :
    m.next = .fall ∧ codeRo e A.pc = true ∧ (∀ r ∈ A.log, carryOk e A r = true) ∧
      ∃ r c, a.addrBase = some (r, c) ∧ (c &&& 7).toNat + n ≤ 8 := by
  unfold portOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rcases hb : a.addrBase with _ | ⟨r, c⟩ <;> rw [hb] at h4
  · simp at h4
  · exact ⟨r, c, rfl, by simpa using h4⟩

/-- A load whose operands `operandsOk` accepts: at a constant address whose bytes the abstract state
knows or links, or a port access. -/
theorem load_cases {e : Elf} {A : AState} {i : Instr} (hop : operandsOk e A i = true) {rd : Reg} {op : LOp}
    {a : Term} (hw : (sem i).write = some (rd, .load op a)) :
    (loadPort e A i = false ∧ ∃ x, a.cval A.konst A.pc = some x ∧
        (bytesKnown e A x op.width.bytes = true ∨ (A.inputAt e x op.width.bytes).isSome = true)) ∨
      (loadPort e A i = true ∧ portOk e A (sem i) a op.width.bytes = true ∧
        ∀ x, a.cval A.konst A.pc = some x →
          bytesKnown e A x op.width.bytes = false ∧ (A.inputAt e x op.width.bytes).isSome = false) := by
  simp only [operandsOk, Bool.and_eq_true] at hop
  obtain ⟨⟨-, hl⟩, -⟩ := hop
  simp only [hw] at hl
  unfold loadPort
  simp only [hw]
  rcases hx : a.cval A.konst A.pc with _ | x <;> simp only [hx] at hl
  · exact .inr ⟨rfl, hl, fun _ h => by cases h⟩
  · by_cases hk : (bytesKnown e A x op.width.bytes || (A.inputAt e x op.width.bytes).isSome) = true
    · refine .inl ⟨by simp [hk], x, rfl, by simpa using hk⟩
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hk
      simp only [hk, Bool.or_false, Bool.false_or] at hl
      refine .inr ⟨by simp [hk], hl, fun y hy => ?_⟩
      cases hy
      exact hk

/-- A store whose operands `operandsOk` accepts: at a constant address missing the instruction, or
a port access of a meaning that writes no register. -/
theorem store_cases {e : Elf} {A : AState} {i : Instr} (hop : operandsOk e A i = true) {w : SWidth}
    {a v : Term} (hs : (sem i).store = some (w, a, v)) :
    (storePort A i = false ∧ ∃ x, a.cval A.konst A.pc = some x ∧
        (⟨x, w, ()⟩ : Rec Unit).overlaps A.pc 4 = false) ∨
      (storePort A i = true ∧ a.cval A.konst A.pc = none ∧ (sem i).write = none ∧
        portOk e A (sem i) a w.bytes = true) := by
  simp only [operandsOk, Bool.and_eq_true] at hop
  obtain ⟨-, hst⟩ := hop
  simp only [hs] at hst
  unfold storePort
  simp only [hs]
  rcases hx : a.cval A.konst A.pc with _ | x <;> simp only [hx] at hst
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hst
    exact .inr ⟨rfl, rfl, hst.1, hst.2⟩
  · exact .inl ⟨rfl, x, rfl, by simpa using hst⟩

theorem loadPort_write {e : Elf} {A : AState} {i : Instr} (h : loadPort e A i = true) :
    ∃ rd op a, (sem i).write = some (rd, .load op a) := by
  unfold loadPort at h
  split at h
  · rename_i rd op a hw; exact ⟨rd, op, a, hw⟩
  · cases h

theorem storePort_store {A : AState} {i : Instr} (h : storePort A i = true) :
    ∃ w a v, (sem i).store = some (w, a, v) := by
  unfold storePort at h
  split at h
  · rename_i w a v hs; exact ⟨w, a, v, hs⟩
  · cases h

/-- A port access falls through, its instruction's bytes are non-writable, and every store record of
the abstract state can be carried into the port. -/
theorem port_facts {e : Elf} {A : AState} {i : Instr} (hop : operandsOk e A i = true)
    (hp : portAccess e A i = true) :
    (sem i).next = .fall ∧ codeRo e A.pc = true ∧ ∀ r ∈ A.log, carryOk e A r = true := by
  simp only [portAccess, Bool.or_eq_true] at hp
  rcases hp with hp | hp
  · obtain ⟨rd, op, a, hw⟩ := loadPort_write hp
    rcases load_cases hop hw with ⟨h0, -⟩ | ⟨-, hpo, -⟩
    · rw [hp] at h0; cases h0
    · exact (portOk_parts hpo).imp id fun h => ⟨h.1, h.2.1⟩
  · obtain ⟨w, a, v, hs⟩ := storePort_store hp
    rcases store_cases hop hs with ⟨h0, -⟩ | ⟨-, -, -, hpo⟩
    · rw [hp] at h0; cases h0
    · exact (portOk_parts hpo).imp id fun h => ⟨h.1, h.2.1⟩

theorem cval_addr {κ : Reg → Option Word} {pc : Word} {imm : BitVec 12} {r : Reg} :
    (Term.un (.i .addi imm) (.reg r)).cval κ pc = (κ r).map (· + imm.signExtend 64) := rfl

theorem romAll_step {e : Elf} {A : AState} {i : Instr} {d : Bool} (v : Word) (n : Nat) :
    romAll (stepCfg e A i d) v n = bytesKnown e A v n := by
  simp only [romAll, bytesKnown, stepCfg_rom]

/-- **The one-instruction tier's `next` is defined at every abstract state whose pc holds a
covered instruction with operands the abstract state names.** For every ELF, public output,
abstract state `A`, instance number `k` and direction `d`: if the code at `A.pc` decodes to `i`,
`covers i`, `A.pc` is aligned, no store of `A` shares a byte with the instruction, the
instruction's bytes are non-writable once a port access was made (`AState.check` reads it), the
output written so far fits the public output, and `operandsOk e A i`, then `stepNext` gives the next
abstract state and the instance. For a port access (`portAccess`) `operandsOk` asks, through
`portOk`: the instruction falls through, its bytes are non-writable, every store record of `A` lies
inside one cell of writable bytes and has its entry bytes known or linked (`carryOk`), and the
access lies inside its cell at the offset its immediate gives. -/
theorem stepNext_some {e : Elf} {pub : List (BitVec 8)} {A : AState} {i : Instr}
    (hdec : decode (e.codeWord A.pc) = some i) (hc : covers i = true) (hal : aligned4 A.pc = true)
    (hcode : A.log.all (fun r => !r.overlaps A.pc 4) = true) (hcro : (A.acc.isEmpty || codeRo e A.pc) = true)
    (hout : A.outLen ≤ pub.length) (hop : operandsOk e A i = true) (k : Nat) (d : Bool) :
    ∃ r, stepNext e pub A k d = some r := by
  let cfg := stepCfg e A i d
  let σ1 : St := { St.start cfg A.pc with pcs := #[A.pc] }
  have hs1 : Start cfg A.pc σ1 :=
    ⟨rfl, rfl, rfl, rfl, fun x hx => by have : x ∈ ([] : List Word) := hx; simp at this, rfl,
      fun r => start_noOff cfg A.pc r⟩
  have hop' := hop
  simp only [operandsOk, Bool.and_eq_true] at hop'
  obtain ⟨⟨hopj, -⟩, -⟩ := hop'
  have hnb : isBranch i = false → stepDir A i d = [] := by
    intro hb
    unfold isBranch at hb
    unfold stepDir
    split
    · rename_i h; rw [h] at hb; cases hb
    · rfl
  have hlift := hc
  simp only [covers, Sem.liftable, Bool.and_eq_true] at hlift
  have hcarry : portAccess e A i = true → cfg.carry = A.log.map fun r => (r.a, r.w) := fun hp => by
    show (if portAccess e A i then _ else _) = _
    rw [ite_eq_left hp]
  have hnport : portAccess e A i = true → cfg.nport = A.log.length + 1 := fun hp => by
    show (if portAccess e A i then _ else _) = _
    rw [ite_eq_left hp]
  -- the instruction lifts from a start state with the start's registers
  have hstep : ∀ σ, Start cfg A.pc σ → σ.regs = σ1.regs →
      ((σ.flushed = false ∧ portAccess e A i = false) ∨
        (portAccess e A i = true ∧ σ.flushed = true ∧ σ.acc.size < cfg.nport)) →
      StepOk cfg A.pc σ (sem i) A.konst (stepDir A i d) := by
    intro σ hs hreg hmode
    have hrd : ∀ r, σ.rd r = (St.start cfg A.pc).rd r := fun r => by simp only [St.rd, hreg]; rfl
    refine ⟨hs, hc, fun r hr => by rw [hrd]; exact start_plain hr A.pc, fun r hr c hk => ?_, fun t ht => ?_,
      fun rd op a hw => ?_, fun w a v hst => ?_, fun hnbr => hnb ?_, fun op ra rb t hn => ?_⟩
    · -- address registers hold the abstract state's constants
      have hb : isBranch i = false := by
        cases hbr : isBranch i
        · rfl
        · rw [addrRegs_branch hbr] at hr; cases hr
      have hkc : A.reg r = .const c := by
        unfold AState.konst at hk
        split at hk
        · rename_i c' hc'; simp only [Option.some.injEq] at hk; rw [hc', hk]
        · cases hk
      rw [hrd]
      exact start_const hb (addrRegs_reads hr) hkc A.pc
    · rcases ht with hn | ⟨op, a, b, hn⟩ <;> simp only [hn] at hopj <;>
        obtain ⟨v, hv, hal'⟩ := (Option.any_eq_true _ _).1 hopj <;> exact ⟨v, hv, hal'⟩
    · rcases load_cases hop hw with ⟨hlp, x, hx, hk⟩ | ⟨hlp, hpo, -⟩
      · rcases hmode with ⟨hfl, -⟩ | ⟨hpa, -, -⟩
        · refine .inl ⟨x, hx, hfl, ?_⟩
          rw [romAll_step]
          by_cases hb : bytesKnown e A x op.width.bytes = true
          · exact .inl hb
          · refine .inr ?_
            obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hk.resolve_left hb)
            refine inputAt_of_mem (m := m) ?_ (AState.inputAt_spec (bytes_le8 _) hm).2
            show Src.mem m ∈ stepSrcs e A i
            refine List.mem_append_left _ (List.mem_append_right _ ?_)
            simp [loadAddr, hw, hx, hm, show bytesKnown e A x op.width.bytes = false by simpa using hb]
        · -- a port access that is a store writes no register
          simp only [portAccess, hlp, Bool.false_or] at hpa
          obtain ⟨w, a', v, hst⟩ := storePort_store hpa
          rcases store_cases hop hst with ⟨h0, -⟩ | ⟨-, -, hw0, -⟩
          · rw [hpa] at h0; cases h0
          · rw [hw0] at hw; cases hw
      · obtain ⟨-, -, -, r, c, hab, hcell⟩ := portOk_parts hpo
        rcases hmode with ⟨-, hpa⟩ | ⟨-, hfl, hacc⟩
        · simp [portAccess, hlp] at hpa
        · exact .inr ⟨r, c, hab, hfl, hacc, hcell⟩
    · rcases store_cases hop hst with ⟨-, x, hx, hov⟩ | ⟨hsp, hx, hw0, hpo⟩
      · exact .inl ⟨x, hx, hov⟩
      · obtain ⟨hnx, -, -, r, c, hab, hcell⟩ := portOk_parts hpo
        obtain ⟨imm, rfl, rfl⟩ := Term.addrBase_some hab
        have hkr : A.konst r = none := by
          rw [cval_addr] at hx
          simpa using hx
        have hrr : r ∈ instrReads i :=
          addrRegs_reads (by simp [Sem.addrRegs, hst, Term.regs])
        obtain ⟨j, hj⟩ := start_reg (e := e) (A := A) (d := d) hrr hkr A.pc
        rcases hmode with ⟨-, hpa⟩ | ⟨-, hfl, hacc⟩
        · simp [portAccess, hsp] at hpa
        · exact .inr ⟨r, _, j, ones, rfl, by rw [hrd]; exact hj, hw0, hnx, hfl, hacc, hcell⟩
    · unfold isBranch
      split
      · rename_i op a b t hn; exact absurd hn (hnbr op a b t)
      · rfl
    · have hb : isBranch i = true := by unfold isBranch; rw [hn]
      have hd : stepDir A i d = [match (Term.reg ra).cval zeroK A.pc, (Term.reg rb).cval zeroK A.pc with
          | some x, some y => op.cond x y
          | _, _ => d] := by
        unfold stepDir; rw [hn]
      refine ⟨_, hd, ?_⟩
      have hra : ra ∈ instrReads i := by simp [instrReads, Sem.readRegs, Sem.terms, hn, Term.regs]
      have hrb : rb ∈ instrReads i := by simp [instrReads, Sem.readRegs, Sem.terms, hn, Term.regs]
      have h0 : ∀ r : Reg, r = 0 → σ.rd r = .const 0 := fun r h => by subst h; rfl
      by_cases h1 : ra = 0
      · by_cases h2 : rb = 0
        · refine .inr ⟨0, 0, h0 ra h1, h0 rb h2, ?_⟩
          simp [Term.cval, zeroK, h1, h2]
        · obtain ⟨j, hj⟩ := start_branch (e := e) (A := A) (d := d) hb hrb h2 A.pc
          exact .inl (.inr ⟨j, ones, by rw [hrd]; exact hj⟩)
      · obtain ⟨j, hj⟩ := start_branch (e := e) (A := A) (d := d) hb hra h1 A.pc
        exact .inl (.inl ⟨j, ones, by rw [hrd]; exact hj⟩)
  -- the lifter's region, directly or after the flush
  have hcore : StepRes cfg A.pc (portAccess e A i = true) (liftCore cfg σ1 4 i (stepDir A i d)) ∨
      (liftCore cfg σ1 4 i (stepDir A i d) = none ∧ 0 < cfg.nport ∧
        ∃ σF, σ1.flush cfg = some σF ∧
          StepRes cfg A.pc (portAccess e A i = true) (liftCore cfg σF 4 i (stepDir A i d))) := by
    cases hpa : portAccess e A i
    · exact .inl (liftSem_step (hstep σ1 hs1 rfl (.inl ⟨rfl, hpa⟩)) fun h => by cases h)
    · obtain ⟨hnx, -, hcok⟩ := port_facts hop hpa
      have hnb' : isBranch i = false := by unfold isBranch; rw [hnx]
      -- the first attempt, before the flush, makes no port access and so fails
      have hnone : liftCore cfg σ1 4 i (stepDir A i d) = none := by
        unfold liftCore St.liftSem
        rw [hnx, divWrite_none (by simp only [Sem.liftable, Bool.and_eq_true]; exact hlift)]
        dsimp only
        by_cases hlp : loadPort e A i = true
        · obtain ⟨rd, op, a, hw⟩ := loadPort_write hlp
          rcases load_cases hop hw with ⟨h0, -⟩ | ⟨-, hpo, hnk⟩
          · rw [hlp] at h0; cases h0
          obtain ⟨-, -, -, r, c, hab, -⟩ := portOk_parts hpo
          obtain ⟨imm, rfl, rfl⟩ := Term.addrBase_some hab
          have hrr : r ∈ instrReads i :=
            addrRegs_reads (by simp [Sem.addrRegs, hw, Term.regs])
          have hsym : Term.sym cfg (.load op (.un (.i .addi imm) (.reg r))) σ1 = none := by
            rw [load_sym, addrSym_base, Option.bind_some]
            dsimp only
            rcases hkr : A.konst r with _ | x
            · obtain ⟨j, hj⟩ := start_reg (e := e) (A := A) (d := d) hrr hkr A.pc
              rw [show σ1.rd r = .reg j ones from hj]
              exact portLoad_none rfl _ _ _
            · have hcx : A.reg r = .const x := by
                unfold AState.konst at hkr
                split at hkr
                · rename_i c' hc'; simp only [Option.some.injEq] at hkr; rw [hc', hkr]
                · cases hkr
              rw [show σ1.rd r = .const x from start_const hnb' hrr hcx A.pc]
              dsimp only
              obtain ⟨hbk, hsrc⟩ := hnk (x + imm.signExtend 64) (by rw [cval_addr, hkr]; rfl)
              have hnot : cfg.inputAt (x + imm.signExtend 64) op.width.bytes = none := by
                rcases hin : cfg.inputAt (x + imm.signExtend 64) op.width.bytes with _ | m
                · rfl
                exfalso
                obtain ⟨hm, hcov⟩ := inputAt_spec hin
                replace hm : Src.mem m ∈ stepSrcs e A i := hm
                simp only [stepSrcs, List.mem_append] at hm
                rcases hm with (hm | hm) | hm
                · obtain ⟨_, -, h'⟩ := List.mem_map.1 hm; cases h'
                · have hsrc' : A.inputAt e (x + imm.signExtend 64) op.width.bytes = none := by
                    simpa using hsrc
                  simp [loadAddr, hw, cval_addr, hkr, hsrc'] at hm
                · rw [ite_eq_left hpa] at hm
                  obtain ⟨r', hr', heq⟩ := List.mem_map.1 hm
                  obtain ⟨hr', hbr⟩ := List.mem_filter.1 hr'
                  have := hcok r' hr'
                  simp only [carryOk, Bool.and_eq_true, Bool.or_eq_true] at this
                  simp only [Src.mem.injEq] at heq
                  rcases this.2 with h' | h'
                  · rw [h'] at hbr; cases hbr
                  · exact AState.inputAt_none hsrc hr' h' (by rw [heq]; exact hcov)
              rw [bytesAt_unflushed_none rfl rfl (by rw [romAll_step]; exact hbk) hnot]
              exact portLoad_none rfl _ _ _
          simp only [St.effects, St.writeSym, hw, hsym, Option.map_none, Option.bind_none]
        · have hsp : storePort A i = true := by simpa [portAccess, hlp] using hpa
          obtain ⟨w, a, v, hst⟩ := storePort_store hsp
          rcases store_cases hop hst with ⟨h0, -⟩ | ⟨-, hx, hw0, hpo⟩
          · rw [hsp] at h0; cases h0
          obtain ⟨-, -, -, r, c, hab, -⟩ := portOk_parts hpo
          obtain ⟨imm, rfl, rfl⟩ := Term.addrBase_some hab
          have hkr : A.konst r = none := by rw [cval_addr] at hx; simpa using hx
          have hrr : r ∈ instrReads i := addrRegs_reads (by simp [Sem.addrRegs, hst, Term.regs])
          obtain ⟨j, hj⟩ := start_reg (e := e) (A := A) (d := d) hrr hkr A.pc
          have hvt : v ∈ (sem i).terms := by simp [Sem.terms, hst]
          have hvl : v.total = true := by
            have := hlift.1.2
            simp only [hst, Bool.and_eq_true] at this
            exact this.2
          obtain ⟨b', y, hy, -⟩ := Term.sym_plain cfg v σ1 hvl fun r hr => start_plain
            (mem_readRegs_of hvt hr) A.pc
          simp only [St.effects, St.writeSym, hw0, Option.bind_some, St.storeSym, hst, addrSym_base,
            show σ1.rd r = .reg j ones from hj, hy, Option.map_some, St.storeAct,
            portStore_none (σ := { σ1 with b := b' }) rfl, Option.map_none]
      have hcr : ∀ p ∈ cfg.carry, CarryReady cfg p := by
        rw [hcarry hpa]
        intro p hp
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
        have hok := hcok r hr
        simp only [carryOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hcell, hfree⟩, hlink⟩ := hok
        refine ⟨?_, hcell, ?_⟩
        · rw [romAll_step]
          by_cases hb : bytesKnown e A r.a r.w.bytes = true
          · exact .inl hb
          · refine .inr ?_
            show Src.mem r.a ∈ stepSrcs e A i
            refine List.mem_append_right _ ?_
            rw [ite_eq_left hpa]
            exact List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simpa using hb⟩, rfl⟩
        · simp only [cellFree, List.all_eq_true] at hfree ⊢
          intro j hj
          have := hfree j hj
          show (!(e.romByte _).isSome) = true
          simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using this
      obtain ⟨σF, hfl, hsF, hrF, hflF, haccF⟩ := flush_some hs1 rfl hcr (by
        rw [hnport hpa, hcarry hpa, List.length_map]; show 0 + _ < _; omega)
      exact .inr ⟨hnone, by rw [hnport hpa]; omega, σF, hfl,
        liftSem_step (hstep σF hsF hrF (.inr ⟨hpa, hflF, haccF⟩)) fun _ => rfl⟩
  have hro : portAccess e A i = true → (List.range 4).all (fun j => cfg.ro (A.pc + BitVec.ofNat 64 j)) = true :=
    fun hp => (port_facts hop hp).2.1
  obtain ⟨L, hL, hpcs, hos, hrm, hflL⟩ := lift_step hal (by exact hdec) hnb hcore hro
  obtain ⟨hprog, hrd, hlog, -⟩ := lift_prog hL
  -- the receiver's checks of the one instance
  have hchk : A.check e cfg L.flat (stepSeg e A i d).pc = true := by
    unfold AState.check
    simp only [Lifted.flat, hpcs, codeSpan_one]
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true]
    refine ⟨⟨⟨⟨⟨rfl, fun p hp => stepKnown_const A i p hp⟩, fun r hr => ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa using List.all_eq_true.1 hcode r hr
    · rw [← Array.all_toList, List.all_eq_true]
      intro x hx
      have hx' : x ∈ L.fin.roms.toList := by simpa [List.mem_eraseDups] using hx
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hrm x hx', (stepCfg_rom x).symm⟩
    · simp only [Bool.or_eq_true, List.isEmpty_iff] at hcro
      rcases hcro with h | h
      · exact .inl (by simp [h])
      · exact .inr (by simpa [codeRo] using h)
    · cases hf : L.fin.flushed
      · exact .inl rfl
      · refine .inr fun r hr => ⟨(r.a, r.w), ?_, by simp [carries]⟩
        rw [hcarry (hflL hf)]
        exact List.mem_map.2 ⟨r, hr, rfl⟩
  have hlinks : ∃ ls, A.links e (stepSeg e A i d).srcs = some ls := by
    have hall : (stepSeg e A i d).srcs.all (fun x => (A.srcOf e x).isSome) = true := by
      simp only [stepSeg, stepSrcs, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨fun r _ => rfl, ?_⟩, ?_⟩
      · intro x hx
        split at hx
        · split at hx
          · cases hx
          · rename_i hn
            obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
            exact (AState.inputAt_spec (bytes_le8 _) (Option.mem_toList.1 hm)).1
        · cases hx
      · intro x hx
        split at hx
        · rename_i hpa
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
          obtain ⟨hr, hb⟩ := List.mem_filter.1 hr
          have hok := (port_facts hop hpa).2.2 r hr
          simp only [carryOk, Bool.and_eq_true, Bool.or_eq_true] at hok
          exact hok.2.resolve_left (by simpa using hb)
        · cases hx
    exact ⟨_, by unfold AState.links; simp only [hall, ↓reduceIte]; rfl⟩
  have hpins : ∃ ps, A.pins L.flat pub = some ps := by
    have h0 : L.flat.fin.out.size = 0 := hos
    have h0' : L.flat.fin.out.toList = [] := by
      rw [Array.eq_empty_of_size_eq_zero h0]
    unfold AState.pins
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rename_i h
      exfalso
      apply h
      simp only [h0, h0', Nat.add_zero, List.zipIdx_nil, List.all_nil, Bool.and_true, decide_eq_true_eq]
      exact hout
  have hnext : ∃ A', A.next L.flat k = some A' := by
    have hsym : ∀ y : Sym, y.isOff = false → (∀ j m, y = .reg j m → j ∈ L.prog.outputs) →
        (symA L.flat k A y).isSome = true := by
      intro y hy hj
      cases y with
      | const c => rfl
      | reg j m =>
        have := hj j m rfl
        simp only [symA]
        simp only [show j ∈ L.flat.prog.outputs from this, ↓reduceIte, Option.isSome_some]
      | init r => rfl
      | off => cases hy
    have hcond : ((List.finRange 32).all (fun r => (symA L.flat k A (L.flat.fin.rd r)).isSome) &&
        L.flat.fin.log.all (fun r => (symA L.flat k A r.y).isSome) &&
        L.flat.fin.acc.all (fun x => L.flat.prog.outputs.contains x.key &&
          x.wr.all L.flat.prog.outputs.contains)) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨fun r _ => ?_, fun r hr => ?_⟩, ?_⟩
      · rw [flat_rd]
        exact hsym _ (hrd r) fun j m h => by rw [hprog]; exact mem_outputsOf h
      · have hr' : r ∈ L.fin.log := hr
        exact hsym _ (hlog r hr') fun j m h => by rw [hprog]; exact mem_outputsOf_log hr' h
      · rw [← Array.all_toList, List.all_eq_true]
        intro x hx
        have hx' : x ∈ L.fin.acc.toList := hx
        show (L.prog.outputs.contains x.key && x.wr.all L.prog.outputs.contains) = true
        rw [hprog]
        simp only [Bool.and_eq_true, List.contains_iff_mem]
        refine ⟨mem_outputsOf_acc hx' (.inl rfl), ?_⟩
        cases hw : x.wr with
        | none => rfl
        | some j => simpa [List.contains_iff_mem] using mem_outputsOf_acc hx' (.inr hw)
    exact ⟨_, by unfold AState.next; simp only [hcond, ↓reduceIte]; rfl⟩
  obtain ⟨ls, hls⟩ := hlinks
  obtain ⟨ps, hps⟩ := hpins
  obtain ⟨A', hA'⟩ := hnext
  refine ⟨(A', [⟨(L.flat.prog, (stepSeg e A i d).nport), ls, ps⟩]), ?_⟩
  unfold stepNext
  rw [hdec]
  show segNext e pub A k (stepSeg e A i d) = _
  unfold segNext
  simp only
  rw [show lift (segCfg e A (stepSeg e A i d)) (stepSeg e A i d).pc (stepSeg e A i d).n
    (stepSeg e A i d).dirs = some L from hL]
  show expandReps e pub (stepSeg e A i d) (segCfg e A (stepSeg e A i d)) L.flat (0 + 1) k A = _
  rw [expandReps]
  simp only [show A.check e (segCfg e A (stepSeg e A i d)) L.flat (stepSeg e A i d).pc = true from hchk,
    ↓reduceIte]
  rw [hls, hps, hA']
  rfl

/-- **The one-instruction tier**, over the lifted programs' relation: a region is the direction of
the instruction at the abstract state's pc if it is a conditional branch; `next` is `stepNext`, and
`sound` is the segment tier's at the segment `stepSeg` computes. -/
def stepLiftTier {e : Elf} (he : e.imageOk = true) (pub : List (BitVec 8)) :
    Tier Leads (iface e pub) (Prog 64 × Nat) progRel where
  Region := Bool
  next := stepNext e pub
  sound := by
    intro A k d A' xs hn W s hok hd
    unfold stepNext at hn
    split at hn
    · exact (liftTier he pub).sound A k _ A' xs hn W s hok hd
    · cases hn

/-- The one-instruction tier over the library of lifted programs' templates. -/
def stepTier {e : Elf} (he : e.imageOk = true) (pub : List (BitVec 8)) {R : Rels} (hR : ArxRel R) :
    Tier Leads (iface e pub) (Prog 64 × Nat) (libRel R arxLib) :=
  (stepLiftTier he pub).mono (progRel_of_arx hR)

/-- `stepNext_some` for the tier's `next`. -/
theorem stepTier_next_some {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {R : Rels}
    (hR : ArxRel R) {A : AState} {i : Instr} (hdec : decode (e.codeWord A.pc) = some i)
    (hc : covers i = true) (hal : aligned4 A.pc = true)
    (hcode : A.log.all (fun r => !r.overlaps A.pc 4) = true) (hcro : (A.acc.isEmpty || codeRo e A.pc) = true)
    (hout : A.outLen ≤ pub.length) (hop : operandsOk e A i = true) (k : Nat) (d : Bool) :
    ∃ r, (stepTier he pub hR).next A k d = some r :=
  stepNext_some hdec hc hal hcode hcro hout hop k d

/-- **Segments and single instructions in one plan.** A region is a segment or one instruction;
each keeps its templates (`arxLib` on both sides). -/
def mixedTier {e : Elf} (he : e.imageOk = true) (pub : List (BitVec 8)) {R : Rels} (hR : ArxRel R) :
    Tier Leads (iface e pub) (Prog 64 × Nat ⊕ Prog 64 × Nat) (libRel R (Sum.elim arxLib arxLib)) :=
  Tier.sumLib (segTier he pub hR) (stepTier he pub hR)

/-- **What a receiver of a whole RISC-V proof planned by segments and single instructions
establishes.** `tier_received` at `mixedTier`: the proof's key is `rvKey` of the instances the
mixed tier expands. Who discharges the hypotheses: as for `whole_received` (`hR` the node's `ArxCo`
prover, `hn` `nodes_bin320` or `nodes_bin192`, `hM` its rule for the call `rvmem`). -/
theorem mixed_received {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {R : Rels}
    (hR : ArxRel R) {F : Dsig.BinField.ChallengeField} {node : Nat → F.E} (hn : Nodes F node) (hM : MemAccepted F node R e)
    {Proof Pt Val : Type} {Bad : Prop} {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k io π, check io π (wiring k (point io π)) → Bad ∨ k.proves R io)
    {weight : AState × List (Seg ⊕ Bool) → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v →
      ∃ K, (((mixedTier he pub hR).expand c.1 0 c.2).bind (rvKey e (Sum.elim arxLib arxLib))) = some K ∧
        wiring K x = v)
    {plan : List (Seg ⊕ Bool)} {io : List Word} {π : Proof} {v : Val}
    (hval : weight (AState.init e, plan) (point io π) = some v) (hcheck : check io π v)
    {Af : AState} {insts : List (Inst (Prog 64 × Nat ⊕ Prog 64 × Nat))}
    (hx : (mixedTier he pub hR).expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e pub = true) :
    Bad ∨ ∃ N, (run N (e.initState [])).2.status = .halted 0 ∧ (run N (e.initState [])).2.output = pub :=
  tier_received he (memRel_of_accepted hn hM) (mixedTier he pub hR) sound hw hval hcheck hx hex

#assert_std_axioms St.finish_some St.forceRegs_spec St.forceLog_spec St.finish_flushed Term.sym_plain
  Term.sym_cval portLoad_some portStore_some flush_some writeSym_step storeSym_step liftSem_step
  liftInstr_step lift_step load_cases store_cases port_facts stepNext_some stepLiftTier stepTier
  stepTier_next_some mixedTier mixed_received


/-! ## The tier on four instructions

`addi a0, a0, 1; sd a0, 8(sp); ld a1, 8(sp); mul a0, a0, a1` at `0x1000`, from the entry state
with `a0` the output word `0` of an earlier instance: the first three are instances `1`, `2` and
`3`, each reading the one before's output word (the store's value is its instance's output, and
the load reads that eight-byte store as its input word), and the product is instance `4`: both
operands are input words, which the multiplier reads whole, so its program is the `mul`, `mulhi`
pair. -/

/-- Little-endian bytes of instruction words. -/
def wordBytes (ws : List (BitVec 32)) : ByteArray :=
  ⟨(ws.flatMap fun w => (List.range 4).map fun j => (w.extractLsb' (8 * j) 8).toNat.toUInt8).toArray⟩

def stepExample : Elf :=
  ⟨true, 0x1000, [⟨0x1000, wordBytes [encode (.itype .addi 10 10 1), encode (.store .sd 2 10 8),
    encode (.load .ld 11 2 8), encode (.mul .mul 10 10 11)], 16, 5⟩]⟩

/-- The entry state with `a0` an earlier instance's output word. -/
def stepStart : AState :=
  { AState.init stepExample with regs := (AState.init stepExample).regs.set 10 (.out 0 0) }

/-- The three instances and the abstract state after them, or `none`. -/
def stepRun : Option (AState × List (Inst (Prog 64 × Nat))) := do
  let (A1, x1) ← stepNext stepExample [] stepStart 1 false
  let (A2, x2) ← stepNext stepExample [] A1 2 false
  let (A3, x3) ← stepNext stepExample [] A2 3 false
  pure (A3, x1 ++ x2 ++ x3)

#guard (stepRun.map fun r => r.2.length) == some 3
#guard (stepRun.map fun r => r.2.map (·.links)) == some [[.out 0 0], [.out 1 0], [.out 2 0]]
#guard (stepRun.map fun r => r.1.reg 11) == some (.out 3 0)
#guard ((stepRun.bind fun r => stepNext stepExample [] r.1 4 false).map fun r =>
  r.2.map fun x => (x.tmpl.1.ops.map fun o => match o with
    | .mul .. => 1 | .mulhi .. => 2 | .copy _ => 3 | _ => 0)) == some [[1, 2]]
#guard covers (.mul .mul 10 10 11) && covers (.mul .mulhu 10 10 11) && covers (.mulw .mulw 10 10 11) &&
  covers (.mul .mulh 10 10 11) && covers (.rtype .srl 10 10 11) && !covers (.mul .div 10 10 11)

/-! ## Port accesses on three instructions

`sd a0, 8(sp); ld a1, 0(a0); sd a1, 16(a0)` at `0x1000`, from the entry state with `a0` the output
word `0` of an earlier instance. The first store is at a constant address: a store record, no port
read. The load's address is not a constant: the region carries that record into the port (its
bytes are the record's value, linked as the eight bytes at `sp + 8`, like `a0` output `0` of
instance `1`) and makes its access, two port reads. The last store's address is not a constant
either; the log is empty after the flush, so it is one port read. Three accesses in all: the
carried record's cell, the load's and the last store's. -/

def portExample : Elf :=
  ⟨true, 0x1000, [⟨0x1000, wordBytes [encode (.store .sd 2 10 8), encode (.load .ld 11 10 0),
    encode (.store .sd 10 11 16)], 12, 5⟩]⟩

def portStart : AState :=
  { AState.init portExample with regs := (AState.init portExample).regs.set 10 (.out 0 0) }

/-- The three instances and the abstract state after them, or `none`. -/
def portRun : Option (AState × List (Inst (Prog 64 × Nat))) := do
  let (A1, x1) ← stepNext portExample [] portStart 1 false
  let (A2, x2) ← stepNext portExample [] A1 2 false
  let (A3, x3) ← stepNext portExample [] A2 3 false
  pure (A3, x1 ++ x2 ++ x3)

#guard (portRun.map fun r => r.2.map (·.tmpl.2)) == some [0, 2, 1]
#guard (portRun.map fun r => r.2.map (·.links)) == some [[.out 0 0], [.out 1 0, .out 1 0], [.out 2 0, .out 2 1]]
#guard (portRun.map fun r => (r.1.acc.map (·.key), r.1.log.length, r.1.reg 11)) ==
  some ([.out 2 2, .out 2 0, .out 3 2], 0, .out 3 1)
#guard portAccess portExample portStart (.load .ld 11 10 0) && !portAccess portExample portStart (.store .sd 2 10 8)

end RvLift.Arx

import RvLift.Arx.Tier

/-!
# The one-instruction tier

A plan whose lifter refuses one stretch of a run would lose the whole run. The one-instruction
tier is a second tier over the same interface (`iface`): a region is one instruction, the one at
the abstract state's pc, lifted by the same lifter (`lift`) as a region of length `1` whose input
words are read off the decoded instruction (`stepSeg`): every register it reads that the abstract
state holds as a constant is a known constant (except a conditional branch's operands, which are
input words, so its condition is a register the plan pins), every other register it reads is an
input word, and a load whose bytes the abstract state does not know as constants reads the eight
bytes at its address as an input word. A region carries the direction a conditional branch takes.
Its `sound` is the segment tier's, at the segment `stepSeg` computes (`stepLiftTier`).

Everything about the instruction is read off its meaning (`RvLift.Isa.sem`): `covers i` is
`(sem i).liftable` (every operator of its terms one the lifter takes, `Op1.total` / `Op2.total`; a
load only at a constant address; a branch on registers by `beq`, `bne`, `bltu` or `bgeu`), and
`operandsOk` asks that its address terms (load and store addresses, jump and branch targets) be
constants of the abstract state (`Term.cval`). `liftSem_step` is the lifter's step on every such
meaning, one proof from the operators' laws (`Op1.sym_plain`, `Op1.sym_const`, and the same for
`Op2`). `stepNext_some` says it at every abstract state: if the pc holds an instruction with `covers = true`, the pc is aligned, no store of
the abstract state covers the instruction, the output written so far fits the public output, and
the instruction's operands are ones the abstract state names (`operandsOk`: a jump target, a load's
or store's base register a constant, a load's bytes constants or one eight-byte store), then
`next` gives the next abstract state and the instance.

`covers` leaves out what the lifter has no ops for: the M extension (products, quotients,
remainders: `mul`, `mulw`), shifts by a register (`sll`, `srl`, `sra`, `sllw`, `srlw`, `sraw`),
signed comparisons (`slt`, `slti`, `blt`, `bge`), and `ecall` and `ebreak` (the exit call ends the
plan; `write` needs its arguments as constants and its bytes checked against the public output).
`operandsOk` leaves out a jump through a register that holds an output word (the abstract pc is a
constant), and a load or store whose address is not a constant the abstract state knows.

`mixedTier` is `Tier.sumLib segTier stepTier`: a plan may use a one-instruction region wherever the
lifter refuses a segment. `mixed_received` is `tier_received` at it.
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

theorem B.cond_ok (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true) {op : BOp}
    (hop : op = .beq ∨ op = .bne ∨ op = .bltu ∨ op = .bgeu) : POk (b.cond op x y) := by
  have hne : ∀ b : B, POk (b.ne x y) := fun b =>
    POk.bind (B.xor_ok b hx hy) fun p hp => B.ltu_ok p.1 rfl hp
  rcases hop with rfl | rfl | rfl | rfl
  · exact POk.bind (hne b) fun p hp => B.xor_ok p.1 hp rfl
  · exact hne b
  · exact B.ltu_ok b hx hy
  · exact POk.bind (B.ltu_ok b hx hy) fun p hp => B.xor_ok p.1 hp rfl

theorem B.dirCond_ok (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true) {op : BOp}
    (hop : op = .beq ∨ op = .bne ∨ op = .bltu ∨ op = .bgeu) (d : Bool) : POk (b.dirCond op x y d) := by
  unfold B.dirCond
  refine POk.bind (B.cond_ok b hx hy hop) fun p hp => ?_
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


/-! ## The lifter's state after one instruction -/

section frame
variable (σ : St) (rd : Reg) (b : B) (y : Sym) (pc' : Word)

@[simp] theorem St.wrTo_pend : (σ.wrTo rd b y pc').pend = σ.pend := by
  unfold St.wrTo St.set; split <;> rfl
@[simp] theorem St.wrTo_out : (σ.wrTo rd b y pc').out = σ.out := by
  unfold St.wrTo St.set; split <;> rfl
@[simp] theorem St.wrTo_pcs : (σ.wrTo rd b y pc').pcs = σ.pcs := by
  unfold St.wrTo St.set; split <;> rfl
@[simp] theorem St.wrTo_roms : (σ.wrTo rd b y pc').roms = σ.roms := by
  unfold St.wrTo St.set; split <;> rfl
@[simp] theorem St.wrTo_log : (σ.wrTo rd b y pc').log = σ.log := by
  unfold St.wrTo St.set; split <;> rfl
@[simp] theorem St.wr_eq : σ.wr rd b y = σ.wrTo rd b y (σ.pc + 4) := rfl

end frame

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
theorem St.lazy_frame {cfg : Cfg} {σ σ' : St} {i : Instr} {dirs dirs' : List Bool}
    (hno : ∀ r, (σ.rd r).isOff = false) (h : σ.lazy cfg i dirs = some (σ', dirs')) :
    (∀ op rs1 rs2 imm, i ≠ .branch op rs1 rs2 imm) ∧ dirs' = dirs ∧ σ'.pend = σ.pend ∧ σ'.out = σ.out ∧
      σ'.pcs = σ.pcs ∧ σ'.roms = σ.roms ∧ σ'.log = σ.log := by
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
  | .i op _ => op != .slti
  | _ => true

def _root_.RvLift.Isa.Op2.total : Op2 → Bool
  | .r op => op == .add || op == .sub || op == .xor || op == .or || op == .and || op == .sltu
  | .rw op => op == .addw || op == .subw
  | .m op => op == .mul || op == .mulhu
  | .mw op => op == .mulw

/-- A term of taken operators, without loads. -/
def _root_.RvLift.Isa.Term.total : Term → Bool
  | .reg _ | .pc | .imm _ => true
  | .un f a => f.total && a.total
  | .bin f a b => f.total && a.total && b.total
  | .load .. => false

/-- **A meaning the one-instruction tier lifts**: its written value a term of taken operators or a
load at one, its store's address and value such terms, and it falls through, jumps to such a
term, or branches on `beq`, `bne`, `bltu` or `bgeu` of two registers to such a term. -/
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
    | .branch op (.reg _) (.reg _) t =>
      (op == .beq || op == .bne || op == .bltu || op == .bgeu) && t.total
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

/-- The region's input words: each register it reads that is not a known constant, and for a load
whose bytes are not all constants the abstract state knows, the eight bytes at its address. -/
def stepSrcs (e : Elf) (A : AState) (i : Instr) : List Src :=
  ((readRegs i).filter fun r => !(stepKnown A i).any (·.1 == r)).map Src.reg ++
    match loadAddr A i with
    | some (op, a) => if bytesKnown e A a op.width.bytes then [] else [.mem a]
    | none => []

/-- The segment of the one instruction `i` at the abstract state's pc. -/
def stepSeg (e : Elf) (A : AState) (i : Instr) (d : Bool) : Seg :=
  { pc := A.pc, n := 1, dirs := stepDir A i d, reps := 1, srcs := stepSrcs e A i,
    known := stepKnown A i, drop := [] }

/-- **The one-instruction tier's `next`**: the instruction at the abstract state's pc, as the
segment `stepSeg` (lifted once, one instance). `none` when no instruction decodes there or the
lifter refuses it. -/
def stepNext (e : Elf) (pub : List (BitVec 8)) (A : AState) (k : Nat) (d : Bool) :
    Option (AState × List (Inst (Prog 64))) :=
  match decode (e.codeWord A.pc) with
  | some i => segNext e pub A k (stepSeg e A i d)
  | none => none

/-- The instruction's operands are ones the abstract state names: a jump's target is a constant
and aligned, a load's address is a constant whose bytes are constants or the value of one
eight-byte store, and a store's address is a constant whose bytes are not the instruction's. -/
def operandsOk (e : Elf) (A : AState) (i : Instr) : Bool :=
  (match (sem i).next with
    | .jump t | .branch _ _ _ t => (t.cval A.konst A.pc).any aligned4
    | _ => true) &&
  (match (sem i).write with
    | some (_, .load op a) => match a.cval A.konst A.pc with
      | some x => bytesKnown e A x op.width.bytes || (A.srcOf e (.mem x)).isSome
      | none => false
    | _ => true) &&
  (match (sem i).store with
    | some (w, a, _) => match a.cval A.konst A.pc with
      | some x => !(⟨x, w, ()⟩ : Rec Unit).overlaps A.pc 4
      | none => false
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
        refine List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨mem_readRegs hr h0, ?_⟩, rfl⟩)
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
    refine List.mem_append_left _ (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨mem_readRegs hr h0, ?_⟩, rfl⟩)
    simp [stepKnown, hb]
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

theorem B.dirCond_reg (b : B) {x y : Sym} (hx : x.plain = true) (hy : y.plain = true)
    (h : (∃ j m, x = .reg j m) ∨ ∃ j m, y = .reg j m) {op : BOp}
    (hop : op = .beq ∨ op = .bne ∨ op = .bltu ∨ op = .bgeu) (d : Bool) : RegRes (b.dirCond op x y d) := by
  have hc : RegRes (b.cond op x y) := by
    rcases hop with rfl | rfl | rfl | rfl
    · obtain ⟨b1, j, m, h1⟩ := B.ne_reg b hx hy h
      simp only [B.cond]
      rw [h1]
      exact RegRes.not1 ⟨b1, j, m, rfl⟩
    · exact B.ne_reg b hx hy h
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
    cases op <;> simp only [Op1.total, bne_self_eq_false, Bool.false_eq_true] at hf <;> simp only [Op1.sym]
    · exact B.add_ok b hx rfl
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
    cases op <;> simp [Op2.total] at hf <;> simp only [Op2.sym]
    · exact B.add_ok b hx hy
    · exact B.sub_ok b hx hy
    · exact B.ltu_ok b hx hy
    · exact B.xor_ok b hx hy
    · exact B.or_ok b hx hy
    · exact B.and_ok b hx hy
  | rw op =>
    cases op <;> simp [Op2.total] at hf <;> simp only [Op2.sym]
    · exact POk.bind (B.add_ok b hx hy) fun p hp => B.shlSar_ok _ hp 0 0
    · exact POk.bind (B.sub_ok b hx hy) fun p hp => B.shlSar_ok _ hp 0 0
  | m op =>
    cases op <;> simp [Op2.total] at hf <;> simp only [Op2.sym]
    · exact B.mul_ok b hx hy
    · exact B.mulhu_ok b hx hy
  | mw op =>
    cases op <;> simp [Op2.total] at hf
    simp only [Op2.sym]
    exact POk.bind (B.mul_ok b hx hy) fun p hp => B.shlSar_ok _ hp 0 0

/-- A machine state to read the operators' laws at. -/
def State.zero : State := ⟨0, fun _ => 0, fun _ => 0, [], [], .running⟩

/-- **A taken operator on constants folds** to the semantics' value, writing no op. The value is
`Op1.sym_res`'s. -/
theorem Op1.sym_const {f : Op1} (hf : f.total = true) (b : B) (x : Word) :
    f.sym b (.const x) = some (b, .const (f.eval x)) := by
  obtain ⟨c, hc⟩ : ∃ c, f.sym b (.const x) = some (b, .const c) := by
    cases f with
    | i op imm =>
      cases op <;> simp only [Op1.total, bne_self_eq_false, Bool.false_eq_true] at hf <;>
        simp [Op1.sym, B.add, B.xor, B.or, B.and, B.ltu]
    | s op sh => cases op <;> simp [Op1.sym, B.shl, B.shr, B.sar]
    | sw op sh => cases op <;> simp [Op1.sym, B.shlSar, B.shlShr] <;> split <;> simp
    | addiw imm => simp [Op1.sym, B.add, B.shlSar]
  have r := Op1.sym_res (s0 := State.zero) (inp := List.replicate b.nin 0) (by simp) hc trivial
  rw [hc]
  exact congrArg (fun c => some (b, Sym.const c)) r.2.2

theorem Op2.sym_const {f : Op2} (hf : f.total = true) (b : B) (x y : Word) :
    f.sym b (.const x) (.const y) = some (b, .const (f.eval x y)) := by
  obtain ⟨c, hc⟩ : ∃ c, f.sym b (.const x) (.const y) = some (b, .const c) := by
    cases f with
    | r op => cases op <;> simp [Op2.total] at hf <;> simp [Op2.sym, B.add, B.sub, B.xor, B.or, B.and, B.ltu]
    | rw op => cases op <;> simp [Op2.total] at hf <;> simp [Op2.sym, B.add, B.sub, B.shlSar]
    | m op => cases op <;> simp [Op2.total] at hf <;> simp [Op2.sym, B.mul, B.mulhu]
    | mw op => cases op <;> simp [Op2.total] at hf; simp [Op2.sym, B.mul, B.shlSar]
  have r := Op2.sym_res (s0 := State.zero) (inp := List.replicate b.nin 0) (by simp) hc trivial trivial
  rw [hc]
  exact congrArg (fun c => some (b, Sym.const c)) r.2.2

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
    obtain ⟨q, hq, hq2⟩ := Op1.sym_plain ht.1 b1 hx
    exact ⟨q.1, q.2, by simp only [Term.sym, h1, Option.bind_some, hq, Option.map_some] <;> rfl, hq2⟩
  | .bin f a c, σ, ht, hr => by
    simp only [Term.total, Bool.and_eq_true] at ht
    obtain ⟨b1, x, h1, hx⟩ := Term.sym_plain cfg a σ ht.1.2 fun r h => hr r (List.mem_append_left _ h)
    obtain ⟨b2, z, h2, hz⟩ := Term.sym_plain cfg c { σ with b := b1 } ht.2
      fun r h => hr r (List.mem_append_right _ h)
    obtain ⟨q, hq, hq2⟩ := Op2.sym_plain ht.1.1 b2 hx hz
    exact ⟨q.1, q.2, by simp only [Term.sym, h1, Option.bind_some, h2, hq, Option.map_some] <;> rfl, hq2⟩
  | .load .., _, ht, _ => by simp [Term.total] at ht

/-- A term of taken operators whose registers are constants folds to its constant value
(`Term.cval`), changing nothing. -/
theorem Term.sym_cval (cfg : Cfg) (κ : Reg → Option Word) : ∀ (t : Term) (σ : St) (v : Word),
    t.total = true → t.cval κ σ.pc = some v → (∀ r ∈ t.regs, ∀ c, κ r = some c → σ.rd r = .const c) →
    t.sym cfg σ = some (σ, .const v)
  | .reg r, σ, v, _, hv, hk => by
    simp only [Term.cval] at hv
    simp only [Term.sym, hk r (by simp [Term.regs]) v hv]
  | .pc, σ, v, _, hv, _ => by
    simp only [Term.cval, Option.some.injEq] at hv
    subst hv; rfl
  | .imm c, σ, v, _, hv, _ => by
    simp only [Term.cval, Option.some.injEq] at hv
    subst hv; rfl
  | .un f a, σ, v, ht, hv, hk => by
    simp only [Term.total, Bool.and_eq_true] at ht
    simp only [Term.cval] at hv
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hv
    have h1 := Term.sym_cval cfg κ a σ x ht.2 hx hk
    simp only [Term.sym, h1, Option.bind_some, Op1.sym_const ht.1, Option.map_some] <;> rfl
  | .bin f a c, σ, v, ht, hv, hk => by
    simp only [Term.total, Bool.and_eq_true] at ht
    simp only [Term.cval] at hv
    obtain ⟨x, hx, hv2⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hv2
    have h1 := Term.sym_cval cfg κ a σ x ht.1.2 hx fun r h => hk r (List.mem_append_left _ h)
    have h2 := Term.sym_cval cfg κ c σ y ht.2 hy fun r h => hk r (List.mem_append_right _ h)
    simp only [Term.sym, h1, Option.bind_some, h2, Op2.sym_const ht.1.1, Option.map_some] <;> rfl
  | .load .., _, _, ht, _, _ => by simp [Term.total] at ht

/-- A taken branch condition on two constants is the semantics' condition, writing no op. -/
theorem B.cond_const (b : B) {op : BOp} (hop : op = .beq ∨ op = .bne ∨ op = .bltu ∨ op = .bgeu)
    (x y : Word) : b.cond op (.const x) (.const y) = some (b, .const (bit (op.cond x y))) := by
  have h0 : ∀ z : Word, bit ((0 : Word).ult z) = bit (z != 0) := fun z => by rw [zero_ult]
  have h1 : ∀ c : Bool, bit c ^^^ (1 : Word) = bit (!c) := bit_xor_one
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [B.cond, B.ne, B.not1, B.xor, B.ltu, BOp.cond, bind, Option.bind, h0, xor_ne_zero, h1]
  · simp [bne]

/-- A branch on two constants along its condition's way has the condition register `1`. -/
theorem B.dirCond_const (b : B) {op : BOp} (hop : op = .beq ∨ op = .bne ∨ op = .bltu ∨ op = .bgeu)
    (x y : Word) : b.dirCond op (.const x) (.const y) (op.cond x y) = some (b, .const 1) := by
  unfold B.dirCond
  rw [B.cond_const b hop]
  cases op.cond x y <;> simp [B.not1, B.xor, bit]

/-- What a lifter's step must give for a one-instruction region: every direction used, no pending
condition, no output byte, the one fetched pc, read-only addresses the configuration knows, and
stores that miss the instruction. -/
def StepRes (cfg : Cfg) (pc : Word) (o : Option (St × List Bool)) : Prop :=
  ∃ σ, o = some (σ, []) ∧ σ.pend = [] ∧ σ.out.size = 0 ∧ σ.pcs = #[pc] ∧
    (∀ x ∈ σ.roms.toList, (cfg.rom x).isSome) ∧ ∀ r ∈ σ.log, r.overlaps pc 4 = false

/-- The lifter's state before the one instruction: nothing pending, written, read or stored, the
instruction's pc fetched, and no lazy sum. -/
structure Start (pc : Word) (σ : St) : Prop where
  atPc : σ.pc = pc
  pend : σ.pend = []
  out : σ.out = #[]
  pcs : σ.pcs = #[pc]
  roms : σ.roms = #[]
  log : σ.log = []
  noOff : ∀ r, (σ.rd r).isOff = false

/-- The lifter's state during the one instruction's terms: the start state with ops appended and
read-only addresses the configuration knows added. -/
structure Mid (cfg : Cfg) (σ0 σ : St) : Prop where
  regs : σ.regs = σ0.regs
  pc : σ.pc = σ0.pc
  log : σ.log = σ0.log
  pend : σ.pend = σ0.pend
  out : σ.out = σ0.out
  pcs : σ.pcs = σ0.pcs
  conds : σ.conds = σ0.conds
  roms : ∀ x ∈ σ.roms.toList, x ∈ σ0.roms.toList ∨ (cfg.rom x).isSome

theorem Mid.refl (cfg : Cfg) (σ : St) : Mid cfg σ σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .inl h⟩

theorem Mid.withB {cfg : Cfg} {σ0 σ : St} (h : Mid cfg σ0 σ) (b : B) : Mid cfg σ0 { σ with b := b } :=
  ⟨h.regs, h.pc, h.log, h.pend, h.out, h.pcs, h.conds, h.roms⟩

theorem Mid.rd {cfg : Cfg} {σ0 σ : St} (h : Mid cfg σ0 σ) (r : Reg) : σ.rd r = σ0.rd r := by
  simp only [St.rd, h.regs]

/-- The registers of the meaning's address terms: a load's, a store's address and a jump or
branch target. -/
def _root_.RvLift.Isa.Sem.addrRegs (m : Sem) : List Reg :=
  (match m.write with | some (_, .load _ a) => a.regs | _ => []) ++
  (match m.store with | some (_, a, _) => a.regs | none => []) ++
  match m.next with
  | .jump t | .branch _ _ _ t => t.regs
  | _ => []

/-- What a one-instruction region asks of its start state and of the abstract state's constants. -/
structure StepOk (cfg : Cfg) (pc : Word) (σ : St) (m : Sem) (κ : Reg → Option Word) (dirs : List Bool) :
    Prop where
  start : Start pc σ
  liftable : m.liftable = true
  plain : ∀ r ∈ m.readRegs, (σ.rd r).plain = true
  konst : ∀ r ∈ m.addrRegs, ∀ c, κ r = some c → σ.rd r = .const c
  jump : ∀ t, (m.next = .jump t ∨ ∃ op a b, m.next = .branch op a b t) →
    ∃ v, t.cval κ pc = some v ∧ aligned4 v = true
  load : ∀ rd op a, m.write = some (rd, .load op a) → ∃ v, a.cval κ pc = some v ∧
    ((List.range op.width.bytes).all (fun j => (cfg.rom (v + BitVec.ofNat 64 j)).isSome) = true ∨
      Src.mem v ∈ cfg.srcs)
  store : ∀ w a v, m.store = some (w, a, v) → ∃ x, a.cval κ pc = some x ∧
    (⟨x, w, ()⟩ : Rec Unit).overlaps pc 4 = false
  nodirs : (∀ op a b t, m.next ≠ .branch op a b t) → dirs = []
  branch : ∀ op ra rb t, m.next = .branch op (.reg ra) (.reg rb) t → ∃ d, dirs = [d] ∧
    (((∃ j n, σ.rd ra = .reg j n) ∨ ∃ j n, σ.rd rb = .reg j n) ∨
      ∃ x y, σ.rd ra = .const x ∧ σ.rd rb = .const y ∧ d = op.cond x y)

section stepOk
variable {cfg : Cfg} {pc : Word} {σ : St} {m : Sem} {κ : Reg → Option Word} {dirs : List Bool}

theorem mem_readRegs_of {t : Term} (ht : t ∈ m.terms) {r : Reg} (hr : r ∈ t.regs) : r ∈ m.readRegs :=
  List.mem_flatMap.2 ⟨t, ht, hr⟩

/-- The written value, from the start state. -/
theorem writeSym_step (h : StepOk cfg pc σ m κ dirs) :
    ∃ σ1 w, σ.writeSym cfg m = some (σ1, w) ∧ Mid cfg σ σ1 := by
  have hl := h.liftable
  simp only [Sem.liftable, Bool.and_eq_true] at hl
  obtain ⟨⟨hw, -⟩, -⟩ := hl
  unfold St.writeSym
  rcases hmw : m.write with _ | ⟨rd, t⟩
  · exact ⟨σ, none, rfl, Mid.refl _ _⟩
  · have ht : t ∈ m.terms := by simp [Sem.terms, hmw]
    simp only [hmw] at hw
    cases t with
    | load op a =>
      simp only at hw
      obtain ⟨v, hv, hb⟩ := h.load rd op a hmw
      have hk : ∀ r ∈ a.regs, ∀ c, κ r = some c → σ.rd r = .const c := fun r hr c hc =>
        h.konst r (by simp [Sem.addrRegs, hmw, hr]) c hc
      have ha := Term.sym_cval cfg κ a σ v hw (by rw [h.start.atPc]; exact hv) hk
      have hs := h.start
      simp only [Term.sym, ha, Option.bind_some, St.bytesAt, hs.log, List.reverse_nil, List.find?_nil]
      by_cases hall : (List.range op.width.bytes).all
          (fun j => (cfg.rom (v + BitVec.ofNat 64 j)).isSome) = true
      · simp only [hall, ↓reduceIte, Option.bind_some]
        obtain ⟨q, hq, -⟩ := POk.bind (B.shr_ok σ.b (x := .const (cfg.romWord v)) rfl (8 * 0))
          fun p hp => B.ext_ok p.1 hp op
        rw [hq]
        refine ⟨_, _, rfl, ⟨rfl, rfl, by simp [hs.log], rfl, rfl, rfl, rfl, fun x hx => ?_⟩⟩
        simp only [Array.toList_append, List.mem_append] at hx
        rcases hx with hx | hx
        · exact .inl hx
        · simp only [List.toList_toArray, List.mem_map, List.mem_range] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          exact .inr (List.all_eq_true.1 hall j (List.mem_range.2 hj))
      · have hsrc : Src.mem v ∈ cfg.srcs := hb.resolve_left hall
        simp only [hall, Bool.false_eq_true, ↓reduceIte, hsrc, Option.bind_some]
        obtain ⟨q, hq, -⟩ := POk.bind (B.shr_ok σ.b (x := .reg (cfg.srcs.idxOf (.mem v)) ones) rfl (8 * 0))
          fun p hp => B.ext_ok p.1 hp op
        rw [hq]
        exact ⟨_, _, rfl, (Mid.refl _ _).withB _⟩
    | _ =>
      obtain ⟨b', y, hy, -⟩ := Term.sym_plain cfg _ σ hw fun r hr => h.plain r (mem_readRegs_of ht hr)
      exact ⟨_, _, by dsimp only; rw [hy]; rfl, (Mid.refl _ _).withB b'⟩

/-- The store record, after the written value. -/
theorem storeSym_step (h : StepOk cfg pc σ m κ dirs) {σ1 : St} (hm : Mid cfg σ σ1) :
    ∃ σ2 r, σ1.storeSym cfg m = some (σ2, r) ∧ Mid cfg σ σ2 ∧
      ∀ r0, r = some r0 → r0.overlaps pc 4 = false := by
  have hl := h.liftable
  simp only [Sem.liftable, Bool.and_eq_true] at hl
  obtain ⟨⟨-, hst⟩, -⟩ := hl
  unfold St.storeSym
  rcases hms : m.store with _ | ⟨w, a, v⟩
  · exact ⟨σ1, none, rfl, hm, fun _ h => absurd h (by simp)⟩
  · simp only [hms, Bool.and_eq_true] at hst
    obtain ⟨x, hx, hov⟩ := h.store w a v hms
    have hk : ∀ r ∈ a.regs, ∀ c, κ r = some c → σ1.rd r = .const c := fun r hr c hc => by
      rw [hm.rd]; exact h.konst r (by simp [Sem.addrRegs, hms, hr]) c hc
    have ha := Term.sym_cval cfg κ a σ1 x hst.1 (by rw [hm.pc, h.start.atPc]; exact hx) hk
    have hvt : v ∈ m.terms := by simp [Sem.terms, hms]
    obtain ⟨b', y, hy, -⟩ := Term.sym_plain cfg v σ1 hst.2 fun r hr => by
      rw [hm.rd]; exact h.plain r (mem_readRegs_of hvt hr)
    refine ⟨_, _, by simp only [ha, Option.bind_some, hy, Option.map_some] <;> rfl, hm.withB b', ?_⟩
    intro r0 hr0
    simp only [Option.some.injEq] at hr0
    subst hr0
    simpa [Rec.overlaps] using hov

/-- **A taken meaning lifts at the start of its region**: from the start state, with the meaning's
operands constants or registers, its address terms constants of the abstract state, its targets
aligned, its load's bytes read-only or an input word, its store missing the instruction and the
directions it takes, `St.liftSem` uses every direction and leaves no pending condition or output
byte. One proof for every meaning (`writeSym_step`, `storeSym_step`, `Term.sym_cval` for the
target, `B.dirCond` on registers or constants for the condition). -/
theorem liftSem_step (h : StepOk cfg pc σ m κ dirs) : StepRes cfg pc (σ.liftSem cfg m dirs) := by
  have hs := h.start
  obtain ⟨σ1, w, hw, m1⟩ := writeSym_step h
  obtain ⟨σ2, r, hr, m2, hov⟩ := storeSym_step h m1
  have he : σ.effects cfg m = some (σ2, w, r) := by
    simp only [St.effects, hw, Option.bind_some, hr, Option.map_some]
  -- the committed state
  have hc : ∀ pc', (σ2.commit w r pc').pend = [] ∧ (σ2.commit w r pc').out.size = 0 ∧
      (σ2.commit w r pc').pcs = #[pc] ∧ (∀ x ∈ (σ2.commit w r pc').roms.toList, (cfg.rom x).isSome) ∧
      (∀ e ∈ (σ2.commit w r pc').log, e.overlaps pc 4 = false) ∧ (σ2.commit w r pc').b = σ2.b ∧
      (σ2.commit w r pc').conds = σ2.conds := by
    intro pc'
    have hS : (σ2.storeRec r).pend = σ2.pend ∧ (σ2.storeRec r).out = σ2.out ∧
        (σ2.storeRec r).pcs = σ2.pcs ∧ (σ2.storeRec r).roms = σ2.roms ∧ (σ2.storeRec r).b = σ2.b ∧
        (σ2.storeRec r).conds = σ2.conds ∧ ∀ e ∈ (σ2.storeRec r).log, e.overlaps pc 4 = false := by
      cases r with
      | none =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun e he => ?_⟩
        simp [St.storeRec, m2.log, hs.log] at he
      | some r0 =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun e he => ?_⟩
        simp only [St.storeRec, m2.log, hs.log, List.filter_nil, List.nil_append, List.mem_singleton] at he
        rw [he]
        exact hov r0 rfl
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hS
    have hroms : ∀ x ∈ σ2.roms.toList, (cfg.rom x).isSome := fun x hx => by
      rcases m2.roms x hx with hx | hx
      · simp [hs.roms] at hx
      · exact hx
    cases w with
    | none =>
      exact ⟨by simp [St.commit, s1, m2.pend, hs.pend], by simp [St.commit, s2, m2.out, hs.out],
        by simp [St.commit, s3, m2.pcs, hs.pcs], by simpa [St.commit, s4] using hroms,
        by simpa [St.commit] using s7, by simp [St.commit, s5], by simp [St.commit, s6]⟩
    | some p =>
      obtain ⟨rd, y⟩ := p
      simp only [St.commit, St.set]
      split <;> exact ⟨by simp [s1, m2.pend, hs.pend], by simp [s2, m2.out, hs.out],
        by simp [s3, m2.pcs, hs.pcs], by simpa [s4] using hroms, by simpa using s7, by simp [s5],
        by simp [s6]⟩
  have hl := h.liftable
  simp only [Sem.liftable, Bool.and_eq_true] at hl
  obtain ⟨-, hn⟩ := hl
  unfold St.liftSem
  rcases hnx : m.next with _ | t | ⟨op, a, b, t⟩ | _ | _ <;> simp only [hnx] at hn ⊢
  · -- fall through
    rw [h.nodirs fun _ _ _ _ h' => by simp [hnx] at h', he]
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := hc (σ.pc + 4)
    exact ⟨_, rfl, c1, c2, c3, c4, c5⟩
  · -- jump
    obtain ⟨v, hv, hal⟩ := h.jump t (.inl hnx)
    have hk : ∀ r ∈ t.regs, ∀ c, κ r = some c → σ2.rd r = .const c := fun r hr c hc' => by
      rw [m2.rd]; exact h.konst r (by simp [Sem.addrRegs, hnx, hr]) c hc'
    have ht := Term.sym_cval cfg κ t σ2 v hn (by rw [m2.pc, hs.atPc]; exact hv) hk
    rw [h.nodirs fun _ _ _ _ h' => by simp [hnx] at h', he]
    simp only [Option.bind_some, ht, hal, ↓reduceIte]
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := hc v
    exact ⟨_, rfl, c1, c2, c3, c4, c5⟩
  · -- branch
    cases a with
    | reg ra =>
      cases b with
      | reg rb =>
        simp only [Bool.and_eq_true] at hn
        obtain ⟨hop, htt⟩ := hn
        have hop' : op = .beq ∨ op = .bne ∨ op = .bltu ∨ op = .bgeu := by
          cases op <;> simp at hop <;> simp
        obtain ⟨d, rfl, hcase⟩ := h.branch op ra rb t hnx
        obtain ⟨v, hv, hal⟩ := h.jump t (.inr ⟨op, .reg ra, .reg rb, hnx⟩)
        have hk : ∀ r ∈ t.regs, ∀ c, κ r = some c → σ2.rd r = .const c := fun r hr c hc' => by
          rw [m2.rd]; exact h.konst r (by simp [Sem.addrRegs, hnx, hr]) c hc'
        have ht := Term.sym_cval cfg κ t σ2 v htt (by rw [m2.pc, hs.atPc]; exact hv) hk
        simp only [he, Option.bind_some, Term.sym, ht, hal, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, m2.rd ra, m2.rd rb]
        obtain ⟨c1, c2, c3, c4, c5, c6, c8⟩ := hc σ.pc
        have hpx : (σ.rd ra).plain = true := h.plain ra (by simp [Sem.readRegs, Sem.terms, hnx, Term.regs])
        have hpy : (σ.rd rb).plain = true := h.plain rb (by simp [Sem.readRegs, Sem.terms, hnx, Term.regs])
        have hq : ∃ q, σ2.b.dirCond op (σ.rd ra) (σ.rd rb) d = some q ∧
            (σ2.commit w r σ.pc).branchTo q (if d then v else σ.pc + 4) ≠ none := by
          rcases hcase with hreg | ⟨x, y, hx, hy, rfl⟩
          · obtain ⟨b1, j, n, hb⟩ := B.dirCond_reg σ2.b hpx hpy hreg hop' d
            exact ⟨_, hb, by simp [St.branchTo]⟩
          · rw [hx, hy]
            exact ⟨_, B.dirCond_const σ2.b hop' x y, by simp [St.branchTo]⟩
        obtain ⟨q, hq1, hq2⟩ := hq
        rw [hq1, Option.bind_some]
        obtain ⟨σ', hσ'⟩ := Option.ne_none_iff_exists'.1 hq2
        rw [hσ', Option.map_some]
        obtain ⟨-, -, k3, k4, -⟩ : True ∧ True ∧ σ'.pcs = (σ2.commit w r σ.pc).pcs ∧
            σ' = { σ2.commit w r σ.pc with b := q.1, pc := (if d then v else σ.pc + 4), conds := σ'.conds } ∧ True := by
          unfold St.branchTo at hσ'
          split at hσ'
          · split at hσ'
            · simp only [Option.some.injEq] at hσ'; subst hσ'; exact ⟨trivial, trivial, rfl, rfl, trivial⟩
            · cases hσ'
          · simp only [Option.some.injEq] at hσ'; subst hσ'; exact ⟨trivial, trivial, rfl, rfl, trivial⟩
          · cases hσ'
        rw [k4]
        exact ⟨_, rfl, c1, c2, c3, c4, c5⟩
      | _ => simp at hn
    | _ => simp at hn
  · simp at hn
  · simp at hn

end stepOk

theorem liftInstr_step {cfg : Cfg} {pc : Word} {σ : St} (hs : Start pc σ) {i : Instr} {dirs : List Bool}
    (hnb : isBranch i = false → dirs = []) (hcore : StepRes cfg pc (liftCore cfg σ i dirs)) :
    StepRes cfg pc (liftInstr cfg σ i dirs) := by
  unfold liftInstr
  split
  · rename_i p hp
    obtain ⟨σ', dirs'⟩ := p
    obtain ⟨hnbr, rfl, hpe, hou, hpc, hro, hlo⟩ := St.lazy_frame hs.noOff hp
    have hb : isBranch i = false := by
      cases i <;> first | rfl | exact absurd rfl (hnbr _ _ _ _)
    rw [hnb hb]
    refine ⟨σ', rfl, by rw [hpe, hs.pend], by rw [hou, hs.out]; rfl, by rw [hpc, hs.pcs], ?_, ?_⟩
    · intro x hx; rw [hro, hs.roms] at hx; simp at hx
    · intro r hr; rw [hlo, hs.log] at hr; simp at hr
  · rw [St.forceRegs_id _ σ fun r _ => hs.noOff r, Option.bind_some]
    exact hcore

/-- **A one-instruction region lifts.** From the start state of `cfg` at `pc`, if the pc is aligned,
the code there decodes to `i`, and the instruction lifts from the start state with its pc fetched
(`StepRes` of `liftCore`), then `lift` gives a region whose final state fetched exactly `pc`, wrote
no output byte and read only read-only bytes `cfg` knows. -/
theorem lift_step {cfg : Cfg} {pc : Word} {i : Instr} {dirs : List Bool} (hal : aligned4 pc = true)
    (hdec : decode (cfg.code pc) = some i) (hnb : isBranch i = false → dirs = [])
    (hcore : StepRes cfg pc (liftCore cfg { St.start cfg pc with pcs := #[pc] } i dirs)) :
    ∃ L, lift cfg pc 1 dirs = some L ∧ L.fin.pcs = #[pc] ∧ L.fin.out.size = 0 ∧
      ∀ x ∈ L.fin.roms.toList, (cfg.rom x).isSome := by
  have hs : Start pc { St.start cfg pc with pcs := #[pc] } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun r => start_noOff cfg pc r⟩
  obtain ⟨σ, hσ, hpe, hou, hpc, hro, hlo⟩ := liftInstr_step hs hnb hcore
  have h1 : liftN cfg 1 (St.start cfg pc) dirs = some (σ, []) := by
    simp only [liftN, liftOne]
    have : (St.start cfg pc).pc = pc := rfl
    rw [this, hal]
    simp only [↓reduceIte]
    rw [hdec]
    show (liftInstr cfg { St.start cfg pc with pcs := #[].push pc } i dirs).bind _ = _
    rw [show (#[] : Array Word).push pc = #[pc] from rfl, hσ]
    rfl
  have hca : codeApart σ = true := by
    simp only [codeApart, List.all_eq_true, hpc]
    intro r hr
    simp [hlo r hr]
  obtain ⟨σf, hf, fp, fr, fo⟩ := St.finish_some σ hpe hou
  refine ⟨⟨cfg, σf, ⟨cfg.srcs.length, σf.b.ops.toList, outputsOf σf⟩⟩, ?_, fp.trans hpc, fo,
    fun x hx => hro x (by rw [← fr]; exact hx)⟩
  unfold lift
  rw [h1]
  simp only [hca, ite_true, hf, Option.map_some]

/-! ## The one-instruction tier -/

theorem codeSpan_one (p : Word) : codeSpan #[p] = (p, 4) := by
  simp [codeSpan]

theorem mem_outputsOf {σ : St} {r : Reg} {j : Nat} {m : Word} (h : σ.rd r = .reg j m) :
    j ∈ outputsOf σ := by
  simp only [outputsOf, List.mem_append, Array.mem_toList_iff, List.mem_eraseDups]
  right
  exact .inl (.inl (List.mem_flatMap.2 ⟨r, List.mem_finRange r, by simp [symOut, h]⟩))

theorem mem_outputsOf_log {σ : St} {e : Rec Sym} (he : e ∈ σ.log) {j : Nat} {m : Word}
    (h : e.y = .reg j m) : j ∈ outputsOf σ := by
  simp only [outputsOf, List.mem_append, Array.mem_toList_iff, List.mem_eraseDups]
  right
  exact .inl (.inr (List.mem_flatMap.2 ⟨e, he, by simp [symOut, h]⟩))

/-- A branch's meaning has no address term but its target, which reads no register. -/
theorem addrRegs_branch {i : Instr} (hb : isBranch i = true) : (sem i).addrRegs = [] := by
  cases i with
  | utype op => cases op <;> simp [isBranch, sem] at hb
  | _ => simp_all [isBranch, sem, Sem.addrRegs, Term.regs, Term.pcPlus]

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

/-- **The one-instruction tier's `next` is defined at every abstract state whose pc holds a
covered instruction with operands the abstract state names.** For every ELF, public output,
abstract state `A`, instance number `k` and direction `d`: if the code at `A.pc` decodes to `i`,
`covers i`, `A.pc` is aligned, no store of `A` shares a byte with the instruction, the output
written so far fits the public output, and `operandsOk e A i`, then `stepNext` gives the next
abstract state and the instance. -/
theorem stepNext_some {e : Elf} {pub : List (BitVec 8)} {A : AState} {i : Instr}
    (hdec : decode (e.codeWord A.pc) = some i) (hc : covers i = true) (hal : aligned4 A.pc = true)
    (hcode : A.log.all (fun r => !r.overlaps A.pc 4) = true) (hout : A.outLen ≤ pub.length)
    (hop : operandsOk e A i = true) (k : Nat) (d : Bool) :
    ∃ r, stepNext e pub A k d = some r := by
  let cfg := stepCfg e A i d
  let σ1 : St := { St.start cfg A.pc with pcs := #[A.pc] }
  simp only [operandsOk, Bool.and_eq_true] at hop
  obtain ⟨⟨hopj, hopl⟩, hops⟩ := hop
  have hnb : isBranch i = false → stepDir A i d = [] := by
    intro hb
    unfold isBranch at hb
    unfold stepDir
    split
    · rename_i h; rw [h] at hb; cases hb
    · rfl
  have hsrcmem : ∀ rd op a v, (sem i).write = some (rd, .load op a) → a.cval A.konst A.pc = some v →
      bytesKnown e A v op.width.bytes = false → Src.mem v ∈ cfg.srcs := by
    intro rd op a v hw hv hb
    show Src.mem v ∈ stepSrcs e A i
    simp [stepSrcs, loadAddr, hw, hv, hb]
  -- the instruction lifts
  have hok : StepOk cfg A.pc σ1 (sem i) A.konst (stepDir A i d) := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun r => start_noOff cfg A.pc r⟩, hc,
      fun r hr => start_plain hr A.pc, fun r hr c hk => ?_, fun t ht => ?_, fun rd op a hw => ?_,
      fun w a v hs => ?_, fun hnbr => hnb ?_, fun op ra rb t hn => ?_⟩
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
      exact start_const hb (addrRegs_reads hr) hkc A.pc
    · rcases ht with hn | ⟨op, a, b, hn⟩ <;> simp only [hn] at hopj <;>
        obtain ⟨v, hv, hal'⟩ := (Option.any_eq_true _ _).1 hopj <;> exact ⟨v, hv, hal'⟩
    · simp only [hw] at hopl
      split at hopl
      · rename_i v hv
        refine ⟨v, hv, ?_⟩
        cases hb : bytesKnown e A v op.width.bytes
        · exact .inr (hsrcmem rd op a v hw hv hb)
        · refine .inl ?_
          simp only [bytesKnown, List.all_eq_true] at hb ⊢
          intro j hj
          rw [stepCfg_rom]
          exact hb j hj
      · cases hopl
    · simp only [hs] at hops
      split at hops
      · rename_i x hx
        exact ⟨x, hx, by simpa using hops⟩
      · cases hops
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
      have h0 : ∀ r : Reg, r = 0 → σ1.rd r = .const 0 := fun r h => by subst h; rfl
      by_cases h1 : ra = 0
      · by_cases h2 : rb = 0
        · refine .inr ⟨0, 0, h0 ra h1, h0 rb h2, ?_⟩
          simp [Term.cval, zeroK, h1, h2]
        · obtain ⟨j, hj⟩ := start_branch (e := e) (A := A) (d := d) hb hrb h2 A.pc
          exact .inl (.inr ⟨j, ones, hj⟩)
      · obtain ⟨j, hj⟩ := start_branch (e := e) (A := A) (d := d) hb hra h1 A.pc
        exact .inl (.inl ⟨j, ones, hj⟩)
  have hcore : StepRes cfg A.pc (liftCore cfg σ1 i (stepDir A i d)) := liftSem_step hok
  obtain ⟨L, hL, hpcs, hos, hro⟩ := lift_step hal (by exact hdec) hnb hcore
  obtain ⟨hprog, hrd, hlog, -⟩ := lift_prog hL
  -- the receiver's checks of the one instance
  have hchk : A.check e cfg L.flat (stepSeg e A i d).pc = true := by
    unfold AState.check
    simp only [Lifted.flat, hpcs, codeSpan_one]
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    refine ⟨⟨⟨rfl, fun p hp => stepKnown_const A i p hp⟩, fun r hr => ?_⟩, ?_⟩
    · simpa using List.all_eq_true.1 hcode r hr
    · rw [← Array.all_toList, List.all_eq_true]
      intro x hx
      have hx' : x ∈ L.fin.roms.toList := by simpa [List.mem_eraseDups] using hx
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hro x hx', (stepCfg_rom x).symm⟩
  have hlinks : ∃ ls, A.links e (stepSeg e A i d).srcs = some ls := by
    have hall : (stepSeg e A i d).srcs.all (fun x => (A.srcOf e x).isSome) = true := by
      simp only [stepSeg, stepSrcs, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun r _ => rfl, ?_⟩
      unfold loadAddr
      rcases hw : (sem i).write with _ | ⟨rd, t⟩
      · simp
      · cases t with
        | load op a =>
          simp only [hw] at hopl ⊢
          rcases hv : a.cval A.konst A.pc with _ | v
          · simp
          · simp only [hv, Option.map_some] at hopl ⊢
            cases hb : bytesKnown e A v op.width.bytes
            · simp only [hb, Bool.false_or] at hopl
              simpa using hopl
            · simp
        | _ => simp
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
        L.flat.fin.log.all (fun r => (symA L.flat k A r.y).isSome)) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun r _ => ?_, fun r hr => ?_⟩
      · rw [flat_rd]
        exact hsym _ (hrd r) fun j m h => by rw [hprog]; exact mem_outputsOf h
      · have hr' : r ∈ L.fin.log := hr
        exact hsym _ (hlog r hr') fun j m h => by rw [hprog]; exact mem_outputsOf_log hr' h
    exact ⟨_, by unfold AState.next; simp only [hcond, ↓reduceIte]; rfl⟩
  obtain ⟨ls, hls⟩ := hlinks
  obtain ⟨ps, hps⟩ := hpins
  obtain ⟨A', hA'⟩ := hnext
  refine ⟨(A', [⟨L.flat.prog, ls, ps⟩]), ?_⟩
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
    Tier Leads (iface e pub) (Prog 64) progRel where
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
    Tier Leads (iface e pub) (Prog 64) (libRel R arxLib) :=
  (stepLiftTier he pub).mono (progRel_of_arx hR)

/-- `stepNext_some` for the tier's `next`. -/
theorem stepTier_next_some {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {R : Rels}
    (hR : ArxRel R) {A : AState} {i : Instr} (hdec : decode (e.codeWord A.pc) = some i)
    (hc : covers i = true) (hal : aligned4 A.pc = true)
    (hcode : A.log.all (fun r => !r.overlaps A.pc 4) = true) (hout : A.outLen ≤ pub.length)
    (hop : operandsOk e A i = true) (k : Nat) (d : Bool) :
    ∃ r, (stepTier he pub hR).next A k d = some r :=
  stepNext_some hdec hc hal hcode hout hop k d

/-- **Segments and single instructions in one plan.** A region is a segment or one instruction;
each keeps its templates (`arxLib` on both sides). -/
def mixedTier {e : Elf} (he : e.imageOk = true) (pub : List (BitVec 8)) {R : Rels} (hR : ArxRel R) :
    Tier Leads (iface e pub) (Prog 64 ⊕ Prog 64) (libRel R (Sum.elim arxLib arxLib)) :=
  Tier.sumLib (segTier he pub hR) (stepTier he pub hR)

/-- **What a receiver of a whole RISC-V proof planned by segments and single instructions
establishes.** `tier_received` at `mixedTier`. Who discharges the hypotheses: as for
`whole_received`. -/
theorem mixed_received {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {R : Rels}
    (hR : ArxRel R)
    {Proof Pt Val : Type} {Bad : Prop} {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k io π, check io π (wiring k (point io π)) → Bad ∨ k.proves R io)
    {weight : AState × List (Seg ⊕ Bool) → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v →
      ∃ K, (((mixedTier he pub hR).expand c.1 0 c.2).bind fun r =>
        planKey (Sum.elim arxLib arxLib) r.2) = some K ∧ wiring K x = v)
    {plan : List (Seg ⊕ Bool)} {io : List Word} {π : Proof} {v : Val}
    (hval : weight (AState.init e, plan) (point io π) = some v) (hcheck : check io π v)
    {Af : AState} {insts : List (Inst (Prog 64 ⊕ Prog 64))}
    (hx : (mixedTier he pub hR).expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e pub = true) :
    Bad ∨ ∃ N, (run N (e.initState [])).2.status = .halted 0 ∧ (run N (e.initState [])).2.output = pub :=
  tier_received he (mixedTier he pub hR) sound hw hval hcheck hx hex

#assert_std_axioms St.finish_some St.forceRegs_spec St.forceLog_spec Op1.sym_const Op2.sym_const Term.sym_plain
  Term.sym_cval writeSym_step storeSym_step liftSem_step liftInstr_step
  lift_step stepNext_some stepLiftTier stepTier stepTier_next_some mixedTier mixed_received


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
def stepRun : Option (AState × List (Inst (Prog 64))) := do
  let (A1, x1) ← stepNext stepExample [] stepStart 1 false
  let (A2, x2) ← stepNext stepExample [] A1 2 false
  let (A3, x3) ← stepNext stepExample [] A2 3 false
  pure (A3, x1 ++ x2 ++ x3)

#guard (stepRun.map fun r => r.2.length) == some 3
#guard (stepRun.map fun r => r.2.map (·.links)) == some [[.out 0 0], [.out 1 0], [.out 2 0]]
#guard (stepRun.map fun r => r.1.reg 11) == some (.out 3 0)
#guard ((stepRun.bind fun r => stepNext stepExample [] r.1 4 false).map fun r =>
  r.2.map fun x => (x.tmpl.ops.map fun o => match o with
    | .mul .. => 1 | .mulhi .. => 2 | .copy _ => 3 | _ => 0)) == some [[1, 2]]
#guard covers (.mul .mul 10 10 11) && covers (.mul .mulhu 10 10 11) && covers (.mulw .mulw 10 10 11) &&
  !covers (.mul .mulh 10 10 11) && !covers (.mul .div 10 10 11)

end RvLift.Arx

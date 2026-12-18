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

`covers : Instr → Bool` is which instructions it lifts, and `stepNext_some` says it at every
abstract state: if the pc holds an instruction with `covers = true`, the pc is aligned, no store of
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

/-! ## The region of one instruction -/

/-- The registers an instruction reads, without `x0`, each once. -/
def readRegs (i : Instr) : List Reg := ((instrReads i).filter (· ≠ 0)).eraseDups

def isBranch : Instr → Bool
  | .branch .. => true
  | _ => false

/-- The direction list of the one-instruction region: the region's direction for a conditional
branch, except that a branch on `x0` against `x0` goes the one way its constant condition does. -/
def stepDir (i : Instr) (d : Bool) : List Bool :=
  match i with
  | .branch op rs1 rs2 _ => [if rs1 = 0 ∧ rs2 = 0 then op == .beq || op == .bgeu else d]
  | _ => []

/-- The registers the instruction reads that the abstract state holds as constants, with their
values; none for a conditional branch, whose operands are input words. -/
def stepKnown (A : AState) (i : Instr) : List (Reg × Word) :=
  if isBranch i then []
  else (readRegs i).filterMap fun r => match A.reg r with
    | .const c => some (r, c)
    | .out .. => none

/-- A load's width and address when its base register is a constant the abstract state knows. -/
def loadAddr (A : AState) : Instr → Option (LOp × Word)
  | .load op _ rs1 imm => match A.reg rs1 with
    | .const c => some (op, c + imm.signExtend 64)
    | .out .. => none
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
  { pc := A.pc, n := 1, dirs := stepDir i d, reps := 1, srcs := stepSrcs e A i,
    known := stepKnown A i, drop := [] }

/-- **The one-instruction tier's `next`**: the instruction at the abstract state's pc, as the
segment `stepSeg` (lifted once, one instance). `none` when no instruction decodes there or the
lifter refuses it. -/
def stepNext (e : Elf) (pub : List (BitVec 8)) (A : AState) (k : Nat) (d : Bool) :
    Option (AState × List (Inst (Prog 64))) :=
  match decode (e.codeWord A.pc) with
  | some i => segNext e pub A k (stepSeg e A i d)
  | none => none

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
    split at hr
    · rename_i c hc; cases hr; exact hc
    · cases hr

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
      exact List.mem_filterMap.2 ⟨r, mem_readRegs hr h0, by simp [hc]⟩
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


/-! ## One instruction lifted -/

/-- The instructions the one-instruction tier lifts: every RV64I instruction but shifts by a
register, signed comparisons and the environment calls, and none of the M extension. -/
def covers : Instr → Bool
  | .rtype op _ _ _ => op == .add || op == .sub || op == .xor || op == .or || op == .and || op == .sltu
  | .itype op _ _ _ => op != .slti
  | .shiftiop .. | .shiftiwop .. | .addiw .. | .utype .. | .jal .. | .jalr .. | .load .. | .store ..
  | .fence => true
  | .rtypew op _ _ _ => op == .addw || op == .subw
  | .branch op _ _ _ => op == .beq || op == .bne || op == .bltu || op == .bgeu
  | .mul .. | .mulw .. | .ecall | .ebreak => false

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

theorem Start.wrTo {cfg : Cfg} {pc : Word} {σ : St} (hs : Start pc σ) (rd : Reg) (b : B) (y : Sym)
    (pc' : Word) : StepRes cfg pc (some (σ.wrTo rd b y pc', [])) :=
  ⟨_, rfl, by simp [hs.pend], by simp [hs.out], by simp [hs.pcs], by simp [hs.roms], by simp [hs.log]⟩

theorem POk.map_some {o : Option (B × Sym)} {β : Type} {f : B × Sym → β} (h : POk o) :
    ∃ t, o.map f = some t := by
  obtain ⟨p, rfl, -⟩ := h
  exact ⟨_, rfl⟩

/-- An instruction that writes a register and falls through, from the start state. -/
theorem alu_step {cfg : Cfg} {pc : Word} {σ : St} (hs : Start pc σ) {i : Instr} {dirs : List Bool}
    (hd : dirs = []) (hcore : liftCore cfg σ i dirs = (σ.alu i).map fun t => (σ.wr t.1 t.2.1 t.2.2, dirs))
    (ha : ∃ t, σ.alu i = some t) : StepRes cfg pc (liftCore cfg σ i dirs) := by
  obtain ⟨t, ht⟩ := ha
  subst hd
  rw [hcore, ht]
  exact hs.wrTo ..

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

/-- A branch on `x0` against `x0` along its constant condition's way has the condition `1`. -/
theorem B.dirCond_zero (b : B) {op : BOp} (hop : op = .beq ∨ op = .bne ∨ op = .bltu ∨ op = .bgeu) :
    b.dirCond op (.const 0) (.const 0) (op == .beq || op == .bgeu) = some (b, .const 1) := by
  rcases hop with rfl | rfl | rfl | rfl <;> rfl

/-- **One instruction lifted from the start state.** For every covered instruction whose operands
are constants or input words, whose jump target is aligned, whose load or store base is a constant
(and a load's bytes are read-only constants or an input word), and whose store misses the
instruction, `liftCore` uses every direction and leaves no pending condition or output byte. -/
theorem liftCore_step {cfg : Cfg} {pc : Word} {σ : St} (hs : Start pc σ) {i : Instr}
    {dirs : List Bool} (hc : covers i = true) (hp : ∀ r ∈ instrReads i, (σ.rd r).plain = true)
    (hnb : isBranch i = false → dirs = [])
    (hj : ∀ rd imm, i = .jal rd imm → aligned4 (pc + imm.signExtend 64) = true)
    (hjr : ∀ rd rs1 imm, i = .jalr rd rs1 imm →
      ∃ c, σ.rd rs1 = .const c ∧ aligned4 ((c + imm.signExtend 64) &&& ~~~1) = true)
    (hbr : ∀ op rs1 rs2 imm, i = .branch op rs1 rs2 imm → aligned4 (pc + imm.signExtend 64) = true ∧
      ∃ d, dirs = [d] ∧ (((∃ j m, σ.rd rs1 = .reg j m) ∨ ∃ j m, σ.rd rs2 = .reg j m) ∨
        (σ.rd rs1 = .const 0 ∧ σ.rd rs2 = .const 0 ∧ d = (op == .beq || op == .bgeu))))
    (hld : ∀ op rd rs1 imm, i = .load op rd rs1 imm → ∃ c, σ.rd rs1 = .const c ∧
      ((List.range op.width.bytes).all (fun j => (cfg.rom (c + imm.signExtend 64 + BitVec.ofNat 64 j)).isSome) ∨
        Src.mem (c + imm.signExtend 64) ∈ cfg.srcs))
    (hst : ∀ w rs1 rs2 imm, i = .store w rs1 rs2 imm →
      ∃ c, σ.rd rs1 = .const c ∧ (⟨c + imm.signExtend 64, w, ()⟩ : Rec Unit).overlaps pc 4 = false) :
    StepRes cfg pc (liftCore cfg σ i dirs) := by
  have hp1 : ∀ {a b : Reg}, (σ.rd a).plain = true → (σ.rd b).plain = true → True := fun _ _ => trivial
  clear hp1
  cases i with
  | rtype op rd rs1 rs2 =>
    have h1 := hp rs1 (by simp [instrReads])
    have h2 := hp rs2 (by simp [instrReads])
    refine alu_step hs (hnb rfl) rfl ?_
    cases op <;> simp [covers] at hc <;> simp only [St.alu]
    · exact POk.map_some (B.add_ok _ h1 h2)
    · exact POk.map_some (B.sub_ok _ h1 h2)
    · exact POk.map_some (B.ltu_ok _ h1 h2)
    · exact POk.map_some (B.xor_ok _ h1 h2)
    · exact POk.map_some (B.or_ok _ h1 h2)
    · exact POk.map_some (B.and_ok _ h1 h2)
  | itype op rd rs1 imm =>
    have h1 := hp rs1 (by simp [instrReads])
    refine alu_step hs (hnb rfl) rfl ?_
    cases op <;> simp [covers] at hc <;> simp only [St.alu]
    · exact POk.map_some (B.add_ok _ h1 rfl)
    · exact POk.map_some (B.ltu_ok _ h1 rfl)
    · exact POk.map_some (B.xor_ok _ h1 rfl)
    · exact POk.map_some (B.or_ok _ h1 rfl)
    · exact POk.map_some (B.and_ok _ h1 rfl)
  | shiftiop op rd rs1 sh =>
    have h1 := hp rs1 (by simp [instrReads])
    refine alu_step hs (hnb rfl) rfl ?_
    cases op <;> simp only [St.alu]
    · exact POk.map_some (B.shl_ok _ h1 _)
    · exact POk.map_some (B.shr_ok _ h1 _)
    · exact POk.map_some (B.sar_ok _ h1 _)
  | rtypew op rd rs1 rs2 =>
    have h1 := hp rs1 (by simp [instrReads])
    have h2 := hp rs2 (by simp [instrReads])
    refine alu_step hs (hnb rfl) rfl ?_
    cases op <;> simp [covers] at hc <;> simp only [St.alu]
    · exact POk.map_some (POk.bind (B.add_ok _ h1 h2) fun p hp => B.shlSar_ok _ hp 0 0)
    · exact POk.map_some (POk.bind (B.sub_ok _ h1 h2) fun p hp => B.shlSar_ok _ hp 0 0)
  | shiftiwop op rd rs1 sh =>
    have h1 := hp rs1 (by simp [instrReads])
    refine alu_step hs (hnb rfl) rfl ?_
    cases op <;> simp only [St.alu]
    · exact POk.map_some (B.shlSar_ok _ h1 _ _)
    · split
      · exact POk.map_some (B.shlSar_ok _ h1 _ _)
      · exact POk.map_some (B.shlShr_ok _ h1 _)
    · exact POk.map_some (B.shlSar_ok _ h1 _ _)
  | addiw rd rs1 imm =>
    have h1 := hp rs1 (by simp [instrReads])
    refine alu_step hs (hnb rfl) rfl ?_
    simp only [St.alu]
    exact POk.map_some (POk.bind (B.add_ok _ h1 rfl) fun p hp => B.shlSar_ok _ hp 0 0)
  | utype op rd imm =>
    refine alu_step hs (hnb rfl) rfl ?_
    cases op <;> exact ⟨_, rfl⟩
  | jal rd imm =>
    have := hj rd imm rfl
    rw [← hs.atPc] at this
    rw [hnb rfl]
    simp only [liftCore, this, ite_true]
    exact hs.wrTo ..
  | jalr rd rs1 imm =>
    obtain ⟨c, hc1, hal⟩ := hjr rd rs1 imm rfl
    rw [hnb rfl]
    simp only [liftCore, hc1, hal, ite_true]
    exact hs.wrTo ..
  | branch op rs1 rs2 imm =>
    obtain ⟨hal, d, rfl, hcase⟩ := hbr op rs1 rs2 imm rfl
    have hop : op = .beq ∨ op = .bne ∨ op = .bltu ∨ op = .bgeu := by
      cases op <;> simp [covers] at hc <;> simp
    have h1 := hp rs1 (by simp [instrReads])
    have h2 := hp rs2 (by simp [instrReads])
    rw [← hs.atPc] at hal
    simp only [liftCore, St.branch, hal, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ite_false]
    rcases hcase with hreg | ⟨hz1, hz2, rfl⟩
    · obtain ⟨b1, j, m, hb⟩ := B.dirCond_reg σ.b h1 h2 hreg hop d
      rw [hb]
      simp only [Option.bind_some, St.branchTo, Option.map_some]
      exact ⟨_, rfl, hs.pend, by simp [hs.out], hs.pcs, by simp [hs.roms], by simp [hs.log]⟩
    · rw [hz1, hz2, B.dirCond_zero σ.b hop]
      exact ⟨_, rfl, by simp [hs.pend], by simp [hs.out], by simp [hs.pcs], by simp [hs.roms],
        by simp [hs.log]⟩
  | load op rd rs1 imm =>
    obtain ⟨c, hc1, hrom⟩ := hld op rd rs1 imm rfl
    rw [hnb rfl]
    simp only [liftCore, hc1, St.bytesAt, hs.log, List.reverse_nil, List.find?_nil]
    by_cases hall : (List.range op.width.bytes).all
        (fun j => (cfg.rom (c + imm.signExtend 64 + BitVec.ofNat 64 j)).isSome) = true
    · simp only [hall, ↓reduceIte]
      simp only [Option.bind_some]
      obtain ⟨p, hp1, hp2⟩ := POk.bind (B.shr_ok σ.b (x := .const (cfg.romWord (c + imm.signExtend 64))) rfl (8 * 0))
        fun p hp => B.ext_ok p.1 hp op
      rw [hp1]
      refine ⟨_, rfl, by simp [hs.pend], by simp [hs.out], by simp [hs.pcs], ?_, by simp⟩
      intro x hx
      simp only [St.wr_eq, St.wrTo_roms, Array.toList_append, List.mem_append] at hx
      rcases hx with hx | hx
      · simp [hs.roms] at hx
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact List.all_eq_true.1 hall j hj
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      have hsrc : Src.mem (c + imm.signExtend 64) ∈ cfg.srcs := by
        rcases hrom with h | h
        · exact absurd h hall
        · exact h
      simp only [hsrc, ↓reduceIte]
      simp only [Option.bind_some]
      obtain ⟨p, hp1, hp2⟩ := POk.bind (B.shr_ok σ.b (x := .reg (cfg.srcs.idxOf (.mem (c + imm.signExtend 64))) ones) rfl (8 * 0))
        fun p hp => B.ext_ok p.1 hp op
      rw [hp1]
      exact hs.wrTo ..
  | store w rs1 rs2 imm =>
    obtain ⟨c, hc1, hov⟩ := hst w rs1 rs2 imm rfl
    rw [hnb rfl]
    simp only [liftCore, hc1]
    refine ⟨_, rfl, hs.pend, by simp [hs.out], hs.pcs, by simp [hs.roms], ?_⟩
    intro r hr
    simp only [hs.log, List.filter_nil, List.nil_append, List.mem_singleton] at hr
    subst hr
    simpa [Rec.overlaps] using hov
  | mul => simp [covers] at hc
  | mulw => simp [covers] at hc
  | fence =>
    rw [hnb rfl]
    exact ⟨_, rfl, hs.pend, by simp [hs.out], hs.pcs, by simp [hs.roms], by simp [hs.log]⟩
  | ecall => simp [covers] at hc
  | ebreak => simp [covers] at hc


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

/-- The instruction's operands are ones the abstract state names: a jump's target is aligned, a
jump through a register and a load or store take a base register the abstract state holds as a
constant, a load's bytes are constants or the value of one eight-byte store at its address, and a
store does not write the instruction's own bytes. -/
def operandsOk (e : Elf) (A : AState) : Instr → Bool
  | .jal _ imm => aligned4 (A.pc + imm.signExtend 64)
  | .jalr _ rs1 imm => match A.reg rs1 with
    | .const c => aligned4 ((c + imm.signExtend 64) &&& ~~~1)
    | .out .. => false
  | .branch _ _ _ imm => aligned4 (A.pc + imm.signExtend 64)
  | .load op _ rs1 imm => match A.reg rs1 with
    | .const c => bytesKnown e A (c + imm.signExtend 64) op.width.bytes ||
        (A.srcOf e (.mem (c + imm.signExtend 64))).isSome
    | .out .. => false
  | .store w rs1 _ imm => match A.reg rs1 with
    | .const c => !(⟨c + imm.signExtend 64, w, ()⟩ : Rec Unit).overlaps A.pc 4
    | .out .. => false
  | _ => true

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
  have hnb : isBranch i = false → stepDir i d = [] := by
    cases i <;> simp [isBranch, stepDir]
  -- the instruction lifts
  have hcore : StepRes cfg A.pc (liftCore cfg σ1 i (stepDir i d)) := by
    refine liftCore_step (pc := A.pc) (σ := σ1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun r => start_noOff cfg A.pc r⟩
      hc (fun r hr => start_plain hr A.pc) hnb ?_ ?_ ?_ ?_ ?_
    · rintro rd imm rfl
      simpa [operandsOk] using hop
    · rintro rd rs1 imm rfl
      simp only [operandsOk] at hop
      split at hop
      · rename_i c hc1
        exact ⟨c, start_const rfl (by simp [instrReads]) hc1 A.pc, hop⟩
      · cases hop
    · rintro op rs1 rs2 imm rfl
      refine ⟨by simpa [operandsOk] using hop, _, rfl, ?_⟩
      by_cases hz : rs1 = 0 ∧ rs2 = 0
      · obtain ⟨rfl, rfl⟩ := hz
        exact .inr ⟨rfl, rfl, by simp⟩
      · refine .inl ?_
        by_cases h1 : rs1 = 0
        · have h2 : rs2 ≠ 0 := fun h2 => hz ⟨h1, h2⟩
          obtain ⟨j, hj⟩ := start_branch (e := e) (A := A) (d := d) (i := .branch op rs1 rs2 imm) rfl
            (r := rs2) (by simp [instrReads]) h2 A.pc
          exact .inr ⟨j, ones, hj⟩
        · obtain ⟨j, hj⟩ := start_branch (e := e) (A := A) (d := d) (i := .branch op rs1 rs2 imm) rfl
            (r := rs1) (by simp [instrReads]) h1 A.pc
          exact .inl ⟨j, ones, hj⟩
    · rintro op rd rs1 imm rfl
      simp only [operandsOk] at hop
      split at hop
      · rename_i c hc1
        refine ⟨c, start_const rfl (by simp [instrReads]) hc1 A.pc, ?_⟩
        by_cases hb : bytesKnown e A (c + imm.signExtend 64) op.width.bytes = true
        · refine .inl ?_
          simp only [bytesKnown, List.all_eq_true] at hb ⊢
          intro j hj
          rw [stepCfg_rom]
          exact hb j hj
        · refine .inr ?_
          show Src.mem _ ∈ stepSrcs e A (.load op rd rs1 imm)
          simp [stepSrcs, loadAddr, hc1, hb]
      · cases hop
    · rintro w rs1 rs2 imm rfl
      simp only [operandsOk] at hop
      split at hop
      · rename_i c hc1
        exact ⟨c, start_const rfl (by simp [instrReads]) hc1 A.pc, by simpa using hop⟩
      · cases hop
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
      split
      · rename_i op a ha
        split
        · simp
        · rename_i hb
          simp only [List.mem_singleton, forall_eq]
          unfold loadAddr at ha
          split at ha
          · split at ha
            · rename_i c hc1
              simp only [Option.some.injEq, Prod.mk.injEq] at ha
              obtain ⟨rfl, rfl⟩ := ha
              simp only [operandsOk, hc1] at hop
              simpa [hb] using hop
            · cases ha
          · cases ha
      · simp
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

#assert_std_axioms St.finish_some St.forceRegs_spec St.forceLog_spec liftCore_step liftInstr_step
  lift_step stepNext_some stepLiftTier stepTier stepTier_next_some mixedTier mixed_received


/-! ## The tier on four instructions

`addi a0, a0, 1; sd a0, 8(sp); ld a1, 8(sp); mul a0, a0, a1` at `0x1000`, from the entry state
with `a0` the output word `0` of an earlier instance: the first three are instances `1`, `2` and
`3`, each reading the one before's output word (the store's value is its instance's output, and
the load reads that eight-byte store as its input word), and the product has no region. -/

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
#guard (stepRun.bind fun r => stepNext stepExample [] r.1 4 false).isNone
#guard covers (.mul .mul 10 10 11) == false

end RvLift.Arx

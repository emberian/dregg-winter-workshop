-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Caller
import Svm.Proof.Privilege

/-!
# What is invoked, and with which accounts

`askedK k` is the first half of `sol_invoke_signed_c`, up to where it has the callee's instruction and the caller's copies of its accounts, which it gives to `k`; `core_eq` says that the syscall is this with the second half (`second`)
for `k`. `asked_same`: over regions it comes to the same instruction and the same copies as over the one buffer (`Copies`).
-/

namespace SolanaLift.Layout
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Path
open Cpi (exec)

set_option autoImplicit false

/-- The first half. -/
def askedK {β : Type} (instrVa infosVa infoCnt seedsVa seedsCnt : Nat) (k : InstrInfo → Array CallerAccount → SysM β) : SysM β := do
  charge invokeUnits
  let ci ← translateInstruction .c instrVa
  let ctx ← getCtx
  let some callerProgram := ctx.txn.programKey? ctx.instr | fail (.instr .unsupportedProgramId)
  let signers ← translateSigners seedsVa seedsCnt callerProgram
  if !authorizedProgram ci.programId ci.data then fail .syscall
  let callee ← match prepareInstruction ctx.txn ctx.instr ci signers with
    | .ok callee => pure callee
    | .error e => fail (.instr e)
  let infosSz := satMul infoCnt (CpiAbi.infoSize .c)
  if satAdd infosVa infosSz ≥ inputRegionStart.toNat then fail .syscall
  let infosLoc ← sliceLd infosVa 8 infosSz
  if infoCnt > maxCpiAccountInfos then fail .syscall
  charge (satMul infoCnt accountInfoByteSize / cpiBytesPerUnit)
  let rawInfos ← readSlice infosLoc infosSz
  let mut infoKeys : Array ByteArray := #[]
  for j in [0:infoCnt] do
    let keyAddr := Bincode.Codec.u64.readAt 8 rawInfos (j * CpiAbi.infoSize .c)
    infoKeys := infoKeys.push (← readBytes (← ld keyAddr 1 32) 32)
  let accounts ← translateAccounts .c infosVa rawInfos infoKeys callee
  k callee accounts

/-- The second half: the accounts are given what the caller made of its copies, the instruction runs, and the copies get what became of the accounts. -/
def second (invoke : Invoker) (callee : InstrInfo) (accounts : Array CallerAccount) : SysM Unit := do
  let mut refresh : Array Bool := #[]
  for ca in accounts do
    refresh := refresh.push (ca.writable || (← updateCalleeAccount ca))
  let s ← get
  let t := { s.ctx.txn with trace := s.ctx.txn.trace.push { instr := callee, stackHeight := s.ctx.txn.stackHeight + 1 } }
  let o := invoke t callee s.vm.cu
  set { s with vm := { s.vm with cu := o.cu }, ctx := { s.ctx with txn := o.txn } }
  match o.result with
  | .error h => throw (h.map .instr)
  | .ok () => pure ()
  setR0 0
  for ca in accounts do
    if ca.writable then updateCallerAccount ca
  if (← getCtx).features.active .virtual_address_space_adjustments then
    for (ca, r) in accounts.zip refresh do
      if r then updateCallerRegion ca

theorem core_eq (invoke : Invoker) (a b c d e : Nat) : invokeSignedCore .c invoke a b c d e = askedK a b c d e (second invoke) := by
  unfold invokeSignedCore askedK second
  rfl

/-! ## Something first, and then the rest -/

/-- What is done with `k` at its end is done first, and then `k`. -/
def Leads {α β' : Type} (F : ∀ β : Type, (α → β' → SysM β) → SysM β) : Prop := ∀ (β : Type) (k : α → β' → SysM β), F β k = F (α × β') (fun a b => pure (a, b)) >>= fun x => k x.1 x.2

namespace Leads
variable {α β' γ : Type}

theorem last (a : α) (b : β') : Leads fun _ k => k a b := fun _ k => by rw [pure_bind]
theorem bind (x : SysM γ) {F : γ → ∀ β : Type, (α → β' → SysM β) → SysM β} (h : ∀ c, Leads (F c)) : Leads fun β k => x >>= fun c => F c β k := fun β k => by
  rw [bind_assoc]; exact congrArg _ (funext fun c => h c β k)
theorem fail (e : SyscallErr) : Leads (α := α) (β' := β') fun _ _ => Sys.fail e := fun _ _ => rfl
theorem fail_bind {δ : Type} (e : SyscallErr) (F : δ → ∀ β : Type, (α → β' → SysM β) → SysM β) : Leads fun β k => (Sys.fail e : SysM δ) >>= fun c => F c β k := fun _ _ => rfl
theorem ite {c : Prop} [Decidable c] {F G : ∀ β : Type, (α → β' → SysM β) → SysM β} (h : Leads F) (h' : Leads G) : Leads fun β k => if c then F β k else G β k := fun β k => by
  by_cases e : c
  · simp only [e, ite_true]; exact h β k
  · simp only [e, ite_false]; exact h' β k

end Leads

/-- What is invoked, and the caller's copies of its accounts. -/
abbrev asked (a b c d e : Nat) : SysM (InstrInfo × Array CallerAccount) := askedK a b c d e fun x y => pure (x, y)

theorem asked_leads (a b c d e : Nat) {β : Type} (k : InstrInfo → Array CallerAccount → SysM β) : askedK a b c d e k = asked a b c d e >>= fun x => k x.1 x.2 := by
  have : Leads fun β k => askedK (β := β) a b c d e k := by
    unfold askedK
    refine .bind _ fun _ => .bind _ fun ci => .bind _ fun ctx => ?_
    dsimp only
    cases ctx.txn.programKey? ctx.instr with
    | none => exact .fail _
    | some p =>
      refine .bind _ fun signers => .ite (.fail_bind _ _) ?_
      cases prepareInstruction ctx.txn ctx.instr ci signers with
      | error e => exact .fail_bind _ _
      | ok callee =>
        refine .bind _ fun _ => .ite (.fail_bind _ _) (.bind _ fun _ => .ite (.fail_bind _ _) (.bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .last _ _))
  exact this β k

/-! ## The accounts of the callee -/

/-- What is so of an instruction that is allowed to be invoked. -/
structure Allowed (T : TxnCtx) (instr callee : InstrInfo) : Prop where
  /-- Each of its accounts is one of the caller's, at the first place where that is named. -/
  first : ∀ a ∈ callee.accounts.toList, a.indexInCaller < instr.accounts.size ∧ Fresh instr a.indexInCaller ∧ idxOf instr a.indexInCaller = a.indexInTxn
  /-- And is the first of the transaction's that has its key. -/
  key : ∀ a ∈ callee.accounts.toList, ∃ k, T.keys.findIdx? (· = k) = some a.indexInTxn
  /-- What it may write the caller may write. -/
  writes : ∀ a ∈ callee.accounts.toList, a.isWritable = true → TxnCtx.isWritableIdx instr a.indexInCaller = true
  /-- An account that is named twice has the same rights. -/
  alike : ∀ a ∈ callee.accounts.toList, ∀ b ∈ callee.accounts.toList, a.indexInTxn = b.indexInTxn → a.isWritable = b.isWritable

theorem allowed {T : TxnCtx} {instr callee : InstrInfo} {ci : CpiInstr} {signers : Array ByteArray} (few : ∀ j, j < instr.accounts.size → idxOf instr j < 256) (h : prepareInstruction T instr ci signers = .ok callee) : Allowed T instr callee := by
  have np := prepareInstruction_no_escalation h
  have more : (∀ a ∈ callee.accounts.toList, ∃ k, T.keys.findIdx? (· = k) = some a.indexInTxn) ∧ ∀ a ∈ callee.accounts.toList, ∀ b ∈ callee.accounts.toList, a.indexInTxn = b.indexInTxn → a.isWritable = b.isWritable := by
    unfold prepareInstruction at h
    simp only [Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i idxs hidx
      split at h
      · split at h
        · simp at h
        · rename_i accounts hacc
          split at h
          · simp at h
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            have each : ∀ a ∈ accounts, ∃ idx ∈ idxs, a.indexInTxn = idx ∧ a.isWritable = (ci.metas.toList.zip idxs).any fun (m, i) => i == idx && m.isWritable := fun a ha => by
              obtain ⟨idx, m, hf⟩ := List.mapM_except_ok _ _ _ hacc a ha
              split at hf
              · simp at hf
              · simp only [pure, Except.pure, Except.ok.injEq] at hf
                subst hf
                exact ⟨idx, m, rfl, rfl⟩
            refine ⟨fun a ha => ?_, fun a ha b hb e => ?_⟩
            · obtain ⟨idx, m, e, -⟩ := each a (by simpa using ha)
              obtain ⟨x, _, hx⟩ := List.mapM_except_ok _ _ _ hidx idx m
              split at hx
              · simp only [pure, Except.pure, Except.ok.injEq] at hx
                subst hx; exact ⟨x.key, by rw [e]; assumption⟩
              · cases hx
            · obtain ⟨i, _, e1, w1⟩ := each a (by simpa using ha)
              obtain ⟨j, _, e2, w2⟩ := each b (by simpa using hb)
              rw [w1, w2, ← e1, ← e2, e]
      · simp [throw, throwThe, MonadExceptOf.throw] at h
  refine ⟨fun a ha => ?_, more.1, fun a ha => (np a ha).2.1, more.2⟩
  obtain ⟨hc, hp, hm⟩ := Array.findIdx?_eq_some_iff_getElem.1 (np a ha).1
  have ix : ∀ (i : Nat) (hi : i < instr.accounts.size), idxOf instr i = instr.accounts[i].indexInTxn := fun i hi => by simp [idxOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  have e : idxOf instr a.indexInCaller = a.indexInTxn := by rw [ix _ hc]; simpa using hp
  refine ⟨hc, ?_, e⟩
  cases hd : Serialize.duplicateOf instr.accounts a.indexInCaller (instr.accounts.getD a.indexInCaller default) with
  | none => exact hd
  | some x =>
    exfalso
    obtain ⟨h1, h2, -⟩ := duplicateOf_first instr.accounts _ x hd
    unfold Serialize.duplicateOf at hd
    obtain ⟨hf, hq, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hd
    rw [List.getElem_take, Array.getElem_toList] at hq
    simp only [Serialize.indexByte, beq_iff_eq] at hq
    have hq := congrArg Fin.val hq
    simp only [Fin.val_ofNat] at hq
    rw [← ix x h2] at hq
    change idxOf instr x % 256 = idxOf instr a.indexInCaller % 256 at hq
    have := few x h2; have := few _ hc
    have := hm x h1
    rw [← ix x h2] at this
    simp only [beq_iff_eq, ← e] at this
    omega

/-- An account that is passed on: its place among the caller's, which of the caller's descriptions is of it, the length that the caller says, and whether the callee may write it. -/
structure Entry where
  j : Nat
  k : Nat
  n : Nat
  w : Bool

/-- **The caller's copies** `cas` and `cas'` of the accounts that the callee names among its first `i`, each once, but for programs. -/
structure Copies (P : Plan) (T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (infosVa cnt : Nat) (callee : InstrInfo) (t : SysState) (i : Nat) (es : Array Entry) (cas cas' : Array CallerAccount) : Prop where
  size : cas.size = es.size ∧ cas'.size = es.size
  copy : ∀ (q : Nat) (e : Entry), es[q]? = some e → e.j < instr.accounts.size ∧ Fresh instr e.j ∧ e.k < cnt ∧ ∃ ca ca', cas[q]? = some ca ∧ cas'[q]? = some ca' ∧ Copy P T₀ instr regions (infosVa + e.k * 56 + 16) e.j e.n e.w ca ca' t
  from_ : ∀ (q : Nat) (e : Entry), es[q]? = some e → ∃ a ∈ callee.accounts.toList.take i, a.indexInTxn = idxOf instr e.j ∧ a.isWritable = e.w ∧ ∃ k, t.ctx.txn.keys.findIdx? (· = k) = some a.indexInTxn
  all : ∀ a ∈ callee.accounts.toList.take i, (∃ x, t.ctx.txn.accounts[a.indexInTxn]? = some x ∧ x.executable = true) ∨ ∃ (q : Nat) (e : Entry), es[q]? = some e ∧ idxOf instr e.j = a.indexInTxn
  oneJ : ∀ (q q' : Nat) (e e' : Entry), es[q]? = some e → es[q']? = some e' → q ≠ q' → e.j ≠ e'.j
  oneK : ∀ (q q' : Nat) (e e' : Entry), es[q]? = some e → es[q']? = some e' → q ≠ q' → e.k ≠ e'.k

section
variable {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {f f' : FeatureSet} {ch : Chained regions} {ne : 0 < regions.size} {s t : SysState}

theorem Looks.forIn'_range {β γ : Type} (n : Nat) (I : Nat → β → γ → Prop) {x : (i : Nat) → i ∈ ([0:n] : Std.Legacy.Range) → β → SysM (ForInStep β)} {y : (i : Nat) → i ∈ ([0:n] : Std.Legacy.Range) → γ → SysM (ForInStep γ)}
    (step : ∀ i (m : i ∈ ([0:n] : Std.Legacy.Range)) a b, i < n → I i a b → Looks s t (x i m a) (y i m b) fun u v => ∃ a' b', u = .yield a' ∧ v = .yield b' ∧ I (i + 1) a' b') {a : β} {b : γ} (h : I 0 a b) :
    Looks s t (forIn' [0:n] a x) (forIn' [0:n] b y) (I n) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn'_eq_forIn'_range']
  have go : ∀ (k i : Nat) (a : β) (b : γ) (x : (j : Nat) → j ∈ List.range' i k → β → SysM (ForInStep β)) (y : (j : Nat) → j ∈ List.range' i k → γ → SysM (ForInStep γ)), i + k = n →
      (∀ j (m : j ∈ List.range' i k) a b, j < n → I j a b → Looks s t (x j m a) (y j m b) fun u v => ∃ a' b', u = .yield a' ∧ v = .yield b' ∧ I (j + 1) a' b') → I i a b →
      Looks s t (forIn' (List.range' i k) a x) (forIn' (List.range' i k) b y) (I n) := by
    intro k
    induction k with
    | zero => intro i a b x y e _ h; simp only [Nat.add_zero] at e; subst e; exact Looks.pure h
    | succ k ih =>
      intro i a b x y e st h
      simp only [List.range'_succ, List.forIn'_cons]
      refine Looks.bind (st i (by simp [List.range'_succ]) a b (by omega) h) fun u v q => ?_
      obtain ⟨a', b', rfl, rfl, h'⟩ := q
      exact ih (i + 1) a' b' _ _ (by omega) (fun j m a b hj hi => st j _ a b hj hi) h'
  have := go n 0 a b (fun j m => x j (by have := List.mem_range'_1.1 m; exact ⟨Nat.zero_le _, by simp; omega, by simp [Nat.mod_one]⟩)) (fun j m => y j (by have := List.mem_range'_1.1 m; exact ⟨Nat.zero_le _, by simp; omega, by simp [Nat.mod_one]⟩)) (by omega)
    (fun j m a b hj hi => step j _ a b hj hi) h
  simpa [Std.Legacy.Range.size] using this

theorem Looks.forIn_range {β γ : Type} (n : Nat) (I : Nat → β → γ → Prop) {x : Nat → β → SysM (ForInStep β)} {y : Nat → γ → SysM (ForInStep γ)}
    (step : ∀ i a b, i < n → I i a b → Looks s t (x i a) (y i b) fun u v => ∃ a' b', u = .yield a' ∧ v = .yield b' ∧ I (i + 1) a' b') {a : β} {b : γ} (h : I 0 a b) : Looks s t (forIn [0:n] a x) (forIn [0:n] b y) (I n) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  have go : ∀ (k i : Nat) (a : β) (b : γ), i + k = n → I i a b → Looks s t (forIn (List.range' i k) a x) (forIn (List.range' i k) b y) (I n) := by
    intro k
    induction k with
    | zero => intro i a b e h; simp only [Nat.add_zero] at e; subst e; exact Looks.pure h
    | succ k ih =>
      intro i a b e h
      rw [List.range'_succ, List.forIn_cons, List.forIn_cons]
      refine Looks.bind (step i a b (by omega) h) fun u v q => ?_
      obtain ⟨a', b', rfl, rfl, h'⟩ := q
      exact ih (i + 1) a' b' (by omega) h'
  have := go n 0 a b (by omega) h
  simpa [Std.Legacy.Range.size] using this

/-- A slice to read, and where it is. -/
theorem Looks.slice {P : Plan} (r : Rel P s t) (va n : Nat) : Looks s t (Sys.sliceLd va 8 n) (Sys.sliceLd va 8 n) fun a b => Sim.AtO P false n a b t ∧ (n = 0 ∨ ∃ l, b = some l ∧ t.vm.mem.translate t.memCfg (UInt64.ofNat va) n false = some l) := fun c b t' e => by
  obtain ⟨c', a, h1, h2, c'', h3⟩ := Looks.of_sim r (fun c => Sim.sliceLd (P := P) (s := with_ s c) (t := with_ t c) va 8 n ⟨1, rfl⟩) (Quiet.sliceLd _ _ _) (Quiet.sliceLd _ _ _) c b t' e
  refine ⟨c', a, h1, h2, h3, ?_⟩
  by_cases n0 : n = 0
  · exact .inl n0
  by_cases big : n > longMax
  · unfold Sys.sliceLd at e; rw [ite_eq_left big] at e; cases e
  · unfold Sys.sliceLd at e
    rw [ite_eq_right big, ite_eq_right n0] at e
    obtain ⟨l, t1, e1, e2⟩ := Cpi.Kept.ok_bind e
    cases e2
    refine .inr ⟨l, rfl, ?_⟩
    unfold Sys.ld at e1
    rw [ite_eq_right big] at e1
    obtain ⟨s₀, s₁, e3, h⟩ := Cpi.Kept.ok_bind e1
    cases e3
    exact (Cpi.Kept.finish_ok h).2

/-- **The same accounts are passed on.** -/
theorem accounts_same (S : Seen T₀ instr regions metas ch ne f f' s t) {callee : InstrInfo} (al : Allowed t.ctx.txn instr callee) (infosVa cnt : Nat) (raw : ByteArray) (infoKeys : Array ByteArray) (hk : infoKeys.size = cnt)
    (same : ∀ a ∈ callee.accounts.toList, ∀ x x', s.ctx.txn.accounts[a.indexInTxn]? = some x → t.ctx.txn.accounts[a.indexInTxn]? = some x' → x.executable = x'.executable ∧ (x'.executable = true → x.data.size = x'.data.size))
    (sizes : s.ctx.txn.accounts.size = t.ctx.txn.accounts.size) :
    Looks s t (Sys.translateAccounts .c infosVa raw infoKeys callee) (Sys.translateAccounts .c infosVa raw infoKeys callee) fun cas cas' => ∃ es, Copies (planOf regions ch ne) T₀ instr regions infosVa cnt callee t callee.accounts.size es cas cas' := by
  unfold Sys.translateAccounts
  refine Looks.bind (Looks.forIn'_range _ (fun i cas cas' => ∃ es, Copies (planOf regions ch ne) T₀ instr regions infosVa cnt callee t i es cas cas' ∧ ∀ (q : Nat) (e : Entry), es[q]? = some e → infoKeys[e.k]? = some ((t.ctx.txn.keys[idxOf instr e.j]?.map (·.bytes)).getD ByteArray.empty)) ?_ ?_)
    fun a b q => Looks.pure (by obtain ⟨es, h, -⟩ := q; exact ⟨es, h⟩)
  · intro i m cas cas' hi h
    obtain ⟨es, C, ky⟩ := h
    have hl : i < callee.accounts.toList.length := by simpa using hi
    have mem : callee.accounts[i] ∈ callee.accounts.toList := by rw [← Array.getElem_toList hi]; exact List.getElem_mem hl
    have tk : callee.accounts.toList.take (i + 1) = callee.accounts.toList.take i ++ [callee.accounts[i]] := by rw [List.take_succ_eq_append_getElem hl, Array.getElem_toList]
    have more : ∀ a ∈ callee.accounts.toList.take i, a ∈ callee.accounts.toList.take (i + 1) := fun a h => by rw [tk]; exact List.mem_append_left _ h
    dsimp only
    generalize ha : callee.accounts[i] = a at *
    refine Looks.ite (fun seen => Looks.pure ⟨_, _, rfl, rfl, es, ⟨C.size, C.copy, fun q e h => ?_, fun b hb => ?_, C.oneJ, C.oneK⟩, ky⟩) fun fresh => ?_
    · obtain ⟨a, x, y⟩ := C.from_ q e h; exact ⟨a, more a x, y⟩
    · rw [tk] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact C.all b hb
      · obtain rfl := List.mem_singleton.1 hb
        -- It was named before.
        cases hf : callee.accounts.findIdx? (fun x => x.indexInTxn == b.indexInTxn) with
        | none => rw [Array.findIdx?_eq_none_iff] at hf; have := hf b (by simpa using mem); simp at this
        | some z =>
          obtain ⟨hz, hq, hmin⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
          have lt : z < i := by
            rcases Nat.lt_trichotomy z i with h | h | h
            · exact h
            · subst h; exact (seen hf).elim
            · have := hmin i h; rw [ha] at this; simp at this
          have := C.all callee.accounts[z] (by rw [List.mem_take_iff_getElem]; exact ⟨z, by simp; omega, by simp⟩)
          simp only [beq_iff_eq] at hq
          rw [hq] at this; exact this
    have fresh := Decidable.not_not.1 fresh
    refine Looks.getCtx ?_
    obtain ⟨cj, cf, ci⟩ := al.first a mem
    cases hx' : t.ctx.txn.accounts[a.indexInTxn]? with
    | none =>
      intro c b t' e
      cases hx : s.ctx.txn.accounts[a.indexInTxn]? <;> cases e
    | some x' =>
      have hs : a.indexInTxn < s.ctx.txn.accounts.size := by rw [sizes]; exact (Array.getElem?_eq_some_iff.1 hx').1
      rw [Array.getElem?_eq_getElem hs]
      obtain ⟨ex, sz⟩ := same a mem _ x' (Array.getElem?_eq_getElem hs) hx'
      dsimp only
      rw [ex]
      refine Looks.ite (fun prog => ?_) fun _ => ?_
      · rw [sz prog]
        refine Looks.bind (Looks.charge S.rel _) fun _ _ _ => Looks.pure ⟨_, _, rfl, rfl, es, ⟨C.size, C.copy, fun q e h => ?_, fun b hb => ?_, C.oneJ, C.oneK⟩, ky⟩
        · obtain ⟨a, x, y⟩ := C.from_ q e h; exact ⟨a, more a x, y⟩
        · rw [tk] at hb
          rcases List.mem_append.1 hb with hb | hb
          · exact C.all b hb
          · obtain rfl := List.mem_singleton.1 hb; exact .inl ⟨x', hx', prog⟩
      · rw [S.rel.ctx.keys]
        cases hkk : infoKeys.findIdx? (fun x => decide (x = (t.ctx.txn.keys[a.indexInTxn]?.map (·.bytes)).getD ByteArray.empty)) with
        | none => exact Looks.fail _ _
        | some k =>
          dsimp only
          obtain ⟨hk1, hk2, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hkk
          simp only [decide_eq_true_eq] at hk2
          refine Looks.bind (caller_account S cj cf infosVa raw k a.isWritable) fun ca ca' q => ?_
          obtain ⟨n, cp⟩ := q
          have get : ∀ {α : Type} (xs : Array α) (x : α) (q : Nat) (y : α), (xs.push x)[q]? = some y → xs[q]? = some y ∨ (q = xs.size ∧ x = y) := fun xs x q y h => by
            rw [Array.getElem?_push] at h
            split at h
            · exact .inr ⟨‹_›, Option.some.inj h⟩
            · exact .inl h
          have new : ∀ (q : Nat) (e : Entry), es[q]? = some e → idxOf instr e.j ≠ a.indexInTxn := fun q e h c => by
            obtain ⟨b, hb, hb1, -⟩ := C.from_ q e h
            obtain ⟨z, hz, hz'⟩ := List.mem_take_iff_getElem.1 hb
            have hf := (Array.findIdx?_eq_some_iff_getElem.1 fresh).2.2 z (by omega)
            simp only [Array.getElem_toList] at hz'
            rw [hz', hb1, c] at hf; simp at hf
          refine Looks.pure ⟨_, _, rfl, rfl, es.push ⟨a.indexInCaller, k, n, a.isWritable⟩, ⟨⟨by simp [C.size.1], by simp [C.size.2]⟩, fun q e h => ?_, fun q e h => ?_, fun b hb => ?_, fun q q' e e' h h' nq => ?_, fun q q' e e' h h' nq => ?_⟩, fun q e h => ?_⟩
          · rcases get _ _ _ _ h with h | ⟨rfl, rfl⟩
            · obtain ⟨y1, y2, y3, c1, c2, z1, z2, z3⟩ := C.copy q e h
              have l1 := (Array.getElem?_eq_some_iff.1 z1).1; have l2 := (Array.getElem?_eq_some_iff.1 z2).1
              exact ⟨y1, y2, y3, c1, c2, by rw [Array.getElem?_push_lt l1, ← Array.getElem?_eq_getElem l1]; exact z1, by rw [Array.getElem?_push_lt l2, ← Array.getElem?_eq_getElem l2]; exact z2, z3⟩
            · exact ⟨cj, cf, by rw [← hk]; exact hk1, ca, ca', by rw [← C.size.1]; exact Array.getElem?_push_size .., by rw [← C.size.2]; exact Array.getElem?_push_size .., cp⟩
          · rcases get _ _ _ _ h with h | ⟨rfl, rfl⟩
            · obtain ⟨a, x, y⟩ := C.from_ q e h; exact ⟨a, more a x, y⟩
            · exact ⟨a, by rw [tk]; simp, ci.symm, rfl, al.key a mem⟩
          · rw [tk] at hb
            rcases List.mem_append.1 hb with hb | hb
            · rcases C.all b hb with h | ⟨q, e, h1, h2⟩
              · exact .inl h
              · have l := (Array.getElem?_eq_some_iff.1 h1).1
                exact .inr ⟨q, e, by rw [Array.getElem?_push_lt l, ← Array.getElem?_eq_getElem l]; exact h1, h2⟩
            · obtain rfl := List.mem_singleton.1 hb
              exact .inr ⟨es.size, _, Array.getElem?_push_size .., ci⟩
          · rcases get _ _ _ _ h with h | ⟨rfl, rfl⟩
            · rcases get _ _ _ _ h' with h' | ⟨rfl, rfl⟩
              · exact C.oneJ q q' e e' h h' nq
              · exact fun c => new q e h (by rw [c]; exact ci)
            · rcases get _ _ _ _ h' with h' | ⟨rfl, rfl⟩
              · exact fun c => new q' e' h' (by rw [← c]; exact ci)
              · exact (nq rfl).elim
          · -- One description has one key, and one account has that key first.
            have apart : ∀ (q : Nat) (e : Entry), es[q]? = some e → e.k ≠ k := fun q e h c => by
              have h1 := ky q e h
              rw [c, Array.getElem?_eq_getElem hk1, hk2] at h1
              have h1 := Option.some.inj h1
              obtain ⟨b, hb, hb1, -, k1, hk1'⟩ := C.from_ q e h
              obtain ⟨k2, hk2'⟩ := al.key a mem
              obtain ⟨l1, e1, m1⟩ := Array.findIdx?_eq_some_iff_getElem.1 hk1'
              obtain ⟨l2, e2, m2⟩ := Array.findIdx?_eq_some_iff_getElem.1 hk2'
              simp only [decide_eq_true_eq] at e1 e2
              rw [← hb1, Array.getElem?_eq_getElem l1, Array.getElem?_eq_getElem l2] at h1
              simp only [Option.map_some, Option.getD_some] at h1
              have kk : t.ctx.txn.keys[a.indexInTxn] = t.ctx.txn.keys[b.indexInTxn] := by
                generalize t.ctx.txn.keys[a.indexInTxn] = u at h1 ⊢; generalize t.ctx.txn.keys[b.indexInTxn] = v at h1 ⊢
                cases u; cases v; simp only at h1; subst h1; rfl
              refine new q e h (hb1.symm.trans ?_)
              rcases Nat.lt_trichotomy b.indexInTxn a.indexInTxn with x | x | x
              · have := m2 _ x; simp only [decide_eq_true_eq] at this; exact (this (kk.symm.trans e2)).elim
              · exact x
              · have := m1 _ x; simp only [decide_eq_true_eq] at this; exact (this (kk.trans e1)).elim
            rcases get _ _ _ _ h with h | ⟨rfl, rfl⟩
            · rcases get _ _ _ _ h' with h' | ⟨rfl, rfl⟩
              · exact C.oneK q q' e e' h h' nq
              · exact apart q e h
            · rcases get _ _ _ _ h' with h' | ⟨rfl, rfl⟩
              · exact fun c => apart q' e' h' c.symm
              · exact (nq rfl).elim
          · rcases get _ _ _ _ h with h | ⟨rfl, rfl⟩
            · exact ky q e h
            · rw [Array.getElem?_eq_getElem hk1, hk2, ci]
  · exact ⟨#[], ⟨⟨rfl, rfl⟩, fun q e h => by simp at h, fun q e h => by simp at h, fun a h => by simp at h, fun q _ e _ h => by simp at h, fun q _ e _ h => by simp at h⟩, fun q e h => by simp at h⟩

/-- **The same instruction is invoked, with the same accounts.** -/
theorem asked_same (S : Seen T₀ instr regions metas ch ne f f' s t) (instrVa infosVa cnt seedsVa seedsCnt : Nat)
    (progs : ∀ (j : Nat) (x x' : Account), j < instr.accounts.size → s.ctx.txn.accounts[idxOf instr j]? = some x → t.ctx.txn.accounts[idxOf instr j]? = some x' → x.executable = x'.executable ∧ (x'.executable = true → x.data.size = x'.data.size))
    (sizes : s.ctx.txn.accounts.size = t.ctx.txn.accounts.size) :
    Looks s t (asked instrVa infosVa cnt seedsVa seedsCnt) (asked instrVa infosVa cnt seedsVa seedsCnt) fun x y => x.1 = y.1 ∧ Allowed t.ctx.txn instr y.1 ∧ infosVa + cnt * 56 ≤ inputRegionStart.toNat ∧
      (∃ l, t.vm.mem.translate t.memCfg (UInt64.ofNat infosVa) (cnt * 56) false = some l ∨ cnt = 0) ∧ ∃ es, Copies (planOf regions ch ne) T₀ instr regions infosVa cnt y.1 t y.1.accounts.size es x.2 y.2 := by
  unfold asked askedK
  have R := Looks.rel S.rel
  refine Looks.bind (Looks.charge S.rel _) fun _ _ _ => Looks.bind (Looks.of_same S.rel (fun c => Alike.instruction _) (Quiet.translateInstruction _) (Quiet.translateInstruction _)) fun ci ci' e => ?_
  subst e
  refine Looks.getCtx ?_
  have ix : s.ctx.instr = instr := S.rel.ctx.instr.trans S.caller.ix
  have pk : s.ctx.txn.programKey? s.ctx.instr = t.ctx.txn.programKey? t.ctx.instr := by unfold TxnCtx.programKey?; rw [S.rel.ctx.keys, S.rel.ctx.instr]
  have pi : ∀ si, prepareInstruction s.ctx.txn s.ctx.instr ci si = prepareInstruction t.ctx.txn t.ctx.instr ci si := fun si => by
    unfold prepareInstruction checkPrivileges; rw [S.rel.ctx.keys, S.rel.ctx.instr]
  rw [pk]
  cases t.ctx.txn.programKey? t.ctx.instr with
  | none => exact Looks.fail _ _
  | some p =>
    dsimp only
    refine Looks.bind (Looks.of_same S.rel (fun c => Alike.signers _ _ _) (Quiet.translateSigners _ _ _) (Quiet.translateSigners _ _ _)) fun si si' e => ?_
    subst e
    refine Looks.ite (fun _ => Looks.fail_bind _ _ _) fun _ => ?_
    rw [pi]
    cases hp : prepareInstruction t.ctx.txn t.ctx.instr ci si with
    | error e => exact Looks.fail_bind _ _ _
    | ok callee =>
      rw [S.caller.ix] at hp
      have al := allowed S.caller.known.few hp
      dsimp only
      refine Looks.bind (R := fun a b => a = callee ∧ b = callee) (Looks.pure ⟨rfl, rfl⟩) fun a b e => ?_
      obtain ⟨rfl, rfl⟩ := e
      refine Looks.ite (fun _ => Looks.fail_bind _ _ _) fun lo => ?_
      have lo : infosVa + satMul cnt (CpiAbi.infoSize .c) < inputRegionStart.toNat ∧ satMul cnt (CpiAbi.infoSize .c) = cnt * 56 := by
        have x : min (infosVa + min (cnt * 56) (2 ^ 64 - 1)) (2 ^ 64 - 1) < 17179869184 := Nat.lt_of_not_ge lo
        show infosVa + min (cnt * 56) (2 ^ 64 - 1) < 17179869184 ∧ min (cnt * 56) (2 ^ 64 - 1) = cnt * 56
        omega
      obtain ⟨lo, l2⟩ := lo
      rw [l2] at lo ⊢
      refine Looks.bind (Looks.slice S.rel _ _) fun u v q => Looks.ite (fun _ => Looks.fail_bind _ _ _) fun _ => Looks.bind (Looks.charge S.rel _) fun _ _ _ => ?_
      obtain ⟨g, tr⟩ := q
      refine Looks.bind (Looks.of_same S.rel (fun c => Sim.readSlice (t := with_ t c) g) (Quiet.readSlice _ _) (Quiet.readSlice _ _)) fun raw raw' e => ?_
      subst e
      refine Looks.bind (Looks.forIn_range cnt (fun i a b => a = b ∧ a.size = i) (fun i a b _ h => ?_) ⟨rfl, rfl⟩) fun keys keys' h => ?_
      · obtain ⟨rfl, h⟩ := h
        refine Looks.bind (Looks.of_sim S.rel (fun c => Sim.ld _ _ _ ⟨8, rfl⟩) (Quiet.ld _ _ _) (Quiet.ld _ _ _)) fun x y q => ?_
        obtain ⟨c, rfl, gd, -⟩ := q
        refine Looks.bind (Looks.of_same S.rel (fun c => Sim.readBytes (t := with_ t c) gd) (Quiet.readBytes _ _) (Quiet.readBytes _ _)) fun u v e => ?_
        subst e
        exact Looks.pure ⟨_, _, rfl, rfl, rfl, by simp [h]⟩
      · obtain ⟨rfl, hk⟩ := h
        refine Looks.bind (accounts_same S al infosVa cnt raw keys hk (fun b hb x x' h1 h2 => ?_) sizes) fun cas cas' q => Looks.pure ⟨rfl, al, Nat.le_of_lt lo, ?_, q⟩
        · obtain ⟨y1, _, y3⟩ := al.first b hb
          rw [← y3] at h1 h2
          exact progs _ x x' y1 h1 h2
        · rcases tr with h | ⟨l, _, h⟩
          · exact ⟨⟨.unmapped, 0⟩, .inr (by omega)⟩
          · exact ⟨l, .inl h⟩

end

/-! ## How long its data is -/

/-- What is so of the result, when there is one. -/
def Ends {α : Type} (x : SysM α) (Q : α → Prop) : Prop := ∀ s a s', exec x s = (.ok a, s') → Q a

namespace Ends
variable {α β : Type} {Q : β → Prop}

theorem bind {x : SysM α} {f : α → SysM β} {R : α → Prop} (h : Ends x R) (hf : ∀ a, R a → Ends (f a) Q) : Ends (x >>= f) Q := fun s b s' e => by
  obtain ⟨a, s₁, e1, e2⟩ := Cpi.Kept.ok_bind e
  exact hf a (h s a s₁ e1) s₁ b s' e2
theorem after {x : SysM α} {f : α → SysM β} (hf : ∀ a, Ends (f a) Q) : Ends (x >>= f) Q := bind (R := fun _ => True) (fun _ _ _ _ => trivial) fun a _ => hf a
theorem pure {b : β} (h : Q b) : Ends (Pure.pure b : SysM β) Q := fun _ _ _ e => by cases e; exact h
theorem fail (e : SyscallErr) : Ends (Sys.fail e : SysM β) Q := fun _ _ _ h => by cases h
theorem fail_bind (e : SyscallErr) (f : α → SysM β) : Ends ((Sys.fail e : SysM α) >>= f) Q := fun _ _ _ h => by cases h
theorem ite {c : Prop} [Decidable c] {x y : SysM β} (h : c → Ends x Q) (h' : ¬ c → Ends y Q) : Ends (if c then x else y) Q := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem slice (l : Option Loc) (n : Nat) : Ends (Sys.readSlice l n) fun b => b.size ≤ n := fun s b s' e => by
  cases l with
  | none => cases e; simp
  | some l => cases e; show ((s.vm.mem.bytes l.region).extract l.off (l.off + n)).size ≤ n; rw [ByteArray.size_extract]; omega

theorem instruction (va : Nat) : Ends (Sys.translateInstruction .c va) fun ci => ci.data.size ≤ 10240 := by
  unfold Sys.translateInstruction
  refine after fun _ => after fun raw => ?_
  dsimp only
  split
  · refine after fun _ => after fun _ => after fun _ => after fun _ => ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun le => after fun _ => after fun _ => after fun _ => ?_
    exact bind (slice _ _) fun b h => pure (Nat.le_trans h (by unfold maxCpiInstrDataLen at le; omega))
  · refine after fun _ => after fun _ => after fun _ => ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun le => after fun _ => after fun _ => after fun _ => ?_
    exact bind (slice _ _) fun b h => pure (Nat.le_trans h (by unfold maxCpiInstrDataLen at le; omega))

end Ends

theorem prepared_data {T : TxnCtx} {instr callee : InstrInfo} {ci : CpiInstr} {signers : Array ByteArray} (h : prepareInstruction T instr ci signers = .ok callee) : callee.data = ci.data := by
  unfold prepareInstruction at h
  simp only [Bind.bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl)

/-- An instruction that is invoked has no more than 10 KB of data. -/
theorem asked_data (a b c d e : Nat) : Ends (asked a b c d e) fun x => x.1.data.size ≤ 10240 := by
  unfold asked askedK
  refine .after fun _ => .bind (.instruction _) fun ci le => .after fun ctx => ?_
  dsimp only
  cases ctx.txn.programKey? ctx.instr with
  | none => exact .fail _
  | some p =>
    refine .after fun signers => .ite (fun _ => .fail_bind _ _) fun _ => ?_
    cases hp : prepareInstruction ctx.txn ctx.instr ci signers with
    | error e => exact .fail_bind _ _
    | ok callee =>
      refine .bind (R := fun x => x = callee) (.pure rfl) fun x hx => ?_
      subst hx
      refine .ite (fun _ => .fail_bind _ _) fun _ => .after fun _ => .ite (fun _ => .fail_bind _ _) fun _ => .after fun _ => .after fun _ => .after fun _ => .after fun _ => .pure ?_
      show x.data.size ≤ 10240
      rw [prepared_data hp]; exact le

#assert_std_axioms core_eq asked_leads asked_same asked_data
end SolanaLift.Layout

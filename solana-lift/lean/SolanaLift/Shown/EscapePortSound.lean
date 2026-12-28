-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItemOpen

/-!
# The three consent records read by the emitted escape program

On the accepted path all three checks see the same memory, after the handler
has computed its message. The records are owned by this program. Each names
the vault, the message, and its own position in the policy. No unfinished
signature run suffices. This proves the checks on the records, not the
correctness of the hash permutation or a history of the runs.
-/
namespace SolanaLift.Shown.EscapeItem.PortOut
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Vault.Crossing (xAt)
set_option autoImplicit false

variable {S : Runtime} {fs : List Stm} {n d : Nat} {m m' : GuestMem}

/-- Both sides actually read each of the four words and they agree. -/
def Equal32 (g : GuestMem) (a b : E) (oa ob : Nat) : Prop :=
  ∀ i, i < 4 → ∃ x, (w8 a (oa + 8 * i)).val g = some x ∧ (w8 b (ob + 8 * i)).val g = some x

/-- A successful 32-byte comparison preserves the input memory and supplies
all four word pairs there, including when the two offsets differ. -/
theorem Equal32.of_same {r oa ob : Nat} {a b : E}
    (h : (same r 32 a b oa ob).eval S fs (n + 1) d m = .ok m') :
    m' = m ∧ Equal32 m a b oa ob :=
  same_words h

structure Finished (g : GuestMem) (r device : E) : Prop where
  owner : Equal32 g r pid aOwner 0
  size : (w8 r aLen).val g = some (.ofNat Consent.runLen)
  magic : (w8 r aData).val g = some (word "SSQRUN01")
  kind : (w8 r (aData + Consent.rOp)).val g = some (.ofNat Consent.kConsent)
  complete : (w8 r (aData + Consent.rLeft)).val g = some 0
  vault : Equal32 g r (acct 4) (aData + Consent.rVault) aKey
  digest : Equal32 g r (lit Out.oMsg) (aData + Consent.rMessage) 0
  key : Equal32 g r device (aData + Consent.rKey) 0
  leaf : (w8 r (aData + Consent.rWhich)).val g = some (.ofNat Consent.lastKey)

private theorem literal {a : E} {x : UInt64} {r : Nat}
    (h : (must r (Kit.eq a (.lit x))).eval S fs (n + 1) d m = .ok m') :
    m' = m ∧ a.val m = some x := by
  obtain ⟨t, rfl⟩ := must_ok h
  obtain ⟨_, ha, hx⟩ := eq_held t
  cases hx
  exact ⟨rfl, ha⟩

private def approval (r dev : E) : Stm := .all [
  Consent.agreed r (acct 4) (lit Out.oMsg) dev,
  must 1759 (Kit.eq (w8 r (aData + Consent.rWhich)) (lit Consent.lastKey))]

private theorem approval_ok {r dev : E}
    (h : (approval r dev).eval S fs (n + 1) d m = .ok m') :
    m' = m ∧ Finished m r dev := by
  unfold approval at h
  obtain ⟨_, agree, last⟩ := all_ok h
  unfold Consent.agreed at agree
  obtain ⟨_, run, h1⟩ := all_ok agree
  unfold Consent.isRun at run
  obtain ⟨_, own, h2⟩ := all_ok run
  unfold owned at own
  obtain ⟨rfl, owner⟩ := Equal32.of_same own
  obtain ⟨_, h3, h4⟩ := all_ok h2
  obtain ⟨rfl, size⟩ := literal h3
  obtain ⟨rfl, magic⟩ := literal h4
  obtain ⟨_, h5, h6⟩ := all_ok h1
  obtain ⟨rfl, kind⟩ := literal h5
  obtain ⟨_, h7, h8⟩ := all_ok h6
  obtain ⟨rfl, complete⟩ := literal h7
  obtain ⟨_, h9, h10⟩ := all_ok h8
  obtain ⟨rfl, vault⟩ := Equal32.of_same h9
  obtain ⟨_, h11, h12⟩ := all_ok h10
  obtain ⟨rfl, msg⟩ := Equal32.of_same h11
  obtain ⟨rfl, key⟩ := Equal32.of_same h12
  obtain ⟨rfl, leaf⟩ := literal last
  exact ⟨rfl, owner, size, magic, kind, complete, vault, msg, key, leaf⟩

def deviceAt (i : Nat) : E := at_ xAt + lit (32 + i * 32)
def Three (g : GuestMem) : Prop :=
  ∀ i, i < 3 → Finished g (acct (7 + i)) (deviceAt i)

private def threeChecks : Stm := .all <| (List.range 3).map fun i => approval (acct (7 + i)) (deviceAt i)

private theorem three_ok (h : threeChecks.eval S fs (n + 1) d m = .ok m') : Three m := by
  change (Stm.all [approval (acct 7) (deviceAt 0), approval (acct 8) (deviceAt 1),
    approval (acct 9) (deviceAt 2)]).eval S fs (n + 1) d m = .ok m' at h
  obtain ⟨_, a₁, rest₁⟩ := all_ok h
  obtain ⟨rfl, a⟩ := approval_ok a₁
  obtain ⟨_, b₁, c₁⟩ := all_ok rest₁
  obtain ⟨rfl, b⟩ := approval_ok b₁
  obtain ⟨_, c⟩ := approval_ok c₁
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact a
  · exact b
  · exact c

private theorem seq_ok {a b : Stm} {g g' : GuestMem} (h : (Stm.seq a b).eval S fs (n + 1) d g = .ok g') :
    ∃ u, a.eval S fs (n + 1) d g = .ok u ∧ b.eval S fs (n + 1) d u = .ok g' := Res.bind_ok h

private theorem ok_seq {a b : Stm} {g u g' : GuestMem} (ha : a.eval S fs (n + 1) d g = .ok u)
    (hb : b.eval S fs (n + 1) d u = .ok g') : (Stm.seq a b).eval S fs (n + 1) d g = .ok g' := by
  change (a.eval S fs (n + 1) d g).bind (b.eval S fs (n + 1) d) = _
  rw [ha]; exact hb

/-- Split a sequence before a check while retaining its actual input memory. -/
private def cut : Nat → Stm → Stm × Stm
  | 0, s => (.skip, s)
  | k + 1, .seq a b => (.seq a (cut k b).1, (cut k b).2)
  | _ + 1, s => (s, .skip)

private theorem cut_ok : ∀ (k : Nat) (s : Stm) {g g' : GuestMem},
    s.eval S fs (n + 1) d g = .ok g' →
    ∃ u, (cut k s).1.eval S fs (n + 1) d g = .ok u ∧ (cut k s).2.eval S fs (n + 1) d u = .ok g'
  | 0, _, _, _, h => ⟨_, rfl, h⟩
  | k + 1, .seq a b, g, g', h => by
    obtain ⟨u, ha, hb⟩ := seq_ok h
    obtain ⟨v, hv, post⟩ := cut_ok k b hb
    exact ⟨v, ok_seq ha hv, post⟩
  | _ + 1, .skip, _, _, h | _ + 1, .st .., _, _, h | _ + 1, .sys .., _, _, h
  | _ + 1, .ask .., _, _, h | _ + 1, .refuse .., _, _, h | _ + 1, .unless .., _, _, h
  | _ + 1, .ite .., _, _, h | _ + 1, .loop .., _, _, h | _ + 1, .call .., _, _, h
  | _ + 1, .raw .., _, _, h => ⟨_, h, rfl⟩

/-- The first 17 statements of publicShare open the holding record. The
first 23 of the port check read the policy and state and form the message. -/
def beforeApprovals : Stm := .seq (cut 17 take).1 (cut 23 check).1

/-! What comes at the two cuts, as equations of programs, so that no step below runs one. -/

private theorem at_check : (cut 17 take).2 = .seq check (cut 18 take).2 := rfl
private theorem at_approvals : (cut 23 check).2 = .seq threeChecks (cut 24 check).2 := rfl

theorem take_checked (h : take.eval S fs (n + 1) d m = .ok m') :
    ∃ g, beforeApprovals.eval S fs (n + 1) d m = .ok g ∧ Three g := by
  obtain ⟨u, pre, tail⟩ := cut_ok 17 take h
  rw [at_check] at tail
  obtain ⟨_, checked, _⟩ := seq_ok tail
  obtain ⟨g, read, tail'⟩ := cut_ok 23 check checked
  rw [at_approvals] at tail'
  obtain ⟨_, all, _⟩ := seq_ok tail'
  exact ⟨g, ok_seq pre read, three_ok all⟩

/-- From an accepted binary invocation with the port opcode to the three
completed runs in the memory at the actual authorization point. -/
theorem accepted_port {out : Assembled} (b : image = .ok out)
    {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (E : Entry vm) (F : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v) :
    ∃ g c A L D l, Began vm.mem g c A L D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat op) →
       ∃ n m, beforeApprovals.eval S functions (n + 1) 1 g = .ok m ∧ Three m) := by
  have run := accepted_means b hS E e
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := by
    cases k with
    | zero => cases run
    | succ n => exact ⟨n, rfl⟩
  have hdisp : dispatch = mainOf handlers fHandlers := rfl
  rw [hdisp] at run
  have hnd : (handlers.map (·.1)).Nodup := by decide
  have hsm : ∀ x ∈ handlers, x.1 < 256 := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) x hx)
  obtain ⟨m0, m1, tag, F1, h0, read, K1, -, x, hx, rfl, m', r, -⟩ :=
    table_runs (fs := functions) (hs := handlers) (first := fHandlers) (fun j x hx => by rw [Nat.zero_add]; exact fn_handler hx) hnd hsm F run
  obtain ⟨c, A, L, D, l, K0, w⟩ := walked F h0
  have t0 : tagAt = heap + 1176 := rfl
  have byte : (w1 ixd).val m0 = vm.mem.load .b1 (.ofNat D) := by
    rw [w1, ixd, ld_at w.data, off_zero, UInt64.add_zero]
    have := w.high; have := w.low
    exact K0.load F (by rw [lit_toNat (by omega)]; intro y hy; cases List.mem_singleton.1 hy; right; simp only [heap, input] at *; omega)
  have first := byte.symm.trans read
  have B : Began vm.mem m1 c A L D l := ⟨F1, w.keeps K0.flat K1 (by intro y hy; cases List.mem_singleton.1 hy; simp only [t0, heap, input]; omega),
    K0.trans (K1.widen fun y hy => by cases List.mem_singleton.1 hy; exact ⟨_, List.mem_singleton_self _, by simp only [t0]; omega⟩)⟩
  refine ⟨m1, c, A, L, D, l, B, fun isPort => ?_⟩
  have eqx : x = (op, take) := handler_unique hnd hsm hx (by simp [handlers]) (Option.some.inj (first.symm.trans isPort))
  subst eqx
  cases n with
  | zero => cases r
  | succ n => exact ⟨n, take_checked r⟩

#assert_std_axioms Equal32.of_same take_checked accepted_port

end SolanaLift.Shown.EscapeItem.PortOut

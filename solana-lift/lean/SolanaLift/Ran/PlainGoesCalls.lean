-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.PlainGoes

/-!
# The specification comes back from a call that `runtimeOf` answers

The clock, the rent, the functions of memory, the test of a point and what is told to who called, each by itself; and then all eleven at once, `plain_goes`: the specification's handler comes back with the answer of `runtimeOf`, and has charged `costOf`.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm Refine Refine.Sys Cpi PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt
open Svm (SysState SysM)

set_option autoImplicit false

section
variable {σ : SysState}

theorem out_goes (l : Lower σ.memCfg) {f : Svm.FeatureSet} (hf : σ.ctx.features = f) (dep : σ.ctx.isDeprecated = false) {a : UInt64} {b : List UInt8} {n cost : Nat} {g' : Sbpf.GuestMem} (o : One σ.vm.mem) (h : write b a (guest σ.vm.mem) = some g')
    (e : b.length = n) (pos : 0 < n) (small : n ≤ 40) (lim : withinSysvar f [a]) (u : cost ≤ σ.vm.cu) : ∃ k, Ret (Svm.Sys.sysvarOut a.toNat 8 n cost) σ (some k) (withCu σ cost) := by
  subst hf
  obtain ⟨al, low⟩ := lim
  obtain ⟨k, t, un, ea, host⟩ := wrote_there o l h e pos
  have := base_even k.region
  exact ⟨k, Ret.sysvarOut u dep (fun ⟨h1, h2⟩ => by have := low h1; have e : Svm.inputRegionStart.toNat = 0x400000000 := rfl; omega)
    (Ret.translateMut_one (by unfold Svm.Sys.longMax; omega) (by rw [UInt64.ofNat_toNat]; exact t) un fun _ => by show σ.vm.mem.hostAddr k % 8 = 0; rw [host]; omega)⟩

theorem clock_goes {clock : Svm.ClockSysvar} (hc : σ.ctx.sysvars.clock = some clock) (dep : σ.ctx.isDeprecated = false) (o : One σ.vm.mem) (l : Lower σ.memCfg) {a r : UInt64} {v w x y : Nat} {g' : Sbpf.GuestMem}
    (h : doClock clock [a] (guest σ.vm.mem) = some (r, g')) (lim : withinSysvar σ.ctx.features [a]) (u : 140 ≤ σ.vm.cu) : ∃ σ', Ret (Svm.Sys.getClock a.toNat v w x y) σ () σ' ∧ σ'.vm.cu + 140 = σ.vm.cu := by
  obtain ⟨k, hk⟩ := out_goes l rfl dep o (n := 40) (wrote h).2 (by rw [List.length_append, leB_length, stampOf_length]) (by decide) (by decide) lim u
  unfold Svm.Sys.getClock
  refine goes_bind hk (goes_bind (Ret.getCtx _) ?_)
  dsimp only [withCu]
  rw [hc]
  exact goes_bind (Ret.writeBytes _ _ _) ⟨_, Ret.setR0 _ _, by show σ.vm.cu - 140 + 140 = _; omega⟩

theorem rent_goes {rent : Svm.RentSysvar} (hc : σ.ctx.sysvars.rent = some rent) (dep : σ.ctx.isDeprecated = false) (o : One σ.vm.mem) (l : Lower σ.memCfg) {a r : UInt64} {v w x y : Nat} {g' : Sbpf.GuestMem}
    (h : doRent rent [a] (guest σ.vm.mem) = some (r, g')) (lim : withinSysvar σ.ctx.features [a]) (u : 124 ≤ σ.vm.cu) : ∃ σ', Ret (Svm.Sys.getRent a.toNat v w x y) σ () σ' ∧ σ'.vm.cu + 124 = σ.vm.cu := by
  obtain ⟨k, hk⟩ := out_goes l rfl dep o (n := 24) (wrote h).2 (by rw [List.length_append, List.length_append, leB_length, leB_length, leB_length]) (by decide) (by decide) lim u
  unfold Svm.Sys.getRent
  refine goes_bind hk (goes_bind (Ret.getCtx _) ?_)
  dsimp only [withCu]
  rw [hc]
  exact goes_bind (Ret.writeBytes _ _ _) ⟨_, Ret.setR0 _ _, by show σ.vm.cu - 124 + 124 = _; omega⟩

theorem core_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {a b n : UInt64} {g' : Sbpf.GuestMem} (r : Readable (guest σ.vm.mem) b n.toNat) (h : write (Vault.bytesAt (guest σ.vm.mem) b n.toNat) a (guest σ.vm.mem) = some g') :
    ∃ σ', Ret (Svm.Sys.memmoveCore a.toNat b.toNat n.toNat) σ () σ' ∧ σ'.vm.cu = σ.vm.cu := by
  by_cases z : n.toNat = 0
  · rw [z]; exact ⟨σ, Ret.memmoveCore_zero _ _ _, rfl⟩
  · have := readable_low (guest_flat o) r (by omega)
    obtain ⟨q, t, u, -, -, -⟩ := whole_there o l r (by omega)
    obtain ⟨k, t', u', -, -⟩ := wrote_there o l h (bytesAt_length _ _ _) (by omega)
    exact ⟨_, Ret.memmoveCore (by unfold Svm.Sys.longMax; omega) z (by rw [UInt64.ofNat_toNat]; exact t') u' (by rw [UInt64.ofNat_toNat]; exact t) u, rfl⟩

theorem move_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {a b n r : UInt64} {v w : Nat} {g' : Sbpf.GuestMem} (h : doMove [a, b, n] (guest σ.vm.mem) = some (r, g')) (u : costBytes [a, b, n] ≤ σ.vm.cu) :
    ∃ σ', Ret (Svm.Sys.memmove a.toNat b.toNat n.toNat v w) σ () σ' ∧ σ'.vm.cu + costBytes [a, b, n] = σ.vm.cu := by
  simp only [doMove, costBytes] at h u ⊢
  split at h
  · rename_i rb
    unfold Svm.Sys.memmove
    refine goes_bind (Ret.chargeMemOp u) (goes_bind (Ret.setR0 _ _) ?_)
    obtain ⟨σ', h', e⟩ := core_goes (σ := withR0 (withCu σ (max 10 (n.toNat / 250))) 0) o l rb (wrote h).2
    exact ⟨σ', h', by rw [e]; show σ.vm.cu - _ + _ = _; omega⟩
  · cases h

theorem copy_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {a b n r : UInt64} {v w : Nat} {g' : Sbpf.GuestMem} (h : doCopy [a, b, n] (guest σ.vm.mem) = some (r, g')) (u : costBytes [a, b, n] ≤ σ.vm.cu) :
    ∃ σ', Ret (Svm.Sys.memcpy a.toNat b.toNat n.toNat v w) σ () σ' ∧ σ'.vm.cu + costBytes [a, b, n] = σ.vm.cu := by
  simp only [doCopy, costBytes] at h u ⊢
  split at h
  · rename_i rb
    unfold Svm.Sys.memcpy
    refine goes_bind (Ret.chargeMemOp u) (goes_bind (Ret.setR0 _ _) ?_)
    obtain ⟨σ', h', e⟩ := core_goes (σ := withR0 (withCu σ (max 10 (n.toNat / 250))) 0) o l rb.1 (wrote h).2
    refine ⟨σ', Ret.ite_neg ?_ h', by rw [e]; show σ.vm.cu - _ + _ = _; omega⟩
    have := rb.2
    simp only [Svm.Sys.overlaps, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  · cases h

theorem set_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {a x n r : UInt64} {v w : Nat} {g' : Sbpf.GuestMem} (h : doSet [a, x, n] (guest σ.vm.mem) = some (r, g')) (u : costBytes [a, x, n] ≤ σ.vm.cu) :
    ∃ σ', Ret (Svm.Sys.memset a.toNat x.toNat n.toNat v w) σ () σ' ∧ σ'.vm.cu + costBytes [a, x, n] = σ.vm.cu := by
  simp only [doSet, costBytes] at h u ⊢
  unfold Svm.Sys.memset
  refine goes_bind (Ret.setR0 _ _) (goes_bind (Ret.chargeMemOp u) ?_)
  by_cases z : n.toNat = 0
  · exact ⟨_, Ret.ite_pos z (Ret.pure _ _), by show σ.vm.cu - max 10 (n.toNat / 250) + max 10 (n.toNat / 250) = _; omega⟩
  · obtain ⟨k, t, un, ea, -⟩ := wrote_there o l (wrote h).2 List.length_replicate (by omega)
    have small : n.toNat ≤ Svm.Sys.longMax := by
      have := (write_ok (guest_flat o) (wrote h).2).1
      obtain ⟨h, s⟩ := write_fill (wrote h).2
      have r := (fill_ok _ (guest_flat o) s h).2.1
      rw [UInt64.ofNat_toNat, List.length_replicate] at r
      have := readable_low (guest_flat o) r (by omega)
      unfold Svm.Sys.longMax; omega
    exact ⟨_, Ret.ite_neg z (Ret.bind (Ret.translateMut_slice (l := k) small z (by rw [UInt64.ofNat_toNat]; exact t) un) (Ret.writeBytes _ _ _)), by show σ.vm.cu - max 10 (n.toNat / 250) + max 10 (n.toNat / 250) = _; omega⟩

theorem compare_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {a b n out r : UInt64} {v : Nat} {g' : Sbpf.GuestMem} (h : doCompare [a, b, n, out] (guest σ.vm.mem) = some (r, g')) (lim : withinCompare [a, b, n, out])
    (u : costBytes [a, b, n, out] ≤ σ.vm.cu) : ∃ σ', Ret (Svm.Sys.memcmp a.toNat b.toNat n.toNat out.toNat v) σ () σ' ∧ σ'.vm.cu + costBytes [a, b, n, out] = σ.vm.cu := by
  simp only [doCompare, costBytes, withinCompare] at h u lim ⊢
  split at h
  · rename_i rr
    obtain ⟨k, t, un, ea, host⟩ := wrote_there o l (wrote h).2 (leB_length _ _) (by decide)
    have := base_even k.region
    have both : ∀ {x : UInt64}, Readable (guest σ.vm.mem) x n.toNat → ∃ q z, Ret (Svm.Sys.sliceLd x.toNat 1 n.toNat) (withCu (withR0 σ 0) (max 10 (n.toNat / 250))) q (withCu (withR0 σ 0) (max 10 (n.toNat / 250))) ∧
        Ret (Svm.Sys.readSlice q n.toNat) (withCu (withR0 σ 0) (max 10 (n.toNat / 250))) z (withCu (withR0 σ 0) (max 10 (n.toNat / 250))) := fun {x} hx => by
      obtain ⟨q, hq⟩ := slice_goes (σ := withCu (withR0 σ 0) (max 10 (n.toNat / 250))) o l (al := 1) hx fun _ => .inl rfl
      exact ⟨q, _, hq, (slice_at (σ := withCu (withR0 σ 0) (max 10 (n.toNat / 250))) o l hq).2.2.2 _ rfl⟩
    obtain ⟨q, z, h1, h2⟩ := both rr.1
    obtain ⟨q', z', h1', h2'⟩ := both rr.2
    unfold Svm.Sys.memcmp
    exact goes_bind (Ret.setR0 _ _) (goes_bind (Ret.chargeMemOp u) (goes_bind h1 (goes_bind h1' (goes_bind (Ret.translateMut_one (l := k) (by decide) (by rw [UInt64.ofNat_toNat]; exact t) un fun _ => by
      show σ.vm.mem.hostAddr k % 4 = 0; rw [host]; omega) (goes_bind h2 (goes_bind h2' ⟨_, Ret.writeBytes _ _ _, by show σ.vm.cu - _ + _ = _; omega⟩))))))
  · cases h

theorem return_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) (known : ∃ k, σ.ctx.txn.programKey? σ.ctx.instr = some k) {p n r : UInt64} {v w x : Nat} {g' : Sbpf.GuestMem} (h : doReturn [p, n] (guest σ.vm.mem) = some (r, g'))
    (u : costReturn [p, n] ≤ σ.vm.cu) : ∃ σ', Ret (Svm.Sys.setReturnData p.toNat n.toNat v w x) σ () σ' ∧ σ'.vm.cu + costReturn [p, n] = σ.vm.cu := by
  simp only [doReturn, costReturn] at h u ⊢
  split at h
  · rename_i rr
    obtain ⟨key, hk⟩ := known
    obtain ⟨q, hq⟩ := slice_goes (σ := withCu σ (100 + n.toNat / 250)) o l (al := 1) rr.1 fun _ => .inl rfl
    have rd := (slice_at (σ := withCu σ (100 + n.toNat / 250)) o l hq).2.2.2 _ rfl
    have co : Svm.Sys.satAdd Svm.Sys.syscallBaseCost (n.toNat / Svm.Sys.cpiBytesPerUnit) = 100 + n.toNat / 250 := by
      unfold Svm.Sys.satAdd Svm.Sys.syscallBaseCost Svm.Sys.cpiBytesPerUnit Svm.Bytes.u64Max; have := rr.2; omega
    unfold Svm.Sys.setReturnData
    rw [co]
    refine goes_bind (Ret.charge u) ?_
    rw [ite_eq_right (show ¬ n.toNat > Svm.Sys.returnDataMax by have := rr.2; unfold Svm.Sys.returnDataMax; omega)]
    refine goes_bind hq (goes_bind rd (goes_bind (Ret.getCtx _) ?_))
    dsimp only [withCu]
    rw [hk]
    exact ⟨_, Ret.bind (show Ret _ _ _ _ from rfl) (Ret.setR0 _ _), by show σ.vm.cu - _ + _ = _; omega⟩
  · cases h

/-- The curve is there wherever its feature is. -/
theorem curve_goes {id : Nat} {g : Svm.Sys.CurveGroup} (h : curveOf id = some g) (lim : ∀ be, Svm.Sys.Curve.decode id = some (.secp256r1 be) → σ.ctx.features.active .secp256r1_syscall_enabled = true) : Ret (Svm.Sys.curveGroup id) σ g σ := by
  unfold curveOf at h
  unfold Svm.Sys.curveGroup at h ⊢
  cases hd : Svm.Sys.Curve.decode id with
  | none => rw [hd] at h; cases h
  | some curve =>
    rw [hd] at h
    cases curve with
    | secp256r1 be =>
      dsimp only at h ⊢
      refine Ret.bind (Ret.getCtx _) (Ret.ite_neg (by rw [lim be hd]; decide) ?_)
      cases h; rfl
    | blsPairing be => cases h
    | _ => cases h; rfl

theorem point_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {id p a r : UInt64} {v w : Nat} {g' : Sbpf.GuestMem} (h : doPoint [id, p, a] (guest σ.vm.mem) = some (r, g')) (lim : withinPoint σ.ctx.features [id, p, a])
    (u : costPoint [id, p, a] ≤ σ.vm.cu) : ∃ σ', Ret (Svm.Sys.curveValidatePoint id.toNat p.toNat a.toNat v w) σ () σ' ∧ σ'.vm.cu + costPoint [id, p, a] = σ.vm.cu := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [costPoint, hc, Option.map_some, Option.getD_some] at u ⊢
  have hg := curve_goes hc lim
  have pos := (curve_at hg).2.2
  split at h
  · rename_i rp
    obtain ⟨q, hq⟩ := ld_goes (σ := withCu σ c.costs.validate) o l (al := 1) rp pos rfl
    unfold Svm.Sys.curveValidatePoint Svm.Sys.readCurveBytes
    exact goes_bind hg (goes_bind (Ret.charge u) (goes_bind (Ret.bind hq (Ret.readBytes _ _ _)) ⟨_, Ret.setR0 _ _, by show σ.vm.cu - _ + _ = _; omega⟩))
  · cases h
end

/-! ## All of them -/

/-- **The specification comes back from what `runtimeOf` answers**: where `runtimeOf` answers one of the eleven functions, there are units for it, and the call is `Within` what the specification takes, the specification's handler comes back with that
answer in the first register and that memory, and has charged `costOf`. What is told to who called is kept with the address of the program, so there the table has to have one (`known`). -/
theorem plain_goes {c : Course} (o : c.Older) {s : Svm.VmState} {e : Svm.InvokeCtx} {key : UInt32} {n : Nat} (ar : arity key = some n) (used : key ∈ plainKeys) {clock : Svm.ClockSysvar} {rent : Svm.RentSysvar}
    (inv : List UInt64 → Sbpf.GuestMem → Option (UInt64 × Sbpf.GuestMem)) (one : One s.mem) (hc : e.sysvars.clock = some clock) (hr : e.sysvars.rent = some rent) (dep : e.isDeprecated = false)
    (known : key = Vault.Calls.sysReturn → ∃ k, e.txn.programKey? e.instr = some k) {r : UInt64} {g' : Sbpf.GuestMem} (h : runtimeOf clock rent inv key (argsOf s n) (guest s.mem) = some (r, g'))
    (lim : Within e.features key (argsOf s n) (guest s.mem)) (units : costOf key (argsOf s n) (guest s.mem) ≤ s.cu) :
    ∃ s' e', c.handler key s e = ⟨.ok (), s', e'⟩ ∧ guest s'.mem = g' ∧ s'.getReg 0 = r ∧ s'.cu + costOf key (argsOf s n) (guest s.mem) = s.cu := by
  have l : Lower c.rp.program.memCfg := o.lower
  have key_ne : key ≠ sysInvoke := fun h => absurd used (by rw [h]; decide)
  have goes : ∃ s' e', c.handler key s e = ⟨.ok (), s', e'⟩ ∧ s'.cu + costOf key (argsOf s n) (guest s.mem) = s.cu := by
    obtain ⟨-, h⟩ := runtime_some key_ne h
    rw [args_take s (arity_few ar)] at h lim units ⊢
    have done : ∀ {name : String} {sc : Svm.Syscall} {k : Nat}, Svm.syscallByKey c.env.features false key = some name → Svm.Sys.byName? (Svm.executeInstrN c.n c.env) name = some sc →
        (∃ σ', Ret (sc (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := e, memCfg := c.rp.program.memCfg } () σ' ∧ σ'.vm.cu + k = s.cu) →
        ∃ s' e', c.handler key s e = ⟨.ok (), s', e'⟩ ∧ s'.cu + k = s.cu := by
      rintro name sc k hn ht ⟨σ', hσ, hk⟩
      exact ⟨σ'.vm, σ'.ctx, handler_exit hn ht hσ, hk⟩
    simp only [plainKeys, List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases ar <;> simp only [List.take_succ_cons, List.take_zero] at h lim units ⊢
    · have G := keccak_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h lim units; exact done (key_keccak _) rfl G
    · have G := find_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) one l h lim units; exact done (key_find _) rfl G
    · have G := create_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 5).toNat) one l h lim units; exact done (key_create _) rfl G
    · have G := clock_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 2).toNat) (w := (s.getReg 3).toNat) (x := (s.getReg 4).toNat) (y := (s.getReg 5).toNat) hc dep one l h lim units; exact done (key_clock _) rfl G
    · have G := rent_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 2).toNat) (w := (s.getReg 3).toNat) (x := (s.getReg 4).toNat) (y := (s.getReg 5).toNat) hr dep one l h lim units; exact done (key_rent _) rfl G
    · have G := copy_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h units; exact done (key_memcpy _) rfl G
    · have G := move_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h units; exact done (key_memmove _) rfl G
    · have G := set_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h units; exact done (key_memset _) rfl G
    · have G := compare_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 5).toNat) one l h lim units; exact done (key_memcmp _) rfl G
    · have G := point_goes (a := s.getReg 3) (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h lim units; exact done (key_point _) rfl G
    · have G := return_goes (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 3).toNat) (w := (s.getReg 4).toNat) (x := (s.getReg 5).toNat) one l (known rfl) h units; exact done (key_setReturnData _) rfl G
  obtain ⟨s', e', hh, u⟩ := goes
  have A := (plain_answers o ar used inv one hc hr hh).1
  rw [h] at A
  cases A
  exact ⟨s', e', hh, rfl, rfl, u⟩

#assert_std_axioms plain_goes
end SolanaLift.Ran

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CallsKept
import SolanaLift.Vault.EntriesKept
import SolanaLift.Vault.LeftKept
import SolanaLift.Vault.OpenKept
import SolanaLift.Vault.PaidKept
import SolanaLift.Vault.ProgramLife
import SolanaLift.Vault.SettledKept
import SolanaLift.Vault.StakersKept
import SolanaLift.Shown.Foot
import SolanaLift.Vault.TokensKept
import SolanaLift.Vault.ToldKept

/-!
# The life of the whole program

`Life`: all accounts there are, from the day that the program is deployed, when it owns none. A transaction runs the deployed file with success, on some of them, for any vault, for a new one, or for none; or
anything else happens on Solana. `the_program_is_the_models`: at each moment of such a life every vault of the program is a port that the model's instructions led to, and every account at an address of one of
its records says what the port says; or a run of that life hashed two things that have one digest.

Nothing is asked of any record, of any check or of any handler. What each handler with a vault does is `Handled`, one statement for all of them, and `OpenKept.open_port` is what the one that begins a vault
leaves. That a record keeps some lamports, without which it would be gone when its transaction ends, is `Turn.paid`; it stands on what the runtime says of the rent, `Host.price`.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

/-- All accounts there are, by their addresses. -/
abbrev World := Dg → Acc

/-! ## What the runtime is asked for -/

/-- The first statements of the file, up to the handler: the walk of the accounts, and the instruction's number noted. -/
def Walks (S : Runtime) (g0 m : GuestMem) : Prop := ∃ n m0 tag, accounts.eval S statements (n + 1) 0 g0 = .ok m0 ∧ (w1 ixd).val m0 = some tag ∧ Keeps [(tagAt, 8)] m0 m ∧ (at_ tagAt).val m = some tag
/-- The memory that the handler of the instruction leaves. -/
def Leaves_ (S : Runtime) (m g' : GuestMem) : Prop := ∃ x ∈ handlers, (at_ tagAt).val m = some (.ofNat x.1) ∧ ∃ n, x.2.eval S statements (n + 1) 1 m = .ok g'

/-- An account is laid out in the runtime's input. -/
structure Sound (x : Acc) : Prop where
  flat : Flat x.g
  low : input ≤ x.a
  high : x.a < 2 ^ 40

/-- **The addresses of the vaults that there are in this life**, `Vs`, and of their records: no two are one. `S₀` is the runtime on the day of deployment. -/
structure Names (S₀ : Runtime) (Q : Asked) (I : Dg) (Vs : Dg → Prop) : Prop where
  prog : I ≠ Dg.zero
  one : ∀ {V}, Vs V → ∀ {t : Kind} {n : Nat} {x y : Dg}, At S₀ Q I V t n x → At S₀ Q I V t n y → x = y
  two : ∀ {V V'}, Vs V → Vs V' → ∀ {t t' : Kind} {n n' : Nat} {x : Dg}, At S₀ Q I V t n x → At S₀ Q I V' t' n' x → V = V' ∧ t = t' ∧ n = n'

/-- The address is no vault's of these, and no record's of theirs. -/
def Nowhere (S₀ : Runtime) (Q : Asked) (I : Dg) (Vs : Dg → Prop) (k : Dg) : Prop := ∀ V, Vs V → k ≠ V ∧ ∀ (t : Kind) (n : Nat), ¬ At S₀ Q I V t n k

/-- The runtime of one transaction, in the slot `now`. The addresses that it derives are those that it derived on the first day. -/
structure Host (S₀ S : Runtime) (K : List UInt8 → Nat → UInt64) (I : Dg) (h : SyscallHandler) (now : Nat) : Prop where
  tidy : Tidy' S
  system : SystemDoes S
  hashes : Hashes S K
  answers : Answers h S
  clock : Tells S now
  /-- The rent is that of the chain, a constant: a byte costs some lamports, and at most 2^32. -/
  price : Priced S
  derives : ∀ seeds x, Derived S I seeds x ↔ Derived S₀ I seeds x

/-- **What the runtime does for one run of the program `I`**: before it, all accounts are `W`, and after it `W'`. The run's `c` accounts are at `A` in the memory `m`. -/
structure Turn (S₀ S : Runtime) (K : List UInt8 → Nat → UInt64) (I : Dg) (Vs : Dg → Prop) (Q : Asked) (W W' : World) (m g' : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) : Prop where
  prog : progOf m D l = I
  whole : Whole m D l
  keys : ∀ i j, i < c → j < c → keyOf_ m A i = keyOf_ m A j → A i = A j
  /-- Each is laid out as it was. -/
  given_ : ∀ i, i < c → (W (keyOf_ m A i)).Like ⟨m, A i⟩ ∧ (Acc.mk m (A i)).hw aLamports = (W (keyOf_ m A i)).hw aLamports
  /-- Past an account's data there are zeros. -/
  past : ∀ i, i < c → (Acc.mk m (A i)).len < 8 → ∀ x, (Acc.mk m (A i)).w 0 = some x → x.toNat < 2 ^ 56
  /-- What is made at the address of a record has the name that the address is of: no other name and seeds have it. -/
  made : ∀ u, Leaves_ S m u → ∀ i, i < c → (Acc.mk m (A i)).nobodys → (Acc.mk u (A i)).own I → ∀ V, Vs V → ∀ {t : Kind} {n : Nat}, At S₀ Q I V t n (keyOf_ m A i) → (Acc.mk u (A i)).w 0 = some (Kit.word t.tag)
  /-- Nobody signs for the address of a vault or a record. -/
  signs : ∀ i, i < c → ∀ s, m.load .b1 (.ofNat (A i + aSigner)) = some s → s ≠ 0 → Nowhere S₀ Q I Vs (keyOf_ m A i)
  asked : ∀ o p y, input ≤ o → o < 2 ^ 41 → input ≤ p → wd m p = some y → ∀ b ∈ openBlocks m o y.toNat, Q b.1 b.2
  /-- The accounts are afterwards what the program left in its input, and those not given are as they were. -/
  after : ∀ i, i < c → W' (keyOf_ m A i) = ⟨g', A i⟩
  rest : ∀ k, (∀ i, i < c → k ≠ keyOf_ m A i) → W' k = W k
  sound : ∀ k, Sound (W' k)
  /-- Where a vault names no step ledger, the header that was certified is of some exits. That is the word of who certified it, and not the runtime's. -/
  certified : (at_ tagAt).val m = some (.ofNat Settle.opSettle) → Settle.HeaderSays K m c A D

/-- A run that was: all accounts before it and after, its slot, the runtime, and the input. -/
structure Past_ where
  before : World
  after : World
  slot : Nat
  runtime : Runtime
  input : GuestMem

/-- **The life of the program `I`**, whose file is `out`: the runs so far, the last first, the present slot, and all accounts. -/
inductive Life (S₀ : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I : Dg) (Vs : Dg → Prop) (out : Assembled) : List Past_ → Nat → World → Prop where
  /-- The day it is deployed: it owns no account, and nobody has one at an address of its vaults' records. -/
  | deployed {W : World} (now : Nat) (sound : ∀ k, Sound (W k)) (none_ : ∀ k, ¬ (W k).own I) (free : ∀ V, Vs V → ∀ (t : Kind) (n : Nat) k, At S₀ Q I V t n k → (W k).nobodys) : Life S₀ K Q I Vs out [] now W
  /-- A transaction ran the file, with success. -/
  | ran {rs : List Past_} {clock now k : Nat} {W W' : World} {S : Runtime} {h : SyscallHandler} {vm v : VmState} (was : Life S₀ K Q I Vs out rs clock W) (on : clock ≤ now) (host : Host S₀ S K I h now)
      (V : Entry vm) (F : Flat vm.mem) (run : Accepts out.prog h k vm v)
      (turn : ∀ {m : GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks S vm.mem m → Began vm.mem m c A L D l → Turn S₀ S K I Vs Q W W' m v.mem c A D l)
      (begun : ∀ k, IsVault (W' k) I → Vs k) :
      Life S₀ K Q I Vs out (⟨W, W', now, S, vm.mem⟩ :: rs) now W'
  /-- Anything else that happened on Solana. An account of the program that has data and lamports keeps its data and has no less: only its owner does otherwise. One without lamports is gone when its transaction
  ends, and until then it is as it was. Whoever else makes an account for the program makes it with zeros; and at the address of a vault or a record nobody does, for nobody signs for it. -/
  | other {rs : List Past_} {clock now : Nat} {W W' : World} (was : Life S₀ K Q I Vs out rs clock W) (on : clock ≤ now) (sound : ∀ k, Sound (W' k))
      (owned : ∀ k, (W k).own I → (W k).len ≠ 0 → Funded (W k) → (W k).Like (W' k) ∧ NoLess (W k) (W' k))
      (made : ∀ k, ¬ ((W k).own I ∧ (W k).len ≠ 0 ∧ Funded (W k)) → (W' k).own I → 8 ≤ (W' k).len → (W' k).w 0 = some 0 ∨ (W k).own I ∧ (W k).Like (W' k))
      (quiet : ∀ k, ¬ Nowhere S₀ Q I Vs k → (W k).nobodys → (W' k).nobodys) : Life S₀ K Q I Vs out rs now W'

/-! ## What is so at each moment -/

/-- **The books of the vault `V`**: its account is the port `P`, whose batches are `Bs`, and every account there is says of its records what the port says. -/
structure BooksOf (S₀ : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I : Dg) (W : World) (V : Dg) (P : Port) (Bs : List (List Exit)) (rent more : Nat) : Prop where
  held : Held P rent (W V).g (W V).a
  seat : Seat more P Bs (W V).g (W V).a
  recs : ∀ k, Rec S₀ K Q I V P Bs k (W k)
  mine : Mine P
  rich : 0 < rent

/-- A run of this life met a clash: for a vault whose books were right before it, among what was hashed for a claim. -/
def Met (S₀ : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I : Dg) (rs : List Past_) : Prop :=
  ∃ r ∈ rs, ∃ m c A L D l v P Bs rent more, Walks r.runtime r.input m ∧ Began r.input m c A L D l ∧ v < c ∧ BooksOf S₀ K Q I r.before (keyOf_ m A v) P Bs rent more ∧ Clash K m c A D v Bs

/-- **What is shown of each handler that has a vault**: `Kept`, and of a settlement `Settle.settle_kept`. -/
structure Handled (Tx : Acc → Prop) (K : List UInt8 → Nat → UInt64) (Q : Asked) (N : Native Unit) : Prop where
  kept : ∀ {S : Runtime}, Tidy' S → SystemDoes S → Hashes S K → ∀ (vault : Dg) {op v : Nat} {s : Stm}, (op, v) ∈ onVault → (op, s) ∈ handlers → op ≠ Settle.opSettle → Kept turbo N vault S Tx K Q v s
  settle : ∀ {S : Runtime}, Tidy' S → SystemDoes S → Hashes S K → ∀ vault : Dg,
    KeptWhen (fun g c A D _ => Settle.HeaderSays K g c A D) turbo N vault S Tx K Q 1 Settle.settle

/-- **What a life carries of each vault's port**: `J` holds of the port that a vault is opened with, and every run of this life that takes a vault from one port to another by an instruction of the model keeps it.
It says `Since` at least. What else it says is for whoever uses the theorem to choose: `Since` alone does not know which run made a step, and a settlement there may put any root. -/
structure Carries (J : Dg → Nat → Port → Prop) (S₀ : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (N : Native Unit) (I : Dg) (rs : List Past_) : Prop where
  since : ∀ {V : Dg} {slot : Nat} {P : Port}, J V slot P → Since turbo Q N V slot P
  opened : ∀ r ∈ rs, ∀ {V : Dg} {root : Dg} {start lease wind window gap rent more : Nat}, ¬ IsVault (r.before V) I → IsVault (r.after V) I → r.slot ≤ start →
    BooksOf S₀ K Q I r.after V ⟨⟨[], 0, [], root, start, lease, wind, false, [], [], [], [], 0, []⟩, [], window, gap⟩ [] rent more →
    J V r.slot (Settle.patient ⟨⟨[], 0, [], root, start, lease, wind, false, [], [], [], [], 0, []⟩, [], window, gap⟩ more)
  acts : ∀ r ∈ rs, ∀ {V : Dg} {P P' : Port} {Bs Bs' : List (List Exit)} {rent rent' more slot : Nat} {ps : List (Dg × Nat)}, slot ≤ r.slot → J V slot (Settle.patient P more) →
    BooksOf S₀ K Q I r.before V P Bs rent more → BooksOf S₀ K Q I r.after V P' Bs' rent' more → Acts turbo Q N V r.slot (Settle.patient P more) ps (Settle.patient P' more) → J V r.slot (Settle.patient P' more)

theorem Carries.tail {J : Dg → Nat → Port → Prop} {S₀ : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {N : Native Unit} {I : Dg} {r : Past_} {rs : List Past_} (c : Carries J S₀ K Q N I (r :: rs)) : Carries J S₀ K Q N I rs :=
  ⟨c.since, fun r h => c.opened r (List.mem_cons_of_mem _ h), fun r h => c.acts r (List.mem_cons_of_mem _ h)⟩

/-- `Since` is carried by every life. -/
theorem since_carried {S₀ : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {N : Native Unit} {I : Dg} (rs : List Past_) : Carries (fun V slot P => Since turbo Q N V slot P) S₀ K Q N I rs :=
  ⟨id, by intro r _ V root start lease wind window gap rent more _ _ le _; exact .opened _ _ _ _ _ _ _ le, by intro r _ V P P' Bs Bs' rent rent' more slot ps on since _ _ act; exact .then_ _ on since act⟩

/-- What is known of a check wherever its bytes are, and when it is made. -/
structure Checked_ (Tx : Acc → Prop) : Prop where
  like : ∀ {x y : Acc}, x.Like y → Tx x → Tx y
  taken : ∀ {S : Runtime} {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Tidy' S → Began g0 g c A L D l → Settle.take.eval S statements (n + 1) 1 g = .ok g' → Tx ⟨g', A 2⟩

/-! ## One account that is another's bytes -/

section
variable {S₀ S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I V : Dg} {Vs : Dg → Prop} {x y : Acc} {P : Port} {Bs : List (List Exit)} {k : Dg}

theorem Acc.Like.symm (h : x.Like y) : y.Like x :=
  ⟨fun j hj => (h.owner j hj).symm, h.len.symm, fun o ho => (h.data o (by rw [← h.len_]; exact ho)).symm, fun o ho => (h.byte o (by rw [← h.len_]; exact ho)).symm⟩
theorem vaultLen_big : 8 ≤ vaultLen := by decide
theorem IsVault.like (h : x.Like y) (v : IsVault x I) : IsVault y I :=
  ⟨h.own_.2 v.own, (h.data 0 (by rw [v.len]; exact vaultLen_big)).trans v.tag, h.len_.trans v.len⟩
theorem Sound.small (s : Sound x) : x.a < 2 ^ 41 := by have := s.high; omega

theorem Seat.like {more : Nat} (lk : x.Like y) (ln : x.len = vaultLen) (h : Seat more P Bs x.g x.a) : Seat more P Bs y.g y.a := by
  have go : ∀ {o : Nat} {p : UInt64 → Prop}, o + 8 ≤ vaultLen → (∃ z, dw x.g x.a o = some z ∧ p z) → ∃ z, dw y.g y.a o = some z ∧ p z := fun ho ⟨z, a, b⟩ => ⟨z, (lk.data _ (by rw [ln]; exact ho)).trans a, b⟩
  exact ⟨go (by decide) h.seq, go (by decide) h.resolved, ⟨go (by decide) h.claimed.claimed⟩, h.exits, go (by decide) h.keys⟩

/-- **The same port, wherever its bytes are**, and with more lamports beside what it has. -/
theorem Held.like {rent : Nat} (sx : Sound x) (sy : Sound y) (lk : x.Like y) (ln : x.len = vaultLen) (nl : NoLess x y) (h : Held P rent x.g x.a) : ∃ rent', rent ≤ rent' ∧ Held P rent' y.g y.a := by
  have same : ∀ o, o + 8 ≤ vaultLen → dw y.g y.a o = dw x.g x.a o := fun o ho => lk.data o (by rw [ln]; exact ho)
  have go : ∀ {o : Nat} {p : UInt64 → Prop}, o + 8 ≤ vaultLen → (∃ z, dw x.g x.a o = some z ∧ p z) → ∃ z, dw y.g y.a o = some z ∧ p z := fun ho ⟨z, a, b⟩ => ⟨z, (same _ ho).trans a, b⟩
  obtain ⟨m, n, l1, l2, le⟩ := nl
  obtain ⟨m', l3, l4⟩ := h.lamports
  cases (show some m = some m' from l1.symm.trans l3)
  refine ⟨rent + (n.toNat - m.toNat), Nat.le_add_right _ _, ?_⟩
  have fz : y.g.load .b1 (.ofNat (y.a + (aData + vFrozen))) = x.g.load .b1 (.ofNat (x.a + (aData + vFrozen))) := by
    obtain ⟨z, hz, -⟩ := go (o := vReclaimed) (by decide) h.reclaimed
    have ad : aData = 88 := rfl
    have vr : vReclaimed = vFrozen + 1 := rfl
    have vb : vFrozen < 32768 := by decide
    have := sy.low; have := sy.high
    obtain ⟨b, hb⟩ := load_below sy.flat (q := y.a + (aData + vReclaimed)) hz (by omega) (w := .b1) (p := y.a + (aData + vFrozen)) (by simp only [size]; omega) (.inl (by omega))
    rw [hb, h.frozen]
    have e1 := (load_some sy.flat hb).2
    have e2 := (load_some sx.flat h.frozen).2
    rw [e1, e2]
    show some ((memOf y.g).byte _).toUInt64 = some ((memOf x.g).byte _).toUInt64
    rw [lk.byte vFrozen (by rw [ln]; decide)]
  exact { frozen := fz.trans h.frozen
          made := go (by decide) h.made
          sum := go (by decide) h.sum
          inbox := go (by decide) h.inbox
          taken := go (by decide) h.taken
          exited := go (by decide) h.exited
          reclaimed := go (by decide) h.reclaimed
          escaped := go (by decide) h.escaped
          settled := go (by decide) h.settled
          lease := go (by decide) h.lease
          wind := go (by decide) h.wind
          window := go (by decide) h.window
          gap := go (by decide) h.gap
          next := go (by decide) h.next
          root := by obtain ⟨z, r, e⟩ := h.root; exact ⟨z, fun i hi => (same _ ((by decide : ∀ i, i < 4 → vState + 8 * i + 8 ≤ vaultLen) i hi)).trans (r i hi), e⟩
          lamports := ⟨n, l2, by omega⟩ }

/-- **A vault has lamports**: those beside what the port has. -/
theorem Held.funded {rent : Nat} (h : Held P rent x.g x.a) (r : 0 < rent) : Funded x := by
  obtain ⟨z, a, b⟩ := h.lamports
  exact ⟨z, a, fun e => by rw [e] at b; have : (0 : UInt64).toNat = 0 := rfl; omega⟩

theorem says_long {t : Kind} {n : Nat} (h : Says_ K Q V P Bs x t n) : 8 ≤ x.len := by
  cases t with
  | entry => have := h.size; have : depositLen = 226 := rfl; omega
  | batch => have := h.1; have : batchLen = 176 := rfl; omega
  | places => have := h.2.1; omega
  | went => have := h.2.size; have : wentLen = 64 := rfl; omega
theorem says_sized {t : Kind} {n : Nat} (h : Says_ K Q V P Bs x t n) : x.len ≠ 0 := by have := says_long h; omega

/-- The runtime of a run and that of the first day have the same records. -/
theorem at_iff (d : ∀ seeds x, Derived S I seeds x ↔ Derived S₀ I seeds x) {t : Kind} {n : Nat} : At S Q I V t n k ↔ At S₀ Q I V t n k := and_congr_right fun _ => d _ _
theorem rec_iff (d : ∀ seeds x, Derived S I seeds x ↔ Derived S₀ I seeds x) : Rec S K Q I V P Bs k x ↔ Rec S₀ K Q I V P Bs k x :=
  ⟨fun r => ⟨fun a => r.says ((at_iff d).2 a), fun a => r.unsaid ((at_iff d).2 a)⟩, fun r => ⟨fun a => r.says ((at_iff d).1 a), fun a => r.unsaid ((at_iff d).1 a)⟩⟩

/-! ## The books of another vault -/

/-- What the books of `V` need of what a run did to the account at `k`. -/
structure Spares (S₀ : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I V k : Dg) (x y : Acc) : Prop where
  recs : ∀ {P : Port} {Bs : List (List Exit)}, Rec S₀ K Q I V P Bs k x → Rec S₀ K Q I V P Bs k y
  free : (∃ t n, At S₀ Q I V t n k) → x.nobodys → y.nobodys
  vault : k = V → IsVault x I → (∃ z, x.hw aLamports = some z) → x.Like y ∧ NoLess x y
  back : k = V → IsVault y I → IsVault x I

/-- **`Did` is enough for the books of any vault but the one that the run was of**: the names that it kept or made are at none of `V`'s addresses (`far`). -/
theorem did_spares {S' : Runtime} {V' : Dg} (nz : I ≠ Dg.zero) (bx : x.a < 2 ^ 41) (by_ : y.a < 2 ^ 41) (d : Did S' Q Tx I V' k x y)
    (far : ∀ u, AtName S' Q I V' k u → (∀ t n, u = Kit.word t.tag → ¬ At S₀ Q I V t n k) ∧ (u = vaultTag_ → k ≠ V))
    (signed : ∀ s, x.g.load .b1 (.ofNat (x.a + aSigner)) = some s → s ≠ 0 → k ≠ V ∧ ∀ t n, ¬ At S₀ Q I V t n k)
    (made : x.nobodys → y.own I → ∀ {t : Kind} {n : Nat}, At S₀ Q I V t n k → y.w 0 = some (Kit.word t.tag)) : Spares S₀ K Q I V k x y := by
  have void : (∀ t n, ¬ At S₀ Q I V t n k) → ∀ {P : Port} {Bs : List (List Exit)}, Rec S₀ K Q I V P Bs k y := fun no => ⟨fun a => absurd a (no _ _), fun a => absurd a (no _ _)⟩
  have apart : (0 : UInt64) ≠ vaultTag_ ∧ Settle.checkTag ≠ vaultTag_ := by decide +kernel
  cases d with
  | left like more =>
    exact ⟨fun r => r.like like bx by_, fun _ n => like.nobodys_.2 n, fun _ v _ => ⟨like, more (by rw [v.len]; decide)⟩, fun _ v => v.like like.symm⟩
  | kept u own tag here told after =>
    obtain ⟨f1, f2⟩ := far u here
    refine ⟨fun r => ?_, fun _ n => absurd own (n.not_own nz), fun e v _ => absurd e (f2 (Option.some.inj (tag.symm.trans v.tag))), fun e v => ?_⟩
    · exact void (fun t n a => f1 t n (Option.some.inj (tag.symm.trans (r.says a own).1)) a)
    · rcases after with ⟨-, n⟩ | ⟨-, w, -⟩
      · exact absurd v.own (n.not_own nz)
      · exact absurd e (f2 (Option.some.inj (w.symm.trans v.tag)))
  | made u no own tag here other =>
    obtain ⟨f1, f2⟩ := far u here
    have none_ : ∀ t n, ¬ At S₀ Q I V t n k := fun t n a => f1 t n (Option.some.inj (tag.symm.trans (made no own a))) a
    exact ⟨fun _ => void none_, fun ⟨t, n, a⟩ => absurd a (none_ t n), fun _ v _ => absurd v.own (no.not_own nz), fun e v => absurd e (f2 (Option.some.inj (tag.symm.trans v.tag)))⟩
  | given signed_ none_ =>
    obtain ⟨s, h1, h2⟩ := signed_
    obtain ⟨n1, n2⟩ := signed s h1 h2
    exact ⟨fun _ => void n2, fun ⟨t, n, a⟩ => absurd a (n2 t n), fun e => absurd e n1, fun e => absurd e n1⟩
  | back own none_ after =>
    refine ⟨fun r => void fun t n a => says_sized (r.says a own).2 none_, fun _ n => absurd own (n.not_own nz), fun _ v _ => ?_, fun _ v => ?_⟩
    · exact absurd (v.len.symm.trans none_) (by decide)
    · rcases after with n | n
      · exact absurd v.own (n.not_own nz)
      · exact absurd (v.len.symm.trans n) (by decide)
  | check own zero own' tag told =>
    refine ⟨fun r => void fun t n a => ?_, fun _ n => absurd own (n.not_own nz), fun _ v _ => ?_, fun _ v => ?_⟩
    · exact names_apart t 0 (by simp) (Option.some.inj ((r.says a own).1.symm.trans zero))
    · exact absurd (Option.some.inj (zero.symm.trans v.tag)) apart.1
    · exact absurd (Option.some.inj (tag.symm.trans v.tag)) apart.2
  | claims by_ own was after =>
    refine ⟨fun r => void fun t n a => ?_, fun _ n => absurd own (n.not_own nz), fun _ v _ => ?_, fun _ v => ?_⟩
    · have e := (r.says a own).1
      rcases was with z | z
      · exact names_apart t 0 (by simp) (Option.some.inj (e.symm.trans z))
      · exact claims_kind t (Option.some.inj (e.symm.trans z))
    · rcases was with z | z
      · exact absurd (Option.some.inj (z.symm.trans v.tag)) apart.1
      · exact absurd (Option.some.inj (z.symm.trans v.tag)) claims_apart.1
    · rcases after with n | ⟨-, z⟩
      · exact absurd v.own (n.not_own nz)
      · exact absurd (Option.some.inj (z.symm.trans v.tag)) claims_apart.1
  | others no some_ still => exact ⟨fun r => Rec.alien r no some_, fun _ n => absurd n some_, fun _ v _ => absurd v.own no, fun _ v => absurd v.own still⟩

/-- A check that the program has afterwards was told some exits, if that was so before. -/
theorem did_checks {S' : Runtime} {V' : Dg} (nz : I ≠ Dg.zero) (tl : ∀ {x y : Acc}, x.Like y → Tx x → Tx y) (d : Did S' Q Tx I V' k x y) (h : x.own I → x.w 0 = some Settle.checkTag → Tx x)
    (own' : y.own I) (tag' : y.w 0 = some Settle.checkTag) (long : 8 ≤ y.len) : Tx y := by
  cases d with
  | left like more => exact tl like (h (like.own_.1 own') ((like.data 0 (by rw [← like.len_]; exact long)).symm.trans tag'))
  | kept u own tag here told after =>
    rcases after with ⟨-, n⟩ | ⟨-, w, -⟩
    · exact absurd own' (n.not_own nz)
    · obtain rfl : u = Settle.checkTag := Option.some.inj (w.symm.trans tag')
      exact told rfl (h own tag) own'
  | made u no own tag here other => exact absurd (Option.some.inj (tag.symm.trans tag')) other
  | given signed none_ => omega
  | back own none_ after =>
    rcases after with n | n
    · exact absurd own' (n.not_own nz)
    · omega
  | check own zero own'' tag told => exact told
  | claims by_ own was after =>
    rcases after with n | ⟨-, z⟩
    · exact absurd own' (n.not_own nz)
    · exact absurd (Option.some.inj (z.symm.trans tag')) claims_apart.2
  | others no some_ still => exact absurd own' still

/-- **An account of claims after a run of any other instruction was one before, with the same data.** -/
theorem did_claims {S' : Runtime} {V' : Dg} (nz : I ≠ Dg.zero) (d : Did S' Q Tx I V' k x y) (no : ¬ ByClaims x.g) (own' : y.own I) (tag' : y.w 0 = some Settle.claimsTag) (long : 8 ≤ y.len) : x.own I ∧ x.Like y := by
  cases d with
  | left like more => exact ⟨like.own_.1 own', like⟩
  | kept u own tag here told after =>
    rcases after with ⟨-, n⟩ | ⟨-, w, -⟩
    · exact absurd own' (n.not_own nz)
    · exact absurd (Option.some.inj (w.symm.trans tag')) here.plain
  | made u _ own tag here other => exact absurd (Option.some.inj (tag.symm.trans tag')) here.plain
  | given signed none_ => omega
  | back own none_ after =>
    rcases after with n | n
    · exact absurd own' (n.not_own nz)
    · omega
  | check own zero own'' tag told => exact absurd (Option.some.inj (tag'.symm.trans tag)) claims_apart.2
  | claims by_ own was after => exact absurd by_ no
  | others no' some_ still => exact absurd own' still

/-- **An account at the address of a record has lamports after a run**, if it had some when it was this program's before. -/
theorem did_paid {S' : Runtime} {V' : Dg} (nz : I ≠ Dg.zero) (price : Priced S') (d : Did S' Q Tx I V' k x y) {t : Kind} (was : x.own I → x.w 0 = some (Kit.word t.tag) ∧ x.len ≠ 0 ∧ Funded x)
    (made : x.nobodys → y.own I → y.w 0 = some (Kit.word t.tag)) (signed : ∀ s, x.g.load .b1 (.ofNat (x.a + aSigner)) = some s → s ≠ 0 → False) (o : y.own I) : Funded y := by
  have up : x.own I → NoLess x y → Funded y := fun ox ⟨p, q, h1, h2, h3⟩ => by
    obtain ⟨z, hz, ne⟩ := (was ox).2.2
    cases (show some p = some z from h1.symm.trans hz)
    refine ⟨q, h2, fun e => ne (UInt64.toNat_inj.mp ?_)⟩
    rw [e] at h3
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  cases d with
  | left like more =>
    have ox := like.own_.1 o
    exact up ox (more (was ox).2.1)
  | kept u own tag here told after =>
    have e : u = Kit.word t.tag := Option.some.inj (tag.symm.trans (was own).1)
    rcases after with ⟨-, n⟩ | ⟨-, -, -, l⟩
    · exact absurd o (n.not_own nz)
    · exact up own (l t e)
  | made u no own tag here other paid => exact paid t (Option.some.inj (tag.symm.trans (made no o))) price
  | given s none_ => obtain ⟨s, h1, h2⟩ := s; exact (signed s h1 h2).elim
  | back own none_ after => exact absurd none_ (was own).2.1
  | check own zero own' tag told => exact absurd (Option.some.inj ((was own).1.symm.trans zero)) (names_apart t 0 (by simp))
  | claims by_ own was' after =>
    rcases was' with z | z
    · exact absurd (Option.some.inj ((was own).1.symm.trans z)) (names_apart t 0 (by simp))
    · exact absurd (Option.some.inj ((was own).1.symm.trans z)) (claims_kind t)
  | others no some_ still => exact absurd o still

/-- Less than eight bytes make no name. -/
theorem no_name {u : UInt64} (h : u.toNat < 2 ^ 56) : u ≠ Settle.checkTag := fun e => by
  subst e; exact absurd h (by decide +kernel)

/-! ## The books after a run -/

theorem Acc.Like.trans {z : Acc} (h : x.Like y) (h' : y.Like z) : x.Like z :=
  ⟨fun j hj => (h'.owner j hj).trans (h.owner j hj), h'.len.trans h.len, fun o ho => (h'.data o (by rw [h.len_]; exact ho)).trans (h.data o ho), fun o ho => (h'.byte o (by rw [h.len_]; exact ho)).trans (h.byte o ho)⟩

/-- The slots that the port's entries are counted from are not far from the present one, after `n` runs. -/
structure Early (n clock : Nat) (P : Port) : Prop where
  gap : P.gap ≤ maxWind
  sent : ∀ t ∈ P.sent, t ≤ clock + n * maxWind

theorem Early.counts {n clock now : Nat} (e : Early n clock P) (on : clock ≤ now) : P.counts now ≤ now + (n + 1) * maxWind := by
  have := e.gap
  rw [Nat.succ_mul]
  unfold Port.counts
  split
  · omega
  · rename_i t h
    have := e.sent t (List.mem_of_getLast? h)
    exact Nat.max_le.2 ⟨by omega, by omega⟩
theorem Early.later {n clock now : Nat} (e : Early n clock P) (on : clock ≤ now) : Early (n + 1) now P := ⟨e.gap, fun t h => by have := e.sent t h; rw [Nat.succ_mul]; omega⟩
theorem Early.slots {n clock now : Nat} (e : Early n clock P) (on : clock ≤ now) (clk : Tells S now) (hn : n < 2 ^ 36) (ht : now < 2 ^ 62) : Slots S P := fun t h => by
  obtain rfl := clk t h
  have a := e.counts on
  have b := e.gap
  have m : maxWind = 2 ^ 26 := rfl
  rw [m] at a b
  omega

theorem acts_sent {H : Comp} {N : Native Unit} {vault : Dg} {now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (h : Acts H Q N vault now p ps p') : p'.gap = p.gap ∧ (p'.sent = p.sent ∨ p'.sent = p.sent ++ [p.counts now]) := by
  cases h with
  | send => exact ⟨rfl, .inr rfl⟩
  | settle => exact ⟨rfl, .inl rfl⟩
  | rest => exact ⟨rfl, .inl rfl⟩

theorem Early.acts {H : Comp} {N : Native Unit} {vault : Dg} {n clock now more : Nat} {P' : Port} {ps : List (Dg × Nat)} (e : Early n clock P) (on : clock ≤ now) (h : Acts H Q N vault now (Settle.patient P more) ps (Settle.patient P' more)) :
    Early (n + 1) now P' := by
  obtain ⟨a, b⟩ := acts_sent h
  have a : P'.gap = P.gap := a
  have b : P'.sent = P.sent ∨ P'.sent = P.sent ++ [P.counts now] := b
  refine ⟨a ▸ e.gap, fun t ht => ?_⟩
  rcases b with b | b
  · rw [b] at ht; exact (e.later on).sent t ht
  · rw [b] at ht
    rcases List.mem_append.1 ht with ht | ht
    · exact (e.later on).sent t ht
    · rw [List.mem_singleton.1 ht]; exact e.counts on

variable {J : Dg → Nat → Port → Prop} {N : Native Unit} {n clock now : Nat} {W W' : World}

/-- **What is so at each moment**, after `n` runs, when `J` is what the life carries of each vault's port. -/
structure StandsWith (J : Dg → Nat → Port → Prop) (S₀ : Runtime) (Tx : Acc → Prop) (K : List UInt8 → Nat → UInt64) (Q : Asked) (I : Dg) (Vs : Dg → Prop) (n clock : Nat) (W : World) : Prop where
  sound : ∀ k, Sound (W k)
  begun : ∀ k, IsVault (W k) I → Vs k
  vaults : ∀ V, IsVault (W V) I → ∃ P Bs rent more slot, slot ≤ clock ∧ J V slot (Settle.patient P more) ∧ Early n clock P ∧ BooksOf S₀ K Q I W V P Bs rent more
  free : ∀ V, Vs V → ¬ IsVault (W V) I → ∀ (t : Kind) (n : Nat) k, At S₀ Q I V t n k → (W k).nobodys
  checks : ∀ k, (W k).own I → (W k).w 0 = some Settle.checkTag → 8 ≤ (W k).len → Tx (W k)
  paid : ∀ V, Vs V → ∀ (t : Kind) (n : Nat) k, At S₀ Q I V t n k → (W k).own I → Funded (W k)

/-- What is so at each moment, of a life of which nothing is known beside. -/
abbrev Stands (S₀ : Runtime) (Tx : Acc → Prop) (K : List UInt8 → Nat → UInt64) (Q : Asked) (N : Native Unit) (I : Dg) (Vs : Dg → Prop) (n clock : Nat) (W : World) : Prop :=
  StandsWith (fun V slot P => Since turbo Q N V slot P) S₀ Tx K Q I Vs n clock W

theorem StandsWith.weaken {J' : Dg → Nat → Port → Prop} (st : StandsWith J S₀ Tx K Q I Vs n clock W) (h : ∀ {V slot P}, J V slot P → J' V slot P) : StandsWith J' S₀ Tx K Q I Vs n clock W :=
  { st with vaults := fun V iv => let ⟨P, Bs, rent, more, slot, le, j, r⟩ := st.vaults V iv; ⟨P, Bs, rent, more, slot, le, h j, r⟩ }

/-- The initial port has no entries or delegated places. -/
theorem Mine.fresh (root : Dg) (start lease wind window gap : Nat) :
    Mine (fresh_ root start lease wind window gap) :=
  ⟨(fun _ h => by cases h), fun _ h => by cases h⟩

/-- After OPEN the vault is funded and no record address is occupied.
These facts initialize the books for both dispatch and transaction construction. -/
theorem BooksOf.opened {root : Dg} {start lease wind window gap rent more : Nat} (nz : I ≠ Dg.zero)
    (held : Held (fresh_ root start lease wind window gap) rent (W V).g (W V).a)
    (seat : Seat more (fresh_ root start lease wind window gap) [] (W V).g (W V).a)
    (rich : 0 < rent) (free : ∀ k, ∀ {t : Kind} {n : Nat}, At S₀ Q I V t n k → (W k).nobodys) :
    BooksOf S₀ K Q I W V (fresh_ root start lease wind window gap) [] rent more := by
  refine ⟨held, seat, fun k => ?_, Mine.fresh .., rich⟩
  refine ⟨fun a o => absurd o ((free k a).not_own nz), fun {t n} a _ => ⟨free k a, ?_⟩⟩
  cases t with
  | entry => exact fun h => absurd h (Nat.not_lt_zero _)
  | batch => exact fun _ h => by cases h
  | places => exact fun q => by have := q.1; simp [placed, fresh_] at this
  | went => exact fun _ => ⟨rfl, fun _ => rfl⟩

theorem BooksOf.moved {rent more : Nat} (b : BooksOf S₀ K Q I W V P Bs rent more) (iv : IsVault (W V) I) (sound : ∀ k, Sound (W k)) (sound' : ∀ k, Sound (W' k)) (sp : ∀ k, Spares S₀ K Q I V k (W k) (W' k)) :
    IsVault (W' V) I ∧ ∃ rent', BooksOf S₀ K Q I W' V P Bs rent' more := by
  obtain ⟨z, hz, -⟩ := b.held.lamports
  obtain ⟨lk, nl⟩ := (sp V).vault rfl iv ⟨z, hz⟩
  obtain ⟨rent', le, h⟩ := b.held.like (sound V) (sound' V) lk iv.len nl
  exact ⟨iv.like lk, rent', h, b.seat.like lk iv.len, fun k => (sp k).recs (b.recs k), b.mine, Nat.lt_of_lt_of_le b.rich le⟩

/-- The next moment, when the books of all vaults but those of which `X` holds are kept by `Spares`, and those are shown apart. -/
theorem StandsWith.next (st : StandsWith J S₀ Tx K Q I Vs n clock W) (on : clock ≤ now) (sound : ∀ k, Sound (W' k)) (begun : ∀ k, IsVault (W' k) I → Vs k) (X : Dg → Prop)
    (sp : ∀ V, Vs V → ¬ X V → ∀ k, Spares S₀ K Q I V k (W k) (W' k))
    (new : ∀ V, X V → IsVault (W' V) I ∧ ∃ P Bs rent more slot, slot ≤ now ∧ J V slot (Settle.patient P more) ∧ Early (n + 1) now P ∧ BooksOf S₀ K Q I W' V P Bs rent more)
    (checks : ∀ k, (W' k).own I → (W' k).w 0 = some Settle.checkTag → 8 ≤ (W' k).len → Tx (W' k))
    (paid : ∀ V, Vs V → ∀ (t : Kind) (n : Nat) k, At S₀ Q I V t n k → (W' k).own I → Funded (W' k)) : StandsWith J S₀ Tx K Q I Vs (n + 1) now W' := by
  refine ⟨sound, begun, fun V iv => ?_, fun V hV niv t m k a => ?_, checks, paid⟩
  · by_cases hX : X V
    · exact (new V hX).2
    · have s := sp V (begun V iv) hX
      have old := (s V).back rfl iv
      obtain ⟨P, Bs, rent, more, slot, le, since, early, b⟩ := st.vaults V old
      obtain ⟨-, rent', b'⟩ := b.moved old st.sound sound s
      exact ⟨P, Bs, rent', more, slot, Nat.le_trans le on, since, early.later on, b'⟩
  · by_cases hX : X V
    · exact absurd (new V hX).1 niv
    · have s := sp V hV hX
      by_cases old : IsVault (W V) I
      · obtain ⟨P, Bs, rent, more, slot, -, -, -, b⟩ := st.vaults V old
        exact absurd (b.moved old st.sound sound s).1 niv
      · exact (s k).free ⟨t, m, a⟩ (st.free V hV old t m k a)

section
variable {g0 m g' : GuestMem} {c D l : Nat} {A L : Nat → Nat}

theorem began_sound (B : Began g0 m c A L D l) {i : Nat} (hi : i < c) : Sound ⟨m, A i⟩ := by
  have := B.small hi
  exact ⟨B.flat, this.1, by dsimp only; omega⟩

/-- Transport the books into the input of a handler. A repeated account
uses the same world record. The runtime derives the same addresses as at deployment. -/
theorem Turn.right (tn : Turn S₀ S K I Vs Q W W' m g' c A D l) (B : Began g0 m c A L D l)
    (sound : ∀ k, Sound (W k)) (d : ∀ seeds x, Derived S I seeds x ↔ Derived S₀ I seeds x)
    {v rent more : Nat} (key : keyOf_ m A v = V) (bk : BooksOf S₀ K Q I W V P Bs rent more) :
    Right S K Q m m c A D l v P Bs := fun i hi => by
  rw [tn.prog, key]
  exact (rec_iff d).2 ((bk.recs _).like (tn.given_ i hi).1 (sound _).small (began_sound B hi).small)

/-- **A run keeps the books of a vault that it was not of**, by what it did to each account that it was given. -/
theorem Turn.spares (tn : Turn S₀ S K I Vs Q W W' m g' c A D l) (B : Began g0 m c A L D l) (lv : Leaves_ S m g') (nz : I ≠ Dg.zero) (sw : ∀ k, Sound (W k)) (hV : Vs V)
    (F : ∀ i, i < c → ∃ S' V', Did S' Q Tx I V' (keyOf_ m A i) ⟨m, A i⟩ ⟨g', A i⟩ ∧ ∀ u, AtName S' Q I V' (keyOf_ m A i) u → (∀ t n, u = Kit.word t.tag → ¬ At S₀ Q I V t n (keyOf_ m A i)) ∧ (u = vaultTag_ → keyOf_ m A i ≠ V)) (k : Dg) :
    Spares S₀ K Q I V k (W k) (W' k) := by
  by_cases h : ∃ i, i < c ∧ k = keyOf_ m A i
  · obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨S', V', d, far⟩ := F i hi
    obtain ⟨lk, lam⟩ := tn.given_ i hi
    have sx := began_sound B hi
    have sy := tn.sound (keyOf_ m A i)
    rw [tn.after i hi] at sy ⊢
    have sp := did_spares (S₀ := S₀) (K := K) (Q := Q) (V := V) nz sx.small sy.small d far (fun s h1 h2 => tn.signs i hi s h1 h2 V hV) fun no own _ _ a => tn.made g' lv i hi no own V hV a
    refine ⟨fun r => sp.recs (r.like lk (sw _).small sx.small), fun a no => sp.free a (lk.nobodys_.2 no), fun e v hz => ?_, fun e v => (sp.back e v).like lk.symm⟩
    obtain ⟨z, hz⟩ := hz
    obtain ⟨l1, p, q, h1, h2, h3⟩ := sp.vault e (v.like lk) ⟨z, lam.trans hz⟩
    exact ⟨lk.trans l1, p, q, lam.symm.trans h1, h2, h3⟩
  · have e := tn.rest k fun i hi e => h ⟨i, hi, e⟩
    rw [e]
    exact ⟨id, fun _ => id, fun _ _ ⟨z, hz⟩ => ⟨.refl _, z, z, hz, hz, Nat.le_refl _⟩, fun _ => id⟩

/-- Every check that a run is given was told some exits. -/
theorem Turn.had (tn : Turn S₀ S K I Vs Q W W' m g' c A D l) (st : StandsWith J S₀ Tx K Q I Vs n clock W) (tl : ∀ {x y : Acc}, x.Like y → Tx x → Tx y) {i : Nat} (hi : i < c) (own : (Acc.mk m (A i)).own I)
    (tag : (Acc.mk m (A i)).w 0 = some Settle.checkTag) : Tx ⟨m, A i⟩ := by
  obtain ⟨lk, -⟩ := tn.given_ i hi
  have long : 8 ≤ (Acc.mk m (A i)).len := by
    by_cases h : 8 ≤ (Acc.mk m (A i)).len
    · exact h
    · exact absurd rfl (no_name (tn.past i hi (by omega) _ tag))
  exact tl lk (st.checks _ (lk.own_.1 own) ((lk.symm.data 0 long).trans tag) (by rw [← lk.len_]; exact long))

/-- And so was every one that is there afterwards. -/
theorem Turn.told (tn : Turn S₀ S K I Vs Q W W' m g' c A D l) (st : StandsWith J S₀ Tx K Q I Vs n clock W) (tl : ∀ {x y : Acc}, x.Like y → Tx x → Tx y) (nz : I ≠ Dg.zero)
    (F : ∀ i, i < c → ∃ S' V', Did S' Q Tx I V' (keyOf_ m A i) ⟨m, A i⟩ ⟨g', A i⟩) (k : Dg) (own : (W' k).own I) (tag : (W' k).w 0 = some Settle.checkTag) (long : 8 ≤ (W' k).len) : Tx (W' k) := by
  by_cases h : ∃ i, i < c ∧ k = keyOf_ m A i
  · obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨S', V', d⟩ := F i hi
    rw [tn.after i hi] at own tag long ⊢
    exact did_checks nz tl d (tn.had st tl hi) own tag long
  · have e := tn.rest k fun i hi e => h ⟨i, hi, e⟩
    rw [e] at own tag long ⊢
    exact st.checks k own tag long

/-- **The records have lamports after a run**, of whatever vault. -/
theorem Turn.paid (tn : Turn S₀ S K I Vs Q W W' m g' c A D l) (lv : Leaves_ S m g') (st : StandsWith J S₀ Tx K Q I Vs n clock W) (nz : I ≠ Dg.zero) (price : Priced S)
    (F : ∀ i, i < c → ∃ V', Did S Q Tx I V' (keyOf_ m A i) ⟨m, A i⟩ ⟨g', A i⟩) (V : Dg) (hV : Vs V) (t : Kind) (j : Nat) (k : Dg) (a : At S₀ Q I V t j k) (o : (W' k).own I) : Funded (W' k) := by
  by_cases h : ∃ i, i < c ∧ k = keyOf_ m A i
  · obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨V', d⟩ := F i hi
    obtain ⟨lk, lam⟩ := tn.given_ i hi
    rw [tn.after i hi] at o ⊢
    refine did_paid (t := t) nz price d (fun ox => ?_) (fun no own => tn.made g' lv i hi no own V hV a) (fun s h1 h2 => (tn.signs i hi s h1 h2 V hV).2 t j a) o
    have ow := lk.own_.1 ox
    obtain ⟨z, hz, ne⟩ := st.paid V hV t j _ a ow
    by_cases iv : IsVault (W V) I
    · obtain ⟨P, Bs, rent, more, slot, -, -, -, b⟩ := st.vaults V iv
      obtain ⟨tag, says⟩ := (b.recs _).says a ow
      exact ⟨(lk.data 0 (says_long says)).trans tag, by rw [lk.len_]; exact says_sized says, z, lam.trans hz, ne⟩
    · exact absurd ow ((st.free V hV iv t j _ a).not_own nz)
  · have e := tn.rest k fun i hi e => h ⟨i, hi, e⟩
    rw [e] at o ⊢
    exact st.paid V hV t j k a o

/-- What a run that has no vault did is far from every vault. -/
theorem foot_far (F : FootAny Q Tx m g' c A D l) (e : progOf m D l = I) (V : Dg) (i : Nat) (hi : i < c) :
    ∃ S' V', Did S' Q Tx I V' (keyOf_ m A i) ⟨m, A i⟩ ⟨g', A i⟩ ∧ ∀ u, AtName S' Q I V' (keyOf_ m A i) u → (∀ t n, u = Kit.word t.tag → ¬ At S₀ Q I V t n (keyOf_ m A i)) ∧ (u = vaultTag_ → keyOf_ m A i ≠ V) := by
  subst e
  have one : (⟨1#64, 0#64, 0#64, 0#64⟩ : Dg) ≠ Dg.zero := by decide
  obtain ⟨V', hV'⟩ : ∃ V' : Dg, keyOf_ m A i ≠ V' := by
    by_cases z : keyOf_ m A i = Dg.zero
    · exact ⟨_, fun e => one (e.symm.trans z)⟩
    · exact ⟨_, z⟩
  refine ⟨fun _ _ _ => none, V', F _ V' i hi, fun u a => ⟨fun t n e => ?_, fun e => absurd (a.vault e) hV'⟩⟩
  obtain ⟨n', -, h⟩ := a.record t e
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h
  cases h

/-- A vault stays one in a run of its own. -/
theorem vault_stays {S : Runtime} (nz : I ≠ Dg.zero) (d : Did S Q Tx I V V x y) (iv : IsVault x I) (signed : ∀ s, x.g.load .b1 (.ofNat (x.a + aSigner)) = some s → s ≠ 0 → False) : IsVault y I := by
  cases d with
  | left like more => exact iv.like like
  | kept u own tag here told after =>
    obtain rfl : u = vaultTag_ := Option.some.inj (tag.symm.trans iv.tag)
    rcases after with ⟨n, -⟩ | ⟨o, w, l, -⟩
    · exact absurd rfl n
    · exact ⟨o, w, (l rfl).trans iv.len⟩
  | made u no own tag here other => exact absurd iv.own (no.not_own nz)
  | given s none_ => obtain ⟨s, h1, h2⟩ := s; exact (signed s h1 h2).elim
  | back own none_ after => exact absurd (iv.len.symm.trans none_) (by decide)
  | check own zero own' tag told => exact absurd (Option.some.inj (zero.symm.trans iv.tag)) (by decide +kernel)
  | claims by_ own was after =>
    rcases was with z | z
    · exact absurd (Option.some.inj (z.symm.trans iv.tag)) (by decide +kernel)
    · exact absurd (Option.some.inj (z.symm.trans iv.tag)) claims_apart.1
  | others no some_ still => exact absurd iv.own no
end

/-- The instructions: with a vault that was open before, the one that begins one, four without, and those of the claims, which have none. -/
theorem sorts : ∀ x ∈ handlers, (∃ v, (x.1, v) ∈ onVault) ∨ x = (Life.opOpen, Life.open_) ∨ x = (Settle.opCheckClose, Settle.checkClose) ∨ x = (Settle.opTakeCheck, Settle.take) ∨ x = (Crossing.opBack, Crossing.back) ∨ x = (Shown.opProgram, Shown.program) ∨ x ∈ Shown.handled := by
  intro x hx
  simp only [handlers, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
  all_goals first
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr (.inl rfl)))
    | exact .inr (.inr (.inr (.inr (.inl rfl))))
    | exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr hx)))))
    | exact .inl ⟨0, by decide⟩
    | exact .inl ⟨1, by decide⟩
    | exact .inl ⟨3, by decide⟩
    | exact .inl ⟨4, by decide⟩

/-- What a run does to the accounts of claims: unless its instruction is one of theirs, each that is there afterwards was there, with the same data. -/
def ClaimsStay (I : Dg) (W W' : World) (by_ : Prop) : Prop := by_ ∨ ∀ k, (W' k).own I → (W' k).w 0 = some Settle.claimsTag → 8 ≤ (W' k).len → (W k).own I ∧ (W k).Like (W' k)

theorem Turn.claims {m g' : GuestMem} {c D l : Nat} {A : Nat → Nat} (tn : Turn S₀ S K I Vs Q W W' m g' c A D l) (nz : I ≠ Dg.zero) (F : ∀ i, i < c → ∃ S' V', Did S' Q Tx I V' (keyOf_ m A i) ⟨m, A i⟩ ⟨g', A i⟩) : ClaimsStay I W W' (ByClaims m) := by
  by_cases b : ByClaims m
  · exact .inl b
  refine .inr fun k own tag long => ?_
  by_cases h : ∃ i, i < c ∧ k = keyOf_ m A i
  · obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨S', V', d⟩ := F i hi
    rw [tn.after i hi] at own tag long ⊢
    obtain ⟨o, lk⟩ := did_claims nz d b own tag long
    have g_ := (tn.given_ i hi).1
    exact ⟨g_.own_.1 o, g_.trans_ lk⟩
  · have e := tn.rest k fun i hi e => h ⟨i, hi, e⟩
    rw [e] at own tag long ⊢
    exact ⟨own, .refl _⟩

/-- The compiled dispatch selects a handler on the very layout the account
walk found. The handler's memory is final when it keeps the saved opcode. -/
theorem walked_handler {out : Assembled} (b : build = .ok out) {h : SyscallHandler}
    (answers : Answers h S) {vm v : VmState} (V : Entry vm) (F : Flat vm.mem) {k : Nat}
    (run : Accepts out.prog h k vm v) :
    ∃ m c A L D l, Walks S vm.mem m ∧ Began vm.mem m c A L D l ∧
      ∃ x ∈ handlers, (at_ tagAt).val m = some (.ofNat x.1) ∧
        ∃ i g', x.2.eval S statements (i + 1) 1 m = .ok g' ∧ (TagSame m g' → v.mem = g') := by
  obtain ⟨i, m0, m, tag, F1, h0, e1, K1, t, x, hx, rfl, g', r, fin⟩ := vault_runs b answers V F run
  obtain ⟨c, A, L, D, l, K0, wk⟩ := walked F h0
  have t0 : tagAt = heap + 1176 := rfl
  have B : Began vm.mem m c A L D l := ⟨F1, wk.keeps K0.flat K1 (by intro x hx; cases List.mem_singleton.1 hx; simp only [t0, heap, input]; omega),
    K0.trans (K1.widen (by intro x hx; cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, by simp only [t0]; omega⟩))⟩
  have wks : Walks S vm.mem m := ⟨_, m0, _, h0, e1, K1, t⟩
  cases i with
  | zero => cases r
  | succ i =>
    exact ⟨m, c, A, L, D, l, wks, B, x, hx, t, i, g', r, fun s => fin (by rw [at_val] at t ⊢; exact s _ t)⟩

/-- **One run**: every vault's books are right after it and the accounts of claims are its instruction's or as they were, or it met a clash. The run's instruction is the one that some memory `m` names, which the
walk of its accounts leaves. -/
theorem ran_feet {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) (hd : Handled Tx K Q N) (ck : Checked_ Tx) {rs : List Past_} {h : SyscallHandler} {vm v : VmState} {k : Nat}
    (car : Carries J S₀ K Q N I (⟨W, W', now, S, vm.mem⟩ :: rs))
    (st : StandsWith J S₀ Tx K Q I Vs n clock W) (hn : n < 2 ^ 36) (ht : now < 2 ^ 62) (on : clock ≤ now) (host : Host S₀ S K I h now) (V : Entry vm) (F : Flat vm.mem) (run : Accepts out.prog h k vm v)
    (turn : ∀ {m : GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks S vm.mem m → Began vm.mem m c A L D l → Turn S₀ S K I Vs Q W W' m v.mem c A D l) (begun : ∀ k, IsVault (W' k) I → Vs k) :
    Met S₀ K Q I (⟨W, W', now, S, vm.mem⟩ :: rs) ∨ StandsWith J S₀ Tx K Q I Vs (n + 1) now W' ∧ ∃ m, Walks S vm.mem m ∧ ClaimsStay I W W' (ByClaims m) := by
  have T := host.tidy; have Y := host.system
  obtain ⟨m, c, A, L, D, l, wks, B, x, hx, t, i, g', r, ends⟩ := walked_handler b host.answers V F run
  have tn := turn wks B
  have lv : Leaves_ S m g' := ⟨x, hx, t, i, r⟩
  have nz := names.prog
  have eI := tn.prog
  have W0 := tn.whole
  -- Without a vault.
  have plain_ : TagSame m g' ∧ FootAny Q Tx m g' c A D l → StandsWith J S₀ Tx K Q I Vs (n + 1) now W' ∧ ∃ m, Walks S vm.mem m ∧ ClaimsStay I W W' (ByClaims m) := fun ⟨s, ft⟩ => by
    rw [ends s] at tn
    refine ⟨?_, m, wks, tn.claims (Tx := Tx) nz fun i hi => by obtain ⟨S', V', d, -⟩ := foot_far (S₀ := S₀) ft eI Dg.zero i hi; exact ⟨S', V', d⟩⟩
    refine st.next on tn.sound begun (fun _ => False) (fun V hV _ k => tn.spares B lv nz st.sound hV (fun i hi => foot_far ft eI V i hi) k) (fun _ h => h.elim) (fun k => tn.told st ck.like nz (fun i hi => ?_) k)
      (tn.paid lv st nz host.price fun i hi => ⟨Dg.zero, by have := ft S Dg.zero i hi; rwa [eI] at this⟩)
    obtain ⟨S', V', d, -⟩ := foot_far (S₀ := S₀) ft eI Dg.zero i hi
    exact ⟨S', V', d⟩
  rcases sorts x hx with ⟨v', hv'⟩ | rfl | rfl | rfl | rfl | rfl | ck'
  · -- With a vault, which was one.
    obtain ⟨lt, iv⟩ := vault_there T Y B W0 hv' (show (x.1, x.2) ∈ handlers from hx) r
    rw [eI] at iv
    obtain ⟨lk, lam⟩ := tn.given_ v' lt
    have iw : IsVault (W (keyOf_ m A v')) I := iv.like lk.symm
    have hV := st.begun _ iw
    obtain ⟨P, Bs, rent, more, slot, le, since, early, bk⟩ := st.vaults _ iw
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    obtain ⟨rent1, le1, held⟩ := bk.held.like (st.sound _) (began_sound B lt) lk iw.len ⟨z, z, hz, lam.trans hz, Nat.le_refl _⟩
    have seat := bk.seat.like lk iw.len
    have d := host.derives
    have right := tn.right B st.sound d (v := v') rfl bk
    have set : Setting S Q m g' c A D l v' :=
      { whole := W0, keys := tn.keys
        addresses := by rw [eI]; exact ⟨fun a b => names.one hV ((at_iff d).1 a) ((at_iff d).1 b), fun a b => (names.two hV hV ((at_iff d).1 a) ((at_iff d).1 b)).2⟩
        made := by rw [eI]; exact fun i hi no own _ _ a => tn.made g' lv i hi no own _ hV ((at_iff d).1 a)
        asked := tn.asked
        signs := by rw [eI]; exact fun i hi s h1 h2 _ _ a => (tn.signs i hi s h1 h2 _ hV).2 _ _ ((at_iff d).1 a) }
    have tx : ∀ i, i < c → (Acc.mk m (A i)).own (progOf m D l) → (Acc.mk m (A i)).w 0 = some Settle.checkTag → Tx ⟨m, A i⟩ := fun i hi o w => tn.had st ck.like hi (eI ▸ o) w
    have nz' : progOf m D l ≠ Dg.zero := by rw [eI]; exact nz
    have all : Clash K m c A D v' Bs ∨ ∃ P' Bs' ps, (P' = P ∨ Acts turbo Q N (keyOf_ m A v') now (Settle.patient P more) ps (Settle.patient P' more)) ∧ Mine P' ∧ Held P' rent1 g' (A v') ∧ Seat more P' Bs' g' (A v') ∧
        TagSame m g' ∧ Right S K Q m g' c A D l v' P' Bs' ∧ Beside S K Q m c A D l v' P P' Bs Bs' ∧ Foot S Q Tx m g' c A D l v' := by
      by_cases es : x.1 = Settle.opSettle
      · have hs : x = (Settle.opSettle, Settle.settle) := handler_is hx (by simp only [handlers, List.mem_cons, true_or, or_true]) (congrArg UInt64.ofNat es)
        subst hs
        obtain rfl : v' = 1 := one_vault _ hv' (Settle.opSettle, 1) (by decide) rfl
        exact hd.settle T Y host.hashes (keyOf_ m A 1) B r set nz' tx (tn.certified t) (Nat.le_trans le on) host.clock (car.since since) bk.mine (early.slots on host.clock hn ht) held seat right
      · exact hd.kept T Y host.hashes (keyOf_ m A v') hv' (show (x.1, x.2) ∈ handlers from hx) es B r set nz' tx (Nat.le_trans le on) host.clock (car.since since) bk.mine (early.slots on host.clock hn ht) held seat right
    rcases all with clash | ⟨P', Bs', ps, step, mine, held', seat', same, right', beside, foot⟩
    · exact .inl ⟨_, List.mem_cons_self, m, c, A, L, D, l, v', P, Bs, rent, more, wks, B, lt, bk, clash⟩
    rw [ends same] at tn
    have foot' : ∀ i, i < c → Did S Q Tx I (keyOf_ m A v') (keyOf_ m A i) ⟨m, A i⟩ ⟨g', A i⟩ := fun i hi => by have := foot i hi; rwa [eI] at this
    refine .inr ⟨?_, m, wks, tn.claims (Tx := Tx) nz fun i hi => ⟨S, _, foot' i hi⟩⟩
    refine (st.next on tn.sound begun (· = keyOf_ m A v') (fun U hU ne k => tn.spares B lv nz st.sound hU (fun i hi => ⟨S, _, foot' i hi, fun u a => ⟨fun t n e => ?_, fun e => ?_⟩⟩) k) (fun U e => ?_)
      (fun k => tn.told st ck.like nz (fun i hi => ⟨S, _, foot' i hi⟩) k) (tn.paid lv st nz host.price fun i hi => ⟨_, foot' i hi⟩))
    · obtain ⟨n', a'⟩ := a.record t e
      exact fun a2 => ne (names.two hU hV a2 ((at_iff d).1 a')).1
    · exact fun e' => ne (e'.symm.trans (a.vault e))
    · subst e
      have we := tn.after v' lt
      refine ⟨?_, P', Bs', rent1, more, ?_⟩
      · rw [we]; exact vault_stays nz (foot' v' lt) iv fun s h1 h2 => (tn.signs v' lt s h1 h2 _ hV).1 rfl
      have books : BooksOf S₀ K Q I W' (keyOf_ m A v') P' Bs' rent1 more := by
        refine ⟨by rw [we]; exact held', by rw [we]; exact seat', fun k => ?_, mine, Nat.lt_of_lt_of_le bk.rich le1⟩
        by_cases h : ∃ i, i < c ∧ k = keyOf_ m A i
        · obtain ⟨i, hi, rfl⟩ := h
          have := right' i hi
          rw [eI] at this
          rw [tn.after i hi]; exact (rec_iff d).1 this
        · have h : ∀ i, i < c → k ≠ keyOf_ m A i := fun i hi e => h ⟨i, hi, e⟩
          have := beside k (W k) h (by rw [eI]; exact (rec_iff d).2 (bk.recs k))
          rw [eI] at this
          rw [tn.rest k h]; exact (rec_iff d).1 this
      rcases step with rfl | act
      · exact ⟨slot, Nat.le_trans le on, since, early.later on, books⟩
      · exact ⟨now, Nat.le_refl _, car.acts _ List.mem_cons_self (Nat.le_trans le on) since bk books act, early.acts on act, books⟩
  · -- One that begins a vault.
    obtain ⟨same, lt, no, iv, fund, rest_⟩ := open_does T Y B W0 r
    obtain ⟨root, now', start, lease, wind, window, gap, rent, more, clk, le, small, held, seat⟩ := open_port T Y B W0 r
    obtain rfl := host.clock _ clk
    rw [ends same] at tn
    rw [eI] at iv
    have we := tn.after 1 lt
    have iv' : IsVault (W' (keyOf_ m A 1)) I := by rw [we]; exact iv
    have hV := begun _ iv'
    have was : ¬ IsVault (W (keyOf_ m A 1)) I := fun v => ((tn.given_ 1 lt).1.nobodys_.1 no).not_own nz v.own
    have key : ∀ {i}, A i = A 1 → keyOf_ m A i = keyOf_ m A 1 := fun e => by unfold keyOf_; rw [e]
    have foot : ∀ i, i < c → Did S Q Tx I (keyOf_ m A 1) (keyOf_ m A i) ⟨m, A i⟩ ⟨g', A i⟩ := fun i hi => by
      rcases rest_ i hi with e | ⟨a, b⟩
      · rw [key e, e]; exact .made vaultTag_ no iv.own iv.tag AtName.vault_ others_apart.1 (unkind (by simp [otherNames]))
      · exact .left a b
    refine .inr ⟨?_, m, wks, tn.claims (Tx := Tx) nz fun i hi => ⟨S, _, foot i hi⟩⟩
    refine (st.next on tn.sound begun (· = keyOf_ m A 1) (fun U hU ne k => tn.spares B lv nz st.sound hU (fun i hi => ⟨S, _, foot i hi, fun u a => ⟨fun t n e => ?_, fun e => ?_⟩⟩) k) (fun U e => ?_)
      (fun k => tn.told st ck.like nz (fun i hi => ⟨S, _, foot i hi⟩) k) (tn.paid lv st nz host.price fun i hi => ⟨_, foot i hi⟩))
    · obtain ⟨n', a'⟩ := a.record t e
      exact fun a2 => ne (names.two hU hV a2 ((at_iff host.derives).1 a')).1
    · exact fun e' => ne (e'.symm.trans (a.vault e))
    · subst e
      have rich : 0 < rent := by
        obtain ⟨z, h1, h2⟩ := fund host.price
        obtain ⟨z', h3, h4⟩ := held.lamports
        cases (show some z = some z' from h1.symm.trans h3)
        have h4 : z.toNat = rent + 0 := h4
        have : z.toNat ≠ 0 := fun e => h2 (UInt64.toNat_inj.mp e)
        omega
      suffices books : BooksOf S₀ K Q I W' (keyOf_ m A 1) (fresh_ root start lease wind window gap) [] rent more from
        ⟨iv', _, [], rent, more, now', Nat.le_refl _, car.opened _ List.mem_cons_self was iv' le books, ⟨small, fun t (h : t ∈ ([] : List Nat)) => by cases h⟩, books⟩
      refine BooksOf.opened nz (by rw [we]; exact held) (by rw [we]; exact seat) rich ?_
      intro k t n a
      have old := st.free _ hV was t n k a
      by_cases h : ∃ i, i < c ∧ k = keyOf_ m A i
      · obtain ⟨i, hi, rfl⟩ := h
        rw [tn.after i hi]
        rcases rest_ i hi with e | ⟨lk, -⟩
        · exfalso
          rw [key e] at a
          exact names_apart t vaultTag_ (by simp [otherNames]) (Option.some.inj ((tn.made g' lv 1 lt no iv.own _ hV a).symm.trans iv.tag))
        · exact lk.nobodys_.2 ((tn.given_ i hi).1.nobodys_.2 old)
      · rw [tn.rest k fun i hi e => h ⟨i, hi, e⟩]; exact old
  · exact .inr (plain_ (check_close_foot T Y B W0 (by rw [eI]; exact nz) r))
  · exact .inr (plain_ (take_foot T Y B W0 r (ck.taken T B r)))
  · exact .inr (plain_ (back_foot T Y B W0 (by rw [eI]; exact nz) r))
  · exact .inr (plain_ (Shown.program_foot T Y B W0 r).1)
  · exact .inr (plain_ (Shown.handled_foot T Y B W0 ck' (by rw [at_val] at t; exact t) r).1)

/-- **One run**: every vault's books are right after it, or it met a clash. -/
theorem ran_stands {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) (hd : Handled Tx K Q N) (ck : Checked_ Tx) {rs : List Past_} {h : SyscallHandler} {vm v : VmState} {k : Nat}
    (car : Carries J S₀ K Q N I (⟨W, W', now, S, vm.mem⟩ :: rs))
    (st : StandsWith J S₀ Tx K Q I Vs n clock W) (hn : n < 2 ^ 36) (ht : now < 2 ^ 62) (on : clock ≤ now) (host : Host S₀ S K I h now) (V : Entry vm) (F : Flat vm.mem) (run : Accepts out.prog h k vm v)
    (turn : ∀ {m : GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks S vm.mem m → Began vm.mem m c A L D l → Turn S₀ S K I Vs Q W W' m v.mem c A D l) (begun : ∀ k, IsVault (W' k) I → Vs k) :
    Met S₀ K Q I (⟨W, W', now, S, vm.mem⟩ :: rs) ∨ StandsWith J S₀ Tx K Q I Vs (n + 1) now W' :=
  (ran_feet b names hd ck car st hn ht on host V F run turn begun).imp id (·.1)

/-- **Anything else that happens** leaves the books as they are. -/
theorem other_stands (names : Names S₀ Q I Vs) (ck : Checked_ Tx) (st : StandsWith J S₀ Tx K Q I Vs n clock W) (on : clock ≤ now) (sound : ∀ k, Sound (W' k))
    (owned : ∀ k, (W k).own I → (W k).len ≠ 0 → Funded (W k) → (W k).Like (W' k) ∧ NoLess (W k) (W' k))
    (made : ∀ k, ¬ ((W k).own I ∧ (W k).len ≠ 0 ∧ Funded (W k)) → (W' k).own I → 8 ≤ (W' k).len → (W' k).w 0 = some 0 ∨ (W k).own I ∧ (W k).Like (W' k))
    (quiet : ∀ k, ¬ Nowhere S₀ Q I Vs k → (W k).nobodys → (W' k).nobodys) : StandsWith J S₀ Tx K Q I Vs n now W' := by
  have nz := names.prog
  have apart : (0 : UInt64) ≠ vaultTag_ ∧ (0 : UInt64) ≠ Settle.checkTag := by decide +kernel
  have back : ∀ V, IsVault (W' V) I → IsVault (W V) I := fun V iv => by
    by_cases a : (W V).own I ∧ (W V).len ≠ 0 ∧ Funded (W V)
    · exact iv.like (owned V a.1 a.2.1 a.2.2).1.symm
    · rcases made V a iv.own (by rw [iv.len]; exact vaultLen_big) with z | ⟨-, lk⟩
      · exact absurd (Option.some.inj (z.symm.trans iv.tag)) apart.1
      · exact iv.like lk.symm
  have forth : ∀ V, IsVault (W V) I → (W V).Like (W' V) ∧ NoLess (W V) (W' V) := fun V iv => by
    obtain ⟨P, Bs, rent, more, slot, -, -, -, b⟩ := st.vaults V iv
    exact owned V iv.own (by rw [iv.len]; decide) (b.held.funded b.rich)
  refine ⟨sound, fun V iv => st.begun V (back V iv), fun V iv => ?_, fun V hV niv t m k a => ?_, fun k o w long => ?_, fun V hV t m k a o => ?_⟩
  · have old := back V iv
    obtain ⟨P, Bs, rent, more, slot, le, since, early, b⟩ := st.vaults V old
    obtain ⟨lk, nl⟩ := forth V old
    obtain ⟨rent', le', h⟩ := b.held.like (st.sound V) (sound V) lk old.len nl
    refine ⟨P, Bs, rent', more, slot, Nat.le_trans le on, since, ⟨early.gap, fun t ht => Nat.le_trans (early.sent t ht) (by omega)⟩, h, b.seat.like lk old.len, fun k => ?_, b.mine, Nat.lt_of_lt_of_le b.rich le'⟩
    by_cases a : ∃ t n, At S₀ Q I V t n k
    · obtain ⟨t, m, a⟩ := a
      by_cases o : (W k).own I
      · exact (b.recs k).like (owned k o (says_sized ((b.recs k).says a o).2) (st.paid V (st.begun V old) t m k a o)).1 (st.sound k).small (sound k).small
      · have z := quiet k (fun w => (w V (st.begun V old)).2 t m a) ((b.recs k).unsaid a o).1
        exact ⟨fun _ q => absurd q (z.not_own nz), fun a' _ => ⟨z, ((b.recs k).unsaid a' o).2⟩⟩
    · exact ⟨fun a' => absurd ⟨_, _, a'⟩ a, fun a' => absurd ⟨_, _, a'⟩ a⟩
  · exact quiet k (fun w => (w V hV).2 t m a) (st.free V hV (fun iv => niv (iv.like (forth V iv).1)) t m k a)
  · by_cases a : (W k).own I ∧ (W k).len ≠ 0 ∧ Funded (W k)
    · have lk := (owned k a.1 a.2.1 a.2.2).1
      exact ck.like lk (st.checks k a.1 ((lk.symm.data 0 long).trans w) (by rw [← lk.len_]; exact long))
    · rcases made k a o long with z | ⟨o', lk⟩
      · exact absurd (Option.some.inj (z.symm.trans w)) apart.2
      · exact ck.like lk (st.checks k o' ((lk.symm.data 0 long).trans w) (by rw [← lk.len_]; exact long))
  · by_cases ow : (W k).own I
    · have sized : (W k).len ≠ 0 := by
        by_cases iv : IsVault (W V) I
        · obtain ⟨P, Bs, rent, more, slot, -, -, -, b⟩ := st.vaults V iv
          exact says_sized ((b.recs k).says a ow).2
        · exact absurd ow ((st.free V hV iv t m k a).not_own nz)
      obtain ⟨p, q, h1, h2, h3⟩ := (owned k ow sized (st.paid V hV t m k a ow)).2
      obtain ⟨z, hz, ne⟩ := st.paid V hV t m k a ow
      cases (show some p = some z from h1.symm.trans hz)
      refine ⟨q, h2, fun e => ne (UInt64.toNat_inj.mp ?_)⟩
      rw [e] at h3
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    · have no : (W k).nobodys := by
        by_cases iv : IsVault (W V) I
        · obtain ⟨P, Bs, rent, more, slot, -, -, -, b⟩ := st.vaults V iv
          exact ((b.recs k).unsaid a ow).1
        · exact st.free V hV iv t m k a
      exact absurd o ((quiet k (fun w => (w V hV).2 t m a) no).not_own nz)

/-- What is so at each moment of a life, or a run of it met a clash. -/
theorem life_stands {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) (hd : Handled Tx K Q N) (ck : Checked_ Tx) {rs : List Past_}
    (life : Life S₀ K Q I Vs out rs clock W) (car : Carries J S₀ K Q N I rs) : rs.length < 2 ^ 36 → clock < 2 ^ 62 → Met S₀ K Q I rs ∨ StandsWith J S₀ Tx K Q I Vs rs.length clock W := by
  induction life with
  | deployed now sound none_ free =>
    exact fun _ _ => .inr ⟨sound, fun k iv => absurd iv.own (none_ k), fun V iv => absurd iv.own (none_ V), fun V hV _ t n k a => free V hV t n k a, fun k o => absurd o (none_ k), fun _ _ _ _ k _ o => absurd o (none_ k)⟩
  | ran was on host V F run turn begun ih =>
    intro hn ht
    rw [List.length_cons] at hn
    rcases ih car.tail (by omega) (by omega) with ⟨r, hr, q⟩ | st
    · exact .inl ⟨r, List.mem_cons_of_mem _ hr, q⟩
    · exact ran_stands b names hd ck car st (by omega) ht on host V F run turn begun
  | other was on sound owned made quiet ih =>
    intro hn ht
    exact (ih car hn (by omega)).imp id fun st => other_stands names ck st on sound owned made quiet

/-- **Every account of claims is what an instruction of theirs left.** At each moment of a life, an account of the program under that name has the data that it had after some run of that life whose instruction is
one of `Shown.handled`: no other instruction of the program, and nothing else that happens on Solana, makes such an account or writes one. Or a run of that life met a clash. -/
theorem claims_are_of_runs {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) (hd : Handled Tx K Q N) (ck : Checked_ Tx) {rs : List Past_} (life : Life S₀ K Q I Vs out rs clock W) :
    rs.length < 2 ^ 36 → clock < 2 ^ 62 → Met S₀ K Q I rs ∨ ∀ k, (W k).own I → (W k).w 0 = some Settle.claimsTag → 8 ≤ (W k).len →
      ∃ r ∈ rs, (∃ m, Walks r.runtime r.input m ∧ ByClaims m) ∧ (r.after k).own I ∧ (r.after k).Like (W k) := by
  induction life with
  | deployed now sound none_ free => exact fun _ _ => .inr fun k own _ _ => absurd own (none_ k)
  | ran was on host V F run turn begun ih =>
    intro hn ht
    rw [List.length_cons] at hn
    rcases ih (by omega) (by omega) with ⟨r, hr, q⟩ | old
    · exact .inl ⟨r, List.mem_cons_of_mem _ hr, q⟩
    rcases life_stands b names hd ck was (since_carried _) (by omega) (by omega) with ⟨r, hr, q⟩ | st
    · exact .inl ⟨r, List.mem_cons_of_mem _ hr, q⟩
    rcases ran_feet b names hd ck (since_carried _) st (by omega) ht on host V F run turn begun with q | ⟨-, m, wks, by_ | stay⟩
    · exact .inl q
    · exact .inr fun k own _ _ => ⟨_, List.mem_cons_self, ⟨m, wks, by_⟩, own, .refl _⟩
    · refine .inr fun k own tag long => ?_
      obtain ⟨o, lk⟩ := stay k own tag long
      obtain ⟨r, hr, w, o', lk'⟩ := old k o ((lk.data 0 (by rw [← lk.len_]; exact long)).symm.trans tag) (by rw [← lk.len_]; exact long)
      exact ⟨r, List.mem_cons_of_mem _ hr, w, o', lk'.trans_ lk⟩
  | @other rs₁ _ _ U U' was on sound owned made quiet ih =>
    intro hn ht
    refine (ih hn (by omega)).imp id fun old k own tag long => ?_
    have go : (U k).own I → (U k).Like (U' k) → ∃ r ∈ rs₁, (∃ m, Walks r.runtime r.input m ∧ ByClaims m) ∧ (r.after k).own I ∧ (r.after k).Like (U' k) := fun o lk => by
      obtain ⟨r, hr, w, o', lk'⟩ := old k o ((lk.data 0 (by rw [← lk.len_]; exact long)).symm.trans tag) (by rw [← lk.len_]; exact long)
      exact ⟨r, hr, w, o', lk'.trans_ lk⟩
    by_cases h : (U k).own I ∧ (U k).len ≠ 0 ∧ Funded (U k)
    · exact go h.1 (owned k h.1 h.2.1 h.2.2).1
    · rcases made k h own long with z | ⟨o, lk⟩
      · exact absurd (Option.some.inj (z.symm.trans tag)) (by decide +kernel)
      · exact go o lk

/-- **Whatever anybody sends to the program, and whatever else happens on Solana, every vault of it is the model's.** At each moment of a life that began when the program was deployed, for every address `V` with
a vault of the program: the account there is a port `P` that the model's instructions led to, the last of them no later than now, and every account there is that is at an address of one of `V`'s records says
what `P` and its batches say, or is nobody's. Or a run of that life met a clash. -/
theorem the_program_is_the_models {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) (hd : Handled Tx K Q N) (ck : Checked_ Tx) {rs : List Past_} (life : Life S₀ K Q I Vs out rs clock W)
    (few : rs.length < 2 ^ 36) (soon : clock < 2 ^ 62) :
    Met S₀ K Q I rs ∨ ∀ V, IsVault (W V) I → ∃ P Bs rent more slot, slot ≤ clock ∧ Since turbo Q N V slot (Settle.patient P more) ∧ BooksOf S₀ K Q I W V P Bs rent more :=
  (life_stands b names hd ck life (since_carried rs) few soon).imp id fun st V iv => by
    obtain ⟨P, Bs, rent, more, slot, le, since, -, b⟩ := st.vaults V iv
    exact ⟨P, Bs, rent, more, slot, le, since, b⟩

/-- Read the two port invariants together with the account they describe,
after any number of runs, including sends and crossings. -/
theorem port_invariants {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs)
    (hd : Handled Tx K Q N) (ck : Checked_ Tx) {rs : List Past_} (life : Life S₀ K Q I Vs out rs clock W)
    (few : rs.length < 2 ^ 36) (soon : clock < 2 ^ 62) (clear : ¬ Met S₀ K Q I rs) (iv : IsVault (W V) I) :
    ∃ P rent, Held P rent (W V).g (W V).a ∧ Some_ P ∧ Crossing.Shown P ∧ 0 < rent := by
  obtain ⟨P, _, rent, _, _, _, _, bk⟩ := (the_program_is_the_models b names hd ck life few soon).resolve_left clear V iv
  exact ⟨P, rent, bk.held, bk.mine.1, bk.mine.2, bk.rich⟩

/-- **So every vault can pay whom it owes, and pays nobody twice**: its lamports, beside its own rent, are what waits in the queue, what settled exits have still to be paid and what the ledger below has; no
exit is claimed twice, and no entry goes back twice, nor one that a batch took. -/
theorem every_vault_is_solvent {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) (hd : Handled Tx K Q N) (ck : Checked_ Tx) {rs : List Past_} (life : Life S₀ K Q I Vs out rs clock W)
    (few : rs.length < 2 ^ 36) (soon : clock < 2 ^ 62) :
    Met S₀ K Q I rs ∨ ∀ V, IsVault (W V) I → ∃ P rent, Held P rent (W V).g (W V).a ∧
      P.v.lamports = still P.v.untaken P.v.inbox P.v.reclaimed + still P.v.exits 0 P.v.claimed + (P.v.taken - amt P.v.exits - P.v.left) ∧ P.v.claimed.Nodup ∧ P.v.reclaimed.Nodup ∧ ∀ i ∈ P.v.reclaimed, P.v.inbox ≤ i :=
  (the_program_is_the_models b names hd ck life few soon).imp id fun all V iv => by
    obtain ⟨P, Bs, rent, more, slot, -, since, b⟩ := all V iv
    exact ⟨P, rent, b.held, (port_solvent since).1, (port_once since).1, (port_once since).2.1, (port_once since).2.2⟩

/-! ## Every handler -/

/-- What is known of a check: it was told some exits. -/
def WasTold (K : List UInt8 → Nat → UInt64) (x : Acc) : Prop := ∃ es, Settle.Telling K x.g x.a es

theorem checks_told : Checked_ (WasTold K) where
  like lk := fun ⟨es, E⟩ => ⟨es, E.laid ⟨lk.len, lk.data, lk.byte⟩⟩
  taken T B r := ⟨[], Settle.take_tells T B r⟩

/-- A handler's theorem, with what it takes named one by one. -/
local macro "handler " t:term : tactic => `(tactic| (unfold Kept; intro _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 b5 _ _ _ _ _ _ c1 c2 c3 c4 c5 c6 c7 c8; exact $t b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6 c7 c8))

/-- **Every instruction of the program that has a vault keeps its books.** One that is added to the table and has no proof fails here. -/
theorem every_handler (nb : ¬ Broken turbo Q) : Handled (WasTold K) K Q N where
  settle T Y hK vault := Settle.settle_kept T Y hK fun _ h => h
  kept {S} T Y hK vault {op v s} hv hs ne := by
    have at_ : ∀ {k : Nat}, (op, k) ∈ onVault → v = k := fun h => one_vault _ hv _ h rfl
    simp only [handlers, List.mem_cons, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hs
    · exfalso; exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Life.opOpen) _ hv)
    · obtain rfl := at_ (k := 1) (by decide); handler (deposit_kept T Y)
    · exfalso; exact ne rfl
    · obtain rfl := at_ (k := 0) (by decide); handler (claim_kept T Y hK)
    · obtain rfl := at_ (k := 0) (by decide); handler (hand_off_kept T Y)
    · exfalso; exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Settle.opCheckClose) _ hv)
    · obtain rfl := at_ (k := 1) (by decide); handler (flows_kept T Y fun B r ⟨_, E⟩ => ⟨_, Settle.flows_tells T hK B r E⟩)
    · obtain rfl := at_ (k := 1) (by decide); handler (check_settle_kept T Y fun B r ⟨_, E⟩ => ⟨_, Settle.check_settle_tells T B r E⟩)
    · obtain rfl := at_ (k := 0) (by decide); handler (freeze_kept T Y)
    · obtain rfl := at_ (k := 0) (by decide); handler (reclaim_kept T Y)
    · obtain rfl := at_ (k := 1) (by decide); handler (escape_kept T Y nb)
    · obtain rfl := at_ (k := 0) (by decide); handler (deposit_close_kept T Y)
    · obtain rfl := at_ (k := 1) (by decide); handler (post_kept T Y)
    · exfalso; exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Settle.opTakeCheck) _ hv)
    · obtain rfl := at_ (k := 1) (by decide); handler (fill_kept T Y)
    · obtain rfl := at_ (k := 1) (by decide); handler (expire_kept T Y)
    · obtain rfl := at_ (k := 1) (by decide); handler (seal_kept T Y)
    · obtain rfl := at_ (k := 0) (by decide); handler (resolve_kept T Y)
    · obtain rfl := at_ (k := 4) (by decide); handler (crossing_take_kept T Y)
    · obtain rfl := at_ (k := 3) (by decide); handler (crossing_seal_kept T Y)
    · obtain rfl := at_ (k := 1) (by decide); handler (land_kept T Y hK)
    · exfalso; exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Crossing.opBack) _ hv)
    · obtain rfl := at_ (k := 1) (by decide); handler (home_kept T Y nb)
    · obtain rfl := at_ (k := 0) (by decide); handler (crossing_reclaim_kept T Y)
    · obtain rfl := at_ (k := 0) (by decide); handler (read_kept T Y)
    · obtain rfl := at_ (k := 1) (by decide); handler (mover_kept T Y)
    · obtain rfl := at_ (k := 3) (by decide); handler (fetch_kept T Y)
    · obtain rfl := at_ (k := 1) (by decide); handler (Stakers.bond_kept T Y)
    · obtain rfl := at_ (k := 1) (by decide); handler (Stakers.unbond_kept T Y)
    · obtain rfl := at_ (k := 1) (by decide); handler (Stakers.release_kept T Y)
    · obtain rfl := at_ (k := 0) (by decide); handler (Stakers.slash_kept T Y)
    · obtain rfl := at_ (k := 0) (by decide); handler (Stakers.certify_kept T Y)
    · obtain rfl := at_ (k := 0) (by decide); handler (Stakers.share_kept T Y)
    · exfalso; exact absurd rfl ((by decide : ∀ x ∈ onVault, x.1 ≠ Shown.opProgram) _ hv)
    · exfalso; exact absurd (List.mem_map_of_mem (f := (·.1)) hs) ((by decide : ∀ x ∈ onVault, x.1 ∉ Shown.handled.map (·.1)) _ hv)

/-- **The closed world of the program**, with no premise about a handler. `Q` are the blocks that the ledger's own hash was asked of. The theorem is for every such `Q`, so read it of the finitely many that the
runs of this life opened (`Turn.asked`): then `Broken turbo Q` says that two of just those have one digest, or that one has the digest zero. -/
theorem the_closed_world {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {rs : List Past_} (life : Life S₀ K Q I Vs out rs clock W) (few : rs.length < 2 ^ 36) (soon : clock < 2 ^ 62) :
    Broken turbo Q ∨ Met S₀ K Q I rs ∨ ∀ V, IsVault (W V) I → ∃ P Bs rent more slot, slot ≤ clock ∧ Since turbo Q N V slot (Settle.patient P more) ∧ BooksOf S₀ K Q I W V P Bs rent more := by
  by_cases nb : Broken turbo Q
  · exact .inl nb
  · exact .inr (the_program_is_the_models b names (every_handler nb) checks_told life few soon)

/-- **The same, with what else the life carries**, and all that is so at that moment. -/
theorem the_closed_world_stands {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {rs : List Past_} (life : Life S₀ K Q I Vs out rs clock W) (car : Carries J S₀ K Q N I rs) (few : rs.length < 2 ^ 36)
    (soon : clock < 2 ^ 62) : Broken turbo Q ∨ Met S₀ K Q I rs ∨ StandsWith J S₀ (WasTold K) K Q I Vs rs.length clock W := by
  by_cases nb : Broken turbo Q
  · exact .inl nb
  · exact .inr (life_stands b names (every_handler nb) checks_told life car few soon)

/-! ## A life that is one -/

/-- A memory in which nothing can be read. -/
def blank : GuestMem := ⟨⟨0, .empty, false⟩, ⟨0x200000000, .empty, true⟩, ⟨0x300000000, .empty, true⟩, ⟨0x400000000, .empty, true⟩, #[]⟩
theorem blank_flat : Flat blank := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- Consistency for an unreadable world with no derived addresses.
The operational `first_day` in `Vault.Witness` provides accounts and addresses. -/
theorem empty_world_consistent (nz : I ≠ Dg.zero) (out : Assembled) : ∃ (S₀ : Runtime) (W : World), Names S₀ Q I (fun _ => True) ∧ Life S₀ K Q I (fun _ => True) out [] 0 W := by
  have none_ : ∀ {V : Dg} {t : Kind} {n : Nat} {x : Dg}, ¬ At (fun _ _ _ => none) Q I V t n x := fun ⟨_, h⟩ => by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h
    cases h
  refine ⟨fun _ _ _ => none, fun _ => ⟨blank, input⟩, ⟨nz, fun _ _ _ _ _ a => absurd a none_, fun _ _ _ _ _ _ _ a => absurd a none_⟩,
    .deployed 0 (fun _ => ⟨blank_flat, Nat.le_refl _, by decide⟩) (fun _ o => ?_) fun _ _ _ _ _ a => absurd a none_⟩
  obtain ⟨y, h, -⟩ := o
  have none_there : blank.load .b8 (.ofNat (input + (aOwner + 8 * 0))) = none := by decide +kernel
  have there : blank.load .b8 (.ofNat (input + (aOwner + 8 * 0))) = some (y 0) := h 0 (by decide)
  rw [none_there] at there
  cases there

end
#assert_std_axioms Mine.fresh BooksOf.opened Turn.right walked_handler port_invariants
#assert_std_axioms claims_are_of_runs empty_world_consistent the_program_is_the_models every_vault_is_solvent the_closed_world the_closed_world_stands
end SolanaLift.Vault

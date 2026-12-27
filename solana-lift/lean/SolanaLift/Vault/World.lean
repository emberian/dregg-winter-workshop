-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Foot

/-!
# All accounts there are, one run of a program, and its life

The words that a program's history is told in: all accounts (`World`), the walk that a run begins with (`Walks`), what the runtime does for one run (`Host`, `Turn`), and the runs one after another (`Life`). `Life` takes
the file as a parameter. The seven-instruction vault (`Vault/Clean.lean`) and the runtime's side (`Ran`) use it from here; what the full image's handlers do in such a life is in `ProgramWorld`, which this does not import.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false

/-- All accounts there are, by their addresses. -/
abbrev World := Dg → Acc

/-- An account that is a vault of the program with the address `I`. -/
structure IsVault (x : Acc) (I : Dg) : Prop where
  own : x.own I
  tag : x.w 0 = some vaultTag_
  len : x.len = vaultLen

namespace Settle
/-- **The header, whose data begin at `D`, is of a batch with the exits `es`**: its total is theirs, and its root that of the tree over them, for the vault at `a` and the number of its next batch. -/
structure HeaderOf (K : List UInt8 → Nat → UInt64) (g : GuestMem) (a D : Nat) (es : List Exit) : Prop where
  few : es.length ≤ 256
  total : ∃ x, wd g (D + hTotal) = some x ∧ x.toNat = amt (Life.flows es)
  root : dgOf g (.ofNat (D + hExits)) = treeRoot (nodeH K) 8 (leaves K (dgOf g (.ofNat (a + aKey))) (wAt g (.ofNat (a + (aData + vSeq)))) es)

/-- **What a vault that names no step ledger has for the exits of a batch**: the word of who certified it, that the header is of some exits. No check comes with such a settlement, so its accounts are
seven. L1 compares nothing else with the root and the total that the header has. -/
def HeaderSays (K : List UInt8 → Nat → UInt64) (g : GuestMem) (c : Nat) (A : Nat → Nat) (D : Nat) : Prop :=
  c = 7 → (∀ j, j < 4 → dw g (A 1) (vExecution + 8 * j) = some 0) → ∃ es, HeaderOf K g (A 1) D es

end Settle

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

/-- The run does not end for want of units: `k` steps are enough, and what the machine has at its beginning. -/
def Affords (prog : VerifiedProgram) (h : SyscallHandler) (k : Nat) (vm : VmState) : Prop := ∀ v, runFuel prog h k vm ≠ .halt .outOfCompute v

end SolanaLift.Vault

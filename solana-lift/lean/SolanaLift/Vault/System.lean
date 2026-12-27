-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Dispatch
import SolanaLift.Vault.PermuteSound
import SolanaLift.Vault.Trace

/-!
# What the System program does for the vault, and a run that goes through it

`SystemDoes`: a transfer, `CreateAccountAllowPrefund` and `Assign`, invoked with the bytes and pointers that the vault's program lays out, and what they leave in the caller's memory; and what the token
programs leave there (`Vault/TokenProgram`).

`create_ok`: `createF` makes the account that the seeds' address names: it was no one's, and is this program's, of the size asked and all zero.

`count_ok`: the slot that `countF` counts an entry from, and the vault's next.

`goes`: a run on symbols (`Trace`) that goes through the calls of the permutation, of `createF` and of `countF` too. What each did is in a list of its own (`Ev`), as the calls of the runtime are in the log. `transfer_ok` is what a transfer does that such a run ends at.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-! ## The System program -/

/-- Whatever a load at `p` gives is `v`. -/
def Says (g : GuestMem) (w : MemWidth) (p : Nat) (v : UInt64) : Prop := ∀ x, g.load w (.ofNat p) = some x → x = v

/-- The words at `ix` are an instruction of the System program, whose address is 32 zero bytes, with `n` accounts at `metas` and `len` bytes of data at `data`. -/
structure ToSystem (g : GuestMem) (ix metas data : Nat) (n len : UInt64) : Prop where
  program : ∃ s, Says g .b8 ix (.ofNat s) ∧ ∀ j, j < 4 → Says g .b8 (s + 8 * j) 0
  metas : Says g .b8 (ix + 8) (.ofNat metas)
  count : Says g .b8 (ix + 16) n
  data : Says g .b8 (ix + 24) (.ofNat data)
  len : Says g .b8 (ix + 32) len

/-- Account `i` of the instruction is the one whose header is at `a` in the input, writable, and all that is said of it at `infos` points into that header. -/
structure Named (g : GuestMem) (metas infos i a : Nat) (signs : UInt64) : Prop where
  place : input ≤ a ∧ a < 2 ^ 42
  key : Says g .b8 (metas + 16 * i) (.ofNat (a + aKey))
  writable : Says g .b1 (metas + 16 * i + 8) 1
  signer : Says g .b1 (metas + 16 * i + 9) signs
  info : Says g .b8 (infos + 56 * i) (.ofNat (a + aKey)) ∧ Says g .b8 (infos + 56 * i + 8) (.ofNat (a + aLamports)) ∧ Says g .b8 (infos + 56 * i + 24) (.ofNat (a + aData)) ∧
    Says g .b8 (infos + 56 * i + 32) (.ofNat (a + aOwner))
  len : ∃ v, Says g .b8 (infos + 56 * i + 16) v ∧ Says g .b8 (a + aLen) v

/-- Account `i` of an instruction of another program is the one whose header is at `a`, with `L` bytes of data, given to be written or not. -/
structure Listed (g : GuestMem) (metas infos i a : Nat) (w : Bool) (L : Nat) : Prop where
  place : input ≤ a ∧ a < 2 ^ 42
  key : Says g .b8 (metas + 16 * i) (.ofNat (a + aKey))
  writable : Says g .b1 (metas + 16 * i + 8) (if w then 1 else 0)
  info : Says g .b8 (infos + 56 * i) (.ofNat (a + aKey)) ∧ Says g .b8 (infos + 56 * i + 8) (.ofNat (a + aLamports)) ∧ Says g .b8 (infos + 56 * i + 24) (.ofNat (a + aData)) ∧
    Says g .b8 (infos + 56 * i + 32) (.ofNat (a + aOwner))
  len : Says g .b8 (infos + 56 * i + 16) (.ofNat L) ∧ Says g .b8 (a + aLen) (.ofNat L)

/-- `Transfer`, `SetAuthority`, `Burn` and `InitializeAccount3` of the token programs. -/
def tokenTags : List UInt64 := [3, 6, 8, 18]

/-- The headers have no byte in common. -/
def Apart (a b : Nat) : Prop := a + aData ≤ b ∨ b + aData ≤ a

/-- Distinct account regions have disjoint headers, even when the data is empty. -/
theorem Lay.headers_apart {base ext : Nat → Nat} {U : List Nat} (L : Lay base ext U)
    {p t : Nat} (hp : p ∈ U) (ht : t ∈ U) (p1 : 1 ≤ p ∧ p ≤ 32) (t1 : 1 ≤ t ∧ t ≤ 32)
    (ne : p ≠ t) : Apart (base p) (base t) := by
  have wide : ∀ i ∈ U, 1 ≤ i ∧ i ≤ 32 → aData ≤ ext i := by
    intro i hi bounds
    apply Nat.le_trans _ (L.wide i hi)
    unfold room
    rw [ite_eq_right (by omega), ite_eq_left bounds.2]
    exact Nat.le_add_right _ _
  have := wide p hp p1
  have := wide t ht t1
  have := L.apart p hp t ht ne p1.2
  unfold Apart
  omega

/-- `n` lamports went from the account at `a` to that at `b`. -/
def Moved (g g' : GuestMem) (a b : Nat) (n : UInt64) : Prop :=
  ∃ x y, wd g (a + aLamports) = some x ∧ wd g (b + aLamports) = some y ∧ n.toNat ≤ x.toNat ∧ y.toNat + n.toNat < 2 ^ 64 ∧
    wd g' (a + aLamports) = some (x - n) ∧ wd g' (b + aLamports) = some (y + n)

/-- The account at `t` is of the owner `o`, `sp` bytes long and all zero. -/
structure Fresh (g : GuestMem) (t : Nat) (sp : UInt64) (o : Nat → UInt64) : Prop where
  owner : ∀ j, j < 4 → wd g (t + (aOwner + 8 * j)) = some (o j)
  len : wd g (t + aLen) = some sp
  zero : ∀ i, i < sp.toNat → (memOf g).byte (.ofNat (t + aData + i)) = 0

/-- What is asked of the System program, as `sol_invoke_signed_c` shows it to a caller: of an invocation that comes back, for it ends the caller's transaction when the program it invokes refuses.
The runtime reads the instruction, the accounts and what is said of them where the pointers say; so where a word can be read at all, what it is asked is that word, and a premise of `Says` is met.

This is Agave 4.3: `system_processor.rs` (`transfer_verified`, `create_account_allow_prefund`) for what becomes of the accounts, and `cpi.rs` (`update_caller_account`) for what the caller's
memory has of it afterwards. That writes, for an account given as writable, its lamports, owner, length and data in the header, and the length once more in the caller's own description of the
account, which is at `infos`. `infos` is therefore among what changes. That the header at an address is one that the runtime wrote, and not bytes that look like one, `cpi.rs` checks too
(`check_account_info_pointer`, under the feature `syscall_parameter_address_restrictions`); the vault's program takes its addresses from the walk of the accounts. `CreateAccountAllowPrefund` is behind a feature of its name; without it the invocation does not come back. -/
structure SystemDoes (S : Runtime) : Prop where
  /-- `Transfer`: the source had the lamports, and the target's sum does not wrap (`checked_sub_lamports`, `checked_add_lamports`). -/
  transfer : ∀ {g g' : GuestMem} {ix infos metas data a b : Nat} {signers k n : UInt64}, Flat g → heap ≤ infos ∧ infos + 112 ≤ input → ToSystem g ix metas data 2 12 →
    Named g metas infos 0 a 1 → Named g metas infos 1 b 0 → Apart a b → Says g .b4 data 2 → Says g .b8 (data + 4) n →
    S sysInvoke [.ofNat ix, .ofNat infos, 2, signers, k] g = some (0, g') →
    Moved g g' a b n ∧ Keeps [(infos, 112), (a + aLamports, 8), (b + aLamports, 8)] g g'
  /-- `CreateAccountAllowPrefund` with an account that pays: the target gets its size and its owner, then the lamports. -/
  create : ∀ {g g' : GuestMem} {ix infos metas data t p : Nat} {signers k n sp : UInt64} {o : Nat → UInt64}, Flat g → heap ≤ infos ∧ infos + 112 ≤ input → ToSystem g ix metas data 2 52 →
    Named g metas infos 0 t 1 → Named g metas infos 1 p 1 → Apart p t → Says g .b4 data 13 → Says g .b8 (data + 4) n → Says g .b8 (data + 12) sp →
    (∀ j, j < 4 → Says g .b8 (data + (20 + 8 * j)) (o j)) → S sysInvoke [.ofNat ix, .ofNat infos, 2, signers, k] g = some (0, g') →
    Moved g g' p t n ∧ Fresh g' t sp o ∧ Keeps [(infos, 112), (t + aOwner, 48 + sp.toNat), (p + aLamports, 8)] g g'
  /-- And without one, which is refused where it asks for lamports. -/
  createFree : ∀ {g g' : GuestMem} {ix infos metas data t : Nat} {signers k n sp : UInt64} {o : Nat → UInt64}, Flat g → heap ≤ infos ∧ infos + 112 ≤ input → ToSystem g ix metas data 1 52 →
    Named g metas infos 0 t 1 → Says g .b4 data 13 → Says g .b8 (data + 4) n → Says g .b8 (data + 12) sp →
    (∀ j, j < 4 → Says g .b8 (data + (20 + 8 * j)) (o j)) → S sysInvoke [.ofNat ix, .ofNat infos, 1, signers, k] g = some (0, g') →
    (∃ y, wd g (t + aLamports) = some y ∧ wd g' (t + aLamports) = some y) ∧ Fresh g' t sp o ∧ Keeps [(infos, 112), (t + aOwner, 48 + sp.toNat)] g g'
  /-- `Assign`: of the account that signs the header is written, and what the caller has of it; its length is what it was. -/
  assign : ∀ {g g' : GuestMem} {ix infos metas data a : Nat} {signers k : UInt64}, Flat g → heap ≤ infos ∧ infos + 56 ≤ input → ToSystem g ix metas data 1 36 → Named g metas infos 0 a 1 →
    Says g .b4 data 1 → S sysInvoke [.ofNat ix, .ofNat infos, 1, signers, k] g = some (0, g') → wd g' (a + aLen) = wd g (a + aLen) ∧ Keeps [(infos, 56), (a + aOwner, 48)] g g'
  /-- A token program, by one of the four instructions: of the accounts that it is given to write it changes the lamports (of wrapped ones) and the data, and of none the owner or the length. -/
  token : ∀ {g g' : GuestMem} {ix infos metas data n : Nat} {signers k t : UInt64} {key : List UInt64} {a L : Nat → Nat} {w : Nat → Bool}, Flat g → heap ≤ infos ∧ infos + 56 * n ≤ input → key ∈ Crossing.tokenKeys →
    (∃ s, Says g .b8 ix (.ofNat s) ∧ ∀ j, j < 4 → Says g .b8 (s + 8 * j) (key.getD j 0)) → Says g .b8 (ix + 8) (.ofNat metas) → Says g .b8 (ix + 16) (.ofNat n) → Says g .b8 (ix + 24) (.ofNat data) →
    Says g .b1 data t → t ∈ tokenTags → (∀ i, i < n → Listed g metas infos i (a i) (w i) (L i)) → S sysInvoke [.ofNat ix, .ofNat infos, .ofNat n, signers, k] g = some (0, g') →
    Keeps ((infos, 56 * n) :: (List.range n).flatMap fun i => if w i then [(a i + aLamports, 8), (a i + aData, L i)] else []) g g'

/-! ## States -/

section
variable {ε : Env} {U : List Nat} {s : Sym} {g g' : GuestMem} {S : Runtime} {fs : List Stm}

theorem Runs.called {f : Nat} {b : Stm} {k : List Stm} (hb : fs[f]? = some b) (h : Runs S fs (.call f :: k) g g') : Runs S fs (b :: k) g g' := by
  obtain ⟨i, d, m, e, r⟩ := h
  cases i with
  | zero => cases e
  | succ i =>
    change (if d < 63 then match fs[f]? with | some b => b.eval S fs i (d + 1) g | none => Res.no else .no) = _ at e
    rw [hb] at e
    split at e
    · exact ⟨_, _, m, e, r⟩
    · cases e

theorem Runs.cons {b : Stm} {k : List Stm} (h : Runs S fs (b :: k) g g') : ∃ n d m, b.eval S fs (n + 1) d g = .ok m ∧ Runs S fs k m g' := by
  obtain ⟨n, d, m, e, r⟩ := h
  cases n with
  | zero => cases e
  | succ n => exact ⟨n, d, m, e, r⟩

/-- A handler's words, wherever it is: a state that begins at this memory. -/
theorem fresh (F : Flat g) (L : Lay ε.base ε.ext U) {ws : List (Nat × V)} (t : ∀ x ∈ ws, ∀ y, wd g (heap + x.1) = some y → y = x.2.val ⟨ε.base, ε.ext, fun _ => 0, g⟩) :
    Holds ⟨ε.base, ε.ext, fun _ => 0, g⟩ U ⟨ws.map fun x => .word .b8 0 x.1 x.2, [], 0⟩ g := by
  refine ⟨F, F, L, fun w r o v hr ho hl x hx => ?_, .refl F, fun f hf => by cases hf⟩
  have hl : Sym.look w r o (ws.map (fun x => .word .b8 0 x.1 x.2) ++ []) = some v := by rw [List.append_nil]; exact hl
  have old : v = .old w r o → x = v.val ⟨ε.base, ε.ext, fun _ => 0, g⟩ := fun e => by
    subst e; show x = (g.load w _).getD 0; rw [show g.load w _ = some x from hx]; rfl
  by_cases e : r = 0
  · subst e
    rcases look_words hl with ⟨y, hy, rfl, rfl, rfl⟩ | h
    · refine t y hy x ?_
      rw [← hx]; show _ = g.load .b8 (.ofNat (ε.base 0 + _)); rw [L.heap]; rfl
    · cases h; exact old rfl
  · have : ∀ (l : List (Nat × V)), Sym.look w r o (l.map (fun x => .word .b8 0 x.1 x.2) ++ []) = some (.old w r o) := fun l => by
      induction l with
      | nil => rfl
      | cons y l ih => simp only [List.map_cons, List.cons_append, Sym.look_word, Sym.look_gone, Sym.look_tail, e, ite_false]; exact ih
    rw [this] at hl; cases hl; exact old rfl

/-- What a word is, when that is known otherwise. -/
theorem Holds.know (H : Holds ε U s g) {r o : Nat} {v : V} (k : ∀ x, g.load .b8 (ε.at_ r o) = some x → x = v.val ε) : Holds ε U { s with cells := .word .b8 r o v :: s.cells } g := by
  refine ⟨H.flat, H.flat0, H.lay, fun w r' o' u hr ho hl x hx => ?_, H.frame.mono fun x hx => List.mem_cons_of_mem _ hx, H.facts⟩
  simp only [Sym.look_word, Sym.look_gone, Sym.look_tail] at hl
  split at hl
  · rename_i e
    split at hl
    · rename_i e'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      subst e
      cases hl; exact k x hx
    · split at hl
      · exact H.reads w r' o' u hr ho hl x hx
      · cases hl
  · exact H.reads w r' o' u hr ho hl x hx

/-- A load that the list answers, by its address. -/
theorem Holds.says (H : Holds ε U s g) {w : MemWidth} {r o a : Nat} {v : V} (hr : r ∈ U) (ho : o + size w ≤ room r) (hl : Sym.look w r o s.cells = some v) (ha : ε.base r + o = a) :
    Says g w a (v.val ε) := fun x hx => H.reads w r o v hr ho hl x (by rw [← hx, ← ha]; rfl)

/-- The state after something that wrote no more than `outs`, with the words at `notes` noted. -/
def Sym.over (s : Sym) (outs : List Span) (notes : List (Nat × Nat)) : Sym := notes.foldl (fun s x => s.give x.1 x.2) (s.lose outs)

theorem lose_scoped {l : List Span} (sc : s.scoped = true) : (s.lose l).scoped = true := by
  simp only [Sym.scoped, Sym.lose, List.all_append, Bool.and_eq_true] at sc ⊢
  refine ⟨⟨List.all_eq_true.mpr fun x hx => ?_, sc.1⟩, sc.2⟩
  obtain ⟨⟨q, p, n⟩, -, rfl⟩ := List.mem_map.1 hx
  cases n <;> rfl

theorem over_ok (H : Holds ε U s g) (sc : s.scoped = true) {outs : List Span} (fit : outs.all (·.fits U) = true) (K : Keeps (outs.map (·.range ε.base ε.ext)) g g') {notes : List (Nat × Nat)}
    (ok : ∀ x ∈ notes, x.1 ∈ U ∧ x.2 + 8 ≤ room x.1) : ∃ ε', ε.Grows ε' s.given ∧ Holds ε' U (s.over outs notes) g' ∧ (s.over outs notes).given = s.given + notes.length ∧
      ∀ j r o, notes[j]? = some (r, o) → ε'.gave (s.given + j) = (g'.load .b8 (ε.at_ r o)).getD 0 := by
  obtain ⟨ε', G, H', -, n, k⟩ := gives_ok notes (H.lose fit K) (lose_scoped sc) ok
  exact ⟨ε', G, H', n, k⟩

/-! ## The account that `createF` makes -/

/-- What `createF` does once the account is found to be no one's, and what it asks before. -/
def createTail : Stm := match createF with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ t)))))) => t
  | _ => .skip

theorem createF_eq : createF = .seq (must 24 (ne (at_ cPayer) (at_ cTarget))) (.seq (must 25 (eq (w8 (at_ cPayer) aLen) 0)) (.seq (signer 20 (at_ cPayer)) (.seq (.sys sysFindPda [lit slices, at_ cSeeds, pid, lit pdaAt, lit bumpAt]) (.seq (isPda 21 (at_ cTarget))
    (.seq (allZero 22 32 (at_ cTarget) aOwner) (.seq (must 23 (eq (w8 (at_ cTarget) aLen) 0)) createTail)))))) := rfl

/-- **What the rent sysvar says a byte costs is neither zero nor above 2^32 lamports.** It is a constant of the chain: 3,480 lamports a year with two years to pay for, or 6,960 with one (SIMD-0194). -/
def Priced (S : Runtime) : Prop := ∀ (g m : GuestMem) (x : UInt64), Flat g → S sysRent [.ofNat rentAt] g = some (0, m) → wd m rentAt = some x → x ≠ 0 ∧ x.toNat ≤ 2 ^ 32

/-- The account at `t` came to be: it was no one's and empty, its address is the one that the runtime found for the first `k` slices under the program whose address is at `i`, and now it is that
program's, `len` bytes and all zero. The account at `p` paid what it lacked, if anything. -/
structure Created (S : Runtime) (p t i k len : Nat) (g m : GuestMem) : Prop where
  address : ∃ u, S sysFindPda [.ofNat slices, .ofNat k, .ofNat i, .ofNat pdaAt, .ofNat bumpAt] g = some (0, u) ∧
    ∀ j, j < 4 → ∃ x, wd g (t + (aKey + 8 * j)) = some x ∧ wd u (pdaAt + 8 * j) = some x
  nobody : ∀ j, j < 4 → wd g (t + (aOwner + 8 * j)) = some 0
  empty : wd g (t + aLen) = some 0
  now : Fresh m t (.ofNat len) fun j => (wd g (i + 8 * j)).getD 0
  paid : (∃ n, Moved g m p t n) ∨ (wd m (p + aLamports) = wd g (p + aLamports) ∧ ∃ y, wd g (t + aLamports) = some y ∧ wd m (t + aLamports) = some y)
  /-- Who paid has no data. -/
  bare : wd g (p + aLen) = some 0
  /-- And it has lamports, for an account costs some. -/
  funds : Priced S → ∃ z, wd m (t + aLamports) = some z ∧ z ≠ 0

/-- `size` is the word at `cLen`: a constant, or whatever it is. -/
def cells0 (p t k : Nat) (size : V) : List (Nat × V) :=
  [(idAt - heap, .ptr rProg 0), (cPayer - heap, .ptr p 0), (cTarget - heap, .ptr t 0), (cSeeds - heap, .lit (.ofNat k)), (cLen - heap, size)]

def invocation : Stm := .sys sysInvoke [lit ixAt, lit infosAt, at_ createF.cMetas, lit signersAt, 1]

/-- The words of the invocation, by place, but for the lamports and the length of what is there already. -/
def createWords (p t : Nat) (size : V) (n : Nat) : List (MemWidth × Nat × V) :=
  let m (i a : Nat) : List (MemWidth × Nat × V) := [(.b8, metasAt + 16 * i, .ptr a aKey), (.b1, metasAt + 16 * i + 8, .low .b1 (.lit 1)), (.b1, metasAt + 16 * i + 9, .low .b1 (.lit 1)),
    (.b8, infosAt + 56 * i, .ptr a aKey), (.b8, infosAt + 56 * i + 8, .ptr a aLamports), (.b8, infosAt + 56 * i + 16, .old .b8 a aLen), (.b8, infosAt + 56 * i + 24, .ptr a aData),
    (.b8, infosAt + 56 * i + 32, .ptr a aOwner)]
  [(.b8, ixAt, .lit (.ofNat systemId)), (.b8, ixAt + 8, .lit (.ofNat metasAt)), (.b8, ixAt + 16, .lit (.ofNat n)), (.b8, ixAt + 24, .lit (.ofNat ixData)), (.b8, ixAt + 32, .lit 52),
    (.b4, ixData, .low .b4 (.lit 13)), (.b8, ixData + 12, size), (.b8, createF.cMetas, .lit (.ofNat n)), (.b8, idAt, .ptr rProg 0)] ++
  (List.range 4).map (fun j => (.b8, systemId + 8 * j, .lit 0)) ++ (List.range 4).map (fun j => (.b8, ixData + (20 + 8 * j), .old .b8 rProg (8 * j))) ++ m 0 t ++ m 1 p

/-- What an account of `size` bytes costs, where a byte costs `per`. -/
def costV (size per : V) : V := mk .mul (mk .add size (.lit 128)) per

/-- The invocation asks for what the account costs, less what it has; or for nothing, and it has that much. Who has one account in it, and so nobody to pay, asks for nothing. -/
def asksFor (t : Nat) (size : V) (n : Nat) (o : After) : Bool := o.log.any fun c => c.name = sysRent && c.args = [.lit (.ofNat rentAt)] && c.notes[0]? = some (0, rentAt - heap) &&
  [V.new c.given, V.bin .add (.new c.given) (.new c.given)].any fun per =>
    (Sym.look .b8 0 (ixData + 4 - heap) o.sym.cells = some (.bin .sub (costV size per) (.old .b8 t aLamports)) &&
      (n = 2 || ([⟨.ne, .bin .sub (costV size per) (.old .b8 t aLamports), .lit 0, false⟩] : List Fact) ∈ o.sym.facts)) ||
    (Sym.look .b8 0 (ixData + 4 - heap) o.sym.cells = some (.bin .sub (.old .b8 t aLamports) (.old .b8 t aLamports)) &&
      ([⟨.lt, .old .b8 t aLamports, costV size per, false⟩] : List Fact) ∈ o.sym.facts)

/-- A state in which the invocation is laid out, with `n` accounts, and nothing is written but what `createF` has for its own. -/
def laidOut (p t : Nat) (sz : V) (n : Nat) (o : After) : Bool :=
  o.rest = [invocation] && (createWords p t sz n).all (fun (w, a, v) => Sym.look w 0 (a - heap) o.sym.cells = some v && decide (heap ≤ a ∧ a + size w ≤ heap + 32768)) &&
  (Sym.look .b8 0 (ixData + 4 - heap) o.sym.cells).isSome && asksFor t sz n o &&
  o.sym.cells.all fun c => match c with
    | .word w r o _ => r == 0 && ((o == idAt - heap && w = .b8) || (decide (304 ≤ o) && decide (o + size w ≤ 1152)) || (decide (1784 ≤ o) && decide (o + size w ≤ 1832)))
    | .gone r o n => r == 0 && decide (304 ≤ o) && decide (o + n ≤ 1152)
    | .tail .. => false

/-- `createF` was run on symbols for these accounts, this many seeds and this size. -/
def createRuns (p t k : Nat) (size : V) : Bool :=
  match through [0, rProg, p, t] statements [] 400 20 ⟨⟨(cells0 p t k size).map fun x => .word .b8 0 x.1 x.2, [], 0⟩, [], [createTail]⟩ with
  | some l => l.all fun o => laidOut p t size 2 o || laidOut p t size 1 o
  | none => false

/-- Where `createF` writes. -/
def createOuts (p t len : Nat) : List Span := [⟨0, idAt - heap, some 8⟩, ⟨0, 304, some 848⟩, ⟨0, 1784, some 48⟩, ⟨p, aLamports, some 8⟩, ⟨t, aOwner, some (48 + len)⟩]

theorem zeros_held {n d r : Nat} {a : E} {oa : Nat} {m m' : GuestMem} (h : (allZero r 32 a oa).eval S fs (n + 1) d m = .ok m') :
    m' = m ∧ ∀ i, i < 4 → (w8 a (oa + 8 * i)).val m = some 0 := by
  obtain ⟨m1, h1, h⟩ := all_ok (show (Stm.all [must r (eq (w8 a (oa + 0)) 0), must r (eq (w8 a (oa + 8)) 0), must r (eq (w8 a (oa + 16)) 0), must r (eq (w8 a (oa + 24)) 0)]).eval S fs (n + 1) d m = .ok m' from h)
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  obtain ⟨t1, rfl⟩ := must_ok h1; obtain ⟨t2, rfl⟩ := must_ok h2; obtain ⟨t3, rfl⟩ := must_ok h3; obtain ⟨t4, rfl⟩ := must_ok h4
  refine ⟨rfl, fun i hi => ?_⟩
  have z : ∀ {e : E}, (eq e 0).val m' = some true → e.val m' = some 0 := fun h => by
    obtain ⟨x, h1, h2⟩ := eq_held h; cases h2; exact h1
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact z t1
  · exact z t2
  · exact z t3
  · exact z t4

/-- A word of the heap that was read shows that the rent can be. -/
theorem rent_there {m : GuestMem} {y : UInt64} (F : Flat g) (h : wd g cPayer = some y) (F' : Flat m) (rd : (memOf m).rd = (memOf g).rd) : ∃ x, wd m rentAt = some x := by
  have cP : cPayer = 12884903672 := rfl
  have cR : rentAt = 12884902976 := rfl
  have := F.roSize; have := F.stackSize; have := F.inputSize
  have r := (load_some F h).1 7 (by decide)
  rw [ofNat_add] at r
  refine ⟨_, load_word F' fun k hk => ?_⟩
  simp only [size] at hk
  rw [rd, ofNat_add]
  simp only [memOf, inStack, inInput, inHeap, inRo] at r ⊢
  rw [lit_toNat (by omega)] at r ⊢
  omega

/-- **What is asked for is what the account lacks**, and an account costs something. -/
theorem asksFor_ok (T : Tidy' S) (P : Priced S) {o : After} {u : GuestMem} (H : Holds ε U o.sym u) (log : ∀ c ∈ o.log, c.holds S ε U) (read : ∀ m, Flat m → (memOf m).rd = (memOf ε.g0).rd → ∃ x, wd m rentAt = some x)
    {t len n : Nat} {lv need : V} (hlv : lv.val ε = .ofNat len) (small : len ≤ growth) (h : asksFor t lv n o = true) (hn : Sym.look .b8 0 (ixData + 4 - heap) o.sym.cells = some need) :
    ∃ cost : UInt64, cost ≠ 0 ∧ ((need.val ε = cost - (V.old .b8 t aLamports).val ε ∧ (n = 2 ∨ cost - (V.old .b8 t aLamports).val ε = 0)) ∨
      (need.val ε = 0 ∧ cost.toNat ≤ ((V.old .b8 t aLamports).val ε).toNat)) := by
  have gr : growth = 10240 := rfl
  simp only [asksFor, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc, ⟨⟨c1, c2⟩, c3⟩, per, hp, k⟩ := h
  obtain ⟨gc, mc, Hc, call, gave⟩ := log c hc
  rw [c1, c2] at call
  have call : S sysRent [.ofNat rentAt] gc = some (0, mc) := call
  have Kc := T.tidy sysRent _ [(0, 24)] gc 0 mc Hc.flat rfl call
  obtain ⟨x, hx⟩ := read mc Kc.flat (Kc.rd.trans Hc.frame.rd)
  obtain ⟨x0, xs⟩ := P gc mc x Hc.flat call hx
  have gv : ε.gave c.given = x := by
    have := gave 0 0 (rentAt - heap) c3
    rw [Nat.add_zero, show ε.at_ 0 (rentAt - heap) = .ofNat rentAt from congrArg UInt64.ofNat (by rw [H.lay.heap]; decide), show mc.load .b8 _ = _ from hx] at this
    exact this
  obtain ⟨p, ep, p0, ps⟩ : ∃ p, per.val ε = p ∧ p.toNat ≠ 0 ∧ p.toNat ≤ 2 ^ 33 := by
    have nz : x.toNat ≠ 0 := fun e => x0 (UInt64.toNat_inj.mp e)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨x, gv, nz, by omega⟩
    · refine ⟨x + x, by show ε.gave _ + ε.gave _ = _; rw [gv], ?_, ?_⟩ <;> rw [UInt64.toNat_add] <;> omega
  have cv : (costV lv per).val ε = (.ofNat len + 128) * p := by unfold costV; rw [mk_val, mk_val, hlv, ep]; rfl
  refine ⟨(.ofNat len + 128) * p, fun e => ?_, ?_⟩
  · have e := congrArg UInt64.toNat e
    have m : (len + 128) * p.toNat ≤ 10368 * 2 ^ 33 := Nat.mul_le_mul (by omega) ps
    have z : 0 < (len + 128) * p.toNat := Nat.mul_pos (by omega) (by omega)
    rw [UInt64.toNat_mul, UInt64.toNat_add, lit_toNat (by omega), show (128 : UInt64).toNat = 128 from rfl, Nat.mod_eq_of_lt (a := len + 128) (by omega), Nat.mod_eq_of_lt (by omega), show (0 : UInt64).toNat = 0 from rfl] at e
    omega
  · simp only [hn, Option.some.injEq] at k
    rcases k with ⟨rfl, k⟩ | ⟨rfl, k⟩
    · refine .inl ⟨by rw [← cv]; rfl, k.imp id fun k => ?_⟩
      have f := H.fact k
      simp only [Fact.holds, evalJcc64, bne_eq_false_iff_eq] at f
      rw [← cv]; exact f
    · refine .inr ⟨UInt64.sub_self _, ?_⟩
      have f := H.fact k
      simp only [Fact.holds, evalJcc64, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, cv] at f
      omega

/-- **`createF` makes the account**, when it goes through. -/
theorem create_ok (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) {base ext : Nat → Nat} (L : Lay base ext U) {p t k len n d : Nat} (hp : p ∈ U) (ht : t ∈ U) (h0 : 0 ∈ U) (hi : rProg ∈ U)
    (p1 : 1 ≤ p ∧ p ≤ 32) (t1 : 1 ≤ t ∧ t ≤ 32) (ne : p ≠ t) (lowp : input ≤ base p) (lowt : input ≤ base t) (small : len ≤ growth)
    (w1 : Says g .b8 idAt (.ofNat (base rProg))) (w2 : Says g .b8 cPayer (.ofNat (base p))) (w3 : Says g .b8 cTarget (.ofNat (base t))) (w4 : Says g .b8 cSeeds (.ofNat k))
    (w5 : Says g .b8 cLen (.ofNat len)) (long : aData + ((wd g (base p + aLen)).getD 0).toNat ≤ ext p) {lv : V} (hlv : lv = .lit (.ofNat len) ∨ (lv = .old .b8 0 (cLen - heap) ∧ .ofNat len = (wd g cLen).getD 0)) (ran : createRuns p t k lv = true)
    (r : createF.eval S statements (n + 1) d g = .ok g') :
    Created S (base p) (base t) (base rProg) k len g g' ∧ Keeps ((createOuts p t len).map (·.range base ext)) g g' ∧ Says g' .b8 idAt (.ofNat (base rProg)) := by
  have cI : idAt = 12884901912 := rfl
  have cP : cPayer = 12884903672 := rfl
  have cT : cTarget = 12884903680 := rfl
  have cS : cSeeds = 12884903688 := rfl
  have cL : cLen = 12884903696 := rfl
  have cA : pdaAt = 12884902904 := rfl
  have cB : bumpAt = 12884902896 := rfl
  have cH : heap = 12884901888 := rfl
  have b0 : base 0 = 12884901888 := L.heap
  have rp : room p = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have rt : room t = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have rr : room rProg = 65536 := rfl
  have r0 : room 0 = 32768 := rfl
  have sp := L.small p hp; have st := L.small t ht; have si := L.small rProg hi; have wp := L.wide p hp; have wt := L.wide t ht; have wi := L.wide rProg hi; have w00 := L.wide 0 h0; have s0 := L.small 0 h0
  have ai := L.apart 0 h0 rProg hi (by decide) (by decide)
  have ci : input = 17179869184 := rfl
  have a1 : aKey = 8 := rfl
  have a2 : aOwner = 40 := rfl
  have a3 : aLamports = 72 := rfl
  have a4 : aLen = 80 := rfl
  have a5 : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  -- Before the account is made.
  rw [createF_eq] at r
  obtain ⟨ma, ea, r⟩ := Res.bind_ok r
  obtain ⟨-, z⟩ := must_ok ea
  replace z := z.symm; subst z
  obtain ⟨mb, eb, r⟩ := Res.bind_ok r
  obtain ⟨qb, z⟩ := must_ok eb
  replace z := z.symm; subst z
  obtain ⟨bare, y0, payer⟩ : wd g (base p + aLen) = some 0 ∧ ∃ y, wd g cPayer = some y := by
    obtain ⟨x, h1, h2⟩ := eq_held qb
    cases h2
    simp only [w8, E.val, at_val, Option.bind_eq_some_iff] at h1
    obtain ⟨y, hy, h1⟩ := h1
    refine ⟨?_, y, hy⟩
    rw [w2 _ hy, ofNat_off _ (by decide)] at h1; exact h1
  obtain ⟨m0, e0, r⟩ := Res.bind_ok r
  obtain ⟨m1, e1, r⟩ := Res.bind_ok r
  obtain ⟨m2, e2, r⟩ := Res.bind_ok r
  obtain ⟨m3, e3, r⟩ := Res.bind_ok r
  obtain ⟨m1, e4, r⟩ := Res.bind_ok r
  obtain ⟨q0, z⟩ := must_ok e0
  replace z := z.symm; subst z
  obtain ⟨vs, m1', hv, hs1, r1⟩ := Runs.sys (Runs.one (n := n + 1) (d := d) e1)
  cases r1
  have K1 := T.tidy _ _ _ _ _ _ F (show outArgs sysFindPda = some [(3, 32), (4, 1)] from rfl) hs1
  obtain ⟨z, key⟩ := same_words e2
  replace z := z.symm; subst z
  obtain ⟨z, own⟩ := zeros_held e3
  replace z := z.symm; subst z
  obtain ⟨q4, z⟩ := must_ok e4
  replace z := z.symm; subst z
  -- The words as they are found.
  have word : ∀ {q : Nat} {v x : UInt64}, Says g .b8 q v → (at_ q).val g = some x → x = v := fun h e => h _ (by rw [at_val] at e; exact e)
  have hvs : vs = [.ofNat slices, .ofNat k, .ofNat (base rProg), .ofNat pdaAt, .ofNat bumpAt] := by
    simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨_, a, _, ⟨_, b, _, ⟨_, c, _, ⟨_, d, _, ⟨_, e, _, z, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
    cases a; cases d; cases e; cases z
    rw [word w4 b, word w1 c]
  subst hvs
  have K1 : Keeps [(pdaAt, 32), (bumpAt, 1)] g m1 := K1
  have same8 : ∀ {q : Nat}, q < 2 ^ 64 → Off [(pdaAt, 32), (bumpAt, 1)] q 8 → wd m1 q = wd g q := fun h o => K1.wd F h o
  have offs : ∀ {q : Nat}, (q + 8 ≤ 12884902896 ∨ 12884902936 ≤ q) → Off [(pdaAt, 32), (bumpAt, 1)] q 8 := fun h x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only <;> omega
  have carry : ∀ {q : Nat} {v : UInt64}, Says g .b8 q v → q < 2 ^ 64 → (q + 8 ≤ 12884902896 ∨ 12884902936 ≤ q) → Says m1 .b8 q v := fun h l o x hx => h x (by rw [← hx]; exact (same8 l (offs o)).symm)
  have v1 := carry w1 (by omega) (by omega); have v2 := carry w2 (by omega) (by omega); have v3 := carry w3 (by omega) (by omega)
  have v4 := carry w4 (by omega) (by omega); have v5 := carry w5 (by omega) (by omega)
  have target : ∀ {o : Nat} {x : UInt64}, o < 32768 → (w8 (at_ cTarget) o).val m1 = some x → o + 8 ≤ 10328 → wd m1 (base t + o) = some x ∧ wd g (base t + o) = some x := fun {o x} ho h h' => by
    have : wd m1 (base t + o) = some x := by
      simp only [w8, E.val, at_val, Option.bind_eq_some_iff] at h
      obtain ⟨y, hy, h⟩ := h
      rw [v3 _ hy, ofNat_off _ ho] at h; exact h
    exact ⟨this, by rw [← same8 (by omega) (offs (by omega))]; exact this⟩
  have empty : wd m1 (base t + aLen) = some 0 ∧ wd g (base t + aLen) = some 0 := by
    obtain ⟨x, h1, h2⟩ := eq_held q4
    cases h2; exact target (by decide) h1 (by decide)
  have lval : ∀ {ε : Env}, ε.base 0 = base 0 → ε.g0 = m1 → lv.val ε = .ofNat len := fun {ε} hb hg => by
    rcases hlv with rfl | ⟨rfl, h⟩
    · rfl
    · show (ε.g0.load .b8 (.ofNat (ε.base 0 + (cLen - heap)))).getD 0 = _
      rw [hg, hb, b0, show 12884901888 + (cLen - heap) = cLen by rw [cL, cH]]
      rw [show m1.load .b8 (.ofNat cLen) = wd g cLen from same8 (by omega) (offs (by omega)), h]
  -- The rest, on symbols.
  have L' : Lay base ext [0, rProg, p, t] := by
    have sub : ∀ r ∈ [0, rProg, p, t], r ∈ U := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    exact ⟨L.heap, fun r hr => L.wide r (sub r hr), fun r hr => L.small r (sub r hr), fun r hr q hq => L.apart r (sub r hr) q (sub q hq)⟩
  have H := fresh (ε := ⟨base, ext, fun _ => 0, m1⟩) (ws := cells0 p t k lv) K1.flat L' (by
    intro x hx y hy
    simp only [cells0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact v1 y hy
    · exact v2 y hy
    · exact v3 y hy
    · exact v4 y hy
    · rw [lval rfl rfl]; exact v5 y hy)
  have Lg : Env.Long ⟨base, ext, fun _ => 0, m1⟩ [0, rProg, p, t] := by
    intro r hr h1 h2
    show aData + ((wd m1 (base r + aLen)).getD 0).toNat ≤ ext r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · omega
    · exact absurd h2 (by decide)
    · rw [same8 (by omega) (offs (by omega))]; exact long
    · rw [empty.1]; show aData + 0 ≤ _; omega
  unfold createRuns at ran
  split at ran
  · rename_i l hl
    obtain ⟨o, ho, ε, u, eb, ex, eg, Hu, lg, ru⟩ := through_sound T 20 hl H Lg (fun _ h => by cases h) (Runs.one (n := n + 1) (d := d) r)
    have eb : ε.base = base := eb
    have ex : ε.ext = ext := ex
    have eg : ε.g0 = m1 := eg
    have fin : ∀ n, (n = 2 ∨ n = 1) → laidOut p t lv n o = true → Created S (base p) (base t) (base rProg) k len g g' ∧ Keeps ((createOuts p t len).map (·.range base ext)) g g' ∧
        Says g' .b8 idAt (.ofNat (base rProg)) := by
      intro n hn lo
      simp only [laidOut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at lo
      obtain ⟨⟨⟨⟨rest, words⟩, lam⟩, asks⟩, cells⟩ := lo
      rw [rest] at ru
      obtain ⟨vs, m, hv, hs, ru⟩ := Runs.sys ru
      cases ru
      -- What the memory says where the invocation is.
      have say : ∀ {w : MemWidth} {a : Nat} {v : V}, (w, a, v) ∈ createWords p t lv n → Says u w a (v.val ε) := fun {w a v} hm => by
        obtain ⟨h1, h2, h3⟩ := words _ hm
        dsimp only at h1 h2 h3
        exact Hu.says (r := 0) (o := a - heap) List.mem_cons_self (by rw [r0]; omega) h1 (by rw [eb, b0]; omega)
      have ptr : ∀ {a r o : Nat}, (.b8, a, V.ptr r o) ∈ createWords p t lv n → Says u .b8 a (.ofNat (base r + o)) := fun h => by
        have := say h; rw [show (V.ptr _ _).val ε = .ofNat (ε.base _ + _) from rfl, eb] at this; exact this
      have one1 : lowOf .b1 1 = 1 := by decide +kernel
      have th : lowOf .b4 13 = 13 := by decide +kernel
      obtain ⟨need, hneed⟩ := Option.isSome_iff_exists.1 lam
      have sn : Says u .b8 (ixData + 4) (need.val ε) := Hu.says (r := 0) List.mem_cons_self (by decide) hneed (by rw [eb, b0]; rfl)
      have hvs : vs = [.ofNat ixAt, .ofNat infosAt, .ofNat n, .ofNat signersAt, 1] := by
        simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
        obtain ⟨_, a, _, ⟨_, b, _, ⟨_, c, _, ⟨_, d, _, ⟨_, e, _, z, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
        cases a; cases b; cases d; cases e; cases z
        rw [at_val] at c
        rw [say (w := .b8) (a := createF.cMetas) (v := .lit (.ofNat n)) (List.mem_of_getElem? (i := 7) rfl) _ c]; rfl
      subst hvs
      have ins : ToSystem u ixAt metasAt ixData (.ofNat n) 52 := by
        refine ⟨⟨systemId, say (v := .lit _) (List.mem_of_getElem? (i := 0) rfl), fun j hj => say (v := .lit 0) ?_⟩, say (v := .lit _) (List.mem_of_getElem? (i := 1) rfl),
          say (v := .lit _) (List.mem_of_getElem? (i := 2) rfl), say (v := .lit _) (List.mem_of_getElem? (i := 3) rfl), say (v := .lit 52) (List.mem_of_getElem? (i := 4) rfl)⟩
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
      have nam : ∀ i a, (i = 0 ∧ a = t) ∨ (i = 1 ∧ a = p) → Named u metasAt infosAt i (base a) 1 := by
        intro i a hia
        have ia : input ≤ base a ∧ base a < 2 ^ 42 := by rcases hia with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        have au : a ∈ [0, rProg, p, t] ∧ room a = 10328 := by rcases hia with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [rp, rt]
        have go : ∀ {x : MemWidth × Nat × V}, x ∈ ([(.b8, metasAt + 16 * i, .ptr a aKey), (.b1, metasAt + 16 * i + 8, .low .b1 (.lit 1)), (.b1, metasAt + 16 * i + 9, .low .b1 (.lit 1)),
            (.b8, infosAt + 56 * i, .ptr a aKey), (.b8, infosAt + 56 * i + 8, .ptr a aLamports), (.b8, infosAt + 56 * i + 16, .old .b8 a aLen), (.b8, infosAt + 56 * i + 24, .ptr a aData),
            (.b8, infosAt + 56 * i + 32, .ptr a aOwner)] : List (MemWidth × Nat × V)) → x ∈ createWords p t lv n := fun hx => by
          rcases hia with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact List.mem_append_left _ (List.mem_append_right _ hx)
          · exact List.mem_append_right _ hx
        have flag : ∀ {q : Nat}, (.b1, q, V.low .b1 (.lit 1)) ∈ createWords p t lv n → Says u .b1 q 1 := fun h => by
          have := say h; rwa [show (V.low .b1 (.lit 1)).val ε = lowOf .b1 1 from rfl, one1] at this
        refine ⟨ia, ptr (go (List.mem_of_getElem? (i := 0) rfl)), flag (go (List.mem_of_getElem? (i := 1) rfl)), flag (go (List.mem_of_getElem? (i := 2) rfl)), ⟨ptr (go (List.mem_of_getElem? (i := 3) rfl)), ptr (go (List.mem_of_getElem? (i := 4) rfl)), ptr (go (List.mem_of_getElem? (i := 6) rfl)), ptr (go (List.mem_of_getElem? (i := 7) rfl))⟩,
          ⟨_, say (go (List.mem_of_getElem? (i := 5) rfl)), ?_⟩⟩
        refine Hu.says (r := a) (o := aLen) au.1 (by rw [au.2]; decide) ?_ (by rw [eb])
        -- Nothing of an account is written.
        have : ∀ (l : List Cell), (∀ c ∈ l, ∀ w r o v, c = .word w r o v → r = 0) → (∀ c ∈ l, ∀ r o n, c = .gone r o n → r = 0) → (∀ c ∈ l, ∀ r o, c ≠ .tail r o) →
            Sym.look .b8 a aLen l = some (.old .b8 a aLen) := by
          intro l h1 h2 h3
          have a0 : a ≠ 0 := by rcases hia with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
          induction l with
          | nil => rfl
          | cons c l ih =>
            have ih := ih (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) (fun c hc => h3 c (List.mem_cons_of_mem _ hc))
            cases c with
            | word w r o v => have := h1 _ List.mem_cons_self _ _ _ _ rfl; subst this; simp only [Sym.look_word, Sym.look_gone, Sym.look_tail, a0, ite_false]; exact ih
            | gone r o n => have := h2 _ List.mem_cons_self _ _ _ rfl; subst this; simp only [Sym.look_word, Sym.look_gone, Sym.look_tail, a0, decide_false, Bool.false_and]; exact ih
            | tail r o => exact absurd rfl (h3 _ List.mem_cons_self r o)
        refine this _ (fun c hc w r o v e => ?_) (fun c hc r o n e => ?_) (fun c hc r o e => ?_)
        · have := cells c hc; subst e; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
        · have := cells c hc; subst e; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1
        · have := cells c hc; subst e; cases this
      have s13 : Says u .b4 ixData 13 := by
        have := say (w := .b4) (a := ixData) (v := .low .b4 (.lit 13)) (List.mem_of_getElem? (i := 5) rfl); rwa [show (V.low .b4 (.lit 13)).val ε = lowOf .b4 13 from rfl, th] at this
      have ssp : Says u .b8 (ixData + 12) (.ofNat len) := by
        have := say (v := lv) (List.mem_of_getElem? (i := 6) rfl)
        rwa [lval (by rw [eb]) eg] at this
      have sow : ∀ j, j < 4 → Says u .b8 (ixData + (20 + 8 * j)) ((wd g (base rProg + 8 * j)).getD 0) := fun j hj => by
        have := say (w := .b8) (a := ixData + (20 + 8 * j)) (v := .old .b8 rProg (8 * j)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
        rw [show (V.old .b8 rProg (8 * j)).val ε = (wd ε.g0 (ε.base rProg + 8 * j)).getD 0 from rfl, eg, eb, same8 (by omega) (offs (by omega))] at this; exact this
      -- What the run wrote before.
      have K2 : Keeps [(idAt, 8), (heap + 304, 848), (heap + 1784, 48)] m1 u := by
        have := Hu.frame; rw [eg, eb, ex] at this
        refine this.widen fun w hw => ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
        have q := cells c hc
        cases c with
        | word w r o v =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at q
          obtain ⟨rfl, (⟨rfl, rfl⟩ | q) | q⟩ := q
          · exact ⟨(idAt, 8), by simp, by simp only [Cell.range, size, b0]; omega⟩
          · exact ⟨(heap + 304, 848), by simp, by simp only [Cell.range, b0]; omega⟩
          · exact ⟨(heap + 1784, 48), by simp, by simp only [Cell.range, b0]; omega⟩
        | gone r o n =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q
          obtain ⟨⟨rfl, q⟩, q'⟩ := q
          exact ⟨(heap + 304, 848), by simp, by simp only [Cell.range, b0]; omega⟩
        | tail => cases q
      have ln : (UInt64.ofNat len).toNat = len := lit_toNat (by omega)
      have cinf : infosAt = 12884902504 := rfl
      -- A word of the accounts is as it was before the invocation.
      have bef : ∀ {q : Nat}, input ≤ q → q < 2 ^ 63 → wd u q = wd g q := fun {q} h1 h2 => by
        rw [K2.wd K1.flat (by omega) fun x hx => ?_, same8 (by omega) (offs (by omega))]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp only <;> omega
      have wide : ∀ {W : List (Nat × Nat)}, Keeps W u g' → (∀ w ∈ W, w = (infosAt, 112) ∨ w = (base t + aOwner, 48 + (UInt64.ofNat len).toNat) ∨ w = (base p + aLamports, 8)) →
          Keeps ((createOuts p t len).map (·.range base ext)) g g' ∧ Says g' .b8 idAt (.ofNat (base rProg)) := fun {W} K hW => by
        refine ⟨(K1.widen fun w hw => ?_).trans ((K2.widen fun w hw => ?_).trans (K.widen fun w hw => ?_)), fun x hx => ?_⟩
        · refine ⟨(base 0 + 304, 848), by simp [createOuts, Span.range, Span.cell, Cell.range], ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> simp only <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨(base 0 + (idAt - heap), 8), by simp [createOuts, Span.range, Span.cell, Cell.range], by simp only; omega⟩
          · exact ⟨(base 0 + 304, 848), by simp [createOuts, Span.range, Span.cell, Cell.range], by simp only; omega⟩
          · exact ⟨(base 0 + 1784, 48), by simp [createOuts, Span.range, Span.cell, Cell.range], by simp only; omega⟩
        · rcases hW w hw with rfl | rfl | rfl
          · exact ⟨(base 0 + 304, 848), by simp [createOuts, Span.range, Span.cell, Cell.range], by simp only; omega⟩
          · exact ⟨(base t + aOwner, 48 + len), by simp [createOuts, Span.range, Span.cell, Cell.range], by simp only; omega⟩
          · exact ⟨(base p + aLamports, 8), by simp [createOuts, Span.range, Span.cell, Cell.range], by simp only; omega⟩
        · have back : wd g' idAt = wd u idAt := K.wd Hu.flat (by omega) fun w hw => by
            rcases hW w hw with rfl | rfl | rfl <;> simp only <;> omega
          have lk : Sym.look .b8 0 (idAt - heap) o.sym.cells = some (.ptr rProg 0) := (words (.b8, idAt, .ptr rProg 0) (List.mem_of_getElem? (i := 8) rfl)).1
          have := Hu.says (r := 0) (o := idAt - heap) (a := idAt) List.mem_cons_self (by decide) lk (by rw [eb, b0]; rfl) x (back.symm.trans hx)
          rw [this, show (V.ptr rProg 0).val ε = .ofNat (ε.base rProg + 0) from rfl, eb]; rfl
      have addr : ∃ u, S sysFindPda [.ofNat slices, .ofNat k, .ofNat (base rProg), .ofNat pdaAt, .ofNat bumpAt] g = some (0, u) ∧
          ∀ j, j < 4 → ∃ x, wd g (base t + (aKey + 8 * j)) = some x ∧ wd u (pdaAt + 8 * j) = some x := by
        refine ⟨m1, hs1, fun j hj => ?_⟩
        obtain ⟨x, h1, h2⟩ := key j hj
        refine ⟨x, (target (by omega) h1 (by omega)).2, ?_⟩
        have : (w8 (lit pdaAt) (0 + 8 * j)).val m1 = m1.load .b8 (.ofNat pdaAt + off (.ofNat (0 + 8 * j))) := rfl
        rw [this, ofNat_off _ (by omega), Nat.zero_add] at h2; exact h2
      have nob : ∀ j, j < 4 → wd g (base t + (aOwner + 8 * j)) = some 0 := fun j hj => (target (by omega) (own j hj) (by omega)).2
      -- What it costs, and what it has.
      have costs := fun P : Priced S => asksFor_ok T P Hu lg (fun m F' rd => rent_there F payer F' (by rw [rd, eg]; exact K1.rd)) (lval (by rw [eb]) eg) small asks hneed
      have has : ∀ {y : UInt64}, wd u (base t + aLamports) = some y → (V.old .b8 t aLamports).val ε = y := fun {y} h => by
        have h : wd m1 (base t + aLamports) = some y := by rw [same8 (by omega) (offs (by omega)), ← bef (by omega) (by omega)]; exact h
        show (wd ε.g0 (ε.base t + aLamports)).getD 0 = y
        rw [eg, eb, h]; rfl
      have enough : ∀ {a b : UInt64}, a ≠ 0 → a.toNat ≤ b.toNat → b ≠ 0 := fun ha le e => ha (UInt64.toNat_inj.mp (by rw [e] at le; have : (0 : UInt64).toNat = 0 := rfl; omega))
      rcases hn with rfl | rfl
      · obtain ⟨mv, fr, K⟩ := Y.create Hu.flat (by omega) ins (nam 0 t (.inl ⟨rfl, rfl⟩)) (nam 1 p (.inr ⟨rfl, rfl⟩)) (L.headers_apart hp ht p1 t1 ne) s13 sn ssp sow hs
        obtain ⟨x, y, h1, h2, h3⟩ := mv
        refine ⟨⟨addr, nob, empty.2, fr, .inl ⟨_, x, y, by rw [← bef (by omega) (by omega)]; exact h1, by rw [← bef (by omega) (by omega)]; exact h2, h3⟩, bare, fun P => ?_⟩, wide K (by simp)⟩
        obtain ⟨cost, c0, k⟩ := costs P
        rw [has h2] at k
        refine ⟨_, h3.2.2.2, ?_⟩
        rcases k with ⟨k, -⟩ | ⟨k, le⟩
        · rw [k, UInt64.add_comm, UInt64.sub_add_cancel]; exact c0
        · rw [k, UInt64.add_zero]; exact enough c0 le
      · obtain ⟨⟨y, h1, h2⟩, fr, K⟩ := Y.createFree Hu.flat (by omega) ins (nam 0 t (.inl ⟨rfl, rfl⟩)) s13 sn ssp sow hs
        refine ⟨⟨addr, nob, empty.2, fr, .inr ⟨?_, y, by rw [← bef (by omega) (by omega)]; exact h1, h2⟩, bare, fun P => ⟨y, h2, ?_⟩⟩, wide K (by simp)⟩
        · have apt := L.apart p hp t ht ne p1.2
          rw [K.wd Hu.flat (by omega) fun w hw => ?_, bef (by omega) (by omega)]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> simp only <;> omega
        · obtain ⟨cost, c0, k⟩ := costs P
          rw [has h1] at k
          rcases k with ⟨-, k⟩ | ⟨-, le⟩
          · have k := k.resolve_left (by decide)
            have e := UInt64.sub_add_cancel cost y
            rw [k, UInt64.zero_add] at e
            rw [e]; exact c0
          · exact enough c0 le
    have := List.all_eq_true.mp ran o ho
    rcases (Bool.or_eq_true_iff.1 this) with h | h
    · exact fin 2 (.inl rfl) h
    · exact fin 1 (.inr rfl) h
  · cases ran

/-! ## Lamports from one account to another -/

/-- The words of a transfer of `v` lamports from the account in place `p`, which signs, to that in place `t`. -/
def transferWords (p t : Nat) (v : V) : List (MemWidth × Nat × V) :=
  let m (i a : Nat) (signs : UInt64) : List (MemWidth × Nat × V) := [(.b8, metasAt + 16 * i, .ptr a aKey), (.b1, metasAt + 16 * i + 8, .low .b1 (.lit 1)), (.b1, metasAt + 16 * i + 9, .low .b1 (.lit signs)),
    (.b8, infosAt + 56 * i, .ptr a aKey), (.b8, infosAt + 56 * i + 8, .ptr a aLamports), (.b8, infosAt + 56 * i + 16, .old .b8 a aLen), (.b8, infosAt + 56 * i + 24, .ptr a aData),
    (.b8, infosAt + 56 * i + 32, .ptr a aOwner)]
  [(.b8, ixAt, .lit (.ofNat systemId)), (.b8, ixAt + 8, .lit (.ofNat metasAt)), (.b8, ixAt + 16, .lit 2), (.b8, ixAt + 24, .lit (.ofNat ixData)), (.b8, ixAt + 32, .lit 12),
    (.b4, ixData, .low .b4 (.lit 2)), (.b8, ixData + 4, v)] ++
  (List.range 4).map (fun j => (.b8, systemId + 8 * j, .lit 0)) ++ m 0 p 1 ++ m 1 t 0

def transferCall : Stm := .sys sysInvoke [lit ixAt, lit infosAt, lit 2, lit signersAt, 0]

/-- A state in which a transfer is all that is left, and laid out. -/
def transfers (p t : Nat) (v : V) (o : After) : Bool :=
  o.rest = [transferCall] && (transferWords p t v).all (fun (w, a, v) => Sym.look w 0 (a - heap) o.sym.cells = some v && decide (heap ≤ a ∧ a + size w ≤ heap + 32768)) &&
  Sym.look .b8 p aLen o.sym.cells = some (.old .b8 p aLen) && Sym.look .b8 t aLen o.sym.cells = some (.old .b8 t aLen)

/-- **The transfer that is left moves the lamports, and nothing else of an account.** -/
theorem transfer_ok (Y : SystemDoes S) {o : After} (H : Holds ε U o.sym g) (r : Runs S fs o.rest g g') {p t : Nat} {v : V} (says : transfers p t v o = true) (h0 : 0 ∈ U) (hp : p ∈ U) (ht : t ∈ U)
    (p1 : 1 ≤ p ∧ p ≤ 32) (t1 : 1 ≤ t ∧ t ≤ 32) (ne : p ≠ t) (lowp : input ≤ ε.base p) (lowt : input ≤ ε.base t) :
    Moved g g' (ε.base p) (ε.base t) (v.val ε) ∧ Keeps [(infosAt, 112), (ε.base p + aLamports, 8), (ε.base t + aLamports, 8)] g g' := by
  have b0 : ε.base 0 = 12884901888 := H.lay.heap
  have cH : heap = 12884901888 := rfl
  have ci : input = 17179869184 := rfl
  have cinf : infosAt = 12884902504 := rfl
  have r0 : room 0 = 32768 := rfl
  have rm : ∀ {a}, 1 ≤ a ∧ a ≤ 32 → room a = 10328 := fun h => by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have sp := H.lay.small p hp; have st := H.lay.small t ht; have wp := H.lay.wide p hp; have wt := H.lay.wide t ht
  rw [rm p1] at wp; rw [rm t1] at wt
  have a5 : aData = 88 := rfl
  simp only [transfers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at says
  obtain ⟨⟨⟨rest, words⟩, lp⟩, lt⟩ := says
  rw [rest] at r
  obtain ⟨vs, m, hv, hs, r⟩ := Runs.sys r
  cases r
  cases hv
  have say : ∀ {w : MemWidth} {a : Nat} {u : V}, (w, a, u) ∈ transferWords p t v → Says g w a (u.val ε) := fun {w a u} hm => by
    obtain ⟨h1, h2, h3⟩ := words _ hm
    dsimp only at h1 h2 h3
    exact H.says (r := 0) (o := a - heap) h0 (by rw [r0]; omega) h1 (by rw [b0]; omega)
  have ptr : ∀ {a r o : Nat}, (.b8, a, V.ptr r o) ∈ transferWords p t v → Says g .b8 a (.ofNat (ε.base r + o)) := fun h => say h
  have ins : ToSystem g ixAt metasAt ixData 2 12 := by
    refine ⟨⟨systemId, say (u := .lit _) (List.mem_of_getElem? (i := 0) rfl), fun j hj => say (u := .lit 0) ?_⟩, say (u := .lit _) (List.mem_of_getElem? (i := 1) rfl),
      say (u := .lit 2) (List.mem_of_getElem? (i := 2) rfl), say (u := .lit _) (List.mem_of_getElem? (i := 3) rfl), say (u := .lit 12) (List.mem_of_getElem? (i := 4) rfl)⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
  have one1 : lowOf .b1 1 = 1 := by decide +kernel
  have zero1 : lowOf .b1 0 = 0 := by decide +kernel
  have two4 : lowOf .b4 2 = 2 := by decide +kernel
  have nam : ∀ i a sg, (i = 0 ∧ a = p ∧ sg = 1) ∨ (i = 1 ∧ a = t ∧ sg = 0) → Named g metasAt infosAt i (ε.base a) sg := by
    intro i a sg hia
    have ia : input ≤ ε.base a ∧ ε.base a < 2 ^ 42 := by rcases hia with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
    have au : a ∈ U ∧ room a = 10328 ∧ Sym.look .b8 a aLen o.sym.cells = some (.old .b8 a aLen) := by
      rcases hia with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact ⟨hp, rm p1, lp⟩
      · exact ⟨ht, rm t1, lt⟩
    have go : ∀ {x : MemWidth × Nat × V}, x ∈ ([(.b8, metasAt + 16 * i, .ptr a aKey), (.b1, metasAt + 16 * i + 8, .low .b1 (.lit 1)), (.b1, metasAt + 16 * i + 9, .low .b1 (.lit sg)),
        (.b8, infosAt + 56 * i, .ptr a aKey), (.b8, infosAt + 56 * i + 8, .ptr a aLamports), (.b8, infosAt + 56 * i + 16, .old .b8 a aLen), (.b8, infosAt + 56 * i + 24, .ptr a aData),
        (.b8, infosAt + 56 * i + 32, .ptr a aOwner)] : List (MemWidth × Nat × V)) → x ∈ transferWords p t v := fun hx => by
      rcases hia with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_right _ hx)
      · exact List.mem_append_right _ hx
    have sv : lowOf .b1 sg = sg := by rcases hia with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | exact one1 | exact zero1
    refine ⟨ia, ptr (go (List.mem_of_getElem? (i := 0) rfl)), ?_, ?_, ⟨ptr (go (List.mem_of_getElem? (i := 3) rfl)), ptr (go (List.mem_of_getElem? (i := 4) rfl)), ptr (go (List.mem_of_getElem? (i := 6) rfl)),
      ptr (go (List.mem_of_getElem? (i := 7) rfl))⟩, ⟨_, say (go (List.mem_of_getElem? (i := 5) rfl)), H.says (r := a) (o := aLen) au.1 (by rw [au.2.1]; decide) au.2.2 rfl⟩⟩
    · have := say (u := .low .b1 (.lit 1)) (go (List.mem_of_getElem? (i := 1) rfl)); rwa [show (V.low .b1 (.lit 1)).val ε = lowOf .b1 1 from rfl, one1] at this
    · have := say (u := .low .b1 (.lit sg)) (go (List.mem_of_getElem? (i := 2) rfl)); rwa [show (V.low .b1 (.lit sg)).val ε = lowOf .b1 sg from rfl, sv] at this
  have s2 : Says g .b4 ixData 2 := by
    have := say (u := .low .b4 (.lit 2)) (List.mem_of_getElem? (i := 5) rfl); rwa [show (V.low .b4 (.lit 2)).val ε = lowOf .b4 2 from rfl, two4] at this
  exact Y.transfer H.flat (by omega) ins (nam 0 p 1 (.inl ⟨rfl, rfl, rfl⟩)) (nam 1 t 0 (.inr ⟨rfl, rfl, rfl⟩)) (H.lay.headers_apart hp ht p1 t1 ne) s2 (say (List.mem_of_getElem? (i := 6) rfl)) hs

/-- The words of an assignment of the account in place `a`, which signs. -/
def assignWords (a : Nat) : List (MemWidth × Nat × V) :=
  [(.b8, ixAt, .lit (.ofNat systemId)), (.b8, ixAt + 8, .lit (.ofNat metasAt)), (.b8, ixAt + 16, .lit 1), (.b8, ixAt + 24, .lit (.ofNat ixData)), (.b8, ixAt + 32, .lit 36), (.b4, ixData, .low .b4 (.lit 1)),
    (.b8, metasAt, .ptr a aKey), (.b1, metasAt + 8, .low .b1 (.lit 1)), (.b1, metasAt + 9, .low .b1 (.lit 1)), (.b8, infosAt, .ptr a aKey), (.b8, infosAt + 8, .ptr a aLamports),
    (.b8, infosAt + 16, .old .b8 a aLen), (.b8, infosAt + 24, .ptr a aData), (.b8, infosAt + 32, .ptr a aOwner)] ++ (List.range 4).map fun j => (.b8, systemId + 8 * j, .lit 0)

def assignCall : Stm := .sys sysInvoke [lit ixAt, lit infosAt, lit 1, lit signersAt, 0]

def assigns (a : Nat) (cells : List Cell) : Bool :=
  (assignWords a).all (fun (w, p, v) => Sym.look w 0 (p - heap) cells = some v && decide (heap ≤ p ∧ p + size w ≤ heap + 32768)) && Sym.look .b8 a aLen cells = some (.old .b8 a aLen)

/-- **An assignment writes the header of the account, and nothing else of it.** -/
theorem assign_ok (Y : SystemDoes S) (H : Holds ε U s g) {k : List Stm} (r : Runs S fs (assignCall :: k) g g') {a : Nat} (says : assigns a s.cells = true) (h0 : 0 ∈ U) (ha : a ∈ U) (a1 : 1 ≤ a ∧ a ≤ 32)
    (low : input ≤ ε.base a) : ∃ m, wd m (ε.base a + aLen) = wd g (ε.base a + aLen) ∧ Keeps [(infosAt, 56), (ε.base a + aOwner, 48)] g m ∧ Runs S fs k m g' := by
  have b0 : ε.base 0 = heap := H.lay.heap
  have r0 : room 0 = 32768 := rfl
  have ra : room a = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  have sa := H.lay.small a ha
  have cH : heap = 12884901888 := rfl
  have ci : input = 17179869184 := rfl
  have cinf : infosAt = 12884902504 := rfl
  simp only [assigns, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at says
  obtain ⟨words, ll⟩ := says
  obtain ⟨vs, m, hv, hs, r⟩ := r.sys
  have hv : some [UInt64.ofNat ixAt, .ofNat infosAt, 1, .ofNat signersAt, 0] = some vs := hv
  cases hv
  have say : ∀ {w : MemWidth} {p : Nat} {u : V}, (w, p, u) ∈ assignWords a → Says g w p (u.val ε) := fun {w p u} hm => by
    obtain ⟨h1, h2, h3⟩ := words _ hm
    dsimp only at h1 h2 h3
    exact H.says (r := 0) (o := p - heap) h0 (by rw [r0]; omega) h1 (by rw [b0]; omega)
  have at_ : ∀ {i : Nat} {w : MemWidth} {p : Nat} {u : V}, (assignWords a)[i]? = some (w, p, u) → Says g w p (u.val ε) := fun h => say (List.mem_of_getElem? h)
  have one1 : lowOf .b1 1 = 1 := by decide +kernel
  have one4 : lowOf .b4 1 = 1 := by decide +kernel
  have f1 := at_ (i := 7) rfl; have f2 := at_ (i := 8) rfl; have f3 := at_ (i := 5) rfl
  rw [show (V.low .b1 (.lit 1)).val ε = lowOf .b1 1 from rfl, one1] at f1 f2
  rw [show (V.low .b4 (.lit 1)).val ε = lowOf .b4 1 from rfl, one4] at f3
  have := Y.assign H.flat (by omega) ⟨⟨systemId, at_ (i := 0) rfl, fun j hj => say (u := .lit 0) (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))⟩, at_ (i := 1) rfl, at_ (i := 2) rfl, at_ (i := 3) rfl, at_ (i := 4) rfl⟩
    ⟨⟨low, by omega⟩, at_ (i := 6) rfl, f1, f2, ⟨at_ (i := 9) rfl, at_ (i := 10) rfl, at_ (i := 12) rfl, at_ (i := 13) rfl⟩, ⟨_, at_ (i := 11) rfl, H.says (r := a) (o := aLen) ha (by rw [ra]; decide) ll rfl⟩⟩ f3 hs
  exact ⟨m, this.1, this.2, r⟩

/-! ## The slot that an entry is counted from -/

/-- What `countF` leaves, for the vault at `a`: the slot of the entry is the one that the runtime told, or the vault's next where that is later, and the vault's next is a gap after it, or the largest word
where there is no such. -/
def Counted (S : Runtime) (a : Nat) (g m : GuestMem) : Prop :=
  ∃ now nx gp f y, (∃ u, S sysClock [.ofNat clockAt] g = some (0, u) ∧ wd u clockAt = some now) ∧ wd g (a + (aData + vNext)) = some nx ∧ wd g (a + (aData + vGap)) = some gp ∧
    (wd m eFrom = some f ∧ f.toNat = max now.toNat nx.toNat) ∧ wd m (a + (aData + vNext)) = some y ∧ y.toNat = min (f.toNat + gp.toNat) (2 ^ 64 - 1)

/-- The other side of `le_held`. -/
theorem le_false {a b : E} {m : GuestMem} (h : (Kit.le a b).val m = some false) : ∃ x y, a.val m = some x ∧ b.val m = some y ∧ y.toNat < x.toNat := by
  simp only [Test.val, Kit.le, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, y, hx, hy, by simpa [evalJcc64, UInt64.lt_iff_toNat_lt] using h⟩

/-- Where `countF` writes. -/
def countOuts (v : Nat) : List Span := [⟨0, clockAt - heap, some 40⟩, ⟨0, eFrom - heap, some 16⟩, ⟨v, aData + vNext, some 8⟩]

theorem count_ok (T : Tidy' S) (F : Flat g) {a n d : Nat} (low : input ≤ a) (high : a < 2 ^ 42) (w : Says g .b8 eVault (.ofNat a)) (r : countF.eval S fs (n + 1) d g = .ok g') :
    Counted S a g g' ∧ Keeps [(clockAt, 40), (eFrom, 16), (a + (aData + vNext), 8)] g g' := by
  have ci : input = 17179869184 := rfl
  have cV : eVault = 12884903728 := rfl
  have cF : eFrom = 12884903984 := rfl
  have cN : eNext = 12884903992 := rfl
  have cC : clockAt = 12884902936 := rfl
  have cG : aData + vGap < 32000 := by decide
  have cX : aData + vNext = aData + vGap + 8 := rfl
  let W : List (Nat × Nat) := [(clockAt, 40), (eFrom, 16)]
  -- The vault's fields are as they were while only the heap was written.
  have fld : ∀ {m : GuestMem} {o : Nat} {x : UInt64}, Keeps W g m → aData + o < 32768 → (field (at_ eVault) o).val m = some x → wd g (a + (aData + o)) = some x := by
    intro m o x K ho h
    simp only [field, w8, E.val, at_val, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, h⟩ := h
    rw [K.wd F (by omega) (by intro w hw; simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp only <;> omega)] at hy
    rw [w y hy, ofNat_off _ ho] at h
    rw [← K.wd F (by omega) (by intro w hw; simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp only <;> omega)]; exact h
  have inW : ∀ {p : Nat} {m m' : GuestMem}, eFrom ≤ p → p + 8 ≤ eFrom + 16 → Keeps [(p, 8)] m m' → Keeps W m m' := fun h1 h2 K => K.widen fun w hw => by
    cases List.mem_singleton.1 hw; exact ⟨(eFrom, 16), by simp [W], by simp only; omega⟩
  obtain ⟨m1, h1, r⟩ := all_ok r
  obtain ⟨m2, h2, r⟩ := all_ok r
  obtain ⟨m3, h3, r⟩ := all_ok r
  obtain ⟨m4, h4, r⟩ := all_ok r
  obtain ⟨m5, h5, h6⟩ := all_ok r
  obtain ⟨vs, m1', hv, hs, r1⟩ := Runs.sys (Runs.one (n := n + 1) (d := d) h1)
  cases r1; cases hv
  have K1 : Keeps W g m1 := (show Keeps [(clockAt, 40)] g m1 from T.tidy _ _ _ _ _ _ F (show outArgs sysClock = some [(0, 40)] from rfl) hs).mono fun x hx => by
    cases List.mem_singleton.1 hx; exact List.mem_cons_self
  obtain ⟨t, ht, w2, k2⟩ := put_word (by omega) K1.flat h2
  have K2 := K1.trans (inW (by omega) (by omega) k2)
  have ht : wd m1 clockAt = some t := by rw [← at_val]; exact ht
  have slot2 : slotNow.val m2 = some t := by
    show (at_ clockAt).val m2 = _
    rw [at_val, k2.wd K1.flat (by omega) (by intro w hw; cases List.mem_singleton.1 hw; simp only; omega)]; exact ht
  -- The later of the two.
  obtain ⟨nx, f, n1, w3, f1, k3⟩ : ∃ nx f, wd g (a + (aData + vNext)) = some nx ∧ wd m3 eFrom = some f ∧ f.toNat = max t.toNat nx.toNat ∧ Keeps [(eFrom, 8)] m2 m3 := by
    rcases unless_ok h3 with ⟨q, rfl⟩ | ⟨q, e⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := le_held q
      rw [slot2] at h2; cases h2
      exact ⟨x, t, fld K2 (by omega) h1, w2, by omega, .refl K2.flat⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := le_false q
      rw [slot2] at h2; cases h2
      obtain ⟨x', h4, h5, k⟩ := put_word (by omega) K2.flat e
      rw [h1] at h4; cases h4
      exact ⟨x, x, fld K2 (by omega) h1, h5, by omega, k⟩
  have K3 := K2.trans (inW (by omega) (by omega) k3)
  obtain ⟨f', hf, w4, k4⟩ := put_word (by omega) K3.flat h4
  rw [at_val, w3] at hf; cases hf
  have K4 := K3.trans (inW (by omega) (by omega) k4)
  have w3' : wd m4 eFrom = some f := by rw [k4.wd K3.flat (by omega) (by intro w hw; cases List.mem_singleton.1 hw; simp only; omega)]; exact w3
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have fl := f.toNat_lt
  obtain ⟨gp, q, g1, w5, q1, k5⟩ : ∃ gp q, wd g (a + (aData + vGap)) = some gp ∧ wd m5 eNext = some q ∧ q.toNat = min f.toNat (2 ^ 64 - 1 - gp.toNat) ∧ Keeps [(eNext, 8)] m4 m5 := by
    have sb : ∀ {y : UInt64}, (E.bin .sub (.lit 0xffffffffffffffff) (at_ eFrom)).val m4 = some y → y.toNat = 2 ^ 64 - 1 - f.toNat := fun {y} h => by
      simp only [E.val, at_val, w3', Option.bind_some, Option.map_some, Option.some.injEq] at h
      subst h; show ((0xffffffffffffffff : UInt64) - f).toNat = _
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big]
    rcases unless_ok h5 with ⟨q, rfl⟩ | ⟨q, e⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := le_held q
      have := sb h2
      have := x.toNat_lt
      exact ⟨x, f, fld K4 (by omega) h1, w4, by omega, .refl K4.flat⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := le_false q
      have := sb h2
      obtain ⟨z, h4, h5, k⟩ := put_word (by omega) K4.flat e
      have sb' : ∀ (u : UInt64) (e : E), (E.bin .sub (.lit u) e).val m4 = (e.val m4).map (u - ·) := fun _ _ => rfl
      have h4 : (E.bin .sub (.lit 0xffffffffffffffff) (field (at_ eVault) vGap)).val m4 = some z := h4
      rw [sb', h1, Option.map_some, Option.some.injEq] at h4; subst h4
      have := x.toNat_lt
      refine ⟨x, _, fld K4 (by omega) h1, h5, ?_, k⟩
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big]; omega
  have K5 := K4.trans (inW (by omega) (by omega) k5)
  -- The vault's next.
  have h6 := Res.of_ok h6
  simp only [Option.bind_eq_some_iff] at h6
  obtain ⟨V', hV, y, hy, st⟩ := h6
  rw [at_val, K5.wd F (by omega) (by intro w hw; simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp only <;> omega)] at hV
  rw [w V' hV, ofNat_off _ (by omega)] at st
  have k6 := store_keeps K5.flat st
  rw [lit_toNat (by omega)] at k6
  have hy : (E.bin .add (at_ eNext) (field (at_ eVault) vGap)).val m5 = some y := hy
  simp only [E.val, at_val, w5, Option.bind_some, Option.map_eq_some_iff] at hy
  obtain ⟨gp', h1, rfl⟩ := hy
  have : gp' = gp := by have := fld K5 (o := vGap) (by omega) h1; rw [g1] at this; exact (Option.some.inj this).symm
  subst this
  refine ⟨⟨t, nx, gp', f, _, ⟨m1, hs, ht⟩, n1, g1, ⟨?_, f1⟩, store_load K5.flat st, ?_⟩, (K5.mono fun x hx => ?_).trans (k6.mono fun x hx => ?_)⟩
  · rw [k6.wd K5.flat (by omega) (by intro w hw; cases List.mem_singleton.1 hw; simp only [size]; omega), k5.wd K4.flat (by omega) (by intro w hw; cases List.mem_singleton.1 hw; simp only; omega)]; exact w3'
  · show (q + gp').toNat = _
    have := gp'.toNat_lt
    rw [UInt64.toNat_add]; omega
  · simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp
  · cases List.mem_singleton.1 hx; simp [size]

/-! ## A run through the permutation, `createF` and `countF` -/

/-- What a run goes through besides the runtime's own calls: the permutation of the lanes, the slot of an entry of the vault in place `v`, and an account made at the address of the first `k` seeds, of `len`
bytes, in place `t` and paid for by `p`. -/
inductive Act where
  | permute
  | count (v : Nat)
  | create (p t k len : Nat)
  /-- One whose size is the word at `cLen`, of which `most` is no less. -/
  | grow (p t k most : Nat)
  /-- A piece of the text that was run by itself, of which the run says no more than what it may write. -/
  | piece (b : Stm)
  deriving DecidableEq, Repr, Inhabited

/-- One of them: from which state, and which words were noted after it, the first of them number `given`. -/
structure Ev where
  act : Act
  cells : List Cell
  given : Nat
  notes : List (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What it did. -/
def Act.does (S : Runtime) (base : Nat → Nat) : Act → GuestMem → GuestMem → Prop
  | .permute, g, m => Permuted g m
  | .count v, g, m => Counted S (base v) g m
  | .create p t k len, g, m => Created S (base p) (base t) (base rProg) k len g m
  | .grow p t k most, g, m => ∃ len, len ≤ most ∧ .ofNat len = (wd g cLen).getD 0 ∧ Created S (base p) (base t) (base rProg) k len g m
  | .piece b, g, m => ∃ n d, b.eval S statements (n + 1) d g = .ok m

def Ev.holds (S : Runtime) (ε : Env) (U : List Nat) (e : Ev) : Prop :=
  ∃ g m, Holds ε U ⟨e.cells, [], e.given⟩ g ∧ e.act.does S ε.base g m ∧ ∀ j r o, e.notes[j]? = some (r, o) → ε.gave (e.given + j) = (m.load .b8 (ε.at_ r o)).getD 0

def Ev.scoped (n : Nat) (e : Ev) : Bool := e.cells.all (fun c => match c with | .word _ _ _ v => v.before e.given | _ => true) && decide (e.given + e.notes.length ≤ n)

theorem Env.Grows.ev {ε ε' : Env} {n : Nat} (G : ε.Grows ε' n) {e : Ev} (sc : e.scoped n = true) (h : e.holds S ε U) : e.holds S ε' U := by
  obtain ⟨g, m, H, a, k⟩ := h
  simp only [Ev.scoped, Bool.and_eq_true, decide_eq_true_eq] at sc
  have G' : ε.Grows ε' e.given := ⟨G.base, G.ext, G.g0, fun j hj => G.gave j (by omega)⟩
  refine ⟨g, m, G'.holds H sc.1 rfl, by rw [G.base]; exact a, fun j r o hj => ?_⟩
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [G.gave _ (by omega), k j r o hj]
  show _ = (m.load .b8 (.ofNat (ε'.base r + o))).getD 0; rw [G.base]; rfl

structure Trail where
  at_ : After
  evs : List Ev
  deriving DecidableEq, Repr, Inhabited

def permuteOuts : List Span := [⟨0, lanes - heap, some 448⟩]
/-- The first four lanes, which are the digest. -/
def permuteNotes : List (Nat × Nat) := (List.range 4).map fun j => (0, lanes - heap + 8 * j)
/-- The lamports of the two, and the new account's owner and length. -/
def createNotes (p t : Nat) : List (Nat × Nat) := [(t, aLamports), (p, aLamports), (t, aLen)] ++ (List.range 4).map fun j => (t, aOwner + 8 * j)

/-- The account that `createF` is to make in this state, when it was run for such. -/
def toCreate (U : List Nat) (cells : List Cell) : Option (Nat × Nat × Nat × Nat) :=
  let l (o : Nat) := Sym.look .b8 0 (o - heap) cells
  match l idAt, l cPayer, l cTarget, l cSeeds, l cLen with
  | some (.ptr i 0), some (.ptr p 0), some (.ptr t 0), some (.lit k), some (.lit n) =>
    if i = rProg ∧ p ≠ t ∧ 1 ≤ p ∧ p ≤ 32 ∧ 1 ≤ t ∧ t ≤ 32 ∧ n.toNat ≤ growth ∧ (0 ∈ U ∧ rProg ∈ U ∧ p ∈ U ∧ t ∈ U) ∧ Sym.look .b8 p aLen cells = some (.old .b8 p aLen) ∧
      createRuns p t k.toNat (.lit (.ofNat n.toNat)) = true then some (p, t, k.toNat, n.toNat) else none
  | _, _, _, _, _ => none

/-- The slot of the entry, and the vault's next. -/
def countNotes (v : Nat) : List (Nat × Nat) := [(0, eFrom - heap), (v, aData + vNext)]

/-- The vault whose entry `countF` is to count in this state. -/
def toCount (U : List Nat) (cells : List Cell) : Option Nat :=
  match Sym.look .b8 0 (eVault - heap) cells with
  | some (.ptr v 0) => if 1 ≤ v ∧ v ≤ 32 ∧ 0 ∈ U ∧ v ∈ U then some v else none
  | _ => none

/-- The state after one of the three, or after a call that writes where its arguments say. -/
def next (U : List Nat) (b : Trail) : Option Trail :=
  let s := b.at_.sym
  let ok (e : Ev) (s' : Sym) (k : List Stm) : Option Trail :=
    if s.scoped && b.at_.log.all (·.scoped s.given) && b.evs.all (·.scoped s.given) then some ⟨⟨s', b.at_.log, k⟩, e :: b.evs⟩ else none
  match b.at_.rest with
  | .call f :: k =>
    if f = fPermute then if 0 ∈ U then ok ⟨.permute, s.cells, s.given, permuteNotes⟩ (s.over permuteOuts permuteNotes) k else none
    else if f = fCreate then (toCreate U s.cells).bind fun (p, t, n, len) =>
      let s' := s.over (createOuts p t len) (createNotes p t)
      ok ⟨.create p t n len, s.cells, s.given, createNotes p t⟩ { s' with cells := .word .b8 0 (idAt - heap) (.ptr rProg 0) :: s'.cells } k
    else if f = fCount then (toCount U s.cells).bind fun v => ok ⟨.count v, s.cells, s.given, countNotes v⟩ (s.over (countOuts v) (countNotes v)) k
    else none
  | _ => if b.evs.all (·.scoped s.given) then (call U b.at_).map (⟨·, b.evs⟩) else none

/-- Run on through all of these, `m` in a row at most. -/
def goes (U : List Nat) (n : Nat) : Nat → Trail → Option (List Trail)
  | 0, _ => none
  | m + 1, a => do
    let outs ← run U statements [fPermute, fCreate, fCount] n a.at_.rest a.at_.sym
    outs.foldr (fun o acc => acc.bind fun acc => match next U ⟨⟨o.1, a.at_.log, o.2⟩, a.evs⟩ with
      | some b => (goes U n m b).map (· ++ acc)
      | none => some (⟨⟨o.1, a.at_.log, o.2⟩, a.evs⟩ :: acc)) (some [])

theorem next_ok (T : Tidy' S) (Y : SystemDoes S) {a b : Trail} (h : next U a = some b) (H : Holds ε U a.at_.sym g) (len : ε.Long U)
    (low : ∀ r ∈ U, 1 ≤ r → r ≤ 32 → input ≤ ε.base r) (l : ∀ c ∈ a.at_.log, c.holds S ε U) (v : ∀ e ∈ a.evs, e.holds S ε U) (r : Runs S statements a.at_.rest g g') :
    ∃ ε' m, ε.Grows ε' a.at_.sym.given ∧ Holds ε' U b.at_.sym m ∧ (∀ c ∈ b.at_.log, c.holds S ε' U) ∧ (∀ e ∈ b.evs, e.holds S ε' U) ∧ Runs S statements b.at_.rest m g' := by
  obtain ⟨⟨s, lg, rest⟩, evs⟩ := a
  dsimp only at H l v r ⊢
  have cl : lanes = 12884903088 := rfl
  have ch : heap = 12884901888 := rfl
  have r0 : room 0 = 32768 := rfl
  have b0 : ε.base 0 = heap := H.lay.heap
  unfold next at h
  dsimp only at h
  -- What a step of the two kinds leaves of what was noted before.
  have keep : ∀ {act : Act} {notes : List (Nat × Nat)} {ε' : Env} {m : GuestMem}, (s.scoped && lg.all (·.scoped s.given) && evs.all (·.scoped s.given)) = true → ε.Grows ε' s.given →
      act.does S ε.base g m → (∀ j r o, notes[j]? = some (r, o) → ε'.gave (s.given + j) = (m.load .b8 (ε.at_ r o)).getD 0) →
      (∀ c ∈ lg, c.holds S ε' U) ∧ ∀ e ∈ (⟨act, s.cells, s.given, notes⟩ :: evs : List Ev), e.holds S ε' U := by
    intro act notes ε' m sc G did gave
    simp only [Bool.and_eq_true] at sc
    refine ⟨fun c hc => G.call (List.all_eq_true.mp sc.1.2 c hc) (l c hc), fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · have sc1 := sc.1.1
      simp only [Sym.scoped, Bool.and_eq_true] at sc1
      refine ⟨g, m, G.holds (s := ⟨s.cells, [], s.given⟩) ⟨H.flat, H.flat0, H.lay, H.reads, H.frame, fun _ h => by cases h⟩ sc1.1 rfl, by rw [G.base]; exact did, fun j r o hj => ?_⟩
      rw [gave j r o hj]; show _ = (m.load .b8 (.ofNat (ε'.base r + o))).getD 0; rw [G.base]; rfl
    · exact G.ev (List.all_eq_true.mp sc.2 e he) (v e he)
  split at h
  · rename_i f k
    split at h
    · rename_i hf
      subst hf
      split at h
      · rename_i u0
        split at h
        · rename_i sc
          cases h
          have sc1 := sc; simp only [Bool.and_eq_true] at sc1
          obtain ⟨i, d, m, e, r⟩ := r.called (b := permuteF fRound) rfl
          obtain ⟨did, K⟩ := permute_ok rfl H.flat e
          obtain ⟨ε', G, H', -, gave⟩ := over_ok H sc1.1.1 (outs := permuteOuts) (notes := permuteNotes) (by simp [permuteOuts, Span.fits, u0, r0, cl, ch])
            (by simpa [permuteOuts, Span.range, Span.cell, Cell.range, b0, cl, ch] using K)
            (fun x hx => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; have := List.mem_range.1 hj; exact ⟨u0, by simp only [r0, cl, ch]; omega⟩)
          obtain ⟨k1, k2⟩ := keep (act := .permute) (notes := permuteNotes) sc G did gave
          exact ⟨ε', m, G, H', k1, k2, r⟩
        · cases h
      · cases h
    · split at h
      · rename_i hf
        subst hf
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨p, t, n, ln⟩, hc, h⟩ := h
        dsimp only at h
        split at h
        · rename_i sc
          cases h
          have sc1 := sc; simp only [Bool.and_eq_true] at sc1
          unfold toCreate at hc
          dsimp only at hc
          split at hc
          · rename_i i p' t' k' n' w1 w2 w3 w4 w5
            split at hc
            · rename_i c
              cases hc
              obtain ⟨rfl, ne, p1, p2, t1, t2, small, ⟨u0, ui, up, ut⟩, lp, ran⟩ := c
              obtain ⟨i, d, m, e, r⟩ := (r.called (b := createF) rfl).cons
              have sy : ∀ {a : Nat} {v : V}, Sym.look .b8 0 (a - heap) s.cells = some v → heap ≤ a → a + 8 ≤ heap + 32768 → Says g .b8 a (v.val ε) := fun h h1 h2 =>
                H.says u0 (by simp only [r0, size]; omega) h (by rw [b0]; omega)
              have long : aData + ((wd g (ε.base p + aLen)).getD 0).toNat ≤ ε.ext p := by
                have := len p up p1 p2
                cases z : wd g (ε.base p + aLen) with
                | none => show aData + 0 ≤ _; omega
                | some x =>
                  have := H.reads .b8 p aLen _ up (by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; decide) lp x z
                  subst this; assumption
              obtain ⟨did, K, again⟩ := create_ok T Y H.flat H.lay up ut u0 ui ⟨p1, p2⟩ ⟨t1, t2⟩ ne (low _ up p1 p2) (low _ ut t1 t2) small (sy w1 (by decide) (by decide)) (sy w2 (by decide) (by decide))
                (sy w3 (by decide) (by decide)) (by rw [UInt64.ofNat_toNat]; exact sy w4 (by decide) (by decide)) (by rw [UInt64.ofNat_toNat]; exact sy w5 (by decide) (by decide)) long (.inl rfl) ran e
              have rp : room p = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
              have rt : room t = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
              have gr : growth = 10240 := rfl
              have a2 : aOwner = 40 := rfl
              have a3 : aLamports = 72 := rfl
              have a4 : aLen = 80 := rfl
              have ci : idAt - heap = 24 := rfl
              obtain ⟨ε', G, H', -, gave⟩ := over_ok H sc1.1.1 (outs := createOuts p t n'.toNat) (notes := createNotes p t)
                (by simp [createOuts, Span.fits, u0, up, ut, r0, rp, rt, p2, t2, a2, a3, ci]; omega) K
                (fun x hx => by
                  simp only [createNotes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hx
                  rcases hx with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
                  · exact ⟨ut, by simp only [rt, a3]; omega⟩
                  · exact ⟨up, by simp only [rp, a3]; omega⟩
                  · exact ⟨ut, by simp only [rt, a4]; omega⟩
                  · exact ⟨ut, by simp only [rt, a2]; omega⟩)
              obtain ⟨k1, k2⟩ := keep (act := .create p t k'.toNat n'.toNat) (notes := createNotes p t) sc G did gave
              refine ⟨ε', m, G, H'.know fun x hx => ?_, k1, k2, r⟩
              show x = .ofNat (ε'.base rProg + 0)
              rw [G.base]
              refine again x (hx ▸ ?_)
              show _ = m.load .b8 (.ofNat (ε'.base 0 + (idAt - heap))); rw [G.base, b0]; rfl
            · cases hc
          · cases hc
        · cases h
      · split at h
        · rename_i hf
          subst hf
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨p, hc, h⟩ := h
          split at h
          · rename_i sc
            cases h
            have sc1 := sc; simp only [Bool.and_eq_true] at sc1
            unfold toCount at hc
            split at hc
            · rename_i p' w1
              split at hc
              · rename_i c
                cases hc
                obtain ⟨p1, p2, u0, up⟩ := c
                obtain ⟨i, d, m, e, r⟩ := (r.called (b := countF) rfl).cons
                have cV : eVault = 12884903728 := rfl
                have cF : eFrom = 12884903984 := rfl
                have cC : clockAt = 12884902936 := rfl
                have rp : room p = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
                have cX : aData + vNext + 8 ≤ 10328 := by decide
                have sm := H.lay.small p up
                obtain ⟨did, K⟩ := count_ok T H.flat (low _ up p1 p2) (by omega) (H.says u0 (by simp only [r0, size]; omega) w1 (by rw [b0]; omega)) e
                obtain ⟨ε', G, H', -, gave⟩ := over_ok H sc1.1.1 (outs := countOuts p) (notes := countNotes p)
                  (by simp only [countOuts, List.all_cons, List.all_nil, Span.fits, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq, Option.getD_some, r0, rp]; refine ⟨⟨⟨u0, ?_⟩, ?_⟩, ⟨⟨u0, ?_⟩, ?_⟩, ⟨⟨up, ?_⟩, ?_⟩, trivial⟩ <;> omega)
                  (by simp only [countOuts, List.map_cons, List.map_nil, Span.range, Span.cell, Cell.range, b0]; rw [show heap + (clockAt - heap) = clockAt by omega, show heap + (eFrom - heap) = eFrom by omega]; exact K)
                  (fun x hx => by
                    simp only [countNotes, List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl
                    · exact ⟨u0, by simp only [r0]; omega⟩
                    · exact ⟨up, by simp only [rp]; omega⟩)
                obtain ⟨k1, k2⟩ := keep (act := .count p) (notes := countNotes p) sc G did gave
                exact ⟨ε', m, G, H', k1, k2, r⟩
              · cases hc
            · cases hc
          · cases h
        · cases h
  · split at h
    · rename_i sc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      obtain ⟨ε', m, G, H', l', r', -⟩ := call_ok T hb H len l r
      exact ⟨ε', m, G, H', l', fun e he => G.ev (List.all_eq_true.mp sc e he) (v e he), r'⟩
    · cases h

/-- **The machine's memory is one of the states that such a run comes to**, the runtime was called as the log says, and the permutation, `createF` and `countF` did what the list of them says. -/
theorem goes_sound (T : Tidy' S) (Y : SystemDoes S) {n : Nat} : ∀ (m : Nat) {a : Trail} {outs : List Trail} {ε : Env} {g : GuestMem},
    goes U n m a = some outs → Holds ε U a.at_.sym g → ε.Long U → (∀ r ∈ U, 1 ≤ r → r ≤ 32 → input ≤ ε.base r) → (∀ c ∈ a.at_.log, c.holds S ε U) → (∀ e ∈ a.evs, e.holds S ε U) →
    Runs S statements a.at_.rest g g' → ∃ o ∈ outs, ∃ ε' u, ε'.base = ε.base ∧ ε'.ext = ε.ext ∧ ε'.g0 = ε.g0 ∧ Holds ε' U o.at_.sym u ∧ (∀ c ∈ o.at_.log, c.holds S ε' U) ∧
      (∀ e ∈ o.evs, e.holds S ε' U) ∧ Runs S statements o.at_.rest u g'
  | 0, _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | m + 1, a, outs, ε, g, h, H, len, low, l, v, r => by
    simp only [goes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨os, ho, h⟩ := h
    obtain ⟨o, hm, u, Hu, ru⟩ := run_sound n _ _ ho H r
    have fold : ∀ (os : List (Sym × List Stm)) (outs : List Trail), os.foldr (fun o acc => acc.bind fun acc => match next U ⟨⟨o.1, a.at_.log, o.2⟩, a.evs⟩ with
        | some b => (goes U n m b).map (· ++ acc) | none => some (⟨⟨o.1, a.at_.log, o.2⟩, a.evs⟩ :: acc)) (some []) = some outs → o ∈ os →
        (∃ b l', next U ⟨⟨o.1, a.at_.log, o.2⟩, a.evs⟩ = some b ∧ goes U n m b = some l' ∧ ∀ x ∈ l', x ∈ outs) ∨ ⟨⟨o.1, a.at_.log, o.2⟩, a.evs⟩ ∈ outs := by
      intro os
      induction os with
      | nil => intro _ _ h; cases h
      | cons x os ih =>
        intro outs h hx
        simp only [List.foldr_cons, Option.bind_eq_some_iff] at h
        obtain ⟨acc, ha, h⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · split at h
          · rename_i b hb
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨l', hl', rfl⟩ := h
            exact .inl ⟨b, l', hb, hl', fun x hx => List.mem_append_left _ hx⟩
          · cases h; exact .inr List.mem_cons_self
        · have more : ∀ y ∈ acc, y ∈ outs := by
            split at h
            · simp only [Option.map_eq_some_iff] at h
              obtain ⟨l', -, rfl⟩ := h; exact fun y hy => List.mem_append_right _ hy
            · cases h; exact fun y hy => List.mem_cons_of_mem _ hy
          rcases ih acc ha hx with ⟨b, l', h1, h2, h3⟩ | h1
          · exact .inl ⟨b, l', h1, h2, fun x hx => more x (h3 x hx)⟩
          · exact .inr (more _ h1)
    rcases fold os outs h hm with ⟨b, l', h1, h2, h3⟩ | h1
    · obtain ⟨ε1, u1, G, H1, l1, v1, r1⟩ := next_ok T Y h1 Hu len low l v ru
      have len1 : ε1.Long U := by
        unfold Env.Long Env.at_; rw [G.base, G.ext, G.g0]; exact len
      obtain ⟨o', ho', ε2, u2, e1, e2, e3, H2, l2, v2, r2⟩ := goes_sound T Y m h2 H1 len1 (by rw [G.base]; exact low) l1 v1 r1
      exact ⟨o', h3 o' ho', ε2, u2, e1.trans G.base, e2.trans G.ext, e3.trans G.g0, H2, l2, v2, r2⟩
    · exact ⟨_, h1, ε, u, rfl, rfl, rfl, Hu, l, v, ru⟩
end

#assert_std_axioms Lay.headers_apart asksFor_ok create_ok transfer_ok assign_ok count_ok next_ok goes_sound
end SolanaLift.Vault

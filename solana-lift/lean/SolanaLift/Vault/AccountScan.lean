-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Clean
import SolanaLift.Vault.Stake
import SolanaLift.Vault.Inline

/-!
# What a handler leaves of one account

Fix one account of the transaction, by its place in the table that the walk of the accounts leaves. `scan` goes over the text of a handler once and
follows what is known at each point: the words of the heap that are pointers, constants or words the handler began with; which accounts are another than
the fixed one; and the fixed account's lamports and its `sol_reserve`, as what they were, or more or less by one amount. A write through a pointer to an
account that may be the fixed one has to miss the ranges that are watched.

Two entries of the table may be one account. A handler that writes to an account it was given shows why that account is another: it compared the two
pointers, or read a length, a name or an owner that the fixed account does not have. The scan takes nothing else for a reason, so where the program lacks
such a check the scan has no answer.

`scan_ok`: the memory that the handler leaves is as the scan says. What is asked of the runtime is `Calls`.
-/

namespace SolanaLift.Vault.AccountScan
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean

set_option autoImplicit false

/-! ## What is known of a word -/

inductive HV where
  | lit (v : UInt64)
  /-- `o` bytes into account `j`. -/
  | ptr (j o : Nat)
  /-- At most `n` bytes after that. -/
  | near (j o n : Nat)
  /-- `o` bytes into the instruction's data. -/
  | data (o : Nat)
  /-- The address of the program's own key. -/
  | prog
  /-- The word that account `j` had at `o` when the handler began. -/
  | old (j o : Nat)
  /-- That word and one. -/
  | succ (j o : Nat)
  /-- The word at `o` of the instruction's data. -/
  | ix (o : Nat)
  /-- The length of account `j`, now. -/
  | len (j : Nat)
  | most (n : Nat)
  /-- No less than `lo`, and at most `n` more. -/
  | between (lo n : Nat)
  /-- Lamports a byte costs, as the rent sysvar said. -/
  | rent
  /-- What is read where the low bytes of `v` were written. -/
  | low (w : MemWidth) (v : UInt64)
  /-- A word in a fixed snapshot taken mid-handler. With no account, the offset is an absolute address. -/
  | saved (account : Option Nat) (offset : Nat)
  deriving DecidableEq, Repr

/-- The word does not depend on what is written later. -/
def HV.stable : HV → Bool
  | .lit _ | .old .. | .succ .. | .ix _ | .rent | .saved .. => true
  | _ => false

/-- Against the word that the handler began with. -/
inductive Q where
  | same
  /-- It has the amount more, or less. -/
  | plus | minus
  /-- It has no less. -/
  | up
  deriving DecidableEq, Repr

/-- Some bytes of an account: whose, from where, and how many; `none` for all that it has room for. -/
abbrev Part := Nat × Nat × Option Nat

/-- What is asked: the account that is watched and what is known of it when the handler begins. -/
structure Asked where
  /-- How many accounts there are. -/
  c : Nat
  /-- Its place in the table, where the text names it. -/
  self : Option Nat
  /-- The program has it; else it is of neither this program, nor the System program, nor a token program. -/
  ours : Bool
  /-- Words of it. -/
  known : List (Nat × UInt64)
  /-- What is not to be written. -/
  fixed : List (Nat × Option Nat)
  /-- The amount. -/
  amt : HV
  /-- What holds when the handler begins: which accounts are others, how some tests come out, and which words are to be remembered. -/
  no : List Nat := []
  held : List (Test × Bool) := []
  fresh : List (Nat × Nat) := []
  deriving DecidableEq, Repr

structure St where
  /-- Words of the heap, by width and address. -/
  cells : List (MemWidth × Nat × HV)
  /-- Words of the accounts that were written. -/
  puts : List (Nat × Nat × HV) := []
  /-- Tests that would come out so now. -/
  held : List (Test × Bool)
  /-- Comparisons of words that stay. -/
  facts : List (JmpCond × HV × HV) := []
  /-- Words of the accounts that are what they were. -/
  fresh : List (Nat × Nat)
  /-- These are not the watched account. -/
  no : List Nat
  /-- These two are not one. -/
  apart : List (Nat × Nat) := []
  /-- The key of this one is a token program's. -/
  toks : List Nat := []
  res : Q := .same
  lam : Q := .same
  /-- The amount is zero. -/
  zero : Bool := false
  /-- The amount is zero, or the lamports cover the vault rent and the reserve. -/
  covered : Bool := false
  deriving DecidableEq, Repr

/-! ## Places -/

/-- An account's header, its data and what it may grow by, when it is empty: every account has that much room. -/
def least_ : Nat := aData + growth

def resAt : Nat := aData + v3SolReserve

/-- The two ranges have no byte in common. -/
def sep (o : Nat) (n : Option Nat) (o' : Nat) (n' : Option Nat) : Bool :=
  (match n with | some k => Nat.ble (o + k) o' | none => false) || (match n' with | some k => Nat.ble (o' + k) o | none => false)

def fitsIn (o : Nat) : Option Nat → Bool
  | some k => Nat.ble (o + k) least_
  | none => Nat.ble o least_

def distinct (P : Asked) (s : St) (j k : Nat) : Bool :=
  (decide (P.self = some j) && s.no.contains k) || (decide (P.self = some k) && s.no.contains j) || s.apart.contains (j, k) || s.apart.contains (k, j)

def cellAt (l : List (MemWidth × Nat × HV)) (w : MemWidth) (p : Nat) : Option HV :=
  (l.find? fun x => Nat.beq x.2.1 p && decide (x.1 = w)).map (·.2.2)

/-- The address that `x + o` is. -/
def addr (p : UInt64) (o : Nat) : Nat := (p + off (.ofNat o)).toNat

/-- The word at `p` is less than one with a bound. -/
def lessThan (s : St) (e : E) : List (Test × Bool) → Option Nat
  | [] => none
  | (⟨op, a, b⟩, r) :: l =>
    if r = true ∧ op = .lt ∧ a = e then match b with
      | .ld .b8 (.lit p) o => match cellAt s.cells .b8 (addr p o) with
        | some (.most n) => some n
        | _ => lessThan s e l
      | _ => lessThan s e l
    else lessThan s e l

/-- A bound of the word `e`, of which `h` is known. -/
def bound (s : St) (e : E) : Option HV → Option Nat
  | some (.lit v) => some v.toNat
  | some (.most n) => some n
  | some (.between lo n) => some (lo + n)
  | _ => lessThan s e s.held

/-- A bound of a word of the heap. -/
def HV.top : HV → Option Nat
  | .lit v => some v.toNat
  | .most n => some n
  | .between lo n => some (lo + n)
  | _ => none

def farthest : Nat := 32000

def combine (s : St) (op : Bop) (x y : E) (hx hy : Option HV) : Option HV :=
  match op with
  | .add => match hx, hy with
    | some (.lit u), some (.lit v) => some (.lit (u + v))
    | some (.ptr j o), some (.lit k) => if Nat.ble (o + k.toNat) farthest then some (.ptr j (o + k.toNat)) else none
    | some (.ptr j o), some (.between lo n) => if Nat.ble (o + lo + n) farthest then some (.near j (o + lo) n) else none
    | some (.ptr j o), h => (bound s y h).bind fun n => if Nat.ble (o + n) farthest then some (.near j o n) else none
    | some (.data o), some (.lit k) => if Nat.ble (o + k.toNat) farthest then some (.data (o + k.toNat)) else none
    | some (.old j o), some (.lit k) => if k = 1 then some (.succ j o) else none
    | some (.lit u), h => (bound s y h).bind fun n => if Nat.ble (u.toNat + n) farthest then some (.between u.toNat n) else none
    | h, h' => (bound s x h).bind fun n => (bound s y h').bind fun m => if Nat.ble (n + m) farthest then some (.most (n + m)) else none
  | .sub => match hy with
    | some (.lit k) => (bound s x hx).bind fun n => if s.held.contains (⟨.le, .lit k, x⟩, true) then some (.most n) else none
    | _ => none
  | .lsh => match hx, hy with
    | some (.lit u), some (.lit v) => some (.lit (u <<< (v &&& 63)))
    | _, _ => none
  | .rsh => (bound s x hx).map .most
  | _ => none

/-- What is known of the word that an expression is. -/
def abs (s : St) : E → Option HV
  | .lit v => some (.lit v)
  | .ld w x o => match abs s x with
    | some (.lit p) => cellAt s.cells w (addr p o)
    | some (.ptr j q) =>
      if w = .b8 ∧ Nat.ble o farthest = true then
        if s.fresh.contains (j, q + o) then some (.old j (q + o)) else if q + o = aLen then some (.len j) else none
      else none
    | some (.data q) => if w = .b8 ∧ Nat.ble o farthest = true then some (.ix (q + o)) else none
    | _ => none
  | .bin op x y => combine s op x y (abs s x) (abs s y)

/-! ## Writes -/

/-- Whether the word is the same after a write to these places of the heap and of the accounts. -/
def stays (P : Asked) (s : St) (hw : List (Nat × Nat)) (aw : List Part) : E → Bool
  | .lit _ => true
  | .bin _ x y => stays P s hw aw x && stays P s hw aw y
  | .ld w x o => stays P s hw aw x && match abs s x with
    | some (.lit p) => Nat.ble (addr p o + size w) input && hw.all fun (q, k) => Nat.ble (addr p o + size w) q || Nat.ble (q + k) (addr p o)
    | some (.ptr j q) => Nat.ble o farthest && fitsIn (q + o) (some (size w)) &&
        aw.all fun (k, o', n) => distinct P s j k || sep (q + o) (some (size w)) o' n
    | some (.data _) => Nat.ble o farthest
    | _ => false

/-- No length is written. -/
def lengthsStay (aw : List Part) : Bool := aw.all fun (_, o, n) => sep o n aLen (some 8)

/-- After such a write. -/
def St.after (P : Asked) (s : St) (hw : List (Nat × Nat)) (aw : List Part) : St :=
  { s with
    cells := s.cells.filter fun (w, p, h) => (hw.all fun (q, k) => Nat.ble (p + size w) q || Nat.ble (q + k) p) &&
      (match h with | .len _ => lengthsStay aw | _ => true)
    puts := s.puts.filter fun (j, o, _) => aw.all fun (k, o', n) => distinct P s j k || sep o (some 8) o' n
    held := s.held.filter fun (t, _) => stays P s hw aw t.a && stays P s hw aw t.b
    fresh := s.fresh.filter fun (j, o) => aw.all fun (k, o', n) => distinct P s j k || sep o (some 8) o' n }

def inHeap_ (hw : List (Nat × Nat)) : Bool := hw.all fun (q, k) => Nat.ble (q + k) input

/-- The writes miss what is watched. -/
def misses (P : Asked) (s : St) (aw : List Part) : Bool :=
  aw.all fun (j, o, n) => Nat.ble aOwner o && fitsIn o n && (s.no.contains j || P.fixed.all fun (o', n') => sep o n o' n')

/-- And the lamports and the reserve. -/
def spares (s : St) (aw : List Part) : Bool :=
  aw.all fun (j, o, n) => s.no.contains j || (sep o n aLamports (some 8) && sep o n resAt (some 8))

def write (P : Asked) (s : St) (hw : List (Nat × Nat)) (aw : List Part) : Option St :=
  if inHeap_ hw && misses P s aw && spares s aw && lengthsStay aw then some (s.after P hw aw) else none

/-- The words that say how much an instruction of the System program moves. -/
def amounts : List E := [at_ cAmount, at_ cNeed, at_ cForcedFee]

/-- The amount in the instruction that is laid out. -/
def paying : E := .ld .b8 (lit ixData) 4

/-- It is not zero. -/
def owing (s : St) : Bool := amounts.any fun e => s.held.contains (⟨.eq, paying, e⟩, true) && (s.held.contains (⟨.eq, e, .lit 0⟩, false) || s.held.contains (⟨.ne, e, .lit 0⟩, true))

/-- After an amount was written into the instruction. -/
def withAmount (s' : St) (w : MemWidth) (p : Nat) (v : E) : St :=
  if w = .b8 ∧ p = ixData + 4 ∧ v ∈ amounts then { s' with held := (⟨.eq, paying, v⟩, true) :: s'.held } else s'

/-- What is read where `v` was written. -/
def cellVal (s : St) (w : MemWidth) (v : E) : Option HV :=
  if w = .b8 then abs s v else match abs s v with
    | some (.lit u) => some (.low w u)
    | _ => none

def withPut (s' : St) (w : MemWidth) (j r : Nat) (h : Option HV) : St :=
  match h with
  | some h => if w = .b8 ∧ h.stable = true then { s' with puts := (j, r, h) :: s'.puts } else s'
  | none => s'

def biggest : E := .lit 0xffffffffffffffff
/-- Rent for the current vault layout. -/
def vaultRent : E := least (lit vaultV3Len)

/-- A write of the lamports or the reserve of the watched account, or of one that may be it. `x` is where the account begins. -/
def special (P : Asked) (s : St) (j : Nat) (x : E) (o : Nat) (v : E) : Option St :=
  let ld : E := .ld .b8 x o
  if misses P s [(j, o, some 8)] then
    let s' := s.after P [] [(j, o, some 8)]
    if o = aLamports then match v with
      | .bin .add l e => if l = ld ∧ s.held.contains (⟨.le, e, .bin .sub biggest ld⟩, true) then
          match s.lam with
          | .same | .up => some { s' with lam := .up }
          | _ => none
        else none
      | .bin .sub l e => if l = ld ∧ P.self = some j ∧ abs s e = some P.amt ∧ s.held.contains (⟨.le, e, ld⟩, true) ∧ s.lam = .same then
          let r : E := .ld .b8 x resAt
          some { s' with
            lam := .minus
            covered := s.zero || (s.held.contains (⟨.le, .bin .add vaultRent r, v⟩, true) && s.held.contains (⟨.le, vaultRent, .bin .sub biggest r⟩, true) &&
              decide (cellAt s.cells .b8 perByteAt = some .rent)) }
        else none
      | _ => none
    else if o = resAt ∧ P.self = some j ∧ s.res = .same then match v with
      | .bin .add l e => if l = ld ∧ abs s e = some P.amt ∧ s.held.contains (⟨.le, e, .bin .sub biggest ld⟩, true) then some { s' with res := .plus, covered := s.zero } else none
      | .bin .sub l e => if l = ld ∧ abs s e = some P.amt ∧ s.held.contains (⟨.le, e, ld⟩, true) then some { s' with res := .minus, covered := s.zero } else none
      | _ => none
    else none
  else none

def store (P : Asked) (s : St) (w : MemWidth) (x : E) (o : Nat) (v : E) : Option St :=
  match abs s x with
  | some (.lit p) => (write P s [(addr p o, size w)] []).map fun s' => withAmount (match cellVal s w v with
      | some h => { s' with cells := (w, addr p o, h) :: s'.cells }
      | none => s') w (addr p o) v
  | some (.ptr j q) =>
    if Nat.ble o farthest then
      let aw : List Part := [(j, q + o, some (size w))]
      match write P s [] aw with
      | some s' => some (withPut s' w j (q + o) (cellVal s w v))
      | none =>
        if w = .b8 ∧ q + o = aLen ∧ v = .lit 0 ∧ misses P s aw = true ∧ spares s aw = true then some (s.after P [] aw)
        else if w = .b8 ∧ q = 0 then special P s j x o v else none
    else none
  | some (.near j q n) => if Nat.ble o farthest then write P s [] [(j, q + o, some (n + size w))] else none
  | _ => none

/-! ## Tests -/

/-- The account at `x` is not the watched one. -/
def St.other (P : Asked) (s : St) (j : Nat) : Option St := if P.self = some j then none else some { s with no := j :: s.no }

def lookup (t : Test) : List (Test × Bool) → Option Bool
  | [] => none
  | (u, b) :: l => if u = t then some b else lookup t l

/-- How the test comes out, when that is known. -/
def truth (s : St) (t : Test) : Option Bool :=
  match lookup t s.held with
  | some b => some b
  | none => match abs s t.a, abs s t.b with
    | some (.lit u), some (.lit v) => some (evalJcc64 t.op u v)
    | _, _ => none

/-- The amount is found to be zero. -/
def learnZero (P : Asked) (s : St) (t : Test) (b : Bool) : St :=
  if b = true ∧ t.op = .eq ∧ abs s t.b = some (.lit 0) ∧ abs s t.a = some P.amt then { s with zero := true, covered := true } else s

/-- A word of the heap is found to have a bound. -/
def learnMost (s : St) (t : Test) (b : Bool) : St :=
  match t with
  | ⟨.le, .ld .b8 (.lit p) o, .lit n⟩ => if b = true ∧ cellAt s.cells .b8 (addr p o) = none ∧ Nat.ble (addr p o + 8) input = true then { s with cells := (.b8, addr p o, .most n.toNat) :: s.cells } else s
  | _ => s

def learnFact (s : St) (t : Test) (b : Bool) : St :=
  match abs s t.a, abs s t.b with
  | some x, some y => if b = true ∧ x.stable = true ∧ y.stable = true then { s with facts := (t.op, x, y) :: s.facts } else s
  | _, _ => s

/-- The test says that an amount is not zero. -/
def notNone (t : Test) (b : Bool) : Bool := decide (t.b = .lit 0) && decide (t.a ∈ amounts) && ((decide (t.op = .eq) && !b) || (decide (t.op = .ne) && b))

/-- The tests that a transfer or a bound may need. -/
def learnHeld (s : St) (t : Test) (b : Bool) : St := if (b = true ∧ (t.op = .le ∨ t.op = .lt)) ∨ notNone t b = true then { s with held := (t, b) :: s.held } else s

/-- Two pointers are not one. -/
def learnApart (P : Asked) (s : St) (t : Test) (b : Bool) : St :=
  match abs s t.a, abs s t.b with
  | some (.ptr j 0), some (.ptr k 0) => if b = true ∧ t.op = .ne then
      { s with apart := (j, k) :: s.apart, no := (if P.self = some j then [k] else []) ++ (if P.self = some k then [j] else []) ++ s.no } else s
  | _, _ => s

/-- An account has a word that the watched one has not. -/
def learnKnown (P : Asked) (s : St) (t : Test) (b : Bool) : Option St :=
  match t with
  | ⟨op, .ld .b8 x o, .lit v⟩ => match abs s x with
    | some (.ptr j q) => if Nat.ble o farthest && P.known.any (fun (r, u) => Nat.beq r (q + o) && evalJcc64 op u v != b) then s.other P j else some s
    | _ => some s
  | _ => some s

/-- After the test came out so; `none` when it cannot. -/
def learn (P : Asked) (s : St) (t : Test) (b : Bool) : Option St :=
  learnKnown P (learnApart P (learnHeld (learnFact (learnMost (learnZero P s t b) t b) t b) t b) t b) t b

/-! ## Two ways that come together -/

def Q.join (a b : Q) (za zb : Bool) : Option Q :=
  if a = b then some a else if za = true ∧ a = .same then some b else if zb = true ∧ b = .same then some a
  else if (a = .same ∨ a = .up) ∧ (b = .same ∨ b = .up) then some .up else none

def HV.join (a b : HV) : Option HV := if a = b then some a else match a, b with
  | .lit u, .lit v => some (.most (max u.toNat v.toNat))
  | .lit u, .most n | .most n, .lit u => some (.most (max u.toNat n))
  | .most m, .most n => some (.most (max m n))
  | _, _ => none

def St.join (s t : St) : Option St :=
  (Q.join s.res t.res s.zero t.zero).bind fun r => (Q.join s.lam t.lam s.zero t.zero).map fun l =>
    { cells := s.cells.filterMap fun (w, p, h) => (cellAt t.cells w p).bind fun h' => (h.join h').map fun h => (w, p, h)
      puts := s.puts.filter t.puts.contains
      held := s.held.filter t.held.contains
      facts := s.facts.filter fun x => t.facts.any fun y => decide (x = y)
      fresh := s.fresh.filter t.fresh.contains
      no := s.no.filter t.no.contains
      apart := s.apart.filter t.apart.contains
      toks := s.toks.filter t.toks.contains
      res := r
      lam := l
      zero := s.zero && t.zero
      covered := s.covered && t.covered }

/-- `some none` where neither way goes on, `none` where the scan has no answer. -/
def meet : Option (Option St) → Option (Option St) → Option (Option St)
  | some none, b => b
  | a, some none => a
  | some (some s), some (some t) => (s.join t).map some
  | _, _ => none

/-! ## Calls -/

/-- Which account place `i` of the instruction that is laid out names. -/
def named (s : St) (i : Nat) : Option Nat :=
  let look (p : Nat) := cellAt s.cells .b8 p
  match look (metasAt + 16 * i) with
  | some (.ptr j o) => if o = aKey ∧ look (infosAt + 56 * i) = some (.ptr j aKey) ∧ look (infosAt + 56 * i + 8) = some (.ptr j aLamports) ∧ look (infosAt + 56 * i + 16) = some (.len j) ∧
      look (infosAt + 56 * i + 24) = some (.ptr j aData) ∧ look (infosAt + 56 * i + 32) = some (.ptr j aOwner) then some j else none
  | _ => none

/-- The byte at `p`. -/
def flag (s : St) (p : Nat) (v : UInt64) : Bool := decide (cellAt s.cells .b1 p = some (.low .b1 v))

/-- The four instructions of a token program that the two programs give. -/
def tags : List UInt64 := [8, 12, 18, 21]

/-- What a token program may write of the account in place `i`. -/
def tokenPart (s : St) (i : Nat) : Option (List Part) :=
  (named s i).bind fun j => if flag s (metasAt + 16 * i + 8) 1 then some [(j, aLamports, some 8), (j, aData, none)]
    else if flag s (metasAt + 16 * i + 8) 0 then some [] else none

/-- The instruction that is laid out has some bytes of data. -/
def hasData (s : St) : Bool := match cellAt s.cells .b8 (ixAt + 32) with
  | some (.lit v) => decide (v ≠ 0)
  | _ => false

def invoked_ (P : Asked) (s : St) (args : List E) : Option St :=
  let look (p : Nat) := cellAt s.cells .b8 p
  match args with
  | [a, b, n, _, _] => match abs s n, look ixAt with
    | some (.lit N), some (.lit q) =>
      if a = lit ixAt ∧ b = lit infosAt ∧ look (ixAt + 8) = some (.lit (.ofNat metasAt)) ∧ look (ixAt + 16) = some (.lit N) ∧ look (ixAt + 24) = some (.lit (.ofNat ixData)) ∧ N.toNat ≤ 4 then
        let key (k : List UInt64) : Bool := (List.range 4).all fun j => decide (look (q.toNat + 8 * j) = some (.lit (k.getD j 0)))
        if key [0, 0, 0, 0] then
          if N = 2 ∧ cellAt s.cells .b4 ixData = some (.low .b4 2) ∧ look (ixAt + 32) = some (.lit 12) then
            -- A transfer.
            (named s 0).bind fun p => (named s 1).bind fun t =>
              if flag s (metasAt + 8) 1 && flag s (metasAt + 9) 1 && flag s (metasAt + 24) 1 && flag s (metasAt + 25) 0 && distinct P s p t && (s.no.contains p || (!P.ours && owing s)) then
                let aw : List Part := [(p, aLamports, some 8), (t, aLamports, some 8)]
                if s.no.contains t then
                  if s.no.contains p then write P s [(infosAt, 112)] aw else if misses P s aw then some (s.after P [(infosAt, 112)] aw) else none
                else if P.self = some t ∧ look (ixData + 4) = some P.amt ∧ s.lam = .same ∧ misses P s aw = true then
                  some { s.after P [(infosAt, 112)] aw with lam := .plus }
                else none
              else none
          else if cellAt s.cells .b4 ixData = some (.low .b4 13) ∧ look (ixAt + 32) = some (.lit 52) then
            (named s 0).bind fun t => ((look (ixData + 12)).bind HV.top).bind fun B =>
              if flag s (metasAt + 8) 1 && flag s (metasAt + 9) 1 && s.no.contains t && Nat.ble B growth then
                if N = 1 then
                  let aw : List Part := [(t, aOwner, some (48 + B))]
                  if misses P s aw then some (s.after P [(infosAt, 112)] aw) else none
                else if N = 2 then (named s 1).bind fun p =>
                  let aw : List Part := [(p, aLamports, some 8), (t, aOwner, some (48 + B))]
                  if flag s (metasAt + 24) 1 && flag s (metasAt + 25) 1 && distinct P s p t && (s.no.contains p || (!P.ours && owing s)) && misses P s aw then some (s.after P [(infosAt, 112)] aw) else none
                else none
              else none
          else none
        else if (tokenKeys_.any key && tags.any (flag s ixData)) && hasData s then
          ((List.range N.toNat).mapM (tokenPart s)).bind fun l => write P s [(infosAt, 56 * N.toNat)] l.flatten
        else none
      else none
    | _, _ => none
  | _ => none
where tokenKeys_ := Crossing.tokenKeys

def host (P : Asked) (s : St) (name : UInt32) (args : List E) : Option St :=
  if name = sysInvoke then invoked_ P s args
  else if name = sysMemset ∨ name = sysMemcpy then match args with
    | [d, _, n] => match abs s d with
      | some (.ptr j q) =>
        if q = aData ∧ abs s n = some (.len j) then write P s [] [(j, aData, none)]
        else (bound s n (abs s n)).bind fun k => write P s [] [(j, q, some k)]
      | _ => none
    | _ => none
  else (Stm.sys name args).foot.bind fun W => write P s W []

/-! ## Comparisons of whole keys -/

/-- The account that `x + o` is the owner of. -/
def ownerOf (s : St) (x : E) (o : Nat) : Option Nat := if o = aOwner then match abs s x with
  | some (.ptr j 0) => some j
  | _ => none else none

def lastRefusal : Stm → Nat
  | .unless _ b => lastRefusal b
  | .refuse r => r
  | _ => 0

/-- The words that a text names a token program's account by. -/
def tokenNames : List E := [acct 5, acct 6, acct 7, at_ cTokProg]

/-- The statement names the program of account `j` as one of the two token programs. -/
def namesToken (s : St) (b : Stm) : Option Nat := match b with
  | .seq (.seq (.st ..) _) (.unless _ (.refuse r)) => tokenNames.findSome? fun e =>
    if b = identifyTokenProgram r e then match abs s e with
      | some (.ptr j 0) => some j
      | _ => none else none
  | _ => none

/-- An account whose owner is found to be another than the watched account's: this statement compares four words. -/
def alien (P : Asked) (s : St) (b : Stm) : Option Nat := match b with
  | .seq (.unless ⟨.eq, .ld .b8 x ox, .ld .b8 y oy⟩ (.refuse r)) _ =>
    if P.ours then none else (ownerOf s x ox).bind fun j => if b = same r 32 x y ox oy then match abs s y with
      | some .prog => if oy = 0 then some j else none
      | some (.ptr k 0) => if oy = aKey ∧ s.toks.contains k = true then some j else none
      | _ => none else none
  | .seq (.unless ⟨.eq, .ld .b8 x ox, .lit 0⟩ (.refuse r)) _ =>
    if P.ours then none else (ownerOf s x ox).bind fun j => if b = allZero r 32 x ox then some j else none
  | .unless ⟨.ne, .ld .b8 x ox, .ld .b8 y oy⟩ _ =>
    if P.ours then (ownerOf s x ox).bind fun j => if b = differ (lastRefusal b) 32 x y ox oy ∧ abs s y = some .prog ∧ oy = 0 then some j else none else none
  | _ => none

/-- A sequence that is taken as one step. -/
def whole (P : Asked) (s : St) (b : Stm) : Option (Option St) :=
  match alien P s b with
  | some j => some (s.other P j)
  | none =>
    if b = Vault.rent then (b.foot.bind fun W => write P s W []).map fun s' => some { s' with cells := (.b8, perByteAt, .rent) :: s'.cells }
    else if P.ours then none else (namesToken s b).bind fun j => (write P s [(cWhich, 8)] []).map fun s' => some { s' with toks := j :: s'.toks }

/-- On from a state that may not be come to. -/
def on (r : Option (Option St)) (f : St → Option (Option St)) : Option (Option St) := r.bind fun
  | none => some none
  | some s => f s

/-- Both ways of a test, or the one that it takes. -/
def ways (P : Asked) (s : St) (t : Test) (f g : St → Option (Option St)) : Option (Option St) :=
  match truth s t with
  | some true => f s
  | some false => g s
  | none => meet (on (some (learn P s t true)) f) (on (some (learn P s t false)) g)

/-- `createF` asks for lamports with two accounts, or for none with one. The rest is gone through for each. -/
def parts (b : Stm) : Bool := decide (b = put createF.cMetas 1)

/-- The state after the statement: `some none` where it does not end, `none` where there is no answer. -/
def scan (P : Asked) : Stm → St → Option (Option St)
  | .skip, s => some (some s)
  | .refuse _, _ => some none
  | .call _, _ | .raw _, _ => none
  | .st w x o v, s => (store P s w x o v).map some
  | .sys name args, s => (host P s name args).map some
  | .ask name args out, s =>
    if name = sysGetReturnData ∧ args = [lit cRetBuf, 8, lit cRetProg] ∧ out = cRetLen then (write P s [(cRetBuf, 8), (cRetProg, 32), (cRetLen, 8)] []).map some else none
  | .seq a k, s => match whole P s (.seq a k) with
    | some r => some r
    | none => match a with
      | .unless t b => if parts b then ways P s t (scan P k) (fun s => on (scan P b s) (scan P k)) else on (scan P (.unless t b) s) (scan P k)
      | a => on (scan P a s) (scan P k)
  | .unless t b, s => match whole P s (.unless t b) with
    | some r => some r
    | none => ways P s t (fun s => some (some s)) (scan P b)
  | .ite t a b, s => ways P s t (scan P a) (scan P b)
  | .loop b t, s => ((Stm.loop b t).foot.bind fun W => write P s W []).map some

/-- What the walk of the accounts leaves in the heap. -/
def begins (P : Asked) : St :=
  { cells := (.b8, countAt, .lit (.ofNat P.c)) :: (.b8, dataAt, .data 0) :: (.b8, idAt, .prog) :: (List.range P.c).map fun j => (.b8, table + 8 * j, .ptr j 0)
    held := P.held, fresh := P.fresh, no := P.no }

/-- The owner and the words that are known are among what is not to be written, and there is room for all of it. -/
def Asked.sound (P : Asked) : Bool :=
  let has (o : Nat) (n : Nat) : Bool := P.fixed.any fun (o', n') => Nat.ble o' o && match n' with | some k => Nat.ble (o + n) (o' + k) | none => true
  P.amt.stable && has aOwner 32 && has aLen 8 && (P.known.all fun (o, _) => has o 8 && Nat.ble (o + 8) least_) && (P.fixed.all fun (o, n) => fitsIn o n) && Nat.ble P.c 32 && P.fresh.all fun (j, o) => Nat.blt j P.c && Nat.ble (o + 8) least_

/-- Every end of the handler is as `ok` says. The functions it calls are written out. -/
def ends (P : Asked) (fs : List Stm) (body : Stm) (ok : St → Bool) : Bool :=
  P.sound && match (body.inl (fun _ => false) fs 2).bind fun b => scan P b (begins P) with
    | some (some s) => ok s
    | some none => true
    | none => false

end SolanaLift.Vault.AccountScan

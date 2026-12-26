-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.SettleAccepted
import SolanaLift.Vault.Begun

/-!
# A batch settles by one transaction of whoever has its check

`Due` is what a settler reads off the chain and puts into its transaction, and `anyone_settles` that the transaction is then taken: it is one more step of the program's life, after which the vault's books are those of a port that one
settlement of the model led to. Nobody else signs, and nothing that others did to the vault's accounts before is among the premises but what is on the chain: how many entries there are, and the records of two of them, which nobody
can close or change before a batch has taken them. It is said of one batch, for that is enough: batches that come at once go no further than they would one by one.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life Settle
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

section
variable {S₀ S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked} {I : Dg} {Vs : Dg → Prop} {W : World} {ns : List Passed} {data : List UInt8} {h : SyscallHandler}

/-- **What is due is taken**: of the memory `g` that `SETTLE` begins with, its accounts at `A` and its data at `D`, for the port `P`, that account 7 is a finished check of the header's batch, which goes on from the vault as it is, takes in
entries up to the number `ib` with what they bring, leaves none behind that has waited too long, and pays no more than what was taken in. -/
structure Due (S : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked) (P : Port) (Bs : List (List Exit)) (more now : Nat) (per : UInt64) (g : GuestMem) (A : Nat → Nat) (D : Nat) (es : List Exit) (ib : UInt64) : Prop where
  header : GoesOn g (A 1) D
  batch : HeaderOf K g (A 1) D es
  check : Finished K (progOf g D 443) g (A 7) (A 1) D es
  inbox : wd g (D + hInbox) = some ib
  on : P.v.inbox ≤ ib.toNat
  resolved : ∃ x, dw g (A 1) vResolved = some x ∧ ib.toNat ≤ x.toNat
  last : P.v.inbox < ib.toNat → EntryHere S K Q (progOf g D 443) (keyOf_ g A 1) P Bs ⟨g, A 3⟩ (ib.toNat - 1) ∧ SameBytes g 32 (A 3 + (aData + dChain)) (D + hChain)
  none_ : ib.toNat = P.v.inbox → SameBytes g 32 (D + hChain) (A 1 + (aData + vInboxChain))
  left : ib.toNat < P.v.deposits.length → EntryHere S K Q (progOf g D 443) (keyOf_ g A 1) P Bs ⟨g, A 4⟩ ib.toNat ∧ ∀ u, P.sent[ib.toNat]? = some u → now ≤ u + P.window + more
  covers : amt P.v.exits + amt (Life.flows es) ≤ amt (P.v.deposits.take ib.toNat)
  sys : ∀ j, j < 4 → wd g (A 6 + (aKey + 8 * j)) = some 0
  others : Others A
  make : amt (Life.flows es) ≠ 0 → MakesBatch S Q (progOf g D 443) (keyOf_ g A 1) Bs.length g A per

/-- Exactly the settler signs. Repeated account references add no signer. -/
structure SoleSettler (ns : List Passed) (who : Dg) : Prop where
  first : ∃ w, ns[0]? = some (.new who true w)
  only : ∀ j k w, ns[j]? = some (.new k true w) → j = 0 ∧ k = who

/-- Account order for a checked settlement. Slot four can repeat the entry
from slot three. The only signer, the vault and the batch account may write. -/
def settleSlots (who vault batch last next sysvar proof : Dg) : List Passed :=
  [.new who true true, .new vault false true, .new batch false true, .new last false false,
    open Classical in if next = last then .again 3 else .new next false false,
    .new sysvar false false, .new Dg.zero false false, .new proof false false]

theorem settleSlots_signer (who vault batch last next sysvar proof : Dg) :
    SoleSettler (settleSlots who vault batch last next sysvar proof) who := by
  refine ⟨⟨true, rfl⟩, ?_⟩
  intro j k w e
  unfold settleSlots at e
  match j, e with
  | 0, e => cases e; exact ⟨rfl, rfl⟩
  | 1, e | 2, e | 3, e | 5, e | 6, e | 7, e => cases e
  | 4, e => split at e <;> cases e
  | j + 8, e => simp at e

/-- Each slot occupies at least eight bytes, even a repeated account. -/
theorem slotAt_strict {i j : Nat} (lt : i < j) (hj : j ≤ ns.length) :
    slotAt W ns i < slotAt W ns j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := List.getElem?_eq_getElem (show j < ns.length by omega)
    rw [place_next h]
    have pos : ∀ x, 0 < (slotBytes W x).length := by
      intro x
      cases x with
      | again => exact Nat.zero_lt_succ _
      | new => simp only [slotBytes, accBytes_length, stride]; omega
    have := pos (ns[j]'(by omega))
    by_cases e : i = j
    · subst i; omega
    · have := ih (by omega) (by omega); omega

/-- In the canonical settlement only the last consumed and the first
remaining entry can use the same physical account. -/
theorem settleSlots_others (W : World) (who vault batch last next sysvar proof : Dg) :
    Others (headOf W (settleSlots who vault batch last next sysvar proof)) := by
  let xs := settleSlots who vault batch last next sysvar proof
  have len : xs.length = 8 := rfl
  have head : ∀ i, i < 8 → ∃ j, j < 8 ∧ (j = i ∨ i = 4 ∧ j = 3) ∧ headOf W xs i = slotAt W xs j := by
    intro i hi
    unfold headOf
    split
    · rename_i j hj
      have h : i = 4 ∧ j = 3 := by
        unfold xs settleSlots at hj
        match i, hj with
        | 4, hj => split at hj <;> cases hj; exact ⟨rfl, rfl⟩
        | 0, hj | 1, hj | 2, hj | 3, hj | 5, hj | 6, hj | 7, hj => cases hj
        | i + 8, _ => omega
      exact ⟨j, by omega, .inr h, rfl⟩
    · exact ⟨i, hi, .inl rfl, rfl⟩
  intro i hi j hj ne no rev eq
  have small : ∀ k ∈ KA, k < 8 := by decide
  obtain ⟨p, hp, ep, h1⟩ := head i (small _ hi)
  obtain ⟨q, hq, eq', h2⟩ := head j (small _ hj)
  have same : slotAt W xs p = slotAt W xs q := h1.symm.trans (eq.trans h2)
  rcases Nat.lt_trichotomy p q with lt | e | lt
  · exact (Nat.ne_of_lt (slotAt_strict (W := W) lt (by omega : q ≤ xs.length))) same
  · omega
  · exact (Nat.ne_of_lt (slotAt_strict (W := W) lt (by omega : p ≤ xs.length))) same.symm

namespace Settle
variable {g0 g : GuestMem} {A L : Nat → Nat} {D : Nat}

/-- The last partial word of a field stops at its boundary. -/
theorem piece_fits {n : Nat} {x : MemWidth × Nat} (h : x ∈ pieces n) : x.2 + size x.1 ≤ n := by
  simp only [pieces, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    simp only [size]; omega
  all_goals
    split at h
    · cases List.mem_singleton.mp h
      simp only [size]; omega
    · cases h

theorem piece_readable {a n : Nat} (r : Readable g (.ofNat a) n) {x : MemWidth × Nat}
    (hx : x ∈ pieces n) : Readable g (.ofNat (a + x.2)) (size x.1) := by
  intro k hk
  have := piece_fits hx
  have h := r (x.2 + k) (by omega)
  rwa [ofNat_add, ← Nat.add_assoc, ← ofNat_add] at h

/-- A byte comparison implies every word comparison made by the handler. -/
theorem same_of_bytes (F : Flat g) {n a b : Nat} (ra : Readable g (.ofNat a) n)
    (rb : Readable g (.ofNat b) n) (eq : bytesAt g (.ofNat a) n = bytesAt g (.ofNat b) n) :
    SameBytes g n a b := by
  intro x hx
  rw [load_word F (piece_readable ra hx), load_word F (piece_readable rb hx)]
  refine congrArg some (wordOf_two fun k hk => ?_)
  have := piece_fits hx
  have h := congrArg (fun bs : List UInt8 => bs[x.2 + k]?) eq
  simp only [bytesAt, List.getElem?_map, List.getElem?_range (show x.2 + k < n by omega),
    Option.map_some, Option.some.injEq, ofNat_add, Nat.add_assoc] at h ⊢
  exact h

/-- Require readable zero padding, including any partial word at the end. -/
theorem zero_of_bytes (F : Flat g) {n a : Nat} (r : Readable g (.ofNat a) n)
    (z : bytesAt g (.ofNat a) n = List.replicate n 0) : ZeroBytes g n a := by
  intro x hx
  rw [load_word F (piece_readable r hx)]
  refine congrArg some ((wordOf_congr (b' := fun _ => 0) fun k hk => ?_).trans ?_)
  · have := piece_fits hx
    have h := congrArg (fun bs : List UInt8 => bs[x.2 + k]?) z
    have lt : x.2 + k < n := by omega
    simp only [bytesAt, List.getElem?_map, List.getElem?_range lt, Option.map_some, List.getElem?_replicate,
      ite_eq_left lt, Option.some.injEq, ofNat_add, Nat.add_assoc] at h ⊢
    exact h
  · cases x.1 <;> simp only [wordOf] <;> decide

/-- The ledger key, current epoch, cursor, state, consensus tip and previous
batch digest bind a serialized header to this vault. All reads are bounded
by the account walk, including the two short suffixes of the state fields. -/
theorem goesOn_of_header (B : Began g0 g 8 A L D 443) (W : Whole g D 443)
    (ledger : dgOf g (.ofNat (D + hInstance)) = keyOf_ g A 1)
    (epoch : wAt g (.ofNat (D + hEpoch)) = wAt g (.ofNat (A 1 + (aData + vCommittee))))
    (seq : wAt g (.ofNat (D + hSeq)) = wAt g (.ofNat (A 1 + (aData + vSeq))))
    (pre : bytesAt g (.ofNat (D + hPre)) 50 = bytesAt g (.ofNat (A 1 + (aData + vState))) 50)
    (tip : bytesAt g (.ofNat (D + hTip)) 38 = bytesAt g (.ofNat (A 1 + (aData + vTip))) 38)
    (trail : dgOf g (.ofNat (D + hTrail)) = dgOf g (.ofNat (A 1 + (aData + vLastBatch))))
    (zoda : bytesAt g (.ofNat (D + hZoda)) 144 = List.replicate 144 0)
    (post : bytesAt g (.ofNat (D + (hPost + 32))) 18 = List.replicate 18 0)
    (before : bytesAt g (.ofNat (A 1 + (aData + (vState + 32)))) 18 = List.replicate 18 0) :
    GoesOn g (A 1) D := by
  obtain ⟨y, hy⟩ := W.input
  obtain ⟨lo, room, high⟩ := B.small (i := 1) (by decide)
  have instr : ∀ {off n : Nat}, off + n ≤ 443 → Readable g (.ofNat (D + off)) n := by
    intro off n fit
    exact below_readable B.flat hy (by omega) (by omega) (.inl (by omega))
  have vault : ∀ {off n : Nat}, off + n ≤ aData + growth → Readable g (.ofNat (A 1 + off)) n := by
    intro off n fit
    exact below_readable B.flat hy (by omega) (by omega) (.inl (by omega))
  refine ⟨same_of_bytes B.flat (instr (by decide)) (vault (by decide)) ?_,
    same_of_bytes B.flat (instr (by decide)) (vault (by decide)) ?_,
    same_of_bytes B.flat (instr (by decide)) (vault (by decide)) ?_,
    same_of_bytes B.flat (instr (by decide)) (vault (by decide)) pre,
    same_of_bytes B.flat (instr (by decide)) (vault (by decide)) tip,
    same_of_bytes B.flat (vault (by decide)) (instr (by decide)) ?_,
    zero_of_bytes B.flat (instr (by decide)) zoda,
    zero_of_bytes B.flat (instr (by decide)) post,
    zero_of_bytes B.flat (vault (by decide)) before⟩
  · rw [bytes_dg, bytes_dg, ledger]
  · rw [bytes_word, bytes_word, epoch]
  · rw [bytes_word, bytes_word, seq]
  · rw [bytes_dg, bytes_dg, trail]

end Settle

/-- Construct the settler's obligations from the active vault's books. The
caller identifies the boundary addresses and the chain digest. Ownership
and contents of both boundary records follow from the walked accounts.
This also covers an unchanged inbox, and an empty unresolved suffix. -/
theorem due_of_records {g : GuestMem} {D : Nat} {P : Port} {Bs : List (List Exit)}
    {A : Nat → Nat} {more now : Nat} {per ib : UInt64} {es : List Exit}
    {who vault batch last next sysvar proof : Dg}
    (layout : A = headOf W (settleSlots who vault batch last next sysvar proof))
    (right : Right S K Q g g 8 A D 443 1 P Bs) (seat : Seat more P Bs g (A 1))
    (kept : Kept' P.v) (live : P.v.frozen = false)
    (header : GoesOn g (A 1) D) (of : HeaderOf K g (A 1) D es)
    (check : Finished K (progOf g D 443) g (A 7) (A 1) D es)
    (inbox : wd g (D + hInbox) = some ib) (on : P.v.inbox ≤ ib.toNat)
    (resolved : ∀ x, dw g (A 1) vResolved = some x → ib.toNat ≤ x.toNat)
    (taken : P.v.inbox < ib.toNat →
      At S Q (progOf g D 443) (keyOf_ g A 1) .entry (ib.toNat - 1) (keyOf_ g A 3) ∧
      SameBytes g 32 (A 3 + (aData + dChain)) (D + hChain))
    (same : ib.toNat = P.v.inbox → SameBytes g 32 (D + hChain) (A 1 + (aData + vInboxChain)))
    (remaining : ib.toNat < P.v.deposits.length →
      At S Q (progOf g D 443) (keyOf_ g A 1) .entry ib.toNat (keyOf_ g A 4) ∧
      ∀ u, P.sent[ib.toNat]? = some u → now ≤ u + P.window + more)
    (covers : amt P.v.exits + amt (Life.flows es) ≤ amt (P.v.deposits.take ib.toNat))
    (sys : ∀ j, j < 4 → wd g (A 6 + (aKey + 8 * j)) = some 0)
    (make : amt (Life.flows es) ≠ 0 → MakesBatch S Q (progOf g D 443) (keyOf_ g A 1) Bs.length g A per) :
    Due S K Q P Bs more now per g A D es ib := by
  obtain ⟨x, hx, bound⟩ := seat.resolved
  have fits := resolved x hx
  have entry : ∀ j, j < 8 → ∀ i, P.v.inbox ≤ i → i < P.v.deposits.length →
      At S Q (progOf g D 443) (keyOf_ g A 1) .entry i (keyOf_ g A j) →
      EntryHere S K Q (progOf g D 443) (keyOf_ g A 1) P Bs ⟨g, A j⟩ i := by
    intro j hj i lo hi addr
    have recd := right j hj
    refine ⟨addr, ?_, recd⟩
    apply Classical.byContradiction
    intro no
    rcases (recd.unsaid addr no).2 hi with past | paid
    · omega
    · rw [(kept.live live).1] at paid
      cases paid
  refine ⟨header, of, check, inbox, on, ⟨x, hx, fits⟩, ?_, same, ?_, covers, sys, ?_, make⟩
  · intro lt
    obtain ⟨addr, chain⟩ := taken lt
    exact ⟨entry 3 (by decide) _ (by omega) (by omega) addr, chain⟩
  · intro lt
    obtain ⟨addr, time⟩ := remaining lt
    exact ⟨entry 4 (by decide) _ on lt addr, time⟩
  · rw [layout]
    exact settleSlots_others W who vault batch last next sysvar proof

/-- The serialized signer flag is set at slot zero. Any flagged account,
including a duplicate, has the same key as that slot. -/
structure SettlerSigned (m : GuestMem) (A : Nat → Nat) (c : Nat) (who : Dg) : Prop where
  key : keyOf_ m A 0 = who
  first : m.load .b1 (.ofNat (A 0 + aSigner)) = some 1
  only : ∀ i, i < c → m.load .b1 (.ofNat (A i + aSigner)) = some 1 → keyOf_ m A i = who

theorem SoleSettler.signed {m : GuestMem} {who : Dg}
    (one : SoleSettler ns who) (N : Allowed W ns) (d : data.length < 2 ^ 20)
    (B : Begins W I ns data m) : SettlerSigned m (headOf W ns) ns.length who := by
  obtain ⟨w, first⟩ := one.first
  refine ⟨(began_new N d B first).2.1, (began_flags N d B first).1, ?_⟩
  intro i hi flag
  obtain ⟨j, x, s, w', hj, _, key, sh, _⟩ := began_shows N d B hi
  cases s with
  | true => exact key.trans (one.only j x w' hj).2
  | false => exact absurd (Option.some.inj (sh.signs.symm.trans flag)) (by decide)

#tooth tooth_second_settler :
    ∀ {ns : List Passed} {who k : Dg} {w : Bool} {j : Nat}, j ≠ 0 →
      ns[j]? = some (.new k true w) → ¬ SoleSettler ns who :=
  fun nonzero extra only => nonzero (only.only _ _ _ extra).1

/-- The settlement of one checked batch has no intermediate sequence numbers. -/
theorem Due.step {m u : GuestMem} {A : Nat → Nat} {D l : Nat} {P : Port} {Bs : List (List Exit)}
    {rent more now : Nat} {per ib : UInt64} {es : List Exit} {Nt : Native Unit} {V : Dg}
    (due : Due S K Q P Bs more now per m A D es ib)
    (seat : Seat more P Bs m (A 1))
    (leaves : Settle.Leaves_ turbo Nt V S (WasTold K) K Q m u 8 A D l P Bs rent more now es) :
    let P' := settledPort P ib.toNat es (dgOf m (.ofNat (D + hPost))) now
    Acts turbo Q Nt V now (patient P more) [] (patient P' more) ∧ Mine P' ∧ Held P' rent u (A 1) ∧
      Seat more P' (Bs ++ [es]) u (A 1) ∧ TagSame m u ∧ Right S K Q m u 8 A D l 1 P' (Bs ++ [es]) ∧
      Beside S K Q m 8 A D l 1 P P' Bs (Bs ++ [es]) ∧ Foot S Q (WasTold K) m u 8 A D l 1 := by
  obtain ⟨i, q, n, hi, hq, hn, rest⟩ := leaves
  obtain ⟨x, hx, len⟩ := seat.seq
  obtain rfl := Option.some.inj (hi.symm.trans due.inbox)
  obtain rfl := Option.some.inj (hq.symm.trans (same_word due.header.seq hx))
  obtain rfl : n = 0 := by omega
  exact rest

/-- Walking the accounts cannot alter the post-root of the serialized header. -/
theorem Began.input_post {g m : GuestMem} {c D l : Nat} {A L : Nat → Nat}
    (B : Began g m c A L D l) :
    dgOf m (.ofNat (D + hPost)) = dgOf g (.ofNat (D + hPost)) := by
  have h0 : heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have off : hPost = 99 := rfl
  have := B.walked.low
  have := B.walked.high
  exact B.kept.dg (fun y hy => by cases List.mem_singleton.1 hy; rw [lit_toNat (by omega)]; simp only; omega)
    (by rw [lit_toNat (by omega)]; omega)

/-- **Whoever holds a finished check of the next batch that takes what is due settles it**, by one transaction that nobody else signs. The new books append precisely this batch and carry the header's root and inbox. -/
theorem anyone_settles {out : Assembled} (b : build = .ok out) (names : Names S₀ Q I Vs) {Nt : Native Unit} {rs : List Past_} {clock now : Nat} (life : Life S₀ K Q I Vs out rs clock W)
    (st : Stands S₀ (WasTold K) K Q Nt I Vs rs.length clock W) (on : clock ≤ now) (host : Host S₀ S K I h now) (Sv : Serves S) (Py : Pays S I) {rate years : UInt64} (Rn : Rents S rate years)
    {V : Dg} {s' w' : Bool} (N : Allowed W ns) (eight : ns.length = 8) (len : data.length = 443) (op : data[0]? = some (.ofNat Settle.opSettle)) (here : ns[1]? = some (Passed.new V s' w')) (iv : IsVault (W V) I)
    {P : Port} {Bs : List (List Exit)} {rent more slot : Nat} (le : slot ≤ clock) (since : Since turbo Q Nt V slot (Settle.patient P more)) (early : Early rs.length clock P) (bk : BooksOf S₀ K Q I W V P Bs rent more)
    (live : P.v.frozen = false) (numbers : Bs.length + 1 < 2 ^ 64) (alone : ∀ {m : GuestMem}, Begins W I ns data m → m.load .b1 (.ofNat (headOf W ns 1 + (aData + vEntries))) = some 1) {es : List Exit} {ib : UInt64}
    (due : ∀ {m : GuestMem}, Begins W I ns data m → Due S K Q P Bs more now (perByte rate years) m (headOf W ns) (dataOf W ns) es ib) {who : Dg}
    (signer : SoleSettler ns who) (quiet : Nowhere S₀ Q I Vs who)
    (free : ∀ (j : Nat) k s w, ns[j]? = some (Passed.new k s w) → (W k).nobodys → Nowhere S₀ Q I Vs k ∨ j = 2 ∧ amt (Life.flows es) ≠ 0 ∧ ∀ U, Vs U → ∀ (t : Kind) (n : Nat), At S₀ Q I U t n k → t = .batch)
    (heard : Heard S Q (inputOf W I ns data)) {vm : VmState} (En : Entry vm) (hm : vm.mem = inputOf W I ns data) {k : Nat} (pays : Affords out.prog h k vm) :
    ∃ g' m, Begins W I ns data m ∧ Thru S 1 Settle.settle m g' ∧ SettlerSigned m (headOf W ns) ns.length who ∧
      BatchWritten es g' (headOf W ns 2) ∧
      Life S₀ K Q I Vs out (⟨W, afterOf W ns g', now, S, inputOf W I ns data⟩ :: rs) now (afterOf W ns g') ∧
      Stands S₀ (WasTold K) K Q Nt I Vs (rs.length + 1) now (afterOf W ns g') ∧ IsVault (afterOf W ns g' V) I ∧
      let P' := settledPort P ib.toNat es (dgOf (inputOf W I ns data) (.ofNat (dataOf W ns + hPost))) now
      Acts turbo Q Nt V now (patient P more) [] (patient P' more) ∧
      (∃ rent', BooksOf S₀ K Q I (afterOf W ns g') V P' (Bs ++ [es]) rent' more) ∧
      Since turbo Q Nt V now (patient P' more) ∧ Early (rs.length + 1) now P' := by
  have T := host.tidy; have Y := host.system
  have d : data.length < 2 ^ 20 := by omega
  have run : ∀ {m : GuestMem}, Begins W I ns data m → Whole m (dataOf W ns) data.length →
      ∃ g', Thru S 1 Settle.settle m g' ∧ Ends m g' ∧ BatchWritten es g' (headOf W ns 2) := fun {m} B Wm => by
    have prog := began_prog N d B
    obtain ⟨-, k1, l1, b1⟩ := began_new N d B here
    have B' : Began (inputOf W I ns data) m 8 (headOf W ns) (lenOf W ns) (dataOf W ns) 443 := by have := B; unfold Begins at this; rwa [len, eight] at this
    rw [len] at Wm prog
    obtain ⟨z, hz, -⟩ := bk.held.lamports
    obtain ⟨r1, -, held⟩ := bk.held.like (st.sound _) (began_sound B' (i := 1) (by decide)) l1 iv.len ⟨z, z, hz, b1.trans hz, Nat.le_refl _⟩
    have u := due B
    exact settle_accepted Sv (by rw [show progOf m _ 443 = I from prog]; exact Py) Rn T Y host.hashes host.clock B' Wm (by rw [show progOf m _ 443 = I from prog]; exact IsVault.ours Wm B' (by decide) (iv.like l1)) held
      (bk.seat.like l1 iv.len) live (alone B) numbers u.header u.batch u.check u.inbox u.on u.resolved u.last u.none_ u.left u.covers (signer.signed N d B).first u.sys u.others u.make
  let post := fun m => settledPort P ib.toNat es (dgOf m (.ofNat (dataOf W ns + hPost))) now
  have signs : ∀ (j : Nat) k w, ns[j]? = some (Passed.new k true w) → Nowhere S₀ Q I Vs k :=
    fun j k w h => by rw [(signer.only j k w h).2]; exact quiet
  obtain ⟨g', m, B, Wm, t, _, result⟩ := one_more_using b names life st on host N d (op := Settle.opSettle) (v := 1) (s := Settle.settle)
    (C := fun _ _ _ _ _ => False) (by decide +kernel) (fun _ => by omega) op here iv signs heard (fun {m u} B Wm wk lv i hi no _ U hU t n a => by
      obtain ⟨j, x, s, w, h1, h2, h3, sh, fu⟩ := began_shows N d B hi
      rw [h3] at a
      rcases free j x s w h1 ((sh.like B.flat fu).1.nobodys_.1 no) with f | ⟨rfl, some_, f⟩
      · exact absurd a ((f U hU).2 t n)
      · obtain rfl := f U hU t n a
        obtain ⟨g', t', -, w'⟩ := run B Wm
        obtain rfl := left_by N d (op := Settle.opSettle) (s := Settle.settle) (by decide +kernel) op B wk t' lv
        have e2 : headOf W ns 2 = slotAt W ns 2 := by unfold headOf; rw [h1]
        rw [h2, ← e2]; exact (w'.of_paying ((exits_pay_iff es).1 some_)).1)
    (fun B Wm => by obtain ⟨g', t, E, -⟩ := run B Wm; exact ⟨g', t, E⟩) En hm pays le since early bk
    (fun m P' Bs' ps => P' = post m ∧ Bs' = Bs ++ [es] ∧ ps = [] ∧ Acts turbo Q Nt V now (patient P more) ps (patient P' more))
    (fun h => .inr h.2.2.2) (by
      intro m u n r B eval
      dsimp only
      intro setting _ tx held seat right
      have source : BatchSource K m ns.length (headOf W ns) (dataOf W ns) es :=
        .inr ⟨eight, (due B).check.told⟩
      have all := (settle_run T Y host.hashes (Tx := WasTold K) (fun _ h => h) B eval setting tx
        (fun seven => by omega) host.clock since bk.mine held seat right).2 es source
      rw [eight] at all
      obtain ⟨act, rest⟩ := (due B).step seat all
      refine .inr ⟨post m, Bs ++ [es], [], ⟨rfl, rfl, rfl, act⟩, ?_⟩
      rw [eight]
      exact rest)
  obtain ⟨next, still, stays, P', Bs', rent', ps, ⟨rfl, rfl, rfl, act⟩, books, _⟩ := result.resolve_left id
  obtain ⟨g2, t2, _, written⟩ := run B Wm
  obtain ⟨_, ev⟩ := t2.ok
  have sameRun := t.one ev
  subst g2
  refine ⟨g', m, B, t, signer.signed N d B, written, next, still, stays, ?_⟩
  rw [← B.input_post]
  exact ⟨act, ⟨rent', books⟩, .then_ now (Nat.le_trans le on) since act, early.acts on act⟩
end
#assert_std_axioms slotAt_strict settleSlots_others Settle.piece_fits Settle.goesOn_of_header due_of_records
#assert_std_axioms settleSlots_signer SoleSettler.signed tooth_second_settler Due.step Began.input_post anyone_settles
end SolanaLift.Vault

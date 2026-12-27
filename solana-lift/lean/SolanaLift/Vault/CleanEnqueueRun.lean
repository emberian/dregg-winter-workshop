-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanEnqueueChain

/-!
# OP_ENQUEUE writes the link of the record it creates

Split the handler at its second Keccak call. Check the input of that call
on the actual memory of the run and track its result through the remaining
copies. Token-2022 can change the recorded amount before this call.
-/

namespace SolanaLift.Vault.Clean.Inbox
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit OrderFill
open PanZk.Zkvm.SolanaSquared.Book (Dg Record linked kLink keccakF24 w64)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def atRecord (g : GuestMem) (a : Nat) : Record :=
  let w := fun o => (wAt g (.ofNat (a + (aData + o)))).toBitVec
  let dg := fun o => dgOf g (.ofNat (a + (aData + o)))
  ⟨w inSeq, w inPostedSlot, dg inMint, w inAmount, dg inRefundTo, dg inL2Recipient, w inKindAndDecimals, dg inPayloadHash⟩

def bodyBytes (r : Record) : List UInt8 :=
  leB 8 ⟨r.seq⟩ ++ leB 8 ⟨r.posted⟩ ++ dgB r.mint ++ leB 8 ⟨r.amount⟩ ++
  dgB r.refund ++ dgB r.recipient ++ leB 8 ⟨r.kindDec⟩ ++ dgB r.payload

/-- The only byte/word hash agreement used for inboxes. -/
def Compatible (K : List UInt8 → Nat → UInt64) : Prop :=
  ∀ p r, K4 K (tagB "SSQILNK1" ++ dgB p ++ bodyBytes r) = kLink keccakF24 p r

theorem layout (g : GuestMem) (a : Nat) :
    bytesAt g (.ofNat (a + (aData + 8))) 160 = bodyBytes (atRecord g a) := by
  rw [show (160 : Nat) = 8 + 8 + 32 + 8 + 32 + 32 + 8 + 32 from rfl, bytes_add, bytes_add, bytes_add,
    bytes_add, bytes_add, bytes_add, bytes_add, bytes_word, bytes_word, bytes_dg, bytes_word,
    bytes_dg, bytes_dg, bytes_word, bytes_dg]
  simp only [ofNat_add, Nat.add_assoc]
  rfl

def fields := (List.range 20).map fun j => aData + 8 + 8 * j
def roots := (List.range 4).map fun j => aData + v3InboxChain + 8 * j

private def args := [(lit (nameAt 0), (8 : E)), (acct 1 + lit (aData + v3InboxChain), 32),
  (acct 2 + lit (aData + 8), 160)]
private def linkCall := hash (lit cDigest2) args
private def prepare := enqueue.list.takeWhile (fun s => s != putName 0 "SSQILNK1")
private def finish := enqueue.list.drop (prepare.length + 2)

private theorem text : enqueue = Stm.all (prepare ++ putName 0 "SSQILNK1" :: linkCall :: finish) := by decide +kernel

variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g m u : GuestMem}
  {A L : Nat → Nat} {n d c D l : Nat}

private theorem hash_link (H : Hashes S K) (T : Tidy S) (C : Compatible K) (F : Flat g)
    (low : ∀ i ∈ [1, 2], input ≤ A i) (high : ∀ i ∈ [1, 2], A i < 2 ^ 40)
    (tab : ∀ i ∈ [1, 2], wd g (table + 8 * i) = some (.ofNat (A i)))
    (tag : (putName 0 "SSQILNK1").eval S statements (n + 1) d g = .ok m)
    (run : linkCall.eval S statements (n + 1) d m = .ok u) :
    dgOf u (.ofNat cDigest2) =
        kLink keccakF24 (dgOf u (.ofNat (A 1 + (aData + v3InboxChain)))) (atRecord u (A 2)) ∧
    (∀ j, j < 4 → ∃ x, wd u (cDigest2 + 8 * j) = some x) := by
  obtain ⟨v, hv, name, k⟩ := put_word (p := nameAt 0) (by decide) F tag
  cases hv
  have k' := foot_keeps T _ _ _ _ (show linkCall.foot = some _ from rfl) _ _ k.flat run
  let V : List (UInt64 × UInt64) := [(.ofNat (nameAt 0), 8),
    (.ofNat (A 1 + (aData + v3InboxChain)), 32), (.ofNat (A 2 + (aData + 8)), 160)]
  have addr (i : Nat) (hi : i ∈ [1, 2]) (o : Nat) (w : GuestMem) (kw : Keeps [(slices, 192)] m w) :
      (acct i + lit o).val w = some (.ofNat (A i + o)) := by
    show ((at_ (table + 8 * i)).val w).bind (fun a => some (a + .ofNat o)) = _
    have rd := tab i hi
    have table' : wd w (table + 8 * i) = wd g (table + 8 * i) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;>
        rw [kw.wd k.flat (by decide) (by decide), k.wd F (by decide) (by decide)]
    rw [at_val, table', rd, Option.bind_some, ofNat_add]
  have ev : ∀ (j : Nat) (x : E × E) (y : UInt64 × UInt64), args[j]? = some x → V[j]? = some y →
      ∀ w, Keeps [(slices, 192)] m w → x.1.val w = some y.1 ∧ x.2.val w = some y.2 := by
    intro j x y hx hy w kw
    match j, hx, hy with
    | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
    | 1, hx, hy => cases hx; cases hy; exact ⟨addr 1 (by decide) _ w kw, rfl⟩
    | 2, hx, hy => cases hx; cases hy; exact ⟨addr 2 (by decide) _ w kw, rfl⟩
    | j + 3, hx, _ => simp [args] at hx
  obtain ⟨s, ks, output⟩ := hash_ok H k.flat (out := cDigest2) (l := args) (V := V) rfl (by decide) ev run
  have sameBytes (i : Nat) (hi : i ∈ [1, 2]) (o len : Nat) (ho : o + len < 32768) :
      bytesAt s (.ofNat (A i + o)) len = bytesAt u (.ofNat (A i + o)) len := by
    have lo := low i hi
    have up := high i hi
    have far : input ≤ (UInt64.ofNat (A i + o)).toNat ∧ (UInt64.ofNat (A i + o)).toNat + len < 2 ^ 41 := by
      rw [lit_toNat (by omega)]; omega
    exact (Found.bytes (slices_found ks) far).trans
      (Found.bytes (show Found m u from ⟨_, by decide +kernel, k'⟩) far).symm
  refine ⟨?_, fun j hj => ⟨_, by unfold wd; rw [← ofNat_add]; exact output j hj⟩⟩
  have result := dgOf_load k'.flat output
  have tag' := (ks.wd k.flat (p := nameAt 0) (by decide) (by decide)).trans name
  simp only [V, List.flatMap_cons, List.flatMap_nil, List.append_nil, UInt64.reduceToNat] at result
  rw [bytes_word, wAt_load ks.flat tag', sameBytes 1 (by decide) _ _ (by decide),
    sameBytes 2 (by decide) _ _ (by decide), bytes_dg, layout, ← List.append_assoc] at result
  rw [result, ← C]; rfl

open AccountScan Watch

def ask (c : Nat) := vault c (some 1) [] (.ix 33) []
    ((1, aData + v3InboxSeq) :: roots.map (fun o => (1, o))) false

def placed (s : AccountScan.St) : Bool :=
  s.puts.contains (1, aData + v3InboxSeq, .succ 1 (aData + v3InboxSeq)) &&
  s.puts.contains (2, aData + inSeq, .old 1 (aData + v3InboxSeq)) &&
  s.facts.any fun t => decide ((JmpCond.ne, HV.old 1 (aData + v3InboxSeq), HV.lit 0xffffffffffffffff) = t)

theorem placed_scan : [4, 8].all (fun c => ends (ask c) statements enqueue placed) = true := by decide +kernel

/-- The old tip is the actual record number and the new tip is its
successor in the returned account memory, with no modular wrap. -/
theorem enqueue_count {g₀ : GuestMem} (H : Calls S) (B : Began g₀ g c A L D l)
    (v : IsVault g (D + l) (A 1)) (r : Dispatched S g m opEnqueue) :
    ∃ seq, wd g (A 1 + (aData + v3InboxSeq)) = some seq ∧ seq.toNat + 1 < 2 ^ 64 ∧
      wd m (A 2 + (aData + inSeq)) = some seq ∧ wd m (A 1 + (aData + v3InboxSeq)) = some (seq + 1) := by
  have hc := r.counts B
  have h1 : 1 < c := by have := (r.count B).1; omega
  cases r with
  | enqueue run =>
    obtain ⟨s, k, I⟩ := Watch.ran H B h1 v run (List.all_eq_true.mp placed_scan c hc)
      (fun _ h => by cases h; exact ⟨h1, rfl⟩) (fun _ h => by cases h) (fun _ h => by cases h) Watch.ix_amt
    simp only [placed, Bool.and_eq_true] at k
    obtain ⟨⟨top, recSeq⟩, test⟩ := k
    obtain ⟨-, -, -, x, hx, y, hy, rfl⟩ := I.core.puts _ _ _ (List.contains_iff_mem.mp top)
    obtain ⟨-, -, -, z, hz, old⟩ := I.core.puts _ _ _ (List.contains_iff_mem.mp recSeq)
    obtain ⟨_, ht, eq⟩ := List.any_eq_true.mp test
    rw [← of_decide_eq_true eq] at ht
    obtain ⟨a, b, ha, hb, ne⟩ := (I.core.facts _ _ _ ht).2.2
    cases hb
    cases hy.symm.trans ha
    cases hy.symm.trans old
    have neq : y ≠ 0xffffffffffffffff := by simpa [evalJcc64] using ne
    have : y.toNat ≠ 0xffffffffffffffff := fun e => neq (UInt64.toNat_inj.mp e)
    have := y.toNat_lt
    exact ⟨y, hy, by omega, hz, hx⟩

private def prepared (s : AccountScan.St) : Bool :=
  [1, 2].all fun i => decide (cellAt s.cells .b8 (table + 8 * i) = some (.ptr i 0))

private theorem prepared_scan : [4, 8].all (fun c =>
    ends (ask c) statements (Stm.all prepare) prepared) = true := by decide +kernel

private def front := prepare ++ [putName 0 "SSQILNK1", linkCall]

private theorem split_run (run : enqueue.eval S statements (n + 1) d g = .ok m) :
    ∃ a b u, (Stm.all prepare).eval S statements (n + 1) d g = .ok a ∧
      (putName 0 "SSQILNK1").eval S statements (n + 1) d a = .ok b ∧
      linkCall.eval S statements (n + 1) d b = .ok u ∧
      (Stm.all front).eval S statements (n + 1) d g = .ok u ∧
      (Stm.all finish).eval S statements (n + 1) d u = .ok m := by
  have tx : enqueue = Stm.all (front ++ finish) := by decide +kernel
  rw [tx] at run
  obtain ⟨u, pre, last⟩ := Tail.cut front finish run
  obtain ⟨a, prep, call⟩ := Tail.cut prepare [putName 0 "SSQILNK1", linkCall] pre
  obtain ⟨b, tag, hash⟩ := all_ok call
  exact ⟨a, b, u, prep, tag, hash, pre, last⟩

/-- The arguments of the syscall are the actual record and the vault from
the walk, after the transfer and any adjustment for a withheld fee. -/
theorem enqueue_hash {g₀ : GuestMem} (T : Calls S) (H : Hashes S K) (C : Compatible K)
    (B : Began g₀ g c A L D l) (v : IsVault g (D + l) (A 1))
    (run : enqueue.eval S statements (n + 1) 1 g = .ok m) :
    ∃ u, (Stm.all front).eval S statements (n + 1) 1 g = .ok u ∧
      (Stm.all finish).eval S statements (n + 1) 1 u = .ok m ∧
      dgOf u (.ofNat cDigest2) =
        kLink keccakF24 (dgOf u (.ofNat (A 1 + (aData + v3InboxChain)))) (atRecord u (A 2)) ∧
      (∀ j, j < 4 → ∃ x, wd u (cDigest2 + 8 * j) = some x) := by
  have hc := (Dispatched.enqueue run).counts B
  have h3 := (Dispatched.enqueue run).count B |>.1
  obtain ⟨a, b, u, prep, tag, call, first, last⟩ := split_run run
  obtain ⟨s, pass, I⟩ := Watch.ran T B (i := 1) (by omega) v prep (List.all_eq_true.mp prepared_scan c hc)
    (fun _ h => by cases h; exact ⟨by omega, rfl⟩) (fun _ h => by cases h) (fun _ h => by cases h) Watch.ix_amt
  have enough : ∀ i ∈ [1, 2], i < c := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  refine ⟨u, first, last, hash_link H T.tidy.tidy C I.core.flat (A := A) ?_ ?_ ?_ tag call⟩
  · intro i hi
    have := B.walked.walk.low i (enough i hi)
    omega
  · intro i hi
    have := B.walked.walk.top i (enough i hi)
    have := B.walked.high
    omega
  · intro i hi
    have pt := of_decide_eq_true (List.all_eq_true.mp pass i hi)
    obtain ⟨x, hx⟩ := I.core.cell_there pt
    obtain ⟨_, _, eq⟩ := I.core.cell pt hx
    change x = .ofNat (A i + 0) at eq
    subst x
    exact hx

/-- The snapshot obligations after the hash, in word form. -/
structure Copies (g u m : GuestMem) (A : Nat → Nat) : Prop where
  old : dgOf u (.ofNat (A 1 + (aData + v3InboxChain))) = digest g (A 1) v3InboxChain
  record : atRecord m (A 2) = atRecord u (A 2)
  vault : digest m (A 1) v3InboxChain = dgOf u (.ofNat cDigest2)
  archive : digest m (A 2) inChain = dgOf u (.ofNat cDigest2)

private theorem of_copies {start : Nat} {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (h : Chained start before rs saved g (A 1))
    (count : ∃ seq, wd g (A 1 + (aData + v3InboxSeq)) = some seq ∧ seq.toNat + 1 < 2 ^ 64 ∧
      wd m (A 2 + (aData + inSeq)) = some seq ∧ wd m (A 1 + (aData + v3InboxSeq)) = some (seq + 1))
    (hash : dgOf u (.ofNat cDigest2) =
        kLink keccakF24 (dgOf u (.ofNat (A 1 + (aData + v3InboxChain)))) (atRecord u (A 2)))
    (copy : Copies g u m A) (F : Flat m) :
    (atRecord m (A 2)).seq = w64 (start + rs.length) ∧
    Chained start before (rs ++ [atRecord m (A 2)]) (save saved rs.length (digest m (A 2) inChain)) m (A 1) := by
  obtain ⟨seq, old, room, num, tip⟩ := count
  cases h.tip.symm.trans old
  rw [lit_toNat h.room] at room
  refine ⟨?_, h.append _ room ?_ ?_ (copy.archive.trans copy.vault.symm)⟩
  · change (wAt m (.ofNat (A 2 + (aData + inSeq)))).toBitVec = _
    rw [wAt_load F num]
    rfl
  · exact tip.trans (congrArg some (ofNat_add _ 1))
  · rw [copy.vault, hash, copy.old, copy.record]

/-! ## Remembering a hash across the final copies -/

private def remember (s : AccountScan.St) : AccountScan.St :=
  { s with
    cells := ((List.range 4).map fun j => (.b8, cDigest2 + 8 * j, .saved none (cDigest2 + 8 * j))) ++ s.cells
    puts := (fields.map fun o => (2, o, .saved (some 2) o)) ++ s.puts }

private def readBefore (s : AccountScan.St) : Bool :=
  decide (cellAt s.cells .b8 cAmount = some (.ix 33)) &&
    roots.all fun o => s.fresh.contains (1, o)

private def readAfter (s : AccountScan.St) : Bool :=
  (fields.all fun o => s.puts.contains (2, o, .saved (some 2) o)) &&
    (List.range 4).all fun j =>
      let h := HV.saved none (cDigest2 + 8 * j)
      s.puts.contains (1, aData + v3InboxChain + 8 * j, h) &&
      s.puts.contains (2, aData + inChain + 8 * j, h)

private def scanPart (P : AccountScan.Asked) (xs : List Stm) (s : AccountScan.St) :=
  ((Stm.all xs).inl (fun _ => false) statements 2).bind fun b => scan P b s

private def across (c : Nat) : Bool :=
  let P := ask c
  P.sound && match scanPart P front (AccountScan.begins P) with
  | some (some s) => readBefore s && match scanPart P finish (remember s) with
    | some (some t) => readAfter t
    | _ => false
  | _ => false

theorem both_branches : [4, 8].all across = true := by decide +kernel

private theorem part_ok {Γ : Ctx} {s t : AccountScan.St} {xs : List Stm} {P : AccountScan.Asked}
    (F : Fits P Γ) (ours : P.ours = true) (H : AccountScan.Calls Γ.S)
    (I : Inv P Γ s g) (ok : scanPart P xs s = some (some t))
    (run : (Stm.all xs).eval Γ.S statements (n + 1) d g = .ok m) : Inv P Γ t m := by
  obtain ⟨b, hb, pass⟩ := Option.bind_eq_some_iff.mp ok
  have ex := inl_ok (keep := fun _ => false) (fs' := statements) (fun _ h => by cases h) (n + 1) 2
    (Stm.all xs) hb (Nat.le_refl _) run
  obtain ⟨s', eq, inv⟩ := AccountScan.scan_ok F H (fun e => by rw [ours] at e; cases e) b I pass ex
  cases eq
  exact inv

private theorem remember_ok {Γ : Ctx} {P : AccountScan.Asked} {s : AccountScan.St}
    (F : Fits P Γ) (I : Inv P Γ s u) (snap : Γ.snapshot = u) (two : 2 < Γ.c)
    (amt : cellAt s.cells .b8 cAmount = some (.ix 33))
    (out : ∀ j, j < 4 → ∃ x, wd u (cDigest2 + 8 * j) = some x) :
    Inv P Γ (remember s) u ∧
    (∀ i, i < Γ.c → ∀ o, o + 8 ≤ least_ → ∃ x, wd u (Γ.A i + o) = some x) := by
  obtain ⟨value, hv⟩ := I.core.cell_there amt
  have arg : wd Γ.g (Γ.D + 33) = some value := I.core.cell amt hv
  have readable : ∀ i, i < Γ.c → ∀ o, o + 8 ≤ least_ → ∃ x, wd u (Γ.A i + o) = some x := by
    intro i hi o ho
    have low := F.low hi
    have top := F.top hi
    have high := F.high.1
    have span' := span_ge (Γ.L i)
    obtain ⟨x, hx⟩ := there_before (p := Γ.A i + o) F.flat arg (by omega) (by omega) (by omega)
    refine ⟨_, load_word I.core.flat ?_⟩
    unfold Readable
    rw [I.core.rd]
    exact (load_some F.flat hx).1
  refine ⟨⟨{ I.core with cells := ?_, puts := ?_ }, fun on => ⟨(I.track on).res, (I.track on).lam, (I.track on).zero, (I.track on).covered⟩⟩, readable⟩
  · intro w p h mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨j, hj, e⟩ := List.mem_map.mp mem
      cases e
      have hj := List.mem_range.mp hj
      obtain ⟨x, hx⟩ := out j hj
      refine ⟨(by exact (by decide : ∀ j, j < 4 → cDigest2 + 8 * j + size .b8 ≤ input) j hj), x, hx, ?_⟩
      change wd Γ.snapshot (cDigest2 + 8 * j) = some x
      rwa [snap]
    · exact I.core.cells _ _ _ mem
  · intro j o h mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨p, hp, e⟩ := List.mem_map.mp mem
      cases e
      have ho := (by decide : ∀ p ∈ fields, p + 8 ≤ least_) _ hp
      obtain ⟨x, hx⟩ := readable _ two _ ho
      refine ⟨two, ho, rfl, x, hx, ?_⟩
      change wd Γ.snapshot (Γ.A 2 + _) = some x
      rwa [snap]
    · exact I.core.puts _ _ _ mem

private theorem saved_record {a : Nat} (F : Flat m) (U : Flat u)
    (kept : ∀ o ∈ fields, ∃ x, wd m (a + o) = some x ∧ wd u (a + o) = some x) :
    atRecord m a = atRecord u a := by
  have same (o : Nat) (ho : aData + o ∈ fields) :
      wAt m (.ofNat (a + (aData + o))) = wAt u (.ofNat (a + (aData + o))) := by
    obtain ⟨x, hm, hu⟩ := kept _ ho
    exact (wAt_load F hm).trans (wAt_load U hu).symm
  have dg (o : Nat) (ho : ∀ i, i < 4 → aData + (o + 8 * i) ∈ fields) :
      dgOf m (.ofNat (a + (aData + o))) = dgOf u (.ofNat (a + (aData + o))) := by
    apply Life.dg4_congr
    intro i hi
    rw [ofNat_add, Nat.add_assoc, Nat.add_assoc]
    exact same _ (ho i hi)
  simp only [atRecord, same inSeq (by decide), same inPostedSlot (by decide), same inAmount (by decide),
    same inKindAndDecimals (by decide), dg inMint (by decide), dg inRefundTo (by decide),
    dg inL2Recipient (by decide), dg inPayloadHash (by decide)]

private theorem copied_word {a o : Nat} (F : Flat u)
    (h : ∀ i, i < 4 → ∃ x, wd m (a + (aData + o + 8 * i)) = some x ∧ wd u (cDigest2 + 8 * i) = some x) :
    digest m a o = dgOf u (.ofNat cDigest2) := by
  apply Life.dg4_congr
  intro i hi
  obtain ⟨x, hm, hu⟩ := h i hi
  rw [hm, ofNat_add, wAt_load F hu]
  rfl

private theorem copies {g₀ : GuestMem} (T : AccountScan.Calls S) (B : Began g₀ g c A L D l)
    (v : IsVault g (D + l) (A 1)) (hc : c ∈ [4, 8])
    (first : (Stm.all front).eval S statements (n + 1) 1 g = .ok u)
    (last : (Stm.all finish).eval S statements (n + 1) 1 u = .ok m)
    (out : ∀ j, j < 4 → ∃ x, wd u (cDigest2 + 8 * j) = some x) : Copies g u m A ∧ Flat m := by
  have cert := List.all_eq_true.mp both_branches c hc
  unfold across at cert
  simp only [Bool.and_eq_true] at cert
  have h3 : 2 < c := (by decide : ∀ i ∈ [4, 8], 2 < i) _ hc
  have h1 : 1 < c := by omega
  let Γ := { Watch.ctx S g c A L D l 1 ((wd g (D + 33)).getD 0) with snapshot := u }
  have F : Fits (ask c) Γ := by
    have w := Watch.fits (S := S) B h1 v (self := some 1) (no := []) (held := []) (amt := .ix 33)
      (fun _ h => by cases h; exact ⟨h1, rfl⟩) (fun _ h => by cases h) (fun _ h => by cases h)
      Watch.ix_amt cert.1
    exact ⟨w.flat, w.walk, w.count, w.here, w.self, w.no, w.ours, w.alien, w.known, w.held, w.amt, w.sound⟩
  have pass := cert.2
  split at pass
  all_goals try contradiction
  rename_i s hs
  rw [Bool.and_eq_true] at pass
  have before := pass.1
  have after := pass.2
  split at after
  all_goals try contradiction
  rename_i t ht
  have I := part_ok F rfl T (begins_ok F) hs first
  rw [readBefore, Bool.and_eq_true, decide_eq_true_eq] at before
  obtain ⟨I', rd⟩ := remember_ok F I rfl h3 before.1 out
  have J := part_ok F rfl T I' ht last
  rw [readAfter, Bool.and_eq_true] at after
  have pair := fun (i : Nat) (hi : i < 4) => Bool.and_eq_true_iff.mp (List.all_eq_true.mp after.2 i (List.mem_range.mpr hi))
  refine ⟨⟨?_, saved_record J.core.flat I.core.flat ?_, copied_word I.core.flat ?_, copied_word I.core.flat ?_⟩, J.core.flat⟩
  · apply Life.dg4_congr
    intro i hi
    have mem : aData + v3InboxChain + 8 * i ∈ roots := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    obtain ⟨a, b, eq⟩ := I.core.fresh _ _ (List.contains_iff_mem.mp (List.all_eq_true.mp before.2 _ mem))
    obtain ⟨x, hx⟩ := rd _ a _ b
    dsimp only [Γ, Watch.ctx] at hx eq
    rw [ofNat_add, Nat.add_assoc, wAt_load I.core.flat hx, ← eq, hx]
    rfl
  · intro o ho
    exact (J.core.puts _ _ _ (List.contains_iff_mem.mp (List.all_eq_true.mp after.1 o ho))).2.2.2
  · intro i hi
    exact (J.core.puts _ _ _ (List.contains_iff_mem.mp (pair i hi).1)).2.2.2
  · intro i hi
    exact (J.core.puts _ _ _ (List.contains_iff_mem.mp (pair i hi).2)).2.2.2

/-- Both native and token enqueue extend the journal by exactly the new
record. The same link appears in that record and at the new vault tip. -/
theorem enqueue_chained {g₀ : GuestMem} (T : AccountScan.Calls S) (H : Hashes S K) (C : Compatible K)
    (B : Began g₀ g c A L D l) (v : IsVault g (D + l) (A 1)) (r : Dispatched S g m opEnqueue)
    {start : Nat} {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (h : Chained start before rs saved g (A 1)) :
    (atRecord m (A 2)).seq = w64 (start + rs.length) ∧
    Chained start before (rs ++ [atRecord m (A 2)]) (save saved rs.length (digest m (A 2) inChain)) m (A 1) := by
  have count := enqueue_count T B v r
  have hc := r.counts B
  cases r with
  | enqueue run =>
    obtain ⟨u, first, last, link, out⟩ := enqueue_hash T H C B v run
    obtain ⟨kept, flat⟩ := copies T B v hc first last out
    exact of_copies h count link kept flat

#assert_std_axioms layout hash_link placed_scan enqueue_count enqueue_hash both_branches enqueue_chained

end SolanaLift.Vault.Clean.Inbox

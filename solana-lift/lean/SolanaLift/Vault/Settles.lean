-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Leaves

/-!
# A batch that settles by a proof, and what that writes

`settle_acts`: a settlement that goes through is the model's (`Acts.settle`), for a vault whose batches are of entries alone (`vEntries`): nobody signs, and a check of a proof says what the batch took and paid.

* `Stage`: the handler is run in stages, each from the memory that the one before left, of which some words are known by what the accounts had. `stage_fact`: what a stage compared, of the first memory.
* `exitsRoot_ok`: the root that the handler computes from the subtrees in the check is that of the tree over the exits (`Told`, `lev`), so the new record is that of the batch as `claim_acts` asks it (`IsBatch`).
* `settle_checked`, `settle_timed`, `settle_record`, `settle_written`: the header and the check; the clock, what waits and what is paid; the new record; the vault's words.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing

set_option autoImplicit false

/-! ## A handler in stages, each from the memory that the one before left -/

section
variable {S : Runtime} {g m m' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

/-- What symbols are when the memory is `g`. -/
def envOf (A L : Nat → Nat) (D l : Nat) (g : GuestMem) : Env := ⟨baseOf A D l, extOf L, fun _ => 0, g⟩

/-- It is made of what `c` accounts, the instruction and the program's address had. -/
def V.outer (c : Nat) : V → Bool
  | .old _ r o => (r == rData || r == rProg || (decide (1 ≤ r) && decide (r ≤ c))) && decide (o < 32768)
  | .new _ => false
  | .low _ a => a.outer c
  | .bin _ a b => a.outer c && b.outer c
  | _ => true

theorem outer_low (W : Walked g c A L D l) {r : Nat} (h : (r == rData || r == rProg || (decide (1 ≤ r) && decide (r ≤ c))) = true) : input ≤ baseOf A D l r ∧ baseOf A D l r < 2 ^ 41 := by
  have := W.few; have := W.low; have := W.high
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | h
  · show input ≤ D ∧ D < 2 ^ 41; omega
  · show input ≤ D + l ∧ D + l < 2 ^ 41; omega
  · obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    rw [base_acct (by omega)]
    have := W.walk.low i (by omega); have := W.walk.top i (by omega); omega

/-- Such a value is what it was while only the heap is written. -/
theorem outer_val (W : Walked g c A L D l) (F : Flat g) (K : Keeps [(heap, 32768)] g m) {ε : Env} (eb : ε.base = baseOf A D l) (e0 : ε.g0 = m) : ∀ {v : V}, v.outer c = true → v.val ε = v.val (envOf A L D l g)
  | .lit _, _ => rfl
  | .ptr r o, _ => by show UInt64.ofNat (ε.base r + o) = _; rw [eb]; rfl
  | .old w r o, h => by
    simp only [V.outer, Bool.and_eq_true, decide_eq_true_eq] at h
    have := outer_low W h.1
    show (ε.g0.load w (.ofNat (ε.base r + o))).getD 0 = (g.load w (.ofNat (baseOf A D l r + o))).getD 0
    rw [eb, e0, K.load F (by rw [lit_toNat (by omega)]; exact off_heap (by omega))]
  | .new _, h => by cases h
  | .low w a, h => congrArg (lowOf w) (outer_val W F K eb e0 (v := a) h)
  | .bin op a b, h => by
    simp only [V.outer, Bool.and_eq_true] at h
    simp only [V.val, outer_val W F K eb e0 h.1, outer_val W F K eb e0 h.2]

/-- Only the heap was written, and some of its words are known by what the handler began with. -/
structure Stage (A L : Nat → Nat) (D l : Nat) (g m : GuestMem) (ws : List (Nat × V)) : Prop where
  keeps : Keeps [(heap, 32768)] g m
  says : ∀ x ∈ ws, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says m .b8 x.1 (x.2.val (envOf A L D l g))

def outers (c : Nat) (ws : List (Nat × V)) : Bool := ws.all fun x => x.2.outer c

theorem stage_len (W : Walked g c A L D l) (F : Flat g) (K : Keeps [(heap, 32768)] g m) : ∀ i, i < c → aData + ((wd m (A i + aLen)).getD 0).toNat ≤ span (L i) := fun i hi => by
  have := W.walk.low i hi; have := W.walk.top i hi; have := W.high; have := W.low
  have i0 : input = 17179869184 := rfl
  have : L i ≤ 2 ^ 24 := W.walk.most i hi
  have al : aLen = 80 := rfl
  rw [K.wd F (by omega) (off_heap (by omega)), W.walk.len i hi, Option.getD_some, lit_toNat (by omega)]; unfold span; omega

/-- A stage run on symbols. -/
theorem Stage.run (T : Tidy' S) (W : Walked g c A L D l) (F : Flat g) (q : Same c A who) {ws : List (Nat × V)} (K : Stage A L D l g m ws) (ow : outers c ws = true) {stops : List Nat} {n k : Nat} {ss : List Stm}
    {outs : List After} (e : through (regions c who) statements stops n k ⟨words ws, [], ss⟩ = some outs) (r : Runs S statements ss m m') :
    ∃ o ∈ outs, ∃ ε u, ε.base = baseOf A D l ∧ ε.g0 = m ∧ Holds ε (regions c who) o.sym u ∧ (∀ x ∈ o.log, x.holds S ε (regions c who)) ∧ Runs S statements o.rest u m' := by
  obtain ⟨o, ho, ε, u, e1, -, e0, H, log, rr⟩ := ran_known T W q K.keeps.flat (stage_len W F K.keeps) (ws := ws) (fun x hx => ⟨(K.says x hx).1, by
    rw [outer_val W F K.keeps rfl rfl (List.all_eq_true.mp ow x hx)]; exact (K.says x hx).2.2⟩) e r
  exact ⟨o, ho, ε, u, e1, e0, H, log, rr⟩

theorem Stage.next (W : Walked g c A L D l) (F : Flat g) {ws : List (Nat × V)} (K : Keeps [(heap, 32768)] g m) {ε : Env} {o : After} {u : GuestMem} (eb : ε.base = baseOf A D l) (e0 : ε.g0 = m)
    (H : Holds ε (regions c who) o.sym u) (cells : o.sym.cells.all Cell.inHeap = true) (k : Life.knows o ws = true) (ow : outers c ws = true) : Stage A L D l g u ws := by
  have h := H.only_heap cells
  rw [e0] at h
  refine ⟨K.trans h, fun x hx => ?_⟩
  obtain ⟨a, b, s⟩ := Life.knows_says H List.mem_cons_self k x hx
  exact ⟨a, b, by rw [← outer_val W F K eb e0 (List.all_eq_true.mp ow x hx)]; exact s⟩

theorem stage_fact (W : Walked g c A L D l) (F : Flat g) (K : Keeps [(heap, 32768)] g m) {ε : Env} {s : Sym} {u : GuestMem} (eb : ε.base = baseOf A D l) (e0 : ε.g0 = m)
    (H : Holds ε (regions c who) s u) {f : Fact} (h : [f] ∈ s.facts) (ow : (f.a.outer c && f.b.outer c) = true) : f.holds (envOf A L D l g) := by
  have := H.fact h
  simp only [Bool.and_eq_true] at ow
  unfold Fact.holds at this ⊢
  rwa [outer_val W F K eb e0 ow.1, outer_val W F K eb e0 ow.2] at this

/-- The cells have no byte of these `n` of the heap from `p` on. -/
def spares (o : After) (p n : Nat) : Bool := o.sym.cells.all fun c => match c with
  | .word w r q _ => r == 0 && (decide (heap + q + size w ≤ p) || decide (p + n ≤ heap + q))
  | .gone r q k => r == 0 && (decide (heap + q + k ≤ p) || decide (p + n ≤ heap + q))
  | .tail .. => false

theorem spared {ε : Env} {U : List Nat} {o : After} {u : GuestMem} (H : Holds ε U o.sym u) {p n : Nat} (h : spares o p n = true) : Off (o.sym.cells.map (·.range ε.base ε.ext)) p n := fun w hw => by
  obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw
  have := List.all_eq_true.mp h cl hc
  have hb : ε.base 0 = heap := H.lay.heap
  cases cl with
  | word w r o v => simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this; obtain ⟨rfl, z⟩ := this; simp only [Cell.range, hb]; omega
  | gone r o n => simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this; obtain ⟨rfl, z⟩ := this; simp only [Cell.range, hb]; omega
  | tail => cases this

theorem env_ptr {r o : Nat} : (V.ptr r o).val (envOf A L D l g) = .ofNat (baseOf A D l r + o) := rfl

/-- A statement of these writes only what is told of it. -/
theorem runs_foot (T : Tidy S) {W : List (Nat × Nat)} : ∀ {ss : List Stm} {a b : GuestMem}, (∀ s ∈ ss, ∃ V, s.foot = some V ∧ ∀ v ∈ V, ∃ w ∈ W, w.1 ≤ v.1 ∧ v.1 + v.2 ≤ w.1 + w.2) → Flat a →
    Runs S statements ss a b → Keeps W a b
  | [], a, _, _, F, h => by cases h; exact .refl F
  | s :: ss, a, b, f, F, ⟨n, d, u, e, r⟩ => by
    obtain ⟨V, hV, hW⟩ := f s List.mem_cons_self
    have k := (foot_keeps T n d s V hV a u F e).widen hW
    exact k.trans (runs_foot T (fun s hs => f s (List.mem_cons_of_mem _ hs)) k.flat r)

/-- The hash of a name of eight bytes and `n` bytes of the instruction from `o` on. -/
def hashes (c : Call) (name : String) (o n out : Nat) : Bool :=
  c.name = sysKeccak && c.args = [.lit (.ofNat slices), .lit (.ofNat 2), .lit (.ofNat out)] && c.cells.all Cell.inHeap &&
  c.notes = (List.range 4).map (fun j => (0, out - heap + 8 * j)) && decide (heap ≤ out ∧ out + 32 ≤ heap + 32768) &&
  Life.knows ⟨⟨c.cells, [], 0⟩, [], []⟩ [(nameAt 0, .lit (word name)), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr rData o), (slices + 24, .lit (.ofNat n))]

theorem hashed_ok (T : Tidy S) {K : List UInt8 → Nat → UInt64} (hK : Hashes S K) {ε : Env} {U : List Nat} {cl : Call} (h : cl.holds S ε U) (h0 : 0 ∈ U) {N : Nat} (R : Roomy N ε.g0) (hN : 1760 ≤ N ∧ N ≤ 32768) {name : String}
    {o n out : Nat} (is : hashes cl name o n out = true) (a1 : input ≤ ε.base rData ∧ ε.base rData < 2 ^ 41) (hn : o < 32768 ∧ n < 32768) :
    dg4 (fun j => ε.gave (cl.given + j)) = K4 K (tagB name ++ bytesAt ε.g0 (.ofNat (ε.base rData + o)) n) := by
  obtain ⟨u, v, H, e, k⟩ := h
  simp only [hashes, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩ := is
  have Ku := H.only_heap i3
  have cs : slices = 12884902192 := rfl
  have c0 : heap = 12884901888 := rfl
  have cn : nameAt 0 = 12884903640 := rfl
  have kn : ∀ x ∈ ([(nameAt 0, .lit (word name)), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr rData o), (slices + 24, .lit (.ofNat n))] : List (Nat × V)), wd u x.1 = some (x.2.val ε) := fun x hx => by
    have H' : Holds ε U (⟨⟨cl.cells, [], 0⟩, [], []⟩ : After).sym u := ⟨H.flat, H.flat0, H.lay, H.reads, H.frame, fun _ h => by cases h⟩
    obtain ⟨a, b, s⟩ := Life.knows_says H' h0 i6 x hx
    refine Life.Says.at_ s (R.keeps Ku) Ku.flat a ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  rw [i1, i2] at e
  have Kv := T sysKeccak _ [(2, 32)] u 0 v H.flat rfl e
  have r := hK u v (.ofNat slices) (.ofNat out) 0 [(.ofNat (nameAt 0), 8), (.ofNat (ε.base rData + o), .ofNat n)] H.flat (fun i x hx => by
    rw [ofNat_add, ofNat_add]
    match i, hx with
    | 0, hx => cases hx; exact ⟨kn _ (List.mem_of_getElem? (i := 1) rfl), kn _ (List.mem_of_getElem? (i := 2) rfl)⟩
    | 1, hx => cases hx; exact ⟨kn _ (List.mem_of_getElem? (i := 3) rfl), kn _ (List.mem_of_getElem? (i := 4) rfl)⟩
    | i + 2, hx => simp at hx) e
  refine Life.dg4_congr fun j hj => ?_
  have g1 := k j 0 (out - heap + 8 * j) (by rw [i4, List.getElem?_map, List.getElem?_range hj]; rfl)
  rw [g1, show ε.at_ 0 (out - heap + 8 * j) = .ofNat out + .ofNat (8 * j) by rw [ofNat_add]; show UInt64.ofNat (ε.base 0 + _) = _; rw [H.lay.heap]; exact congrArg _ (by omega), r j hj]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.getD_some]
  rw [show (8 : UInt64).toNat = 8 from rfl, bytes_word, wAt_load H.flat (kn _ (List.mem_of_getElem? (i := 0) rfl)), lit_toNat (show n < 2 ^ 64 by omega),
    Ku.bytes (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)]; rfl
end

/-! ## The root over the exits that a check was told -/

/-- The node `i` of level `l` over the leaves `f`. -/
def lev (H : Comp) (f : Nat → Dg) : Nat → Nat → Dg
  | 0, i => f i
  | l + 1, i => H (lev H f l (2 * i)) (lev H f l (2 * i + 1))

theorem lev_up {H : Comp} {f : Nat → Dg} : ∀ (l i : Nat), lev H (up H f) l i = lev H f (l + 1) i
  | 0, _ => rfl
  | l + 1, i => by show H _ _ = H _ _; rw [lev_up l, lev_up l]

theorem tree_lev {H : Comp} : ∀ (n : Nat) (f : Nat → Dg), treeRoot H n f = lev H f n 0
  | 0, _ => rfl
  | n + 1, f => by rw [treeRoot, tree_lev n, lev_up]

/-- A subtree where nothing is. -/
def nul (H : Comp) : Nat → Dg
  | 0 => Dg.zero
  | l + 1 => H (nul H l) (nul H l)

theorem lev_nul {H : Comp} {f : Nat → Dg} {c : Nat} (z : ∀ i, c ≤ i → f i = Dg.zero) : ∀ (l i : Nat), c ≤ i * 2 ^ l → lev H f l i = nul H l
  | 0, i, h => z i (by simpa using h)
  | l + 1, i, h => by
    rw [Nat.pow_succ] at h
    have e1 : 2 * i * 2 ^ l = i * (2 ^ l * 2) := by rw [Nat.mul_comm 2 i, Nat.mul_assoc, Nat.mul_comm 2]
    show H _ _ = H _ _
    rw [lev_nul z l (2 * i) (by omega), lev_nul z l (2 * i + 1) (by rw [Nat.add_mul]; omega)]

open Settle in
/-- **The account at `a` is a check that was told the exits `es`** of its batch: how many, their lamports, and the full subtrees over them, one for each bit of their number. -/
structure Told (K : List UInt8 → Nat → UInt64) (g : GuestMem) (a : Nat) (es : List Exit) : Prop where
  few : es.length ≤ 256
  count : wd g (a + bw bCount) = some (.ofNat es.length)
  total : ∃ x, wd g (a + bw bTotal) = some x ∧ x.toNat = amt (Life.flows es)
  front : ∀ i, i ≤ 8 → es.length / 2 ^ i % 2 = 1 →
    dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) (leaves K (dgOf g (.ofNat (a + bw bVault))) (wAt g (.ofNat (a + bw bSeq))) es) i (es.length / 2 ^ i - 1)

section
open Settle
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {n d : Nat} {g m m' : GuestMem}

/-- Where the root is computed. -/
def exitsW : List (Nat × Nat) := [(slices, 192), (nameAt 1, 8), (zRoot, 32), (zNul, 32), (yI, 8), (yLeft, 8), (yFound, 8)]

def nodeStm (a b out : E) : Stm := slicesOf [(lit (nameAt 1), 8), (a, 32), (b, 32)] ++ .sys sysKeccak [lit slices, 3, out]

theorem node_over (T : Tidy S) (H : Hashes S K) (F : Flat m) (nm : wd m (nameAt 1) = some (word "SSQENOD1")) {a b : E} {pa pb out : Nat} (ho : out < 2 ^ 60)
    (ha : ∀ q, Keeps [(slices, 192)] m q → a.val q = some (.ofNat pa)) (hb : ∀ q, Keeps [(slices, 192)] m q → b.val q = some (.ofNat pb)) (sa : pa + 32 < 2 ^ 60) (sb : pb + 32 < 2 ^ 60)
    (oa : Off [(slices, 192)] pa 32) (ob : Off [(slices, 192)] pb 32) (h : (nodeStm a b (lit out)).eval S statements (n + 1) d m = .ok m') :
    dgOf m' (.ofNat out) = nodeH K (dgOf m (.ofNat pa)) (dgOf m (.ofNat pb)) ∧ Keeps [(slices, 192), (out, 32)] m m' := by
  obtain ⟨u, h1, h2⟩ := Res.bind_ok (show ((slicesOf [(lit (nameAt 1), 8), (a, 32), (b, 32)]).eval S statements (n + 1) d m).bind (fun g => (Stm.sys sysKeccak [lit slices, lit 3, lit out]).eval S statements (n + 1) d g) = .ok m' from h)
  obtain ⟨k, w, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 1), 8), (.ofNat pa, 32), (.ofNat pb, 32)] rfl (by simp) (fun j x y hx hy q kq => by
    match j, hx, hy with
    | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
    | 1, hx, hy => cases hx; cases hy; exact ⟨ha q kq, rfl⟩
    | 2, hx, hy => cases hx; cases hy; exact ⟨hb q kq, rfl⟩
    | j + 3, hx, hy => simp at hx) m u (.refl F) h1
  obtain ⟨e, k2⟩ := keccak_ok T H k.flat (out := out) ho (fun i x hx => by simpa using w i x hx) (k := 3) rfl h2
  refine ⟨?_, (k.mono (by simp)).trans (k2.mono (by simp))⟩
  rw [e]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl, bytes_word, wAt_load k.flat (show wd u (nameAt 1) = _ by rw [k.wd F (by decide) (by decide)]; exact nm),
    bytes_dg, bytes_dg, k.dg (by rw [lit_toNat (by omega)]; exact oa) (by rw [lit_toNat (by omega)]; omega), k.dg (by rw [lit_toNat (by omega)]; exact ob) (by rw [lit_toNat (by omega)]; omega)]
  simp only [nodeH, List.append_assoc]; rfl

/-- After `i` levels: `c` exits, of the leaves `f`. -/
structure Rising (K : List UInt8 → Nat → UInt64) (g m : GuestMem) (a c : Nat) (f : Nat → Dg) (i : Nat) : Prop where
  keeps : Keeps exitsW g m
  name : wd m (nameAt 1) = some (word "SSQENOD1")
  check : wd m yCheck = some (.ofNat a)
  level : wd m yI = some (.ofNat i)
  left : wd m yLeft = some (.ofNat (c / 2 ^ i))
  root : dgOf m (.ofNat zRoot) = lev (nodeH K) f i (c / 2 ^ i)
  nul : dgOf m (.ofNat zNul) = nul (nodeH K) i

def frontE (e : E) : E := check + lit (bw bFrontier) + .bin .lsh e 5
def riseStm : Stm := .all [
  put yFound (.bin .and (at_ yLeft) 1),
  .unless (Kit.ne (at_ yFound) 1) <| nodeStm (frontE (at_ yI)) (lit zRoot) (lit zRoot),
  .unless (Kit.ne (at_ yFound) 0) <| nodeStm (lit zRoot) (lit zNul) (lit zRoot),
  nodeStm (lit zNul) (lit zNul) (lit zNul), put yLeft (.bin .rsh (at_ yLeft) 1), put yI (at_ yI + 1)]

theorem odd_half {x : Nat} (q : x % 2 = 1) : 2 * (x / 2) = x - 1 ∧ x - 1 + 1 = x := by omega

theorem rise_ok (T : Tidy S) (H : Hashes S K) {a c i : Nat} {f : Nat → Dg} (ha : input ≤ a ∧ a < 2 ^ 41) (hc : c ≤ 256) (hi : i < 8) (z : ∀ j, c ≤ j → f j = Dg.zero)
    (front : c / 2 ^ i % 2 = 1 → dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) f i (c / 2 ^ i - 1)) (I : Rising K g m a c f i)
    (h : riseStm.eval S statements (n + 1) d m = .ok m') : Rising K g m' a c f (i + 1) := by
  have i0 : input = 17179869184 := rfl
  have cb : bw bFrontier = 824 := rfl
  have small : c / 2 ^ i ≤ 256 := Nat.le_trans (Nat.div_le_self _ _) hc
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h6⟩ := all_ok h
  obtain ⟨v, hv, w1, k1⟩ := put_word (by decide) I.keeps.flat h1
  have hv : v = .ofNat (c / 2 ^ i % 2) := by
    have : some (UInt64.ofNat (c / 2 ^ i) &&& 1) = some v := by rw [← hv]; show _ = ((at_ yLeft).val m).bind fun a => some (a &&& 1); rw [at_val, I.left]; rfl
    rw [← Option.some.inj this]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, lit_toNat (by omega), lit_toNat (by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  subst hv
  have F1 := k1.flat
  have oneV : ∀ {x : GuestMem} (z : Nat), wd x yFound = some (.ofNat (c / 2 ^ i % 2)) → z < 2 → ∀ {b}, (Kit.ne (at_ yFound) (.lit (.ofNat z))).val x = some b → b = (c / 2 ^ i % 2 != z) := fun {x} z e hz b h => by
    simp only [Test.val, Kit.ne, at_val, e, E.val, Option.bind_some, Option.map_some, Option.some.injEq, evalJcc64] at h
    rw [← h]
    rcases (by omega : c / 2 ^ i % 2 = 0 ∨ c / 2 ^ i % 2 = 1) with q | q <;> rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> rw [q] <;> decide
  have c1 : wd m1 yCheck = some (.ofNat a) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.check
  have l1 : wd m1 yI = some (.ofNat i) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.level
  have f1 : wd m1 yLeft = some (.ofNat (c / 2 ^ i)) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.left
  have n1 : wd m1 (nameAt 1) = some (word "SSQENOD1") := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.name
  have r1 : dgOf m1 (.ofNat zRoot) = dgOf m (.ofNat zRoot) := k1.dg (by decide) (by decide)
  have u1 : dgOf m1 (.ofNat zNul) = dgOf m (.ofNat zNul) := k1.dg (by decide) (by decide)
  have K1 : Keeps exitsW g m1 := I.keeps.trans (k1.mono (by decide))
  have half : c / 2 ^ (i + 1) = c / 2 ^ i / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have fr : ∀ q, Keeps [(slices, 192)] m1 q → (frontE (at_ yI)).val q = some (.ofNat (a + (bw bFrontier + 32 * i))) := fun q k => by
    show ((((at_ yCheck).val q).bind fun x => some (x + .ofNat (bw bFrontier))).bind fun x => (((at_ yI).val q).bind fun y => some (y <<< ((5 : UInt64) &&& 63))).map (x + ·)) = _
    rw [at_val, at_val, k.wd F1 (by decide) (by decide), k.wd F1 (by decide) (by decide), c1, l1]
    have : UInt64.ofNat i <<< ((5 : UInt64) &&& 63) = .ofNat (32 * i) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega
    simp only [Option.bind_some, Option.map_some, this, ofNat_add, Nat.add_assoc]
  have far : ∀ {W : List (Nat × Nat)} {p : Nat}, (∀ w ∈ W, w.1 + w.2 ≤ input) → input ≤ p → Off W p 32 := fun hW hp w hw => .inr (Nat.le_trans (hW w hw) hp)
  -- One of the two nodes.
  have mid : Keeps [(slices, 192), (zRoot, 32)] m1 m3 ∧ dgOf m3 (.ofNat zRoot) = lev (nodeH K) f (i + 1) (c / 2 ^ (i + 1)) := by
    rcases (by omega : c / 2 ^ i % 2 = 0 ∨ c / 2 ^ i % 2 = 1) with q | q
    · rcases unless_ok h2 with ⟨-, e2⟩ | ⟨t, -⟩
      · rw [e2] at h3
        rcases unless_ok h3 with ⟨t, -⟩ | ⟨-, h3⟩
        · have := oneV 0 w1 (by decide) t; rw [q] at this; cases this
        obtain ⟨e, k⟩ := node_over (pa := zRoot) (pb := zNul) T H F1 n1 (by decide) (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by decide) h3
        refine ⟨k, ?_⟩
        rw [e, r1, u1, I.root, I.nul, half]
        show _ = nodeH K _ _
        rw [show 2 * (c / 2 ^ i / 2) = c / 2 ^ i by omega, lev_nul z i (c / 2 ^ i + 1) (Nat.le_of_lt (by have := Nat.lt_div_mul_add (a := c) (b := 2 ^ i) (Nat.two_pow_pos i); rw [Nat.add_mul, Nat.one_mul]; exact this))]
      · have := oneV 1 w1 (by decide) t; rw [q] at this; cases this
    · rcases unless_ok h2 with ⟨t, -⟩ | ⟨-, h2⟩
      · have := oneV 1 w1 (by decide) t; rw [q] at this; cases this
      obtain ⟨e, k⟩ := node_over (pa := a + (bw bFrontier + 32 * i)) (pb := zRoot) T H F1 n1 (by decide) fr (fun _ _ => rfl) (by omega) (by decide) (far (by decide) (by omega)) (by decide) h2
      have w2 : wd m2 yFound = some (.ofNat (c / 2 ^ i % 2)) := by rw [k.wd F1 (by decide) (by decide)]; exact w1
      rcases unless_ok h3 with ⟨-, e3⟩ | ⟨t, -⟩
      · rw [e3]
        refine ⟨k, ?_⟩
        rw [e, r1, I.root, half, K1.dg (by rw [lit_toNat (by omega)]; exact far (by decide) (by omega)) (by rw [lit_toNat (by omega)]; omega), front q]
        show _ = nodeH K _ _
        rw [(odd_half q).1, (odd_half q).2]
      · have := oneV 0 w2 (by decide) t; rw [q] at this; cases this
  obtain ⟨k3, r3⟩ := mid
  have F3 := k3.flat
  obtain ⟨e4, k4⟩ := node_over (pa := zNul) (pb := zNul) T H F3 (by rw [k3.wd F1 (by decide) (by decide)]; exact n1) (by decide) (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by decide) h4
  obtain ⟨v, hv, w5, k5⟩ := put_word (by decide) k4.flat h5
  have hv : v = .ofNat (c / 2 ^ (i + 1)) := by
    have : some (UInt64.ofNat (c / 2 ^ i) >>> ((1 : UInt64) &&& 63)) = some v := by
      rw [← hv]; show _ = ((at_ yLeft).val m4).bind fun a => some (a >>> ((1 : UInt64) &&& 63))
      rw [at_val, k4.wd F3 (by decide) (by decide), k3.wd F1 (by decide) (by decide), f1]; rfl
    rw [← Option.some.inj this, half]; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, show ((1 : UInt64) &&& 63).toNat % 64 = 1 from by decide, lit_toNat (by omega),
      lit_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) small) (by decide)), Nat.shiftRight_eq_div_pow]
  subst hv
  obtain ⟨v, hv, w6, k6⟩ := put_word (by decide) k5.flat h6
  have hv : v = .ofNat (i + 1) := by
    have : some (UInt64.ofNat i + 1) = some v := by
      rw [← hv]; show _ = ((at_ yI).val m5).bind fun a => some (a + 1)
      rw [at_val, k5.wd k4.flat (by decide) (by decide), k4.wd F3 (by decide) (by decide), k3.wd F1 (by decide) (by decide), l1]; rfl
    rw [← Option.some.inj this, show (1 : UInt64) = .ofNat 1 from rfl, ofNat_add]
  subst hv
  refine ⟨(((K1.trans (k3.mono (by decide))).trans (k4.mono (by decide))).trans (k5.mono (by decide))).trans (k6.mono (by decide)), ?_, ?_, w6, ?_, ?_, ?_⟩
  · rw [k6.wd k5.flat (by decide) (by decide), k5.wd k4.flat (by decide) (by decide), k4.wd F3 (by decide) (by decide), k3.wd F1 (by decide) (by decide)]; exact n1
  · rw [k6.wd k5.flat (by decide) (by decide), k5.wd k4.flat (by decide) (by decide), k4.wd F3 (by decide) (by decide), k3.wd F1 (by decide) (by decide)]; exact c1
  · rw [k6.wd k5.flat (by decide) (by decide)]; exact w5
  · rw [k6.dg (by decide) (by decide), k5.dg (by decide) (by decide), k4.dg (by decide) (by decide)]; exact r3
  · rw [k6.dg (by decide) (by decide), k5.dg (by decide) (by decide), e4, k3.dg (by decide) (by decide), u1, I.nul]; rfl

theorem rises_ok (T : Tidy S) (H : Hashes S K) (F : Flat g) {a c : Nat} {f : Nat → Dg} (ha : input ≤ a ∧ a < 2 ^ 41) (hc : c ≤ 256) (z : ∀ j, c ≤ j → f j = Dg.zero)
    (front : ∀ i, i < 8 → c / 2 ^ i % 2 = 1 → dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) f i (c / 2 ^ i - 1)) : ∀ (n d i : Nat) {m : GuestMem}, i < 8 → Rising K g m a c f i →
    (Stm.loop riseStm (Kit.lt (at_ yI) 8)).eval S statements n d m = .ok m' → Rising K g m' a c f 8
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, d, i, m, hi, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have J := rise_ok T H ha hc hi z (front i hi) I h1
    have tv : (Kit.lt (at_ yI) 8).val u = some (decide (i + 1 < 8)) := by
      simp only [Test.val, Kit.lt, at_val, J.level, Option.bind_some]
      exact congrArg some (decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega)]; exact Iff.rfl))
    rw [tv] at h2
    by_cases q : i + 1 < 8
    · rw [decide_eq_true q] at h2; exact rises_ok T H F ha hc z front n d (i + 1) q J h2
    · rw [decide_eq_false q] at h2; cases h2
      rwa [show i + 1 = 8 by omega] at J

/-- Four words from the input to a place of the heap. -/
theorem copied_ok {out : Nat} {e : E} {b oe : Nat} (F : Flat m) (hp : heap ≤ out ∧ out + 32 ≤ input) (he : ∀ q, Keeps [(out, 32)] m q → e.val q = some (.ofNat b)) (hb : input ≤ b ∧ b < 2 ^ 41) (ho : oe + 32 < 32768)
    (h : (copy 32 (lit out) e 0 oe).eval S statements (n + 1) d m = .ok m') : dgOf m' (.ofNat out) = dgOf m (.ofNat (b + oe)) ∧ Keeps [(out, 32)] m m' := by
  have i0 : input = 17179869184 := rfl
  rw [copy32] at h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have one : ∀ {x y : GuestMem} (i : Nat), i < 4 → Keeps [(out, 32)] m x → (Stm.st .b8 (lit out) (0 + 8 * i) (.ld .b8 e (oe + 8 * i))).eval S statements (n + 1) d x = .ok y →
      wAt y (.ofNat out + .ofNat (8 * i)) = wAt m (.ofNat (b + oe) + .ofNat (8 * i)) ∧ Keeps [(out + 8 * i, 8)] x y := fun {x y} i hi kx e' => by
    obtain ⟨v, hv, l, k⟩ := put_ok kx.flat e'
    rw [off_nat (by omega), ofNat_add, Nat.zero_add] at l k
    rw [lit_toNat (by omega)] at k
    refine ⟨?_, k⟩
    have hv : x.load .b8 (.ofNat (b + oe + 8 * i)) = some v := by
      rw [← hv]; show _ = ((e.val x).bind fun a => x.load .b8 (a + off (.ofNat (oe + 8 * i))))
      rw [he x kx]; show _ = x.load .b8 (.ofNat b + off (.ofNat (oe + 8 * i))); rw [off_nat (by omega), ofNat_add, Nat.add_assoc]
    rw [kx.load F (fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; exact .inr (by dsimp only; omega))] at hv
    rw [ofNat_add, ofNat_add, wAt_load k.flat l, wAt_load F hv]
  have wide : ∀ {x y : GuestMem} {i : Nat}, i < 4 → Keeps [(out + 8 * i, 8)] x y → Keeps [(out, 32)] x y := fun hi k => k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; dsimp only; omega⟩
  obtain ⟨a0, k0⟩ := one 0 (by decide) (.refl F) h1
  have K0 := wide (i := 0) (by decide) k0
  obtain ⟨a1, k1⟩ := one 1 (by decide) K0 h2
  have K1 := K0.trans (wide (by decide) k1)
  obtain ⟨a2, k2⟩ := one 2 (by decide) K1 h3
  have K2 := K1.trans (wide (by decide) k2)
  obtain ⟨a3, k3⟩ := one 3 (by decide) K2 h4
  refine ⟨?_, K2.trans (wide (by decide) k3)⟩
  have still : ∀ {x y : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Keeps [(out + 8 * j, 8)] x y → wAt y (.ofNat out + .ofNat (8 * i)) = wAt x (.ofNat out + .ofNat (8 * i)) := fun {x y i j} hi hj ne k => by
    have := k.bytes (a := .ofNat out + .ofNat (8 * i)) (n := 8) (fun w hw => by cases List.mem_singleton.1 hw; rw [ofNat_add, lit_toNat (by omega)]; dsimp only; omega) (by rw [ofNat_add, lit_toNat (by omega)]; omega)
    rw [bytes_word, bytes_word] at this; exact leB_inj this
  refine Life.dg4_congr fun i hi => ?_
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [still (by decide) (by decide) (by decide) k3, still (by decide) (by decide) (by decide) k2, still (by decide) (by decide) (by decide) k1]; exact a0
  · rw [still (by decide) (by decide) (by decide) k3, still (by decide) (by decide) (by decide) k2]; exact a1
  · rw [still (by decide) (by decide) (by decide) k3]; exact a2
  · exact a3

/-- **The root that the settlement computes is that of the tree over the exits.** -/
theorem exitsRoot_ok (T : Tidy S) (H : Hashes S K) (F : Flat g) {a c : Nat} {f : Nat → Dg} (ha : input ≤ a ∧ a < 2 ^ 41) (hc : c ≤ 256) (z : ∀ j, c ≤ j → f j = Dg.zero)
    (front : ∀ i, i ≤ 8 → c / 2 ^ i % 2 = 1 → dgOf g (.ofNat (a + (bw bFrontier + 32 * i))) = lev (nodeH K) f i (c / 2 ^ i - 1)) (hy : wd g yCheck = some (.ofNat a)) (hn : wd g (a + bw bCount) = some (.ofNat c))
    (h : exitsRoot.eval S statements (n + 1) d g = .ok m') : Keeps exitsW g m' ∧ dgOf m' (.ofNat zRoot) = treeRoot (nodeH K) 8 f := by
  have i0 : input = 17179869184 := rfl
  have cc : bw bCount = 808 := rfl
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨m6, h6, h7⟩ := all_ok h
  obtain ⟨z1, k1⟩ := zeros_ok (p := zRoot) (by decide) F h1
  obtain ⟨z2, k2⟩ := zeros_ok (p := zNul) (by decide) k1.flat h2
  obtain ⟨v, hv, w3, k3⟩ := put_word (by decide) k2.flat h3
  cases hv
  obtain ⟨v, hv, w4, k4⟩ := put_word (by decide) k3.flat h4
  cases hv
  have K4_ : Keeps exitsW g m4 := (((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))).trans (k4.mono (by decide))
  have y4 : wd m4 yCheck = some (.ofNat a) := by rw [K4_.wd F (by decide) (by decide)]; exact hy
  obtain ⟨v, hv, w5, k5⟩ := put_word (by decide) k4.flat h5
  have far : ∀ {W : List (Nat × Nat)} {p k : Nat}, (∀ w ∈ W, w.1 + w.2 ≤ input) → input ≤ p → Off W p k := fun hW hp w hw => .inr (Nat.le_trans (hW w hw) hp)
  have hv : v = .ofNat c := by
    rw [w8, show check = at_ yCheck from rfl, ld_at y4, off_nat (by decide), ofNat_add] at hv
    have : wd m4 (a + bw bCount) = some v := hv
    rw [K4_.wd F (by omega) (far (by decide) (by omega)), hn] at this; exact (Option.some.inj this).symm
  subst hv
  have K5 := K4_.trans (k5.mono (W' := exitsW) (by decide))
  have dz : ∀ {x : GuestMem} {p : Nat}, Flat x → p < 2 ^ 41 → (∀ i, i < 4 → wd x (p + 8 * i) = some 0) → dgOf x (.ofNat p) = Dg.zero := fun Fx _ h => (dgOf_load Fx (x := fun _ => 0) fun i hi => by rw [ofNat_add]; exact h i hi).trans rfl
  have r5 : dgOf m5 (.ofNat zRoot) = Dg.zero := by
    rw [k5.dg (by decide) (by decide), k4.dg (by decide) (by decide), k3.dg (by decide) (by decide), k2.dg (by decide) (by decide)]; exact dz k1.flat (by decide) z1
  have u5 : dgOf m5 (.ofNat zNul) = Dg.zero := by
    rw [k5.dg (by decide) (by decide), k4.dg (by decide) (by decide), k3.dg (by decide) (by decide)]; exact dz k2.flat (by decide) z2
  have tv : ∀ {x : GuestMem}, wd x yLeft = some (.ofNat c) → (Kit.ne (at_ yLeft) 256).val x = some (c != 256) ∧ (Kit.eq (at_ yLeft) 256).val x = some (c == 256) := fun {x} e => by
    simp only [Test.val, Kit.ne, Kit.eq, at_val, e, Option.bind_some]
    have : UInt64.ofNat c = 256 ↔ c = 256 := ⟨fun h => by have := congrArg UInt64.toNat h; rw [lit_toNat (by omega)] at this; exact this, fun h => by rw [h]; rfl⟩
    refine ⟨?_, ?_⟩
    · show some (UInt64.ofNat c != 256) = _
      by_cases q : c = 256
      · subst q; rfl
      · have : UInt64.ofNat c ≠ 256 := fun h => q (this.1 h)
        rw [show (UInt64.ofNat c != 256) = true from bne_iff_ne.mpr this, show (c != 256) = true from bne_iff_ne.mpr q]
    · show some (UInt64.ofNat c == 256) = _
      by_cases q : c = 256
      · subst q; rfl
      · have : UInt64.ofNat c ≠ 256 := fun h => q (this.1 h)
        rw [show (UInt64.ofNat c == 256) = false from beq_eq_false_iff_ne.mpr this, show (c == 256) = false from beq_eq_false_iff_ne.mpr q]
  rw [tree_lev]
  by_cases q : c = 256
  · rcases unless_ok h6 with ⟨t, -⟩ | ⟨-, h6⟩
    · rw [(tv w5).1, q] at t; cases t
    have y5 : ∀ x, Keeps [(zRoot, 32)] m5 x → check.val x = some (.ofNat a) := fun x k => by
      rw [show check = at_ yCheck from rfl, at_val, k.wd K5.flat (by decide) (by decide), k5.wd k4.flat (by decide) (by decide)]; exact y4
    obtain ⟨e, k6⟩ := copied_ok K5.flat (by decide) y5 ha (by decide) h6
    have w6 : wd m6 yLeft = some (.ofNat c) := by rw [k6.wd K5.flat (by decide) (by decide)]; exact w5
    rcases unless_ok h7 with ⟨-, e7⟩ | ⟨t, -⟩
    · rw [e7]
      refine ⟨K5.trans (k6.mono (by decide)), ?_⟩
      have cf : bw (bFrontier + 32) = 1080 := rfl
      rw [e, K5.dg (by rw [lit_toNat (by omega)]; exact far (by decide) (by omega)) (by rw [lit_toNat (by omega)]; omega)]
      have := front 8 (Nat.le_refl _) (by rw [q])
      rw [q] at this; exact this
    · rw [(tv w6).2, q] at t; cases t
  · rcases unless_ok h6 with ⟨-, e6⟩ | ⟨t, -⟩
    · rw [e6] at h7
      rcases unless_ok h7 with ⟨t, -⟩ | ⟨-, h7⟩
      · rw [(tv w5).2] at t; simp [q] at t
      have J := rises_ok T H F ha hc z (fun i hi => front i (Nat.le_of_lt hi)) _ _ 0 (by decide)
        ⟨K5, by rw [k5.wd k4.flat (by decide) (by decide), k4.wd k3.flat (by decide) (by decide)]; exact w3, by rw [k5.wd k4.flat (by decide) (by decide)]; exact y4,
          by rw [k5.wd k4.flat (by decide) (by decide)]; exact w4, by rw [Nat.pow_zero, Nat.div_one]; exact w5, by rw [r5, Nat.pow_zero, Nat.div_one]; exact (z c (Nat.le_refl _)).symm, u5⟩ h7
      refine ⟨J.keeps, ?_⟩
      rw [J.root, show c / 2 ^ 8 = 0 by omega]
    · rw [(tv w5).1] at t; simp [q] at t
end

/-! ## The settlement of a vault of entries alone, on symbols

Eight accounts: who sends it, the vault, the new record, the record of the last entry taken, that of the first left behind, the instructions sysvar, the System program, and the check. -/

namespace Settle
open Life (was lam knows keeps fields)

/-- A word of the header, and one of the check. -/
def hd (o : Nat) : V := .old .b8 rData o
def ck (o : Nat) : V := .old .b8 8 o
def isV (a b : V) : Fact := ⟨.eq, a, b, true⟩
def has (o : After) (fs : List Fact) : Bool := fs.all fun f => [f] ∈ o.sym.facts
def four (f : Nat → Fact) : List Fact := (List.range 4).map f

/-- Up to the certificate. -/
def headText : List Stm := settle.list.take 12
def ringV : V := .bin .add (.ptr 2 (vEntries + 1)) (.bin .lsh (.bin .and (was 2 vSeq) (.lit 255)) (.lit 5))
def ws1 : List (Nat × V) := [(countAt, .lit 8), (dataAt, .ptr rData 0), (idAt, .ptr rProg 0), (table + 24, .ptr 4 0), (table + 32, .ptr 5 0), (table + 56, .ptr 8 0), (zProver, .ptr 1 0), (xVault, .ptr 2 0),
  (zRecord, .ptr 3 0), (zBatch, ringV)]
def headOut : After := only (through (regions 8 id) statements [4, 10] 400 20 ⟨start 8 id, [], headText⟩)
def headSays (o : After) : Bool :=
  o.rest = [] && o.sym.cells.all Cell.inHeap && knows o ws1 &&
  has o ([isV (.old .b1 2 (aData + vFrozen)) (.lit 0), isV (hd hSeq) (was 2 vSeq), ⟨.le, was 2 vInbox, hd hInbox, true⟩, ⟨.le, hd hInbox, was 2 vResolved, true⟩] ++
    four (fun j => isV (hd (hInstance + 8 * j)) (.old .b8 2 (aKey + 8 * j))) ++ four (fun j => isV (hd (hPre + 8 * j)) (was 2 (vState + 8 * j)))) &&
  o.log.any fun c => hashes c "SSQHEAD2" 1 headerLen zDigest && (List.range 4).all fun j => Sym.look .b8 0 (zDigest - heap + 8 * j) o.sym.cells = some (.new (c.given + j))

/-- The check, up to the root of the exits. -/
def checkText : List Stm := [must 634 (Kit.eq (at_ countAt) 8), must 635 (Kit.eq ixl (lit (1 + headerLen))), allZero 636 144 ixd hZoda, put yCheck (acct 7)] ++ proved.list.take 13
def ws2 : List (Nat × V) := (yCheck, .ptr 8 0) :: ws1
def checkOut : After := only (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws1, [], checkText⟩)
def checkSays (o : After) : Bool :=
  o.rest = [] && o.sym.cells.all Cell.inHeap && knows o ws2 && spares o zDigest 64 &&
  has o ([isV (ck (cw 0)) (.lit checkTag), isV (ck (cw kPhase)) (.lit (.ofNat kSettled)), isV (ck (bw bSeq)) (hd hSeq), isV (ck (bw bInbox)) (hd hInbox), isV (ck (bw bTotal)) (hd hTotal)] ++
    four (fun j => isV (ck (aOwner + 8 * j)) (.old .b8 rProg (8 * j))) ++ four (fun j => isV (ck (bw bVault + 8 * j)) (hd (hInstance + 8 * j))) ++
    four (fun j => isV (ck (bw bPre + 8 * j)) (was 2 (vState + 8 * j))) ++ four (fun j => isV (ck (bw bPost + 8 * j)) (hd (hPost + 8 * j))))

/-- The root is the header's, and the batch is of entries alone. -/
def rootText : List Stm := [same 479 32 (lit zRoot) ixd 0 hExits, put zSettler (check + lit (cw kPayer)), must 637 (Kit.eq (w8 check (bw bEntries)) 1)]
def ws3 : List (Nat × V) := (zSettler, .ptr 8 (cw kPayer)) :: ws2
def rootOut : After := only (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws2, [], rootText⟩)
def rootSays (o : After) : Bool :=
  o.rest = [] && o.sym.cells.all Cell.inHeap && knows o ws3 && spares o zDigest 64 && has o (isV (ck (bw bEntries)) (.lit 1) :: four (fun j => isV (.old .b8 0 (zRoot - heap + 8 * j)) (hd (hExits + 8 * j))))

/-- The clock, what waits, and what is paid. -/
def timeText : List Stm := (settle.list.drop 14).take 9
def timeOuts : List After := (through (regions 8 id) statements [4, 10] 400 30 ⟨words ws3, [], timeText⟩).getD []
/-- `x` and `n` more, or the largest word: with what was found of it. -/
def sums (x n : V) : List (V × Fact) := [(.bin .add x n, ⟨.le, n, .bin .sub Life.most x, true⟩), (.bin .add (.bin .sub Life.most n) n, ⟨.le, n, .bin .sub Life.most x, false⟩)]
def entryV : V := .old .b1 2 (aData + vEntries)
/-- The call finds the address of an entry's number, at `third`, whose key is that of account `r`. -/
def seeks (o : After) (c : Call) (third : V) (r : Nat) : Bool :=
  c.name = sysFindPda && c.args = [.lit (.ofNat slices), .lit (.ofNat 3), .ptr rProg 0, .lit (.ofNat pdaAt), .lit (.ofNat bumpAt)] && c.cells.all Cell.inHeap &&
  c.notes = (List.range 4).map (fun j => (0, pdaAt - heap + 8 * j)) &&
  knows ⟨⟨c.cells, [], 0⟩, [], []⟩ [(nameAt 0, .lit (word "SSQDEPST")), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr 2 aKey), (slices + 24, .lit 32), (slices + 32, third), (slices + 40, .lit 8)] &&
  has o (four fun j => isV (.old .b8 r (aKey + 8 * j)) (.new (c.given + j)))
def lastV : V := .bin .sub (hd hInbox) (.lit 1)

def clockSays (o : After) : Bool := Sym.look .b8 0 (zNow - heap) o.sym.cells = some (.new 0) &&
  o.log.any fun c => c.name = sysClock && c.args = [.lit (.ofNat clockAt)] && c.given = 0 && c.notes = [(0, clockAt - heap), (0, clockAt + 32 - heap)] && c.cells.all Cell.inHeap
def waitSays (o : After) : Bool :=
  has o [⟨.ge, hd hInbox, was 2 vDeposits, true⟩] ||
  (has o (isV (was 5 dIndex) (hd hInbox) :: four (fun j => isV (.old .b8 5 (aOwner + 8 * j)) (.old .b8 rProg (8 * j)))) && (o.log.any fun c => seeks o c (.ptr 5 (aData + dIndex)) 5) &&
    (sums (was 5 dSlot) (was 2 vWindow)).any fun (a, f) => (sums a (was 2 vKeys)).any fun (b, f') => has o [f, f', ⟨.le, .new 0, b, true⟩])
def paidSays (o : After) (s : V) : Bool := Sym.look .b8 0 (zSum - heap) o.sym.cells = some s && Sym.look .b8 0 (zSum2 - heap) o.sym.cells = some (.bin .add (was 2 vExited) (hd hTotal)) &&
  has o [⟨.le, hd hTotal, .bin .sub Life.most (was 2 vExited), true⟩, ⟨.le, .bin .add (was 2 vExited) (hd hTotal), s, true⟩]
def takenSays (o : After) : Bool :=
  (paidSays o (was 2 vTaken) && has o [⟨.ne, hd hInbox, was 2 vInbox, false⟩]) ||
  (paidSays o (was 4 dSum) && has o [⟨.eq, hd hInbox, was 2 vInbox, false⟩, ⟨.ge, .old .b8 4 aLen, .lit (.ofNat depositLen), true⟩] &&
    o.log.any fun c => seeks o c (.lit (.ofNat zUntil)) 4 && knows ⟨⟨c.cells, [], 0⟩, [], []⟩ [(zUntil, lastV)])
def timeSays (o : After) : Bool :=
  has o [⟨.eq, entryV, .lit 1, false⟩] || has o [⟨.ne, hd hInbox, was 2 vInbox, true⟩, ⟨.eq, hd hInbox, was 2 vInbox, true⟩] ||
  (o.rest = [] && o.sym.cells.all Cell.inHeap && knows o ws3 && spares o zDigest 32 && clockSays o && waitSays o && takenSays o)

/-- The record of a batch that pays something: its account, then its words. -/
def recordPart : Stm := match settle.list[23]? with | some (Stm.unless _ s) => s | _ => .skip
def batchWs : List (Nat × V) := [(nameAt 0, .lit (word "SSQBATCH")), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr 2 aKey), (slices + 24, .lit 32), (slices + 32, .ptr 2 (aData + vSeq)), (slices + 40, .lit 8)]
def makeOut : After := only (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws3, [], recordPart.list.take 2⟩)
def makeSays (o : After) : Bool :=
  o.rest = [.call 4] && o.sym.cells.all Cell.inHeap && knows o ws3 && spares o zDigest 64 && knows o batchWs && knows o [(cPayer, .ptr 1 0), (cTarget, .ptr 3 0), (cSeeds, .lit 3), (cLen, .lit 176)]
def fillOut : After := only (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws3, [], recordPart.list.drop 2⟩)
def inRoom (r a b : Nat) (c : Cell) : Bool := match c with | .word w r' o _ => (r' == 0 && decide (o + size w ≤ 32768)) || (r' == r && decide (a ≤ o) && decide (o + size w ≤ b)) | _ => false
def fillSays (o : After) : Bool :=
  o.rest = [] && o.sym.cells.all (inRoom 3 aData (sf bClaimed)) && Sym.look .b8 3 (sf bLeft) o.sym.cells = some (hd hTotal) &&
  (List.range 4).all fun j => Sym.look .b8 3 (sf 8 + 8 * j) o.sym.cells = some (.old .b8 0 (zDigest - heap + 8 * j)) && Sym.look .b8 3 (sf bExits + 8 * j) o.sym.cells = some (hd (hExits + 8 * j)) &&
    Sym.look .b8 3 (sf Life.claim.bSettler + 8 * j) o.sym.cells = some (ck (cw kPayer + 8 * j)) && Sym.look .b8 3 (sf bPayer + 8 * j) o.sym.cells = some (.old .b8 1 (aKey + 8 * j))

/-- The vault's words. -/
def stateOut : After := only (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws3, [], (settle.list.drop 24).take 2⟩)
def stateSays (o : After) : Bool := o.rest = [] && o.sym.cells.all (inRoom 2 (aData + vState) (aData + vSeq)) && (List.range 4).all fun j => Sym.look .b8 2 (aData + (vState + 8 * j)) o.sym.cells = some (hd (hPost + 8 * j))
def restOut : After := only (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws3, [], settle.list.drop 27⟩)
def moved_ : List Nat := [vInbox, vTaken, vExited, vSettled, vState, vState + 8, vState + 16, vState + 24]
def restSays (o : After) : Bool :=
  o.rest = [] && o.sym.cells.all (inRoom 2 (aData + vSeq) 10328) && keeps o.sym 2 (fields.filter fun x => !moved_.contains x) && Sym.look .b1 2 (aData + vFrozen) o.sym.cells = some (.old .b1 2 (aData + vFrozen)) &&
  Sym.look .b8 2 (aData + vInbox) o.sym.cells = some (hd hInbox) && Sym.look .b8 2 (aData + vTaken) o.sym.cells = some (.old .b8 0 (zSum - heap)) && Sym.look .b8 2 (aData + vExited) o.sym.cells = some (.old .b8 0 (zSum2 - heap)) &&
  Sym.look .b8 2 (aData + vSettled) o.sym.cells = some (.old .b8 0 (zNow - heap)) && Sym.look .b8 2 (aData + vSeq) o.sym.cells = some (.bin .add (was 2 vSeq) (.lit 1))

theorem settle_runs :
    (through (regions 8 id) statements [4, 10] 400 20 ⟨start 8 id, [], headText⟩ = some [headOut] ∧ headSays headOut = true) ∧
    (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws1, [], checkText⟩ = some [checkOut] ∧ checkSays checkOut = true) ∧
    (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws2, [], rootText⟩ = some [rootOut] ∧ rootSays rootOut = true) ∧
    (through (regions 8 id) statements [4, 10] 400 30 ⟨words ws3, [], timeText⟩ = some timeOuts ∧ timeOuts.all timeSays = true) ∧
    (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws3, [], recordPart.list.take 2⟩ = some [makeOut] ∧ makeSays makeOut = true) ∧
    (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws3, [], recordPart.list.drop 2⟩ = some [fillOut] ∧ fillSays fillOut = true) ∧
    (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws3, [], (settle.list.drop 24).take 2⟩ = some [stateOut] ∧ stateSays stateOut = true) ∧
    (through (regions 8 id) statements [4, 10] 400 20 ⟨words ws3, [], settle.list.drop 27⟩ = some [restOut] ∧ restSays restOut = true) ∧ createRuns 1 3 3 (.lit (.ofNat 176)) = true ∧ outers 8 ws3 = true := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel
end Settle

namespace Settle
open Life (was lam knows keeps fields)

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g m g' : GuestMem} {c D l : Nat} {A L : Nat → Nat}

theorem entries_at {u : GuestMem} {a : Nat} (F : Flat g) (K : Keeps [(heap, 32768)] g u) (ha : input ≤ a ∧ a < 2 ^ 41) (ent : g.load .b1 (.ofNat (a + (aData + vEntries))) = some 1) (hv : wd u xVault = some (.ofNat a)) :
    (Kit.ne (w1 vault (aData + vEntries)) 1).val u = some false ∧ (Kit.eq (w1 vault (aData + vEntries)) 1).val u = some true := by
  have cd : aData = 88 := rfl
  have ce : vEntries = 668 := rfl
  have : (w1 vault (aData + vEntries)).val u = some 1 := by
    rw [w1, show vault = at_ xVault from rfl, ld_at hv, off_nat (by decide), ofNat_add, K.load F (by rw [lit_toNat (by omega)]; exact off_heap (by omega))]; exact ent
  constructor <;> simp only [Test.val, Kit.ne, Kit.eq, this, Option.bind_some] <;> rfl

/-- The accounts of a settlement that carries no signature are eight. -/
theorem count_eight (T : Tidy S) (B : Began g0 g c A L D l) (ent : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1) (r : Runs S statements settle.list g g') : c = 8 := by
  have W := B.walked
  have F := B.flat
  have few := W.few; have high := W.high; have low := W.low
  obtain ⟨n1, d1, u1, e1, ra⟩ := Runs.cons (b := must 630 (Kit.le 7 (at_ countAt))) (k := settle.list.drop 1) r
  obtain ⟨t1, rfl⟩ := must_ok e1
  have c7 : 7 ≤ c := by
    obtain ⟨x, y, h1, h2, h3⟩ := le_held t1
    cases h1
    rw [at_val, W.count] at h2; cases h2
    rw [lit_toNat (n := c) (by omega)] at h3; exact h3
  obtain ⟨n2, d2, u2, e2, rb⟩ := Runs.cons (b := must 631 (Kit.lt (lit headerLen) ixl)) (k := settle.list.drop 2) ra
  obtain ⟨-, rfl⟩ := must_ok e2
  obtain ⟨n3, d3, u3, e3, rc⟩ := Runs.cons (b := put zProver (acct 0)) (k := settle.list.drop 3) rb
  obtain ⟨-, -, -, k3⟩ := put_word (by decide) F e3
  obtain ⟨n4, d4, u4, e4, rd⟩ := Runs.cons (b := put xVault (acct 1)) (k := settle.list.drop 4) rc
  obtain ⟨v, hv, w4, k4⟩ := put_word (by decide) k3.flat e4
  have hv : v = .ofNat (A 1) := by
    rw [show acct 1 = at_ (table + 8 * 1) from rfl, at_val, k3.wd F (by decide) (by decide), W.walk.table 1 (by omega)] at hv
    exact (Option.some.inj hv).symm
  subst hv
  obtain ⟨u, r1, r2⟩ := Runs.cut (a := (settle.list.drop 4).take 8) (b := settle.list.drop 12) rd
  have feet : ((settle.list.drop 4).take 8).all (fun s => match s.foot with
      | some V => V.all fun v => (decide (heap + 288 ≤ v.1) && decide (v.1 + v.2 ≤ own)) || (decide (own + 40 ≤ v.1) && decide (v.1 + v.2 ≤ heap + 32768))
      | none => false) = true := by decide +kernel
  have k5 := runs_foot T (W := [(heap + 288, 2016), (own + 40, 30424)]) (fun s hs => by
    have := List.all_eq_true.mp feet s hs
    split at this
    · rename_i V hV
      refine ⟨V, hV, fun v hv => ?_⟩
      have := List.all_eq_true.mp this v hv
      have co : own = 12884904192 := rfl
      have ch : heap = 12884901888 := rfl
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      rcases this with h | h
      · exact ⟨(heap + 288, 2016), by simp, h.1, Nat.le_trans h.2 (by decide +kernel)⟩
      · exact ⟨(own + 40, 30424), by simp, h.1, Nat.le_trans h.2 (by decide +kernel)⟩
    · cases this) k4.flat r1
  have ch : ∀ {a b : GuestMem} {p : Nat}, heap ≤ p ∧ p + 8 ≤ heap + 32768 → Keeps [(p, 8)] a b → Keeps [(heap, 32768)] a b := fun h k => k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; exact h⟩
  have Ku : Keeps [(heap, 32768)] _ u := ((ch (by decide) k3).trans (ch (by decide) k4)).trans (k5.widen fun w hw => ⟨_, List.mem_singleton_self _, by
    have : ∀ w ∈ [(heap + 288, 2016), (own + 40, 30424)], heap ≤ w.1 ∧ w.1 + w.2 ≤ heap + 32768 := by decide
    exact this w hw⟩)
  have o1 : Off [(heap + 288, 2016), (own + 40, 30424)] xVault 8 := by decide +kernel
  have o2 : Off [(heap + 288, 2016), (own + 40, 30424)] countAt 8 := by decide +kernel
  have xv : wd u xVault = some (.ofNat (A 1)) := (k5.wd (p := xVault) k4.flat (by decide) o1).trans w4
  have cnt : wd u countAt = some (.ofNat c) := 
    (k5.wd (p := countAt) k4.flat (by decide) o2).trans ((k4.wd (p := countAt) k3.flat (by decide) (by decide)).trans ((k3.wd (p := countAt) F (by decide) (by decide)).trans W.count))
  have a1 := W.walk.low 1 (by omega); have t1 := W.walk.top 1 (by omega)
  obtain ⟨h1, -⟩ := entries_at F Ku (by omega) ent xv
  obtain ⟨n5, d5, u5, e5, -⟩ := Runs.cons (b := .unless (Kit.ne (w1 vault (aData + vEntries)) 1) (.all (checkText.take 4 ++ [proved, must 637 (Kit.eq (w8 check (bw bEntries)) 1)]))) (k := settle.list.drop 13) r2
  rcases unless_ok e5 with ⟨t, -⟩ | ⟨-, e5⟩
  · rw [h1] at t; cases t
  · obtain ⟨u6, e6, -⟩ := all_ok (show (Stm.all (must 634 (Kit.eq (at_ countAt) 8) :: _ :: _)).eval S statements (n5 + 1) d5 u = .ok u5 from e5)
    obtain ⟨x, h1, h2⟩ := eq_held (must_ok e6).1
    rw [at_val, cnt] at h1; cases h1
    have := congrArg UInt64.toNat (Option.some.inj h2)
    rw [lit_toNat (show c < 2 ^ 64 by omega)] at this; exact this.symm

theorem eight (W : Walked g 8 A L D l) : ∀ i, i < 8 → input ≤ A i ∧ A i + 10328 + L i ≤ D := fun i hi => by
  have := W.walk.low i hi; have t := W.walk.top i hi; have := W.low
  have i0 : input = 17179869184 := rfl
  simp only [span, aData, growth] at t; omega

theorem has_fact {o : After} {fs : List Fact} (h : has o fs = true) {f : Fact} (hf : f ∈ fs) : [f] ∈ o.sym.facts := of_decide_eq_true (List.all_eq_true.mp h f hf)
theorem four_mem {f : Nat → Fact} {j : Nat} (h : j < 4) : f j ∈ four f := List.mem_map.2 ⟨j, List.mem_range.2 h, rfl⟩

/-- Two words that a handler compared, where both can be read. -/
theorem isV_eq {ε : Env} {a b : V} (h : (isV a b).holds ε) : a.val ε = b.val ε := by simpa [isV, Fact.holds, evalJcc64] using h

theorem env_old {w : MemWidth} {r o : Nat} {x : UInt64} (h : g.load w (.ofNat (baseOf A D l r + o)) = some x) : (V.old w r o).val (envOf A L D l g) = x := by
  show (g.load w (.ofNat (baseOf A D l r + o))).getD 0 = x; rw [h]; rfl

/-- What a settlement has asked before it asks the clock. -/
structure Checked (K : List UInt8 → Nat → UInt64) (g m : GuestMem) (A L : Nat → Nat) (D l : Nat) (es : List Exit) : Prop where
  stage : Stage A L D l g m ws3
  told : Told K g (A 7) es
  room : Roomy 4272 g
  digest : dgOf m (.ofNat zDigest) = K4 K (tagB "SSQHEAD2" ++ bytesAt g (.ofNat (D + 1)) headerLen)
  live : ((V.old .b1 2 (aData + vFrozen)).val (envOf A L D l g)) = 0
  seq : (hd hSeq).val (envOf A L D l g) = (was 2 vSeq).val (envOf A L D l g) ∧ (ck (bw bSeq)).val (envOf A L D l g) = (hd hSeq).val (envOf A L D l g)
  inbox : (was 2 vInbox).val (envOf A L D l g) ≤ (hd hInbox).val (envOf A L D l g) ∧ (hd hInbox).val (envOf A L D l g) ≤ (was 2 vResolved).val (envOf A L D l g)
  total : (ck (bw bTotal)).val (envOf A L D l g) = (hd hTotal).val (envOf A L D l g)
  vault : ∀ j, j < 4 → (ck (bw bVault + 8 * j)).val (envOf A L D l g) = (V.old .b8 2 (aKey + 8 * j)).val (envOf A L D l g)
  pre : ∀ j, j < 4 → (ck (bw bPre + 8 * j)).val (envOf A L D l g) = (was 2 (vState + 8 * j)).val (envOf A L D l g)
  given : Given' (D + 373) g
  tag : TagSame g m
  post : ∀ j, j < 4 → (ck (bw bPost + 8 * j)).val (envOf A L D l g) = (hd (hPost + 8 * j)).val (envOf A L D l g)
  root : dgOf g (.ofNat (D + hExits)) = treeRoot (nodeH K) 8 (leaves K (dgOf g (.ofNat (A 7 + bw bVault))) (wAt g (.ofNat (A 7 + bw bSeq))) es)

/-- What is asked of the check's account before the handler goes by it. -/
structure Proof_ (g : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop where
  ours : ∀ j, j < 4 → ∀ x, wd g (A 7 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y
  tag : ∀ x, wd g (A 7 + cw 0) = some x → x = checkTag
  phase : ∀ x, wd g (A 7 + cw kPhase) = some x → x = .ofNat kSettled
  entries : ∀ x, wd g (A 7 + bw bEntries) = some x → x = 1

def othersPart : Stm := match settle.list[13]? with | some (Stm.unless _ s) => s | _ => .skip

theorem settle_checked (T : Tidy' S) (hK : Hashes S K) (B : Began g0 g 8 A L D l) (q : Same 8 A id) (ent : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1)
    (hcheck : Proof_ g A D l → ∃ es, Told K g (A 7) es) (r : Runs S statements settle.list g g') : ∃ m es, Checked K g m A L D l es ∧ Runs S statements (settle.list.drop 14) m g' := by
  have W := B.walked
  have F := B.flat
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have a1 := eight W 1 (by decide); have a7 := eight W 7 (by decide)
  have m0 : 0 ∈ regions 8 id := List.mem_cons_self
  obtain ⟨⟨run1, says1⟩, ⟨run2, says2⟩, ⟨run3, says3⟩, -⟩ := settle_runs
  -- The heap can be read as far as it is used.
  have ch : ∀ {a b : GuestMem} {p : Nat}, heap ≤ p ∧ p + 8 ≤ heap + 32768 → Keeps [(p, 8)] a b → Keeps [(heap, 32768)] a b := fun h k => k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; exact h⟩
  have R : Roomy 4272 g := by
    obtain ⟨n1, d1, u1, e1, ra⟩ := Runs.cons (b := must 630 (Kit.le 7 (at_ countAt))) (k := settle.list.drop 1) r
    rw [(must_ok e1).2] at ra
    obtain ⟨n2, d2, u2, e2, rb⟩ := Runs.cons (b := must 631 (Kit.lt (lit headerLen) ixl)) (k := settle.list.drop 2) ra
    rw [(must_ok e2).2] at rb
    obtain ⟨n3, d3, u3, e3, rc⟩ := Runs.cons (b := put zProver (acct 0)) (k := settle.list.drop 3) rb
    obtain ⟨-, -, -, k3⟩ := put_word (by decide) F e3
    obtain ⟨n4, d4, u4, e4, rd⟩ := Runs.cons (b := put xVault (acct 1)) (k := settle.list.drop 4) rc
    obtain ⟨-, -, -, k4⟩ := put_word (by decide) k3.flat e4
    obtain ⟨n5, d5, u5, e5, -⟩ := Runs.cons (b := put zRecord (acct 2)) (k := settle.list.drop 5) rd
    obtain ⟨v, -, w, k5⟩ := put_word (by decide) k4.flat e5
    have w : wd u5 (heap + 4264) = some v := w
    exact (((roomy_of k5.flat (o := 4264) (by decide) w).back k5).back k4).back k3
  -- The header.
  obtain ⟨u1, r1, r⟩ := Runs.cut (a := headText) (b := settle.list.drop 12) r
  obtain ⟨ε, v, eb, e0, H1, log, rr⟩ := ran_first T B q run1 r1
  simp only [headSays, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at says1
  obtain ⟨⟨⟨⟨rest, cells⟩, kn⟩, fs⟩, cl, hc, hs, lk⟩ := says1
  rw [rest] at rr
  have rr : u1 = v := rr
  rw [rr] at r
  have S1 : Stage A L D l g v ws1 := Stage.next W F (.refl F) eb e0 H1 cells kn (by decide +kernel)
  have fact1 : ∀ {f : Fact}, [f] ∈ headOut.sym.facts → (f.a.outer 8 && f.b.outer 8) = true → f.holds (envOf A L D l g) := fun h o => stage_fact W F (.refl F) eb e0 H1 h o
  have dig1 : dgOf v (.ofNat zDigest) = K4 K (tagB "SSQHEAD2" ++ bytesAt g (.ofNat (D + 1)) headerLen) := by
    have h := hashed_ok T.tidy hK (log cl hc) m0 (by rw [e0]; exact R) (by decide) hs (by rw [eb]; show input ≤ D ∧ D < 2 ^ 41; omega) (by decide)
    rw [e0, show ε.base rData = D by rw [eb]; rfl] at h
    rw [← h]
    have cz : zDigest = 12884906016 := rfl
    refine dgOf_load S1.keeps.flat fun j hj => ?_
    have := H1.heap_word m0 (by rw [e0]; exact R) (by decide) (p := zDigest + 8 * j) (by omega) (by omega) (by rw [show zDigest + 8 * j - heap = zDigest - heap + 8 * j by omega]; exact of_decide_eq_true (List.all_eq_true.mp lk j (List.mem_range.2 hj)))
    rw [ofNat_add]; exact this
  have word1 : ∀ {u : GuestMem} {ws : List (Nat × V)}, Stage A L D l g u ws → ∀ x ∈ ws, x.1 + 8 ≤ heap + 4272 → wd u x.1 = some (x.2.val (envOf A L D l g)) := fun s x hx h => Life.Says.at_ (s.says x hx).2.2 (R.keeps s.keeps) s.keeps.flat (s.says x hx).1 h
  have xv : ∀ {u : GuestMem} {ws : List (Nat × V)}, Stage A L D l g u ws → (xVault, V.ptr 2 0) ∈ ws → wd u xVault = some (.ofNat (A 1)) := fun s h => by
    rw [word1 s _ h (by decide)]; show some (UInt64.ofNat (baseOf A D l 2 + 0)) = _; rw [base_acct (i := 1) (by decide)]; rfl
  -- It is of entries alone.
  obtain ⟨n2, d2, u2, e2, r⟩ := Runs.cons (b := .unless (Kit.ne (w1 vault (aData + vEntries)) 1) (.all (checkText.take 4 ++ [proved, must 637 (Kit.eq (w8 check (bw bEntries)) 1)]))) (k := settle.list.drop 13) r
  have e2 : (Stm.all (checkText.take 4 ++ [proved, must 637 (Kit.eq (w8 check (bw bEntries)) 1)])).eval S statements (n2 + 1) d2 v = .ok u2 := by
    rcases unless_ok e2 with ⟨t, -⟩ | ⟨-, e⟩
    · rw [(entries_at F S1.keeps (by omega) ent (xv S1 (by decide))).1] at t; cases t
    · exact e
  have rc : Runs S statements (checkText.take 4 ++ [proved, must 637 (Kit.eq (w8 check (bw bEntries)) 1)]) v u2 := Runs.list ⟨_, _, _, e2, rfl⟩
  obtain ⟨u3, rc1, rc2⟩ := rc.cut
  obtain ⟨u4, rp, rm⟩ := Runs.cut (a := [proved]) (b := [must 637 (Kit.eq (w8 check (bw bEntries)) 1)]) rc2
  obtain ⟨u5, rp1, rp2⟩ := Runs.cut (a := proved.list.take 13) (b := exitsRoot :: proved.list.drop 14) rp.list
  -- The check against the header.
  obtain ⟨o, ho, ε2, v2, eb2, e02, H2, -, rr2⟩ := S1.run T W F q (by decide +kernel) run2 (rc1.join rp1)
  have ho := List.mem_singleton.1 ho
  rw [ho] at H2 rr2
  simp only [checkSays, Bool.and_eq_true, decide_eq_true_eq] at says2
  obtain ⟨⟨⟨⟨rest2, cells2⟩, kn2⟩, sp2⟩, fs2⟩ := says2
  rw [rest2] at rr2
  have rr2 : u5 = v2 := rr2
  rw [rr2] at rp2
  have S2 : Stage A L D l g v2 ws2 := Stage.next W F S1.keeps eb2 e02 H2 cells2 kn2 (by decide +kernel)
  have fact2 : ∀ {f : Fact}, [f] ∈ checkOut.sym.facts → (f.a.outer 8 && f.b.outer 8) = true → f.holds (envOf A L D l g) := fun h o => stage_fact W F S1.keeps eb2 e02 H2 h o
  have dig2 : dgOf v2 (.ofNat zDigest) = dgOf v (.ofNat zDigest) := by
    have fr := H2.frame
    rw [e02] at fr
    exact fr.dg (fun w hw => by have := spared H2 sp2 w hw; rw [show (UInt64.ofNat zDigest).toNat = zDigest from rfl]; omega) (by decide)
  have G : Given' (D + 373) g := by
    obtain ⟨u, q1, q2⟩ := Runs.cut (a := proved.list.take 12) (b := [must 478 (Kit.eq (w8 check (bw bTotal)) (w8 ixd hTotal))]) rp1
    obtain ⟨n, d, e⟩ := q2.single
    obtain ⟨t, e⟩ := must_ok e
    rw [← e, rr2] at t
    obtain ⟨x, -, h⟩ := eq_held t
    have dt : wd v2 dataAt = some (.ofNat D) := word1 S2 (dataAt, .ptr rData 0) (by decide) (by decide)
    rw [w8, show ixd = at_ dataAt from rfl, ld_at dt, off_nat (by decide), ofNat_add] at h
    exact given_of (p := D + hTotal) (w := .b8) S2.keeps (by have : hTotal = 365 := rfl; omega) h
  -- The root over the exits.
  obtain ⟨n6, d6, u6, e6, rp3⟩ := Runs.cons (b := exitsRoot) (k := proved.list.drop 14) rp2
  have wcheck : wd v2 yCheck = some (.ofNat (A 7)) := by
    rw [word1 S2 (yCheck, .ptr 8 0) (by decide) (by decide)]; show some (UInt64.ofNat (baseOf A D l 8 + 0)) = _; rw [base_acct (i := 7) (by decide)]; rfl
  have B8 : baseOf A D l 8 = A 7 := base_acct (i := 7) (by decide)
  have B2 : baseOf A D l 2 = A 1 := base_acct (i := 1) (by decide)
  have ckw : ∀ {o : Nat} {x : UInt64}, wd g (A 7 + o) = some x → (ck o).val (envOf A L D l g) = x := fun h => env_old (by rw [B8]; exact h)
  -- After the root.
  have after : ∀ (es : List Exit), Told K g (A 7) es → Keeps exitsW v2 u6 ∧ dgOf u6 (.ofNat zRoot) = treeRoot (nodeH K) 8 (leaves K (dgOf g (.ofNat (A 7 + bw bVault))) (wAt g (.ofNat (A 7 + bw bSeq))) es) := fun es E => by
    refine exitsRoot_ok (g := v2) (a := A 7) (c := es.length) T.tidy hK S2.keeps.flat (by omega) E.few (fun j hj => by unfold leaves; rw [List.getElem?_eq_none hj]) (fun i hi od => ?_) wcheck ?_ e6
    · have cb : bw bFrontier = 824 := rfl
      rw [S2.keeps.dg (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)]; exact E.front i hi od
    · have cb : bw bCount = 808 := rfl
      rw [S2.keeps.wd F (by omega) (off_heap (by omega))]; exact E.count
  have w0 : ∀ {a b : GuestMem}, Keeps exitsW a b → Keeps [(heap, 32768)] a b := fun k => k.widen fun w hw => ⟨_, List.mem_singleton_self _, by
    have : ∀ w ∈ exitsW, heap ≤ w.1 ∧ w.1 + w.2 ≤ heap + 32768 := by decide
    exact this w hw⟩
  -- The check is the one that the premise is about, whose exits are known then: what it says is read before.
  have have_ : ∀ {o : Nat} {x : UInt64} {y : V}, wd g (A 7 + o) = some x → (isV (ck o) y).holds (envOf A L D l g) → x = y.val (envOf A L D l g) := fun h f => (ckw h).symm.trans (isV_eq f)
  -- What is left of the certificate, from a memory in which the words are as they were.
  have rest_ : Keeps exitsW v2 u6 → ∃ v3, Stage A L D l g v3 ws3 ∧ TagSame u6 v3 ∧ dgOf v3 (.ofNat zDigest) = dgOf v2 (.ofNat zDigest) ∧ u2 = v3 ∧ (∀ x, wd g (A 7 + bw bEntries) = some x → x = 1) ∧ dgOf u6 (.ofNat zRoot) = dgOf g (.ofNat (D + hExits)) := fun ke => by
    have S3 : Stage A L D l g u6 ws2 := ⟨S2.keeps.trans (w0 ke), fun x hx => by
      obtain ⟨h1, h2, h3⟩ := S2.says x hx
      have : ∀ x ∈ ws2, Off exitsW x.1 8 := by decide +kernel
      exact ⟨h1, h2, Life.Says.keeps h3 ke S2.keeps.flat (by omega) (this x hx)⟩⟩
    obtain ⟨o, ho, ε3, v3, eb3, e03, H3, -, rr3⟩ := S3.run T W F q (by decide +kernel) run3 (rp3.join rm)
    have ho := List.mem_singleton.1 ho
    rw [ho] at H3 rr3
    simp only [rootSays, Bool.and_eq_true, decide_eq_true_eq] at says3
    obtain ⟨⟨⟨⟨rest3, cells3⟩, kn3⟩, sp3⟩, fs3⟩ := says3
    rw [rest3] at rr3
    refine ⟨v3, Stage.next W F S3.keeps eb3 e03 H3 cells3 kn3 (by decide +kernel), tag_run H3 m0 e03 (by decide +kernel), ?_, rr3, fun x hx => ?_, ?_⟩
    · have fr := H3.frame
      rw [e03] at fr
      rw [fr.dg (fun w hw => by have := spared H3 sp3 w hw; rw [show (UInt64.ofNat zDigest).toNat = zDigest from rfl]; omega) (by decide), ke.dg (by decide) (by decide)]
    · exact have_ hx (stage_fact W F S3.keeps eb3 e03 H3 (has_fact fs3 List.mem_cons_self) (by decide +kernel))
    · refine Life.dg4_congr fun j hj => ?_
      have f := isV_eq (H3.fact (has_fact fs3 (List.mem_cons_of_mem _ (four_mem (f := fun j => isV (.old .b8 0 (zRoot - heap + 8 * j)) (hd (hExits + 8 * j))) hj))))
      have cr : zRoot = 12884906080 := rfl
      have ce : hExits = 333 := rfl
      obtain ⟨x, hx⟩ := (R.keeps S3.keeps).word S3.keeps.flat (p := zRoot + 8 * j) (by omega) (by omega)
      have e1 : (V.old .b8 0 (zRoot - heap + 8 * j)).val ε3 = x := by
        show (ε3.g0.load .b8 (.ofNat (ε3.base 0 + _))).getD 0 = x
        rw [e03, H3.lay.heap, show heap + (zRoot - heap + 8 * j) = zRoot + 8 * j by omega, show u6.load .b8 _ = _ from hx]; rfl
      obtain ⟨y, hy⟩ := G.load F (w := .b8) (p := D + hExits + 8 * j) (by omega) (by simp only [size]; omega)
      have e2 : (hd (hExits + 8 * j)).val ε3 = y := by
        rw [outer_val (v := hd (hExits + 8 * j)) W F S3.keeps eb3 e03 (by simp only [hd, V.outer, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨rfl, by omega⟩)]
        exact env_old (by show g.load .b8 (.ofNat (D + (hExits + 8 * j))) = _; rw [← Nat.add_assoc]; exact hy)
      rw [ofNat_add, ofNat_add, wAt_load S3.keeps.flat hx, wAt_load F hy, ← e1, ← e2]; exact f
  have ke : Keeps exitsW v2 u6 := by
    have ft : (match exitsRoot.foot with | some V => V.all (fun v => exitsW.any fun w => decide (w.1 ≤ v.1 ∧ v.1 + v.2 ≤ w.1 + w.2)) | none => false) = true := by decide +kernel
    split at ft
    · rename_i V hV
      refine (foot_keeps T.tidy _ d6 exitsRoot V hV _ _ S2.keeps.flat e6).widen fun v hv => ?_
      have := List.all_eq_true.mp ft v hv
      simp only [List.any_eq_true, decide_eq_true_eq] at this
      exact this
    · cases ft
  obtain ⟨v3, S3, tag3, dig3, uv, ent3, rt⟩ := rest_ ke
  have tag : TagSame g v3 := (((tag_run H1 m0 e0 (by decide +kernel)).trans (tag_run H2 m0 e02 (by decide +kernel))).trans (tag_off ke S2.keeps.flat (by decide +kernel))).trans tag3
  have ours : ∀ j, j < 4 → ∀ x, wd g (A 7 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y := fun j hj x hx y hy => by
    have f := fact2 (has_fact fs2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (four_mem (f := fun j => isV (ck (aOwner + 8 * j)) (.old .b8 rProg (8 * j))) hj))))))
      (by simp only [isV, ck, V.outer, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨rfl, by simp only [aOwner]; omega⟩, rfl, by omega⟩)
    rw [have_ hx f]; exact env_old hy
  obtain ⟨es, E⟩ := hcheck ⟨ours, fun x hx => have_ hx (fact2 (has_fact fs2 (List.mem_of_getElem? (i := 0) rfl)) (by decide +kernel)),
    fun x hx => have_ hx (fact2 (has_fact fs2 (List.mem_of_getElem? (i := 1) rfl)) (by decide +kernel)), ent3⟩
  -- And the other kinds' part is passed over.
  rw [uv] at r
  obtain ⟨n7, d7, u7, e7, r⟩ := Runs.cons (b := .unless (Kit.eq (w1 vault (aData + vEntries)) 1) othersPart) (k := settle.list.drop 14) r
  have e7 : u7 = v3 := by
    rcases unless_ok e7 with ⟨-, e⟩ | ⟨t, -⟩
    · exact e
    · rw [(entries_at F S3.keeps (by omega) ent (xv S3 (by decide))).2] at t; cases t
  rw [e7] at r
  have p1 := fact1 (has_fact fs (List.mem_of_getElem? (i := 0) rfl)) (by decide +kernel)
  have p2 := fact1 (has_fact fs (List.mem_of_getElem? (i := 1) rfl)) (by decide +kernel)
  have p3 := fact1 (has_fact fs (List.mem_of_getElem? (i := 2) rfl)) (by decide +kernel)
  have p4 := fact1 (has_fact fs (List.mem_of_getElem? (i := 3) rfl)) (by decide +kernel)
  have t3 := isV_eq (fact2 (has_fact fs2 (List.mem_of_getElem? (i := 2) rfl)) (by decide +kernel))
  have t5 := isV_eq (fact2 (has_fact fs2 (List.mem_of_getElem? (i := 4) rfl)) (by decide +kernel))
  have o4 : ∀ {f : Nat → Fact}, (List.range 4).all (fun j => (f j).a.outer 8 && (f j).b.outer 8) = true → ∀ j, j < 4 → ((f j).a.outer 8 && (f j).b.outer 8) = true := fun h j hj => List.all_eq_true.mp h j (List.mem_range.2 hj)
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq] at p3 p4
  refine ⟨v3, es, ⟨S3, E, R, by rw [dig3, dig2, dig1], isV_eq p1, ⟨isV_eq p2, t3⟩, ⟨p3, p4⟩, t5, fun j hj => ?_, fun j hj => ?_, G, tag, fun j hj => ?_, by rw [← rt]; exact (after es E).2⟩, r⟩
  · have a := isV_eq (fact2 (has_fact fs2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (four_mem (f := fun j => isV (ck (bw bVault + 8 * j)) (hd (hInstance + 8 * j))) hj))))) (o4 (f := fun j => isV (ck (bw bVault + 8 * j)) (hd (hInstance + 8 * j))) (by decide +kernel) j hj))
    have b := isV_eq (fact1 (has_fact fs (List.mem_append_left _ (List.mem_append_right _ (four_mem (f := fun j => isV (hd (hInstance + 8 * j)) (.old .b8 2 (aKey + 8 * j))) hj)))) (o4 (f := fun j => isV (hd (hInstance + 8 * j)) (.old .b8 2 (aKey + 8 * j))) (by decide +kernel) j hj))
    exact a.trans b
  · exact isV_eq (fact2 (has_fact fs2 (List.mem_append_left _ (List.mem_append_right _ (four_mem (f := fun j => isV (ck (bw bPre + 8 * j)) (was 2 (vState + 8 * j))) hj)))) (o4 (f := fun j => isV (ck (bw bPre + 8 * j)) (was 2 (vState + 8 * j))) (by decide +kernel) j hj))
  · exact isV_eq (fact2 (has_fact fs2 (List.mem_append_right _ (four_mem (f := fun j => isV (ck (bw bPost + 8 * j)) (hd (hPost + 8 * j))) hj))) (o4 (f := fun j => isV (ck (bw bPost + 8 * j)) (hd (hPost + 8 * j))) (by decide +kernel) j hj))
end
end Settle

namespace Settle
open Life (was lam knows keeps fields)

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g m g' : GuestMem} {D l : Nat} {A L : Nat → Nat}

/-- The record's key is the address of an entry's number. -/
theorem seeks_ok (T : Tidy' S) (W : Walked g 8 A L D l) (F : Flat g) (Km : Keeps [(heap, 32768)] g m) (R : Roomy 4272 g) (G : Given' (D + 373) g) {ε : Env} {o : After} {v : GuestMem} (eb : ε.base = baseOf A D l) (e0 : ε.g0 = m)
    (H : Holds ε (regions 8 id) o.sym v) {cl : Call} (hc : cl.holds S ε (regions 8 id)) {third : V} {r p : Nat} (is : seeks o cl third (r + 1) = true) (hr : r < 8) (h3 : third.val ε = .ofNat p) :
    ∃ u, Holds ε (regions 8 id) (⟨⟨cl.cells, [], 0⟩, [], []⟩ : After).sym u ∧ Keeps [(heap, 32768)] g u ∧
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), bytesAt u (.ofNat p) 8] (dgOf g (.ofNat (A r + aKey))) := by
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have ck : aKey = 8 := rfl
  have a1 := eight W 1 (by decide); have ar := eight W r hr
  obtain ⟨u, w, H', call, gave⟩ := hc
  simp only [seeks, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩ := is
  have ku := H'.only_heap i3
  rw [e0] at ku
  have Ku := Km.trans ku
  have H0 : Holds ε (regions 8 id) (⟨⟨cl.cells, [], 0⟩, [], []⟩ : After).sym u := ⟨H'.flat, H'.flat0, H'.lay, H'.reads, H'.frame, fun _ h => by cases h⟩
  refine ⟨u, H0, Ku, ?_⟩
  have kn := Life.knows_says H0 List.mem_cons_self i5
  have w' : ∀ {x : Nat × V} {i : Nat}, ([(nameAt 0, .lit (word "SSQDEPST")), (slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr 2 aKey), (slices + 24, .lit 32), (slices + 32, third), (slices + 40, .lit 8)] : List (Nat × V))[i]? = some x →
      wd u x.1 = some (x.2.val ε) := fun {x i} h => by
    have hx := List.mem_of_getElem? h
    refine Life.Says.at_ (kn x hx).2.2 (R.keeps Ku) Ku.flat (kn x hx).1 ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  rw [i1, i2] at call
  have call : S sysFindPda [.ofNat slices, .ofNat 3, .ofNat (D + l), .ofNat pdaAt, .ofNat bumpAt] u = some (0, w) := by
    rw [← call]; simp only [List.map_cons, List.map_nil, V.val, Env.at_, eb]; rfl
  have a := derived_at (S := S) (g := u) (m := w) Ku.flat (k1 := A 1 + aKey) (k2 := p) (pr := D + l) (n2 := 8) (name := "SSQDEPST") (w' (i := 1) rfl) (w' (i := 2) rfl)
    (by rw [w' (i := 3) rfl]; show some (UInt64.ofNat (ε.base 2 + _)) = _; rw [eb, base_acct (i := 1) (by decide)]) (w' (i := 4) rfl) (by rw [w' (i := 5) rfl]; exact congrArg some h3) (w' (i := 6) rfl) (w' (i := 0) rfl) call
  rw [show (8 : UInt64).toNat = 8 from rfl, Ku.dg (a := .ofNat (D + l)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega),
    Ku.dg (a := .ofNat (A 1 + aKey)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega)] at a
  have key : dgOf w (.ofNat pdaAt) = dgOf g (.ofNat (A r + aKey)) := by
    refine Life.dg4_congr fun j hj => ?_
    obtain ⟨x, hx⟩ := G.load F (w := .b8) (p := A r + (aKey + 8 * j)) (by omega) (by simp only [size]; omega)
    have f := isV_eq (H.fact (has_fact i6 (four_mem (f := fun j => isV (.old .b8 (r + 1) (aKey + 8 * j)) (.new (cl.given + j))) hj)))
    have e1 : (V.old .b8 (r + 1) (aKey + 8 * j)).val ε = x := by
      rw [outer_val (c := 8) W F Km eb e0 (by simp only [V.outer, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; exact ⟨.inr ⟨by omega, by omega⟩, by omega⟩)]
      exact env_old (by rw [base_acct (by omega)]; exact hx)
    rw [e1] at f
    have z := gave j 0 (pdaAt - heap + 8 * j) (by rw [i4, List.getElem?_map, List.getElem?_range hj]; rfl)
    have Kw := T.tidy sysFindPda _ [(3, 32), (4, 1)] u 0 w Ku.flat rfl call
    have cp : pdaAt = 12884902904 := rfl
    obtain ⟨y, hy⟩ := ((R.keeps Ku).keeps Kw).word Kw.flat (p := pdaAt + 8 * j) (by omega) (by omega)
    rw [ofNat_add, ofNat_add, Nat.add_assoc, wAt_load Kw.flat hy, wAt_load F hx, f]
    show y = ε.gave _
    rw [z, show ε.at_ 0 (pdaAt - heap + 8 * j) = .ofNat (pdaAt + 8 * j) by show UInt64.ofNat (ε.base 0 + _) = _; rw [H'.lay.heap]; exact congrArg _ (by omega), show w.load .b8 _ = _ from hy]; rfl
  rwa [key] at a

/-- One more, or the largest word: never more than the sum. -/
theorem sums_le {ε : Env} {x n a : V} {f : Fact} (h : (a, f) ∈ sums x n) (hf : f.holds ε) : (a.val ε).toNat ≤ (x.val ε).toNat + (n.val ε).toNat := by
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hx := (x.val ε).toNat_lt; have hn := (n.val ε).toNat_lt
  have sb : ∀ y : UInt64, ((0xffffffffffffffff : UInt64) - y).toNat = 2 ^ 64 - 1 - y.toNat := fun y => by
    have := y.toNat_lt; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big]
  simp only [sums, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show (x.val ε + n.val ε).toNat ≤ _
    rw [UInt64.toNat_add]; exact Nat.mod_le _ _
  · have hf : decide (n.val ε ≤ 0xffffffffffffffff - x.val ε) = false := hf
    have hf : ¬ (n.val ε).toNat ≤ _ := fun h => absurd (UInt64.le_iff_toNat_le.mpr h) (of_decide_eq_false hf)
    rw [sb] at hf
    show ((0xffffffffffffffff - n.val ε) + n.val ε).toNat ≤ _
    rw [UInt64.toNat_add, sb]; omega

/-- A word of `g`, as the run has it. -/
abbrev inG (A L : Nat → Nat) (D l : Nat) (g : GuestMem) (v : V) : UInt64 := v.val (envOf A L D l g)

/-- The clock was told, and what waits and what is paid was compared: `m` is the memory then. -/
structure Timed_ (S : Runtime) (g m : GuestMem) (A L : Nat → Nat) (D l : Nat) (now s s2 : UInt64) : Prop where
  stage : Stage A L D l g m ws3
  words : wd m zNow = some now ∧ wd m zSum = some s ∧ wd m zSum2 = some s2
  clock : Clock S now.toNat
  sum : s2.toNat = (inG A L D l g (was 2 vExited)).toNat + (inG A L D l g (hd hTotal)).toNat ∧ s2.toNat ≤ s.toNat
  waits : (inG A L D l g (was 2 vDeposits)).toNat ≤ (inG A L D l g (hd hInbox)).toNat ∨
    (inG A L D l g (was 5 dIndex) = inG A L D l g (hd hInbox) ∧ (∀ j, j < 4 → inG A L D l g (.old .b8 5 (aOwner + 8 * j)) = inG A L D l g (.old .b8 rProg (8 * j))) ∧
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (inG A L D l g (hd hInbox))] (dgOf g (.ofNat (A 4 + aKey))) ∧
      now.toNat ≤ (inG A L D l g (was 5 dSlot)).toNat + (inG A L D l g (was 2 vWindow)).toNat + (inG A L D l g (was 2 vKeys)).toNat)
  taken : (inG A L D l g (hd hInbox) = inG A L D l g (was 2 vInbox) ∧ s = inG A L D l g (was 2 vTaken)) ∨
    (inG A L D l g (hd hInbox) ≠ inG A L D l g (was 2 vInbox) ∧ depositLen ≤ (inG A L D l g (.old .b8 4 aLen)).toNat ∧ s = inG A L D l g (was 4 dSum) ∧
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (inG A L D l g (hd hInbox) - 1)] (dgOf g (.ofNat (A 3 + aKey))))

theorem settle_timed (T : Tidy' S) (W : Walked g 8 A L D l) (F : Flat g) (q : Same 8 A id) (ent : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1) {es : List Exit} (C : Checked K g m A L D l es)
    (r : Runs S statements (settle.list.drop 14) m g') : ∃ m2 now s s2, Timed_ S g m2 A L D l now s s2 ∧ dgOf m2 (.ofNat zDigest) = dgOf m (.ofNat zDigest) ∧ TagSame m m2 ∧ Runs S statements (settle.list.drop 23) m2 g' := by
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have m0 : 0 ∈ regions 8 id := List.mem_cons_self
  obtain ⟨-, -, -, ⟨run4, says⟩, -, -, -, -, -, ow3⟩ := settle_runs
  obtain ⟨m2, r1, r2⟩ := Runs.cut (a := timeText) (b := settle.list.drop 23) r
  have Km := C.stage.keeps
  have R := C.room
  have G := C.given
  obtain ⟨o, ho, ε, v, eb, e0, H, log, rr⟩ := C.stage.run T W F q ow3 run4 r1
  have says := List.all_eq_true.mp says o ho
  have fact : ∀ {f : Fact}, [f] ∈ o.sym.facts → (f.a.outer 8 && f.b.outer 8) = true → f.holds (envOf A L D l g) := fun h o => stage_fact W F Km eb e0 H h o
  have ov : ∀ {v : V}, v.outer 8 = true → v.val ε = inG A L D l g v := fun h => outer_val W F Km eb e0 h
  have B2 : baseOf A D l 2 = A 1 := base_acct (i := 1) (by decide)
  have B5 : baseOf A D l 5 = A 4 := base_acct (i := 4) (by decide)
  have a4 := eight W 4 (by decide)
  simp only [timeSays, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at says
  rcases says with (bad | bad) | ⟨⟨⟨⟨⟨⟨rest, cells⟩, kn⟩, sp⟩, clk⟩, wt⟩, tk⟩
  · -- It is of entries alone.
    exfalso
    have f := fact (has_fact bad List.mem_cons_self) (by decide +kernel)
    have e : inG A L D l g entryV = 1 := env_old (by rw [B2]; exact ent)
    simp only [Fact.holds, evalJcc64] at f
    rw [show entryV.val (envOf A L D l g) = 1 from e] at f; exact absurd f (by show ¬ ((1 : UInt64) == 1) = false; decide)
  · exfalso
    have f1 := fact (has_fact bad List.mem_cons_self) (by decide +kernel)
    have f2 := isV_eq (fact (has_fact bad (List.mem_of_getElem? (i := 1) rfl)) (by decide +kernel))
    simp only [Fact.holds, evalJcc64] at f1
    rw [f2] at f1; simp at f1
  rw [rest] at rr
  have rr : m2 = v := rr
  rw [rr] at r2
  have S4 : Stage A L D l g v ws3 := Stage.next W F Km eb e0 H cells kn ow3
  have Rε : Roomy 4272 ε.g0 := by rw [e0]; exact R.keeps Km
  have at_h : ∀ {p : Nat} {x : V}, heap ≤ p → p + 8 ≤ heap + 4272 → Sym.look .b8 0 (p - heap) o.sym.cells = some x → wd v p = some (x.val ε) := fun a b l => H.heap_word m0 Rε (by decide) a b l
  have dig : dgOf v (.ofNat zDigest) = dgOf m (.ofNat zDigest) := by
    have fr := H.frame
    rw [e0] at fr
    exact fr.dg (fun w hw => by have := spared H sp w hw; rw [show (UInt64.ofNat zDigest).toNat = zDigest from rfl]; exact this) (by decide)
  have tag : TagSame m v := tag_run H m0 e0 (by
    have : timeOuts.all tagFree = true := by decide +kernel
    exact List.all_eq_true.mp this o ho)
  -- The clock.
  simp only [clockSays, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at clk
  obtain ⟨nw, cl, hc, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := clk
  have now_ : wd v zNow = some (ε.gave 0) := at_h (by decide) (by decide) nw
  have clock : Clock S (ε.gave 0).toNat := by
    obtain ⟨u, w, H', call, gave⟩ := log cl hc
    rw [c1, c2] at call
    have call : S sysClock [.ofNat clockAt] u = some (0, w) := call
    have ku := H'.only_heap c5
    rw [e0] at ku
    have Kw := T.tidy sysClock _ [(0, 40)] u 0 w ku.flat rfl call
    obtain ⟨x, hx⟩ := ((R.keeps (Km.trans ku)).keeps Kw).word Kw.flat (p := clockAt) (by decide) (by decide)
    have z := gave 0 0 (clockAt - heap) (by rw [c4]; rfl)
    rw [c3, show ε.at_ 0 (clockAt - heap) = .ofNat clockAt by show UInt64.ofNat (ε.base 0 + _) = _; rw [H'.lay.heap]; rfl, show w.load .b8 _ = _ from hx] at z
    exact ⟨u, w, x, call, hx, by rw [show ε.gave 0 = x from z]⟩
  -- What waits.
  have waits : (inG A L D l g (was 2 vDeposits)).toNat ≤ (inG A L D l g (hd hInbox)).toNat ∨
    (inG A L D l g (was 5 dIndex) = inG A L D l g (hd hInbox) ∧ (∀ j, j < 4 → inG A L D l g (.old .b8 5 (aOwner + 8 * j)) = inG A L D l g (.old .b8 rProg (8 * j))) ∧
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (inG A L D l g (hd hInbox))] (dgOf g (.ofNat (A 4 + aKey))) ∧
      (ε.gave 0).toNat ≤ (inG A L D l g (was 5 dSlot)).toNat + (inG A L D l g (was 2 vWindow)).toNat + (inG A L D l g (was 2 vKeys)).toNat) := by
    simp only [waitSays, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, Prod.exists] at wt
    rcases wt with h | ⟨⟨h, cl, hc, sk⟩, a, f, haf, b, f', hbf, fs⟩
    · have f := fact (has_fact h List.mem_cons_self) (by decide +kernel)
      simp only [Fact.holds, evalJcc64, decide_eq_true_eq] at f
      exact .inl (UInt64.le_iff_toNat_le.mp f)
    · have ix : inG A L D l g (was 5 dIndex) = inG A L D l g (hd hInbox) := isV_eq (fact (has_fact h List.mem_cons_self) (by decide +kernel))
      refine .inr ⟨ix, fun j hj => isV_eq (fact (has_fact h (List.mem_cons_of_mem _ (four_mem (f := fun j => isV (.old .b8 5 (aOwner + 8 * j)) (.old .b8 rProg (8 * j))) hj))) ?_), ?_, ?_⟩
      · have : ∀ j, j < 4 → ((isV (.old .b8 5 (aOwner + 8 * j)) (.old .b8 rProg (8 * j))).a.outer 8 && (isV (.old .b8 5 (aOwner + 8 * j)) (.old .b8 rProg (8 * j))).b.outer 8) = true := by decide +kernel
        exact this j hj
      · obtain ⟨u, -, Ku, der⟩ := seeks_ok (r := 4) (p := A 4 + (aData + dIndex)) T W F Km R G eb e0 H (log cl hc) sk (by decide) (by show UInt64.ofNat (ε.base 5 + _) = _; rw [eb, B5])
        have cd : aData + dIndex = 96 := rfl
        obtain ⟨x, hx⟩ := G.load F (w := .b8) (p := A 4 + (aData + dIndex)) (by omega) (by simp only [size]; omega)
        have e : inG A L D l g (was 5 dIndex) = x := env_old (by rw [B5]; exact hx)
        rw [bytes_word, wAt_load Ku.flat (show u.load .b8 _ = some x by rw [Ku.load F (by rw [lit_toNat (by omega)]; exact off_heap (by omega))]; exact hx), ← e, ix] at der
        exact der
      · have h1 := sums_le haf (H.fact (has_fact fs List.mem_cons_self))
        have h2 := sums_le hbf (H.fact (has_fact fs (List.mem_of_getElem? (i := 1) rfl)))
        have h3 := H.fact (has_fact fs (List.mem_of_getElem? (i := 2) rfl))
        simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h3
        rw [ov (v := was 5 dSlot) (by decide +kernel), ov (v := was 2 vWindow) (by decide +kernel)] at h1
        rw [ov (v := was 2 vKeys) (by decide +kernel)] at h2
        have h3 : (ε.gave 0).toNat ≤ (b.val ε).toNat := h3
        omega
  -- What is paid.
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have paid : ∀ {s : V}, s.outer 8 = true → paidSays o s = true → wd v zSum = some (inG A L D l g s) ∧ wd v zSum2 = some (inG A L D l g (was 2 vExited) + inG A L D l g (hd hTotal)) ∧
      (inG A L D l g (was 2 vExited) + inG A L D l g (hd hTotal)).toNat = (inG A L D l g (was 2 vExited)).toNat + (inG A L D l g (hd hTotal)).toNat ∧
      (inG A L D l g (was 2 vExited) + inG A L D l g (hd hTotal)).toNat ≤ (inG A L D l g s).toNat := fun {s} os h => by
    simp only [paidSays, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨l1, l2⟩, fs⟩ := h
    have f1 := fact (has_fact fs List.mem_cons_self) (by decide +kernel)
    have f2 := fact (has_fact fs (List.mem_of_getElem? (i := 1) rfl)) (by simp only [Bool.and_eq_true]; exact ⟨by decide +kernel, os⟩)
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at f1 f2
    have f1 : (inG A L D l g (hd hTotal)).toNat ≤ ((0xffffffffffffffff : UInt64) - inG A L D l g (was 2 vExited)).toNat := f1
    have := (inG A L D l g (was 2 vExited)).toNat_lt
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at f1
    refine ⟨by rw [at_h (by decide) (by decide) l1, ov os], by rw [at_h (by decide) (by decide) l2, ov (by decide +kernel)]; rfl, by rw [UInt64.toNat_add]; omega, f2⟩
  simp only [takenSays, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at tk
  rcases tk with ⟨p, h⟩ | ⟨⟨p, h⟩, cl, hc, sk, ku⟩
  · obtain ⟨p1, p2, p3, p4⟩ := paid (by decide +kernel) p
    have f := fact (has_fact h List.mem_cons_self) (by decide +kernel)
    simp only [Fact.holds, evalJcc64] at f
    exact ⟨v, _, _, _, ⟨S4, ⟨now_, p1, p2⟩, clock, ⟨p3, p4⟩, waits, .inl ⟨by simpa using f, rfl⟩⟩, dig, tag, r2⟩
  · obtain ⟨p1, p2, p3, p4⟩ := paid (by decide +kernel) p
    have f := fact (has_fact h List.mem_cons_self) (by decide +kernel)
    have f' := fact (has_fact h (List.mem_of_getElem? (i := 1) rfl)) (by decide +kernel)
    simp only [Fact.holds, evalJcc64] at f f'
    refine ⟨v, _, _, _, ⟨S4, ⟨now_, p1, p2⟩, clock, ⟨p3, p4⟩, waits, .inr ⟨by simpa using f, ?_, rfl, ?_⟩⟩, dig, tag, r2⟩
    · have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true f')
      exact this
    · obtain ⟨u, H', Ku, der⟩ := seeks_ok (r := 3) (p := zUntil) T W F Km R G eb e0 H (log cl hc) sk (by decide) rfl
      have w := Life.Says.at_ ((Life.knows_says H' m0 ku) _ List.mem_cons_self).2.2 (R.keeps Ku) Ku.flat (by decide) (by decide)
      rw [bytes_word, wAt_load Ku.flat w, ov (v := lastV) (by decide +kernel)] at der
      exact der
end
end Settle

namespace Settle
open Life (was lam knows keeps fields)

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g m m' g' : GuestMem} {D l : Nat} {A L : Nat → Nat}

/-- What it writes of the heap is not among these `n` bytes. -/
def calm (o : After) (p n : Nat) : Bool := o.sym.cells.all fun c => match c with
  | .word w r q _ => (decide (1 ≤ r) && decide (r ≤ 8)) || (r == 0 && (decide (heap + q + size w ≤ p) || decide (p + n ≤ heap + q)))
  | _ => false

theorem calmed (W : Walked g 8 A L D l) {ε : Env} {U : List Nat} {o : After} {u : GuestMem} (eb : ε.base = baseOf A D l) (H : Holds ε U o.sym u) {p n : Nat} (h : calm o p n = true) (hp : p + n ≤ input) :
    Off (o.sym.cells.map (·.range ε.base ε.ext)) p n := fun w hw => by
  obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw
  have := List.all_eq_true.mp h cl hc
  have hb : ε.base 0 = heap := H.lay.heap
  cases cl with
  | word w r o v =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with ⟨h1, h2⟩ | ⟨rfl, z⟩
    · obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
      have := eight W i (by omega)
      simp only [Cell.range, eb, base_acct (show i < 32 by omega)]; omega
    · simp only [Cell.range, hb]; omega
  | gone => cases this
  | tail => cases this

/-- The words that are known stay so while the vault's number of the next batch does. -/
theorem ws3_val {a b : GuestMem} (h : a.load .b8 (.ofNat (A 1 + (aData + vSeq))) = b.load .b8 (.ofNat (A 1 + (aData + vSeq)))) : ∀ x ∈ ws3, x.2.val (envOf A L D l a) = x.2.val (envOf A L D l b) := by
  have s : (was 2 vSeq).val (envOf A L D l a) = (was 2 vSeq).val (envOf A L D l b) := by
    show (a.load .b8 (.ofNat (baseOf A D l 2 + _))).getD 0 = (b.load .b8 (.ofNat (baseOf A D l 2 + _))).getD 0
    rw [base_acct (i := 1) (by decide), h]
  intro x hx
  simp only [ws3, ws2, ws1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | skip
  show _ + (((was 2 vSeq).val (envOf A L D l a) &&& 255) <<< _) = _ + (((was 2 vSeq).val (envOf A L D l b) &&& 255) <<< _)
  rw [s]; rfl

/-- The words of a new record: `K` is not asked here. -/
structure NewBatch (S : Runtime) (g m : GuestMem) (A L : Nat → Nat) (D l : Nat) (digest : Dg) : Prop where
  place : Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQBATCH", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 (wAt g (.ofNat (A 1 + (aData + vSeq))))] (dgOf g (.ofNat (A 2 + aKey)))
  nobody : ∀ j, j < 4 → wd g (A 2 + (aOwner + 8 * j)) = some 0
  owner : ∀ j, j < 4 → wd m (A 2 + (aOwner + 8 * j)) = some ((wd g (D + l + 8 * j)).getD 0)
  len : wd m (A 2 + aLen) = some (.ofNat batchLen)
  digest : dgOf m (.ofNat (A 2 + sf 8)) = digest
  exits : dgOf m (.ofNat (A 2 + sf bExits)) = dgOf g (.ofNat (D + hExits))
  settler : dgOf m (.ofNat (A 2 + sf Life.claim.bSettler)) = dgOf g (.ofNat (A 7 + cw kPayer))
  payer : dgOf m (.ofNat (A 2 + sf bPayer)) = dgOf g (.ofNat (A 0 + aKey))
  left : wd m (A 2 + sf bLeft) = wd g (D + hTotal)
  bits : ∀ j, j < 256 → Life.taken m (A 2) j = false

/-- After the record: it was made, where the batch pays something. -/
structure Recorded (S : Runtime) (g m m' : GuestMem) (A L : Nat → Nat) (D l : Nat) : Prop where
  keeps : Keeps [(heap, 32768), (A 2 + 40, 10288), (A 0 + aLamports, 8)] g m'
  says : ∀ x ∈ ws3, heap ≤ x.1 ∧ Says m' .b8 x.1 (x.2.val (envOf A L D l m'))
  long : ∀ i, i < 8 → aData + ((wd m' (A i + aLen)).getD 0).toNat ≤ span (L i)
  same : dgOf m' (.ofNat zDigest) = dgOf m (.ofNat zDigest) ∧ wd m' zSum = wd m zSum ∧ wd m' zSum2 = wd m zSum2 ∧ wd m' zNow = wd m zNow
  tag : TagSame m m'
  record : (inG A L D l g (hd hTotal) = 0 ∧ Keeps [(heap, 32768)] g m') ∨ (inG A L D l g (hd hTotal) ≠ 0 ∧ NewBatch S g m' A L D l (dgOf m (.ofNat zDigest)))

theorem settle_record (T : Tidy' S) (Y : SystemDoes S) (W : Walked g 8 A L D l) (F : Flat g) (q : Same 8 A id) (R : Roomy 4272 g) (G : Given' (D + 373) g) (Z : Stage A L D l g m ws3)
    (r : Runs S statements (settle.list.drop 23) m g') : ∃ m', Recorded S g m m' A L D l ∧ Runs S statements (settle.list.drop 24) m' g' := by
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have m0 : 0 ∈ regions 8 id := List.mem_cons_self
  have a0 := eight W 0 (by decide); have a1 := eight W 1 (by decide); have a2 := eight W 2 (by decide); have a7 := eight W 7 (by decide)
  have cl : aLamports = 72 := rfl
  have co : aOwner = 40 := rfl
  have ck_ : aKey = 8 := rfl
  have ce : aLen = 80 := rfl
  have cd : aData = 88 := rfl
  have cs : vSeq = 368 := rfl
  have ct : hTotal = 365 := rfl
  obtain ⟨-, -, -, -, ⟨run5, says5⟩, ⟨run6, says6⟩, -, -, cr, ow3⟩ := settle_runs
  have Km := Z.keeps
  obtain ⟨n, d, m', e, r⟩ := Runs.cons (b := .unless (Kit.eq (w8 ixd hTotal) 0) recordPart) (k := settle.list.drop 24) r
  have dt : wd m dataAt = some (.ofNat D) := Life.Says.at_ (Z.says (dataAt, .ptr rData 0) (by decide)).2.2 (R.keeps Km) Km.flat (by decide) (by decide)
  obtain ⟨xt, ht⟩ := G.load F (w := .b8) (p := D + hTotal) (by omega) (by simp only [size]; omega)
  have tv : inG A L D l g (hd hTotal) = xt := env_old ht
  have test : (Kit.eq (w8 ixd hTotal) 0).val m = some (xt == 0) := by
    simp only [Test.val, Kit.eq, w8, show ixd = at_ dataAt from rfl, ld_at dt, off_nat (show hTotal < 32768 by decide), ofNat_add, Km.load F (a := .ofNat (D + hTotal)) (w := .b8) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)), ht, Option.bind_some]
    rfl
  have ap : ∀ i j, i < 8 → j < 8 → i ≠ j → A i + 10328 ≤ A j ∨ A j + 10328 ≤ A i := fun i j hi hj ne => by
    have := q.apart i j hi hj rfl rfl ne
    have := W.walk.apart i j hi hj
    simp only [span, aData, growth] at this; omega
  rcases unless_ok e with ⟨t, e⟩ | ⟨t, e⟩
  · -- It pays nothing.
    rw [e] at r
    refine ⟨m, ⟨Km.mono (by simp), fun x hx => ⟨(Z.says x hx).1, ?_⟩, stage_len W F Km, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, .inl ⟨?_, Km⟩⟩, r⟩
    · rw [ws3_val (b := g) (Km.load F (by rw [lit_toNat (by omega)]; exact off_heap (by omega))) x hx]; exact (Z.says x hx).2.2
    · rw [test] at t; rw [tv]; simpa using t
  have nz : xt ≠ 0 := by rw [test] at t; simpa using t
  obtain ⟨m1, r1, r2⟩ := Runs.cut (a := recordPart.list.take 2) (b := recordPart.list.drop 2) (Runs.list ⟨_, _, _, e, rfl⟩)
  -- Its account.
  obtain ⟨o, ho, ε, v, eb, e0, H, -, rr⟩ := Z.run T W F q ow3 run5 r1
  have ho := List.mem_singleton.1 ho
  rw [ho] at H rr
  simp only [makeSays, Bool.and_eq_true, decide_eq_true_eq] at says5
  obtain ⟨⟨⟨⟨⟨rest, cells⟩, kn⟩, sp⟩, k1⟩, k2⟩ := says5
  have Sv : Stage A L D l g v ws3 := Stage.next W F Km eb e0 H cells kn ow3
  have Kv := Sv.keeps
  have s1 := Life.knows_says H m0 k1
  have s2 := Life.knows_says H m0 k2
  rw [rest] at rr
  obtain ⟨n', d', e'⟩ := rr.called_claim (b := createF) rfl
  have B1 : baseOf A D l 1 = A 0 := base_acct (i := 0) (by decide)
  have B2 : baseOf A D l 2 = A 1 := base_acct (i := 1) (by decide)
  have B3 : baseOf A D l 3 = A 2 := base_acct (i := 2) (by decide)
  have B8 : baseOf A D l 8 = A 7 := base_acct (i := 7) (by decide)
  have ptr : ∀ {r p : Nat} {u : GuestMem}, Says u .b8 p ((V.ptr r 0).val ε) → Says u .b8 p (.ofNat (baseOf A D l r)) := fun h => by rwa [show (V.ptr _ 0).val ε = .ofNat (baseOf A D l _) by show UInt64.ofNat (ε.base _ + 0) = _; rw [eb]; rfl] at h
  have idv : Says v .b8 idAt (.ofNat (baseOf A D l rProg)) := (Sv.says (idAt, .ptr rProg 0) (by decide)).2.2
  obtain ⟨made, Kc, again⟩ := create_ok (p := 1) (t := 3) (k := 3) (len := 176) T Y Kv.flat (lay_of W q) (by decide) (by decide) m0 (by decide) (by decide) (by decide) (by decide) (by rw [B1]; omega) (by rw [B3]; omega)
    (by decide) idv (ptr (s2 (cPayer, .ptr 1 0) (by decide)).2.2) (ptr (s2 (cTarget, .ptr 3 0) (by decide)).2.2) (s2 (cSeeds, .lit 3) (by decide)).2.2
    (s2 (cLen, .lit 176) (by decide)).2.2 (by rw [B1]; exact stage_len W F Kv 0 (by decide)) (.inl rfl) cr e'
  rw [B1, B3] at made
  have outs : ∀ w ∈ (createOuts 1 3 176).map (·.range (baseOf A D l) (extOf L)), w = (heap + 24, 8) ∨ w = (heap + 304, 848) ∨ w = (heap + 1784, 48) ∨ w = (A 0 + 72, 8) ∨ w = (A 2 + 40, 224) := fun w hw => by
    simp only [createOuts, List.map_cons, List.map_nil, Span.range, Span.cell, Cell.range, B1, B3, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact hw
  have wide : Keeps [(heap, 32768), (A 2 + 40, 10288), (A 0 + aLamports, 8)] v m1 := Kc.widen fun w hw => by
    rcases outs w hw with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(heap, 32768), by simp, by dsimp only; omega⟩
    · exact ⟨(heap, 32768), by simp, by dsimp only; omega⟩
    · exact ⟨(heap, 32768), by simp, by dsimp only; omega⟩
    · exact ⟨(A 0 + aLamports, 8), by simp, by dsimp only; omega⟩
    · exact ⟨(A 2 + 40, 10288), by simp, by dsimp only; omega⟩
  have K1 : Keeps [(heap, 32768), (A 2 + 40, 10288), (A 0 + aLamports, 8)] g m1 := (Kv.mono (by simp)).trans wide
  have F1 := K1.flat
  have g1 : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p < 2 ^ 41 → (p + size w ≤ A 2 + 40 ∨ A 2 + 10328 ≤ p) → (p + size w ≤ A 0 + 72 ∨ A 0 + 80 ≤ p) → m1.load w (.ofNat p) = g.load w (.ofNat p) := fun {w p} h1 h2 h3 h4 =>
    K1.load F (by rw [lit_toNat (Nat.lt_trans h2 (by decide))]; exact Life.off_three h1 h3 h4)
  have p02 := ap 0 2 (by decide) (by decide) (by decide)
  have p12 := ap 1 2 (by decide) (by decide) (by decide)
  have p10 := ap 1 0 (by decide) (by decide) (by decide)
  have p72 := ap 7 2 (by decide) (by decide) (by decide)
  have p70 := ap 7 0 (by decide) (by decide) (by decide)
  have seq1 : m1.load .b8 (.ofNat (A 1 + (aData + vSeq))) = g.load .b8 (.ofNat (A 1 + (aData + vSeq))) := g1 (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; omega)
  have says1 : ∀ x ∈ ws3, heap ≤ x.1 ∧ Says m1 .b8 x.1 (x.2.val (envOf A L D l m1)) := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := Sv.says x hx
    refine ⟨h1, ?_⟩
    rw [ws3_val seq1 x hx]
    by_cases e : x = (idAt, .ptr rProg 0)
    · subst e; exact again
    · have far : ∀ x ∈ ws3, x ≠ (idAt, .ptr rProg 0) → x.1 + 8 ≤ heap + 24 ∨ (heap + 24 + 8 ≤ x.1 ∧ x.1 + 8 ≤ heap + 304) ∨ heap + 1784 + 48 ≤ x.1 := by decide +kernel
      have := far x hx e
      refine Life.Says.keeps h3 Kc Kv.flat (by omega) fun w hw => ?_
      have top : heap + 32768 ≤ input := by decide
      show x.1 + 8 ≤ w.1 ∨ w.1 + w.2 ≤ x.1
      rcases outs w hw with rfl | rfl | rfl | rfl | rfl
      · exact this.elim .inl fun h => .inr (h.elim (·.1) fun h => Nat.le_trans (by decide) h)
      · exact this.elim (fun h => .inl (Nat.le_trans h (by decide))) fun h => h.elim (fun h => .inl h.2) fun h => .inr (Nat.le_trans (by decide) h)
      · exact this.elim (fun h => .inl (Nat.le_trans h (by decide))) fun h => h.elim (fun h => .inl (Nat.le_trans h.2 (by decide))) .inr
      · exact .inl (Nat.le_trans h2 (Nat.le_trans top (Nat.le_trans a0.1 (Nat.le_add_right _ _))))
      · exact .inl (Nat.le_trans h2 (Nat.le_trans top (Nat.le_trans a2.1 (Nat.le_add_right _ _))))
  have long1 : ∀ i, i < 8 → aData + ((wd m1 (A i + aLen)).getD 0).toNat ≤ span (L i) := fun i hi => by
    by_cases e : i = 2
    · subst e
      rw [made.now.len, Option.getD_some, show (UInt64.ofNat 176).toNat = 176 from rfl]
      simp only [span, aData, growth]; omega
    · have ai := eight W i hi
      have x2 := ap i 2 hi (by decide) e
      have x0 : i = 0 ∨ A i + 10328 ≤ A 0 ∨ A 0 + 10328 ≤ A i := by
        by_cases e0 : i = 0
        · exact .inl e0
        · exact .inr (ap i 0 hi (by decide) e0)
      rw [show wd m1 (A i + aLen) = wd g (A i + aLen) from g1 (w := .b8) (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; rcases x0 with rfl | x0 <;> omega)]
      exact stage_len W F (.refl F) i hi
  -- Its words.
  obtain ⟨o6, ho6, ε6, v6, eb6, ex6, e06, H6, -, rr6⟩ := ran_known T W q F1 long1 (ws := ws3) says1 run6 r2
  have ho6 := List.mem_singleton.1 ho6
  rw [ho6] at H6 rr6
  simp only [fillSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4), List.mem_range] at says6
  obtain ⟨⟨⟨rest6, cells6⟩, l6⟩, w6⟩ := says6
  rw [rest6] at rr6
  have rr6 : m' = v6 := rr6
  rw [rr6] at r
  have K6 : Keeps [(heap, 32768), (A 2 + 88, 144)] m1 v6 := by
    rw [← e06]
    refine H6.frame.widen fun w hw => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
    have := List.all_eq_true.mp cells6 c hc
    have hb : ε6.base 0 = heap := H6.lay.heap
    cases c with
    | word w r o v =>
      have cc : sf bClaimed = 232 := rfl
      simp only [inRoom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with ⟨rfl, z⟩ | ⟨⟨rfl, z⟩, z'⟩
      · exact ⟨(heap, 32768), by simp, by simp only [Cell.range, hb]; omega⟩
      · refine ⟨(A 2 + 88, 144), by simp, ?_⟩
        rw [cc] at z'
        simp only [Cell.range, eb6, B3]; exact ⟨by omega, by rw [Nat.add_assoc (A 2) o, Nat.add_assoc (A 2) 88]; exact Nat.add_le_add_left z' _⟩
    | gone => cases this
    | tail => cases this
  have calm6 := fun p n h hp => calmed W eb6 H6 (p := p) (n := n) h hp
  have fr6 := H6.frame
  rw [e06] at fr6
  have dig6 : Off (fillOut.sym.cells.map (·.range ε6.base ε6.ext)) zDigest 64 := calm6 zDigest 64 (by decide +kernel) (by decide)
  have sub : ∀ {W : List (Nat × Nat)} {p n q k : Nat}, Off W p n → p ≤ q → q + k ≤ p + n → Off W q k := fun h a b w hw => by have := h w hw; omega
  have cz : zDigest = 12884906016 := rfl
  have offc : Off ((createOuts 1 3 176).map (·.range (baseOf A D l) (extOf L))) zDigest 64 := fun w hw => by rcases outs w hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have offv : Off (makeOut.sym.cells.map (·.range ε.base ε.ext)) zDigest 64 := spared H sp
  have frv := H.frame
  rw [e0] at frv
  have keep8 : ∀ {p : Nat}, zDigest ≤ p → p + 8 ≤ zDigest + 64 → wd v6 p = wd m p := fun a b => by
    rw [fr6.wd F1 (by omega) (sub dig6 a b), Kc.wd Kv.flat (by omega) (sub offc a b), frv.wd Km.flat (by omega) (sub offv a b)]
  have digest1 : dgOf m1 (.ofNat zDigest) = dgOf m (.ofNat zDigest) := by
    rw [Kc.dg (by rw [lit_toNat (by omega)]; exact sub offc (Nat.le_refl _) (by omega)) (by rw [lit_toNat (by omega)]; omega), frv.dg (by rw [lit_toNat (by omega)]; exact sub offv (Nat.le_refl _) (by omega)) (by rw [lit_toNat (by omega)]; omega)]
  have K6g : Keeps [(heap, 32768), (A 2 + 40, 10288), (A 0 + aLamports, 8)] g v6 := K1.trans (K6.widen fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨(heap, 32768), by simp, by dsimp only; omega⟩
    · exact ⟨(A 2 + 40, 10288), by simp, by dsimp only; omega⟩)
  have k6 : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p < 2 ^ 41 → p + size w ≤ A 2 + 88 ∨ A 2 + 232 ≤ p → v6.load w (.ofNat p) = m1.load w (.ofNat p) := fun h1 h2 h3 => K6.load F1 (by
    rw [lit_toNat (by omega)]; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> dsimp only <;> omega)
  have kn6 : knows fillOut ws3 = true := by decide +kernel
  have G1 := G.keeps K1
  have there : ∀ {o : Nat}, o + 8 ≤ 10328 → ∃ x, m1.load .b8 (.ofNat (A 2 + o)) = some x := fun ho => G1.load F1 (w := .b8) (by omega) (by simp only [size]; omega)
  have made_ : ∀ {o : Nat} {x : V}, o + 8 ≤ 10328 → Sym.look .b8 3 o fillOut.sym.cells = some x → wd v6 (A 2 + o) = some (x.val ε6) := fun {o x} ho h => by
    obtain ⟨y, hy⟩ := there ho
    have := H6.field (w := .b8) (r := 3) (o := o) (by decide) (by show o + 8 ≤ 10328; exact ho) h (y := y) (by rw [e06]; show m1.load _ (.ofNat (ε6.base _ + _)) = _; rw [eb6, B3]; exact hy)
    rwa [show ε6.at_ 3 o = .ofNat (A 2 + o) by show UInt64.ofNat (ε6.base 3 + _) = _; rw [eb6, B3]] at this
  have val6 : ∀ {r o a : Nat}, baseOf A D l r = a → (V.old .b8 r o).val ε6 = (m1.load .b8 (.ofNat (a + o))).getD 0 := fun h => by show (ε6.g0.load _ (.ofNat (ε6.base _ + _))).getD 0 = _; rw [e06, eb6, h]
  have tag : TagSame m v6 := ((tag_run H m0 e0 (by decide +kernel)).trans (tag_off Kc Kv.flat fun w hw => by
    have t1 : tagAt = heap + 1176 := rfl
    rw [t1]
    rcases outs w hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)).trans (tag_run H6 m0 e06 (by decide +kernel))
  refine ⟨v6, ⟨K6g, fun x hx => ?_, fun i hi => ?_, ⟨?_, keep8 (by decide) (by decide), keep8 (by decide) (by decide), keep8 (by decide) (by decide)⟩, tag, .inr ⟨by rw [tv]; exact nz, ?_⟩⟩, r⟩
  · obtain ⟨h1, h2, h3⟩ := Life.knows_says H6 m0 kn6 x hx
    refine ⟨h1, ?_⟩
    rw [ws3_val (b := m1) (k6 (by omega) (by omega) (by simp only [size]; omega)) x hx]
    have : x.2.val ε6 = x.2.val (envOf A L D l m1) := by
      have o3 : ∀ x ∈ ws3, x.2.before 0 = true := by decide +kernel
      exact Env.Grows.val (ε := envOf A L D l m1) ⟨eb6, ex6, e06, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ (o3 x hx)
    rw [← this]; exact h3
  · have ai := eight W i hi
    have : wd v6 (A i + aLen) = wd m1 (A i + aLen) := k6 (w := .b8) (by omega) (by omega) (by
      simp only [size]
      by_cases e : i = 2
      · subst e; omega
      · have := ap i 2 hi (by decide) e; omega)
    rw [this]; exact long1 i hi
  · rw [fr6.dg (by rw [lit_toNat (by omega)]; exact sub dig6 (Nat.le_refl _) (by omega)) (by rw [lit_toNat (by omega)]; omega), digest1]
  · -- What it is.
    have cb : sf 8 = 96 := rfl
    have ce_ : sf bExits = 128 := rfl
    have cq : sf Life.claim.bSettler = 160 := rfl
    have cp : sf bPayer = 192 := rfl
    have cf : sf bLeft = 224 := rfl
    have cc : sf bClaimed = 232 := rfl
    have hx_ : hExits = 333 := rfl
    have kw : cw kPayer = 96 := rfl
    have four_ : ∀ {o r q a : Nat}, o + 32 ≤ 10328 → baseOf A D l r = a → (∀ j, j < 4 → Sym.look .b8 3 (o + 8 * j) fillOut.sym.cells = some (.old .b8 r (q + 8 * j))) → a + q + 32 ≤ 2 ^ 41 →
        (∀ j, j < 4 → ∃ x, m1.load .b8 (.ofNat (a + q + 8 * j)) = some x) → dgOf v6 (.ofNat (A 2 + o)) = dgOf m1 (.ofNat (a + q)) := fun {o r q a} ho hb h hq hx => by
      refine Life.dg4_congr fun j hj => ?_
      obtain ⟨x, hx⟩ := hx j hj
      have := made_ (by omega) (h j hj)
      rw [val6 hb, ← Nat.add_assoc a, hx] at this
      rw [ofNat_add, ofNat_add, wAt_load F1 hx, Nat.add_assoc, wAt_load K6.flat this]; rfl
    have near : ∀ {p : Nat}, input ≤ p → p + 32 ≤ D + 373 → (∀ j, j < 4 → ∃ x, m1.load .b8 (.ofNat (p + 8 * j)) = some x) := fun h1 h2 j hj => G1.load F1 (w := .b8) (by omega) (by simp only [size]; omega)
    have dg1 : ∀ {p : Nat}, input ≤ p → p < 2 ^ 41 → (p + 32 ≤ A 2 + 40 ∨ A 2 + 10328 ≤ p) → (p + 32 ≤ A 0 + 72 ∨ A 0 + 80 ≤ p) → dgOf m1 (.ofNat p) = dgOf g (.ofNat p) := fun {p} h1 h2 h3 h4 =>
      K1.dg (by rw [lit_toNat (Nat.lt_trans h2 (by decide))]; exact Life.off_three h1 h3 h4) (by rw [lit_toNat (by omega)]; omega)
    obtain ⟨u, call, addr⟩ := made.address
    refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
    · have w' : ∀ x ∈ batchWs, wd v x.1 = some (x.2.val ε) := fun x hx => by
        refine Life.Says.at_ (s1 x hx).2.2 (R.keeps Kv) Kv.flat (s1 x hx).1 ?_
        have : ∀ x ∈ batchWs, x.1 + 8 ≤ heap + 4272 := by decide +kernel
        exact this x hx
      have a := derived_at (S := S) (g := v) (m := u) Kv.flat (k1 := A 1 + aKey) (k2 := A 1 + (aData + vSeq)) (pr := D + l) (n2 := 8) (name := "SSQBATCH") (w' _ (List.mem_of_getElem? (i := 1) rfl)) (w' _ (List.mem_of_getElem? (i := 2) rfl))
        (by rw [w' _ (List.mem_of_getElem? (l := batchWs) (i := 3) rfl)]; show some (UInt64.ofNat (ε.base 2 + _)) = _; rw [eb, B2]) (w' _ (List.mem_of_getElem? (i := 4) rfl))
        (by rw [w' _ (List.mem_of_getElem? (l := batchWs) (i := 5) rfl)]; show some (UInt64.ofNat (ε.base 2 + _)) = _; rw [eb, B2]) (w' _ (List.mem_of_getElem? (i := 6) rfl)) (w' _ (List.mem_of_getElem? (i := 0) rfl)) call
      rw [show (8 : UInt64).toNat = 8 from rfl, Kv.dg (a := .ofNat (D + l)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega),
        Kv.dg (a := .ofNat (A 1 + aKey)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega),
        Kv.bytes (a := .ofNat (A 1 + (aData + vSeq))) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega), bytes_word] at a
      have key : dgOf u (.ofNat pdaAt) = dgOf g (.ofNat (A 2 + aKey)) := Life.dg4_congr fun j hj => by
        obtain ⟨x, a1, a2⟩ := addr j hj
        rw [Kv.wd F (by omega) (off_heap (by omega))] at a1
        rw [ofNat_add, ofNat_add, Nat.add_assoc, wAt_load F a1]
        exact wAt_load (T.tidy sysFindPda _ [(3, 32), (4, 1)] v 0 u Kv.flat rfl call).flat a2
      rwa [key] at a
    · rw [← Kv.wd F (by omega) (off_heap (by omega))]; exact made.nobody j hj
    · rw [show wd v6 (A 2 + (aOwner + 8 * j)) = wd m1 (A 2 + (aOwner + 8 * j)) from k6 (w := .b8) (by omega) (by omega) (by simp only [size]; omega), made.now.owner j hj]
      show some ((wd v (D + l + 8 * j)).getD 0) = _
      rw [Kv.wd F (by omega) (off_heap (by omega))]
    · rw [show wd v6 (A 2 + aLen) = wd m1 (A 2 + aLen) from k6 (w := .b8) (by omega) (by omega) (by simp only [size]; omega)]; exact made.now.len
    · rw [← digest1, show zDigest = heap + (zDigest - heap) from rfl]
      refine four_ (r := 0) (by omega) rfl (fun j hj => (w6 j hj).1.1.1) (by omega) fun j hj => ?_
      exact (R.keeps K1).word F1 (by omega) (by omega)
    · rw [← dg1 (p := D + hExits) (by omega) (by omega) (by omega) (by omega)]
      exact four_ (r := rData) (by omega) rfl (fun j hj => (w6 j hj).1.1.2) (by omega) (near (by omega) (by omega))
    · rw [← dg1 (p := A 7 + cw kPayer) (by omega) (by omega) (by omega) (by omega)]
      exact four_ (r := 8) (by omega) B8 (fun j hj => (w6 j hj).1.2) (by omega) (near (by omega) (by omega))
    · rw [← dg1 (p := A 0 + aKey) (by omega) (by omega) (by omega) (by omega)]
      exact four_ (r := 1) (by omega) B1 (fun j hj => (w6 j hj).2) (by omega) (near (by omega) (by omega))
    · have z := made_ (by omega) l6
      rw [z, show (hd hTotal).val ε6 = xt by rw [show (hd hTotal).val ε6 = _ from val6 (r := rData) (a := D) rfl, g1 (w := .b8) (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; omega), ht]; rfl]; exact ht.symm
    · have z : (memOf v6).byte (.ofNat (A 2 + (sf bClaimed + j / 8))) = 0 := by
        have away : ¬ In [(heap, 32768), (A 2 + 88, 144)] (UInt64.ofNat (A 2 + (sf bClaimed + j / 8))).toNat := fun ⟨w, hw, p1, p2⟩ => by
          rw [lit_toNat (by omega)] at p1 p2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> dsimp only at p1 p2 <;> omega
        rw [K6.byte _ away]
        have := made.now.zero (144 + j / 8) (by rw [show (UInt64.ofNat 176).toNat = 176 from rfl]; omega)
        rwa [show A 2 + aData + (144 + j / 8) = A 2 + (sf bClaimed + j / 8) by omega] at this
      unfold Life.taken; rw [z]; exact Nat.zero_testBit _
end
end Settle

namespace Settle
open Life (was lam knows keeps fields)

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g m m' g' : GuestMem} {n d D l : Nat} {A L : Nat → Nat}

/-- A copy writes its 32 bytes and no others, whatever it copies. -/
theorem copy_to {a e : E} {oa oe b : Nat} (F : Flat m) (ha : ∀ q, Keeps [(b + oa, 32)] m q → a.val q = some (.ofNat b)) (hb : b < 2 ^ 41) (ho : oa + 32 < 32768) (h : (copy 32 a e oa oe).eval S statements (n + 1) d m = .ok m') :
    Keeps [(b + oa, 32)] m m' := by
  rw [copy32] at h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have one : ∀ {x y : GuestMem} {v : E} (i : Nat), i < 4 → Keeps [(b + oa, 32)] m x → (Stm.st .b8 a (oa + 8 * i) v).eval S statements (n + 1) d x = .ok y → Keeps [(b + oa, 32)] m y := fun {x y v} i hi k e' => by
    have e' := Res.of_ok e'
    simp only [Option.bind_eq_some_iff] at e'
    obtain ⟨p, hp, w, -, e'⟩ := e'
    rw [ha x k] at hp; cases hp
    rw [off_nat (by omega), ofNat_add] at e'
    have k' := store_keeps k.flat e'
    rw [lit_toNat (by omega)] at k'
    exact k.trans (k'.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; simp only [size]; omega⟩)
  exact one 3 (by decide) (one 2 (by decide) (one 1 (by decide) (one 0 (by decide) (.refl F) h1) h2) h3) h4

/-- What the vault's account has after the settlement, by what the memory had before its words were written. -/
structure Written (m g' : GuestMem) (A : Nat → Nat) : Prop where
  keeps : Keeps [(heap, 32768), (A 1 + 88, 10240)] m g'
  same : ∀ o ∈ fields.filter (fun x => !moved_.contains x), ∀ x, dw m (A 1) o = some x → dw g' (A 1) o = some x
  tag : TagSame m g'
  frozen : ∀ x, m.load .b1 (.ofNat (A 1 + (aData + vFrozen))) = some x → g'.load .b1 (.ofNat (A 1 + (aData + vFrozen))) = some x

theorem in_vault {a p n : Nat} (h1 : a + 88 ≤ p) (h2 : p + n ≤ a + 10328) : a + 88 ≤ p ∧ p + n ≤ a + 88 + 10240 := ⟨h1, by rw [Nat.add_assoc]; exact h2⟩

theorem settle_written (T : Tidy' S) (W : Walked g 8 A L D l) (q : Same 8 A id) (F : Flat m) (R : Roomy 4272 m) (G : Given' (D + 373) m) (says : ∀ x ∈ ws3, heap ≤ x.1 ∧ Says m .b8 x.1 (x.2.val (envOf A L D l m)))
    (long : ∀ i, i < 8 → aData + ((wd m (A i + aLen)).getD 0).toNat ≤ span (L i)) (r : Runs S statements (settle.list.drop 24) m g') : Written m g' A ∧
      dw g' (A 1) vInbox = wd m (D + hInbox) ∧ dw g' (A 1) vTaken = wd m zSum ∧ dw g' (A 1) vExited = wd m zSum2 ∧ dw g' (A 1) vSettled = wd m zNow ∧
      (∀ j, j < 4 → dw g' (A 1) (vState + 8 * j) = wd m (D + (hPost + 8 * j))) ∧ ∃ x, dw m (A 1) vSeq = some x ∧ dw g' (A 1) vSeq = some (x + 1) := by
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have m0 : 0 ∈ regions 8 id := List.mem_cons_self
  have a1 := eight W 1 (by decide)
  have cd : aData = 88 := rfl
  have cs : vSeq = 368 := rfl
  have cv : vState = 286 := rfl
  have ce : vEntries = 668 := rfl
  have cz : zDigest = 12884906016 := rfl
  have hp : hPost = 99 := rfl
  have B2 : baseOf A D l 2 = A 1 := base_acct (i := 1) (by decide)
  obtain ⟨-, -, -, -, -, -, ⟨run7, says7⟩, ⟨run8, says8⟩, -⟩ := settle_runs
  obtain ⟨m1, r1, r2⟩ := Runs.cut (a := (settle.list.drop 24).take 2) (b := settle.list.drop 26) r
  -- The state and the batch's digest.
  obtain ⟨o, ho, ε, v, eb, ex, e0, H, -, rr⟩ := ran_known T W q F long (ws := ws3) says run7 r1
  have ho := List.mem_singleton.1 ho
  rw [ho] at H rr
  simp only [stateSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4), List.mem_range] at says7
  obtain ⟨⟨rest7, cells7⟩, w7⟩ := says7
  rw [rest7] at rr
  have rr : m1 = v := rr
  rw [rr] at r2
  have framed : ∀ {a b : GuestMem} {o : After} {ε : Env} {p k : Nat}, ε.base = baseOf A D l → ε.g0 = a → Holds ε (regions 8 id) o.sym b → o.sym.cells.all (inRoom 2 p (p + k)) = true → Keeps [(heap, 32768), (A 1 + p, k)] a b := by
    intro a b o ε p k eb e0 H h
    rw [← e0]
    refine H.frame.widen fun w hw => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
    have := List.all_eq_true.mp h c hc
    have hb : ε.base 0 = heap := H.lay.heap
    cases c with
    | word w r o v =>
      simp only [inRoom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rcases this with ⟨rfl, z⟩ | ⟨⟨rfl, z⟩, z'⟩
      · exact ⟨(heap, 32768), by simp, by simp only [Cell.range, hb]; omega⟩
      · exact ⟨(A 1 + p, k), by simp, by simp only [Cell.range, eb, B2]; omega⟩
    | gone => cases this
    | tail => cases this
  have k1 := framed (p := aData + vState) (k := 82) eb e0 H cells7
  -- The digest of this batch among the last ones.
  obtain ⟨n2, d2, m2, e2, r3⟩ := Runs.cons (b := copy 32 (at_ zBatch) (lit zDigest) aData) (k := settle.list.drop 27) r2
  obtain ⟨xs, hs⟩ := G.load F (w := .b8) (p := A 1 + (aData + vSeq)) (by omega) (by simp only [size]; omega)
  obtain ⟨k, hk, ring⟩ : ∃ k, k < 256 ∧ ringV.val ε = .ofNat (A 1 + (vEntries + 1) + 32 * k) := by
    refine ⟨xs.toNat % 256, Nat.mod_lt _ (by decide), ?_⟩
    have : (was 2 vSeq).val ε = xs := by show (ε.g0.load .b8 (.ofNat (ε.base 2 + _))).getD 0 = _; rw [e0, eb, B2, hs]; rfl
    show UInt64.ofNat (ε.base 2 + (vEntries + 1)) + (((was 2 vSeq).val ε &&& 255) <<< ((5 : UInt64) &&& 63)) = _
    rw [this, eb, B2]
    have : (xs &&& 255) <<< ((5 : UInt64) &&& 63) = .ofNat (32 * (xs.toNat % 256)) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide, UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, lit_toNat (by omega), Nat.shiftLeft_eq]; omega
    rw [this, ofNat_add]
  have kn7 : knows stateOut ws3 = true := by decide +kernel
  have s7 := Life.knows_says H m0 kn7
  have R1 := R.keeps k1
  have zb : wd v zBatch = some (.ofNat (A 1 + (vEntries + 1) + 32 * k)) := by rw [Life.Says.at_ (s7 (zBatch, ringV) (by decide +kernel)).2.2 R1 k1.flat (by decide) (by decide)]; exact congrArg some ring
  have k2 := copy_to (b := A 1 + (vEntries + 1) + 32 * k) k1.flat (fun q kq => by
    rw [at_val, kq.wd k1.flat (by decide) (fun w hw => by cases List.mem_singleton.1 hw; have : zBatch = 12884906008 := rfl; dsimp only; omega)]; exact zb) (by omega) (by decide) e2
  -- Where neither wrote.
  have mid : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p < 2 ^ 41 → (p + size w ≤ A 1 + 374 ∨ A 1 + 456 ≤ p) → (p + size w ≤ A 1 + 757 ∨ A 1 + 8949 ≤ p) → m2.load w (.ofNat p) = m.load w (.ofNat p) := fun {w p} h1 h2 h3 h4 => by
    rw [k2.load k1.flat (fun x hx => by cases List.mem_singleton.1 hx; rw [lit_toNat (by omega)]; dsimp only; omega), k1.load F (fun x hx => by
      rw [lit_toNat (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> dsimp only <;> omega)]
  have F2 := k2.flat
  have seq2 : m2.load .b8 (.ofNat (A 1 + (aData + vSeq))) = m.load .b8 (.ofNat (A 1 + (aData + vSeq))) := mid (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; omega)
  have heap2 : ∀ {p : Nat}, heap ≤ p → p + 8 ≤ heap + 32768 → wd m2 p = wd v p := fun a b => k2.wd k1.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  have says2 : ∀ x ∈ ws3, heap ≤ x.1 ∧ Says m2 .b8 x.1 (x.2.val (envOf A L D l m2)) := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := s7 x hx
    refine ⟨h1, fun y hy => ?_⟩
    rw [ws3_val seq2 x hx]
    have : x.2.val ε = x.2.val (envOf A L D l m) := by
      have o3 : ∀ x ∈ ws3, x.2.before 0 = true := by decide +kernel
      exact Env.Grows.val (ε := envOf A L D l m) ⟨eb, ex, e0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ (o3 x hx)
    rw [← this]; exact h3 y (by rw [← hy]; exact (heap2 h1 h2).symm)
  have ap : ∀ i, i < 8 → i ≠ 1 → A i + 10328 ≤ A 1 ∨ A 1 + 10328 ≤ A i := fun i hi ne => by
    have := q.apart i 1 hi (by decide) rfl rfl ne
    have := W.walk.apart i 1 hi (by decide)
    simp only [span, aData, growth] at this; omega
  obtain ⟨o', ho', ε', v', eb', -, e0', H', -, rr'⟩ := ran_known T W q F2 (fun i hi => by
    have ai := eight W i hi
    have al : aLen = 80 := rfl
    have x1 : i = 1 ∨ A i + 10328 ≤ A 1 ∨ A 1 + 10328 ≤ A i := by
      by_cases e : i = 1
      · exact .inl e
      · exact .inr (ap i hi e)
    rw [show wd m2 (A i + aLen) = wd m (A i + aLen) from mid (w := .b8) (by omega) (by omega) (by simp only [size]; rcases x1 with rfl | x1 <;> omega) (by simp only [size]; rcases x1 with rfl | x1 <;> omega)]
    exact long i hi) (ws := ws3) says2 run8 r3
  have ho' := List.mem_singleton.1 ho'
  rw [ho'] at H' rr'
  simp only [restSays, Bool.and_eq_true, decide_eq_true_eq] at says8
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rest8, cells8⟩, kf⟩, lf⟩, li⟩, lt⟩, le'⟩, ls⟩, lq⟩ := says8
  rw [rest8] at rr'
  have rr' : g' = v' := rr'
  rw [rr']
  have k3 := framed (p := aData + vSeq) (k := 9872) eb' e0' H' cells8
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, baseOf A D l r = a → m2.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε' = x := fun hb e => by
    show (ε'.g0.load _ (.ofNat (ε'.base _ + _))).getD 0 = _; rw [eb', hb, e0', e]; rfl
  have G2 : Given' (D + 373) m2 := (G.keeps k1).keeps k2
  have there : ∀ {o : Nat}, o + 8 ≤ 10240 → ∃ x, m2.load .b8 (.ofNat (A 1 + (aData + o))) = some x := fun ho => G2.load F2 (w := .b8) (by omega) (by simp only [size]; omega)
  have after : ∀ {o : Nat} {x : V}, o + 8 ≤ 10240 → Sym.look .b8 2 (aData + o) restOut.sym.cells = some x → dw v' (A 1) o = some (x.val ε') := fun {o x} ho hl => by
    obtain ⟨y, hy⟩ := there ho
    have := H'.field (w := .b8) (r := 2) (o := aData + o) (by decide) (by show aData + o + 8 ≤ 10328; omega) hl (y := y) (by rw [e0']; show m2.load _ (.ofNat (ε'.base _ + _)) = _; rw [eb', B2]; exact hy)
    rwa [show ε'.at_ 2 (aData + o) = .ofNat (A 1 + (aData + o)) by show UInt64.ofNat (ε'.base 2 + _) = _; rw [eb', B2]] at this
  have hw_ : ∀ {o : Nat}, o + 8 ≤ 373 → m2.load .b8 (.ofNat (D + o)) = m.load .b8 (.ofNat (D + o)) := fun ho => mid (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; omega)
  have calm7 := calmed W eb H (p := zDigest) (n := 64) (by decide +kernel) (by decide)
  have fr7 := H.frame
  rw [e0] at fr7
  have pads : ∀ {p : Nat}, zDigest ≤ p → p + 8 ≤ zDigest + 64 → wd m2 p = wd m p := fun a b => by
    rw [heap2 (Nat.le_trans (by decide) a) (Nat.le_trans b (by decide)), fr7.wd F (by omega) (fun w hw => by have := calm7 w hw; omega)]
  have padv : ∀ {p : Nat}, zDigest ≤ p → p + 8 ≤ zDigest + 64 → ∃ x, m.load .b8 (.ofNat p) = some x ∧ (V.old .b8 0 (p - heap)).val ε' = x := fun {p} a b => by
    obtain ⟨x, hx⟩ := R.word F (p := p) (Nat.le_trans (by decide) a) (Nat.le_trans b (by decide))
    exact ⟨x, hx, old (r := 0) (a := heap) rfl (by rw [show heap + (p - heap) = p from Nat.add_sub_cancel' (Nat.le_trans (by decide) a)]; exact (pads a b).trans hx)⟩
  have tag : TagSame m v' := ((tag_run H m0 e0 (by decide +kernel)).trans (tag_off k2 k1.flat (tag_input fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega))).trans (tag_run H' m0 e0' (by decide +kernel))
  refine ⟨⟨?_, fun o ho x hx => ?_, tag, fun x hx => ?_⟩, ?_, ?_, ?_, ?_, fun j hj => ?_, xs, hs, ?_⟩
  · refine (k1.widen fun w hw => ?_).trans ((k2.widen fun w hw => ?_).trans (k3.widen fun w hw => ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨(heap, 32768), by simp, by dsimp only; omega⟩
      · exact ⟨(A 1 + 88, 10240), by simp, in_vault (by dsimp only; omega) (by dsimp only; omega)⟩
    · cases List.mem_singleton.1 hw; exact ⟨(A 1 + 88, 10240), by simp, in_vault (by dsimp only; omega) (by dsimp only; omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨(heap, 32768), by simp, by dsimp only; omega⟩
      · exact ⟨(A 1 + 88, 10240), by simp, in_vault (by dsimp only; omega) (by dsimp only; omega)⟩
  · have far : ∀ o ∈ fields.filter (fun x => !moved_.contains x), vSeq ≤ o ∧ (o + 8 ≤ vEntries + 1 ∨ vEntries + 1 + 8192 ≤ o ∧ o + 8 ≤ 10240) := by decide +kernel
    have := far o ho
    have := Life.kept_word H' (r := 2) (by decide) kf ho (x := x) (by
      rw [eb', B2, e0']
      exact (mid (w := .b8) (p := A 1 + (aData + o)) (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; omega)).trans hx)
    rwa [eb', B2] at this
  · have cf : vFrozen = 561 := rfl
    have z := (mid (w := .b1) (p := A 1 + (aData + vFrozen)) (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; omega)).trans hx
    have := H'.field (w := .b1) (r := 2) (o := aData + vFrozen) (by decide) (by decide) lf (y := x) (by rw [e0']; show m2.load _ (.ofNat (ε'.base _ + _)) = _; rw [eb', B2]; exact z)
    rw [show ε'.at_ 2 (aData + vFrozen) = .ofNat (A 1 + (aData + vFrozen)) by show UInt64.ofNat (ε'.base 2 + _) = _; rw [eb', B2], old B2 z] at this
    exact this
  · obtain ⟨x, hx⟩ := G.load F (w := .b8) (p := D + hInbox) (by omega) (by simp only [size, show hInbox = 293 from rfl]; omega)
    rw [after (by decide) li, show wd m (D + hInbox) = some x from hx]
    exact congrArg some (old (r := rData) (a := D) rfl ((hw_ (by decide)).trans hx))
  · obtain ⟨x, hx, e⟩ := padv (p := zSum) (by decide) (by decide)
    rw [after (by decide) lt, e]; exact hx.symm
  · obtain ⟨x, hx, e⟩ := padv (p := zSum2) (by decide) (by decide)
    rw [after (by decide) le', e]; exact hx.symm
  · obtain ⟨x, hx, e⟩ := padv (p := zNow) (by decide) (by decide)
    rw [after (by decide) ls, e]; exact hx.symm
  · obtain ⟨x, hx⟩ := G.load F (w := .b8) (p := D + (hPost + 8 * j)) (by omega) (by simp only [size]; omega)
    have a := H.field (w := .b8) (r := 2) (o := aData + (vState + 8 * j)) (by decide) (by show _ + 8 ≤ 10328; omega) (w7 j hj) (y := _) (by
      rw [e0]; show m.load _ (.ofNat (ε.base _ + _)) = _; rw [eb, B2]; exact (G.load F (w := .b8) (p := A 1 + (aData + (vState + 8 * j))) (by omega) (by simp only [size]; omega)).choose_spec)
    rw [show ε.at_ 2 (aData + (vState + 8 * j)) = .ofNat (A 1 + (aData + (vState + 8 * j))) by show UInt64.ofNat (ε.base 2 + _) = _; rw [eb, B2],
      show (hd (hPost + 8 * j)).val ε = x by show (ε.g0.load .b8 (.ofNat (ε.base rData + _))).getD 0 = _; rw [e0, eb]; show (m.load .b8 (.ofNat (D + _))).getD 0 = _; rw [hx]; rfl] at a
    show wd v' (A 1 + (aData + (vState + 8 * j))) = _
    rw [k3.wd F2 (by omega) (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega), k2.wd k1.flat (by omega) (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega)]
    exact Eq.trans a hx.symm
  · rw [after (by decide) lq]
    show some ((was 2 vSeq).val ε' + 1) = _
    rw [show (was 2 vSeq).val ε' = xs from old (w := .b8) B2 (seq2.trans hs)]
end
end Settle

namespace Settle
open Life (was lam knows keeps fields IsBatch)

/-! ## The settlement -/

theorem gone_none {m : List Nat} : ∀ {l : List (Dg × Nat)} {i : Nat}, (∀ j ∈ m, j < i) → gone l i m = 0
  | [], _, _ => rfl
  | e :: l, i, h => by
    simp only [gone, gone_none (l := l) (i := i + 1) fun j hj => Nat.lt_succ_of_lt (h j hj), ite_eq_right (fun x : i ∈ m => Nat.lt_irrefl _ (h i x))]

/-- The port after a batch that took entries in up to `inbox`, with the exits `es` and the state `root`, in slot `now`. -/
def settledPort (P : Port) (inbox : Nat) (es : List Exit) (root : Dg) (now : Nat) : Port :=
  ⟨{ P.v with inbox := inbox, exits := P.v.exits ++ Life.flows es, root := root, settledAt := now }, P.sent, P.window, P.gap⟩

/-- The port whose entries wait `more` slots longer than its own window says. -/
def patient (P : Port) (more : Nat) : Port := ⟨P.v, P.sent, P.window + more, P.gap⟩

theorem NewBatch.keeps {S : Runtime} {g m m' : GuestMem} {A L : Nat → Nat} {D l : Nat} {dig : Dg} (B : NewBatch S g m A L D l dig) (F : Flat m) (ha : A 2 < 2 ^ 41) {W : List (Nat × Nat)} (K : Keeps W m m')
    (o : ∀ p k, A 2 ≤ p → p + k ≤ A 2 + 10328 → Off W p k) : NewBatch S g m' A L D l dig := by
  have w : ∀ {q : Nat}, q + 8 ≤ 10328 → wd m' (A 2 + q) = wd m (A 2 + q) := fun h => K.wd F (by omega) (o _ _ (by omega) (by omega))
  have d : ∀ {q : Nat}, q + 32 ≤ 10328 → dgOf m' (.ofNat (A 2 + q)) = dgOf m (.ofNat (A 2 + q)) := fun h => K.dg (by rw [lit_toNat (by omega)]; exact o _ _ (by omega) (by omega)) (by rw [lit_toNat (by omega)]; omega)
  refine ⟨B.place, B.nobody, fun j hj => by rw [w (by simp only [aOwner]; omega)]; exact B.owner j hj, by rw [w (by decide)]; exact B.len, by rw [d (by decide)]; exact B.digest, by rw [d (by decide)]; exact B.exits,
    by rw [d (by decide)]; exact B.settler, by rw [d (by decide)]; exact B.payer, by rw [w (by decide)]; exact B.left, fun j hj => ?_⟩
  have : ¬ In W (UInt64.ofNat (A 2 + (sf bClaimed + j / 8))).toNat := fun ⟨x, hx, p1, p2⟩ => by
    have cc : sf bClaimed = 232 := rfl
    have := o (A 2 + (sf bClaimed + j / 8)) 1 (by omega) (by omega) x hx
    rw [lit_toNat (by omega)] at p1 p2; omega
  have b := B.bits j hj
  unfold Life.taken at b ⊢
  rw [K.byte _ this]; exact b

/-- **A batch that settles by a proof is the model's.** The vault's batches are of entries alone, so nobody's signature is asked. The premises say what the accounts are:

* `hcheck`: an account of this program with a check's tag, in its last phase and for entries alone, was told some exits (`Told`);
* `hnext`: a record of this program, at the address of its number, has the slot that the port has for that entry;
* `hlast`: what is at the address of an entry's number, and long enough, has the sum of the entries up to it;
* `hres`: no entry that was not made is resolved.

What waits may wait the vault's window and, on top of it, the slots that its key holders have (`vKeys`): the model's window is that sum, and the vault's own where it has no key holders. The port's exits are
those of the check after those it had. When they come to nothing no record is made; else the new record is that of the batch, with the digest of its header, who settled it and who paid. -/
theorem settle_acts {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault_ : Dg} {S : Runtime} {K : List UInt8 → Nat → UInt64} (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) {g0 g g' : GuestMem} {c D l n d : Nat}
    {A L : Nat → Nat} (B : Began g0 g c A L D l) (h : settle.eval S statements (n + 1) d g = .ok g') (q : Same 8 A id) {P : Port} {rent : Nat} (hV : Held P rent g (A 1)) (k : Kept' P.v)
    (hsent : P.sent.length = P.v.deposits.length) (ent : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1)
    (hres : ∀ x, dw g (A 1) vResolved = some x → x.toNat ≤ P.v.deposits.length)
    (hcheck : Proof_ g A D l → ∃ es, Told K g (A 7) es)
    (hnext : (∀ j, j < 4 → ∀ x, wd g (A 4 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → ∀ i, dw g (A 4) dIndex = some i →
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 i] (dgOf g (.ofNat (A 4 + aKey))) →
      ∃ x, dw g (A 4) dSlot = some x ∧ P.sent[i.toNat]? = some x.toNat)
    (hlast : ∀ i : UInt64, (∃ x, wd g (A 3 + aLen) = some x ∧ depositLen ≤ x.toNat) →
      Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 i] (dgOf g (.ofNat (A 3 + aKey))) →
      ∃ x, dw g (A 3) dSum = some x ∧ x.toNat = amt (P.v.deposits.take (i.toNat + 1))) :
    c = 8 ∧ ∃ now inbox more es, Clock S now ∧ Told K g (A 7) es ∧ (∃ x, dw g (A 1) vKeys = some x ∧ x.toNat = more) ∧ TagSame g g' ∧
      let P' := settledPort P inbox es (dgOf g (.ofNat (D + hPost))) now
      Acts H Q N vault_ now (patient P more) [] (patient P' more) ∧ Held P' rent g' (A 1) ∧
      dgOf g (.ofNat (A 7 + bw bPre)) = P.v.root ∧ dgOf g (.ofNat (A 7 + bw bPost)) = P'.v.root ∧
      ∃ seq : UInt64, dw g (A 1) vSeq = some seq ∧ dw g' (A 1) vSeq = some (seq + 1) ∧
        ((amt (Life.flows es) = 0 ∧ Keeps [(heap, 32768), (A 1 + 88, 10240)] g g') ∨
          (amt (Life.flows es) ≠ 0 ∧ NewBatch S g g' A L D l (K4 K (tagB "SSQHEAD2" ++ bytesAt g (.ofNat (D + 1)) headerLen)) ∧
            IsBatch K P' g' (A 2) (dgOf g (.ofNat (A 1 + aKey))) seq P.v.exits.length es)) := by
  have r := Runs.list (Runs.one h)
  have c8 := count_eight T.tidy B ent r
  subst c8
  refine ⟨rfl, ?_⟩
  have W := B.walked
  have F := B.flat
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have a0 := eight W 0 (by decide); have a1 := eight W 1 (by decide); have a2 := eight W 2 (by decide); have a3 := eight W 3 (by decide); have a4 := eight W 4 (by decide); have a7 := eight W 7 (by decide)
  obtain ⟨m, es, C, r⟩ := settle_checked T hK B q ent hcheck r
  obtain ⟨m2, now, s, s2, Z, dig, tag2, r⟩ := settle_timed T W F q ent C r
  obtain ⟨m3, E, r⟩ := settle_record T Y W F q C.room C.given Z.stage r
  obtain ⟨w, wi, wt, we, ws, wr, seq, q1, q2⟩ := settle_written T W q E.keeps.flat (C.room.keeps E.keeps) (C.given.keeps E.keeps) E.says E.long r
  have G := C.given
  have ap : ∀ i j, i < 8 → j < 8 → i ≠ j → A i + 10328 ≤ A j ∨ A j + 10328 ≤ A i := fun i j hi hj ne => by
    have := q.apart i j hi hj rfl rfl ne
    have := W.walk.apart i j hi hj
    simp only [span, aData, growth] at this; omega
  have p12 := ap 1 2 (by decide) (by decide) (by decide)
  have p10 := ap 1 0 (by decide) (by decide) (by decide)
  have p02 := ap 0 2 (by decide) (by decide) (by decide)
  -- The vault and the header were left by what came before.
  have v3 : ∀ {w : MemWidth} {o : Nat}, o + size w ≤ 10328 → m3.load w (.ofNat (A 1 + o)) = g.load w (.ofNat (A 1 + o)) := fun {w o} ho =>
    E.keeps.load F (by rw [lit_toNat (by omega)]; exact Life.off_three (by omega) (by omega) (by omega))
  have h3 : ∀ {o : Nat}, o + 8 ≤ 373 → wd m3 (D + o) = wd g (D + o) := fun ho => E.keeps.wd F (by omega) (Life.off_three (by omega) (by omega) (by omega))
  have B2 : baseOf A D l 2 = A 1 := base_acct (i := 1) (by decide)
  have B4 : baseOf A D l 4 = A 3 := base_acct (i := 3) (by decide)
  have B5 : baseOf A D l 5 = A 4 := base_acct (i := 4) (by decide)
  have B8 : baseOf A D l 8 = A 7 := base_acct (i := 7) (by decide)
  have at_g : ∀ {r o a : Nat} {x : UInt64}, baseOf A D l r = a → wd g (a + o) = some x → inG A L D l g (.old .b8 r o) = x := fun hb e => env_old (by rw [hb]; exact e)
  have some_ : ∀ {i o : Nat}, i < 8 → o + 8 ≤ 10328 → ∃ x, wd g (A i + o) = some x := fun hi ho => by have := eight W _ hi; exact G.load F (w := .b8) (by omega) (by simp only [size]; omega)
  -- The words.
  obtain ⟨xi, i1, i2⟩ := hV.inbox
  obtain ⟨xm, m1, m2_⟩ := hV.made
  obtain ⟨xt, t1, t2⟩ := hV.taken
  obtain ⟨xe, e1, e2⟩ := hV.exited
  obtain ⟨xw, w1, w2⟩ := hV.window
  obtain ⟨xk, hk⟩ : ∃ x, dw g (A 1) vKeys = some x := some_ (i := 1) (o := aData + vKeys) (by decide) (by decide)
  obtain ⟨xr, hr⟩ : ∃ x, dw g (A 1) vResolved = some x := some_ (i := 1) (o := aData + vResolved) (by decide) (by decide)
  obtain ⟨xh, hh⟩ := G.load F (w := .b8) (p := D + hInbox) (by omega) (by simp only [size, show hInbox = 293 from rfl]; omega)
  obtain ⟨xo, ho⟩ := G.load F (w := .b8) (p := D + hTotal) (by omega) (by simp only [size, show hTotal = 365 from rfl]; omega)
  have gi : inG A L D l g (was 2 vInbox) = xi := at_g B2 i1
  have gm : inG A L D l g (was 2 vDeposits) = xm := at_g B2 m1
  have gt : inG A L D l g (was 2 vTaken) = xt := at_g B2 t1
  have ge : inG A L D l g (was 2 vExited) = xe := at_g B2 e1
  have gw : inG A L D l g (was 2 vWindow) = xw := at_g B2 w1
  have gk : inG A L D l g (was 2 vKeys) = xk := at_g B2 hk
  have gr : inG A L D l g (was 2 vResolved) = xr := at_g B2 hr
  have gh : inG A L D l g (hd hInbox) = xh := at_g (r := rData) rfl hh
  have go : inG A L D l g (hd hTotal) = xo := at_g (r := rData) rfl ho
  obtain ⟨xs, z1, z2⟩ := C.told.total
  have total : xo.toNat = amt (Life.flows es) := by
    have : inG A L D l g (ck (bw bTotal)) = inG A L D l g (hd hTotal) := C.total
    rw [show inG A L D l g (ck (bw bTotal)) = xs from at_g B8 z1, go] at this
    rw [← this]; exact z2
  have on : xi.toNat ≤ xh.toNat := by
    have := UInt64.le_iff_toNat_le.mp C.inbox.1
    rwa [show V.val _ (was 2 vInbox) = xi from gi, show V.val _ (hd hInbox) = xh from gh] at this
  have recorded : xh.toNat ≤ P.v.deposits.length := by
    have := UInt64.le_iff_toNat_le.mp C.inbox.2
    rw [show V.val _ (hd hInbox) = xh from gh, show V.val _ (was 2 vResolved) = xr from gr] at this
    exact Nat.le_trans this (hres xr hr)
  have live : P.v.frozen = false := by
    have : inG A L D l g (.old .b1 2 (aData + vFrozen)) = 0 := C.live
    rw [show inG A L D l g (.old .b1 2 (aData + vFrozen)) = _ from env_old (by rw [B2]; exact hV.frozen)] at this
    cases y : P.v.frozen with
    | false => rfl
    | true => rw [y] at this; exact absurd this (by decide)
  -- What batches took in.
  have sum : s.toNat = amt (P.v.deposits.take xh.toNat) := by
    rcases Z.taken with ⟨a, b⟩ | ⟨a, b, c, e⟩
    · rw [gh, gi] at a; rw [gt] at b
      rw [b, t2, a, i2]; rfl
    · rw [gh, gi] at a; rw [gh] at e
      obtain ⟨y, hy⟩ := some_ (i := 3) (o := aLen) (by decide) (by decide)
      rw [at_g B4 hy] at b
      obtain ⟨x, x1, x2⟩ := hlast _ ⟨y, hy, b⟩ e
      have ne : xi.toNat ≠ xh.toNat := fun h => a (UInt64.toNat_inj.mp h.symm)
      rw [c, show inG A L D l g (was 4 dSum) = x from at_g B4 x1, x2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show 1 ≤ _; omega)), show (1 : UInt64).toNat = 1 from rfl,
        show xh.toNat - 1 + 1 = xh.toNat by omega]
  have s2v : s2.toNat = amt (P.v.exits ++ Life.flows es) := by rw [Z.sum.1, ge, go, e2, total, amt_append]
  have covered : amt (P.v.exits ++ Life.flows es) ≤ amt (P.v.deposits.take xh.toNat) := by rw [← s2v, ← sum]; exact Z.sum.2
  -- What waits.
  have timely : ∀ t, P.sent[xh.toNat]? = some t → now.toNat ≤ t + (P.window + xk.toNat) := fun t ht => by
    rcases Z.waits with a | ⟨a, b, c, e⟩
    · rw [gm, gh, m2_] at a
      rw [List.getElem?_eq_none (by omega)] at ht; cases ht
    · rw [gh] at a c
      obtain ⟨i, hi⟩ := some_ (i := 4) (o := aData + dIndex) (by decide) (by decide)
      rw [show inG A L D l g (was 5 dIndex) = i from at_g B5 hi] at a
      subst a
      obtain ⟨x, x1, x2⟩ := hnext (fun j hj x hx y hy => by
        have := b j hj
        rwa [at_g B5 hx, at_g (r := rProg) rfl hy] at this) i hi c
      rw [x2] at ht; cases ht
      rw [show inG A L D l g (was 5 dSlot) = x from at_g B5 x1, gw, gk, w2] at e
      omega
  -- The state that the check says.
  obtain ⟨xv, r1, r2⟩ := hV.root
  have post : dgOf g (.ofNat (A 7 + bw bPost)) = dgOf g (.ofNat (D + hPost)) := Life.dg4_congr fun j hj => by
    have cb : bw bPost = 496 := rfl
    have ch : hPost = 99 := rfl
    obtain ⟨x, hx⟩ := some_ (i := 7) (o := bw bPost + 8 * j) (by decide) (by omega)
    obtain ⟨y, hy⟩ := G.load F (w := .b8) (p := D + (hPost + 8 * j)) (by omega) (by simp only [size]; omega)
    have := C.post j hj
    rw [show V.val _ (ck (bw bPost + 8 * j)) = x from at_g B8 hx, show V.val _ (hd (hPost + 8 * j)) = y from at_g (r := rData) rfl hy] at this
    rw [ofNat_add, ofNat_add, Nat.add_assoc, Nat.add_assoc, wAt_load F hx, wAt_load F hy, this]
  have pre : dgOf g (.ofNat (A 7 + bw bPre)) = P.v.root := by
    rw [← r2]
    refine dgOf_load F fun j hj => ?_
    have cb : bw bPre = 440 := rfl
    obtain ⟨x, hx⟩ := some_ (i := 7) (o := bw bPre + 8 * j) (by decide) (by omega)
    have := C.pre j hj
    rw [show V.val _ (ck (bw bPre + 8 * j)) = x from at_g B8 hx, show V.val _ (was 2 (vState + 8 * j)) = xv j from at_g B2 (r1 j hj)] at this
    rw [ofNat_add, Nat.add_assoc, ← this]; exact hx
  have lp : wd g' (A 1 + aLamports) = wd g (A 1 + aLamports) := by
    have cl : aLamports = 72 := rfl
    rw [w.keeps.wd E.keeps.flat (by omega) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> dsimp only <;> omega)]
    exact v3 (w := .b8) (by decide)
  have seqg : dw g (A 1) vSeq = some seq := (v3 (w := .b8) (o := aData + vSeq) (by decide)).symm.trans q1
  have none_ : P.v.reclaimed = [] := (k.live live).1
  refine ⟨now.toNat, xh.toNat, xk.toNat, es, Z.clock, C.told, ⟨xk, hk, rfl⟩, ((C.tag.trans tag2).trans E.tag).trans w.tag, ?_, ?_, pre, post, seq, seqg, q2, ?_⟩
  · exact .settle (patient P xk.toNat) xh.toNat (Life.flows es) _ live (by show P.v.inbox ≤ _; omega) recorded covered timely
  · have kw : ∀ {o : Nat}, o ∈ fields.filter (fun x => !moved_.contains x) → ∀ {p : UInt64 → Prop}, (∃ x, dw g (A 1) o = some x ∧ p x) → ∃ x, dw g' (A 1) o = some x ∧ p x := fun {o} ho _ ⟨x, e, z⟩ => by
      have far : ∀ o ∈ fields.filter (fun x => !moved_.contains x), aData + o + 8 ≤ 10328 := by decide +kernel
      exact ⟨x, w.same o ho x ((v3 (w := .b8) (far o ho)).trans e), z⟩
    refine ⟨w.frozen _ ((v3 (w := .b1) (o := aData + vFrozen) (by decide)).trans hV.frozen), kw (by decide +kernel) hV.made, kw (by decide +kernel) hV.sum, ⟨xh, by rw [wi, h3 (by decide)]; exact hh, rfl⟩,
      ⟨s, by rw [wt, E.same.2.1]; exact Z.words.2.1, sum⟩, ⟨s2, by rw [we, E.same.2.2.1]; exact Z.words.2.2, s2v⟩, kw (by decide +kernel) ?_, kw (by decide +kernel) hV.escaped,
      ⟨now, by rw [ws, E.same.2.2.2]; exact Z.words.1, rfl⟩, kw (by decide +kernel) hV.lease, kw (by decide +kernel) hV.wind, kw (by decide +kernel) hV.window, kw (by decide +kernel) hV.gap, kw (by decide +kernel) hV.next, ?_, ?_⟩
    · obtain ⟨x, a, b⟩ := hV.reclaimed
      refine ⟨x, a, b.trans ?_⟩
      show gone P.v.untaken P.v.inbox P.v.reclaimed = gone (P.v.deposits.drop xh.toNat) xh.toNat P.v.reclaimed
      rw [none_, gone_nil, gone_nil]
    · have ch : hPost = 99 := rfl
      refine ⟨fun j => (wd g (D + (hPost + 8 * j))).getD 0, fun j hj => ?_, ?_⟩
      · obtain ⟨y, hy⟩ := G.load F (w := .b8) (p := D + (hPost + 8 * j)) (by omega) (by simp only [size]; omega)
        have hy : wd g (D + (hPost + 8 * j)) = some y := hy
        rw [wr j hj, h3 (by omega)]; show _ = some ((wd g (D + (hPost + 8 * j))).getD 0); rw [hy]; rfl
      · exact (dgOf_load F fun j hj => by
          obtain ⟨y, hy⟩ := G.load F (w := .b8) (p := D + (hPost + 8 * j)) (by omega) (by simp only [size]; omega)
          have hy : wd g (D + (hPost + 8 * j)) = some y := hy
          rw [ofNat_add, Nat.add_assoc]; show _ = some ((wd g (D + (hPost + 8 * j))).getD 0); rw [hy]; exact hy).symm
    · obtain ⟨x, a, b⟩ := hV.lamports
      exact ⟨x, by rw [lp]; exact a, b⟩
  · rcases E.record with ⟨a, b⟩ | ⟨a, b⟩
    · refine .inl ⟨by rw [← total, ← go, a]; rfl, (b.mono (by simp)).trans w.keeps⟩
    · have b := b.keeps E.keeps.flat (by omega) w.keeps fun p k h1 h2 x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only; omega
        · have := in_vault (a := A 1) (p := A 1 + 88) (n := 10240) (Nat.le_refl _) (Nat.le_of_eq (Nat.add_assoc _ _ _))
          have := this.2; dsimp only; omega
      rw [dig, C.digest] at b
      refine .inr ⟨fun h => a (by rw [go]; exact UInt64.toNat_inj.mp (by rw [total, h]; rfl)), b, C.told.few, fun j e he => ?_, ?_, fun j hj => ?_, xo, ?_, ?_⟩
      · show (P.v.exits ++ Life.flows es)[P.v.exits.length + j]? = _
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Life.flows, List.getElem?_map, he]; rfl
      · rw [b.exits, C.root]
        have e1 : dgOf g (.ofNat (A 7 + bw bVault)) = dgOf g (.ofNat (A 1 + aKey)) := Life.dg4_congr fun j hj => by
          have cb : bw bVault = 664 := rfl
          have ck_ : aKey = 8 := rfl
          obtain ⟨x, hx⟩ := some_ (i := 7) (o := bw bVault + 8 * j) (by decide) (by omega)
          obtain ⟨y, hy⟩ := some_ (i := 1) (o := aKey + 8 * j) (by decide) (by omega)
          have := C.vault j hj
          rw [show V.val _ (ck (bw bVault + 8 * j)) = x from at_g B8 hx, show V.val _ (V.old .b8 2 (aKey + 8 * j)) = y from at_g B2 hy] at this
          rw [ofNat_add, ofNat_add, Nat.add_assoc, Nat.add_assoc, wAt_load F hx, wAt_load F hy, this]
        have e2 : wAt g (.ofNat (A 7 + bw bSeq)) = seq := by
          obtain ⟨x, hx⟩ := some_ (i := 7) (o := bw bSeq) (by decide) (by decide)
          have := C.seq.2.trans C.seq.1
          rw [show V.val _ (ck (bw bSeq)) = x from at_g B8 hx, show V.val _ (was 2 vSeq) = seq from at_g B2 seqg] at this
          rw [wAt_load F hx, this]
        rw [e1, e2]
      · rw [b.bits j (by have := C.told.few; omega)]
        exact ⟨fun h => (by cases h), fun h => absurd (k.exits _ h) (by omega)⟩
      · rw [b.left]; exact ho
      · show xo.toNat = still (Life.flows es) P.v.exits.length P.v.claimed
        have := gone_still (Life.flows es) P.v.exits.length P.v.claimed
        rw [gone_none k.exits, Nat.zero_add] at this
        rw [this, total]

/-- **A `SETTLE` that the deployed program takes, of a vault of entries alone, is the model's**, in the memory that the machine ends with. The premises on the accounts are those of `settle_acts`. -/
theorem vault_settles {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault_ : Dg} {S : Runtime} {K : List UInt8 → Nat → UInt64} (T : Tidy' S) (Y : SystemDoes S) (hK : Hashes S K) {out : Assembled} (b : build = .ok out)
    {h : SyscallHandler} (hS : Answers h S) {vm v : VmState} (E : Entry vm) (F : Flat vm.mem) {k : Nat} (e : runFuel out.prog h k vm = .halt .ok v) :
    ∃ g c A L D l, Began vm.mem g c A L D l ∧ ((at_ tagAt).val g = some (.ofNat opSettle) → Same 8 A id → ∀ {P : Port} {rent : Nat}, Held P rent g (A 1) → Kept' P.v →
      P.sent.length = P.v.deposits.length → g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1 → (∀ x, dw g (A 1) vResolved = some x → x.toNat ≤ P.v.deposits.length) →
      (Proof_ g A D l → ∃ es, Told K g (A 7) es) →
      ((∀ j, j < 4 → ∀ x, wd g (A 4 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → ∀ i, dw g (A 4) dIndex = some i →
        Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 i] (dgOf g (.ofNat (A 4 + aKey))) →
        ∃ x, dw g (A 4) dSlot = some x ∧ P.sent[i.toNat]? = some x.toNat) →
      (∀ i : UInt64, (∃ x, wd g (A 3 + aLen) = some x ∧ depositLen ≤ x.toNat) →
        Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQDEPST", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 8 i] (dgOf g (.ofNat (A 3 + aKey))) →
        ∃ x, dw g (A 3) dSum = some x ∧ x.toNat = amt (P.v.deposits.take (i.toNat + 1))) →
      c = 8 ∧ ∃ now inbox more es, Clock S now ∧ Told K g (A 7) es ∧ (∃ x, dw g (A 1) vKeys = some x ∧ x.toNat = more) ∧
        let P' := settledPort P inbox es (dgOf g (.ofNat (D + hPost))) now
        Acts H Q N vault_ now (patient P more) [] (patient P' more) ∧ Held P' rent v.mem (A 1) ∧
        dgOf g (.ofNat (A 7 + bw bPre)) = P.v.root ∧ dgOf g (.ofNat (A 7 + bw bPost)) = P'.v.root ∧
        ∃ seq : UInt64, dw g (A 1) vSeq = some seq ∧ dw v.mem (A 1) vSeq = some (seq + 1) ∧
          ((amt (Life.flows es) = 0 ∧ Keeps [(heap, 32768), (A 1 + 88, 10240)] g v.mem) ∨
            (amt (Life.flows es) ≠ 0 ∧ NewBatch S g v.mem A L D l (K4 K (tagB "SSQHEAD2" ++ bytesAt g (.ofNat (D + 1)) headerLen)) ∧
              IsBatch K P' v.mem (A 2) (dgOf g (.ofNat (A 1 + aKey))) seq P.v.exits.length es))) := by
  obtain ⟨g, c, A, L, D, l, B, r⟩ := vault_ran b hS E F e
  refine ⟨g, c, A, L, D, l, B, fun t q P rent hV kp hsent ent hres hcheck hnext hlast => ?_⟩
  obtain ⟨n, g', r, fin⟩ := r _ settle (by simp only [handlers, List.mem_cons, true_or, or_true]) t
  obtain ⟨c8, now, inbox, more, es, clk, told, keys, tag, rest⟩ := settle_acts (H := H) (Q := Q) (N := N) (vault_ := vault_) T Y hK B r q hV kp hsent ent hres hcheck hnext hlast
  rw [at_val] at t
  rw [fin (by rw [at_val]; exact tag _ t)]
  exact ⟨c8, now, inbox, more, es, clk, told, keys, rest⟩

#assert_std_axioms vault_settles exitsRoot_ok settle_checked settle_timed settle_record settle_written settle_acts
end Settle

end SolanaLift.Vault

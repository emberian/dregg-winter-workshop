-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntryIds
import PanZk.ZkLean.ZkLeanPortBinding

/-!
# The ports checked by region 17 of the Agile book

`put_dag` in `step/agile_book.rs` records the port pointers in the second
words of successive cells. Imports index a table of schema and six-word
commitment pairs. The export count advances *within* a shard. These local
checks do not entail `Shards.checkPorts`, which uses a fixed prior set,
a particular schema, fresh exports and no duplicates.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked dg)
open PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound

set_option autoImplicit false
set_option maxRecDepth 8192

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}

open PanZk.ZkLean.HolographicEnv

/-- Slot +6 holds the import index. An export uses the current count instead.
The fourth header word is unused. All address calculations are on words. -/
def TableMatch (H : Sponge64) (mem : Heap) (p expArr cnt : Word) : Prop :=
  let imp := (mem p).1.getLsbD 0
  let j := (mem (p + 6#64)).1
  let e := expArr + ((if imp then j else cnt) <<< 2)
  let c := portCommit H mem p
  (imp = true → j.toNat < cnt.toNat) ∧
  (mem e).1 = (mem p).2 ∧ (mem e).2 = c.w4 ∧ (mem (e ^^^ 1#64)).1 = c.w5 ∧
  readHash4 mem (e + 2#64) = c.lo

/-- The running export count, including exports of this shard. -/
def advanceExports (mem : Heap) (p cnt : Word) : Word :=
  if (mem p).1.getLsbD 0 = false then cnt + 1#64 else cnt

/-- The high commitment and high accumulator use one additional block each,
beyond the four blocks of `BusPortOk` and `Ports.blocks`. -/
def portHighBlock (H : Sponge64) (mem : Heap) (p : Word) : Block64 :=
  let w := readHash4 mem (p + 2#64)
  let s := readHash4 mem (p + 4#64)
  let c := (portCommit H mem p).lo
  (domDrgLinkA ^^^ 1#64, (mem p).2, w.1 ^^^ s.1, w.2.1 ^^^ s.2.1,
    w.2.2.1 ^^^ s.2.2.1, w.2.2.2 ^^^ s.2.2.2, c.1, c.2.1)

def accHighBlock (H : Sponge64) (acc : BusAcc) (dirSlot schema : Word) (c : Digest48) : Block64 :=
  let f := H (busFirstBlock acc dirSlot schema)
  (f.1 ^^^ (domDrgLinkA ^^^ 1#64), f.2.1, c.w4, c.w5, dirSlot, schema, c.lo.1, c.lo.2.2.1)

/-- One checked slot, including the export goal check and all six sponge queries. -/
structure PortVisit (H : Sponge64) (Q : Block64 → Prop) (mem : Heap)
    (ghPtr expArr cnt i p : Word) (acc : BusAcc) : Prop where
  port : BusPortOk H Q mem i p (readHash4 mem ghPtr)
  table : TableMatch H mem p expArr cnt
  high : Q (portHighBlock H mem p)
  first : Q (busFirstBlock acc (mem p).1 (mem p).2)
  low : Q (busNextBlock H acc (mem p).1 (mem p).2 (portCommit H mem p))
  last : Q (accHighBlock H acc (mem p).1 (mem p).2 (portCommit H mem p))

/-- The traversal starting at slot `i`, for `k` slots. Each next check sees
exactly the count and six accumulator words produced by its predecessor. -/
def PortWalk (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (ghPtr expArr arr : Word) :
    Nat → Nat → Word → BusAcc → Word → BusAcc → Prop
  | _, 0, cnt, acc, next, fin => next = cnt ∧ fin = acc
  | i, k+1, cnt, acc, next, fin =>
    let j := BitVec.ofNat 64 i
    let p := portPtr mem arr j
    PortVisit H Q mem ghPtr expArr cnt j p acc ∧
    PortWalk H Q mem ghPtr expArr arr (i+1) k (advanceExports mem p cnt)
      (busNext H acc (mem p).1 (mem p).2 (portCommit H mem p)) next fin

def portsFrom (H : Sponge64) (mem : Heap) (arr : Word) : Nat → Nat → List PanZk.ZkLean.HolographicEnv.Port
  | _, 0 => []
  | i, k+1 =>
    let p := portPtr mem arr (BitVec.ofNat 64 i)
    ⟨(mem p).1.getLsbD 0, (mem p).2, portCommit H mem p⟩ :: portsFrom H mem arr (i+1) k

/-- The packed call `nPorts <<< 32` preserves only the low half of `nPorts`. -/
def agilePorts (H : Sponge64) (mem : Heap) (arr nPorts : Word) : List PanZk.ZkLean.HolographicEnv.Port :=
  portsFrom H mem arr 0 (lo32 nPorts).toNat

theorem agilePorts_length (H : Sponge64) (mem : Heap) (arr nPorts : Word) :
    (agilePorts H mem arr nPorts).length = (lo32 nPorts).toNat := by
  have len (i k : Nat) : (portsFrom H mem arr i k).length = k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [portsFrom, List.length_cons, ih]
  exact len _ _

theorem agilePorts_length_of_lt (H : Sponge64) (mem : Heap) (arr nPorts : Word)
    (small : nPorts.toNat < 2^32) : (agilePorts H mem arr nPorts).length = nPorts.toNat := by
  rw [agilePorts_length, lo32_of_lt small]

/-- The region 18 caller observes the returned accumulator and export count. -/
def PortsChecked (H : Sponge64) (Q : Block64 → Prop) (mem : Heap)
    (ghPtr expArr expCnt portArr nPorts : Word) (lo : Dg) (a4 a5 next : Word) : Prop :=
  PortWalk H Q mem ghPtr expArr portArr 0 (lo32 nPorts).toNat expCnt zeroAcc next
    ((lo.a, lo.b, lo.c, lo.d), a4, a5)

theorem portsChecked_zero (H : Sponge64) (Q : Block64 → Prop) (mem : Heap)
    (ghPtr expArr expCnt portArr : Word) :
    PortsChecked H Q mem ghPtr expArr expCnt portArr 0#64 Dg.zero 0#64 0#64 expCnt :=
  ⟨rfl, rfl⟩

private theorem rebuild_dir {d : Word} {i : Nat} (slot : d >>> 1 = BitVec.ofNat 64 i) :
    (if d.getLsbD 0 then 1#64 else 0#64) ||| BitVec.ofNat 64 i <<< 1 = d := by
  rw [← slot]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  cases j with
  | zero => cases d.getLsbD 0 <;> simp
  | succ j =>
    cases d.getLsbD 0 <;> simp [Nat.add_comm 1 j, hj]

theorem PortWalk.fold {gh exp arr cnt next : Word} {i k : Nat} {acc fin : BusAcc}
    (walk : PortWalk H Q mem gh exp arr i k cnt acc next fin) :
    fin = busFold H mem arr i k acc ∧
    fin = Ports.fold H (portsFrom H mem arr i k) i acc ∧
    ∀ x ∈ Ports.blocks H (portsFrom H mem arr i k) i acc, Q x := by
  induction k generalizing i acc cnt with
  | zero => exact ⟨walk.2, walk.2, by simp [portsFrom, Ports.blocks]⟩
  | succ k ih =>
    rw [PortWalk] at walk
    obtain ⟨visit, tail⟩ := walk
    obtain ⟨h, e, q⟩ := ih tail
    simp only [busFold, portsFrom, Ports.fold, Ports.blocks, Ports.dir, rebuild_dir visit.port.1,
      List.mem_cons, forall_eq_or_imp]
    exact ⟨h, e, visit.first, visit.low, q⟩

variable {ghPtr expArr expCnt portArr nPorts a4 a5 next : Word} {lo : Dg}

theorem PortsChecked.fold (h : PortsChecked H Q mem ghPtr expArr expCnt portArr nPorts lo a4 a5 next) :
    ((lo.a, lo.b, lo.c, lo.d), a4, a5) = Ports.fold H (agilePorts H mem portArr nPorts) 0 zeroAcc :=
  (PortWalk.fold h).2.1

theorem PortsChecked.blocks (h : PortsChecked H Q mem ghPtr expArr expCnt portArr nPorts lo a4 a5 next) :
    ∀ x ∈ Ports.blocks H (agilePorts H mem portArr nPorts) 0 zeroAcc, Q x :=
  (PortWalk.fold h).2.2

private theorem query_words (hs : IsComp (comp H) (asked Q) sponge)
    {a b c d e f g h i j k l : Word}
    (s : sponge ([a,b,c,d,e,f,g,h] ++ [i,j,k,l])) :
    Q (a,b,c,d,e,f,g,h) ∧ H (a,b,c,d,e,f,g,h) = (i,j,k,l) := by
  obtain ⟨eq, q⟩ := hs ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ ⟨i,j,k,l⟩ s
  exact ⟨q, (congrArg (fun x : Dg => (x.a,x.b,x.c,x.d)) eq).symm⟩

private theorem same_words {u v : Hash256}
    (eq : ((u.1 ^^^ v.1) ||| (u.2.1 ^^^ v.2.1)) |||
      ((u.2.2.1 ^^^ v.2.2.1) ||| (u.2.2.2 ^^^ v.2.2.2)) = 0#64) : u = v :=
  hash256_of_words (group_eq (group_left (group_left eq))) (group_eq (group_right (group_left eq)))
    (group_eq (group_left (group_right eq))) (group_eq (group_right (group_right eq)))

def portAccAt (mem : Heap) (st : Word) : BusAcc :=
  busAccAt mem (recAt mem st).b (recAt mem st).c

def portMetaAt (mem : Heap) (st : Word) : Dg := recAt mem (recAt mem st).d

/-- One activation. In particular, the tail call uses an unmasked increment. -/
private def PortStep (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (CallOk : SRec → Prop)
    (a0 st ret : Word) : Prop :=
  let i := lo32 a0
  let n := hi32 a0
  let arr := (recAt mem st).a
  let md := portMetaAt mem st
  let p := portPtr mem arr i
  (¬ i.toNat < n.toNat → ret = st) ∧
  (i.toNat < n.toNat →
    PortVisit H Q mem md.a md.b md.c i p (portAccAt mem st) ∧
    ∃ st', (recAt mem st').a = arr ∧
      portMetaAt mem st' = ⟨md.a, md.b, advanceExports mem p md.c, 0#64⟩ ∧
      portAccAt mem st' = busNext H (portAccAt mem st) (mem p).1 (mem p).2 (portCommit H mem p) ∧
      Called CallOk 17#64 ((i + 1#64) ||| (n <<< 32)) st' ret)

set_option maxHeartbeats 2000000 in
private theorem busPort_step (hs : IsComp (comp H) (asked Q) sponge)
    (CallOk : SRec → Prop) (a0 st fuelIn : Word) (rs : List Reply)
    (hok : (evalSrc busPortSrc a0 st fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc busPortSrc a0 st fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    PortStep H Q mem CallOk a0 st (evalSrc busPortSrc a0 st fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 busPortSrc (by decide +kernel) mem sponge CallOk
    a0 st fuelIn rs (PortStep H Q mem CallOk a0 st) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  clear hok hlog
  by_cases hlt : (a0 &&& 4294967295#64).toNat < (a0 >>> 32).toNat
  · refine ⟨fun h => absurd hlt h, fun _ => ?_⟩
    have guard : (18446744073709551615#64 &&& maskOf true).getLsbD 0 = true := rfl
    zl_fire [hlt, guard] at *
    simp only [BitVec.getLsbD_and, maskOf_getLsbD_zero, Bool.true_and,
      show (18446744073709551615#64).getLsbD 0 = true from rfl, Bool.not_eq_true'] at hn2 hn5
    let p := portPtr mem (recAt mem st).a (lo32 a0)
    let w := readHash4 mem (p + 2#64)
    let s := readHash4 mem (p + 4#64)
    have sh : H (domDrgLinkA, domDrgLinkB, (mem p).2, s.1, s.2.1, s.2.2.1, s.2.2.2, 6#64) =
        (v66,v67,v68,v69) := (query_words hs hhashT47).2
    have c : hashPair H (v66,v67,v68,v69) w = (v70,v71,v72,v73) := (query_words hs hhashT48).2
    have ch : H (domDrgLinkA ^^^ 1#64, (mem p).2, w.1 ^^^ s.1, w.2.1 ^^^ s.2.1,
        w.2.2.1 ^^^ s.2.2.1, w.2.2.2 ^^^ s.2.2.2, v70, v71) = (v78,v79,v80,v81) :=
      (query_words hs hhashT53).2
    have commit : portCommit H mem p = ⟨(v70,v71,v72,v73),v78,v79⟩ := by
      unfold portCommit drglinkBusCommit48
      dsimp only
      rw [sh, c]
      dsimp only
      rw [ch]
    have f : H (busFirstBlock (portAccAt mem st) (mem p).1 (mem p).2) = (v145,v146,v147,v148) :=
      (query_words hs hhashT111).2
    have nlo : H (v145,v146,v147,v148,v70,v71,v72,v73) = (v149,v150,v151,v152) :=
      (query_words hs hhashT112).2
    have nhi : H (v145 ^^^ (domDrgLinkA ^^^ 1#64), v146, v78, v79,
        (mem p).1, (mem p).2, v70, v72) = (v154,v155,v156,v157) := by
      rw [← hn3, ← hn4]
      exact (query_words hs hhashT114).2
    refine ⟨⟨⟨hn1, ?_, ?_, ?_, ?_⟩, ?_, ?_, (query_words hs hhashT111).1, ?_, ?_⟩,
      v161, by simp only [recAt, hallocT118.1], ?_, ?_, ⟨_, _, hcallT122⟩⟩
    · intro expDir
      have bit := group_bit0 expDir
      rw [BitVec.getLsbD_and] at bit
      have h : (mem (mem ((mem st).1 + (a0 &&& 4294967295#64))).2).1.getLsbD 0 = false :=
        (Bool.and_true _).symm.trans bit
      zl_fire [h] at hn2
      exact same_words hn2
    · rw [commit]; exact hn3.symm
    · rw [commit]; exact hn4.symm
    · intro x hx
      simp only [drglinkBusCommit48Blocks, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (query_words hs hhashT47).1
      · rw [sh]; exact (query_words hs hhashT48).1
    · unfold TableMatch
      dsimp only
      rw [commit]
      exact ⟨hn5, hn6, hn7.trans hn3, hn8.trans hn4, same_words hn9⟩
    · unfold portHighBlock
      dsimp only
      rw [commit]
      exact (query_words hs hhashT53).1
    · unfold busNextBlock
      dsimp only [busFirstBlock] at f ⊢
      rw [commit, f]
      exact (query_words hs hhashT112).1
    · unfold accHighBlock
      dsimp only
      rw [commit, f]
      dsimp only
      rw [← hn3, ← hn4]
      exact (query_words hs hhashT114).1
    · simp only [portMetaAt, recAt, hallocT118.2, hallocT117.1, hallocT117.2]
      rfl
    · unfold busNext
      dsimp only [busFirstBlock] at f ⊢
      rw [commit, f]
      dsimp only
      rw [nlo, nhi]
      simp only [portAccAt, recAt, hallocT118.1, hallocT118.2, busAccAt, readHash4,
        hallocT115.1, hallocT115.2, hallocT116.1]
  · exact ⟨fun _ => by zl_fire [hlt], fun h => absurd h hlt⟩

/-- Region 17 from an arbitrary packed index/count and state. -/
def BusPortContract (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem a0 st _ ret =>
  let md := portMetaAt mem st
  let md' := portMetaAt mem ret
  let i := (lo32 a0).toNat
  let n := (hi32 a0).toNat
  (recAt mem ret).a = (recAt mem st).a ∧ md'.a = md.a ∧ md'.b = md.b ∧
  PortWalk H Q mem md.a md.b (recAt mem st).a i (n - i) md.c (portAccAt mem st)
    md'.c (portAccAt mem ret)

private def PortResult (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (r : SRec) : Prop :=
  r.region = 17#64 → r.status = 0#64 → BusPortContract H Q mem r.arg0 r.arg1 r.carry r.ret

private theorem portStep_walk {a0 st ret : Word}
    (step : PortStep H Q mem (PortResult H Q mem) a0 st ret) :
    BusPortContract H Q mem a0 st [] ret := by
  by_cases h : (lo32 a0).toNat < (hi32 a0).toNat
  · obtain ⟨visit, st', arr, md, acc, _, _, called⟩ := step.2 h
    have tail := called rfl rfl
    have hn := hi32_bound a0
    have hi : (lo32 a0 + 1#64).toNat = (lo32 a0).toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
    have inc := lo32_of_lt (x := lo32 a0 + 1#64) (by omega)
    have ⟨el, eh⟩ := pack32_unpack (lo32 a0 + 1#64) (hi32 a0)
    change lo32 (lo32 (lo32 a0 + 1#64) ||| hi32 a0 <<< 32) = lo32 (lo32 a0 + 1#64) at el
    change hi32 (lo32 (lo32 a0 + 1#64) ||| hi32 a0 <<< 32) = lo32 (hi32 a0) at eh
    rw [inc] at el eh
    rw [lo32_of_lt hn] at eh
    simp only [BusPortContract, el, eh, hi, arr, md, acc] at tail
    refine ⟨tail.1, tail.2.1, tail.2.2.1, ?_⟩
    have diff : (hi32 a0).toNat - (lo32 a0).toNat =
        ((hi32 a0).toNat - ((lo32 a0).toNat + 1)) + 1 := by omega
    rw [diff, PortWalk, bv64_ofNat_toNat]
    exact ⟨visit, tail.2.2.2⟩
  · rw [step.1 h]
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]
    exact ⟨rfl, rfl⟩

/-- Every successful derivation of the actual Agile bus region satisfies
the traversal contract. The recursive call comes from its execution log. -/
theorem busPort_contract (hs : IsComp (comp H) (asked Q) sponge) {r : SRec}
    (run : BookSem agileBook mem sponge r) (region : r.region = 17#64) (ok : r.status = 0#64) :
    BusPortContract H Q mem r.arg0 r.arg1 r.carry r.ret := by
  induction run with
  | mk r calls hr _ ih =>
    obtain ⟨src, hsrc, id, len, rs, ret, _, st, log, valid⟩ := hr
    have eq := agile_lookup busPortId busPortSrc rfl src hsrc (id.trans region)
    subst src
    have nil : r.carry = [] := List.eq_nil_of_length_eq_zero len
    rw [nil] at ret st log valid ⊢
    rw [← ret]
    apply portStep_walk
    refine busPort_step hs _ _ _ _ rs (st.trans ok) ?_
    intro qr hqr
    refine ⟨valid qr hqr, fun c hc => ih c ?_⟩
    rw [← log]
    exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩

/-- The initialized call made by `checkDagProg`. The initial state and
zero accumulator come from the caller's allocations in this same heap. -/
theorem busPort_run (hs : IsComp (comp H) (asked Q) sponge) {z md st f out f' : Word}
    (hz : recAt mem z = Dg.zero)
    (hm : recAt mem md = ⟨ghPtr, expArr, expCnt, 0#64⟩)
    (hst : recAt mem st = ⟨portArr, z, z, md⟩)
    (run : BookSem agileBook mem sponge ⟨17#64, nPorts <<< 32, st, f, out, f', 0#64, []⟩) :
    PortsChecked H Q mem ghPtr expArr expCnt portArr nPorts
      (recAt mem (recAt mem out).b) (recAt mem (recAt mem out).c).a
      (recAt mem (recAt mem out).c).b (recAt mem (recAt mem out).d).c := by
  have walk := (busPort_contract hs run rfl rfl).2.2.2
  have init : portAccAt mem st = zeroAcc := by
    unfold portAccAt
    rw [hst]
    change ((fun x : Dg => ((x.a, x.b, x.c, x.d), x.a, x.b)) (recAt mem z)) = zeroAcc
    rw [hz]; rfl
  have metaEq : portMetaAt mem st = ⟨ghPtr, expArr, expCnt, 0#64⟩ := by
    unfold portMetaAt
    rw [hst]
    exact hm
  have ⟨el, eh⟩ := pack32_unpack 0#64 nPorts
  simp only [BitVec.zero_and, BitVec.zero_or] at el eh
  change lo32 (nPorts <<< 32) = 0#64 at el
  change hi32 (nPorts <<< 32) = lo32 nPorts at eh
  simp only [el, eh, init, metaEq, hst, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero] at walk
  exact walk

#assert_std_axioms PortWalk.fold PortsChecked.fold PortsChecked.blocks
  agilePorts_length agilePorts_length_of_lt portsChecked_zero busPort_contract busPort_run

end PanZk.Zkvm.SolanaSquared.Agile

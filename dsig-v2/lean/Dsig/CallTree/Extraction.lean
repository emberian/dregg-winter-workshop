import Dsig.CallTree.PublicDecisionSound
import Dsig.Piop.PiopZkSoundMain

/-! # Extraction for a decoded call-tree action

The verifier has already authenticated and decoded the signed transcript.
Check the action against its public data, including the routing and padding
columns for each registered span. Extract the private JSON witness at the
hiding verifier's threshold, on that same public assignment.
-/

namespace Dsig.CallTree.Authorization

open Dsig.Piop Dsig.Ir Dsig.Automata
open Dsig.Piop.ZkSound Dsig.Piop.ZkVerifier Dsig.Piop.Verifier
open Dsig.CallTree.PublicDecision Dsig.CallTree.PublicDecisionSound

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Check a span against the public columns, including competing routes
from live rows outside the span. All loop bounds are public. -/
def checkSpan (pub : TableAssignment) (sp : SegSpanSpec) (commit : List Nat) : Bool :=
  let n := zkSegNumBlocks sp.len
  let last := 64 * (sp.blk0 + n - 1)
  decide (0 < sp.len ∧ sp.start + sp.len ≤ 256 ∧ sp.blk0 + n ≤ zkSegMaxPerms ∧
    commit.length = zkSegCommitBytes) &&
  commit.all (fun x => decide (x < 256)) &&
  (List.range (sp.start + sp.len)).all (fun r =>
    decide (sp.start ≤ r → pub "tok" "red" r = Fp61.ofNat 1)) &&
  (List.range 256).all (fun r =>
    !(decide (pub "tok" "red" r = Fp61.ofNat 1)) ||
    (List.range 8).all fun k => (List.range sp.len).all fun o => (List.range 8).all fun j =>
      let b := (zkSegSaltBytes + o) / zkSegRate
      let pos := (zkSegSaltBytes + o) % zkSegRate
      decide (CommRingOps.add (pub "tok" "seg_z0" r) (Fp61.ofNat k) =
        Fp61.ofNat (64 * (sp.blk0 + b) + 8 * (pos % 8) + j) →
        pub "tok" "seg_lane" r = Fp61.ofNat (pos / 8) →
        r = sp.start + o ∧ k = j)) &&
  (List.range 64).all (fun z => decide (pub "kblk" "is_first_blk" (64 * sp.blk0 + z) = Fp61.ofNat 1)) &&
  (List.range n).all (fun b => (List.range 64).all fun z =>
    let row := 64 * (sp.blk0 + b) + z
    decide ((b + 1 < n → pub "kblk" "is_chain_src" row = Fp61.ofNat 1) ∧
      (1 ≤ b → pub "kblk" "is_chain_dst" row = Fp61.ofNat 1))) &&
  (List.range n).all (fun b => (List.range 17).all fun l => (List.range 64).all fun z =>
    let pos := 8 * l + z / 8
    let i := zkSegRate * b + 8 * l + z / 8
    let row := 64 * (sp.blk0 + b) + z
    decide (pub "kblk" s!"pop_{l}" row =
      Fp61.ofNat (if zkSegSaltBytes ≤ i ∧ i < zkSegSaltBytes + sp.len then 1 else 0) ∧
      pub "kblk" s!"pad_{l}" row = Fp61.ofNat (if zkSegSaltBytes + sp.len ≤ i then 1 else 0) ∧
      (zkSegSaltBytes + sp.len ≤ zkSegRate * b + pos →
        pub "kblk" s!"padv_{l}" row = Fp61.ofNat
          (if (zkPadByte (zkSegSaltBytes + sp.len) b pos).toNat.testBit (z % 8) then 1 else 0)))) &&
  (List.range 64).all (fun z => decide (pub "kblk" "is_last_blk" (last + z) = Fp61.ofNat 1)) &&
  (List.range 4).all (fun k => (List.range 64).all fun z =>
    decide (pub "kblk" s!"h{k}" (last + z) =
      Fp61.ofNat (if (commit.getD (8 * k + z / 8) 0).testBit (z % 8) then 1 else 0)))

theorem layout_of_check {pub : TableAssignment} {sp : SegSpanSpec} {commit : List Nat}
    (h : checkSpan pub sp commit = true) : ValidSegLayout "tok" "red" 256 pub sp commit := by
  simp only [checkSpan, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc] at h
  obtain ⟨pos, rows, perms, len, lt, live, route, first, chain, cols, last, digest⟩ := h
  exact ⟨pos, rows, perms, len, lt, fun r lo hi => live r hi lo, fun r hr on => (route r hr).resolve_left (fun off => off on), first,
    fun b hb z hz => (chain b (Nat.lt_trans (Nat.lt_succ_self b) hb) z hz).1 hb,
    fun b lo hi z hz => (chain b hi z hz).2 lo, fun b hb l hl z hz => (cols b hb l hl z hz).1,
    fun b hb l hl z hz => (cols b hb l hl z hz).2.1,
    fun b hb l hl z hz => (cols b hb l hl z hz).2.2, last, digest⟩

def checkId (bs : List UInt8) : Bool :=
  decide (bs.length < 2 ^ 64) && idLen64 (UInt64.ofNat bs.length) && bs.all idByte8

theorem id_of_check {bs : List UInt8} (h : checkId bs = true) : validId bs := by
  simp only [checkId, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (validId_iff _ h.1.1).mpr ⟨h.1.2, h.2⟩

def checkAction (a : PublicAction) (id : CallId) (d : Decoded) : Bool :=
  decide (d.callId = id) && decide (d.cap < zkPolicyCapBound) &&
    decide (d.fields.status = "needs_response".toUTF8.data.toList) &&
    decide (a.kind ∈ d.kinds.values) && checkId d.fields.customer && checkId d.fields.charge &&
    decide (a = synth a.kind d.fields d.cap) && decide (d.template = template a id) &&
    d.spans.all (fun s => checkSpan d.pub s.1 s.2)

-- Check the public layer separately. Even an internally consistent
-- request for the uncapped amount has to fail.
#guard
  let id : CallId := Vector.replicate 16 0
  let f : Fields := ⟨[65], 8, [66], "needs_response".toUTF8.data.toList⟩
  let a := synth .refund f 5
  let d : Decoded := ⟨id, f, 5, .refundOnly, template a id, fun _ _ _ => Fp61.ofNat 0, []⟩
  let over := {a with amount := 8}
  checkAction a id d && !checkAction over id {d with template := template over id} &&
    !checkAction a id {d with kinds := .webhookOnly} && !checkAction a id {d with template := []}

-- The fixed descriptor must actually pass validation.
#guard (validateDescriptor callTreeJsonDescriptor).isOk

/-- The count includes only runs whose returned claims hold on the
committed tables. A single successful byte transcript cannot supply it. -/
theorem authorized_of_piop {F : Type} [LawfulField F] [DecidableEq F]
    (a : PublicAction) (id : CallId) (d : Decoded) (publicOk : checkAction a id d = true)
    (ι : Fp61 → F) (limb : Nat → F) (Chat : TableAssignment)
    (Gc Psi : Nat → Nat → Nat → Fp61) (P : List F → Nat → List F) (K : Nat)
    (hom : FpHom ι) (valid : validateDescriptor callTreeJsonDescriptor = .ok ())
    (size : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (nd : S.Nodup)
    (many : zkErr callTreeJsonDescriptor K * S.length ^ numChallengesZk callTreeJsonDescriptor <
      ((Twist.tuples S (numChallengesZk callTreeJsonDescriptor)).filter
        (RunGoodZk ι limb callTreeJsonDescriptor d.pub Chat Gc Psi P K)).length * S.length) :
    Authorized a id d := by
  have sat := piop_zk_extract ι limb callTreeJsonDescriptor d.pub Chat Gc Psi P K
    hom valid rfl rfl size S nd many
  simp only [checkAction, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at publicOk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨call, cap⟩, status⟩, kind⟩, cust⟩, charge⟩, action⟩, req⟩, spans⟩ := publicOk
  exact ⟨call, ⟨Chat, sat.1⟩, fun s hs => layout_of_check (spans s hs),
    (accepts_iff _ _).mpr cap, status, kind, id_of_check cust, id_of_check charge,
    action, by rw [← action, call]; exact req⟩

#assert_std_axioms layout_of_check id_of_check authorized_of_piop

end Dsig.CallTree.Authorization

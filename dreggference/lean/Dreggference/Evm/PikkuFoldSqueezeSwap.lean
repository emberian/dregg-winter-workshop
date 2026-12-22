-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleMem

/-! A framed byte-swap call. Its only writes are to registers 42 through 44. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def Apart (F G : Mem) : Prop := ∀ a, a < 32*42 ∨ 32*45 ≤ a → G a = F a

theorem Apart.write {F G : Mem} (h : Apart F G) (i v : Nat) (hi : 42 ≤ i ∧ i < 45) :
    Apart F (put G i v) := by
  intro a ha
  rw [put,upd_apart _ _ _ (by rw [word_length]; omega),h _ ha]

theorem Apart.read {F G : Mem} (h : Apart F G) (a : Nat)
    (ha : a+32 ≤ 32*42 ∨ 32*45 ≤ a) : val G a = val F a :=
  val_congr (fun j _ _ => h _ (by omega))

private theorem scratch (e : Env) {base : Mem} {i : Nat} (hi : 42 ≤ i ∧ i < 45)
    {expr : EvmStmt} (run : ∀ F, ∃ x, prun e.ctx.calldata expr (F,[]) = some (F,[x])) :
    Exec e (Apart base) (Apart base) (setVar i expr) := by
  apply C80.start
  intro f h
  obtain ⟨x,hx⟩ := run f
  exact doneWith (assign e f (by omega) x hx) (h.write _ _ hi)

theorem bswap_frame (e : Env) (base : Mem) :
    Exec e (Apart base) (Apart base) pkfFnBswap64.body := by
  unfold pkfFnBswap64
  refine hoare_cons (scratch e (by decide) (fun _ => ⟨_,rfl⟩)) ?_
  refine hoare_cons (scratch e (by decide) (fun _ => ⟨_,rfl⟩)) ?_
  refine hoare_cons (scratch e (by decide) (fun _ => ⟨_,rfl⟩)) ?_
  refine hoare_cons (scratch e (by decide) (fun _ => ⟨_,rfl⟩)) ?_
  refine hoare_cons (scratch e (by decide) (fun _ => ⟨_,rfl⟩)) ?_
  exact scratch e (by decide) (fun _ => ⟨_,rfl⟩)

/-- Conjoin two facts about the same successful continuation. -/
theorem both {e : Env} {s : EvmStmt} {F : Mem} {P Q : Mem → Prop}
    (p : From e F P s) (q : From e F Q s) : From e F (fun G => P G ∧ Q G) s := by
  intro t h
  have hp := p t h
  have hq := q t h
  cases eq : evalStmt pikkuFoldVerifierProg.fns e.ctx e.rank s e.d t with
  | halt o => rw [eq] at hp; exact hp
  | cont u =>
    rw [eq] at hp hq
    obtain ⟨G,hG,l⟩ := hp
    obtain ⟨H,hH,r⟩ := hq
    have sameMem : H = G := r.2.1.symm.trans l.2.1
    subst H
    exact ⟨G,⟨hG,hH⟩,l⟩

theorem invoke (e : Env) {n : Nat} {fn : EvmFn} {F : Mem} {Q : Mem → Prop}
    (hr : n < e.rank) (hf : pikkuFoldVerifierProg.fns[n]? = some fn)
    (body : ∀ d, From ⟨e.ctx,e.w,d,n⟩ F Q fn.body) :
    From e F Q (.callFn n) :=
  hoare_callFn_ex (Pg := Q) (accepts_haltOk _) hr hf body

theorem swap64 (e : Env) (hr : 0 < e.rank) (F : Mem) {expr : EvmStmt} {x : Nat}
    (hx : x < 2^256) (run : prun e.ctx.calldata expr (F,[]) = some (F,[x])) :
    From e F (fun G => Apart F G ∧ reg G 43 = bsw x) (callBswap64 expr) := by
  refine hoare_seq (assign e F (by decide) x run) ?_
  refine invoke e (fn := pkfFnBswap64) hr rfl ?_
  intro d
  let G := put F 42 x
  let inner : Env := ⟨e.ctx,e.w,d,0⟩
  have h : Apart F G := Apart.write (F := F) (G := F) (fun _ _ => rfl) 42 x (by decide)
  refine both (enter h (bswap_frame inner F)) ?_
  refine hoare_weaken (P := St e.w fun v => v = reg G)
    (fun u l => ⟨reg G,rfl,G,fun _ _ => rfl,l⟩) ?_ (fun _ p => p)
    (bswap_body (accepts_haltOk _) (reg G))
  intro u ⟨v,⟨_,out⟩,H,vh,l⟩
  refine ⟨H,?_,l⟩
  exact (vh 43 (by decide)).trans (out.trans (congrArg bsw (same F 42 hx)))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.bswap_frame
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.swap64

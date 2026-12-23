-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierDefs

/-!
# PanZk.ZkLean.AgileVerifierModel — the exported environment of the verifier statements in a set model

`agileModel M : EnvModel M env`, for any set model `M` with a universe above the propositions: every constant lies in what its declared type
denotes, a definition has the value of its body, and the rules of the recursors hold.
-/

namespace PanZk.ZkLean.AgileVerifierModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.AgileVerifierEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VaultFloor (Bits)
open PanZk.ZkLean.AgileVerifier (Tm Fm Code Tms Nats Ports Lbls)
open Rep
open PanZk.ZkLean.KernelDen

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem entries_shut : AllShut entries := by decide +kernel

theorem entries_structs : ∀ ci ∈ entries, isStruct ci = true → ci.name = iAnd ∨ ci.name = iExists ∨ ci.name = iTrue := by decide +kernel

/-- The declarations before the prelude's, newest first. -/
def own : List ConstInfo := entries.take 91

theorem own_ok (hN : 0 < N) : AllOk (vals M) own :=
  ⟨ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_migrates,                                -- iMigrates
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_carried,                                 -- iCarried
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_refines,                                 -- iRefines
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_cagedVerifier,                           -- iCagedVerifier
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_admitsVerifier,                          -- iAdmitsVerifier
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_fireExit,                                -- iFireExit
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_wins hN,                                 -- iWins
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_authd hN,                                -- iAuthd
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_leaves hN,                               -- iLeaves
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_cage,                                    -- iCage
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_clash hN,                                -- iClash
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_kept,                                    -- iKept
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_dig,                                     -- iDig
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_flows,                                   -- iFlows
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_shift,                                   -- iShift
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_floor,                                   -- iFloor
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_capAt,                                   -- iCapAt
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_floorAt hN,                              -- iFloorAt
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_noneOut,                                 -- iNoneOut
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_kindAt,                                  -- iKindAt
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_signed,                                  -- iSigned
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_root,                                    -- iRoot
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_pair,                                    -- iPair
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_sound hN,                                -- iSound
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_distinct,                                -- iDistinct
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_invHolds,                                -- iInvHolds
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_look,                                    -- iLook
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_own,                                     -- iOwn
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_tab,                                     -- iTab
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_holds hN,                                -- iHolds
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_extOk,                                   -- iExtOk
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_acc,                                     -- iAcc
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_run hN,                                  -- iRun
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_exec,                                    -- iExec
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_push,                                    -- iPush
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_sat hN,                                  -- iSat
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_val,                                     -- iVal
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_single,                                  -- iSingle
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_noMsgs,                                  -- iNoMsgs
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_zeros,                                   -- iZeros
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_tapes,                                   -- iTapes
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_pushT,                                   -- iPushT
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_lawful,                                  -- iLawful
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_le,                                      -- iLe
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_mul,                                     -- iMul
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_two64,                                   -- iTwo64
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_lt,                                      -- iLt
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_within,                                  -- iWithin
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_memN hN,                                 -- iMemN
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_memL hN,                                 -- iMemL
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_either hN,                               -- iEither
   ok_defn _ rfl (fun _ _ => by den) fun _ _ => d_absurd,                                  -- iAbsurd
   ok_type isLbls,                                                                              -- iLbls
   ok_lean _ rfl fun _ _ => by den,                                                        -- iLblsNil
   ok_lean _ rfl fun _ _ => by den,                                                        -- iLblsCons
   ok_rec isLbls,                                                                               -- iLblsRec
   ok_type isTms,                                                                               -- iTms
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmsNil
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmsCons
   ok_rec isTms,                                                                                -- iTmsRec
   ok_type isCode,                                                                              -- iCode
   ok_lean _ rfl fun _ _ => by den,                                                        -- iCodeSet
   ok_lean _ rfl fun _ _ => by den,                                                        -- iCodeAssert
   ok_lean _ rfl fun _ _ => by den,                                                        -- iCodeSeq
   ok_lean _ rfl fun _ _ => by den,                                                        -- iCodeLoop
   ok_rec isCode,                                                                               -- iCodeRec
   ok_type isFm,                                                                                -- iFm
   ok_lean _ rfl fun _ _ => by den,                                                        -- iFmTt
   ok_lean _ rfl fun _ _ => by den,                                                        -- iFmEq
   ok_lean _ rfl fun _ _ => by den,                                                        -- iFmAnd
   ok_lean _ rfl fun _ _ => by den,                                                        -- iFmOr
   ok_rec isFm,                                                                                 -- iFmRec
   ok_type isTm,                                                                                -- iTm
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmLit
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmReg
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmRd
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmHash
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmAdd
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmMul
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmOp
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmSig
   ok_lean _ rfl fun _ _ => by den,                                                        -- iTmExt
   ok_rec isTm,                                                                                 -- iTmRec
   ok_type isNats,                                                                              -- iNats
   ok_lean _ rfl fun _ _ => by den,                                                        -- iNatsNil
   ok_lean _ rfl fun _ _ => by den,                                                        -- iNatsCons
   ok_rec isNats,                                                                               -- iNatsRec
   ok_type isPorts,                                                                             -- iPorts
   ok_lean _ rfl fun _ _ => by den,                                                        -- iPortsNil
   ok_lean _ rfl fun _ _ => by den,                                                        -- iPortsCons
   ok_rec isPorts,                                                                              -- iPortsRec
   trivial⟩

/-- **The environment of the verifier statements in a set model.** -/
noncomputable def agileModel (M : SetModel.{w} N) (hN : 0 < N) : EnvModel M env :=
  models (cs := own) (vals M) (fun _ => rfl) entries_shut (own_ok hN) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ entries_structs

end PanZk.ZkLean.AgileVerifierModel

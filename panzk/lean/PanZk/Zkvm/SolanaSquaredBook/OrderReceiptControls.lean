-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OrderReceiptOpening

/-!
# Public opening controls

Public words from two synthetic executions of the emitted book, with
the same first taker and a second order that misses. Only the message
and claim digests are needed by the receiver. These exercise opening
comparison independently of trace or proof verification.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.OrderReceipt.Controls

open Pool5FlowClear (compress)
open Fold (nameWords)

set_option autoImplicit false

private def inst : Dg := ⟨11, 22, 33, 44⟩
private def market : Dg := ⟨1, 0, 0, 0⟩
private def alice : Dg := ⟨2, 0, 0, 0⟩
private def bob : Dg := ⟨3, 0, 0, 0⟩

-- The signed ID is unchanged across runs. The claim includes the
-- transaction, so the two claims of the first owner are different.
private def first : Dg := ⟨9104855900665259875, 6262851639584617793, 9096329566575772446, 926505144054678015⟩
private def second : Dg := ⟨10705317318023691692, 18420069519984186053, 1472191526080343244, 10028267615721281598⟩

private def one : Expected :=
  ⟨42, 77, inst, ⟨553873503499440939, 9325918473507611084, 16338996424505037208, 4452672902128256546⟩,
    ⟨6148602066505676541, 9213025633961895681, 6342207091765790400, 293033490067101998⟩,
    market, [alice], [first],
    [⟨9576281933166295926, 15914380021035934953, 14427166210792559982, 13819605567338473820⟩]⟩

private def two : Expected :=
  ⟨42, 77, inst, ⟨16277378174219861993, 11765684305020297051, 14644169492145666166, 6138314887762144043⟩,
    ⟨17966843360522121993, 2791657993848201624, 6108740602611061831, 290430762565039484⟩,
    market, [alice, bob], [first, second],
    [⟨262278206582149207, 14677076617121877748, 13330018515444907354, 5756090837437044942⟩,
     ⟨8089040268650002150, 13719751362019597134, 15784556906287772631, 723473452347736451⟩]⟩

private def slips1 : Dg := ⟨17907051499025123908, 10615968690793148958, 11104349455669724251, 364358003409571535⟩
private def slips2 : Dg := ⟨13819787133751593925, 10897062572589654651, 14272972451332354995, 13766966650536996825⟩

private def frame (n ret fuel : Word) (post tx slips : Dg) (i : Nat) : Word :=
  let ws := [0, 0, 0, 4294967296] ++ Dg.zero.words ++ [ret, fuel, 0] ++ post.words ++
    inst.words ++ [n] ++ tx.words ++ market.words ++ [77] ++ slips.words
  ws.getD (i - nameWords) 0

private def single := frame 1 322 4294967250
  ⟨4972622695446562482, 16808700479061779350, 11888081150188350310, 13605597274543367953⟩ one.tx slips1

private def mixed := frame 2 620 4294967206
  ⟨18120037276743618861, 476736227667633749, 199653729867208491, 1571390220620813837⟩ two.tx slips2

private def accepts (x : Expected) := opening compress x Dg.zero slips2 mixed

#guard opening compress one Dg.zero slips1 single
#guard accepts two
#guard !accepts { two with signed := [first, first] }
#guard !accepts { two with signed := [second, first] }
#guard !accepts { two with signed := [first] }
#guard !accepts { two with owners := [bob, alice] }
#guard !accepts { two with legs := two.legs.reverse }
#guard !accepts { two with seq := 43 }
#guard !opening compress two Dg.zero slips1 mixed
#guard !opening compress two Dg.zero slips2 (fun i => if i == nameWords then 3 else mixed i)
#guard !opening compress two Dg.zero slips2 (fun i => if i == nameWords + 10 then 1 else mixed i)

-- Recompute both digests for swapped IDs. Even this consistent opening
-- fails against the original transaction.
#guard (let signed := [second, first]
        let salt := chain compress (saltBlocks two.seq signed)
        let tx := chain compress (txBlocks compress salt market two.owners)
        !accepts { two with signed, salt, tx })

-- The signature and the leg read different parts of a record. The key
-- commitment and verification key are immaterial to this message test.
private def filled : Filled :=
  ⟨alice, Dg.zero, Dg.zero, 0, 0, 0, 10000, 1, 9836, 5, 50, true, 13, 2⟩
private def missed : Filled :=
  ⟨bob, Dg.zero, Dg.zero, 0, 0, 0, 10000, 20000, 0, 6, 50, false, 0, 0⟩
private def other := { missed with least := 21000 }

#guard ids compress inst market 77 [filled, missed] == [first, second]
#guard chain compress (filled.slips ++ missed.slips) == slips2
#guard missed.tokens == 0 && missed.lamports == 0 - 6#64
#guard missed.leg two.tx inst 77 == other.leg two.tx inst 77
#guard !accepts { two with signed := ids compress inst market 77 [filled, other] }
#guard !accepts { two with signed := ids compress inst market 77 [filled, { missed with limited := true }] }
#guard !accepts { two with signed := ids compress inst market 77 [filled, { missed with nonce := 1 }] }
#guard !accepts { two with signed := ids compress inst market 77 [filled, { missed with last := 51 }] }
#guard !accepts { two with signed := ids compress inst market 77 [filled, { missed with fee := 5 }] }

end PanZk.Zkvm.SolanaSquared.Book.OrderReceipt.Controls

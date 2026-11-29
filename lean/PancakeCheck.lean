import PanZk.Pancake.Compile

open PanZk.Pancake

def renderedCrepResult (result : Option CrepResult) : String :=
  Sexp.render (option encodeCrepResult result)

def renderedPanResult (result : Option PanResult) : String :=
  Sexp.render (option encodePanResult result)

def checkVector : Vector → Decode String
  | .crepEval name prog initial expectedResult expectedFinal => do
      let (actualResult, actualFinal) ← Crep.evaluate prog initial
      let expectedResultText := renderedCrepResult expectedResult
      let actualResultText := renderedCrepResult actualResult
      if actualResultText != expectedResultText then
        .error s!"{name}: result mismatch\nexpected {expectedResultText}\nactual   {actualResultText}"
      else
        let expectedFinalText := Sexp.render (encodeCrepState expectedFinal)
        let actualFinalText := Sexp.render (encodeCrepState actualFinal)
        if actualFinalText != expectedFinalText then
          .error s!"{name}: final-state mismatch\nexpected {expectedFinalText}\nactual   {actualFinalText}"
        else .ok name
  | .panEval name prog initial expectedResult expectedFinal => do
      let (actualResult, actualFinal) ← Pan.evaluate prog initial
      let expectedResultText := renderedPanResult expectedResult
      let actualResultText := renderedPanResult actualResult
      if actualResultText != expectedResultText then
        .error s!"{name}: result mismatch\nexpected {expectedResultText}\nactual   {actualResultText}"
      else
        let expectedFinalText := Sexp.render (encodePanState expectedFinal)
        let actualFinalText := Sexp.render (encodePanState actualFinal)
        if actualFinalText != expectedFinalText then
          .error s!"{name}: final-state mismatch\nexpected {expectedFinalText}\nactual   {actualFinalText}"
        else .ok name
  | .panToCrep name panCode expectedCrepCode =>
      let actualCrepCode := Compile.compileToCrep panCode
      let expectedText := Sexp.render (encodeCode encodeCrepFunction expectedCrepCode)
      let actualText := Sexp.render (encodeCode encodeCrepFunction actualCrepCode)
      if actualText != expectedText then
        .error s!"{name}: crep-code mismatch\nexpected {expectedText}\nactual   {actualText}"
      else .ok name

def checkText (text : String) : Decode (List String) := do
  let forms ← Sexp.parse text
  let rec decodeAll (index : Nat) (remaining : List Sexp) : Decode (List Vector) :=
    match remaining with
    | [] => .ok []
    | form :: rest =>
        match decodeVector form with
        | .error message => .error s!"form {index}: {message}"
        | .ok vector => do
          let vectors ← decodeAll (index + 1) rest
          .ok (vector :: vectors)
  let vectors ← decodeAll 1 forms
  vectors.mapM checkVector

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: panzk-pancake FILE..."
    return 2
  let mut failed := false
  for path in args do
    try
      let text ← IO.FS.readFile path
      match checkText text with
      | .error message =>
          failed := true
          IO.eprintln s!"FAIL {path}: {message}"
      | .ok names =>
          for name in names do
            IO.println s!"OK {name}"
    catch error =>
      failed := true
      IO.eprintln s!"FAIL {path}: {error}"
  return if failed then 1 else 0

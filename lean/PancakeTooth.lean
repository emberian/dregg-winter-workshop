import PanZk.Pancake.Check

open PanZk.Pancake

def resultOnly (vector : Vector) : Decode String :=
  match vector with
  | .crepEval name prog initial expectedResult _ => do
      let (actualResult, _) ← Crep.evaluate prog initial
      if renderedCrepResult actualResult == renderedCrepResult expectedResult then .ok name
      else .error s!"{name}: result mismatch"
  | _ => .error "result-only tooth expects a crepLang vector"

def firstVector (text : String) : Decode Vector := do
  match ← Sexp.parse text with
  | [form] => decodeVector form
  | _ => .error "tooth input must contain exactly one vector"

def main (args : List String) : IO UInt32 := do
  match args with
  | [validPath, mutatedPath] =>
      try
        let validText ← IO.FS.readFile validPath
        let mutatedText ← IO.FS.readFile mutatedPath
        match checkText validText with
        | .error message =>
            IO.eprintln s!"TOOTH setup failed: valid vectors do not pass: {message}"
            return 1
        | .ok _ =>
            match checkText mutatedText with
            | .ok _ =>
                IO.eprintln "TOOTH failed: real checker accepted the mutated final memory"
                return 1
            | .error rejection =>
                match firstVector mutatedText with
                | .error message =>
                    IO.eprintln s!"TOOTH setup failed: {message}"
                    return 1
                | .ok vector =>
                    match resultOnly vector with
                    | .error message =>
                        IO.eprintln s!"TOOTH failed: weakened checker also rejected the mutation: {message}"
                        return 1
                    | .ok _ =>
                        IO.println s!"TOOTH ok: real checker rejected final-memory mutation; result-only checker accepted it"
                        IO.println s!"rejection: {rejection}"
                        return 0
      catch error =>
        IO.eprintln s!"TOOTH setup failed: {error}"
        return 1
  | _ =>
      IO.eprintln "usage: panzk-pancake-tooth VALID-FILE MUTATED-FILE"
      return 2

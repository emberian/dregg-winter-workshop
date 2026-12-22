# Executable exports of the models

Each directory here holds one Isabelle session whose parent is a session of the models. Its
theories give code equations for model definitions that are not executable as written (with
the lemma that justifies each one), define the entry points the test driver calls (each is a
model constant applied to arguments built from lists and integers) and export them as SML.

The pqtr-conformance crate of the pqtr repository builds a runner from the exported code and
runs it against the Rust implementation on the same inputs. Its `docs/CONFORMANCE.md` lists
every model definition that is bound this way and every one that is not.

Rules for a theory here:

- An entry point calls the model constant. It does not restate it. Where the model constant
  needs a code equation, the equation is proved here as a lemma about that constant.
- Where the model definition is a distribution, the entry point is the function of explicit
  random inputs, and a lemma here states that the distribution is that function applied to
  uniform inputs.
- A difference between the model and the code is reported and listed. The export is not
  adjusted to hide it.

Build one session with both directories registered:

    isabelle build -d . -d export -e Conformance_Threshold

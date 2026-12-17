# What Can a Dark Market Leave Undecided?

Private policies, deferred allocation, and the cost of observation

Ember Arlynx · Dregg Winter Workshop · Preprint 0.1.0 · 16 December 2026

## How to read this archive

The twelve-page preprint states the models, results and limitations. The
six-page research trail in `research-trail.pdf` and its source
[trajectory.md](trajectory.md) explain how counterexamples changed the
next question. Read entries 8, 16 and 17 together for the distinction
between assigning value to a preview and establishing whether one is possible.

[The reproduction guide](artifacts/README.md) includes quick finite controls,
Lean checks and a separate allocation traffic replay. [The protocol guide](artifacts/protocol/README.md)
covers the optional Rust checkout and patch. The authors have not established
the security of a complete dark clearinghouse. All inputs are synthetic except
for historical model-derived aggregate measurements identified in the trail.

## Rebuild the documents

The ZIP contains editable UTF-8 text, Python sources, the included fonts,
their licenses and a curated evidence tree. With Python 3.12 and ReportLab
4.4.10 installed, run from the extracted directory

```sh
python3 -B build.py preprint.pdf
python3 -B trail.py trail-rebuilt.pdf
```

The programs take their layout, content and data from this directory. They do
not need a network connection. The output includes figures,
internal reference links, PDF outlines and external bibliographic links.
Source references in the research trail point to files at specific workshop
revisions. Some material is provided only as an archival measurement, and some
references require repository access. No personal correspondence, raw prompts,
wallet material, trained model weights or full compilation caches are included.

In a workshop checkout the files in `evidence/` are read from the repository
root instead. The build uses Matplotlib's bundled STIX and DejaVu TrueType
files when `fonts/` is absent. Set PAPER_FONTS to that font directory if
the packages live in different Python environments. `package.py` runs from
the workshop tree and assembles a local deposit folder without contacting
Zenodo. The document build does not require the packaging script.

## Evidence guide

| Sections | Material |
|---|---|
| 2–3 | JointObservation, SlotPrivacy, private-dispatch.py |
| 4–5 | DarkLadder, dark-ladder.py, claim_laws.py, tree_law.py, claim_floor.py |
| 6–7 | OpenMarket, DecisionInterface, PrefixNet, CommonPlan |
| 8 | BranchRights, Activity.Core, branch_rights.py |
| 9 | artifacts/measurements.csv, turnover.json, open-measurements.json and eager_control.py |
| 10 | artifacts/protocol, PermissionCircuit and the separate classifier test at revision 4124cd8a1 |
| 11 | ChoiceResource, SwitchChoice and the archived score-refinement measurements at revision 4124cd8a1 |

For a list of the exact Lean results queried see artifacts/expected.txt.
The data and code inventory is relative to the repository root at
`b909e5bd01978c26f4c300bc5656a4e1543deb4e` except where an additional
version or patch is given. The root directory of the archive contains a
SHA-256 file list. Its entries do not include the list itself.

## Attribution

The text is a preprint. Its disclosure is on page 12. Existing code keeps
its original notices. The Cargo workspace declares AGPL-3.0-or-later for
the Rust packages included here by patch. Relevant license texts and the
font redistribution notices accompany the extracted archive. This archive
adds no license grant to third party materials.

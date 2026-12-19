# The workshop atlas

**Updated:** 2026-12-19. [`map.html`](./map.html) is one self-contained HTML file: no network
resources, opens from `file://`, dark and light themes, a search box over everything on the page
(`/` to focus), tabs on the keys `1` to `7` and the arrow keys.

The atlas of 2026-12-11 to 14 is archived unchanged, apart from its relative links, at
[`survey/atlas-2026-12-14.html`](./survey/atlas-2026-12-14.html), beside the point-in-time surveys
in [`survey/`](./survey/). It describes the workshop as it was that week.

## Tabs

1. **Overview.** The stack from top to bottom: machines whose meaning is an input, lifters,
   statements as circuits, the binary-field prover, receivers, recursion, what is settled on chains.
   Applications and research lines beside it, and the target set this week in ember's words.
2. **What is in the tree.** The areas by directory, after the table in `AGENTS.md`, with Lean files
   and lines counted on 2026-12-19; the relatives and forks outside the repository.
3. **Runs, proved, assumed.** One state per entry, layer by layer (`runs`, `compiled-lean`,
   `modelled`, `rust-only`, `lean-only`, `design`, `parked`), and the named assumptions that
   end-to-end statements still carry.
4. **Numbers.** Measurements with box, date, scope (end to end or one phase) and whose report.
5. **Work.** The closing and parked lists of the two ledgers, and the draft completion statements S1 to S9.
6. **Design.** The object the proof system is being rebuilt around, each claim marked as in the
   repository, probed in a scratch Lean file, derived on paper, or an open decision.
7. **Lineage.** breadstuffs, minidregg, obend, trjitt and this workshop.

## Provenance

Every entry is either `checked at source` (the Lean statement, the commit or the file was opened)
or `as reported by` a named seat, with the date and the path of the report. Report files under
`~/.dww-xbus` are outside the repository and are named, not linked.

## Updating

The content is data: the arrays between `/* DATA BEGIN */` and `/* DATA END */` in the page's
first script. Edit the data, not the markup. Repository paths go in `paths: [...]`, commits in
`commits: [...]`; forks, relatives and report files go in the block between `/* EXTERNAL BEGIN */`
and `/* EXTERNAL END */`. Then run `scripts/check_map.sh`: it fails if a path is not tracked, if a
hash is not a commit, or if an id used by `src:` or `ext:` is not defined in the external block.

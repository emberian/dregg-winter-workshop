// DreggOS Reference Manual — Typography & Structured Specification Primitives
// Modeled on the seL4 Reference Manual, Project Oberon, and Isabelle/HOL manuals:
// single-column technical manual layout, plain lucid prose, structured reference cards.

#let manual-version = "Revised edition · December 2026"

#let in-appendix = state("in-appendix", false)

#let appendices(body) = {
  in-appendix.update(true)
  counter(heading).update(0)
  set heading(numbering: "A.1")
  body
}

#let apply-manual-style(doc) = {
  set page(
    paper: "us-letter",
    margin: (x: 1.0in, top: 0.95in, bottom: 0.95in),
    numbering: "1",
    header: context {
      let pg = here().page()
      let is-opener = query(selector(heading.where(level: 1))).any(h => h.location().page() == pg)
      if counter(page).get().first() > 1 and not is-opener {
        let hs = query(selector(heading.where(level: 1)).before(here()))
        let ch-title = if hs.len() > 0 { hs.last().body } else { [] }
        set text(size: 8.4pt, fill: luma(95))
        set par(justify: false)
        grid(
          columns: (auto, 1fr),
          column-gutter: 18pt,
          align: (left + bottom, right + bottom),
          [_DreggOS · Architecture and Protocols_],
          emph(ch-title),
        )
        v(-4pt)
        line(length: 100%, stroke: 0.4pt + luma(190))
      }
    },
  )

  set text(font: "New Computer Modern", size: 10.3pt, fill: luma(18))
  set par(justify: true, leading: 0.58em, spacing: 0.95em)
  set heading(numbering: "1.1")
  set figure(gap: 8pt)
  set text(lang: "en")

  show heading: set text(hyphenate: false)
  show heading: set par(justify: false)

  show heading.where(level: 1): it => {
    pagebreak(weak: true)
    v(6pt)
    if it.numbering != none {
      let nums = counter(heading).at(it.location())
      let is-app = in-appendix.at(it.location())
      text(size: 10pt, weight: "bold", tracking: 0.08em, fill: rgb("#1f4e78"))[
        #if is-app [APPENDIX #numbering("A", nums.first())] else [CHAPTER #nums.first()]
      ]
      v(2pt)
    }
    text(size: 18pt, weight: "bold", fill: luma(15))[#it.body]
    v(4pt)
    line(length: 100%, stroke: 1.1pt + rgb("#1f4e78"))
    v(10pt)
  }

  show heading.where(level: 2): it => {
    block(above: 1.45em, below: 0.6em)[
      #text(size: 13pt, weight: "bold", fill: rgb("#163857"))[#it]
    ]
  }

  show heading.where(level: 3): it => {
    block(above: 1.15em, below: 0.45em)[
      #text(size: 10.8pt, weight: "bold", fill: luma(30))[#it]
    ]
  }

  show raw.where(block: false): it => {
    let s = it.text
      .replace("_", "_\u{200b}")
      .replace("/", "/\u{200b}")
      .replace("::", "::\u{200b}")
    box(
      fill: luma(244),
      inset: (x: 2.5pt, y: 0pt),
      outset: (y: 1.5pt),
      radius: 1.8pt,
      text(font: "DejaVu Sans Mono", size: 8.3pt, hyphenate: false, s),
    )
  }

  show raw.where(block: true): it => {
    block(
      width: 100%,
      fill: luma(248),
      stroke: 0.5pt + luma(205),
      radius: 3pt,
      inset: (x: 9pt, y: 7pt),
      breakable: true,
      {
        set par(justify: false, leading: 0.52em)
        text(font: "DejaVu Sans Mono", size: 8.2pt, it)
      },
    )
  }

  doc
}

// Clean manual table
#let manual-table(cols, ..cells) = {
  set par(justify: false, leading: 0.44em)
  text(size: 8.7pt, table(
    columns: cols,
    inset: (x: 5.5pt, y: 4.8pt),
    stroke: (x, y) => if y == 0 {
      (top: 0.9pt + luma(60), bottom: 0.6pt + luma(100))
    } else {
      (bottom: 0.35pt + luma(215))
    },
    fill: (x, y) => if y == 0 { rgb("#f1f5f9") } else { none },
    table.header(..cells.pos().slice(0, cols.len())),
    ..cells.pos().slice(cols.len()),
  ))
}

// seL4-Manual style API / Protocol Reference Card
#let spec-card(
  name,
  tag: none,
  purpose: [],
  inputs: none,
  outputs: none,
  law: none,
  refusals: none,
  proof: none,
) = block(
  width: 100%,
  stroke: 0.6pt + rgb("#2b547e"),
  radius: 3pt,
  clip: true,
  above: 1.0em,
  below: 1.0em,
  breakable: true,
)[
  #block(
    width: 100%,
    fill: rgb("#eaf0f6"),
    inset: (x: 9pt, y: 5.5pt),
    below: 0pt,
  )[
    #grid(
      columns: (1fr, auto),
      column-gutter: 10pt,
      align: (left + horizon, right + horizon),
      text(size: 9.8pt, weight: "bold", fill: rgb("#163857"))[#name],
      if tag != none {
        text(font: "DejaVu Sans Mono", size: 8pt, fill: rgb("#2b547e"))[#tag]
      },
    )
  ]
  #block(width: 100%, fill: white, inset: (x: 9pt, y: 6.5pt))[
    #set text(size: 9.2pt)
    #set par(justify: false, leading: 0.48em, spacing: 0.55em)
    #let rows = ()
    #rows.push(([*Purpose*], purpose))
    #if inputs != none { rows.push(([*Inputs / Ports*], inputs)) }
    #if outputs != none { rows.push(([*Effects / Outputs*], outputs)) }
    #if law != none { rows.push(([*Invariant / Law*], law)) }
    #if refusals != none { rows.push(([*Refusals / Traps*], refusals)) }
    #if proof != none { rows.push(([*Mechanization*], text(size: 8.4pt, fill: luma(65))[#proof])) }
    #table(
      columns: (98pt, 1fr),
      stroke: none,
      inset: (x: 3pt, y: 2.8pt),
      ..rows.flatten(),
    )
  ]
]

// Design Rationale box (plain conceptual explanation)
#let rationale(title, body) = block(
  width: 100%,
  stroke: (left: 2.2pt + rgb("#1f4e78")),
  fill: rgb("#f5f8fc"),
  inset: (x: 9pt, y: 6.5pt),
  above: 0.9em,
  below: 0.9em,
  breakable: true,
)[
  #set text(size: 9.5pt)
  *Design Rationale — #title.* #body
]

// Formal Invariant / Theorem box
#let invariant-box(title, body, src: none) = block(
  width: 100%,
  stroke: (left: 2.2pt + rgb("#2f6b3c")),
  fill: rgb("#f5faf6"),
  inset: (x: 9pt, y: 6.5pt),
  above: 0.9em,
  below: 0.9em,
  breakable: true,
)[
  #set text(size: 9.5pt)
  *Invariant — #title.* #body
  #if src != none {
    v(-2pt)
    align(right, text(font: "DejaVu Sans Mono", size: 7.6pt, fill: luma(80))[#src])
  }
]

// Counterexample / Refuted Failure Mode box
#let counterexample-box(title, body, src: none) = block(
  width: 100%,
  stroke: (left: 2.2pt + rgb("#8a2424")),
  fill: rgb("#fcf6f6"),
  inset: (x: 9pt, y: 6.5pt),
  above: 0.9em,
  below: 0.9em,
  breakable: true,
)[
  #set text(size: 9.5pt)
  *Counterexample — #title.* #body
  #if src != none {
    v(-2pt)
    align(right, text(font: "DejaVu Sans Mono", size: 7.6pt, fill: luma(80))[#src])
  }
]

// Concrete Worked Example box
#let example-box(title, body) = block(
  width: 100%,
  stroke: (left: 2.2pt + rgb("#7a4b1e")),
  fill: rgb("#fdf9f3"),
  inset: (x: 9pt, y: 6.5pt),
  above: 0.95em,
  below: 0.95em,
  breakable: true,
)[
  #set text(size: 9.4pt)
  *Worked Example — #title.* #body
]

// Algorithm / Pseudocode block
#let pseudocode(title, body) = block(
  width: 100%,
  stroke: 0.5pt + luma(180),
  radius: 3pt,
  clip: true,
  above: 0.95em,
  below: 0.95em,
  breakable: true,
)[
  #block(
    width: 100%,
    fill: luma(238),
    inset: (x: 9pt, y: 4.5pt),
    below: 0pt,
    text(size: 9.0pt, weight: "bold", fill: luma(30))[Algorithm: #title],
  )
  #block(
    width: 100%,
    fill: luma(251),
    inset: (x: 10pt, y: 7pt),
    {
      set text(font: "DejaVu Sans Mono", size: 8.2pt)
      set par(justify: false, leading: 0.52em)
      body
    },
  )
]

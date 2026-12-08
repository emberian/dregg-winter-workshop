// Shared style for the dregg-winter-workshop atlas.
#import "@preview/fletcher:0.5.8" as fletcher: diagram, node, edge

#let W = 1600pt
#let H = 1000pt

// Palette: mid-saturation hues that hold contrast on white and survive a dark-mode screenshot frame.
#let ink = rgb("#1d2330")
#let muted = rgb("#5b6475")
#let faint = rgb("#e7e9ee")
#let paper = rgb("#fbfbf9")

#let c-dreg = rgb("#2f6bb0")   // dreggference
#let c-hf = rgb("#17867f")     // hfhss
#let c-dsig = rgb("#6a4fb0")   // dsig-v2
#let c-pz = rgb("#a8457a")     // panzk
#let c-qs = rgb("#b07418")     // qsag
#let c-id = rgb("#5f7a1f")     // identity
#let c-kg = rgb("#4a5a70")     // keygate
#let c-net = rgb("#c0562b")    // onion, dragons-breath
#let c-misc = rgb("#6f6f6f")   // tee-verify, lean, veil, aikwua
#let c-chain = rgb("#1d2330")  // on-chain program
#let c-bad = rgb("#c62828")    // findings, slashes
#let c-ok = rgb("#2e7d32")
#let c-warn = rgb("#c77700")
#let c-vat = rgb("#3a4c8c")    // the ideal vat world and its contract

#let tint(c, a: 88%) = c.lighten(a)

#let setup(body) = {
  set page(width: W, height: H, margin: (x: 44pt, top: 40pt, bottom: 34pt), fill: paper)
  set text(font: "Helvetica Neue", size: 15pt, fill: ink)
  show raw: set text(font: "Menlo", size: 1.12em)
  set sub(typographic: false)
  set super(typographic: false)
  body
}

// Page header: number, title, one-line subtitle, and the part of the atlas the page belongs to.
#let header(n, title, sub, part: none) = {
  grid(columns: (auto, 1fr, auto), column-gutter: 14pt, align: (left + horizon, left + horizon, right + top),
    box(fill: ink, inset: (x: 10pt, y: 6pt), radius: 3pt, text(fill: white, weight: "bold", size: 20pt)[#n]),
    stack(spacing: 6pt, text(size: 28pt, weight: "bold")[#title], text(size: 15pt, fill: muted)[#sub]),
    if part != none { text(size: 11.5pt, weight: "bold", fill: muted, tracking: 0.6pt, upper(part)) })
  v(10pt)
}

#let footer(src) = place(bottom + left, dy: 18pt, text(size: 11pt, fill: muted)[source: #src])

// Legend: list of (swatch-content, label) pairs laid in a row.
#let swatch(c, dash: none, fill: auto) = box(width: 22pt, height: 13pt, radius: 2pt,
  fill: if fill == auto { tint(c) } else { fill }, stroke: (paint: c, thickness: 1.6pt, dash: dash), baseline: 2pt)
#let line-sw(c, dash: none, th: 2pt) = box(width: 30pt, height: 10pt, baseline: 0pt,
  place(horizon, line(length: 30pt, stroke: (paint: c, thickness: th, dash: dash))))
#let legend(..items) = box(stroke: 0.8pt + faint, radius: 4pt, inset: 8pt, fill: white,
  text(size: 12.5pt, stack(dir: ltr, spacing: 16pt, ..items.pos().map(it => stack(dir: ltr, spacing: 6pt, it.at(0), it.at(1))))))

// Node helpers for fletcher.
#let box-node(pos, body, c, name: none, w: auto, dash: none, fill: auto, th: 1.4pt, r: 4pt, inset: 8pt, ..rest) = node(pos, body,
  name: name, width: w, fill: if fill == auto { tint(c) } else { fill }, stroke: (paint: c, thickness: th, dash: dash),
  corner-radius: r, inset: inset, ..rest)

#let t(s, size: 12pt, c: muted) = text(size: size, fill: c, s)
#let lab(name, role, size: 14pt) = align(center, stack(spacing: 4pt, text(weight: "bold", size: size, name), text(size: size - 2.5pt, fill: muted, role)))

// A finding pin: red circled letter.
#let pin(l) = box(baseline: 3pt, circle(radius: 9pt, fill: c-bad, stroke: none, align(center + horizon, text(fill: white, weight: "bold", size: 12pt, l))))

// Small table style.
#let tbl(..args) = {
  set text(size: 13pt)
  table(stroke: (x, y) => if y == 0 { (bottom: 1.2pt + ink) } else { (bottom: 0.5pt + faint) },
    inset: (x: 7pt, y: 5pt), ..args)
}

// Status vocabulary, used on every page.
//   LIVE      proved in Lean, or exercised by tests that ran, or on the serving path
//   LANDED    in the tree and compile-checked; its test gate belongs to the batch integrator
//   IN FLIGHT a lane is open on it, or it is the stated target and not yet in the tree
#let badge(s, c) = box(fill: c, inset: (x: 5pt, y: 2.5pt), radius: 2.5pt, baseline: 2.5pt, text(fill: white, size: 10pt, weight: "bold", tracking: 0.3pt, s))
#let c-live = c-ok
#let c-landed = c-dreg
#let c-flight = c-warn
#let live = badge("LIVE", c-live)
#let landed = badge("LANDED", c-landed)
#let flight = badge("IN FLIGHT", c-flight)
#let assumed = badge("ASSUMED", c-dsig)
#let status-legend = box(stroke: 0.8pt + faint, radius: 4pt, inset: (x: 9pt, y: 6pt), fill: white,
  text(size: 11.5pt, stack(dir: ltr, spacing: 14pt,
    [#live #h(4pt) proved, or tested and serving],
    [#landed #h(4pt) in the tree, test gate pending],
    [#flight #h(4pt) open lane or stated target])))
#let page-legend(..extra) = place(bottom + right, dy: -2pt, stack(dir: ltr, spacing: 8pt, ..extra.pos(), status-legend))

#let P(x, y) = (x * 1pt, -y * 1pt)

// A titled panel; the workhorse container of the grid-laid pages.
#let panel(title, c, body, sub: none, w: 100%, ht: auto, dash: none, fill: white, tag: none, ts: 17pt, inset: 11pt) = box(width: w, height: ht,
  stroke: (paint: c, thickness: 1.5pt, dash: dash), radius: 5pt, inset: inset, fill: fill,
  stack(spacing: 7pt,
    [#text(size: ts, weight: "bold", fill: c.darken(12%), title) #if tag != none [#h(5pt) #tag]],
    ..if sub != none { (pad(bottom: 5pt, text(size: 12.5pt, fill: muted, sub)),) } else { () },
    body))
// A quiet inner note.
#let note(body, c: faint, size: 12.5pt, fill: none) = box(width: 100%, stroke: 1pt + c, radius: 4pt, inset: 8pt, fill: fill, text(size: size, body))
// Key / value rows.
#let kv(kw: auto, size: 12.5pt, gap: 6pt, ..xs) = {
  set text(size: size)
  grid(columns: (kw, 1fr), column-gutter: 9pt, row-gutter: gap + 5pt, ..xs.pos())
}
#let key(s, c: ink) = text(weight: "bold", fill: c, s)
#let mono(s, size: 11.5pt, c: ink) = text(font: "Menlo", size: size, fill: c, s)
#let chip(s, c) = box(fill: tint(c, a: 86%), stroke: 0.8pt + c, radius: 3pt, inset: (x: 5pt, y: 3pt), baseline: 3pt, text(size: 11.5pt, fill: c.darken(25%), s))

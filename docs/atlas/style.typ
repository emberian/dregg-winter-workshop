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

#let tint(c, a: 88%) = c.lighten(a)

#let setup(body) = {
  set page(width: W, height: H, margin: (x: 44pt, top: 40pt, bottom: 34pt), fill: paper)
  set text(font: "Helvetica Neue", size: 15pt, fill: ink)
  show raw: set text(font: "Menlo", size: 1.12em)
  set sub(typographic: false)
  set super(typographic: false)
  body
}

// Page header: title, one-line subtitle, page number tag.
#let header(n, title, sub) = {
  grid(columns: (auto, 1fr), column-gutter: 14pt, align: (left + horizon, left + horizon),
    box(fill: ink, inset: (x: 10pt, y: 6pt), radius: 3pt, text(fill: white, weight: "bold", size: 20pt)[#n]),
    stack(spacing: 6pt, text(size: 28pt, weight: "bold")[#title], text(size: 15pt, fill: muted)[#sub]))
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

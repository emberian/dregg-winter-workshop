// DreggOS Reference Manual — Reusable CeTZ & Fletcher Vector Diagram Primitives
// Provides hardware/RFC-style bitfield rulers, multi-party protocol sequence ladders,
// capability/radix tree helpers, and cospan port box primitives.

#import "@preview/cetz:0.3.4"
#import "@preview/fletcher:0.5.8" as fletcher: diagram, node, edge

// Draw an RFC / seL4-Manual horizontal byte-or-bit packet layout ruler.
// `fields` is an array of `(width_units, label, sublabel, fill_color)` tuples.
// `unit_name` is `"B"` (bytes) or `"b"` (bits).
#let bitfield-ruler(fields, unit-name: "B", total-width-cm: 15.8) = {
  let total-units = fields.fold(0, (acc, f) => acc + f.at(0))
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let x = 0.0
    let u = 0
    let h = 1.15
    // Initial offset tick
    content((0, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[0])
    line((0, h), (0, h + 0.1), stroke: 0.45pt + luma(90))
    for f in fields {
      let w-u = f.at(0)
      let lbl = f.at(1)
      let sub = f.at(2)
      let col = f.at(3)
      let w = total-width-cm * (w-u / total-units)
      rect((x, 0), (x + w, h), fill: col, stroke: 0.6pt + luma(60))
      content(
        (x + w / 2, h * 0.63),
        box(width: (w - 0.12) * 1cm, align(center, text(size: 7.7pt, weight: "bold")[#lbl])),
      )
      content(
        (x + w / 2, h * 0.24),
        box(width: (w - 0.10) * 1cm, align(center, text(size: 6.9pt, fill: luma(65))[#sub (#w-u #unit-name)])),
      )
      x = x + w
      u = u + w-u
      line((x, h), (x, h + 0.1), stroke: 0.45pt + luma(90))
      content((x, h + 0.24), text(font: "DejaVu Sans Mono", size: 7.2pt, fill: luma(70))[#u])
    }
  })
}

// Draw a multi-party protocol message sequence ladder in CeTZ.
// `actors`: array of `(short_title, subtitle, fill_color)`
// `events`: array of either:
//   `("msg", from_idx, to_idx, label, sublabel)`
//   `("note", actor_idx, label)`
#let sequence-ladder(actors, events, col-spacing: 3.7, row-step: 0.92) = {
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let n = actors.len()
    let box-w = 2.9
    let top-y = 0.0
    let bot-y = -(events.len() + 0.7) * row-step

    for (i, a) in actors.enumerate() {
      let cx = i * col-spacing
      // Lifeline
      line((cx, top-y - 0.45), (cx, bot-y), stroke: (paint: luma(155), thickness: 0.6pt, dash: "dashed"))
      // Actor header box
      rect(
        (cx - box-w / 2, top-y - 0.45),
        (cx + box-w / 2, top-y + 0.48),
        radius: 0.12,
        fill: a.at(2),
        stroke: 0.7pt + luma(55),
      )
      content((cx, top-y + 0.16), text(size: 8.1pt, weight: "bold")[#a.at(0)])
      content((cx, top-y - 0.18), text(size: 7.0pt, fill: luma(65))[#a.at(1)])
    }

    for (k, ev) in events.enumerate() {
      let y = -(k + 1) * row-step - 0.15
      let kind = ev.at(0)
      if kind == "msg" {
        let i0 = ev.at(1)
        let i1 = ev.at(2)
        let lbl = ev.at(3)
        let sub = ev.at(4)
        let x0 = i0 * col-spacing
        let x1 = i1 * col-spacing
        let xm = (x0 + x1) / 2
        let dir = if x1 > x0 { 1 } else { -1 }
        line(
          (x0 + 0.08 * dir, y),
          (x1 - 0.08 * dir, y),
          stroke: 0.85pt + rgb("#1f4e78"),
          mark: (end: ">", fill: rgb("#1f4e78"), scale: 0.8),
        )
        content((xm, y + 0.22), box(fill: white, inset: 1.5pt, text(size: 7.6pt, weight: "bold")[#lbl]))
        if sub != none {
          content((xm, y - 0.20), box(fill: white, inset: 1pt, text(size: 6.9pt, fill: luma(70))[#sub]))
        }
      } else if kind == "note" {
        let idx = ev.at(1)
        let lbl = ev.at(2)
        let cx = idx * col-spacing
        rect(
          (cx - 1.55, y - 0.28),
          (cx + 1.55, y + 0.28),
          radius: 0.08,
          fill: rgb("#fef9e7"),
          stroke: 0.55pt + rgb("#9c7a1c"),
        )
        content((cx, y), box(width: 2.95cm, align(center, text(size: 7.1pt)[#lbl])))
      }
    }
  })
}

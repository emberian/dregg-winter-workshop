// Shared dark-editorial poster design system for dreggference (Typst 0.15.1)
// Zero external packages — pure native Typst vector primitives.

// ---------------------------------------------------------------------------
// Color Palette (Harmonized with dreggference web explorer + semantic roles)
// ---------------------------------------------------------------------------
#let c-bg       = rgb("#070B12")
#let c-bg-deep  = rgb("#05080F")
#let c-lane     = rgb("#0C121E")
#let c-card     = rgb("#111928")
#let c-card-hi  = rgb("#172236")
#let c-border   = rgb("#1F2D45")
#let c-border-h = rgb("#32476B")

#let c-ink      = rgb("#F1F5FB")
#let c-body     = rgb("#CBD5E1")
#let c-dim      = rgb("#94A3B8")
#let c-muted    = rgb("#64748B")

// Semantic role accents
#let c-amber    = rgb("#F59E0B")  // $DREGG / Tokenomics
#let c-amber-hi = rgb("#FCD34D")
#let c-amber-bg = rgb("#1F190E")

#let c-cyan     = rgb("#22D3EE")  // Off-Chain Cryptography
#let c-cyan-hi  = rgb("#67E8F9")
#let c-cyan-bg  = rgb("#0B1D26")

#let c-violet   = rgb("#A78BFA")  // On-Chain Solana SBF
#let c-violet-hi = rgb("#DDD6FE")
#let c-violet-bg = rgb("#17132B")

#let c-emerald    = rgb("#10B981") // Verified Invariants / Honest Guarantees
#let c-emerald-hi = rgb("#6EE7B7")
#let c-emerald-bg = rgb("#0A1F1A")

#let c-coral    = rgb("#F43F5E")  // Slashing / Rejection / Boundary Warning
#let c-coral-hi = rgb("#FDA4AF")
#let c-coral-bg = rgb("#241019")

#let font-sans = ("SF NS", "Helvetica Neue", "Arial")
#let font-mono = ("SF NS Mono", "Menlo", "DejaVu Sans Mono")

// ---------------------------------------------------------------------------
// Page Setup & Dark-Editorial Backdrop
// ---------------------------------------------------------------------------
#let poster-setup(title: "", body) = {
  set document(title: title, author: "dreggference")
  set page(
    width: 1600pt,
    height: 1000pt,
    margin: 0pt,
    fill: c-bg,
  )
  set text(
    font: font-sans,
    size: 11.5pt,
    fill: c-body,
    lang: "en",
  )
  show raw: set text(font: font-mono, size: 9.2pt, fill: c-ink)
  set par(leading: 0.56em, spacing: 0.55em)
  body
}

#let poster-backdrop(glow-left: c-cyan, glow-right: c-amber) = {
  // Subtle ambient corner glows
  place(top + left, dx: -180pt, dy: -180pt,
    circle(
      radius: 420pt,
      fill: gradient.radial(
        (glow-left.transparentize(86%), 0%),
        (c-bg.transparentize(100%), 100%),
      ),
    )
  )
  place(bottom + right, dx: 180pt, dy: 180pt,
    circle(
      radius: 460pt,
      fill: gradient.radial(
        (glow-right.transparentize(88%), 0%),
        (c-bg.transparentize(100%), 100%),
      ),
    )
  )
  // Subtle architectural blueprint grid lines
  for gx in range(1, 20) {
    place(top + left, dx: gx * 80pt, dy: 0pt,
      line(start: (0pt, 0pt), end: (0pt, 1000pt), stroke: 0.5pt + rgb("#121B2B"))
    )
  }
  for gy in range(1, 13) {
    place(top + left, dx: 0pt, dy: gy * 80pt,
      line(start: (0pt, 0pt), end: (1600pt, 0pt), stroke: 0.5pt + rgb("#121B2B"))
    )
  }
  // Outer framing hairline
  place(top + left, dx: 16pt, dy: 16pt,
    rect(
      width: 1568pt,
      height: 968pt,
      radius: 14pt,
      fill: none,
      stroke: 0.9pt + c-border,
    )
  )
}

// ---------------------------------------------------------------------------
// Typography & Micro-Components
// ---------------------------------------------------------------------------
#let mono(body, size: 10.5pt, fill: c-ink, weight: "medium") = {
  text(font: font-mono, size: size, fill: fill, weight: weight, body)
}

#let badge(label, accent: c-cyan, fill-bg: none, size: 9.5pt) = {
  let bg = if fill-bg != none { fill-bg } else { accent.transparentize(84%) }
  box(
    inset: (x: 8pt, y: 3.5pt),
    radius: 4pt,
    fill: bg,
    stroke: 0.9pt + accent.transparentize(40%),
    text(font: font-mono, size: size, weight: "bold", fill: accent.lighten(25%), label),
  )
}

#let role-pill(label, accent: c-cyan) = {
  box(
    inset: (x: 9pt, y: 4pt),
    radius: 99pt,
    fill: accent.transparentize(85%),
    stroke: 0.9pt + accent.transparentize(45%),
    text(font: font-mono, size: 9.5pt, weight: "bold", fill: accent.lighten(28%), label),
  )
}

#let bullet-item(accent: c-cyan, lead: none, body) = {
  grid(
    columns: (12pt, 1fr),
    column-gutter: 4pt,
    align: (left + top, left + top),
    pad(top: 4pt, circle(radius: 2.6pt, fill: accent)),
    {
      if lead != none {
        text(weight: "bold", fill: c-ink, lead)
        text(fill: c-body, " " + body)
      } else {
        body
      }
    }
  )
}

// ---------------------------------------------------------------------------
// Header Masthead & Footer Colophon
// ---------------------------------------------------------------------------
#let masthead(
  poster-num: "01 / 03",
  pills: (),
  title: "",
  subtitle: "",
  right-box: none,
  accent: c-amber,
) = {
  // Left title block
  place(top + left, dx: 40pt, dy: 30pt,
    box(width: if right-box != none { 1030pt } else { 1520pt }, {
      stack(
        dir: ltr,
        spacing: 8pt,
        badge("DREGGFERENCE · POSTER " + poster-num, accent: accent),
        ..pills,
      )
      v(8pt)
      text(size: 31pt, weight: "bold", fill: c-ink, tracking: -0.4pt, title)
      v(5pt)
      text(size: 13pt, fill: c-dim, subtitle)
    })
  )
  // Optional right summary box
  if right-box != none {
    place(top + left, dx: 1090pt, dy: 30pt, right-box)
  }
  // Divider hairline under masthead
  place(top + left, dx: 40pt, dy: 130pt,
    line(start: (0pt, 0pt), end: (1520pt, 0pt), stroke: 1pt + c-border-h)
  )
}

#let colophon(left-text, right-text) = {
  place(top + left, dx: 40pt, dy: 960pt,
    box(width: 1520pt,
      grid(
        columns: (1fr, auto),
        align: (left + horizon, right + horizon),
        text(font: font-mono, size: 9pt, fill: c-muted, left-text),
        text(font: font-mono, size: 9pt, fill: c-muted, right-text),
      )
    )
  )
}

// ---------------------------------------------------------------------------
// Card / Panel Primitives (Pixel-Exact Placement)
// ---------------------------------------------------------------------------
#let card(
  x: 0pt,
  y: 0pt,
  w: 300pt,
  h: 200pt,
  title: none,
  tag: none,
  accent: c-cyan,
  bg: c-card,
  top-bar: true,
  pad-x: 15pt,
  pad-y: 12pt,
  body,
) = {
  place(top + left, dx: x, dy: y,
    box(
      width: w,
      height: h,
      radius: 10pt,
      fill: bg,
      stroke: 1.1pt + accent.transparentize(55%),
      clip: true,
      {
        if top-bar {
          place(top + left,
            rect(width: w, height: 3.5pt, fill: accent)
          )
        }
        pad(
          left: pad-x,
          right: pad-x,
          top: if top-bar { pad-y + 3pt } else { pad-y },
          bottom: pad-y,
          {
            if title != none or tag != none {
              grid(
                columns: (1fr, auto),
                column-gutter: 8pt,
                align: (left + horizon, right + horizon),
                if title != none {
                  text(size: 13.5pt, weight: "bold", fill: c-ink, title)
                } else { [] },
                if tag != none {
                  badge(tag, accent: accent, size: 8.8pt)
                } else { [] },
              )
              v(6pt)
              line(start: (0pt, 0pt), end: (100%, 0pt), stroke: 0.7pt + c-border)
              v(7pt)
            }
            body
          }
        )
      }
    )
  )
}

#let lane-bg(x: 0pt, y: 0pt, w: 300pt, h: 200pt, label: none, accent: c-cyan) = {
  place(top + left, dx: x, dy: y,
    box(
      width: w,
      height: h,
      radius: 12pt,
      fill: c-lane,
      stroke: 1pt + accent.transparentize(72%),
      {
        if label != none {
          place(top + left, dx: 14pt, dy: 9pt,
            text(font: font-mono, size: 9.5pt, weight: "bold", fill: accent.lighten(20%), tracking: 0.6pt, label)
          )
        }
      }
    )
  )
}

// ---------------------------------------------------------------------------
// Crisp Vector Arrow Primitives (Zero External Packages)
// ---------------------------------------------------------------------------
#let arrow-head-right(x, y, color, sz: 7.5pt) = {
  place(top + left, dx: x, dy: y,
    polygon(
      fill: color,
      (0pt, 0pt),
      (-sz * 1.25, -sz * 0.62),
      (-sz * 1.25,  sz * 0.62),
    )
  )
}

#let arrow-head-left(x, y, color, sz: 7.5pt) = {
  place(top + left, dx: x, dy: y,
    polygon(
      fill: color,
      (0pt, 0pt),
      (sz * 1.25, -sz * 0.62),
      (sz * 1.25,  sz * 0.62),
    )
  )
}

#let arrow-head-down(x, y, color, sz: 7.5pt) = {
  place(top + left, dx: x, dy: y,
    polygon(
      fill: color,
      (0pt, 0pt),
      (-sz * 0.62, -sz * 1.25),
      ( sz * 0.62, -sz * 1.25),
    )
  )
}

#let arrow-head-up(x, y, color, sz: 7.5pt) = {
  place(top + left, dx: x, dy: y,
    polygon(
      fill: color,
      (0pt, 0pt),
      (-sz * 0.62, sz * 1.25),
      ( sz * 0.62, sz * 1.25),
    )
  )
}

#let arrow-h(x1, x2, y, color, width: 2.2pt, dash: none, sz: 7.5pt) = {
  let st = if dash != none { (paint: color, thickness: width, dash: dash) } else { width + color }
  if x2 >= x1 {
    place(top + left, dx: x1, dy: y,
      line(start: (0pt, 0pt), end: (x2 - x1 - sz * 0.9, 0pt), stroke: st)
    )
    arrow-head-right(x2, y, color, sz: sz)
  } else {
    place(top + left, dx: x2 + sz * 0.9, dy: y,
      line(start: (0pt, 0pt), end: (x1 - x2 - sz * 0.9, 0pt), stroke: st)
    )
    arrow-head-left(x2, y, color, sz: sz)
  }
}

#let arrow-v(x, y1, y2, color, width: 2.2pt, dash: none, sz: 7.5pt) = {
  let st = if dash != none { (paint: color, thickness: width, dash: dash) } else { width + color }
  if y2 >= y1 {
    place(top + left, dx: x, dy: y1,
      line(start: (0pt, 0pt), end: (0pt, y2 - y1 - sz * 0.9), stroke: st)
    )
    arrow-head-down(x, y2, color, sz: sz)
  } else {
    place(top + left, dx: x, dy: y2 + sz * 0.9,
      line(start: (0pt, 0pt), end: (0pt, y1 - y2 - sz * 0.9), stroke: st)
    )
    arrow-head-up(x, y2, color, sz: sz)
  }
}

// Orthogonal polyline arrow: pts is an array of (x, y) pairs (length >= 2)
#let arrow-ortho(pts, color, width: 2.1pt, dash: none, sz: 7.2pt) = {
  let st = if dash != none { (paint: color, thickness: width, dash: dash, cap: "round", join: "round") } else { (paint: color, thickness: width, cap: "round", join: "round") }
  let n = pts.len()
  for i in range(0, n - 1) {
    let p1 = pts.at(i)
    let p2 = pts.at(i + 1)
    let end-x = p2.at(0)
    let end-y = p2.at(1)
    // Shorten final segment slightly so line ends cleanly inside arrowhead
    if i == n - 2 {
      if end-x > p1.at(0) and end-y == p1.at(1) {
        end-x = end-x - sz * 0.85
      } else if end-x < p1.at(0) and end-y == p1.at(1) {
        end-x = end-x + sz * 0.85
      } else if end-y > p1.at(1) and end-x == p1.at(0) {
        end-y = end-y - sz * 0.85
      } else if end-y < p1.at(1) and end-x == p1.at(0) {
        end-y = end-y + sz * 0.85
      }
    }
    place(top + left, dx: p1.at(0), dy: p1.at(1),
      line(start: (0pt, 0pt), end: (end-x - p1.at(0), end-y - p1.at(1)), stroke: st)
    )
  }
  let pa = pts.at(n - 2)
  let pb = pts.at(n - 1)
  if pb.at(0) > pa.at(0) and pb.at(1) == pa.at(1) {
    arrow-head-right(pb.at(0), pb.at(1), color, sz: sz)
  } else if pb.at(0) < pa.at(0) and pb.at(1) == pa.at(1) {
    arrow-head-left(pb.at(0), pb.at(1), color, sz: sz)
  } else if pb.at(1) > pa.at(1) and pb.at(0) == pa.at(0) {
    arrow-head-down(pb.at(0), pb.at(1), color, sz: sz)
  } else if pb.at(1) < pa.at(1) and pb.at(0) == pa.at(0) {
    arrow-head-up(pb.at(0), pb.at(1), color, sz: sz)
  }
}

#let flow-label(x, y, label, accent: c-amber, w: auto) = {
  place(top + left, dx: x, dy: y,
    box(
      width: w,
      inset: (x: 7pt, y: 2.8pt),
      radius: 4pt,
      fill: c-bg,
      stroke: 0.9pt + accent.transparentize(35%),
      align(center, text(font: font-mono, size: 8.8pt, weight: "bold", fill: accent.lighten(25%), label)),
    )
  )
}

// ---------------------------------------------------------------------------
// Proportion Bar (Visual Token Split Bar)
// ---------------------------------------------------------------------------
#let split-bar(segments, height: 22pt, radius: 5pt) = {
  // segments: array of (weight-fr, label, color)
  box(
    width: 100%,
    height: height,
    radius: radius,
    clip: true,
    stroke: 0.8pt + c-border-h,
    grid(
      columns: segments.map(s => s.at(0)),
      ..segments.map(s =>
        box(
          width: 100%,
          height: height,
          fill: s.at(2).transparentize(20%),
          align(center + horizon,
            text(font: font-mono, size: 9.2pt, weight: "bold", fill: rgb("#06090F"), s.at(1))
          )
        )
      )
    )
  )
}

import { hexToBytes } from "../../encoding";

type Update = { bitmap: string; participants: number; memberCount: number; attestedSlot: number };

// The bytes come from the same signature field the verifier used to select
// its ordered keys. Never count distinct keys in place of voting positions.
function unpack(update: Update) {
  const bytes = hexToBytes(update.bitmap, 64);
  const bits = Array.from({ length: 512 }, (_, i) => (bytes[i >> 3]! & (1 << (i % 8))) !== 0);
  if (update.memberCount !== bits.length || update.participants !== bits.filter(Boolean).length)
    throw Error("Committee layout mismatch");
  return bits;
}

export function committeeMap(root: HTMLElement, updates: Update[]) {
  const panel = document.createElement("section");
  panel.className = "fn-roster";
  panel.innerHTML = `<div><strong>Signing positions</strong>
    <select aria-label="Committee"><option>First committee</option><option selected>Next committee</option></select></div>
    <svg viewBox="0 0 640 80" aria-hidden="true"></svg>
    <small></small>`;
  const select = panel.querySelector("select")!;
  const svg = panel.querySelector("svg")!;
  const caption = panel.querySelector("small")!;
  const masks = updates.map(unpack);
  if (masks.length === 1) select.replaceChildren(new Option("Signing committee", "0", true, true));
  function draw() {
    const active = masks[select.selectedIndex]!;
    const missing: number[] = [];
    const dots = document.createDocumentFragment();
    for (let i = 0; i < active.length; i++) {
      const x = (i % 64) * 10 + 5;
      const y = Math.floor(i / 64) * 10 + 5;
      const dot = document.createElementNS("http://www.w3.org/2000/svg", "circle");
      dot.setAttribute("cx", String(x));
      dot.setAttribute("cy", String(y));
      dot.setAttribute("r", active[i] ? "3" : "4");
      if (!active[i]) {
        dot.classList.add("fn-missing");
        missing.push(i);
      }
      const title = document.createElementNS(dot.namespaceURI, "title");
      title.textContent = "Position " + i + (active[i] ? " included" : " absent");
      dot.append(title);
      dots.append(dot);
    }
    svg.replaceChildren(dots);
    const slot = updates[select.selectedIndex]!.attestedSlot.toLocaleString("en-US");
    caption.textContent = "Attested slot " + slot + " · " + (missing.length === 0 ? "All 512 positions included." :
      missing.length === 1 ? "Position " + missing[0] + " absent from the aggregate." :
        missing.length + " positions absent from the aggregate.") + " Each row shows 64 positions, starting at zero.";
  }
  select.onchange = draw;
  draw();
  root.append(panel);
}

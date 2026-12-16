import { onCleanup } from "solid-js";

// A width change can swap a landscape circuit for a taller portrait one.
// Publishing the width in the observer itself schedules a second layout
// within that delivery cycle. Defer subsequent swaps to the next frame.
export function watchWidth(node: HTMLElement, update: (width: number) => void) {
  let last = node.clientWidth;
  update(last);
  let frame = 0;
  const observer = new ResizeObserver(() => {
    if (frame || node.clientWidth === last) return;
    frame = requestAnimationFrame(() => {
      frame = 0;
      const width = node.clientWidth;
      if (width && width !== last) {
        last = width;
        update(width);
      }
    });
  });
  observer.observe(node);
  onCleanup(() => {
    observer.disconnect();
    cancelAnimationFrame(frame);
  });
}

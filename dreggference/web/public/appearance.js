// Resolve a remembered override before the first paint. With System selected,
// let the browser handle live OS changes, including native controls.
(() => {
  const key = "dreggfi.appearance";
  const dark = matchMedia("(prefers-color-scheme: dark)");
  function read() {
    try { return localStorage.getItem(key); } catch { return null; }
  }
  function apply(mode) {
    const root = document.documentElement;
    if (mode === "dark" || mode === "light") root.dataset.theme = mode;
    else delete root.dataset.theme;
    const control = document.getElementById("appearance");
    if (control) control.value = root.dataset.theme ?? "system";
    const meta = document.querySelector('meta[name="theme-color"]');
    if (meta) meta.content = (root.dataset.theme ? mode === "dark" : dark.matches) ? "#14171b" : "#f6f6f2";
  }
  apply(read());
  addEventListener("DOMContentLoaded", () => {
    const control = document.getElementById("appearance");
    if (!control) return;
    apply(document.documentElement.dataset.theme);
    control.addEventListener("change", () => {
      apply(control.value);
      try {
        if (control.value === "system") localStorage.removeItem(key);
        else localStorage.setItem(key, control.value);
      } catch { /* The override remains local to this tab. */ }
    });
  });
  dark.addEventListener("change", () => apply(document.documentElement.dataset.theme));
  addEventListener("storage", event => { if (!event.key || event.key === key) apply(read()); });
})();

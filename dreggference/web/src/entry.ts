import walletStyle from "./styles.css?url";
import flowStyle from "./flows/style.css?url";

// Vite's inline development styles are incompatible with the wallet's CSP.
function stylesheet(href: string) {
  const link = document.createElement("link");
  link.rel = "stylesheet";
  link.href = href;
  document.head.append(link);
}

// Loading a public example must not initialize the wallet, poll the daemon
// or ask for a credential. Existing endpoint and lab links open the wallet.
function wantsWallet() {
  const query = new URLSearchParams(location.search);
  return (
    query.has("api") || query.has("task") || query.get("lab") === "1" || /^#lab(?:\/|$)/.test(location.hash)
  );
}

if (wantsWallet()) {
  stylesheet(walletStyle);
  const markup = await import("./wallet.html?raw");
  document.title = "DreggFi · Devnet wallet";
  document.body.insertAdjacentHTML("afterbegin", markup.default);
  const tasks: Record<string, [string, string]> = {
    recover: [
      "Recover a payment",
      "Unlock the same wallet to check a saved send or review an unresolved swap. This does not submit a transaction.",
    ],
    swap: [
      "Exchange shielded notes",
      "Unlock your wallet, choose two assets and set a minimum return. Review the relay result before retrying.",
    ],
    send: [
      "Send a private payment",
      "Unlock your wallet to choose notes, enter a recipient and review the relay fee.",
    ],
    ai: [
      "Check inference activity",
      "The network panel shows model availability and the latest public report. Unlock for detailed status, or try a payment in the workbench.",
    ],
  };
  const task = new URLSearchParams(location.search).get("task") ?? "";
  if (Object.hasOwn(tasks, task)) {
    const [heading, description] = tasks[task]!;
    document.getElementById("hero-title")!.textContent = heading;
    document.querySelector(".hero-description")!.textContent = description;
  }
  await import("./main");
} else {
  // Use the exact same shell in /flows/, at the site root and in the
  // offline build. Only page elements from the bundled template are used.
  stylesheet(flowStyle);
  const markup = await import("../flows/index.html?raw");
  const page = new DOMParser().parseFromString(markup.default, "text/html");
  page.querySelectorAll("script").forEach((s) => s.remove());
  document.body.replaceChildren(...page.body.childNodes);
  window.addEventListener("hashchange", () => {
    if (wantsWallet()) location.reload();
  });
  await import("./flows/app");
}
export {};

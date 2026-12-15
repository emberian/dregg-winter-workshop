// A lair reset affects multiple cards. Group by daemon route, not by result panel.
export class LabActions {
  private readonly groups = new Map<string, HTMLButtonElement[]>();

  bind(path: string, button: HTMLButtonElement, run: () => Promise<void>) {
    const group = this.groups.get(path) ?? [];
    this.groups.set(path, group);
    group.push(button);
    button.addEventListener("click", async () => {
      if (button.disabled) return;
      for (const peer of group) peer.disabled = true;
      button.classList.add("is-busy");
      try {
        await run();
      } finally {
        button.classList.remove("is-busy");
        for (const peer of group) peer.disabled = false;
      }
    });
  }
}

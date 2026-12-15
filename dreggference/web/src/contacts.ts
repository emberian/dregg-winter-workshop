// Session-only aliases chosen by this wallet. A valid Pool5 descriptor
// establishes internal consistency. Its human owner still needs confirmation.
import { base64ToBytes, hexToBytes } from "./encoding";
import { descriptorFromBytes, type WalletDescriptor } from "./vault";

export function normalizeContactName(label: string): string {
  const name = label.trim();
  if (!/^[A-Za-z0-9][A-Za-z0-9 ._-]{0,47}$/.test(name)) {
    throw new Error("Use a local name of 1–48 letters a–z, numbers, spaces, dots, underscores or hyphens. Start with a letter or number.");
  }
  return name.toLowerCase();
}

function decodeAddress(value: string): WalletDescriptor {
  const trimmed = value.trim();
  const encoded = trimmed.startsWith("dreggfi5:") ? trimmed.slice(9) : trimmed;
  if (encoded.startsWith("0x") || /^[0-9a-fA-F]{3456}$/.test(encoded)) return descriptorFromBytes(hexToBytes(encoded));
  return descriptorFromBytes(base64ToBytes(encoded));
}

function sameDescriptor(left: WalletDescriptor, right: WalletDescriptor): boolean {
  return left.raw.length === right.raw.length && left.raw.every((byte, i) => byte === right.raw[i]);
}

export class SessionContacts {
  private readonly pinned = new Map<string, WalletDescriptor>();

  clear(): void { this.pinned.clear(); }
  forget(name: string): void { this.pinned.delete(name); }
  names(): string[] { return [...this.pinned.keys()].sort(); }

  // The caller validates with the Wasm vault and obtains consent before pinning.
  pin(label: string, validated: WalletDescriptor): string {
    const name = normalizeContactName(label);
    const previous = this.pinned.get(name);
    if (previous) {
      if (sameDescriptor(previous, validated)) return name;
      throw new Error("This name already has a different descriptor. Review the existing contact before removing it.");
    }
    this.pinned.set(name, descriptorFromBytes(validated.raw));
    return name;
  }

  lookup(name: string): WalletDescriptor {
    const pin = this.pinned.get(name);
    if (!pin) throw new Error("This contact is no longer pinned.");
    return descriptorFromBytes(pin.raw);
  }

  /** Compare all 1,728 bytes, including the discovery key and policy.
   * An edited pinned destination must never fall back to manual entry. */
  recipient(name: string, address: string): WalletDescriptor {
    if (!name) return decodeAddress(address);
    const pinned = this.lookup(name);
    try {
      if (sameDescriptor(pinned, decodeAddress(address))) return pinned;
    } catch { /* Report the same mismatch for incomplete or malformed pastes. */ }
    throw new Error("Descriptor differs from the pinned contact. Restore the pin or switch to manual entry.");
  }

  selected(name: string, address: string) {
    if (!name) return undefined;
    try { return { name, descriptor: this.recipient(name, address) }; }
    catch { return undefined; }
  }
}

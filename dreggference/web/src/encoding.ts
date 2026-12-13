const HEX = /^[0-9a-fA-F]*$/;
const BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

export function bytesToHex(bytes: Uint8Array): string {
  return Array.from(bytes, (byte) => byte.toString(16).padStart(2, "0")).join("");
}

export function hexToBytes(value: string, expectedLength?: number): Uint8Array {
  const hex = value.startsWith("0x") ? value.slice(2) : value;
  if (!HEX.test(hex) || hex.length % 2 !== 0) throw new Error("Expected an even-length hexadecimal value.");
  if (expectedLength !== undefined && hex.length !== expectedLength * 2) {
    throw new Error(`Expected ${expectedLength} bytes, received ${hex.length / 2}.`);
  }
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i += 1) out[i] = Number.parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return out;
}

export function bytesToBase64(bytes: Uint8Array): string {
  let binary = "";
  for (let offset = 0; offset < bytes.length; offset += 0x8000) {
    binary += String.fromCharCode(...bytes.subarray(offset, offset + 0x8000));
  }
  return btoa(binary);
}

export function base64ToBytes(value: string): Uint8Array {
  const normalized = value.replace(/-/g, "+").replace(/_/g, "/");
  const padded = normalized + "=".repeat((4 - normalized.length % 4) % 4);
  const binary = atob(padded);
  return Uint8Array.from(binary, (char) => char.charCodeAt(0));
}

export function bytesToBase64Url(bytes: Uint8Array): string {
  return bytesToBase64(bytes).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/g, "");
}

export function base58ToBytes(value: string): Uint8Array {
  if (!value || Array.from(value).some((char) => !BASE58.includes(char))) throw new Error("Invalid base58 value.");
  let decoded = 0n;
  for (const char of value) decoded = decoded * 58n + BigInt(BASE58.indexOf(char));
  let hex = decoded.toString(16);
  if (hex.length % 2) hex = `0${hex}`;
  const body = decoded === 0n ? new Uint8Array() : hexToBytes(hex);
  const zeroes = value.match(/^1+/)?.[0].length ?? 0;
  return concatBytes(new Uint8Array(zeroes), body);
}

export function addressToBytes32(value: string, label = "Address"): Uint8Array {
  try {
    return hexToBytes(value, 32);
  } catch {
    const decoded = base58ToBytes(value);
    if (decoded.length !== 32) throw new Error(`${label} must encode exactly 32 bytes.`);
    return decoded;
  }
}

export function parseBytes32(value: string, label: string): Uint8Array {
  const bytes = hexToBytes(value, 32);
  if (label && bytes.every((byte) => byte === 0)) throw new Error(`${label} must not be all zero.`);
  return bytes;
}

export function concatBytes(...parts: Uint8Array[]): Uint8Array {
  const out = new Uint8Array(parts.reduce((total, part) => total + part.length, 0));
  let offset = 0;
  for (const part of parts) {
    out.set(part, offset);
    offset += part.length;
  }
  return out;
}

export function u32le(value: number): Uint8Array {
  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) throw new Error("Value does not fit in u32.");
  const out = new Uint8Array(4);
  new DataView(out.buffer).setUint32(0, value, true);
  return out;
}

export function u64le(value: bigint | number): Uint8Array {
  const integer = BigInt(value);
  if (integer < 0n || integer > 0xffffffffffffffffn) throw new Error("Value does not fit in u64.");
  const out = new Uint8Array(8);
  new DataView(out.buffer).setBigUint64(0, integer, true);
  return out;
}

export function readU64le(bytes: Uint8Array): bigint {
  if (bytes.length !== 8) throw new Error("Expected an 8-byte little-endian integer.");
  return new DataView(bytes.buffer, bytes.byteOffset, 8).getBigUint64(0, true);
}

export function packFields(fields: readonly Uint8Array[]): Uint8Array {
  return concatBytes(...fields.flatMap((field) => [u32le(field.length), field]));
}

export function unpackFields(bytes: Uint8Array): Uint8Array[] {
  const fields: Uint8Array[] = [];
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let offset = 0;
  while (offset < bytes.length) {
    if (offset + 4 > bytes.length) throw new Error("Malformed WASM response field length.");
    const length = view.getUint32(offset, true);
    offset += 4;
    if (offset + length > bytes.length) throw new Error("Truncated WASM response field.");
    fields.push(bytes.slice(offset, offset + length));
    offset += length;
  }
  return fields;
}

export function randomBytes(length: number): Uint8Array {
  const out = new Uint8Array(length);
  crypto.getRandomValues(out);
  return out;
}

export function parseDecimal(value: string, decimals: number, label = "Amount", allowZero = false): bigint {
  const match = value.trim().match(/^(\d+)(?:\.(\d+))?$/);
  if (!match) throw new Error(`${label} must be a non-negative decimal number.`);
  const fraction = (match[2] ?? "").padEnd(decimals, "0");
  if ((match[2]?.length ?? 0) > decimals) throw new Error(`${label} supports at most ${decimals} decimal places.`);
  const units = BigInt(match[1] ?? "0") * 10n ** BigInt(decimals) + BigInt(fraction || "0");
  if (!allowZero && units === 0n) throw new Error(`${label} must be greater than zero.`);
  if (units > 0xffffffffffffffffn) throw new Error(`${label} exceeds the u64 range.`);
  return units;
}

export function formatUnits(value: bigint, decimals: number): string {
  const base = 10n ** BigInt(decimals);
  const whole = value / base;
  const fraction = (value % base).toString().padStart(decimals, "0").replace(/0+$/, "");
  return fraction ? `${whole.toString()}.${fraction}` : whole.toString();
}

export function textBytes(value: string): Uint8Array {
  return new TextEncoder().encode(value);
}

export function utf8(bytes: Uint8Array): string {
  return new TextDecoder().decode(bytes);
}

export function asArrayBuffer(bytes: Uint8Array): ArrayBuffer {
  return bytes.slice().buffer as ArrayBuffer;
}

// SPDX-License-Identifier: AGPL-3.0-or-later
// What the page keeps of a wallet, record by record. The wallet in the page has its keys in a worker, which seals and opens these records and no other. So a record that the
// page keeps has to stand here: a name that does not is a type error where the page uses it, and not a wallet that refuses its own page.
// Saved contacts are not among them. They have a witness against an older copy, which the naming worker checks.
export const PAGE_RECORDS = [
  "activity", "link", "names", "name-registrations", "note-box-receipts-v1", "way-out",
  "payword",                             // tabs that this wallet pays
  "ports", "port-keys", "frozen-ports",  // wallets of three devices, the device keys that they used up, and their withdrawals from a frozen vault
] as const;
export type PageRecord = typeof PAGE_RECORDS[number];
export const isPageRecord = (name: string): name is PageRecord => (PAGE_RECORDS as readonly string[]).includes(name);
/** A store of these records. Its functions are properties, so that the compiler lets nobody have it who would ask it for any other name. */
export type PageStore = { get: (name: PageRecord) => Promise<unknown>; set: (name: PageRecord, value: unknown) => Promise<void> };

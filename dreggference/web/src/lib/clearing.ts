// SPDX-License-Identifier: AGPL-3.0-or-later
import type { VenueStatus } from "../../wallet-ext/src/node";

// The last clear is a separate record. The venue's mode cannot attest to it.
export type RootBook = {
  venue: string;
  lastClear: (VenueStatus & { indicative?: boolean; seq: string; orders: number }) | null;
};

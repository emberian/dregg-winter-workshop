// Synthetic single-bank response inputs for the browser payment and funding checks.
import { base58ToBytes, bytesToBase64, hexToBytes, textBytes, u32le, u64le } from "../encoding";
import { genesisHash, programId, verifierId } from "../pool5-deployment";

export function fundingFixture() {
  const pool = new Uint8Array(10_128), vault = new Uint8Array(104), vk = new Uint8Array(84);
  const id = hexToBytes("5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a");
  const digest = hexToBytes("aec13b76f22bd2def69b255296540486b7cba8486d6e2242dd02ed4e7a04a3c6");
  pool.set(textBytes("DRGPOOL5"));
  pool.set(id, 8);
  pool.set(base58ToBytes(genesisHash()), 40);
  pool.set(base58ToBytes(verifierId()), 72);
  pool.set([1], 104);
  pool.set([2], 136);
  pool.set(digest, 168);
  pool.set([3], 200);
  pool.set([12, 254, 1, 0, 15], 232);
  vault.set(textBytes("DRGPVLT5"));
  vault.set(id, 8);
  vault.set(u64le(4), 72);
  vault.set(u64le(4), 80);
  vault[97] = 255;
  vk.set(textBytes("WPRGVK01"));
  vk.set(digest, 40);
  vk[72] = 1;
  vk.set(u32le(2_810_064), 76);
  vk.set(u32le(2_810_064), 80);
  const account = (data: Uint8Array, owner = programId(), space = data.length) =>
    ({ owner, space, executable: false, data: [bytesToBase64(data), "base64"], lamports: 597_404 });
  return { pool, vault, vk, account };
}

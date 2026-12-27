// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public programs use the ordinary register/create and across transactions.
//! No host code, file name, run order or secret key is accepted by the node.
//! The registrant selects the verifier descriptor independently of MOSVK.
//! An HTTP signature authenticates a request, never a debit: each leg must
//! still satisfy its own key inside the step or closing book.

use dsig_slab::{LoadedSlabCircuit, mosaic_vk::MosaicVkArtifact};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use panzk_zkvm::solana_squared::{
    NATIVE, evidence::VkDesc, evm_vk_account::Terms,
    step::{Root, Moves, LIMIT, claims::vk_of, closing::ProvenKey, home_of, span::recursive::mosaic::commitment},
};
use serde::{Deserialize, Serialize};
use crate::book::{address_of, unhex};
use crate::config::decode_hex_exact;
use crate::wire::{AcrossLeg, AcrossProof, MempoolAction};

pub(crate) fn root(field: &str, hex: &str) -> Result<Root, String> {
    Ok(dsig_solana_wire::claim_run::dg(&decode_hex_exact::<32>(field, hex)?))
}

pub(crate) fn show(r: &Root) -> String {
    hex::encode(address_of(r))
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Signed {
    pub vault_hex: String,
    pub path: String,
    pub signer_pubkey_hex: String,
    pub signature_hex: String,
    // Exact UTF-8, including decimal words bigger than a JavaScript Number.
    pub request: String,
}

impl Signed {
    fn message(&self) -> Vec<u8> {
        format!("SolanaSquared/program/v1\n{}\n{}\n{}", self.vault_hex, self.path, self.request).into_bytes()
    }

    pub(crate) fn new(vault: [u8; 32], path: &str, request: String, by: &SigningKey) -> Self {
        let mut s = Self {
            vault_hex: hex::encode(vault), path: path.into(), request,
            signer_pubkey_hex: hex::encode(by.verifying_key().to_bytes()), signature_hex: String::new(),
        };
        s.signature_hex = hex::encode(by.sign(&s.message()).to_bytes());
        s
    }

    pub(crate) fn action(&self, vault: [u8; 32], path: &str) -> Result<MempoolAction, String> {
        if self.vault_hex != hex::encode(vault) || self.path != path {
            return Err("request signed for another vault or operation".into());
        }
        let signer = VerifyingKey::from_bytes(&decode_hex_exact("author", &self.signer_pubkey_hex)?).map_err(|_| "invalid author")?;
        let sig = Signature::from_bytes(&decode_hex_exact("signature", &self.signature_hex)?);
        signer.verify_strict(&self.message(), &sig).map_err(|_| "invalid program request signature")?;
        let evm = path.starts_with("/evm/");
        match path {
            "/programs/deploy" | "/evm/create" => serde_json::from_str::<Deploy>(&self.request).map_err(|e| e.to_string())?.action(evm),
            "/programs/call" | "/evm/step" => serde_json::from_str::<Call>(&self.request).map_err(|e| e.to_string())?.action(evm),
            _ => Err("unknown program operation".into()),
        }
    }
}

/// A registered EVM transition has a fixed nine-word state: account
/// terms, sequence, and Ethereum trie root in little-endian words. Its
/// author must implement the transition and authorization in the circuit.
/// A native EvmProof or a 17-word block proof alone cannot authorize it.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct EvmState {
    pub terms_hex: String,
    pub seq: u64,
    pub root_hex: String,
}

impl EvmState {
    pub(crate) fn state(&self, asset: u64, circuit: &[u8; 50]) -> Result<Vec<u64>, String> {
        let t = Terms::from_bytes(&unhex("terms_hex", &self.terms_hex)?).ok_or("invalid EVM terms")?;
        if t.law().is_none() || t.circuit.as_ref() != Some(circuit) || t.asset != asset || t.unit == 0 {
            return Err("EVM terms must name a supported token, the port asset and this SLBC digest".into());
        }
        let id = vk_of(&VkDesc::EvmAccount(Box::new(t)));
        Ok([&id[..], &[self.seq], &root("Ethereum root", &self.root_hex)?].concat())
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Deploy {
    pub account_hex: String,
    pub vk_hex: String,
    pub commitment_hex: String,
    pub ports: bool,
    pub descriptor_hex: String,
    pub mosvk_hex: String,
    pub slbc_hex: String,
    pub asset: u64,
    pub number: u64,
    pub state: Vec<u64>,
    pub evm: Option<EvmState>,
}

impl Deploy {
    pub(crate) fn key(&self, evm: bool) -> Result<Root, String> {
        let bytes = unhex("slbc_hex", &self.slbc_hex)?;
        let circuit = LoadedSlabCircuit::from_slbc_bytes(&bytes).map_err(|_| "invalid SLBC")?;
        if !matches!(bytes.get(4..8), Some([1 | 2, 0, 0, 0])) || circuit.num_words() > 1 << 20
            || self.state.is_empty() || self.state.len() > circuit.pub_io_words().len().saturating_sub(if self.ports { 16 } else { 0 }) / 2
        {
            return Err("expected bounded SLBC v1/v2 with two equal states".into());
        }
        if !self.ports && (self.asset != NATIVE || evm) {
            return Err("use a port book for registered assets or EVM".into());
        }
        let a = MosaicVkArtifact::from_circuit(&circuit);
        if a.to_mosvk_bytes() != unhex("mosvk_hex", &self.mosvk_hex)? {
            return Err("SSQMOSVK1 does not match SLBC".into());
        }
        match (&self.evm, evm) {
            (Some(e), true) if e.seq == 0 && e.state(self.asset, circuit.digest50())? == self.state => {}
            (None, false) => {}
            _ => return Err("wrong initial EVM state or operation".into()),
        }
        let key = ProvenKey {
            shapes: vec![root("descriptor", &self.descriptor_hex)?],
            terms: dsig_solana_wire::claim_run::dg(&a.vk), asset: self.asset,
        };
        Ok(if self.ports { key.bound_vk() } else { key.vk() })
    }

    fn action(&self, evm: bool) -> Result<MempoolAction, String> {
        let vk = self.key(evm)?;
        let commitment = commitment(&self.state);
        if show(&vk) != self.vk_hex || show(&commitment) != self.commitment_hex
            || show(&home_of(&vk, None, &commitment, self.number)) != self.account_hex
        {
            return Err("another registered key, starting state or program address".into());
        }
        Ok(MempoolAction::CreateAccount { vk, commitment, number: self.number, signer_pubkey_hex: None })
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Call {
    pub account_hex: String,
    pub vk_hex: String,
    pub before_hex: String,
    pub nonce: u64,
    pub salt_hex: String,
    pub tx_hex: String,
    pub commitment_hex: String,
    pub proof_hex: String,
    pub asset: u64,
    pub lamports: i64,
    pub amount: i64,
    pub fee: u64,
    pub payer: Option<AcrossLeg>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pool_spend: Option<AcrossLeg>,
    pub previous_root_hex: Option<String>,
    pub evm: Option<EvmState>,
}

impl Call {
    pub(crate) fn action(self, evm: bool) -> Result<MempoolAction, String> {
        let account = root("account", &self.account_hex)?;
        let post = root("commitment", &self.commitment_hex)?;
        let salt = root("salt", &self.salt_hex)?;
        if self.fee >= LIMIT || [self.lamports, self.amount].iter().any(|n| n.unsigned_abs() >= LIMIT)
            || self.asset == NATIVE && self.amount != 0
        {
            return Err("invalid program custody gain or fee".into());
        }
        let before = root("prior state", &self.before_hex)?;
        let vk = root("registered key", &self.vk_hex)?;
        let moves = Moves { lamports: self.lamports, asset: self.asset, amount: self.amount };
        if salt != crate::below::program_salt(account, vk, before, post, self.nonce, moves) {
            return Err("authorization for another program transition".into());
        }
        match (self.evm, self.previous_root_hex, evm) {
            (Some(e), Some(root_hex), true) => {
                let t = Terms::from_bytes(&unhex("terms_hex", &e.terms_hex)?).ok_or("invalid EVM terms")?;
                let pin = t.circuit.ok_or("unpinned EVM circuit")?;
                let prior = EvmState { root_hex, seq: self.nonce, terms_hex: e.terms_hex.clone() };
                if e.seq.checked_sub(1) != Some(self.nonce)
                    || commitment(&prior.state(self.asset, &pin)?) != before || commitment(&e.state(self.asset, &pin)?) != post
                {
                    return Err("EVM state does not open the current and next commitments".into());
                }
            }
            (None, None, false) => {}
            _ => return Err("wrong EVM operation".into()),
        }
        let mut legs = vec![AcrossLeg {
            account, commitment: post, lamports: self.lamports, asset: self.asset, amount: self.amount,
            shown: AcrossProof::Proven(self.proof_hex),
        }];
        let mut cash = i128::from(self.lamports) + i128::from(self.fee);
        let mut tokens = i128::from(self.amount);
        if let Some(p) = self.payer {
            if p.account == account || p.asset != self.asset || !matches!(p.shown, AcrossProof::OneTime(_) | AcrossProof::Signed { .. }) {
                return Err("expected a different signed account on the same asset".into());
            }
            cash += i128::from(p.lamports);
            tokens += i128::from(p.amount);
            legs.push(p);
        }
        if let Some(ps) = self.pool_spend {
            if ps.account == account || legs.iter().any(|l| l.account == ps.account) || !matches!(ps.shown, AcrossProof::ShieldedPay(_)) {
                return Err("expected a shielded payment leg on a distinct account".into());
            }
            if ps.amount == 0 {
                if ps.lamports >= 0 || ps.asset != NATIVE {
                    return Err("lamport shielded payment must debit NATIVE with asset 0".into());
                }
            } else if ps.lamports != 0 || ps.amount >= 0 || ps.asset != self.asset {
                return Err("token shielded payment must debit only the program asset".into());
            }
            cash += i128::from(ps.lamports);
            tokens += i128::from(ps.amount);
            legs.push(ps);
        }
        if (cash, tokens) != (0, 0) {
            return Err("program, payer and fee do not balance".into());
        }
        let tx = panzk_zkvm::solana_squared::step::tx_of(&salt, &[], legs.iter().map(|l| l.account));
        if self.tx_hex != show(&tx) {
            return Err("another program transaction".into());
        }
        Ok(MempoolAction::AcrossInstances { salt, legs, fee: self.fee })
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    // A one-row program whose final word is the low bit of its prior
    // state flipped. The leading words, when present, are the public ABI.
    pub(crate) fn circuit(words: u32) -> Vec<u8> {
        let mut b = b"SLBC".to_vec();
        for n in [1, words, words, 1, 0, 0, 0].into_iter().chain(0..words) {
            b.extend(n.to_le_bytes());
        }
        // (pre XOR 1) AND all-ones = post.
        for (c, term) in [(1u64, Some(words - 2)), (u64::MAX, None), (0, Some(words - 1))] {
            b.extend(c.to_le_bytes());
            b.extend(u32::from(term.is_some()).to_le_bytes());
            if let Some(i) = term {
                b.extend(i.to_le_bytes());
                b.extend([0, 0]);
            }
        }
        if words == 18 {
            // This call pays 12 lamports in exchange for 8 tokens.
            b[16..20].copy_from_slice(&3u32.to_le_bytes());
            for (wire, value) in [(14u32, (-12i64) as u64), (15, 8)] {
                b.extend(0u64.to_le_bytes());
                b.extend(1u32.to_le_bytes());
                b.extend(wire.to_le_bytes());
                b.extend([0, 0]);
                for c in [u64::MAX, value] {
                    b.extend(c.to_le_bytes());
                    b.extend(0u32.to_le_bytes());
                }
            }
        }
        b
    }

    fn example(bound: bool) -> Deploy {
        let bytes = circuit(if bound { 18 } else { 2 });
        let c = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
        let mut deploy = Deploy {
            account_hex: String::new(), vk_hex: String::new(), commitment_hex: show(&commitment(&[2])),
            descriptor_hex: show(&[10; 4]), mosvk_hex: hex::encode(MosaicVkArtifact::from_circuit(&c).to_mosvk_bytes()),
            slbc_hex: hex::encode(bytes), ports: bound, asset: 0, number: 7, state: vec![2], evm: None,
        };
        let vk = deploy.key(false).unwrap();
        deploy.vk_hex = show(&vk);
        deploy.account_hex = show(&home_of(&vk, None, &commitment(&deploy.state), 7));
        deploy
    }

    #[test]
    fn signature_and_registration_bind_vault_operation_shape_and_state() {
        let vault = [3; 32];
        let key = SigningKey::from_bytes(&[4; 32]);
        for bound in [false, true] {
            let d = example(bound);
            let path = "/programs/deploy";
            let mut signed = Signed::new(vault, path, serde_json::to_string(&d).unwrap(), &key);
            let action = signed.action(vault, path).unwrap();
            assert!(matches!(action, MempoolAction::CreateAccount { number: 7, .. }));
            assert!(signed.action([9; 32], path).is_err());
            assert!(signed.action(vault, "/programs/call").is_err());
            signed.request.push(' ');
            assert!(signed.action(vault, path).is_err());
            for change in 0..5 {
                let mut other = example(bound);
                match change {
                    0 => other.state[0] ^= 1,
                    1 => other.descriptor_hex = show(&[11; 4]),
                    2 => other.mosvk_hex.push_str("00"),
                    3 => other.asset = 99,
                    _ => other.ports = !bound,
                }
                assert!(other.action(false).is_err());
            }
        }
    }

    #[test]
    fn evm_registration_binds_both_keys_and_the_initial_trie() {
        let bytes = circuit(34);
        let c = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
        let mut t = Terms::weth9(8453, [3; 20], [4; 20], 17, 1);
        t.circuit = Some(*c.digest50());
        let mut e = EvmState { terms_hex: hex::encode(t.to_bytes()), seq: 0, root_hex: show(&[9; 4]) };
        let state = e.state(17, c.digest50()).unwrap();
        assert_eq!(state.len(), 9);
        let mut d = Deploy { asset: 17, evm: Some(e.clone()), state, slbc_hex: hex::encode(&bytes),
            mosvk_hex: hex::encode(MosaicVkArtifact::from_circuit(&c).to_mosvk_bytes()), ..example(true) };
        let vk = d.key(true).unwrap();
        let initial = commitment(&d.state);
        d.vk_hex = show(&vk);
        d.account_hex = show(&home_of(&vk, None, &initial, d.number));
        d.commitment_hex = show(&initial);
        assert!(d.action(true).is_ok());
        assert!(d.action(false).is_err());
        e.root_hex = show(&[2; 4]);
        d.evm = Some(e.clone());
        assert!(d.action(true).is_err());
        t.circuit = Some([1; 50]);
        e.terms_hex = hex::encode(t.to_bytes());
        assert!(e.state(17, c.digest50()).is_err());
    }

    #[test]
    fn program_call_balances_payer_and_shielded_pay_legs() {
        let account = [1; 4];
        let vk = [2; 4];
        let before = [3; 4];
        let post = [4; 4];
        let payer_acc = [5; 4];
        let notes_acc = [6; 4];
        let moves = Moves { lamports: 600, asset: NATIVE, amount: 0 };
        let salt = crate::below::program_salt(account, vk, before, post, 0, moves);
        let tx = panzk_zkvm::solana_squared::step::tx_of(&salt, &[], [account, payer_acc, notes_acc].into_iter());
        let payer = AcrossLeg {
            account: payer_acc, commitment: [1, 0, 0, 0], lamports: -75, asset: NATIVE, amount: 0,
            shown: AcrossProof::Signed { signer_pubkey_hex: "00".repeat(32), signature_hex: "00".repeat(64) },
        };
        let pool_spend = AcrossLeg {
            account: notes_acc, commitment: [0; 4], lamports: -530, asset: NATIVE, amount: 0,
            shown: AcrossProof::ShieldedPay(crate::markets::NotePays {
                spend_wire_hex: "00".repeat(192), change: None, admission_hex: None,
            }),
        };
        let make = |payer_lamports: i64| Call {
            account_hex: show(&account), vk_hex: show(&vk), before_hex: show(&before), commitment_hex: show(&post),
            nonce: 0, fee: 5, salt_hex: show(&salt), tx_hex: show(&tx), proof_hex: "00".into(),
            asset: NATIVE, lamports: 600, amount: 0,
            payer: Some(AcrossLeg { lamports: payer_lamports, ..payer.clone() }),
            pool_spend: Some(pool_spend.clone()),
            previous_root_hex: None, evm: None,
        };
        let action = make(-75).action(false).unwrap();
        let MempoolAction::AcrossInstances { legs, fee, .. } = action else { unreachable!() };
        assert_eq!((legs.len(), fee), (3, 5));
        assert!(make(-74).action(false).unwrap_err().contains("balance"));
        let mut bad_asset = make(-75);
        bad_asset.pool_spend.as_mut().unwrap().asset = 999;
        assert!(bad_asset.action(false).unwrap_err().contains("NATIVE"));
    }
}

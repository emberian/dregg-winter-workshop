//! Local enrollment and recipient billing agent for both order directions. The real
//! browser path passes only a public descriptor and its private invoice.
use dark_pouw::{
    stream_reinspire::{BsgsPrestagedMasks, BsgsSubringConfig},
    xof::SeedSource,
};
use dregg_onion::hornet::{AffineSurbMode, ClientCircuit, RelayNode, SURB_E2E_TAG_LEN};
use dreggference_sdk::dreggfi_router::{draw_os_bytes, WalletPublicDescriptor};
use dreggference_sdk::pool_tab::row::Schedule;
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use solana_address::Address;
use std::io::{BufRead, Write};
use zeroize::Zeroizing;

use dreggference_sdk::{named_recipient::*, oblivious_naming::*, pool_tab::row::RowVault};
use dreggference_wire::pq_receipt::PqAttestation;
use panzk_passkey_wasm::pool5::Pool5WalletDescriptor;

const SCOPE: [u8; 32] = [60; 32];
const LABEL: &str = "billing";

fn binding(salt: [u8; 32], dir_id: [u8; 32]) -> InvoiceBinding {
    InvoiceBinding {
        directory_scope: SCOPE,
        name_key: derive_scoped_secret_name_key(&salt, LABEL).unwrap(),
        dir_id,
        record_seq: 0,
        lease_era: 100,
    }
}

pub struct Directory<R = InvoiceRequest<'static>> {
    pub book: PetnameBook,
    pub mode: NamingScopeMode,
    pub request: R,
    pub binding: InvoiceBinding,
    pub root: DirectoryRoot,
    pub mirror: EpochPirMirror,
    client: EpochPirClient,
    gap: BsgsPrestagedMasks,
    records: BsgsPrestagedMasks,
}

impl Directory {
    pub fn new(vault: RowVault, raw: &[u8], amount: u64, issuer: [u8; 32], salt: [u8; 32]) -> Self {
        Self::enroll(&descriptor(raw), issuer, salt, |contact| InvoiceRequest {
            contact,
            issuer,
            vault,
            amount,
        })
    }

    pub fn review(
        &mut self,
        invoice: &[u8],
        auth: &PqAttestation,
    ) -> Result<InvoiceReview, InvoiceError> {
        self.resolve(|book, request, mode, pir| {
            UnifiedAddressResolver::review_invoice(book, request, mode, 20, pir, invoice, auth)
        })
    }
}

impl<R: Copy> Directory<R> {
    pub fn enroll(
        receiver: &WalletPublicDescriptor,
        issuer: [u8; 32],
        salt: [u8; 32],
        request: impl FnOnce(ContactPin<'static>) -> R,
    ) -> Self {
        receiver.verify().unwrap();
        let directory_scope = SCOPE;
        let mut dir = ObliviousDirectory::new(directory_scope, 8, 50).unwrap();
        let label = LABEL;
        let mode = NamingScopeMode::ScopedSecret {
            secret_salt: salt,
            label: label.into(),
        };
        let name_key = mode.derive_name_key().unwrap();
        let circuit = ClientCircuit::setup(
            &[
                RelayNode::new(100),
                RelayNode::new(101),
                RelayNode::new(102),
            ],
            199,
            1,
            0,
            100,
        )
        .unwrap();
        let (surb, _) =
            circuit.build_affine_surb_envelope(AffineSurbMode::SingleMac, 7, SURB_E2E_TAG_LEN + 64);
        let binding = binding(salt, receiver.dir_id);
        let record = NamingRecord {
            ek_mlkem1024: receiver.ek_1024,
            pk_prf: receiver.pk_prf,
            onion_intro_surb: surb.to_bytes(),
            onion_surb_mode: AffineSurbMode::SingleMac,
            owner_cap_commit: issuer,
            lease_era: binding.lease_era,
            record_seq: binding.record_seq,
        };
        dir.register_scoped_secret(&salt, label, receiver.owner_root, &record, [64; 32])
            .unwrap();
        let root = dir.finalize_epoch(20).unwrap();
        let cfg = BsgsSubringConfig::everyday80();
        let crs = [65; 32];
        let mirror =
            EpochPirMirror::compile_snapshot(&dir, cfg, 3, crs, &SeedSource::OsEntropy).unwrap();
        let client = EpochPirClient::new(cfg, crs, &SeedSource::OsEntropy).unwrap();
        let (gap, records) = mirror.prestage_client(&client).unwrap();
        let contact = ContactPin {
            petname: "Store",
            directory_scope,
            dir_id: receiver.dir_id,
            guardian_policy_root: receiver.guardian_policy_root,
        };
        let mut book = PetnameBook::new();
        book.pin_petname(contact.petname, receiver.owner_root, name_key, None, 0)
            .unwrap();
        Self {
            book,
            mode,
            request: request(contact),
            binding,
            root,
            mirror,
            client,
            gap,
            records,
        }
    }

    pub fn resolve<T>(
        &mut self,
        review: impl FnOnce(&mut PetnameBook, R, &NamingScopeMode, OnlinePirResolution<'_>) -> T,
    ) -> T {
        review(
            &mut self.book,
            self.request,
            &self.mode,
            OnlinePirResolution {
                client: &mut self.client,
                mirror: &self.mirror,
                prestaged_gap: &self.gap,
                prestaged_record: &self.records,
                trusted_root: &self.root,
                scoped_public_reader: None,
            },
        )
    }
}

pub fn descriptor(raw: &[u8]) -> WalletPublicDescriptor {
    let wallet = Pool5WalletDescriptor::decode(raw).unwrap();
    assert_eq!(wallet.owner_root, wallet.receive_precommit);
    WalletPublicDescriptor {
        pk_prf: wallet.pk_prf,
        guardian_policy_root: wallet.guardian_policy_root,
        owner_root: wallet.owner_root,
        dir_id: wallet.dir_id,
        ek_1024: wallet.ek_1024,
    }
}

fn hex(raw: &[u8]) -> String {
    raw.iter().map(|b| format!("{b:02x}")).collect()
}
fn decode(text: &str) -> Vec<u8> {
    let s = text.trim();
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

/// Private local billing service. Announce the enrollment pin first.
/// Only this process possesses the signing seed. No PRF is sent here.
#[test]
#[ignore = "subprocess for local invoice requests"]
fn billing() {
    let issuer = InvoiceIssuer::from_seed(&Zeroizing::new(draw_os_bytes().unwrap()));
    println!("\n@issuer {}", hex(&issuer.authority()));
    let line = || {
        let mut s = String::new();
        std::io::stdin().read_line(&mut s).unwrap();
        s
    };
    let vault = RowVault {
        verifier: Address::new_from_array(decode(&line()).try_into().unwrap()),
        genesis: decode(&line()).try_into().unwrap(),
        schedule: Schedule::Everyday80,
    };
    let amount: u64 = line().trim().parse().unwrap();
    let address = decode(&line());
    let payer = descriptor(&address[..1728]);
    let issued = decode(&line());
    let (invoice, wallet) = issued.split_at(169);
    let recipient = descriptor(wallet);
    let bind = binding(address[1728..].try_into().unwrap(), recipient.dir_id);
    assert!(issuer
        .attest(bind, &recipient, vault, amount - 1, invoice)
        .is_err());
    let signed = issuer
        .attest(bind, &recipient, vault, amount, invoice)
        .unwrap();
    let sealed = signed.seal(&payer).unwrap();
    println!("@sealed {}", hex(&sealed));
}

pub struct Payer {
    prf: Zeroizing<[u8; 32]>,
    salt: [u8; 32],
}
impl Payer {
    pub fn new() -> Self {
        Self {
            prf: Zeroizing::new(draw_os_bytes().unwrap()),
            salt: draw_os_bytes().unwrap(),
        }
    }

    /// A fresh, private return address. Send only over the enrollment pipe.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut address = panzk_passkey_wasm::pool5::WasmPool5Vault::open(*self.prf, None)
            .unwrap()
            .descriptor()
            .encode();
        address.extend_from_slice(&self.salt);
        address
    }

    pub fn open<const N: usize>(&self, sealed: &[u8]) -> SignedInvoice<N> {
        let wrong = FaceIdPrfCustody::from_prf_secret(draw_os_bytes().unwrap()).unwrap();
        assert!(SignedInvoice::<N>::open(&wrong, sealed).is_err());
        let custody = FaceIdPrfCustody::from_prf_secret(*self.prf).unwrap();
        let mut bad = sealed.to_vec();
        *bad.last_mut().unwrap() ^= 1;
        assert!(SignedInvoice::<N>::open(&custody, &bad).is_err());
        SignedInvoice::<N>::open(&custody, sealed).unwrap()
    }

    pub fn approve(
        self,
        vault: RowVault,
        descriptor_raw: &[u8],
        amount: u64,
        issuer: [u8; 32],
        sealed: &[u8],
    ) -> ApprovedInvoice {
        let mut d = Directory::new(vault, descriptor_raw, amount, issuer, self.salt);
        let delivery: IncomingInvoice = self.open(sealed);
        let reviewed = d.review(&delivery.invoice, &delivery.attestation).unwrap();
        assert_eq!(reviewed.petname(), "Store");
        assert_eq!(reviewed.binding().name_key, d.binding.name_key);
        assert_eq!(reviewed.amount(), amount);
        assert_eq!(reviewed.domain().pool_scope(), vault.scope());
        assert_eq!(reviewed.commitment(), delivery.invoice[105..137]);
        let approved_pin = reviewed.pin();
        let approved = reviewed.approve(approved_pin, 20).unwrap();
        let saved = approved.snapshot();
        let (state, head) = d.book.snapshot().unwrap();
        drop(d);
        let mut restored = PetnameBook::restore(&state, head).unwrap();
        restored
            .confirm_owner_rotation("Store", [93; 32], 1)
            .unwrap();
        let resumed = ApprovedInvoice::restore(vault, &saved, approved_pin).unwrap();
        assert_ne!(
            resumed.descriptor().owner_root,
            restored
                .get_by_petname("Store")
                .unwrap()
                .unwrap()
                .owner_auth_root
        );
        let cold = FaceIdPrfCustody::from_prf_secret(*self.prf).unwrap();
        let reopened = IncomingInvoice::open(&cold, sealed).unwrap();
        assert_eq!(resumed.row_invoice(), &reopened.invoice);
        resumed
    }
}

/// Synthetic DRGINV02 for unit tests concerned with intake only. The
/// browser issues and recovers the actual capsule in the reverse runner.
#[allow(dead_code)]
pub fn inputs(vault: RowVault, amount: u64) -> (Vec<u8>, Vec<u8>) {
    use dsig_solana_wire::{keccak::HostKeccak256, row_stage::profile, row_vault::deposit_leaf};
    let recipient = panzk_passkey_wasm::pool5::WasmPool5Vault::open([7; 32], None)
        .unwrap()
        .descriptor();
    let mut invoice = b"DRGINV02".to_vec();
    invoice.push(profile(vault.schedule));
    invoice.extend_from_slice(&vault.scope());
    invoice.extend_from_slice(&amount.to_le_bytes());
    invoice.extend_from_slice(&recipient.owner_root);
    invoice.extend_from_slice(&[10; 24]);
    invoice.extend_from_slice(&deposit_leaf(
        &HostKeccak256,
        amount,
        &recipient.owner_root,
        &[10; 24],
    ));
    invoice.extend_from_slice(&[11; 32]);
    (recipient.encode(), invoice)
}

#[allow(dead_code)]
pub fn example(vault: RowVault, amount: u64) -> ApprovedInvoice {
    let (descriptor, invoice) = inputs(vault, amount);
    use std::process::{Command, Stdio};
    let filter = format!("{}::billing", module_path!().split_once("::").unwrap().1);
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", &filter, "--ignored", "--nocapture"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut lines = std::io::BufReader::new(child.stdout.take().unwrap()).lines();
    let mut read = |tag: &str| {
        lines
            .by_ref()
            .find_map(|l| l.unwrap().strip_prefix(tag).map(decode))
            .expect("billing response")
    };
    let issuer = read("@issuer ").try_into().unwrap();
    let payer = Payer::new();
    let mut stdin = child.stdin.take().unwrap();
    writeln!(
        stdin,
        "{}\n{}\n{}\n{}\n{}{}",
        hex(vault.verifier.as_ref()),
        hex(&vault.genesis),
        amount,
        hex(&payer.descriptor()),
        hex(&invoice),
        hex(&descriptor)
    )
    .unwrap();
    drop(stdin);
    let sealed = read("@sealed ");
    assert!(child.wait().unwrap().success());
    payer.approve(vault, &descriptor, amount, issuer, &sealed)
}

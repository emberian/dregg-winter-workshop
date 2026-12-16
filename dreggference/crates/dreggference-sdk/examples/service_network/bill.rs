//! Private accounting for the completed local purchase. The bill is an
//! unsigned summary. The audit child reads the proof archive and independent
//! publication history. Neither belongs in a wallet display or this export.
use super::{escrow::Balances, funding_digest, model, Evidence, Result, SolanaSecurityTier, Terms};
use dark_pouw::xof::SeedSource;
use dreggference_wire::receipt::sha256;
use std::{
    env, fs,
    io::Write,
    path::{Path, PathBuf},
};

use dreggference_sdk::service_bill::{Bill as Accounting, LeaseUsage};

const JSON_MAX: u64 = (1 << 53) - 1;

pub(super) fn purchase_id(binding: [u8; 32], tier: u8) -> [u8; 32] {
    sha256(&[b"dregg.service.bill.v1/purchase", &binding, &[tier]])
}

pub(super) struct Outputs {
    bill: Option<PathBuf>,
    pin: Option<PathBuf>,
    pub(super) archive: Option<PathBuf>,
}

impl Outputs {
    pub(super) fn preflight() -> Result<Self> {
        let path = |key| env::var_os(key).map(PathBuf::from);
        Self::checked([
            path("DREGG_BILL"),
            path("DREGG_ORDER_PIN"),
            path("DREGG_SYNTHETIC_ARCHIVE"),
        ])
    }

    fn checked(mut paths: [Option<PathBuf>; 3]) -> Result<Self> {
        let mut distinct = std::collections::BTreeSet::new();
        for path in paths.iter_mut().flatten() {
            if !cfg!(unix) || !path.is_absolute() {
                return Err("private outputs require absolute Unix paths".into());
            }
            let parent = path
                .parent()
                .ok_or("missing output parent")?
                .canonicalize()?;
            let name = path.file_name().ok_or("missing output filename")?;
            if !parent.is_dir()
                || !path
                    .as_os_str()
                    .as_encoded_bytes()
                    .ends_with(name.as_encoded_bytes())
            {
                return Err("expected a filename in an existing output directory".into());
            }
            let dest = parent.join(name);
            if !matches!(fs::symlink_metadata(&dest), Err(e) if e.kind() == std::io::ErrorKind::NotFound)
                || !distinct.insert(dest.clone())
            {
                return Err("bill, order pin and archive need distinct new paths".into());
            }
            *path = dest;
        }
        let [bill, pin, archive] = paths;
        Ok(Self { bill, pin, archive })
    }

    pub(super) fn activate(&self, id: [u8; 32]) -> Result<()> {
        if let Some(path) = &self.pin {
            save_new(path, format!("{}\n", hex(&id)).as_bytes())?;
        }
        Ok(())
    }

    fn check_pin(&self, id: [u8; 32]) -> Result<()> {
        if let Some(path) = &self.pin {
            let metadata = fs::symlink_metadata(path)?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                if metadata.permissions().mode() & 0o777 != 0o600 {
                    return Err("order pin requires private permissions".into());
                }
            }
            if !metadata.is_file()
                || metadata.len() != 65
                || fs::read(path)? != format!("{}\n", hex(&id)).as_bytes()
            {
                return Err("order pin differs from activated purchase".into());
            }
        }
        Ok(())
    }
}

pub(super) fn finish(
    outputs: &Outputs,
    evidence: &Evidence,
    chain: [u8; 32],
    balances: &Balances,
    tier: SolanaSecurityTier,
    deliver: impl FnOnce(&[u32]) -> Result<()>,
) -> Result<Vec<u32>> {
    // Run even with export disabled. The audit child checks exact per-lease
    // effects, the final chain and token count, and the retained award.
    if evidence.purchase.tier != tier.tag() {
        return Err("bill tier differs from authorized purchase".into());
    }
    let funding = funding_digest(&evidence.scope, &evidence.leases);
    let bill = Bill::checked(
        balances,
        &evidence.leases,
        evidence.pins.len(),
        evidence.purchase.binding(funding),
        tier,
        model::real(),
    )?;
    let tokens = evidence.check(chain, balances.paid, false)?;
    outputs.check_pin(evidence.purchase.id(funding))?;
    deliver(&tokens)?;
    let Some(path) = &outputs.bill else {
        return Ok(tokens);
    };
    save_new(path, bill.json().as_bytes())?;
    Ok(tokens)
}

// Only these fields can reach the file. No identifiers for reusable keys,
// wallets, individual calls, paths, model contents or generated text.
struct Bill {
    purchase_id: [u8; 32],
    tier: &'static str,
    model: &'static str,
    accounting: Accounting,
    seller: u64,
}

impl std::ops::Deref for Bill {
    type Target = Accounting;
    fn deref(&self) -> &Accounting {
        &self.accounting
    }
}

impl Bill {
    fn checked(
        b: &Balances,
        terms: &[Terms; 2],
        steps: usize,
        award: [u8; 32],
        tier: SolanaSecurityTier,
        registered: bool,
    ) -> Result<Self> {
        let purchase_id = purchase_id(award, tier.tag());
        let tier = match tier {
            SolanaSecurityTier::Everyday80 => "Everyday80",
            SolanaSecurityTier::Standard128 => "Standard128",
            #[allow(unreachable_patterns)]
            _ => return Err("unsupported local bill tier".into()),
        };
        let usage: Vec<_> = terms
            .iter()
            .zip(b.paid)
            .map(|(terms, paid)| LeaseUsage {
                terms: *terms,
                paid,
            })
            .collect();
        let accounting =
            Accounting::reconcile(b.idle_buyer, 0, b.buyer, u64::try_from(steps)?, &usage)?;
        accounting.json_accounting()?;
        if b.seller > JSON_MAX {
            return Err("seller credit exceeds interoperable JSON integer range".into());
        }
        Ok(Self {
            purchase_id,
            tier,
            model: if registered {
                "registered"
            } else {
                "synthetic"
            },
            accounting,
            seller: b.seller,
        })
    }

    // Every interpolated value is an integer, a lowercase hexadecimal
    // digest, a fixed enum spelling or a worker object made only of integers.
    fn json(&self) -> String {
        let id = hex(&self.purchase_id);
        let tier = self.tier;
        let model = self.model;
        let seller = self.seller;
        // Accounting owns the serialized arithmetic as well as its checks.
        let accounting = self.accounting.json_accounting().expect("checked bill");
        let fields = &accounting[1..accounting.len() - 1];
        format!(
            r#"{{
  "schema":"dregg.service.bill.v2",
  "mode":"local_fixture",
  "purchase_id":"{id}",
  "unit":"quote",
  "tier":"{tier}",
  "model":"{model}",
  "guarantee":"Local model replay and Pool5 settlement checked. No live transfer or portable proof.",
  "seller":{{"proceeds":{seller}}},
  {fields}
}}
"#
        )
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

// The caller supplies a trusted private directory. Stage on the same
// filesystem and link only a complete synced file. hard_link never replaces
// an existing destination, even if a concurrent buyer chose the same path.
pub(super) fn save_new(path: &Path, bytes: &[u8]) -> Result<()> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if path.file_name().is_none() {
        return Err("missing bill filename".into());
    }
    let nonce = SeedSource::OsEntropy.draw(b"network/private-bill");
    let stage = parent.join(format!(".bill-{}", hex(&nonce[..16])));
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.open(&stage)?;
    let result = (|| -> std::io::Result<()> {
        file.write_all(bytes)?;
        file.sync_all()?;
        fs::hard_link(&stage, path)
    })();
    drop(file);
    let cleaned = fs::remove_file(&stage);
    result?;
    cleaned?;
    #[cfg(unix)]
    fs::File::open(parent)?.sync_all()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> (Balances, [Terms; 2]) {
        let terms = [1u8, 2]
            .map(|n| Terms::open_from_seed(&[n; 32], 5, 2, 500, [n; 32], [42; 32]).unwrap());
        (
            Balances {
                paid: [4, 4],
                buyer: 132,
                seller: 110,
                mixed_buyer: 136,
                idle_buyer: 140,
            },
            terms,
        )
    }

    #[test]
    fn reconciles_each_worker_and_only_discloses_bill_fields() {
        let (b, terms) = fixture();
        let bill = Bill::checked(
            &b,
            &terms,
            4,
            [7; 32],
            SolanaSecurityTier::Everyday80,
            false,
        )
        .unwrap();
        assert_eq!(
            (bill.recovered(), bill.reserved(), bill.change()),
            (140, 20, 120)
        );
        assert_eq!(
            (bill.paid(), bill.refunded(), bill.remaining(), bill.seller),
            (8, 12, 132, 110)
        );
        let id = hex(&bill.purchase_id);
        assert_eq!(id.len(), 64);
        assert_ne!(id, hex(&[7; 32]));
        let json = bill.json();
        assert!(json.contains(r#""tier":"Everyday80""#));
        assert!(json.contains(r#""model":"synthetic""#));
        assert!(json.contains(r#""verified_steps":4"#));
        assert!(json.contains(
            r#"{"lease":2,"ticks":2,"unit_price":2,"reserved":10,"paid":4,"refunded":6}"#
        ));
        for t in terms {
            for secret in [t.pay_root, t.payer_refund_owner_root, t.payee_owner_root] {
                assert!(!json.contains(&hex(&secret)));
            }
        }
        let stronger = Bill::checked(
            &b,
            &terms,
            4,
            [7; 32],
            SolanaSecurityTier::Standard128,
            true,
        )
        .unwrap();
        assert_ne!(stronger.purchase_id, bill.purchase_id);
        assert!(stronger.json().contains(r#""tier":"Standard128""#));
        assert!(stronger.json().contains(r#""model":"registered""#));
    }

    #[test]
    fn an_idle_lease_and_different_rates_are_real_accounting_cases() {
        let terms = [
            Terms::open_from_seed(&[1; 32], 3, 7, 500, [1; 32], [42; 32]).unwrap(),
            Terms::open_from_seed(&[2; 32], 4, 2, 500, [2; 32], [42; 32]).unwrap(),
        ];
        let b = Balances {
            paid: [14, 0],
            buyer: 86,
            seller: 9,
            mixed_buyer: 17,
            idle_buyer: 100,
        };
        let bill = Bill::checked(
            &b,
            &terms,
            2,
            [7; 32],
            SolanaSecurityTier::Everyday80,
            false,
        )
        .unwrap();
        assert_eq!(
            (
                bill.reserved(),
                bill.paid(),
                bill.refunded(),
                bill.remaining()
            ),
            (29, 14, 15, 86)
        );
        assert_eq!(bill.workers()[1].ticks, 0);
        assert!(bill.json().contains("\"verified_steps\":2"));
        assert!(bill.json().contains("\"fees\":0"));
    }

    #[test]
    fn refuses_reassigned_costs_bad_totals_and_unsafe_numbers() {
        let (mut b, mut terms) = fixture();
        let check = |balances: &Balances, leases: &[Terms; 2], steps| {
            Bill::checked(
                balances,
                leases,
                steps,
                [7; 32],
                SolanaSecurityTier::Everyday80,
                false,
            )
        };
        assert!(check(&b, &terms, 3).is_err());
        // Preserve the aggregate price and number of steps, but shift a
        // whole payment from the donor to the successor.
        b.paid = [2, 6];
        assert!(check(&b, &terms, 4).is_ok());
        b.paid = [3, 5];
        assert!(check(&b, &terms, 4).is_err());
        b.paid = [4, 4];
        b.buyer += 1;
        assert!(check(&b, &terms, 4).is_err());
        b.buyer -= 1;
        b.seller = JSON_MAX + 1;
        assert!(check(&b, &terms, 4).is_err());
        b.seller = 110;
        terms[1].max_ticks = u64::MAX;
        assert!(check(&b, &terms, 4).is_err());
        terms[1].unit_price = 0;
        assert!(check(&b, &terms, 4).is_err());
    }

    #[test]
    fn app_tag_binds_distinct_lease_terms() {
        let a = Terms::open_from_seed(&[1; 32], 3, 7, 500, [2; 32], [3; 32]).unwrap();
        let b = Terms::open_from_seed(&[4; 32], 3, 7, 500, [2; 32], [3; 32]).unwrap();
        assert_ne!(a.app_tag(), b.app_tag());
        assert_ne!(a.app_tag(), Terms { max_ticks: 4, ..a }.app_tag());
    }

    #[cfg(unix)]
    #[test]
    fn order_pin_is_published_before_billing_and_rechecked() {
        let dir = super::super::Scratch::new().unwrap();
        let pin = dir.0.join("pin");
        let bill = dir.0.join("bill");
        for invalid in [
            PathBuf::from("relative"),
            dir.0.join("missing/file"),
            pin.clone(),
        ] {
            assert!(Outputs::checked([Some(invalid), Some(pin.clone()), None]).is_err());
        }
        assert!(Outputs::checked([None, Some(pin.clone()), Some(pin.clone())]).is_err());
        let outputs = Outputs::checked([Some(bill.clone()), Some(pin.clone()), None]).unwrap();
        let id = [0xab; 32];
        assert!(outputs.check_pin(id).is_err());
        outputs.activate(id).unwrap();
        assert!(!bill.exists());
        assert_eq!(fs::read_to_string(&pin).unwrap(), "ab".repeat(32) + "\n");
        assert!(outputs.activate([1; 32]).is_err());
        outputs.check_pin(id).unwrap();
        assert!(outputs.check_pin([1; 32]).is_err());
        assert!(Outputs::checked([None, Some(pin.clone()), None]).is_err());
        fs::write(&pin, "aa".repeat(32) + "\n").unwrap();
        assert!(outputs.check_pin(id).is_err());
    }

    #[test]
    fn private_export_never_overwrites_or_follows_a_destination_link() {
        let dir = super::super::Scratch::new().unwrap();
        let output = dir.0.join("bill.json");
        save_new(&output, b"first").unwrap();
        assert!(save_new(&output, b"second").is_err());
        #[cfg(unix)]
        {
            use std::os::unix::fs::{symlink, PermissionsExt};
            assert_eq!(
                fs::metadata(&output).unwrap().permissions().mode() & 0o077,
                0
            );
            let link = dir.0.join("alias");
            symlink(&output, &link).unwrap();
            assert!(save_new(&link, b"third").is_err());
            fs::remove_file(link).unwrap();
        }
        assert_eq!(fs::read(output).unwrap(), b"first");
        assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);
    }
}

#[cfg(test)]
#[path = "bill/cross_language.rs"]
mod cross_language;

//! Replay the parked Catena answer from check-funded-upgrade through a
//! synchronous Powercall. See docs/notes/powercall-evidence.md for the pins.
//! This local receiver only writes a result cell. It cannot issue an upgrade.
#[cfg(not(feature = "full"))]
fn main() {
    panic!("enable the full feature");
}

#[cfg(feature = "full")]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    experiment::run()
}

#[cfg(feature = "full")]
mod experiment {
    use dsig_field::{keccak::digest50_framed, rng::XofRng};
    use dsig_hypergraph::kernel_receipt::{pinned, prove_compute};
    use dsig_realcrypto::sha256::sha256;
    use panzk_zkvm::{
        agent_continuation::{
            AgentPendingForm, ToolCallSpec, ToolEvidence, ToolKernels, resume_message,
            verify_tool_evidence,
        },
        anchor_powercall::{
            AnchorPortalHost, AnchorPowercallError, Digest48, PowercallPortKind,
            SCHEMA_POWERCALL_PORT_V1,
        },
        bushel_host::{
            AnchorView, BushelHost, CertGrade, Digest50, FloorChecker, HostError, MacKeyring,
            MetaState, MethodEntry, OrderingDomain, agent_handler_message, table_digest,
        },
        drglink_bus_commit48,
        floor_checker::ZkLeanFloor,
        wire::{MAX_WIRE_BYTES, WireReader},
    };
    use std::{fs::File, io::Read, path::Path, time::Instant};

    const DOMAIN: [u8; 32] = [0xa1; 32];
    const CLASS: u64 = 5;
    const INSTANCE: u64 = 2;
    type Id = [u8; 32];
    type Host = BushelHost<MacKeyring, NoUpgrade>;
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Clone)]
    struct NoUpgrade;
    impl FloorChecker for NoUpgrade {
        fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
            false
        }
    }

    fn base() -> (Host, MacKeyring) {
        let mut keys = MacKeyring::new();
        // Public test identities used by lair::tests::funded_upgrade::bare.
        for who in [10, 1, 2] {
            keys.enroll(who, [DOMAIN[0] ^ who as u8; 32]);
        }
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: ZkLeanFloor::upgrade_gate().unwrap().digest,
            controller: 10,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: vec![],
            layout: [1; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let mut host = BushelHost::new(keys.clone(), NoUpgrade, meta, era(0)).with_host_id(DOMAIN);
        assert!(host.bind_pay_vaults(DOMAIN));
        (host, keys)
    }

    fn era(n: u64) -> AnchorView {
        AnchorView {
            root_era: n,
            now_era: n,
        }
    }

    // The supervisor authenticates the entire expanded PAIDUP01 image.
    // Project only the Bushel snapshot. The ledger and latch remain opaque.
    fn open(base: &Host, directory: &Path, pin: &str, stage: u8) -> Result<Host> {
        if pin.len() != 64 || !pin.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("expected a 32-byte SHA-256 pin in hex".into());
        }
        let mut image = Vec::new();
        File::open(directory.join(pin))?
            .take(MAX_WIRE_BYTES as u64 + 1)
            .read_to_end(&mut image)?;
        let actual = sha256(&image).map(|b| format!("{b:02x}")).concat();
        if actual != pin {
            return Err("checkpoint differs from supervisor pin".into());
        }
        let mut r = WireReader::new(&image)?;
        if r.take(8)? != b"PAIDUP01" || r.u8()? != stage {
            return Err("wrong stage".into());
        }
        r.take(100)?; // binding and offer, two Digest50 values
        let snapshot = r.blob(MAX_WIRE_BYTES)?;
        let host_pin = digest50_framed(b"bushel.checkpoint/v1", &[snapshot]);
        Ok(Host::restore_checkpoint(base, snapshot, &host_pin)?)
    }

    fn id(domain: &[u8], parts: &[&[u8]]) -> Id {
        digest50_framed(domain, parts)[..32].try_into().unwrap()
    }

    fn words(hash: Id) -> [u64; 4] {
        std::array::from_fn(|i| u64::from_le_bytes(hash[8 * i..8 * i + 8].try_into().unwrap()))
    }

    // Only the receiver's authenticated suspension supplies the form and
    // method. Neither the proof bytes nor the current era name a new right.
    #[derive(Clone, Copy)]
    struct Request<'a> {
        host: Id,
        form: &'a AgentPendingForm,
        handler: MethodEntry,
    }

    // Retain the locator and the expected request across recovery. No
    // output, proof bytes, host snapshot or approval tag enter this pin.
    #[derive(Clone, Copy)]
    struct Pin {
        target: (u64, u64),
        hole: Digest50,
        context: Id,
    }

    // Computable from public data. Only certify() introduces the result
    // into the receiver's portal, after checking the proof.
    #[derive(Debug, PartialEq)]
    struct Answer {
        book: Id,
        context: Id,
        port: Digest48,
    }

    impl Request<'_> {
        fn pin(&self) -> Pin {
            Pin {
                target: self.form.target(),
                hole: self.form.digest(),
                context: id(
                    b"powercall.actor.request.v1",
                    &[&self.host, &agent_handler_message(self.form, &self.handler)],
                ),
            }
        }

        fn projection(&self, evidence: &ToolEvidence) -> Option<Answer> {
            let ToolCallSpec::Kernel { kernel, .. } = &self.form.spec else {
                return None;
            };
            let ToolEvidence::Kernel(receipt) = evidence else {
                return None;
            };
            if receipt.kernel != *kernel
                || self.form.bounds.is_some()
                || self.form.membrane_vk.is_some()
            {
                return None;
            }
            // A kernel statement omits the Fiat-Shamir context. Commit to
            // the exact handler reservation as well as the result.
            let context = self.pin().context;
            let payload = id(
                b"powercall.actor.answer.v1",
                &[&receipt.statement_digest(), &evidence.output_digest()],
            );
            let port =
                drglink_bus_commit48(SCHEMA_POWERCALL_PORT_V1, words(payload), words(context));
            Some(Answer {
                book: *kernel,
                context,
                port,
            })
        }

        fn certify(
            &self,
            portal: &mut AnchorPortalHost,
            evidence: &ToolEvidence,
        ) -> Result<Answer> {
            let mut registry = ToolKernels::new();
            let book = registry.register_region(pinned::catena_group_delta().unwrap());
            let answer = self
                .projection(evidence)
                .ok_or("expected a read-only kernel request")?;
            if answer.book != book || portal.vk_kernel() != book {
                return Err("wrong kernel".into());
            }
            verify_tool_evidence(&self.form.spec, evidence, &self.form.digest(), &registry)?;
            portal
                .register_certified_port(
                    PowercallPortKind::IssuerHook,
                    book,
                    answer.context,
                    answer.port,
                )
                .map_err(|e| format!("register: {e:?}"))?;
            Ok(answer)
        }
    }

    #[derive(Debug, PartialEq)]
    enum Refusal {
        Reservation,
        Resume(HostError),
        Effect,
        Portal(AnchorPowercallError),
    }

    // Stage both mutations. The issuer hook is local and the portal is
    // private to this receiver. Do not commit either change on refusal.
    fn deliver(
        host: &mut Host,
        portal: &mut AnchorPortalHost,
        pin: Pin,
        tag: &[u8],
    ) -> std::result::Result<Digest48, Refusal> {
        let Pin {
            target: (class, instance),
            hole,
            context,
        } = pin;
        let f = host
            .agent_pending_hole(class, instance, &hole)
            .ok_or(Refusal::Reservation)?;
        let handler = host
            .agent_call_status(class, instance, &hole)
            .and_then(|s| s.handler)
            .ok_or(Refusal::Reservation)?;
        let request = Request {
            host: *host.host_id(),
            form: f,
            handler,
        };
        // Reconstruct the expected reply from the current actor, independently
        // of the issuer's evidence packet. A wrong port must remain unconsumed.
        let parked = host
            .agent_parked_reply(class, instance, &hole)
            .ok_or(Refusal::Reservation)?;
        let expected = request.projection(parked).ok_or(Refusal::Reservation)?;
        if portal.vk_kernel() != expected.book || expected.context != context {
            return Err(Refusal::Reservation);
        }
        let mut staged_portal = portal.clone();
        let port = staged_portal
            .powercall_consume_port(expected.book, expected.context)
            .map_err(Refusal::Portal)?;
        if port != expected.port {
            return Err(Refusal::Effect);
        }
        let live = host
            .agent_boundary(class, instance)
            .ok_or(Refusal::Effect)?;
        let next = live
            .write(&f.result_cell, &f.spec, &parked.output_digest())
            .map_err(|_| Refusal::Effect)?;
        let mut staged = host.clone();
        // Recheck current handler, expiry, frozen state, owner tag and proof.
        let submitted = staged
            .resume_parked_agent(class, instance, &hole, None, tag)
            .map_err(Refusal::Resume)?;
        let receipt = submitted.accepted().ok_or(Refusal::Effect)?;
        if !receipt.deltas.is_empty()
            || receipt.nullifier != live.root()
            || receipt.next_commit != next.root()
            || staged.agent_boundary(class, instance) != Some(&next)
        {
            return Err(Refusal::Effect);
        }
        *host = staged;
        *portal = staged_portal;
        Ok(port)
    }

    pub(super) fn run() -> Result<()> {
        let [_, dir, p1, p2, p3]: [String; 5] = std::env::args()
            .collect::<Vec<_>>()
            .try_into()
            .map_err(|_| "usage: powercall_evidence DIR PARK_PIN INSTALL_PIN DELIVERY_PIN")?;
        let dir = Path::new(&dir);
        let (base, keys) = base();
        let start = Instant::now();
        let parked = open(&base, dir, &p1, 1)?;
        println!("park restore {:?}", start.elapsed());
        assert!(open(&base, dir, &p1, 2).is_err());
        let (mut portal, pin, tag) = issue(parked, keys)?;
        // Restore independently. The portal, request pin and owner MAC
        // survive, but the original parked host and detached packet are gone.
        let start = Instant::now();
        let mut installed = open(&base, dir, &p2, 2)?;
        println!("install restore {:?}", start.elapsed());
        let mut expired = installed.clone();
        let end = installed
            .agent_pending_hole(pin.target.0, pin.target.1, &pin.hole)
            .unwrap()
            .expiry_era
            .unwrap();
        expired.set_anchor(era(end + 1));
        let mut wrong_tag = tag.clone();
        wrong_tag[0] ^= 1;
        for (mut h, auth, why) in [
            (expired, tag.as_slice(), "pending form expired"),
            (installed.clone(), wrong_tag.as_slice(), "resume tag"),
        ] {
            let before = h.export_checkpoint()?;
            assert_eq!(
                deliver(&mut h, &mut portal, pin, auth),
                Err(Refusal::Resume(HostError::PeerDisagrees { what: why }))
            );
            println!("refused by host ({why})");
            assert_eq!(h.export_checkpoint()?, before);
        }
        let mut stale = installed.clone();
        let mut direct = installed.clone();
        let start = Instant::now();
        let submitted = direct
            .resume_parked_agent(pin.target.0, pin.target.1, &pin.hole, None, &tag)
            .unwrap();
        assert!(submitted.accepted().is_some());
        println!("direct host delivery {:?}", start.elapsed());

        let start = Instant::now();
        let port = deliver(&mut installed, &mut portal, pin, &tag).unwrap();
        println!(
            "{} B port, checked delivery {:?}",
            port.len(),
            start.elapsed()
        );
        let expected = open(&base, dir, &p3, 3)?.export_checkpoint()?;
        assert_eq!(installed.export_checkpoint()?, expected);
        assert_eq!(direct.export_checkpoint()?, expected);
        let before = stale.export_checkpoint()?;
        assert_eq!(
            deliver(&mut stale, &mut portal, pin, &tag),
            Err(Refusal::Portal(AnchorPowercallError::PortAlreadyConsumed))
        );
        assert_eq!(stale.export_checkpoint()?, before);
        assert_eq!(
            deliver(&mut installed, &mut portal, pin, &tag),
            Err(Refusal::Reservation)
        );
        println!(
            "matched {} B delivered host, refused stale controller",
            expected.0.len()
        );
        Ok(())
    }

    fn issue(parked: Host, keys: MacKeyring) -> Result<(AnchorPortalHost, Pin, Vec<u8>)> {
        let holes = parked.agent_pending_holes(CLASS, INSTANCE).unwrap();
        assert_eq!(holes.len(), 2);
        let call = |n| holes.values().find(|f| f.tool_use_id == [n]).unwrap();
        let form = call(2);
        let sibling = call(1);
        assert_eq!(form.spec, sibling.spec);
        let handler = parked
            .agent_call_status(CLASS, INSTANCE, &form.digest())
            .unwrap()
            .handler
            .unwrap();
        let request = Request {
            host: *parked.host_id(),
            form,
            handler,
        };
        let pin = request.pin();
        let evidence = parked
            .agent_parked_reply(CLASS, INSTANCE, &form.digest())
            .unwrap();
        let bytes = evidence.to_wire_bytes()?;
        let kernel = pinned::catena_group_delta().unwrap();
        let mut portal = AnchorPortalHost::new(kernel.digest(), 0, 6, true).unwrap();
        let mut empty = portal.clone();
        let start = Instant::now();
        let detached = ToolEvidence::from_wire_bytes(&bytes)?;
        let answer = request.certify(&mut portal, &detached)?;
        println!(
            "detached {} B, decode, verify and register {:?}",
            bytes.len(),
            start.elapsed()
        );
        assert_eq!(&detached, evidence);
        let mut extra = bytes.clone();
        extra.push(0);
        assert!(ToolEvidence::from_wire_bytes(&extra).is_err());

        // A genuine proof for the other pending form has the same public
        // kernel statement and the same output. Its proof transcript is
        // bound to a different context.
        let ToolEvidence::Kernel(receipt) = evidence else {
            unreachable!()
        };
        let other = prove_compute(
            &kernel,
            &receipt.inputs,
            &sibling.digest(),
            &mut XofRng::from_os().unwrap(),
        )
        .unwrap();
        assert_eq!(other.statement_digest(), receipt.statement_digest());
        let other = ToolEvidence::Kernel(Box::new(other));
        assert_eq!(other.output_digest(), evidence.output_digest());
        verify_tool_evidence(
            &sibling.spec,
            &other,
            &sibling.digest(),
            parked.tool_kernels(),
        )?;
        assert_eq!(request.projection(&other), request.projection(evidence));
        assert!(request.certify(&mut empty, &other).is_err());
        let mut damaged = receipt.clone();
        damaged.outputs.swap(0, 2);
        assert!(
            request
                .certify(&mut empty, &ToolEvidence::Kernel(damaged))
                .is_err()
        );

        let tag = keys
            .tag(
                form.owner,
                &parked.signing_message(&resume_message(form, evidence, None)),
            )
            .unwrap();
        // The Catena proof itself does not bind the method. The two
        // handlers share a selector but have different circuit identities.
        let old = parked
            .agent_call_status(CLASS, INSTANCE, &sibling.digest())
            .unwrap()
            .handler
            .unwrap();
        assert_eq!(old.selector, handler.selector);
        assert_ne!(old.circuit, handler.circuit);
        let alternate = Request {
            handler: old,
            ..request
        };
        let other_method = alternate.projection(&detached).unwrap();
        assert_ne!(other_method.context, answer.context);
        assert_ne!(other_method.port, answer.port);
        assert_eq!(
            deliver(&mut parked.clone(), &mut portal, alternate.pin(), &tag),
            Err(Refusal::Reservation)
        );

        assert_eq!(
            deliver(&mut parked.clone(), &mut empty, pin, &tag),
            Err(Refusal::Portal(AnchorPowercallError::PortNotFound))
        );
        // Inject a real answer digest under the wrong reservation.
        empty
            .register_certified_port(
                PowercallPortKind::IssuerHook,
                answer.book,
                answer.context,
                other_method.port,
            )
            .unwrap();
        assert_eq!(
            deliver(&mut parked.clone(), &mut empty, pin, &tag),
            Err(Refusal::Effect)
        );
        assert_eq!(
            empty.powercall_consume_port(answer.book, answer.context),
            Ok(other_method.port)
        );
        let before = parked.export_checkpoint()?;
        let mut blocked = parked;
        assert_eq!(
            deliver(&mut blocked, &mut portal, pin, &tag),
            Err(Refusal::Resume(HostError::PeerDisagrees {
                what: "pending handler unavailable"
            }))
        );
        assert_eq!(blocked.export_checkpoint()?, before);
        println!(
            "refused sibling proof, altered output, wrong method, absent or wrong port and unavailable handler"
        );
        Ok((portal, pin, tag))
    }
}

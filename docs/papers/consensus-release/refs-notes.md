# Notes on refs.bib

Built 20 December 2026 from OUTLINE.md and the lane reports L1 (trapdoor IBE), L2 (system novelty), L3 (accountability), L4 (CryptHOL games), L5 (ML-KEM in CryptHOL), L6 (WIBE audit, file `audit.md`) and L7 (QROM in Isabelle).

refs.bib has 146 entries. 144 are verified against a primary source, and 2 are partly verified (`luhn2022removing` and `rabin2006timelapse`, explained below). BibTeX 0.99d reads the file with no warnings.

How verification was done:
- ePrint papers: the first page of the local mirror PDF (`~/archive/IACR-eprint-mirror/YEAR/NUMBER.pdf`, via `pdftotext`) for title and authors, plus the ePrint abstract page for its "Publication info" line.
- Venue versions: the Crossref record for the published version (title, authors, pages, DOI), plus the Crossref record of the proceedings volume for the part number and editors. DBLP was behind a bot check and was not used.
- Web sources, repositories and forum posts: fetched directly on 20 December 2026 (GitHub API, ethresear.ch topic JSON, the pages themselves).

Every LNCS entry omits the volume number, because I did not verify it. The DOI identifies the volume.

"Mirror" below means the local IACR ePrint mirror, "ePrint page" means eprint.iacr.org/YYYY/NNNN, and "Crossref" means api.crossref.org.

## Entries

### Timed and conditional release

- `gailly2023tlock`: Outline (Thesis, Related work); L2 table. tlock, the time-lock scheme over threshold BLS used with drand. [VERIFIED: mirror 2023/189; ePrint page says "Preprint", no venue found in Crossref]
- `drand2026timelock`: Outline (Thesis, "drand's documentation says no post-quantum threshold IBE is available"). [VERIFIED: page fetched. Its exact words are "Currently, no widespread quantum-resistant schemes exist for threshold identity-based encryption (IBE) cryptography." The outline should quote this wording rather than paraphrase it.]
- `drand2022tlock`: Outline (tlock, "deployed"); L2 ("deployed [CLAIMED]"). The tlock implementation. [VERIFIED: GitHub API, drand/tlock, created 2022-06-15, last push 2026-11-16]
- `dottling2023mcfly`: Outline (Thesis, Related work); L2 table. Witness encryption to a future committee signature; the same release pattern as Construction A. [VERIFIED: mirror 2022/433; Crossref, FC 2023 Part I, pp. 252–269]
- `chainsafe2024delorean`: Outline (Thesis, Model "as in Delorean's use of CometBFT vote extensions", Related work); L2 Claim 2. [VERIFIED: GitHub API shows ChainSafe/Delorean-Protocol, "Our entry for HackFS 2024", created 2024-06-01. The README badge links BadBoiLabs/Delorean-Protocol, which redirects to the ChainSafe repository.]
- `rabin2006timelapse`: L2 (precedent for a committee publishing a per-period key at release time). [PARTLY VERIFIED: I read the Harvard DASH catalogue record (authors, title, "Harvard Computer Science Group Technical Report TR-22-06", 2006) only as the Kagi index returned it. DASH serves a bot check, so I did not open the record page or the PDF directly. L2 knew this paper from its abstract only.]
- `fairblock2026architecture`: L2 (closest system: condition-indexed keyshares, 2/3N+1 threshold). [VERIFIED: page fetched; it contains "a target FairyRing block height, but it can also be a price trigger, a zero-knowledge proof, or a specific contract call" and "currently 2/3N + 1".]
- `fairblock2026fairyring`: L2 (code evidence for vote extensions and slashing). [VERIFIED: GitHub API, Fairblock/fairyring, last push 2026-12-16]
- `bebel2022ferveo`: L2 (threshold decryption made a required step of block voting). [VERIFIED: mirror 2022/898; ePrint says Preprint]
- `dziembowski2024shutter`: L2 (Shutter: threshold Boneh–Franklin, per-epoch keys). [VERIFIED: mirror 2024/1981; ePrint says Preprint]
- `luhn2022removing`: L2 (2022 proposal that already slashes unprompted key-share release). [PARTLY VERIFIED: topic JSON fetched. The title, the date 2022-08-19 and the sentence "slash keypers for releasing their decryption key share unprompted, i.e., if there is no corresponding signed block header" are all confirmed. The forum shows only the username `jannikluhn` and no display name, so the author name "Jannik Luhn" is my inference from the username and from the Shutter paper's author list.]
- `and8822025anticollusion`: L2, L3 (proposer commitments for Shutter; keyper–proposer collusion left open). [VERIFIED: topic JSON, posted 2025-04-10 by "And882". This is a pseudonym, so the entry uses it as the author.]
- `vanwijk2026slashable`: L2 ("Nihilium": slashable early disclosure with chained conditions). [VERIFIED: topic JSON, Olaf van Wijk, 2026-03-10. The post names Nihilium.]
- `herold2026towards`: L1 (independent confirmation: identity = blockhash, post-quantum required, "we know of no threshold IBE scheme that meets our requirements"). This is prior design work the paper must cite. [VERIFIED: topic JSON, Gottfried Herold, 2026-09-18; the quoted sentence is in the first post.]
- `aryaethn2026reveal`: L1 ("Blind Simultaneous Release", a follow-up to topic 26040 for the accountability lane). [VERIFIED: reply 6 in topic 26040 links to topic 26169; topic JSON for 26169, display name "aryaethn" (username arianaraghi), 2026-10-22. The author is a pseudonym, used as given.]
- `elowsson2026lucid`: L2 (LUCID; its motivation says no scheme has "a credible path to quantum safety"). [VERIFIED: EIP page, Draft; authors Elowsson, Florentine, Ma; created 2026-03-04]
- `ethmagicians2026encrypt`: L2 (the call concluded that post-quantum solutions "are still not viable"). This is useful motivation. [VERIFIED: page fetched; its summary says "They concluded that PQ solutions are still not viable and will likely not be ready for years." L2 had only a snippet.]
- `ethsystems2026pattern`: L2 (evidence that Shutter ran on Gnosis Chain from 2024 to 2026). [VERIFIED: L2's copy of the file shows the title "Pattern: Threshold-Encrypted Mempool", last reviewed 2026-10-27; GitHub API confirms the ethsystems/map repository ("Institutional Privacy Map").]
- `penumbra2026flow`: L2 (flow encryption: ElGamal over decaf377, per-batch decryption). [VERIFIED for existence and content: the threshold-encryption and DKG pages say homomorphic ElGamal over decaf377, and a DKG run in ABCI++ vote extensions. The L2 claim "will not ship in Penumbra V1" did not appear in any page I fetched, so drop it or source it before the paper uses it.]
- `lux2026vaultvm`: L2 (per-node ML-KEM with t-of-n DEK shares). [VERIFIED that the page exists: LP-1350, "Vault VM", Draft, Lux Core Team. **Discrepancy:** the live page describes per-recipient ML-KEM capsules with "no node holding decryption capability". It also says threshold ML-KEM decapsulation "does not exist here". L2's description came from a Kagi excerpt and may be stale. Re-read the page before the paper cites it.]
- `cometbft2026abci`: Outline (Model: liveness coupled to CometBFT vote extensions; Evaluation plan). Named by term, not cited. Added as the specification for ExtendVote and VerifyVoteExtension. [VERIFIED: GitHub API, `spec/abci/abci++_methods.md` in cometbft/cometbft has sections "ExtendVote" and "VerifyVoteExtension".]
- `wu2026slashable`: Outline (Model: Accountability; Related work); L2; L3. Slashable secrecy for witness encryption over Ethereum finality. [VERIFIED: mirror 2026/2273; ePrint says Preprint]
- `kavousi2025homomorphic`: Outline (Construction B; Related work); L1 R6; L2. Lattice witness encryption with thresholdization "abstracted away". [VERIFIED: mirror 2025/443; Preprint]
- `kavousi2026auctions`: L1 ("Not read at all: … Kavousi's NIST WPEC 2026 slides"). [VERIFIED: PDF fetched from csrc.nist.gov: "Private Sealed-bid Auctions at Scale", Alireza Kavousi, WPEC 2026, 28 October 2026. The slides name joint work with Gurkan, Jovanovic, Novakovic and Seres.]
- `choudhuri2017fairness`: L2 (2024/1575 builds fair dishonest-majority MPC on blockchain release "following Choudhuri et al. 2017"). This anticipates Application 1. [VERIFIED: mirror 2017/1091; Crossref, CCS 2017, pp. 719–728]
- `cleve1986limits`: Outline (Applications 1, "avoids Cleve's impossibility"). Named, not cited. [VERIFIED: Crossref, STOC '86, pp. 364–369, author R. Cleve]

### Batched and threshold encryption for mempools

- `agarwal2025batched`: Outline (Related work, BTE line 2024/1575); L2 (outcome-valued batch labels; fair MPC through release). [VERIFIED: mirror 2024/1575; ePrint says CRYPTO 2025; Crossref, Part III, pp. 69–100]
- `agarwal2025timelock`: Outline (Related work; "read in full first"); L2. [VERIFIED: mirror 2025/2048; Preprint]
- `agarwal2026btx`: Outline (BTE line 2026/754); L2. [VERIFIED: mirror 2026/754; Preprint]
- `agarwal2026treebte`: Outline (BTE line 2026/2463, RLWE at 0.89 MB); L2. [VERIFIED: mirror 2026/2463; Preprint]
- `boneh2025batch`: Outline (Construction B route; Related work); L1 R3; L2. [VERIFIED: mirror 2025/1254; Preprint, with no venue in Crossref]
- `gong2026threshold`: L1 (unread; pairing threshold BIBE in the plain model, cited in BLT). [VERIFIED: mirror 2025/2103; Crossref, EUROCRYPT 2026 Part V, pp. 548–578]
- `xiong2025batched`: L1 (unread; lattice batched IBE in the plain model). [VERIFIED: mirror 2025/2158. **Author note:** BLT's bibliography cites "Saisi Xiong, Yijian Zhang, and Jie Chen". The ePrint record and the PDF list only Saisi Xiong and Jie Chen. The entry follows the ePrint record.]
- `cheng2026adaptively`: L1 R7 (epoch-based BIBE; open problem of one-round threshold lattice BIBE). [VERIFIED: mirror 2026/2919; Preprint]

### Lattice threshold IBE, trapdoors and threshold signatures

- `boudgoust2026threshold`: L1 R1 (closest existing post-quantum TIBE: 28.5 KB ciphertext, three rounds, trusted dealer). [VERIFIED: mirror 2026/021; Crossref, PKC 2026 Part I, pp. 38–69. **Author order:** the ePrint metadata lists Boudgoust, Lapiha, del Pino, Prest. The PDF and the Springer record list Boudgoust, del Pino, Lapiha, Prest; the entry uses the latter.]
- `amber2026parameters`: L1 (parameter script for 2026/021, not run). [VERIFIED: GitHub API; its description names the PKC 2026 paper]
- `lapiha2025lattice`: L1 R2 (first lattice TIBE with sizes essentially constant in T; superseded by R1). [VERIFIED: mirror 2025/1958, also paperbin; Crossref, ASIACRYPT 2025 Part III, pp. 461–494]
- `albrecht2025partial`: Outline (Construction B route); L1 R4. [VERIFIED: mirror 2025/367, also paperbin; Crossref, ASIACRYPT 2025 Part III, pp. 265–296]
- `bendlin2013share`: Outline (Construction B route); L1 R5. [VERIFIED: mirror 2013/419; Crossref, ACNS 2013, pp. 218–236]
- `gentry2008trapdoors`: Outline ("threshold GPV IBE"); L1. Named by term. [VERIFIED: mirror 2007/432 (the PDF title begins "How to Use a Short Basis:"); Crossref, STOC 2008, pp. 197–206]
- `micciancio2012trapdoors`: L1 R5 ("MP12 trapdoors"). [VERIFIED: mirror 2011/501; Crossref, EUROCRYPT 2012, pp. 700–718]
- `cash2010bonsai`: L1 R1 ("CHKP's random-oracle HIBE"), R3 ("CHKP-style"). [VERIFIED: mirror 2010/591; Crossref, EUROCRYPT 2010, pp. 523–552, and J. Cryptology 25(4), 2012 (the journal version is in `note`)]
- `agrawal2010efficient`: L1 R2 ("ABB-style"). [VERIFIED: Crossref, EUROCRYPT 2010, pp. 553–572. I found no ePrint copy in an ePrint search.]
- `boneh2007chosen`: L1 R1–R2 ("BCHK+ transform"). Named by term. [VERIFIED: Crossref, SIAM J. Comput. 36(5):1301–1328, issue dated January 2007]
- `ducas2014efficient`: L1 R7 (DLP14 IBE, 3,750 B ciphertext, a non-threshold reference point). [VERIFIED: mirror 2014/794; Crossref, ASIACRYPT 2014 Part II, pp. 22–41]
- `cam2026postquantum`: L1 R7 (ModFalcon-based IBE, 6,272 B). [VERIFIED: mirror 2025/2143; ePrint says Africacrypt 2026; Crossref, pp. 29–56]
- `esgin2024plover`: L1 R1–R2 ("Plover-style trapdoor", flooding). [VERIFIED: mirror 2024/401; Crossref, EUROCRYPT 2024 Part VII, pp. 316–345]
- `espitau2024flood`: L1 R7 (ENP24 DKG for Plover-shape keys; a candidate replacement for the trusted dealer). [VERIFIED: mirror 2024/959; Crossref, CRYPTO 2024 Part VII, pp. 425–458]
- `borin2026hermine`: L1 ("Hermine (the source of Vandermonde secret sharing)", unread; R1's robust variant uses it). [VERIFIED: identified from 2026/021's bibliography (ePrint 2026/419); mirror 2026/419; Crossref, ASIACRYPT 2026 Part VII, pp. 155–187]
- `jiang2026oriole`: L1 R3, R7. [VERIFIED: mirror 2026/793; Preprint]
- `waters2025preimage`: Outline ("Waters–Wee–Wu sampler"); L1 R3 (WWW24). [VERIFIED: mirror 2024/1401; Crossref, EUROCRYPT 2025 Part IV, pp. 3–33]
- `dottling2023laconic`: Outline and L1 R4 (ALLW's Remark 1 suggests elLWE "from [DKL+23]"). [VERIFIED: identified from ALLW's bibliography (paperbin text, entry DKL+23); mirror 2023/404; Crossref, EUROCRYPT 2023 Part III, pp. 417–446]
- `solberg2026pqwombat`: Outline ("the same tool PQ-WOMBAT uses"). [VERIFIED: ePrint search and abstract page, 2026/3366, Tomer Solberg, Preprint. It is not in the mirror, whose numbering ends near 2026/3345. I did not check the claim that PQ-WOMBAT uses elLWE.]
- `albrecht2021subtractive`: L1 (open problem 1, "subtractive sets [AL21]"). [VERIFIED: identified from ALLW's bibliography; mirror 2021/202; Crossref, CRYPTO 2021 Part II, pp. 519–548]
- `afshar2026silent`: L1 (listed as "2026/1547 (silent threshold encryption from lattices): abstract only"). [VERIFIED: mirror 2026/1547. **Title note:** the real title is "Silent Distributed Cryptography for DNFs and Threshold Policies from Lattices". L1's gloss matches 2026/1716 instead.]
- `champion2026silent`: L2 ("Silent threshold encryption from lattices (2026/1716): title only"). [VERIFIED: mirror 2026/1716; Preprint]
- `rathi2026identity`: L1 (arXiv 2602.04238, post-quantum identity-based TLS with threshold extraction; unread). [VERIFIED: arXiv abstract page, submitted 4 February 2026]

### Post-quantum KEMs, multi-recipient KEMs, threshold ML-KEM

- `nist2024fips203`: Outline (ML-KEM key generation from a 64-byte seed; "departs from FIPS 203"); L2; L5. [VERIFIED: paperbin copy of the standard; title page says "Published August 13, 2024", DOI 10.6028/NIST.FIPS.203]
- `nist2023fips203ipd`: L5 (EasyCrypt proved the August 2023 draft, not the final standard). [VERIFIED: Crossref DOI 10.6028/NIST.FIPS.203.ipd, dated 2023-08-24]
- `nist2015fips202`: Outline (SHAKE256 in the evaluation plan); L5. Named by term. [VERIFIED: Crossref DOI 10.6028/NIST.FIPS.202, "SHA-3 standard: permutation-based hash and extendable-output functions", 2015]
- `bos2018kyber`: L5 ("Bos et al. 2018 (Kyber)", the δ heuristic). [VERIFIED: mirror 2017/634; Crossref, EuroS&P 2018, pp. 353–367]
- `katsumata2020scalable`: Outline (multi-recipient KEM, "ASIACRYPT 2020, from memory"); L2 Claim 3 (128 B per recipient; single-message; no insider corruption). [VERIFIED: mirror 2020/1107; Crossref, ASIACRYPT 2020 Part I, pp. 289–320. The outline's from-memory citation is correct.]
- `monolythium2026lythiumseal`: Outline (closest prior work for Construction A); L2 Claim 1. [VERIFIED: GitHub API, monolythium/lythiumseal, created 2026-06-03; description "UNAUDITED, testnet only"]
- `ta2026threshold`: Outline (threshold ML-KEM through MPC, 2026/2220); L2. [VERIFIED: mirror 2026/2220; Preprint. The PDF spells the title "Optimisation"; the ePrint metadata spells it "Optimization".]
- `sedghighadikolaei2027ladon`: Outline (Ladon, S&P 2027); L2. [VERIFIED: the IEEE CSDL table of contents for SP 2027 (seen through the Kagi index) lists it at pp. 1814–1832. The co-author's publication page, which I fetched directly, confirms the title, authors and "May 2027". I recorded no DOI.]
- `enkom2026libq`: L2 (`lib-q-threshold-kem-lattice`). [VERIFIED: crates.io API, version 0.0.12, repository Enkom-Tech/libQ, "PROVISIONAL post-quantum lattice threshold KEM". docs.rs failed to build this version.]
- `brandao2026threshold`: Outline ("search the NIST threshold-call previews"); L3 item 17. [VERIFIED: PDF via doi.org, NIST IR 8214C, Brandão and Peralta, January 2026]
- `nist2026mptc`: L3 item 17 (the preview console: threshold lattice KEM entries, no timed-release entry). [VERIFIED: L3's saved copy of csrc.nist.gov/projects/threshold-cryptography/console, "Updated on 2026-11-04"]

### Accountability

- `boneh2024accountability`: Outline ("Boneh–Partap–Rotem … CRYPTO 2024, from memory"); L3 item 1. [VERIFIED: mirror 2023/1724; Crossref, CRYPTO 2024 Part VII, pp. 317–351. The outline's from-memory citation is correct.]
- `boneh2024traceable`: L3 item 2. [VERIFIED: mirror 2024/405; Crossref, CRYPTO 2024 Part V, pp. 221–256]
- `goyal2021traceable`: L3 item 3. [VERIFIED: mirror 2021/871; Crossref, CRYPTO 2021 Part III, pp. 718–747]
- `goyal2026traceable`: L3 item 4. [VERIFIED: mirror 2025/1980; Crossref, EUROCRYPT 2026 Part III, pp. 33–63]
- `das2026optimal`: L1 and L3 item 5. [VERIFIED: mirror 2025/2154; Crossref, EUROCRYPT 2026 Part V, pp. 486–516. L1 calls it "lattice threshold traitor tracing"; I did not check whether it is lattice-based.]
- `canard2026lattice`: L1 (unread; lattice threshold traitor tracing with public tracing). [VERIFIED: mirror 2026/1965; the ePrint record says SAC 2026. Crossref has no record yet, so there are no pages or DOI.]
- `bhattacharyya2025cca`: L3 item 18. [VERIFIED: mirror 2025/341; Crossref, CCS 2025, pp. 2324–2338]
- `bormet2025traceable`: L3 item 18. [VERIFIED: mirror 2025/342; Crossref, ASIACRYPT 2025 Part VI, pp. 471–505]
- `li2025accountable`: L3 item 18 ("IEEE TIFS 2024"). [VERIFIED: mirror 2023/1519; Crossref, IEEE TIFS vol. 20, pp. 620–635, 2025. The DOI carries a 2024 code, but the volume is 2025.]
- `dziembowski2023individual`: L3 item 6. [VERIFIED: mirror 2023/88.pdf; Crossref, CRYPTO 2023 Part II, pp. 547–579]
- `dziembowski2024snitching`: L3 item 7 (the formal version of the outline's "colluders must exchange shares" claim). [VERIFIED: mirror 2024/1610; Crossref, CCS 2024, pp. 840–853]
- `bormet2025strong`: L3 item 8. [VERIFIED: mirror 2025/1119; Crossref, CRYPTO 2025 Part IV, pp. 295–327]
- `chiang2024detecting`: L3 item 9. [VERIFIED: mirror 2024/794; Preprint]
- `fuchsbauer2026individual`: L3 item 10. [VERIFIED: mirror 2026/2418; Preprint]
- `kelkar2025omerta`: L3 item 11 (smart collusion; the retaliation-deposit bound). [VERIFIED: mirror 2025/1582; Crossref, CCS 2025, pp. 3505–3519]
- `gong2025disincentivize`: L3 item 12. [VERIFIED: mirror 2025/446; Crossref, EUROCRYPT 2025 Part V, pp. 34–64]
- `gong2024merrier`: L3 item 12. [VERIFIED: Crossref, IEEE S&P 2024, pp. 4348–4366]
- `gong2025note`: L3 item 12. [VERIFIED: mirror 2025/2024; Preprint]
- `kelkar2024complete`: L3 item 13 (ASIC and SGX hash rates). [VERIFIED: mirror 2023/44.pdf; Crossref, CCS 2024, pp. 2415–2429]
- `dantona2026spock`: L3 item 18. [VERIFIED: mirror 2026/738; Crossref, ASIACRYPT 2026 Part II, pp. 548–569]
- `canetti2025deniable`: L3 item 18. [VERIFIED: mirror 2025/525; Crossref, TCC 2025 Part II, pp. 399–427]
- `kiayias2015traitor`: L3 item 15. [VERIFIED: Crossref, CCS 2015, pp. 231–242]
- `miller2015nonoutsourceable`: L3 item 18 (from memory in L3). [VERIFIED: Crossref, CCS 2015, pp. 680–691]
- `dong2017betrayal`: L3 §5 ("Dong et al. counter-collusion contracts (CCS 2017, from memory)"). [VERIFIED: mirror 2018/489; Crossref DOI 10.1145/3133956.3134032, CCS 2017, pp. 211–227]
- `daian2018darkdaos`: L3 item 18 (from memory in L3). [VERIFIED: the hackingdistributed.com host did not answer; the Wayback copy of the post shows the title "On-Chain Vote Buying and the Rise of Dark DAOs" and the authors Philip Daian, Tyler Kell, Ian Miers, Ari Juels. The date comes from the URL path (2018/07/02).]
- `shamir1979share`: Outline (Shamir sharing in Construction A); L2; L4. Named by term. [VERIFIED: Crossref, CACM 22(11):612–613]

### Fujisaki–Okamoto, Kyber and ML-KEM proofs, machine-checked cryptography

- `hofheinz2017modular`: L5 (HHK bound, δ definition). [VERIFIED: mirror 2017/604; Crossref, TCC 2017 Part I, pp. 341–371]
- `hovelmanns2020generic`: L5 ("HKSU's FO (QROM)", verified by Unruh). [VERIFIED: mirror 2018/928; Crossref, PKC 2020 Part II, pp. 389–422]
- `unruh2020postquantum`: L5 (qRHL verification of HKSU's FO). [VERIFIED: mirror 2020/962; Crossref, ASIACRYPT 2020 Part I, pp. 321–352]
- `unruh2017qrhltool`: L5 (qrhl-tool). [VERIFIED: GitHub API, dominique-unruh/qrhl-tool]
- `barbosa2023security`: L5 (unread). [VERIFIED: mirror 2023/755; Preprint]
- `maram2023postquantum`: L5 ("Maram–Xagawa (Kyber FO, QROM)", unread). [VERIFIED: identified by ePrint search; mirror 2022/1696; Crossref, PKC 2023 Part I, pp. 3–35]
- `almeida2024formally`: L5 (the EasyCrypt IND-CCA proof of ML-KEM that the paper cites to discharge its KEM assumption). [VERIFIED: mirror 2024/843, also paperbin; Crossref, CRYPTO 2024 Part II, pp. 384–421]
- `formosa2026libjade`: L5 (where the EasyCrypt development moved). [VERIFIED: GitHub API; formosa-crypto/formosa-mlkem says "Moved to formosa-crypto/formosa-libjade". The claim that libjade's specification "is a transcription of FIPS-203" is not checked.]
- `kreuzer2024verification`: L5 (paper behind the AFP Kyber entries; file `kreuzer-kyber-correctness-security-isabelle-2023-087.txt` in L5's folder). [VERIFIED: mirror 2023/087; Crossref, CSF 2024, pp. 511–526]
- `kreuzer2023delta`: L5 (δ-correctness and NTT; file `kreuzer-kyber-delta-correctness-ntt-isabelle-2023-027.txt`). [VERIFIED: mirror 2023/027; Preprint]
- `kreuzer2022kyber`: L5 (AFP CRYSTALS-Kyber). [VERIFIED: AFP entry page and its BibTeX, September 2022]
- `kreuzer2023kybersecurity`: L5 (AFP CRYSTALS-Kyber_Security, `concrete_security_kyber`). [VERIFIED: AFP entry page and its BibTeX, December 2023]
- `heidler2025formalization`: L5 ("Kreuzer's thesis (TUM 2025)"). [VERIFIED: title page in L5's copy and the mediaTUM record 1768293: Katharina Beate Heidler, submitted 2025-02-06, accepted 2025-04-24. The thesis author is the same person as the AFP's Katharina Kreuzer.]
- `kreuzer2025oneway`: L5 (Oneway2Hiding). [VERIFIED: AFP BibTeX, "Katharina Kreuzer and Dominique Unruh", June 2025. L5 wrote "Heidler and Unruh"; the AFP lists Kreuzer.]
- `unruh2025compressed`: L5 (Compressed_Oracles). [VERIFIED: AFP BibTeX, December 2025]
- `basin2020crypthol`: L4, L5 (the CryptHOL framework the games are written in). Named by term. [VERIFIED: mirror 2017/753; Crossref, J. Cryptology 33(2):494–566, 2020]
- `lochbihler2017crypthol`: L4, L5 (AFP CryptHOL). [VERIFIED: AFP BibTeX, May 2017]
- `lochbihler2017gamebased`: L4 (`prf` locale from `Pseudo_Random_Function.thy`), L5 (IND-CPA/IND-CCA2 for PKE). [VERIFIED: AFP BibTeX, May 2017]
- `aspinall2019mpc`: L4 ("Multi_Party_Computation has only 2-party additive sharing"). [VERIFIED: AFP BibTeX, Aspinall and Butler, May 2019]
- `thiemann2016interpolation`: L4 ("Polynomial_Interpolation … could carry" Shamir sharing). [VERIFIED: AFP BibTeX, Thiemann and Yamada, January 2016]
- `isabelle2026release`: L4 (the proof assistant release used). [VERIFIED: isabelle.in.tum.de says "Now available: Isabelle2026 (October 2026)"]

### QROM proofs of FO and their mechanization (L7)

- `jiang2019tighter`: L7 (JZM Theorem 1: the QROM proof of FO⊥̸_m with PRF rejection that L7's plan follows). [VERIFIED: mirror 2019/134; Crossref, PQCrypto 2019, pp. 227–248]
- `jiang2018indcca`: L7 §1.4 (superseded by 2019/134). [VERIFIED: mirror 2017/1096; Crossref, CRYPTO 2018 Part III, pp. 96–125]
- `bindel2019tighter`: L7 (BHH+19: needs ε-injectivity). [VERIFIED: mirror 2019/590; Crossref, TCC 2019 Part II, pp. 61–90]
- `hovelmanns2022failing`: L7 (HHM 2022/365: eQROM route, a second-phase target). [VERIFIED: mirror 2022/365; Crossref, ASIACRYPT 2022 Part IV, pp. 414–443]
- `grubbs2022anonymous`: L7 §1.4 (round-3 Kyber transform, not FIPS 203). [VERIFIED: mirror 2021/708; Crossref, EUROCRYPT 2022 Part III, pp. 402–432]
- `duman2021faster`: L7 D4 (multi-user follow-up through prefix hashing). [VERIFIED: mirror 2021/1351; Crossref, CCS 2021, pp. 2722–2737]
- `hovelmanns2025treating`: L7 §5 (snippet only). [VERIFIED: mirror 2025/062; ePrint says PQCrypto 2025; Crossref, pp. 325–350. I did not fetch the volume's editors.]
- `ge2025average`: L7 D3 (FO under average-case δ; "may allow" FIPS 203's average-case number). [VERIFIED: mirror 2025/1641; the ePrint record says PKC 2027, and Crossref has no record yet]
- `ge2024measure`: L7 §5 (snippet only). [VERIFIED: mirror 2024/777; Preprint]
- `ambainis2019semiclassical`: L7 (AHU semi-classical O2H, Theorems 1 and 2, Corollary 1). [VERIFIED: mirror 2018/904; Crossref, CRYPTO 2019 Part II, pp. 269–295]
- `zhandry2019record`: L7 ("Zhandry's compressed oracle", formalized in the AFP's Compressed_Oracles). Named by term. [VERIFIED: mirror 2018/276; Crossref, CRYPTO 2019 Part II, pp. 239–268]
- `ambainis2014quantum`: L7 Q6b (ARU Lemma 37, by way of HKSU Lemma 2.9). [VERIFIED: mirror 2014/296; Crossref, FOCS 2014, pp. 474–483]
- `hulsing2016mitigating`: L7 Q6b (HRS Lemma 3). [VERIFIED: mirror 2015/1256; Crossref, PKC 2016 Part I, pp. 387–416]
- `unruh2019qrhl`: L7 ("Unruh's POPL 2019 qRHL paper"). [VERIFIED: Crossref, PACMPL 3(POPL), doi 10.1145/3290346]
- `unruh2026developing`: L7 (qrhl-tool is not foundational; Unruh's claim that EasyPQC's implementation is unsound). [VERIFIED: L7's copy of the PDF: ITP 2026, LIPIcs, article 2, pp. 2:1–2:18, editors Komendantskaya and Nipkow, DOI 10.4230/LIPIcs.ITP.2026.2. L7 gives the LIPIcs volume as 382; I did not verify the number, so it is omitted.]
- `unruh2025hksu`: L7 (the mechanized HKSU FO). [VERIFIED: L7's saved GitHub metadata for dominique-unruh/hksu-verification, last push 2025-07-03]
- `heidler2025oneway`: L7 ("Heidler–Unruh CPP 2025", the paper behind the AFP O2H entry). [VERIFIED: Crossref, CPP 2025, pp. 243–256. The authors are listed as Katharina Heidler and Dominique Unruh, while the AFP entry `kreuzer2025oneway` lists Kreuzer and Unruh.]
- `barbosa2021easypqc`: L7 §1.3. [VERIFIED: mirror 2021/1253; Crossref, CCS 2021, pp. 2564–2586]
- `blanchet2024postquantum`: L7 §1.3 ("CryptoVerif, post-quantum sound … CSF 2024", known from a manual snippet). [VERIFIED: Crossref, CSF 2024, pp. 543–556]
- `cremers2022logic`: L7 §1.3 (PQ-Squirrel). [VERIFIED: mirror 2022/401; Crossref, IEEE S&P 2022, pp. 125–141]
- `caballero2021complex`: L7 §1.2 (Complex_Bounded_Operators). [VERIFIED: AFP BibTeX, September 2021]
- `unruh2024tensor`: L7 §1.2 (Hilbert_Space_Tensor_Product). [VERIFIED: AFP BibTeX, September 2024]
- `unruh2021registers`: L7 §1.2 (Registers). [VERIFIED: AFP BibTeX, October 2021]
- `unruh2025kraus`: L7 §1.2 (Kraus_Maps). [VERIFIED: AFP BibTeX, June 2025]
- `liu2019qhl`: L7 §1.2 (QHLProver; judged not useful). [VERIFIED: AFP BibTeX, March 2019]
- `bordg2020dirac`: L7 §1.2 (Isabelle_Marries_Dirac; judged not useful). [VERIFIED: AFP BibTeX, November 2020]

### Cited by the L6 audit

L6 (`L6-wibe-audit/audit.md`, not `report.md`) audits ember's workshop code, which the paper will not cite. The papers it uses to judge that code bear on Construction B, so they are included here.

- `hwang2026threshold`: L6 §5 ("the sound reference for this design": threshold Regev PKE with non-interactive decryption that needs no knowledge of the decryptor set, polynomial q, adaptive Hint-MLWE). This is directly relevant to L1's open problem 1. [VERIFIED: mirror 2026/1585; Preprint]
- `kim2023hintmlwe`: L6 (2023/623), and L1 (the Hint-MLWE and Hint-RLWE assumptions behind 2026/021 and Lapiha–Prest). [VERIFIED: mirror 2023/623; Crossref, CRYPTO 2023 Part V, pp. 549–580]
- `arzaki2026sec`: L6 (everywhere-short sharing; at n = 60 the privacy threshold is 6). [VERIFIED: mirror 2026/2841; Preprint]
- `albrecht2026estimator`: L6 (Core-SVP estimates done by hand with the lattice-estimator's method); needed for Construction B parameters. [VERIFIED: GitHub API, malb/lattice-estimator; the README says it is "maintained by Martin Albrecht" and lists contributors, hence "and others"]
- `albrecht2015concrete`: the citation the lattice-estimator README asks users to give. [VERIFIED: the README's text and Crossref, J. Math. Cryptol. 9(3):169–203, 2015]

L6 also cites `dottling2023laconic` (elLWE, Def. 5 and Thm 3), `espitau2024flood` and `nist2024fips203`, which are listed above. It cites ePrint 2026/1289 (Biasioli et al., "A Toolkit for Succinct Lattice-Based Zero Knowledge Proofs", CCS 2026) only as the paper the workshop's LNP-Lite code follows, and does not read it. That paper has no entry. L6 names the "Core-SVP" method without a source; if the paper uses it, cite its origin, which I did not add.

L7 also cites `hovelmanns2020generic` (HKSU), `unruh2020postquantum`, `unruh2017qrhltool`, `barbosa2023security`, `maram2023postquantum`, `almeida2024formally`, `heidler2025formalization`, `kreuzer2025oneway`, `unruh2025compressed`, `gentry2008trapdoors` (as "GPV08 IBE", an EasyPQC case study), `bos2018kyber` and `nist2024fips203`, which are listed above.

### Active honest-majority MPC, packed secret sharing, and dealer-free ML-KEM DKG (L9 and carbon-tmlkem)

- `franklin1992communication`: L9 and `carbon-tmlkem` (packed / ramp Shamir secret sharing paying privacy threshold vs liveness). [VERIFIED: ACM DL metadata via Kagi index, STOC '92, pp. 699–710, DOI 10.1145/129712.129780]
- `guruswami1999improved`: L9 and `carbon-tmlkem` (Guruswami–Sudan bivariate multiplicity list decoding beyond half the minimum distance at release). [VERIFIED: IEEE Xplore / DOI metadata via Kagi index, IEEE Trans. Inf. Theory 45(6):1757–1767, September 1999, DOI 10.1109/18.782097]
- `chida2018fast`: `carbon-tmlkem` (honest-majority malicious Shamir MPC over an extension ring/field). [VERIFIED: mirror 2018/570; Crossref, CRYPTO 2018 Part III, pp. 34–64, DOI 10.1007/978-3-319-96878-0_2, editors Shacham and Boldyreva; also J. Cryptology 2023, DOI 10.1007/s00145-023-09453-7]
- `goyal2019communication`: `carbon-tmlkem` (identifiable fault localization, dispute control, and player elimination for `t < n/3`). [VERIFIED: mirror 2019/646; Crossref, CRYPTO 2019 Part II, pp. 85–114, DOI 10.1007/978-3-030-26951-7_4, editors Boldyreva and Micciancio]
- `goyal2020malicious`: `carbon-tmlkem` (sublinear `O(sqrt(M))` inner-product verification of multiplication / squaring gates via `De-Linearization`, `Dimension-Reduction`, and `Randomization`). [VERIFIED: mirror 2020/134; ePrint note records merge with 2020/189 into CRYPTO 2020 Part II ("Guaranteed Output Delivery Comes Free in Honest Majority MPC", editors Micciancio and Ristenpart, pp. 618–646, DOI 10.1007/978-3-030-56880-1_22)]
- `rotaru2022actively`: L9 and `carbon-tmlkem` (odd-prime square-and-open bit generation and `CBD_2` centered binomial distributed key generation). [VERIFIED: mirror 2019/1300; Springer metadata via Kagi index, J. Cryptology 35(1), article 5, 2022, DOI 10.1007/s00145-021-09416-w, plus 2026 correction DOI 10.1007/s00145-026-09574-9]
- `goyal2022sharing`: `carbon-tmlkem` (linear sharing transformations and multiplication-friendly packed secret sharing). [VERIFIED: mirror 2022/831; Crossref and Springer book metadata, CRYPTO 2022 Part IV, editors Dodis and Shrimpton, pp. 3–32, DOI 10.1007/978-3-031-15985-5_1]
- `escudero2022turbopack`: `carbon-tmlkem` (packed Shamir king-based degree reduction with single-evaluation dissemination and malicious verification). [VERIFIED: mirror 2022/1316; Crossref, CCS 2022, pp. 951–964, DOI 10.1145/3548606.3560633]
- `escudero2023superpack`: `carbon-tmlkem` (suboptimal-corruption packed MPC context). [VERIFIED: mirror 2023/307; Crossref and Springer book metadata, EUROCRYPT 2023 Part II, editors Hazay and Stam, pp. 220–250, DOI 10.1007/978-3-031-30617-4_8]
- `bootland2025threshold`: L9 and `carbon-tmlkem` (active threshold FHE/LWE DKG components, Reed–Solomon syndrome decoding, odd-prime square-root bits, and cross-committee `ReShare` Fig. 86). [VERIFIED: mirror 2025/699, Version 0.1, April 17, 2025]
- `baum2026more`: `carbon-tmlkem` (Player Elimination in Parallel `PEiP` for packed / suboptimal-threshold honest-majority MPC). [VERIFIED: mirror 2026/3231, Preprint]
- `buchman2018latest`: L12 and `carbon-tmlkem` (Tendermint consensus Algorithm 1 lines 22–41 & 49–54 showing honest precommit re-locking across rounds of one height, motivating certificate-bound `(h + 1)` vote-extension release). [VERIFIED: PDF text of arXiv:1807.04938v3, dated 22 Nov 2019]

### Threshold IBE proof, NTRU fatigue, and constant-time Gaussian convolution (carbon-c1)

- `katsumata2016partitioning`: `carbon-c1` (Lemma 1 Gaussian noise rerandomization underlying Adaptive Hint-MLWE in Hwang et al. 2026/1585 Theorem 1). [VERIFIED: mirror 2016/843 §3.2 Lemma 1, and bibliography entry [30] of mirror 2026/021: ASIACRYPT 2016 Part II, LNCS 10032, pp. 682–712, editors Cheon and Takagi]
- `micciancio2017gaussian`: `carbon-c1` (constant-time pure-integer discrete Gaussian digit-convolution over a smooth base CDT in `pqtr-c1`). [VERIFIED: mirror 2017/259 §3 Lemma 3.4 & Theorem 2.1, CRYPTO 2017 Part II, LNCS 10402, pp. 455–485]
- `ducas2021ntru`: `carbon-c1` (concrete NTRU fatigue point `q ≈ 0.004 * sigma^2 * n^2.484` showing dense-secret ModNTRU `[I_k | H_2(id)]` sits 7.8–8.3 bits below the overstretched regime). [VERIFIED: mirror 2021/999 Abstract & §1, and bibliography entry [22] of mirror 2026/021: ASIACRYPT 2021 Part IV, LNCS 13093, pp. 3–32, editors Tibouchi and Wang]

## Citations I could not turn into an entry

- L4 §7: "the separations for receiver selective opening suggest no generic proof exists". L4 says this is from its own memory and names no paper. If the paper keeps the sentence it needs a source. A search for receiver selective-opening separations is the next step.
- L2 names Aptos AIP-144, Sui Seal, Lit and TACo only in "What I did not read", with no reading. They get no entry until someone reads them; the AIP-144 URL is in L2's search log.
- L2 cites "Shutter API conditional release" and "Nillion's planned 2027 slashing" only through Wu 2026/2273 §1.3. Cite Wu for these, or find the primary sources.
- L2 mentions "Willow", the platform of Tree-BTE's RLWE prototype. That is not a citation in its own right.
- L7 names several things from search snippets only: the EasyCrypt-KEMs repository (sandbox-quantum), a thesis proposal by Quang Dao, and a Helsinki thesis on ML-KEM in the QROM (handle 10138/594617). None of them has been read, so none has an entry. L7 also mentions the "Kyber scripts" behind FIPS 203's δ value; cite them through Bos et al. or FIPS 203 §3.2.
- L1 lists 2025/872 (del Pino and Niot, "Finally! A Compact Lattice-Based Threshold Signature", PKC 2025) and 2026/2053 (Frolov, Partap, Resnick, Tas, "Weighted Batch Threshold Encryption with Efficient DKG") as fetched from the mirror. The report text cites neither, so neither has an entry. 2026/2053 looks relevant to the BTE paragraph if someone reads it.

## Things the authors should fix in the outline or reports

1. The drand sentence should quote the documentation: "no widespread quantum-resistant schemes exist for threshold identity-based encryption".
2. McFly appeared at FC 2023, and 2024/1575 at CRYPTO 2025. The Related-work table gives ePrint numbers only.
3. The 2026/021 author order is Boudgoust, del Pino, Lapiha, Prest.
4. 2026/1547 is not "silent threshold encryption from lattices"; that title belongs to 2026/1716.
5. Penumbra "will not ship in V1" and the Lux LP-1350 description both need re-reading against the live pages (see their notes above).
6. Delorean is in the ChainSafe GitHub organization. Calling it ChainSafe's is right.

Scratch files (fetch scripts, ePrint and Crossref outputs, fetched pages) are in `<scratch>`.

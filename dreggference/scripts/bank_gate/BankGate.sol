// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.30;

// One local epoch-zero deployment. The genesis validator, program history
// and pool identity are receiver policy. No external publisher key.
interface ICert {
    function verify(bytes32, uint64, bytes calldata) external view returns (bool);
    function shredVersionLE() external view returns (bytes2);
}

interface IFooter {
    function verify(bytes32, uint64, uint16, bytes calldata) external view returns (bytes32, bytes32, uint64);
}

interface IXof {
    function chunk(bytes calldata, uint64) external view returns (bytes32);
    function compress(bytes32, bytes calldata, uint64, uint32, uint32) external view returns (bytes32);
    function expand(bytes32, bytes calldata, uint32, uint32) external view returns (bytes memory);
    function digest(bytes calldata) external view returns (bytes memory);
}

interface IBook {
    function body(bytes32, bytes32) external view returns (bytes32);
    function xof() external view returns (address);
    function known(bytes32, bytes32) external view returns (bool);
}

interface IOrigin {
    function pin(bytes32) external view returns (bytes32);
    function program() external view returns (bytes32);
    function genesis() external view returns (bytes32);
    function target() external view returns (bytes32);
    function publish(bytes32) external;
}

contract BankGate {
    bool public immutable pathMode;
    mapping(bytes32 => bool) private provedCode;
    mapping(bytes32 => bool) private provedPath;
    event Repriced(bytes vector);
    address public immutable receiver;
    mapping(uint64 => bytes32) public checkedBlock;
    ICert immutable cert;
    IFooter immutable footer;
    IXof immutable xof;
    IBook immutable book;
    bytes32 public immutable genesis;
    bytes32 public immutable program;
    bytes32 public immutable scope;
    bytes32 public immutable approvedBody;
    bytes32 public immutable programData;
    bytes32 constant LOADER = 0x02a8f6914e88a1b0e210153ef763ae2b00c2b93d16c124d2c0537a1004800000;
    uint16 immutable version;
    bytes32 constant CLOCK = 0x06a7d51718c774c928566398691d5eb68b5eb8a39b4b6d5c73555b2100000000;
    bytes32 constant SYSVAR = 0x06a7d5171875f729c73d93408f216120067ed88c76e08c287fc1946000000000;

    struct Image {
        bytes32 prior;
        bytes32 current;
    }
    mapping(bytes32 => mapping(bytes32 => Image)) private images;
    mapping(bytes32 => uint64) public executionTime;
    event Checked(bytes32 indexed bank, uint64 indexed slot, bytes32 blockId, uint64 time, uint256 rows);
    event Bound(bytes32 indexed bank, bytes32 indexed intent, bytes32 leaf);

    constructor(
        ICert c,
        IFooter f,
        IXof x,
        IBook b,
        bytes32 network,
        bytes32 programId,
        bytes32 target,
        bytes32 bodyPin,
        address destination,
        bool usePath
    ) {
        pathMode = usePath;
        require(!usePath || bodyPin != 0);
        require(destination != address(0));
        receiver = destination;
        cert = c;
        footer = f;
        xof = x;
        book = b;
        genesis = network;
        program = programId;
        scope = target;
        approvedBody = bodyPin;
        require(b.xof() == address(x) && network != 0 && programId != 0);
        programData = derive(abi.encodePacked(programId), LOADER);
        bytes32 pool = derive(abi.encodePacked("JSP2SOL1", network, hex"01"), programId);
        require(target == keccak256(abi.encodePacked("DRGPOOL5/SCOPE/v1", programId, network, pool)), "tier scope");
        uint16 v = uint16(c.shredVersionLE());
        version = (v << 8) | (v >> 8);
    }

    function le64(uint64 x) internal pure returns (uint64) {
        x = (x & 0x00ff00ff00ff00ff) << 8 | (x & 0xff00ff00ff00ff00) >> 8;
        x = (x & 0x0000ffff0000ffff) << 16 | (x & 0xffff0000ffff0000) >> 16;
        return (x << 32) | (x >> 32);
    }

    // Convert each u16 from little endian. Two independent groups of
    // eight 32-bit lanes hold x + 65536 + new - old without borrowing.
    function endian(uint256 x) internal pure returns (uint256) {
        uint256 m = type(uint256).max / 257;
        return ((x & m) << 8) | ((x >> 8) & m);
    }

    function mix(bytes memory state, bytes calldata prev, bytes calldata next) private pure {
        uint256 mask = type(uint256).max / 65537;
        uint256 bias = (mask / 65535) << 16;
        for (uint256 i; i < 2048; i += 32) {
            uint256 a;
            uint256 b;
            uint256 x;
            assembly ("memory-safe") {
                a := calldataload(add(prev.offset, i))
                b := calldataload(add(next.offset, i))
                x := mload(add(add(state, 32), i))
            }
            a = endian(a);
            b = endian(b);
            x = endian(x);
            uint256 lo = (((x & mask) + bias + (b & mask)) - (a & mask)) & mask;
            uint256 hi = ((((x >> 16) & mask) + bias + ((b >> 16) & mask)) - ((a >> 16) & mask)) & mask;
            x = endian(lo | (hi << 16));
            assembly ("memory-safe") { mstore(add(add(state, 32), i), x) }
        }
    }

    function checkedImage(bytes32 key, bytes calldata raw) private view returns (bytes32) {
        bytes32 d = keccak256(raw);
        if (d == keccak256(new bytes(2048))) return bytes32(0);
        require(d != 0 && ((key == programData && provedCode[d]) || book.known(key, d)), "unknown image");
        return d;
    }

    function small(bytes memory serialized) private view returns (bytes32) {
        bytes memory digest = xof.digest(serialized);
        require(digest.length == 2048);
        return keccak256(digest);
    }

    // edge = parent inner hash, 2048-byte parent vector, child signature
    // count (LE64), then strictly sorted (key,old XOF,new XOF) triples.
    function admit(
        bytes32 blockId,
        uint64 slot,
        bytes calldata vote,
        bytes calldata opening,
        bytes calldata edge,
        bytes calldata clocks
    ) external {
        require(slot > 0 && slot < 128 && cert.verify(blockId, slot, vote), "cert");
        require(checkedBlock[slot] == 0 && blockId != 0, "slot already used");
        checkedBlock[slot] = blockId;
        (bytes32 bank, bytes32 last, uint64 frozen) = footer.verify(blockId, slot, version, opening);
        this.verifyState(bank, last, edge);
        // Only real Clock images in the authenticated change set may
        // supply the time. Transactions see the parent timestamp.
        require(clocks.length == 96, "clocks");
        Image memory clock = images[bank][CLOCK];
        require(
            clock.prior == small(abi.encodePacked(clocks[:48], hex"00", SYSVAR, CLOCK))
                && clock.current == small(abi.encodePacked(clocks[48:], hex"00", SYSVAR, CLOCK)),
            "clock image"
        );
        require(
            le64(uint64(bytes8(clocks[8:16]))) == slot - 1 && le64(uint64(bytes8(clocks[56:64]))) == slot, "clock slots"
        );
        uint64 t = le64(uint64(bytes8(clocks[40:48])));
        require(t > 0 && t <= frozen && frozen < 1 << 63 && le64(uint64(bytes8(clocks[88:96]))) == frozen, "clock");
        // Only the explicitly selected Run7 control delegates deployment
        // history to the external operator. The default Run10 policy pins it.
        if (approvedBody != 0) requireDeployment(bank);
        executionTime[bank] = t;
        emit Checked(bank, slot, blockId, t, (edge.length - 2088) / 4128);
    }

    function verifyState(bytes32 bank, bytes32 last, bytes calldata edge) external {
        require(msg.sender == address(this), "self");
        require(bank != 0 && executionTime[bank] == 0, "bank");
        require(edge.length > 2088 && (edge.length - 2088) % 4128 == 0 && edge.length <= 2088 + 32 * 4128, "edge");
        bytes memory state = edge[32:2080];
        bytes32 parent = sha256(edge[:2080]);
        bytes32 previous;
        for (uint256 p = 2088; p < edge.length; p += 4128) {
            bytes32 key = bytes32(edge[p:p + 32]);
            require(key > previous, "row order");
            previous = key;
            bytes calldata a = edge[p + 32:p + 2080];
            bytes calldata b = edge[p + 2080:p + 4128];
            bytes32 oldHash = checkedImage(key, a);
            bytes32 newHash = checkedImage(key, b);
            require(oldHash != newHash, "identity");
            if (newHash != 0) images[bank][key] = Image(oldHash, newHash);
            mix(state, a, b);
        }
        bytes32 inner = sha256(abi.encodePacked(parent, edge[2080:2088], last));
        require(sha256(abi.encodePacked(inner, state)) == bank, "bank hash");
    }

    // Receiver pins the complete ProgramData body independent of rent.
    function requireDeployment(bytes32 bank) private view {
        bytes32 programHash = images[bank][program].current;
        bytes32 dataHash = images[bank][programData].current;
        bytes32 targetBody = sha256(
            abi.encodePacked(
                "DRGIMG01",
                sha256(abi.encodePacked(hex"02000000", programData, hex"01", LOADER, program)),
                sha256(""),
                sha256("")
            )
        );
        require(programHash != 0 && book.body(program, programHash) == targetBody, "loader");
        require(
            dataHash != 0 && (pathMode ? provedCode[dataHash] : book.body(programData, dataHash) == approvedBody),
            "program bytes"
        );
    }

    bytes32 constant IV = hex"67e6096a85ae67bb72f36e3c3af54fa57f520e518c68059babd9831f19cde05b";

    function root(bytes memory head, bytes calldata siblings) private view returns (bytes memory) {
        bytes32 cv = xof.chunk(head, 0);
        for (uint256 off; off < siblings.length - 32; off += 32) {
            cv = xof.compress(IV, abi.encodePacked(cv, siblings[off:off + 32]), 0, 64, 4);
        }
        return xof.expand(IV, abi.encodePacked(cv, siblings[siblings.length - 32:]), 64, 4);
    }

    // Fixed 2,382,462-byte ProgramData profile. Siblings lie in the
    // unchanged right subtrees at offsets 1, 2, 4,...,2048 chunks.
    // The zero-balance image is an enrollment string, never a live row.
    function reprice(bytes calldata head, bytes calldata siblings) external {
        require(pathMode && head.length == 1024 && siblings.length == 384 && bytes8(head[:8]) != 0, "shape");
        bytes32 id = keccak256(bytes.concat(head[8:], siblings));
        if (!provedPath[id]) {
            bytes memory zero = bytes.concat(new bytes(8), head[8:]);
            require(bytes32(root(zero, siblings)) == approvedBody, "unapproved path");
            provedPath[id] = true;
        }
        bytes memory vector = root(head, siblings);
        require(vector.length == 2048);
        provedCode[keccak256(vector)] = true;
        emit Repriced(vector);
    }

    // The canonical outcome address is the first bump whose digest does
    // not decompress as an Edwards point. Test square status of (y²-1)
    // times (d*y²+1) rather than dividing in Fp.
    uint256 constant P = (1 << 255) - 19;
    uint256 constant D = 37095705934669439343138083508754565189542113879843219016388785533085940283555;

    function onCurve(bytes32 encoded) internal view returns (bool) {
        uint256 y = uint256(le64(uint64(uint256(encoded) >> 192))) | uint256(le64(uint64(uint256(encoded) >> 128)))
            << 64 | uint256(le64(uint64(uint256(encoded) >> 64))) << 128 | uint256(le64(uint64(uint256(encoded))))
            << 192;
        y &= (1 << 255) - 1;
        uint256 yy = mulmod(y, y, P);
        uint256 num = addmod(yy, P - 1, P);
        uint256 den = addmod(mulmod(D, yy, P), 1, P);
        if (num == 0) return true;
        if (den == 0) return false;
        (bool ok, bytes memory data) =
            address(5)
                .staticcall(abi.encode(uint256(32), uint256(32), uint256(32), mulmod(num, den, P), (P - 1) / 2, P));
        require(ok && data.length == 32, "modexp");
        return uint256(bytes32(data)) == 1;
    }

    function outcome(bytes32 intent) public view returns (bytes32) {
        return derive(abi.encodePacked("JSP2REV1", intent), program);
    }

    function derive(bytes memory seed, bytes32 owner) internal view returns (bytes32) {
        for (uint256 i = 256; i > 0; --i) {
            bytes32 key = sha256(abi.encodePacked(seed, uint8(i - 1), owner, "ProgramDerivedAddress"));
            if (!onCurve(key)) return key;
        }
        revert("no PDA");
    }

    // The existing origin verifies the full terms against the escrow
    // and enforces the time/payee branch before consuming the leaf.
    function publish(
        IOrigin origin,
        bytes32 bank,
        bytes calldata record,
        uint64 priorLamports,
        uint64 balance,
        bool credit
    ) external {
        require(address(origin) == receiver, "wrong receiver");
        uint64 t = executionTime[bank];
        require(t != 0 && balance != 0 && record.length == 197, "unconfirmed");
        require(origin.program() == program && origin.genesis() == genesis && origin.target() == scope, "policy");
        require(
            bytes32(record[:32]) == program && bytes32(record[32:64]) == genesis
                && bytes8(record[96:104]) == "JSP2REV1",
            "route"
        );
        bytes32 key = bytes32(record[64:96]);
        bytes32 intent = bytes32(record[104:136]);
        require(key == outcome(intent) && origin.pin(intent) == keccak256(record[:96]), "escrow");
        Image memory seen = images[bank][key];
        bytes memory body = abi.encodePacked(record[96:], hex"00", program, key);
        require(seen.current != 0 && seen.current == small(abi.encodePacked(le64(balance), body)), "postimage");
        uint64 stamp = uint64(bytes8(record[137:145]));
        if (credit) {
            require(
                priorLamports > 0 && balance == priorLamports + 1 && stamp <= t
                    && seen.prior == small(abi.encodePacked(le64(priorLamports), body)),
                "credit"
            );
        } else {
            require(
                stamp == t
                    && seen.prior
                        == (priorLamports == 0
                                ? bytes32(0)
                                : small(abi.encodePacked(le64(priorLamports), hex"00", bytes32(0), key))),
                "creation"
            );
        }
        bytes32 leaf = keccak256(abi.encodePacked("JSP2REV1/ACCOUNT/v1", record));
        origin.publish(leaf);
        emit Bound(bank, intent, leaf);
    }
}

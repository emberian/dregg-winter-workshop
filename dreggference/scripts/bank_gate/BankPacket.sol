// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.30;
import "./BankSampling.sol";

/// Decode the original two-bank proof. A receiver chooses the registration
/// at deployment. The result only certifies hash work for those statement
/// bytes. It does not parse JSON, authenticate banks or decide the field
/// equations. In particular, elided symbols are still supplied as advice.
contract BankPacket is BankSampling {
    bytes32 public immutable registration;
    constructor(bytes32 pin) { registration = pin; }

    function count(bytes calldata p, uint256 at) private pure returns (uint256 x) {
        x = uint64(bytes8(p[at:at+8]));
        x = ((x & 0xff00ff00ff00ff) << 8) | ((x >> 8) & 0xff00ff00ff00ff);
        x = ((x & 0xffff0000ffff) << 16) | ((x >> 16) & 0xffff0000ffff);
        return uint64((x << 32) | (x >> 32));
    }

    function transcript(bytes32 key, bytes calldata p) private pure returns (bytes memory a) {
        // This fixed geometry has one SIMD segment and one wiring part.
        require(bytes4(p[4096:4100]) == hex"d8100000" && count(p,4100)==25 && count(p,4108)==3);
        require(count(p,7236)==14 && count(p,7244)==2);
        require(bytes4(p[8412:8416]) == hex"30080000" && count(p,8416)==1 && count(p,8424)==25);
        require((count(p,10512) & 0xffffffff) == p.length-10516 && bytes8(p[10516:10524])==hex"53504f3200000000");
        require(count(p,10572)==25 && count(p,12620)==1 && count(p,15188)==19);
        require(count(p,16716)==9 && count(p,17444)==1 && count(p,17500)==1025);
        require(count(p,58508)==2 && count(p,p.length-8)==0);

        // Descriptor, layout, fixed circuit identity, then SIMD, wiring,
        // batch and ring-switch messages in the verifier's absorb order.
        a = abi.encodePacked(
            hex"647369672f7731002200000000000000776f726b73686f702f62616e6b2d7369676e65642d786f662f6b656363616b2f763100000000000062696e7063732f3419000000000000000300000000000000ad00000000000000010000000000000014000000000000000a0000000000000002000000000000000000400000000000020000000000000006000000000000000300000000000000190000000000000001000000000000000300000000000000786f6600000000001900000000000000000000000000000000000000000000002800000000000000", key, bytes8(0), p[10524:10572],
            hex"0000000000000000d3ae5d2ca5543a1e61127ba5ed7bf95da245ae8ad2f06f1f1ab85a59880b8955180000000000000000000000000000000b000000000000000000000000000000", p[4116:7236], p[7252:8412],
            hex"010000000000000028000000000000005749524547454e31", key,
            p[8432:10512], hex"0200000000000000", p[8372:8412],
            p[10472:10512], p[10580:12620], p[12628:15188]
        );
        // The PCS wire separates sumcheck messages and fold terms.
        bytes memory pairs = new bytes(9*160 + 48);
        assembly ("memory-safe") {
            let pos := add(pairs, 32)
            for { let i := 0 } lt(i, 720) { i := add(i, 80) } {
                calldatacopy(pos, add(add(p.offset,15196),i),80)
                calldatacopy(add(pos,80), add(add(p.offset,16724),i),80)
                pos := add(pos,160)
                if eq(i,400) {
                    calldatacopy(pos,add(p.offset,17452),48)
                    pos := add(pos,48)
                }
            }
        }
        return bytes.concat(a, pairs, p[17508:58508], p[15916:16716], p[p.length-16:p.length-8]);
    }

    // Advice consists of n BE16 positions followed by n elided 40-byte
    // symbols. Require all positions to equal the sampled set in sample().
    // Deduplicate q >> 3 and splice in exactly the missing symbols in order.
    function openings(bytes calldata p, bytes calldata advice) private pure
        returns (bytes memory first, bytes memory second)
    {
        uint256 n = count(p,58516) / 64;
        require(n > 0 && n <= 173 && count(p,58516)==64*n && advice.length==42*n);
        uint256 end = 58524 + 512*n;
        require(count(p,end)==0);
        uint256 size = count(p,end+8)*48;
        uint256 ext = end + 16 + size;
        require(count(p,ext)==0);
        uint256 m = (count(p,ext+8)+n)/8;
        require(m>0 && m<=n && count(p,ext+8)+n==8*m);
        uint256 siblings = ext + 16 + 40*(8*m-n);
        uint256 tail = count(p,siblings)*48;
        require(siblings + 8 + tail + 16 == p.length);
        first = new bytes(8 + n*520 + size);
        second = new bytes(8 + m*328 + tail);
        assembly ("memory-safe") {
            function index(offset,i) -> q { q := shr(240,calldataload(add(offset,mul(2,i)))) }
            let f := add(first,32)
            let s := add(second,32)
            mstore(f, or(shl(224,n),shl(192,512)))
            mstore(s, or(shl(224,m),shl(192,320)))
            f := add(f,8)
            s := add(s,8)
            for { let i := 0 } lt(i,n) { i := add(i,1) } {
                mstore(f,shl(192,index(advice.offset,i)))
                calldatacopy(add(f,8),add(add(p.offset,58524),mul(i,512)),512)
                f := add(f,520)
            }
            calldatacopy(f,add(add(p.offset,end),16),size)
            let rank := 0
            let next := add(add(p.offset,ext),16)
            for { let j := 0 } lt(j,m) { j := add(j,1) } {
                if eq(rank,n) { revert(0,0) }
                let q := shr(3,index(advice.offset,rank))
                mstore(s,shl(192,q))
                s := add(s,8)
                for { let i := 0 } lt(i,8) { i := add(i,1) } {
                    switch and(lt(rank,n),eq(index(advice.offset,rank),add(shl(3,q),i)))
                    case 1 {
                        calldatacopy(s,add(add(advice.offset,mul(n,2)),mul(rank,40)),40)
                        rank := add(rank,1)
                    }
                    default {
                        calldatacopy(s,next,40)
                        next := add(next,40)
                    }
                    s := add(s,40)
                }
            }
            if or(iszero(eq(rank,n)),iszero(eq(next,add(p.offset,siblings)))) { revert(0,0) }
            calldatacopy(s,add(add(p.offset,siblings),8),tail)
        }
    }

    function check(bytes calldata manifest, bytes calldata p, bytes calldata advice)
        external view returns (bytes32 key, bytes32 frame, uint256 bodyGas)
    {
        uint256 start = gasleft();
        require(p.length >= 58524);
        key = sha256(abi.encodePacked("PanZK/joint-bank/generated-wiring/v1", registration,
                '["keccak-zero",', manifest, ']', p[:4096]));
        (bytes memory first, bytes memory second) = openings(p, advice);
        frame = this.sample(key, transcript(key,p), first, second);
        bodyGas = start - gasleft();
    }
}

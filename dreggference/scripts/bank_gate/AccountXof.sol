// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.30;

/// BLAKE3 unkeyed account-image arithmetic. All bytes32 arguments and
/// results carry serialized little-endian words, including chaining values.
/// The calling verifier must fix all tree topology and account framing.
contract AccountXof {
    bytes32 private constant IV = hex"67e6096a85ae67bb72f36e3c3af54fa57f520e518c68059babd9831f19cde05b";
    uint256 private constant K = 0x100000000010000000001000000000100000000010000000001;
    uint256 private constant LANES = 0x500000000040000000003000000000200000000010000000000;

    function digest(bytes calldata image) external pure returns (bytes memory) {
        (uint256[40] memory w, uint32 n, uint32 f) = prepare(image,0);
        return output(w,n,f);
    }

    function chunk(bytes calldata image, uint64 counter) external pure returns (bytes32) {
        (uint256[40] memory w, uint32 n, uint32 f) = prepare(image,counter);
        run(w, counter,n,f,0);
        return serialize(w,0,0);
    }

    /// Four full interior chunks on the same 16-step compression schedule.
    /// Only the low four SIMD lanes are returned. A requested span cannot
    /// cross the 32-bit chunk-counter boundary.
    function chunks4(bytes calldata data,uint64 first) external pure returns(bytes32[4] memory out) {
        require(data.length == 4096 && first <= type(uint32).max - 3);
        uint256[40] memory w;
        seed(w,IV);
        unchecked {
            for (uint256 i; i<16; ++i) {
                for (uint256 j; j<64; j+=32) {
                    uint256 a; uint256 b; uint256 c; uint256 d;
                    assembly ("memory-safe") {
                        let src := add(data.offset,add(shl(6,i),j))
                        a := calldataload(src)
                        b := calldataload(add(src,1024))
                        c := calldataload(add(src,2048))
                        d := calldataload(add(src,3072))
                    }
                    a=swap(a); b=swap(b); c=swap(c); d=swap(d);
                    assembly ("memory-safe") {
                        let begin:=add(add(w,512),shl(3,j))
                        for {let ptr:=add(begin,256)} gt(ptr,begin) {} {
                            ptr:=sub(ptr,32)
                            mstore(ptr,or(or(and(a,0xffffffff),shl(40,and(b,0xffffffff))),
                                          or(shl(80,and(c,0xffffffff)),shl(120,and(d,0xffffffff)))))
                            a:=shr(32,a) b:=shr(32,b) c:=shr(32,c) d:=shr(32,d)
                        }
                    }
                }
                run(w, first,64,i==0?1:(i==15?2:0),LANES);
                assembly ("memory-safe") { mcopy(add(w,1024),w,256) }
            }
            for (uint256 i; i<4; ++i) out[i]=serialize(w,0,i*40);
        }
    }

    function compress(bytes32 cv,bytes calldata block64,uint64 counter,uint32 length,uint32 flags)
        external pure returns (bytes32)
    {
        require(block64.length==64 && length<=64 && flags<8);
        uint256[40] memory w;
        seed(w,cv);
        load(w,block64);
        run(w,counter,length,flags,0);
        return serialize(w,0,0);
    }

    function expand(bytes32 cv,bytes calldata block64,uint32 length,uint32 flags)
        external pure returns (bytes memory)
    {
        require(block64.length==64 && length<=64 && flags<16);
        uint256[40] memory w;
        seed(w,cv);
        load(w,block64);
        return output(w,length,flags);
    }

    // Scratch layout: 16 state words, 16 message words, 8 CV words.
    function prepare(bytes calldata data,uint64 counter)
        private pure returns (uint256[40] memory w,uint32 n,uint32 f)
    {
        require(data.length<=1024);
        seed(w,IV);
        f=1;
        while (data.length>64) {
            load(w,data[:64]);
            run(w,counter,64,f,0);
            assembly ("memory-safe") { mcopy(add(w,1024),w,256) }
            f=0;
            data = data[64:];
        }
        load(w,data);
        return (w,uint32(data.length),f|2);
    }

    // Six simultaneous output counters per call, taking only the first
    // two lanes of the last group. The root counter replaces the chunk index.
    function output(uint256[40] memory w,uint32 n,uint32 f) private pure returns (bytes memory out) {
        out = new bytes(2048);
        unchecked {
            for (uint256 i; i<32; i+=6) {
                run(w, uint64(i),n,f|8,LANES);
                for (uint256 j; j<6 && i+j<32; ++j) {
                    bytes32 a=serialize(w,0,j*40);
                    bytes32 b=serialize(w,8,j*40);
                    assembly ("memory-safe") {
                        let dst := add(add(out,32),shl(6,add(i,j)))
                        mstore(dst,a)
                        mstore(add(dst,32),b)
                    }
                }
            }
        }
    }

    function swap(uint256 x) private pure returns (uint256 y) {
        assembly ("memory-safe") {
            let m := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
            x := or(shl(8,and(x,m)),and(shr(8,x),m))
            m := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
            y := or(shl(16,and(x,m)),and(shr(16,x),m))
        }
    }

    function seed(uint256[40] memory w,bytes32 cv) private pure {
        uint256 v=swap(uint256(cv));
        assembly ("memory-safe") {
            for {let p:=add(w,1280)} gt(p,add(w,1024)) {} {
                p:=sub(p,32)
                mstore(p,mul(and(v,0xffffffff),K))
                v:=shr(32,v)
            }
        }
    }

    function load(uint256[40] memory w,bytes calldata blockBytes) private pure {
        // Input slices may end before the end of the transaction. Zero
        // both buffer words first so padding cannot read adjacent data.
        assembly ("memory-safe") {
            mstore(0,0)
            mstore(32,0)
            calldatacopy(0,blockBytes.offset,blockBytes.length)
        }
        uint256 left;
        uint256 right;
        assembly ("memory-safe") { left:=mload(0) right:=mload(32) }
        left=swap(left);
        right=swap(right);
        assembly ("memory-safe") {
            for {let p:=add(w,768)} gt(p,add(w,512)) {} {
                p:=sub(p,32)
                mstore(p,mul(and(left,0xffffffff),K))
                mstore(add(p,256),mul(and(right,0xffffffff),K))
                left:=shr(32,left)
                right:=shr(32,right)
            }
        }
    }

    function serialize(uint256[40] memory w,uint256 start,uint256 shift) private pure returns (bytes32) {
        uint256 v;
        assembly ("memory-safe") {
            let p:=add(w,mul(start,32))
            let end:=add(p,256)
            for {} lt(p,end) {p:=add(p,32)} {
                v:=or(shl(32,v),and(shr(shift,mload(p)),0xffffffff))
            }
        }
        return bytes32(swap(v));
    }

    // Six lanes spaced 40 bits apart. A accumulates at most 29 u32
    // summands, C at most 15. B,D are reduced to 32 bits on each rotation.
    // Guard bits in the high part of each lane are discarded on rotation
    // and feed-forward. There is no carry between adjacent lanes.
    function run(uint256[40] memory w,uint64 counter,uint32 n,uint32 flags,uint256 counters) private pure {
        assembly ("memory-safe") {
            function g(a,b,c,d,x,y) {
                let A := add(add(mload(a),mload(b)),mload(x))
                let D := xor(mload(d),A)
                D := or(and(shr(16,D),0xffff000000ffff000000ffff000000ffff000000ffff000000ffff),
                        and(shl(16,D),0xffff000000ffff000000ffff000000ffff000000ffff000000ffff0000))
                let C := add(mload(c),D)
                let B := xor(mload(b),C)
                B := or(and(shr(12,B),0xfffff00000fffff00000fffff00000fffff00000fffff00000fffff),
                        and(shl(20,B),0xfff0000000fff0000000fff0000000fff0000000fff0000000fff00000))
                A := add(add(A,B),mload(y))
                D := xor(D,A)
                D := or(and(shr(8,D),0xffffff0000ffffff0000ffffff0000ffffff0000ffffff0000ffffff),
                        and(shl(24,D),0xff00000000ff00000000ff00000000ff00000000ff00000000ff000000))
                C := add(C,D)
                B := xor(B,C)
                B := or(and(shr(7,B),0x1ffffff0001ffffff0001ffffff0001ffffff0001ffffff0001ffffff),
                        and(shl(25,B),0xfe00000000fe00000000fe00000000fe00000000fe00000000fe000000))
                mstore(a,A) mstore(b,B) mstore(c,C) mstore(d,D)
            }

            function round(s,schedule) {
                let m := add(s,512)
                // Each byte in the schedule is four times smaller than
                // the corresponding word's memory offset.
                g(s,add(s,128),add(s,256),add(s,384),add(m,shl(2,byte(16,schedule))),add(m,shl(2,byte(17,schedule))))
                g(add(s,32),add(s,160),add(s,288),add(s,416),add(m,shl(2,byte(18,schedule))),add(m,shl(2,byte(19,schedule))))
                g(add(s,64),add(s,192),add(s,320),add(s,448),add(m,shl(2,byte(20,schedule))),add(m,shl(2,byte(21,schedule))))
                g(add(s,96),add(s,224),add(s,352),add(s,480),add(m,shl(2,byte(22,schedule))),add(m,shl(2,byte(23,schedule))))
                g(s,add(s,160),add(s,320),add(s,480),add(m,shl(2,byte(24,schedule))),add(m,shl(2,byte(25,schedule))))
                g(add(s,32),add(s,192),add(s,352),add(s,384),add(m,shl(2,byte(26,schedule))),add(m,shl(2,byte(27,schedule))))
                g(add(s,64),add(s,224),add(s,256),add(s,416),add(m,shl(2,byte(28,schedule))),add(m,shl(2,byte(29,schedule))))
                g(add(s,96),add(s,128),add(s,288),add(s,448),add(m,shl(2,byte(30,schedule))),add(m,shl(2,byte(31,schedule))))
            }
            mcopy(w,add(w,1024),256)
            mstore(add(w,256),mul(0x6a09e667,K))
            mstore(add(w,288),mul(0xbb67ae85,K))
            mstore(add(w,320),mul(0x3c6ef372,K))
            mstore(add(w,352),mul(0xa54ff53a,K))
            let lo := mul(and(counter,0xffffffff),K)
            lo:=add(lo,counters)
            mstore(add(w,384),lo)
            mstore(add(w,416),mul(and(shr(32,counter),0xffffffff),K))
            mstore(add(w,448),mul(and(n,0xffffffff),K))
            mstore(add(w,480),mul(and(flags,0xffffffff),K))
            for {let i:=0} lt(i,7) {i:=add(i,1)} {
                let order := 0
                switch i
                case 0 { order:=0x00081018202830384048505860687078 }
                case 1 { order:=0x10301850380020680858602848707840 }
                case 2 { order:=0x18205060681038703028480058784008 }
                case 3 { order:=0x50386048701868782000581028400830 }
                case 4 { order:=0x60684858785070403810281800083020 }
                case 5 { order:=0x48705828406078086818005010302038 }
                case 6 { order:=0x58782800084840307050106018203868 }
                round(w,order)
            }
            for {let p:=w} lt(p,add(w,256)) {p:=add(p,32)} {
                let other := mload(add(p,256))
                mstore(p,and(xor(mload(p),other),0xffffffff00ffffffff00ffffffff00ffffffff00ffffffff00ffffffff))
                mstore(add(p,256),xor(other,mload(add(p,1024))))
            }
        }
    }
}

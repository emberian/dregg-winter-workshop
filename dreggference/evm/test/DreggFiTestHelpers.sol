// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {
    DreggFiTypes,
    IDreggFiFlashSolver,
    IDreggFiSpineBridge,
    IDreggFiVault,
    IERC20,
    IKeccakReceiptVerifier
} from "../src/DreggFiTypes.sol";

/// @notice Minimal Foundry HEVM cheatcode interface (zero external submodule dependencies).
interface Vm {
    function warp(uint256 newTimestamp) external;
    function chainId(uint256 newChainId) external;
    function deal(address account, uint256 newBalance) external;
    function prank(address msgSender) external;
    function startPrank(address msgSender) external;
    function stopPrank() external;
    function expectRevert(bytes4 revertData) external;
    function expectRevert(bytes calldata revertData) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function etch(address target, bytes calldata newRuntimeBytecode) external;
}

abstract contract TestBase {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    error AssertEqFailed(uint256 a, uint256 b);
    error AssertEqBytes32Failed(bytes32 a, bytes32 b);
    error AssertTrueFailed();

    function assertEq(uint256 a, uint256 b) internal pure {
        if (a != b) revert AssertEqFailed(a, b);
    }

    function assertEq(bytes32 a, bytes32 b) internal pure {
        if (a != b) revert AssertEqBytes32Failed(a, b);
    }

    function assertEq(address a, address b) internal pure {
        if (a != b) revert AssertEqFailed(uint160(a), uint160(b));
    }

    function assertTrue(bool cond) internal pure {
        if (!cond) revert AssertTrueFailed();
    }

    function assertFalse(bool cond) internal pure {
        if (cond) revert AssertTrueFailed();
    }
}

/// @notice Standard ERC-20 token for Foundry testing.
contract MockERC20 is IERC20 {
    string public name;
    string public symbol;
    uint8 public immutable decimals;
    uint256 public totalSupply;

    mapping(address => uint256) public override balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(string memory _name, string memory _symbol, uint8 _decimals) {
        name = _name;
        symbol = _symbol;
        decimals = _decimals;
    }

    function mint(address to, uint256 amount) external {
        totalSupply += amount;
        balanceOf[to] += amount;
    }

    function approve(address spender, uint256 amount) external override returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transfer(address to, uint256 amount) external override returns (bool) {
        require(balanceOf[msg.sender] >= amount, "bal");
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external override returns (bool) {
        require(balanceOf[from] >= amount, "bal");
        uint256 a = allowance[from][msg.sender];
        require(a >= amount, "allow");
        if (a != type(uint256).max) allowance[from][msg.sender] = a - amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

/// @notice Constant-product (`x * y = k`, 0.3% fee) ETH <-> ERC-20 AMM pool simulating native Uniswap liquidity.
contract MockUniswapPool {
    MockERC20 public immutable token;
    uint256 public reserveEth;
    uint256 public reserveToken;

    constructor(MockERC20 _token) {
        token = _token;
    }

    function seedLiquidity(uint256 tokenAmount) external payable {
        require(token.transferFrom(msg.sender, address(this), tokenAmount), "seed");
        reserveEth += msg.value;
        reserveToken += tokenAmount;
    }

    function swapExactEthForToken(address to) external payable returns (uint256 amountOut) {
        require(msg.value > 0, "zero");
        uint256 amountInWithFee = msg.value * 997;
        amountOut = (amountInWithFee * reserveToken) / (reserveEth * 1000 + amountInWithFee);
        reserveEth += msg.value;
        reserveToken -= amountOut;
        require(token.transfer(to, amountOut), "out");
    }

    receive() external payable {}
}

/// @notice Honest zero-capital solver: starts with 0 ETH & 0 USDC, receives flash-transferred ETH
///         from `DreggFiVault`, swaps on `MockUniswapPool`, and settles 100% of proceeds into the vault.
contract ZeroCapitalUniswapSolver is IDreggFiFlashSolver {
    IDreggFiVault public immutable vault;
    MockUniswapPool public immutable dex;
    MockERC20 public immutable usdc;
    uint128 public lastBuyDelivered;
    bytes32 public lastProceedsCm;
    bytes32 public lastRemainderCm;

    constructor(IDreggFiVault _vault, MockUniswapPool _dex, MockERC20 _usdc) {
        vault = _vault;
        dex = _dex;
        usdc = _usdc;
    }

    function onDreggFiFlashFill(
        bytes32 lockKey,
        bytes32 sellAsset,
        uint128 soldAmount,
        bytes32,
        uint128,
        bytes calldata
    ) external payable override {
        require(msg.sender == address(vault), "only vault");
        require(sellAsset == DreggFiTypes.NATIVE_ASSET && msg.value == soldAmount, "eth");
        uint256 out = dex.swapExactEthForToken{value: soldAmount}(address(this));
        uint128 delivered = uint128(out);
        lastBuyDelivered = delivered;
        usdc.approve(address(vault), delivered);
        (lastProceedsCm, lastRemainderCm) = vault.flashSettleCoReceiptFill(lockKey, delivered);
    }
}

/// @notice Adversarial solver that tries to underpay `minBuyRequired - 1`.
contract UnderpayingFlashSolver is IDreggFiFlashSolver {
    IDreggFiVault public immutable vault;
    MockERC20 public immutable usdc;

    constructor(IDreggFiVault _vault, MockERC20 _usdc) {
        vault = _vault;
        usdc = _usdc;
    }

    function onDreggFiFlashFill(
        bytes32 lockKey,
        bytes32,
        uint128,
        bytes32,
        uint128 minBuyRequired,
        bytes calldata
    ) external payable override {
        uint128 shortAmount = minBuyRequired - 1;
        usdc.approve(address(vault), shortAmount);
        vault.flashSettleCoReceiptFill(lockKey, shortAmount);
    }
}

/// @notice Adversarial solver that pockets flash-transferred ETH and skips `flashSettleCoReceiptFill`.
contract RogueNoSettleSolver is IDreggFiFlashSolver {
    function onDreggFiFlashFill(
        bytes32,
        bytes32,
        uint128,
        bytes32,
        uint128,
        bytes calldata
    ) external payable override {
        // Deliberately does NOT settle; vault must revert 100% atomically!
    }
}

/// @notice ERC-20 with a sender hook (ERC-777 style): `transferFrom` first calls `hookTarget`
///         with `hookData`, records whether that nested call reverted and with which selector,
///         then performs an honest transfer.
contract ReentrantHookToken is IERC20 {
    mapping(address => uint256) public override balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    address public hookTarget;
    bytes public hookData;
    uint256 public hookCalls;
    bool public lastHookOk;
    bytes4 public lastHookRevert;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }

    function setHook(address target, bytes calldata data) external {
        hookTarget = target;
        hookData = data;
    }

    function approve(address spender, uint256 amount) external override returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transfer(address to, uint256 amount) external override returns (bool) {
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external override returns (bool) {
        if (hookTarget != address(0)) {
            hookCalls += 1;
            (bool ok, bytes memory ret) = hookTarget.call(hookData);
            lastHookOk = ok;
            lastHookRevert = ret.length >= 4 ? bytes4(ret) : bytes4(0);
        }
        allowance[from][msg.sender] -= amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }
}

/// @notice Solver that settles a flash fill in a hook token it holds.
contract HookTokenFlashSolver is IDreggFiFlashSolver {
    IDreggFiVault public immutable vault;
    ReentrantHookToken public immutable token;

    constructor(IDreggFiVault _vault, ReentrantHookToken _token) {
        vault = _vault;
        token = _token;
    }

    function onDreggFiFlashFill(bytes32 lockKey, bytes32, uint128, bytes32, uint128 minBuyRequired, bytes calldata)
        external
        payable
        override
    {
        token.approve(address(vault), minBuyRequired);
        // Arm the hook: while the vault pulls the buy asset, the token re-enters settlement.
        token.setHook(
            address(vault), abi.encodeCall(IDreggFiVault.flashSettleCoReceiptFill, (lockKey, minBuyRequired))
        );
        vault.flashSettleCoReceiptFill(lockKey, minBuyRequired);
    }
}

/// @notice Shared deployment: every DreggFi contract under test is the Lean-emitted runtime
///         bytecode in `artifacts/*.bin` (`lake exe emit-dreggfi-evm`), installed with `vm.etch`
///         and configured through its write-once `initialize`.
abstract contract DreggFiLeanFixture is TestBase {
    IKeccakReceiptVerifier internal verifier;
    IDreggFiSpineBridge internal bridge;
    IDreggFiVault internal vault;
    MockERC20 internal usdc;

    bytes32 internal constant POOL_ID = keccak256("dreggfi.evm.pool.main.v1");
    bytes32 internal constant SPINE_ID = keccak256("dreggfi.layerless.spine.v1");
    bytes32 internal constant SPEND_VK = keccak256("vk.pool5.spend.v1");
    bytes32 internal constant FILL_VK = keccak256("vk.coreceipt.fill.v1");
    bytes32 internal constant LANE_VK = keccak256("vk.spine.lane.v1");
    bytes32 internal constant GENESIS_TIP = keccak256("spine.genesis.tip.v1");
    bytes32 internal constant GENESIS_AGENT = keccak256("spine.genesis.agent.v1");

    address internal constant MAKER = address(0xA11CE);
    address internal constant RECIPIENT = address(0xB0B);
    address internal constant ASSERTER = address(0xA55E);
    address internal constant CHALLENGER = address(0xC4A1);
    address internal constant SOLVER_EOA = address(0x501F);

    uint64 internal constant CHALLENGE_WINDOW = 1 hours;
    uint64 internal constant FINALITY_GRACE = 2 hours;
    uint128 internal constant MIN_ASSERTER_BOND = 1 ether;
    uint128 internal constant CHALLENGER_BOND = 0.1 ether;

    bytes32 internal genesisNftTree;
    bytes32 internal genesisNftRoot;
    bytes32 internal genesisOutboxRoot;
    bytes32 internal admittedVkRoot;

    function _etchLean(string memory name, bytes32 salt) internal returns (address a) {
        a = address(uint160(uint256(keccak256(abi.encodePacked("dreggfi.lean.etch", name, salt)))));
        vm.etch(a, vm.readFileBinary(string.concat("artifacts/", name, ".bin")));
    }

    function _deployVault(bytes32 poolId) internal returns (IDreggFiVault v) {
        v = IDreggFiVault(_etchLean("DreggFiVault", poolId));
        v.initialize(poolId, address(verifier), address(bridge), SPEND_VK, FILL_VK, FINALITY_GRACE);
    }

    function _deployFixture() internal {
        vm.warp(1_700_000_000);
        vm.chainId(1);

        verifier = IKeccakReceiptVerifier(_etchLean("KeccakReceiptVerifier", bytes32(0)));
        verifier.initialize(address(this));
        usdc = new MockERC20("USD Coin", "USDC", 6);

        // Depth-1 sorted-gap NFT genesis tree: slot 0 = (0, MAX), slot 1 empty; next free slot 1.
        genesisNftTree = DreggFiTypes.nftNodeHash(
            DreggFiTypes.nftLeafHash(bytes32(0), bytes32(type(uint256).max)),
            DreggFiTypes.nftLeafHash(bytes32(0), bytes32(0))
        );
        genesisNftRoot = DreggFiTypes.nftStateDigest(genesisNftTree, 1);
        // Depth-2 empty outbox (4 slots of the empty leaf `0`).
        bytes32 emptyPair = DreggFiTypes.merkleNodeHash(bytes32(0), bytes32(0));
        genesisOutboxRoot = DreggFiTypes.merkleNodeHash(emptyPair, emptyPair);
        // Depth-1 admitted VK tree holding LANE_VK at index 0.
        admittedVkRoot = DreggFiTypes.admittedVkNode(DreggFiTypes.admittedVkLeaf(LANE_VK), bytes32(0));

        bridge = IDreggFiSpineBridge(_etchLean("DreggFiSpineBridge", bytes32(0)));
        bridge.initialize(
            SPINE_ID,
            GENESIS_TIP,
            genesisOutboxRoot,
            genesisNftRoot,
            GENESIS_AGENT,
            admittedVkRoot,
            address(verifier),
            CHALLENGE_WINDOW,
            MIN_ASSERTER_BOND,
            CHALLENGER_BOND
        );
        vault = _deployVault(POOL_ID);

        vm.deal(MAKER, 50 ether);
        vm.deal(ASSERTER, 50 ether);
        vm.deal(CHALLENGER, 10 ether);
        vm.deal(SOLVER_EOA, 50 ether);
        usdc.mint(MAKER, 100_000e6);
        usdc.mint(SOLVER_EOA, 100_000e6);
    }

    /// @notice Register a single-statement batch and return its `KeccakReceiptVerifier` proof.
    function _makeSingleReceiptProof(bytes32 vk, bytes32 stmtsRoot) internal returns (bytes memory) {
        bytes32 leaf = verifier.receiptLeaf(vk, stmtsRoot);
        verifier.registerBatchRoot(leaf);
        return abi.encode(leaf, uint256(0), new bytes32[](0));
    }
}

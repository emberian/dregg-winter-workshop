// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiVault, IERC20} from "../src/DreggFiTypes.sol";
import {IDreggFiYieldAdapter} from "../src/IDreggFiYieldAdapter.sol";
import {DreggFiLeanFixture, MockERC20} from "./DreggFiTestHelpers.sol";

interface IMintable {
    function mint(address to, uint256 amount) external;
}

/// @notice Aave V3-style rebasing aToken: balances are scaled balances times the pool's liquidity
///         index (ray), and the underlying sits in this contract.
contract MockAToken {
    uint256 internal constant RAY = 1e27;
    IERC20 public immutable underlying;
    MockAaveV3Pool public immutable pool;
    mapping(address => uint256) public scaledBalanceOf;
    uint256 public scaledTotalSupply;

    constructor(IERC20 _underlying, MockAaveV3Pool _pool) {
        underlying = _underlying;
        pool = _pool;
    }

    modifier onlyPool() {
        require(msg.sender == address(pool), "pool");
        _;
    }

    function balanceOf(address a) external view returns (uint256) {
        return scaledBalanceOf[a] * pool.liquidityIndex(address(underlying)) / RAY;
    }

    function totalSupply() public view returns (uint256) {
        return scaledTotalSupply * pool.liquidityIndex(address(underlying)) / RAY;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        uint256 sc = _ceilDiv(amount * RAY, pool.liquidityIndex(address(underlying)));
        scaledBalanceOf[msg.sender] -= sc;
        scaledBalanceOf[to] += sc;
        return true;
    }

    function mintScaled(address to, uint256 amount) external onlyPool {
        uint256 sc = amount * RAY / pool.liquidityIndex(address(underlying));
        scaledBalanceOf[to] += sc;
        scaledTotalSupply += sc;
    }

    function burnTo(address from, address receiver, uint256 amount) external onlyPool {
        uint256 sc = _ceilDiv(amount * RAY, pool.liquidityIndex(address(underlying)));
        scaledBalanceOf[from] -= sc;
        scaledTotalSupply -= sc;
        require(underlying.transfer(receiver, amount), "underlying");
    }

    function _ceilDiv(uint256 a, uint256 b) internal pure returns (uint256) {
        return (a + b - 1) / b;
    }
}

/// @notice Aave V3 `IPool` subset: `supply`, `withdraw`, and an interest accrual hook that grows the
///         liquidity index and mints the backing borrowers would have repaid.
contract MockAaveV3Pool {
    uint256 internal constant RAY = 1e27;
    mapping(address => uint256) public liquidityIndex;
    mapping(address => MockAToken) public aTokenOf;

    function initReserve(address asset) external returns (MockAToken a) {
        require(address(aTokenOf[asset]) == address(0), "initialized");
        liquidityIndex[asset] = RAY;
        a = new MockAToken(IERC20(asset), this);
        aTokenOf[asset] = a;
    }

    function supply(address asset, uint256 amount, address onBehalfOf, uint16) external {
        MockAToken a = aTokenOf[asset];
        require(address(a) != address(0), "reserve");
        require(IERC20(asset).transferFrom(msg.sender, address(a), amount), "pull");
        a.mintScaled(onBehalfOf, amount);
    }

    function withdraw(address asset, uint256 amount, address to) external returns (uint256) {
        MockAToken a = aTokenOf[asset];
        if (amount == type(uint256).max) amount = a.balanceOf(msg.sender);
        a.burnTo(msg.sender, to, amount);
        return amount;
    }

    function accrueYield(address asset, uint256 bps) external {
        require(address(aTokenOf[asset]) != address(0), "reserve");
        liquidityIndex[asset] = liquidityIndex[asset] * (10_000 + bps) / 10_000;
        MockAToken a = aTokenOf[asset];
        uint256 owed = a.totalSupply();
        uint256 held = IERC20(asset).balanceOf(address(a));
        if (owed > held) IMintable(asset).mint(address(a), owed - held);
    }
}

/// @notice Underlying whose `transfer` / `transferFrom` call `hookTarget` with `hookData` first and
///         record whether that nested call reverted, and with which selector.
contract ReentrantUnderlying is IERC20 {
    mapping(address => uint256) public override balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    address public hookTarget;
    bytes public hookData;
    bool public hookOnTransfer;
    bool public hookOnTransferFrom;
    uint256 public hookCalls;
    bool public lastHookOk;
    bytes4 public lastHookRevert;

    function mint(address to, uint256 amount) external {
        balanceOf[to] += amount;
    }

    function setHook(address target, bytes calldata data, bool onTransfer, bool onTransferFrom) external {
        hookTarget = target;
        hookData = data;
        hookOnTransfer = onTransfer;
        hookOnTransferFrom = onTransferFrom;
    }

    function approve(address spender, uint256 amount) external override returns (bool) {
        allowance[msg.sender][spender] = amount;
        return true;
    }

    function transfer(address to, uint256 amount) external override returns (bool) {
        if (hookOnTransfer) _hook();
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external override returns (bool) {
        if (hookOnTransferFrom) _hook();
        allowance[from][msg.sender] -= amount;
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        return true;
    }

    function _hook() internal {
        hookCalls += 1;
        (bool ok, bytes memory ret) = hookTarget.call(hookData);
        lastHookOk = ok;
        lastHookRevert = ret.length >= 4 ? bytes4(ret) : bytes4(0);
    }
}

/// @notice `DreggFiYieldAdapter` on the Lean-emitted bytecode (`artifacts/DreggFiYieldAdapter.bin`),
///         composed with the Lean-emitted `DreggFiVault`.
contract DreggFiYieldAdapterTest is DreggFiLeanFixture {
    event log_named_uint(string key, uint256 val);

    MockAaveV3Pool internal pool;
    MockAToken internal aUsdc;
    IDreggFiYieldAdapter internal adapter;
    bytes32 internal adapterAsset;

    uint256 internal constant V = 1_000_000;
    address internal constant ATTACKER = address(0xBADD);
    bytes32 internal constant OWNER = keccak256("yield.owner.root");
    bytes32 internal constant SK = keccak256("yield.owner.sk");
    bytes24 internal constant SALT = bytes24(keccak256("yield.salt.1"));

    function setUp() public {
        _deployFixture();
        pool = new MockAaveV3Pool();
        aUsdc = pool.initReserve(address(usdc));
        adapter = _deployAdapter(address(usdc), pool, address(aUsdc), "usdc");
        adapterAsset = DreggFiTypes.assetFromToken(address(adapter));
    }

    function _deployAdapter(address token, MockAaveV3Pool p, address aToken, bytes32 salt)
        internal
        returns (IDreggFiYieldAdapter a)
    {
        a = IDreggFiYieldAdapter(_etchLean("DreggFiYieldAdapter", salt));
        a.initialize(address(vault), token, address(p), aToken);
    }

    function _sharesFor(uint256 assets, uint256 s, uint256 t) internal pure returns (uint256) {
        return assets * (s + V) / (t + V);
    }

    function _assetsFor(uint256 shares, uint256 s, uint256 t) internal pure returns (uint256) {
        return shares * (t + V) / (s + V);
    }

    function _deposit(address who, uint128 amount, bytes32 ownerRoot, bytes32 appTag, bytes24 salt)
        internal
        returns (uint32 idx, bytes32 cm, uint128 shares)
    {
        vm.startPrank(who);
        usdc.approve(address(adapter), amount);
        (idx, cm, shares) = adapter.depositYieldAave(amount, ownerRoot, appTag, salt, 0);
        vm.stopPrank();
    }

    /// @notice Spend of the share note `cm` paying `shares` to the adapter for `receiver`.
    function _exitSpend(IDreggFiYieldAdapter a, bytes32 cm, uint32 idx, bytes32 sk, uint128 shares, address receiver)
        internal
        returns (IDreggFiVault.SpendParams memory sp, bytes memory proof)
    {
        sp = IDreggFiVault.SpendParams({
            poolRoot: vault.currentRoot(),
            nf0: DreggFiTypes.noteNullifier(sk, cm, idx, vault.poolScope()),
            nf1: keccak256(abi.encode("exit.dummy.nf", cm)),
            cmOut: [bytes32(0), bytes32(0), bytes32(0)],
            pubAsset: DreggFiTypes.assetFromToken(address(a)),
            pubOut: shares,
            recipient: address(a),
            memoHash: a.exitMemoHash(receiver)
        });
        proof = _makeSingleReceiptProof(SPEND_VK, vault.spendStatementsRoot(sp));
    }

    // -------------------------------------------------------------------------
    // 1. Shielded Aave deposit -> +10% interest -> shielded exit to a public receiver
    // -------------------------------------------------------------------------

    function test_YieldIsIsolatedByReserve() public {
        MockERC20 other = new MockERC20("Other", "OTH", 6);
        MockAToken aOther = pool.initReserve(address(other));
        IDreggFiYieldAdapter second = _deployAdapter(address(other), pool, address(aOther), "other");
        _deposit(MAKER, 1e6, OWNER, bytes32(0), SALT);
        other.mint(MAKER, 2e6);
        vm.startPrank(MAKER);
        other.approve(address(second), 2e6);
        second.depositYieldAave(2e6, OWNER, bytes32(0), SALT, 0);
        vm.stopPrank();

        pool.accrueYield(address(usdc), 1000);
        assertEq(adapter.totalAssets(), 1_100_000);
        assertEq(usdc.balanceOf(address(aUsdc)), adapter.totalAssets());
        assertEq(second.totalAssets(), 2e6);
        assertEq(other.balanceOf(address(aOther)), 2e6);
        assertEq(second.totalSupply(), 2e6);
        assertEq(vault.vaultLiability(DreggFiTypes.assetFromToken(address(second))), 2e6);

        pool.accrueYield(address(other), 250);
        assertEq(second.totalAssets(), 2_050_000);
        assertEq(other.balanceOf(address(aOther)), second.totalAssets());
        assertEq(adapter.totalAssets(), 1_100_000);
        assertEq(adapter.totalSupply(), 1e6);
        assertEq(vault.vaultLiability(adapterAsset), 1e6);
    }

    function test_ShieldedAaveDepositAccruesTenPercentThenShieldedExit() public {
        uint128 principal = 10_000e6;
        vm.startPrank(MAKER);
        usdc.approve(address(adapter), principal);
        uint256 g = gasleft();
        (uint32 idx, bytes32 cm, uint128 shares) = adapter.depositYieldAave(principal, OWNER, bytes32(0), SALT, principal);
        uint256 depositGas = g - gasleft();
        vm.stopPrank();
        emit log_named_uint("depositYieldAave gas (first deposit, cold)", depositGas);

        // First deposit: shares = amount * V / V.
        assertEq(shares, principal);
        assertEq(cm, DreggFiTypes.noteCommitment(adapterAsset, shares, OWNER, bytes32(0), SALT));
        assertEq(vault.vaultLiability(adapterAsset), shares);
        assertEq(adapter.balanceOf(address(vault)), shares);
        assertEq(adapter.balanceOf(address(adapter)), 0);
        assertEq(adapter.totalSupply(), shares);
        assertEq(aUsdc.balanceOf(address(adapter)), principal);
        assertEq(usdc.balanceOf(address(adapter)), 0);
        assertEq(adapter.allowance(address(adapter), address(vault)), 0);

        pool.accrueYield(address(usdc), 1_000);
        assertEq(adapter.totalAssets(), 11_000e6);

        // The exit memo is the packed `DRGPOS/AAVE3/EXIT/v1 || adapter || receiver` Keccak.
        assertEq(
            adapter.exitMemoHash(RECIPIENT),
            keccak256(abi.encodePacked("DRGPOS/AAVE3/EXIT/v1", address(adapter), RECIPIENT))
        );
        (IDreggFiVault.SpendParams memory sp, bytes memory proof) = _exitSpend(adapter, cm, idx, SK, shares, RECIPIENT);
        uint256 expected = _assetsFor(shares, adapter.totalSupply(), adapter.totalAssets());
        assertEq(adapter.convertToAssets(shares), expected);

        g = gasleft();
        uint256 assets = adapter.withdrawYieldAave(sp, proof, RECIPIENT);
        uint256 withdrawGas = g - gasleft();
        emit log_named_uint("withdrawYieldAave gas", withdrawGas);
        emit log_named_uint("principal", principal);
        emit log_named_uint("assets paid out", assets);

        assertEq(assets, expected);
        assertEq(assets, 10_999_900_009);
        assertEq(usdc.balanceOf(RECIPIENT), assets);
        // Principal plus the 10% interest, less the virtual shares' 1e6 / (1e10 + 1e6) cut of it.
        assertTrue(assets <= uint256(principal) * 11 / 10);
        assertTrue(assets >= uint256(principal) * 11 / 10 - 100_000);
        assertEq(vault.vaultLiability(adapterAsset), 0);
        assertEq(adapter.balanceOf(address(vault)), 0);
        assertEq(adapter.totalSupply(), 0);
        assertTrue(vault.nullifiers(sp.nf0));
        // What stays behind is the virtual shares' interest (Aave's ceiling burn may take one more unit).
        assertTrue(adapter.totalAssets() <= 11_000e6 - assets);
        assertTrue(adapter.totalAssets() + 1 >= 11_000e6 - assets);
    }

    /// @notice Gas of a warm yield deposit and exit next to the vault's plain idle deposit.
    function test_GasWarmYieldDepositAndExitVersusIdleDeposit() public {
        _deposit(SOLVER_EOA, 1_000e6, keccak256("seed"), bytes32(0), SALT);
        pool.accrueYield(address(usdc), 1_000);

        vm.startPrank(MAKER);
        usdc.approve(address(adapter), 1_000e6);
        usdc.approve(address(vault), 1_000e6);
        uint256 g = gasleft();
        (uint32 idx, bytes32 cm, uint128 shares) = adapter.depositYieldAave(1_000e6, OWNER, bytes32(0), SALT, 0);
        emit log_named_uint("depositYieldAave gas (warm)", g - gasleft());
        g = gasleft();
        vault.depositErc20(address(usdc), 1_000e6, OWNER, bytes32(0), SALT);
        emit log_named_uint("vault.depositErc20 gas (idle, warm)", g - gasleft());
        vm.stopPrank();

        (IDreggFiVault.SpendParams memory sp, bytes memory proof) = _exitSpend(adapter, cm, idx, SK, shares, RECIPIENT);
        g = gasleft();
        uint256 assets = adapter.withdrawYieldAave(sp, proof, RECIPIENT);
        emit log_named_uint("withdrawYieldAave gas (warm)", g - gasleft());
        assertEq(assets, _assetsFor(shares, adapter.totalSupply() + shares, adapter.totalAssets() + assets) );
    }

    // -------------------------------------------------------------------------
    // 2. First-depositor donation (share price inflation) attack
    // -------------------------------------------------------------------------

    /// @notice The numbers of `Dreggference.Evm.donation_attack_victim_kept`, on the bytecode.
    function test_FirstDepositorDonationAttackLeavesVictimWhole() public {
        usdc.mint(ATTACKER, 2_000_000);
        (uint32 aIdx, bytes32 aCm, uint128 aShares) = _deposit(ATTACKER, 1, keccak256("atk"), bytes32(0), SALT);
        assertEq(aShares, 1);

        // Donate 1,000,000 units of aToken straight to the adapter.
        vm.startPrank(ATTACKER);
        usdc.approve(address(pool), 1_000_000);
        pool.supply(address(usdc), 1_000_000, ATTACKER, 0);
        aUsdc.transfer(address(adapter), 1_000_000);
        vm.stopPrank();
        assertEq(adapter.totalAssets(), 1_000_001);

        // The minShares bound protects a victim who asks for the undiluted price.
        vm.startPrank(MAKER);
        usdc.approve(address(adapter), 100_000);
        vm.expectRevert(IDreggFiYieldAdapter.SlippageExceeded.selector);
        adapter.depositYieldAave(100_000, OWNER, bytes32(0), SALT, 100_000);
        vm.stopPrank();

        (uint32 vIdx, bytes32 vCm, uint128 vShares) = _deposit(MAKER, 100_000, OWNER, bytes32(0), SALT);
        assertEq(vShares, 50_000);
        // Both claims at this state, as the Lean theorem states them.
        assertEq(adapter.convertToAssets(vShares), 99_999);
        assertEq(adapter.convertToAssets(aShares), 1);

        (IDreggFiVault.SpendParams memory sp, bytes memory proof) = _exitSpend(adapter, vCm, vIdx, SK, vShares, RECIPIENT);
        uint256 victimOut = adapter.withdrawYieldAave(sp, proof, RECIPIENT);
        emit log_named_uint("victim deposited", 100_000);
        emit log_named_uint("victim withdrew", victimOut);
        assertEq(victimOut, 99_999);

        (sp, proof) = _exitSpend(adapter, aCm, aIdx, keccak256("atk.sk"), aShares, ATTACKER);
        uint256 attackerOut = adapter.withdrawYieldAave(sp, proof, ATTACKER);
        emit log_named_uint("attacker put in", 1_000_001);
        emit log_named_uint("attacker withdrew", attackerOut);
        // Exiting after the victim, the attacker also collects one unit of the victim's rounding.
        assertEq(attackerOut, 2);
        assertEq(usdc.balanceOf(ATTACKER), 2_000_000 - 1_000_001 + 2);
    }

    /// @notice A donation large enough to round a deposit to zero shares makes it revert instead.
    function test_DonationLargeEnoughToZeroSharesReverts() public {
        usdc.mint(ATTACKER, 2_000_000_000_000);
        _deposit(ATTACKER, 1, keccak256("atk"), bytes32(0), SALT);
        vm.startPrank(ATTACKER);
        usdc.approve(address(pool), 1_000_000_000_000);
        pool.supply(address(usdc), 1_000_000_000_000, ATTACKER, 0);
        aUsdc.transfer(address(adapter), 1_000_000_000_000);
        vm.stopPrank();

        vm.startPrank(MAKER);
        usdc.approve(address(adapter), 100_000);
        vm.expectRevert(IDreggFiYieldAdapter.ZeroShares.selector);
        adapter.depositYieldAave(100_000, OWNER, bytes32(0), SALT, 0);
        vm.stopPrank();
        assertEq(usdc.balanceOf(MAKER), 100_000e6);
    }

    // -------------------------------------------------------------------------
    // 3. Reentrancy through the underlying token (EIP-1153 TSTORE mode mutex)
    // -------------------------------------------------------------------------

    function test_ReentrantUnderlyingCannotReenterDepositOrWithdraw() public {
        ReentrantUnderlying hook = new ReentrantUnderlying();
        MockAaveV3Pool hookPool = new MockAaveV3Pool();
        MockAToken aHook = hookPool.initReserve(address(hook));
        IDreggFiYieldAdapter hookAdapter = _deployAdapter(address(hook), hookPool, address(aHook), "hook");
        hook.mint(MAKER, 1_000_000);

        // Deposit: every `transferFrom` (adapter pull, Aave supply) tries to re-enter the deposit.
        hook.setHook(
            address(hookAdapter),
            abi.encodeCall(IDreggFiYieldAdapter.depositYieldAave, (1, OWNER, bytes32(0), SALT, 0)),
            false,
            true
        );
        vm.startPrank(MAKER);
        hook.approve(address(hookAdapter), 500_000);
        (uint32 idx, bytes32 cm, uint128 shares) = hookAdapter.depositYieldAave(500_000, OWNER, bytes32(0), SALT, 0);
        vm.stopPrank();
        assertEq(hook.hookCalls(), 2);
        assertFalse(hook.lastHookOk());
        assertEq(bytes32(hook.lastHookRevert()), bytes32(IDreggFiYieldAdapter.Reentrancy.selector));
        assertEq(shares, 500_000);
        assertEq(hookAdapter.totalSupply(), 500_000);

        // Withdraw: Aave's payout `transfer` replays the same exit (and the same proof) mid-exit.
        (IDreggFiVault.SpendParams memory sp, bytes memory proof) = _exitSpend(hookAdapter, cm, idx, SK, shares, RECIPIENT);
        hook.setHook(
            address(hookAdapter),
            abi.encodeCall(IDreggFiYieldAdapter.withdrawYieldAave, (sp, proof, RECIPIENT)),
            true,
            false
        );
        uint256 assets = hookAdapter.withdrawYieldAave(sp, proof, RECIPIENT);
        assertEq(hook.hookCalls(), 3);
        assertFalse(hook.lastHookOk());
        assertEq(bytes32(hook.lastHookRevert()), bytes32(IDreggFiYieldAdapter.Reentrancy.selector));
        assertEq(assets, 500_000);
        assertEq(hook.balanceOf(RECIPIENT), 500_000);
        assertEq(hookAdapter.totalSupply(), 0);
    }

    // -------------------------------------------------------------------------
    // 4. Front-running and misuse of an exit
    // -------------------------------------------------------------------------

    function test_ExitCannotBeRedirectedOrStranded() public {
        (uint32 idx, bytes32 cm, uint128 shares) = _deposit(MAKER, 1_000e6, OWNER, bytes32(0), SALT);
        (IDreggFiVault.SpendParams memory sp, bytes memory proof) = _exitSpend(adapter, cm, idx, SK, shares, RECIPIENT);

        // The proof fixes the receiver through memoHash.
        vm.expectRevert(IDreggFiYieldAdapter.MemoMismatch.selector);
        adapter.withdrawYieldAave(sp, proof, ATTACKER);

        // Submitting the exit spend to the vault directly cannot strand the shares in the adapter:
        // the adapter refuses them, the vault reverts, and no nullifier is burned.
        vm.expectRevert(IDreggFiVault.TransferFailed.selector);
        vault.spendPrivate(sp, proof);
        assertFalse(vault.nullifiers(sp.nf0));

        // The solver callback runs only inside the adapter's own convert call.
        vm.expectRevert(IDreggFiYieldAdapter.UnauthorizedCaller.selector);
        adapter.onDreggFiFlashFill(bytes32(0), DreggFiTypes.assetFromToken(address(usdc)), 1, adapterAsset, 1, "");

        uint256 assets = adapter.withdrawYieldAave(sp, proof, RECIPIENT);
        assertEq(assets, 1_000e6);
        assertEq(usdc.balanceOf(RECIPIENT), 1_000e6);

        // Replaying the spent exit fails at the vault.
        vm.expectRevert(IDreggFiVault.NullifierAlreadySpent.selector);
        adapter.withdrawYieldAave(sp, proof, RECIPIENT);
    }

    /// @notice A spend may also pay shares to a public address, which redeems them itself.
    function test_PublicSharesRedeemAndCannotBeSentToTheAdapter() public {
        (uint32 idx, bytes32 cm, uint128 shares) = _deposit(MAKER, 2_000e6, OWNER, bytes32(0), SALT);
        IDreggFiVault.SpendParams memory sp = IDreggFiVault.SpendParams({
            poolRoot: vault.currentRoot(),
            nf0: DreggFiTypes.noteNullifier(SK, cm, idx, vault.poolScope()),
            nf1: keccak256("public.dummy.nf"),
            cmOut: [bytes32(0), bytes32(0), bytes32(0)],
            pubAsset: adapterAsset,
            pubOut: shares,
            recipient: RECIPIENT,
            memoHash: bytes32(0)
        });
        vault.spendPrivate(sp, _makeSingleReceiptProof(SPEND_VK, vault.spendStatementsRoot(sp)));
        assertEq(adapter.balanceOf(RECIPIENT), shares);

        pool.accrueYield(address(usdc), 500);

        vm.startPrank(RECIPIENT);
        vm.expectRevert(IDreggFiYieldAdapter.UnauthorizedCaller.selector);
        adapter.transfer(address(adapter), 1);
        uint256 expected = adapter.convertToAssets(shares / 2);
        uint256 assets = adapter.redeem(shares / 2, RECIPIENT);
        vm.stopPrank();
        assertEq(assets, expected);
        assertEq(usdc.balanceOf(RECIPIENT), assets);
        assertEq(adapter.balanceOf(RECIPIENT), shares - shares / 2);
        assertTrue(assets > 1_000e6);
    }

    // -------------------------------------------------------------------------
    // 5. Shielded idle <-> yield conversion through a CoReceipt flash fill
    // -------------------------------------------------------------------------

    function _terms(bytes32 sellAsset, bytes32 buyAsset, uint128 totalSell, uint128 minBuy, bytes32 nonce)
        internal
        view
        returns (DreggFiTypes.LocalCoReceiptTerms memory)
    {
        return DreggFiTypes.LocalCoReceiptTerms({
            sellAsset: sellAsset,
            buyAsset: buyAsset,
            totalSell: totalSell,
            startMinBuy: minBuy,
            endMinBuy: minBuy,
            auctionStart: uint64(block.timestamp),
            auctionEnd: uint64(block.timestamp),
            expiryTimestamp: uint64(block.timestamp + 3600),
            minLot: totalSell,
            receivePrecommit: keccak256(abi.encode("receive", nonce)),
            ownerRoot: OWNER,
            busPortCommit: keccak256("bus.port"),
            nonce: nonce
        });
    }

    function _fill(DreggFiTypes.LocalCoReceiptTerms memory terms, bytes32 orderCm, uint32 orderIdx)
        internal
        returns (IDreggFiVault.FlashFillParams memory fp, bytes memory proof)
    {
        fp = IDreggFiVault.FlashFillParams({
            poolRoot: vault.currentRoot(),
            nullifier: DreggFiTypes.noteNullifier(keccak256("fill.key"), orderCm, orderIdx, vault.poolScope()),
            terms: terms,
            remSellBefore: terms.totalSell,
            soldAmount: terms.totalSell,
            orderOwnerRoot: keccak256(abi.encode("order.owner", terms.nonce)),
            fillTag: keccak256(abi.encode("fill.tag", terms.nonce))
        });
        uint128 minBuy = DreggFiTypes.minBuyForFill(terms, terms.totalSell, uint64(block.timestamp));
        proof = _makeSingleReceiptProof(FILL_VK, vault.flashFillStatementsRoot(fp, minBuy, address(adapter)));
    }

    function test_ShieldedIdleToYieldAndBackViaFlashFill() public {
        bytes32 usdcAsset = DreggFiTypes.assetFromToken(address(usdc));
        // Existing yield position, then 10% interest: the share price is 1.1 underlying.
        _deposit(SOLVER_EOA, 10_000e6, keccak256("seed"), bytes32(0), SALT);
        pool.accrueYield(address(usdc), 1_000);

        // Idle -> yield: an order selling 5,500 USDC for shares.
        uint128 sell = 5_500e6;
        uint256 expectShares = adapter.convertToShares(sell);
        DreggFiTypes.LocalCoReceiptTerms memory t1 =
            _terms(usdcAsset, adapterAsset, sell, uint128(expectShares), keccak256("order.idle.to.yield"));
        vm.startPrank(MAKER);
        usdc.approve(address(vault), sell);
        (uint32 oIdx, bytes32 oCm) =
            vault.depositErc20(address(usdc), sell, keccak256("o1"), DreggFiTypes.localCoReceiptAppTag(t1), SALT);
        vm.stopPrank();
        (IDreggFiVault.FlashFillParams memory fp, bytes memory proof) = _fill(t1, oCm, oIdx);

        // A fill sent to the vault naming the adapter as solver, but not from the adapter, reverts.
        vm.expectRevert(IDreggFiYieldAdapter.UnauthorizedCaller.selector);
        vault.flashBeginCoReceiptFill(fp, proof, address(adapter), "");

        uint256 sharesBefore = adapter.totalSupply();
        uint256 g = gasleft();
        (, uint256 delivered) = adapter.convertIdleToYield(fp, proof);
        emit log_named_uint("convertIdleToYield gas", g - gasleft());
        assertEq(delivered, expectShares);
        assertEq(adapter.totalSupply(), sharesBefore + delivered);
        assertEq(vault.vaultLiability(usdcAsset), 0);
        assertEq(vault.vaultLiability(adapterAsset), adapter.balanceOf(address(vault)));
        assertEq(adapter.balanceOf(address(vault)), sharesBefore + delivered);
        assertEq(usdc.balanceOf(address(adapter)), 0);
        assertTrue(vault.nullifiers(fp.nullifier));

        // Yield -> idle: a shielded share order selling every share it holds for USDC.
        uint128 orderShares = uint128(adapter.convertToShares(sell));
        uint256 expectAssets = _assetsFor(
            orderShares, adapter.totalSupply() + orderShares, adapter.totalAssets() + sell
        );
        DreggFiTypes.LocalCoReceiptTerms memory t2 =
            _terms(adapterAsset, usdcAsset, orderShares, uint128(expectAssets), keccak256("order.yield.to.idle"));
        (uint32 o2Idx, bytes32 o2Cm, uint128 minted) =
            _deposit(MAKER, sell, keccak256("o2"), DreggFiTypes.localCoReceiptAppTag(t2), SALT);
        assertEq(minted, orderShares);
        (fp, proof) = _fill(t2, o2Cm, o2Idx);

        // Sent to the vault directly, the share delivery to the adapter is refused.
        vm.expectRevert(IDreggFiVault.TransferFailed.selector);
        vault.flashBeginCoReceiptFill(fp, proof, address(adapter), "");

        uint256 vaultSharesBefore = adapter.balanceOf(address(vault));
        g = gasleft();
        (, delivered) = adapter.convertYieldToIdle(fp, proof);
        emit log_named_uint("convertYieldToIdle gas", g - gasleft());
        assertEq(delivered, expectAssets);
        assertEq(vault.vaultLiability(usdcAsset), delivered);
        assertEq(usdc.balanceOf(address(vault)), delivered);
        assertEq(adapter.balanceOf(address(vault)), vaultSharesBefore - orderShares);
        assertEq(adapter.balanceOf(address(adapter)), 0);
        assertEq(usdc.balanceOf(address(adapter)), 0);
        assertEq(usdc.allowance(address(adapter), address(vault)), 0);
    }

    /// @notice Each conversion direction rejects an order for the other direction.
    function test_ConvertRejectsMismatchedDirection() public {
        bytes32 usdcAsset = DreggFiTypes.assetFromToken(address(usdc));
        _deposit(SOLVER_EOA, 1_000e6, keccak256("seed"), bytes32(0), SALT);
        DreggFiTypes.LocalCoReceiptTerms memory t =
            _terms(usdcAsset, adapterAsset, 100e6, 1, keccak256("order.wrong.way"));
        vm.startPrank(MAKER);
        usdc.approve(address(vault), 100e6);
        (uint32 oIdx, bytes32 oCm) =
            vault.depositErc20(address(usdc), 100e6, keccak256("o"), DreggFiTypes.localCoReceiptAppTag(t), SALT);
        vm.stopPrank();
        (IDreggFiVault.FlashFillParams memory fp, bytes memory proof) = _fill(t, oCm, oIdx);
        vm.expectRevert(IDreggFiYieldAdapter.InvalidTerms.selector);
        adapter.convertYieldToIdle(fp, proof);
    }
}

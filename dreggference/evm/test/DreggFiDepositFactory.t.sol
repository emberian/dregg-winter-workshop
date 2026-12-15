// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiVault} from "../src/DreggFiTypes.sol";
import {IDreggFiDepositFactory} from "../src/IDreggFiDepositFactory.sol";
import {DreggFiLeanFixture, MockERC20} from "./DreggFiTestHelpers.sol";

interface VmFactory {
    function cool(address target) external;
    function load(address target, bytes32 slot) external view returns (bytes32);
}

/// @notice Accepts ETH only up to a 2,300-gas stipend budget, like an exchange hot wallet sending
///         with `transfer`.
contract StipendSender {
    function send(address payable to, uint256 amount) external {
        to.transfer(amount);
    }

    receive() external payable {}
}

/// @notice `DreggFiDepositFactory` on its Lean-emitted bytecode: counterfactual addresses, sweeps into
///         `DreggFiVault`, the relayer fee cap, the rescuer, and gas.
contract DreggFiDepositFactoryTest is DreggFiLeanFixture {
    VmFactory internal constant vmf = VmFactory(address(uint160(uint256(keccak256("hevm cheat code")))));

    IDreggFiDepositFactory internal factory;
    MockERC20 internal junk;

    address internal constant RELAYER = address(0x5E1A);
    address internal constant RESCUER = address(0x5AFE);
    address internal constant EXCHANGE = address(0xE8C4);

    bytes32 internal constant OWNER_ROOT = keccak256("alice.owner.root");
    bytes32 internal constant APP_TAG = bytes32(0);
    bytes24 internal constant SALT24 = bytes24(keccak256("alice.deposit.salt.0"));
    uint128 internal constant FEE_CAP = 0.002 ether;

    event log_named_uint(string key, uint256 val);

    function setUp() public {
        _deployFixture();
        factory = IDreggFiDepositFactory(_etchLean("DreggFiDepositFactory", bytes32(0)));
        junk = new MockERC20("Unsupported", "JNK", 18);
        vm.deal(EXCHANGE, 1_000 ether);
    }

    function _predict() internal view returns (address) {
        return factory.predictDepositAddress(address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER);
    }

    function _sweepEth(uint128 fee) internal returns (uint32 idx, bytes32 cm, uint128 dep) {
        vm.prank(RELAYER);
        (idx, cm, dep) = factory.sweepEth(address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER, fee);
    }

    function _sweepUsdc(uint128 fee) internal returns (uint32 idx, bytes32 cm, uint128 dep) {
        vm.prank(RELAYER);
        (idx, cm, dep) =
            factory.sweepErc20(address(usdc), address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER, fee);
    }

    // ---------------------------------------------------------------------------------------
    // 1. The counterfactual address
    // ---------------------------------------------------------------------------------------

    function test_PredictedAddressIsTheCreate2AddressAndTheDeployedCode() public {
        bytes memory initCode = vm.readFileBinary("artifacts/DreggFiDepositSweeper.init.bin");
        bytes memory runtime = vm.readFileBinary("artifacts/DreggFiDepositSweeper.bin");
        assertEq(factory.sweeperInitCodeHash(), keccak256(initCode));

        bytes32 salt = keccak256(
            abi.encodePacked("DRGDEPFACTORY/v1", address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER)
        );
        assertEq(factory.depositSalt(address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER), salt);
        address expected = address(
            uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(factory), salt, keccak256(initCode)))))
        );
        address predicted = _predict();
        assertEq(predicted, expected);
        assertEq(predicted.code.length, 0);

        // Every bound parameter moves the address.
        assertTrue(factory.predictDepositAddress(address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP + 1, RESCUER) != predicted);
        assertTrue(factory.predictDepositAddress(address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, address(0x1)) != predicted);
        assertTrue(factory.predictDepositAddress(address(vault), bytes32(uint256(OWNER_ROOT) ^ 1), APP_TAG, SALT24, FEE_CAP, RESCUER) != predicted);

        vm.prank(EXCHANGE);
        (bool ok,) = payable(predicted).call{value: 1 ether}("");
        assertTrue(ok);
        _sweepEth(0);
        // The sweeper now lives at exactly the predicted address, running exactly the emitted runtime,
        // and records the factory in slot 0.
        assertEq(keccak256(predicted.code), keccak256(runtime));
        assertEq(address(uint160(uint256(vmf.load(predicted, bytes32(0))))), address(factory));
    }

    // ---------------------------------------------------------------------------------------
    // 2. Sweeps
    // ---------------------------------------------------------------------------------------

    function test_SweepEthPaysCappedFeeAndDepositsTheRest() public {
        address dep = _predict();
        vm.prank(EXCHANGE);
        (bool ok,) = payable(dep).call{value: 3 ether}("");
        assertTrue(ok);

        uint256 relayerBefore = RELAYER.balance;
        (uint32 idx, bytes32 cm, uint128 deposited) = _sweepEth(FEE_CAP);
        assertEq(idx, 0);
        assertEq(deposited, 3 ether - FEE_CAP);
        assertEq(cm, DreggFiTypes.noteCommitment(DreggFiTypes.NATIVE_ASSET, 3 ether - FEE_CAP, OWNER_ROOT, APP_TAG, SALT24));
        assertEq(RELAYER.balance - relayerBefore, FEE_CAP);
        assertEq(vault.vaultLiability(DreggFiTypes.NATIVE_ASSET), 3 ether - FEE_CAP);
        assertEq(address(vault).balance, 3 ether - FEE_CAP);
        assertEq(dep.balance, 0);
        assertEq(address(factory).balance, 0);

        // The address keeps working after deployment: a stipend-limited `transfer` lands, and a second
        // sweep (no CREATE2 now) deposits it as a second note.
        StipendSender hot = new StipendSender();
        vm.deal(address(hot), 1 ether);
        hot.send(payable(dep), 0.5 ether);
        assertEq(dep.balance, 0.5 ether);
        (uint32 idx2, bytes32 cm2, uint128 dep2) = _sweepEth(0);
        assertEq(idx2, 1);
        assertEq(dep2, 0.5 ether);
        assertEq(cm2, DreggFiTypes.noteCommitment(DreggFiTypes.NATIVE_ASSET, 0.5 ether, OWNER_ROOT, APP_TAG, SALT24));
        assertEq(vault.nextLeafIndex(), 2);
    }

    function test_SweepErc20MeasuresReceivedBalanceAndPaysFeeInToken() public {
        address dep = _predict();
        usdc.mint(dep, 2_500e6);
        // Pre-existing factory dust must not be swept into anyone's note.
        usdc.mint(address(factory), 7);

        (uint32 idx, bytes32 cm, uint128 deposited) = _sweepUsdc(1e6);
        assertEq(idx, 0);
        assertEq(deposited, 2_499e6);
        assertEq(
            cm,
            DreggFiTypes.noteCommitment(DreggFiTypes.assetFromToken(address(usdc)), 2_499e6, OWNER_ROOT, APP_TAG, SALT24)
        );
        assertEq(usdc.balanceOf(RELAYER), 1e6);
        assertEq(usdc.balanceOf(address(vault)), 2_499e6);
        assertEq(vault.vaultLiability(DreggFiTypes.assetFromToken(address(usdc))), 2_499e6);
        assertEq(usdc.balanceOf(dep), 0);
        assertEq(usdc.balanceOf(address(factory)), 7);
        assertEq(usdc.allowance(address(factory), address(vault)), 0);
    }

    // ---------------------------------------------------------------------------------------
    // 3. Negative cases
    // ---------------------------------------------------------------------------------------

    function test_FeeAboveCapReverts() public {
        vm.deal(_predict(), 1 ether);
        vm.prank(RELAYER);
        vm.expectRevert(IDreggFiDepositFactory.RelayerFeeAboveCap.selector);
        factory.sweepEth(address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER, FEE_CAP + 1);

        usdc.mint(_predict(), 10e6);
        vm.prank(RELAYER);
        vm.expectRevert(IDreggFiDepositFactory.RelayerFeeAboveCap.selector);
        factory.sweepErc20(address(usdc), address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER, FEE_CAP + 1);
    }

    function test_ZeroBalanceAndFeeEatingEverythingRevert() public {
        vm.prank(RELAYER);
        vm.expectRevert(IDreggFiDepositFactory.ZeroAmount.selector);
        factory.sweepEth(address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER, 0);

        vm.prank(RELAYER);
        vm.expectRevert(IDreggFiDepositFactory.ZeroAmount.selector);
        factory.sweepErc20(address(usdc), address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER, 0);

        // A balance equal to the fee would deposit nothing.
        vm.deal(_predict(), FEE_CAP);
        vm.prank(RELAYER);
        vm.expectRevert(IDreggFiDepositFactory.ZeroAmount.selector);
        factory.sweepEth(address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER, FEE_CAP);
    }

    function test_OnlyTheBoundRescuerRescues() public {
        address dep = _predict();
        junk.mint(dep, 5 ether);
        vm.deal(dep, 0.01 ether);

        vm.prank(RELAYER);
        vm.expectRevert(IDreggFiDepositFactory.UnauthorizedRescuer.selector);
        factory.rescueErc20(address(junk), RELAYER, address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER);

        vm.prank(RELAYER);
        vm.expectRevert(IDreggFiDepositFactory.UnauthorizedRescuer.selector);
        factory.rescueEth(RELAYER, address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER);

        // Claiming to be the rescuer of a different parameter set moves a different (empty) address.
        vm.prank(RELAYER);
        vm.expectRevert(IDreggFiDepositFactory.ZeroAmount.selector);
        factory.rescueEth(RELAYER, address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RELAYER);
        assertEq(dep.balance, 0.01 ether);

        address safe = address(0xCAFE);
        vm.prank(RESCUER);
        assertEq(factory.rescueErc20(address(junk), safe, address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER), 5 ether);
        assertEq(junk.balanceOf(safe), 5 ether);
        vm.prank(RESCUER);
        assertEq(factory.rescueEth(safe, address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER), 0.01 ether);
        assertEq(safe.balance, 0.01 ether);
        assertEq(dep.balance, 0);
    }

    function test_SweeperIgnoresOtherCallersAndFactoryRefusesStrayEth() public {
        address dep = _predict();
        vm.deal(dep, 1 ether);
        _sweepEth(0); // deploys
        vm.deal(dep, 1 ether);
        // A direct command from anyone but the factory is a no-op.
        vm.prank(RELAYER);
        (bool ok,) = dep.call(abi.encode(bytes32(0), bytes32(uint256(uint160(RELAYER)))));
        assertTrue(ok);
        assertEq(dep.balance, 1 ether);
        // The factory takes no ETH outside a sweep.
        vm.prank(EXCHANGE);
        (bool okF, bytes memory ret) = address(factory).call{value: 1}("");
        assertFalse(okF);
        assertEq(bytes32(bytes4(ret)), bytes32(IDreggFiDepositFactory.UnknownSelector.selector));
        // Dirty ABI padding in `salt24` is refused.
        bytes memory dirty = abi.encodeWithSelector(
            IDreggFiDepositFactory.predictDepositAddress.selector, address(vault), OWNER_ROOT, APP_TAG, SALT24, FEE_CAP, RESCUER
        );
        dirty[4 + 96 + 31] = 0x01;
        (bool okD, bytes memory retD) = address(factory).staticcall(dirty);
        assertFalse(okD);
        assertEq(bytes32(bytes4(retD)), bytes32(IDreggFiDepositFactory.InvalidTerms.selector));
    }

    // ---------------------------------------------------------------------------------------
    // 4. Gas (cold storage, as in a transaction of its own)
    // ---------------------------------------------------------------------------------------

    function test_GasSweeps() public {
        address dep = _predict();
        vm.deal(dep, 1 ether);
        vmf.cool(address(vault));
        vmf.cool(address(factory));
        uint256 g = gasleft();
        _sweepEth(0.001 ether);
        emit log_named_uint("sweepEth first (CREATE2 + depositEth + fee)", g - gasleft());

        vm.prank(EXCHANGE);
        g = gasleft();
        (bool ok,) = payable(dep).call{value: 1 ether}("");
        emit log_named_uint("plain ETH transfer into the deployed address (execution only)", g - gasleft());
        assertTrue(ok);

        vmf.cool(address(vault));
        vmf.cool(address(factory));
        vmf.cool(dep);
        g = gasleft();
        _sweepEth(0.001 ether);
        emit log_named_uint("sweepEth again (deployed sweeper)", g - gasleft());

        usdc.mint(dep, 1_000e6);
        vmf.cool(address(vault));
        vmf.cool(address(factory));
        vmf.cool(dep);
        vmf.cool(address(usdc));
        g = gasleft();
        _sweepUsdc(1e6);
        emit log_named_uint("sweepErc20 (deployed sweeper)", g - gasleft());

        // A fresh address swept with ERC-20 first.
        address dep2 =
            factory.predictDepositAddress(address(vault), OWNER_ROOT, APP_TAG, bytes24(keccak256("s2")), FEE_CAP, RESCUER);
        usdc.mint(dep2, 1_000e6);
        vmf.cool(address(vault));
        vmf.cool(address(factory));
        vmf.cool(address(usdc));
        vm.prank(RELAYER);
        g = gasleft();
        factory.sweepErc20(address(usdc), address(vault), OWNER_ROOT, APP_TAG, bytes24(keccak256("s2")), FEE_CAP, RESCUER, 0);
        emit log_named_uint("sweepErc20 first (CREATE2)", g - gasleft());

        g = gasleft();
        _predict();
        emit log_named_uint("predictDepositAddress", g - gasleft());
    }
}

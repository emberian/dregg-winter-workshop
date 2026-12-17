// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

// Local settlement experiment. Integer test units, one sale, one earlier
// receivable. X is native Anvil wei. Only these fixture tokens are used.
interface NoonPool {
    function depositErc20AndCommit(address, uint128, bytes32, bytes32, bytes24)
        external returns (uint32, bytes32, bytes32);
}

abstract contract Units {
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    event Transfer(address indexed from, address indexed to, uint256 amount);
    event Approval(address indexed from, address indexed to, uint256 amount);

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        move(msg.sender, to, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        allowance[from][msg.sender] -= amount;
        move(from, to, amount);
        return true;
    }

    function move(address from, address to, uint256 amount) private {
        require(to != address(0));
        balanceOf[from] -= amount;
        balanceOf[to] += amount;
        emit Transfer(from, to, amount);
    }

    function mint(address to, uint256 amount) internal {
        totalSupply += amount;
        balanceOf[to] += amount;
        emit Transfer(address(0), to, amount);
    }

    function pay(address to, uint256 amount) internal {
        (bool ok,) = to.call{value: amount}("");
        require(ok);
    }
}

contract TestY is Units {
    constructor(address buyer) { mint(buyer, 40); }
}

// An independently funded, transferable receivable. Its owner can use it
// at the earlier deadline even if the NoonSeries never takes it.
contract Earlier is Units {
    uint256 public immutable due;
    TestY public immutable y;
    address public immutable buyer;
    address public immutable supplier;
    address payable public immutable successor;

    constructor(uint256 deadline, TestY quote, address seller, address purchaser) {
        due = deadline;
        buyer = purchaser;
        y = quote;
        supplier = seller;
        successor = payable(msg.sender);
    }

    function sell() external payable {
        require(msg.sender == supplier && block.timestamp < due && msg.value == 6 && totalSupply == 0);
        require(y.transferFrom(buyer, msg.sender, 24));
        mint(buyer, 6);
    }

    function retire(uint256 amount) private {
        require(amount != 0);
        balanceOf[msg.sender] -= amount;
        totalSupply -= amount;
        emit Transfer(msg.sender, address(0), amount);
    }

    function redeem(uint256 amount) external {
        require(block.timestamp >= due);
        retire(amount);
        pay(msg.sender, amount);
    }

    // The original terms explicitly permit prolonging the lock into this
    // one later series. No premature payment to the issuer or a free address.
    function extendLock() external {
        require(msg.sender == successor && block.timestamp < due);
        retire(6);
        pay(successor, 6);
    }
}

contract NoonSeries is Units {
    address public immutable issuer;
    NoonPool public immutable pool;
    TestY public immutable y;
    Earlier public immutable earlier;
    uint256 public immutable due;
    bool public funded;
    bool public sold;
    bool public assigned;
    bool public requireDirect;

    constructor(NoonPool p, TestY quote, address supplier, uint256 early, uint256 deadline) {
        require(block.chainid == 31337 && block.timestamp < early && early < deadline);
        issuer = msg.sender;
        pool = p;
        y = quote;
        earlier = new Earlier(early, quote, supplier, msg.sender);
        due = deadline;
    }

    function fund() external payable {
        require(msg.sender == issuer && !funded && msg.value == 10 && block.timestamp < due);
        funded = true;
    }

    function cancel() external {
        require(msg.sender == issuer && funded && !sold);
        funded = false;
        pay(issuer, 10);
    }

    // The buyer selects the backing constraint once. No holder has to
    // co-sign a later change that respects it.
    function buy(bytes32 owner, bytes24 salt, bool direct) external {
        require(funded && !sold && block.timestamp < due && owner != bytes32(0));
        sold = true;
        requireDirect = direct;
        require(y.transferFrom(msg.sender, issuer, 40));
        mint(address(this), 10);
        allowance[address(this)][address(pool)] = 10;
        pool.depositErc20AndCommit(address(this), 10, owner, 0, salt);
        require(balanceOf[address(pool)] == 10 && allowance[address(this)][address(pool)] == 0);
    }

    function assign(bool extend) external {
        require(msg.sender == issuer && sold && !assigned && block.timestamp < earlier.due());
        require(!requireDirect || extend);
        assigned = true;
        require(earlier.transferFrom(issuer, address(this), 6));
        if (extend) earlier.extendLock();
        pay(issuer, 6);
    }

    receive() external payable { require(msg.sender == address(earlier)); }

    function redeem(uint256 amount) external {
        require(block.timestamp >= due && amount > 0);
        balanceOf[msg.sender] -= amount;
        totalSupply -= amount;
        emit Transfer(msg.sender, address(0), amount);
        // Nobody has to wake up at the intermediate deadline.
        uint256 outstanding = earlier.balanceOf(address(this));
        if (outstanding > 0) earlier.redeem(outstanding);
        pay(msg.sender, amount);
    }
}

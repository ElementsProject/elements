#!/usr/bin/env python3
# Copyright (c) 2026 The Elements Project developers
# Distributed under the MIT software license, see the accompanying
# file COPYING or http://www.opensource.org/licenses/mit-license.php.
"""Test unblindrawtransaction on wallet-sent confidential outputs."""

from decimal import Decimal

from test_framework.test_framework import BitcoinTestFramework
from test_framework.util import assert_equal


class WalletUnblindRawTransactionTest(BitcoinTestFramework):
    def set_test_params(self):
        self.num_nodes = 2
        self.setup_clean_chain = True
        args = [
            "-blindedaddresses=1",
            "-initialfreecoins=2100000000000000",
            "-con_blocksubsidy=0",
            "-con_connect_genesis_outputs=1",
        ]
        self.extra_args = [args + ["-anyonecanspendaremine=1"], args]

    def add_options(self, parser):
        self.add_wallet_options(parser)

    def skip_test_if_missing_module(self):
        self.skip_if_no_wallet()

    def run_test(self):
        self.generate(self.nodes[0], 1)

        recipient = self.nodes[1].getnewaddress()
        send_amt = Decimal("11")
        txid = self.nodes[0].sendtoaddress(recipient, send_amt)
        raw_hex = self.nodes[0].getrawtransaction(txid)

        # Verify the raw tx has confidential non-fee outputs before unblinding.
        raw_decoded = self.nodes[0].decoderawtransaction(raw_hex)
        confidential_vouts = [
            out for out in raw_decoded["vout"]
            if "value" not in out and out["scriptPubKey"]["type"] != "fee"
        ]
        assert len(confidential_vouts) >= 2

        def assert_sender_unblinds(wallet_rpc):
            unblinded_hex = wallet_rpc.unblindrawtransaction(raw_hex)["hex"]
            decoded = self.nodes[0].decoderawtransaction(unblinded_hex)
            non_fee = [
                out for out in decoded["vout"]
                if out["scriptPubKey"]["type"] != "fee"
            ]
            assert all("value" in out and "asset" in out for out in non_fee)
            values = [Decimal(out["value"]) for out in non_fee]
            assert send_amt in values

        # Sender wallet recovers both change and third-party sent output.
        sender_wallet = self.nodes[0].get_wallet_rpc(self.default_wallet_name)
        assert_sender_unblinds(sender_wallet)

        # Still works after a node restart (persisted on CWalletTx).
        self.restart_node(0, extra_args=self.extra_args[0])
        sender_wallet = self.nodes[0].get_wallet_rpc(self.default_wallet_name)
        assert_sender_unblinds(sender_wallet)

        # A different wallet on the same node must not be able to unblind it.
        self.nodes[0].createwallet("other")
        other_wallet = self.nodes[0].get_wallet_rpc("other")
        other_unblinded_hex = other_wallet.unblindrawtransaction(raw_hex)["hex"]
        other_decoded = self.nodes[0].decoderawtransaction(other_unblinded_hex)
        other_confidential = [
            out for out in other_decoded["vout"]
            if "value" not in out and out["scriptPubKey"]["type"] != "fee"
        ]
        assert_equal(len(other_confidential), len(confidential_vouts))


if __name__ == "__main__":
    WalletUnblindRawTransactionTest(__file__).main()

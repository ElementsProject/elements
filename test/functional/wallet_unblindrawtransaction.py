#!/usr/bin/env python3
# Copyright (c) 2026 The Elements Project developers
# Distributed under the MIT software license, see the accompanying
# file COPYING or http://www.opensource.org/licenses/mit-license.php.

from decimal import Decimal

from test_framework.test_framework import BitcoinTestFramework


class UnblindSentOutputTest(BitcoinTestFramework):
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
        change = self.nodes[0].getrawchangeaddress()
        unspent = self.nodes[0].listunspent(0, 9999999, [], True, {"asset": "bitcoin"})
        unspent = [utxo for utxo in unspent if utxo["amount"] > Decimal("20")]
        assert unspent
        utxo = unspent[0]
        fee = Decimal("0.0001")
        send_amt = Decimal("11")
        change_amt = utxo["amount"] - send_amt - fee
        raw = self.nodes[0].createrawtransaction(
            [{"txid": utxo["txid"], "vout": utxo["vout"], "nValue": utxo["amount"]}],
            [{recipient: send_amt}, {change: change_amt}, {"fee": fee}],
        )
        blinded = self.nodes[0].blindrawtransaction(raw)
        signed = self.nodes[0].signrawtransactionwithwallet(blinded)
        assert signed["complete"]
        blinded_outputs = [
            output for output in self.nodes[0].decoderawtransaction(signed["hex"])["vout"]
            if "value" not in output and output["scriptPubKey"]["type"] != "fee"
        ]
        assert blinded_outputs
        self.nodes[0].sendrawtransaction(signed["hex"])

        unblinded = self.nodes[0].unblindrawtransaction(signed["hex"])["hex"]
        values = [
            Decimal(output["value"])
            for output in self.nodes[0].decoderawtransaction(unblinded)["vout"]
            if "value" in output
        ]
        assert send_amt in values


if __name__ == "__main__":
    UnblindSentOutputTest(__file__).main()

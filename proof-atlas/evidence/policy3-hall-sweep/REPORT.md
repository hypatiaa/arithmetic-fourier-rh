# Adding the reverse rank-10 exchange

Policy 3 adds exactly one directed edge type to the previous graph: a positive primitive-rank-10 shell can match a negative primitive-rank-8 shell. All prior rank links stay available. The actual Möbius signs, global adjacent denominator pairing, center distance, and radius \(1.151\sqrt X\) are the same. The budget is \(\lfloor\sqrt X\rfloor\).

**Every one of the 80,000,001 cutoffs from 170,000,000 through 250,000,000 passes.** The result includes 79,852,133 inherited passes and 147,868 newly certified passes. There are zero failures and zero undecided cutoffs.

## Exact first-failure witness

At \(X=179{,}851{,}282\), policy 2 leaves 13,412 against 13,410. With the reverse link, the optimum becomes **11,884**, with **1,526** units to spare. The number of matches rises from 3,412,537 to 3,412,919. The checked matching uses 558 reverse edges, while the Hall deficiency falls from 2,037 to 1,655 against the unchanged allowance of 2,036. The 556 positive rank-10 shells previously isolated have eligible neighbors in the new graph. The signed band remains \(-5260\).

The point solver checks a disjoint matching and a minimum vertex cover of the same size. A separate segmented Möbius sieve checks the actual shell signs, starting support parity, Hall subset, and union of its legal negative neighbors. This replays the optimum without rerunning the matching algorithm in the second program.

At \(X=201{,}677{,}873\), the independently replayed optimum drops from 14,428 to **13,124**, below 14,201. Its Hall deficiency falls from 3,755 to 3,429 against an allowance of 3,698. One optimal matching uses 663 reverse edges. The signed band is \(+596\), and the positive rank-10 isolation count is zero there as well.

## How the interval sweep is certified

At every fixed cutoff, the policy-2 graph is a subgraph of policy 3 with exactly the same weights and distance. All 79,852,133 old passes therefore retain their matching certificates. The 147,868 old failures receive new certificates in two containing intervals. The solver restricts each checked matching to active endpoints and legal distances at the respective cutoff.

| Retested span, inclusive | Certified residual at most | Budget at least | Certified slack at least |
| --- | ---: | ---: | ---: |
| 179,851,282–179,940,622 | 12,426 | 13,410 | 984 |
| 201,651,602–201,753,678 | 13,358 | 14,200 | 842 |

For each span, the solver records the worst ratio of the absolute residual upper bound to \(\sqrt X\). The audit uses the span's last cutoff for the residual upper bound and its first cutoff for the budget lower bound. The reported slack is conservative. The [cutoff verdicts](POLICY3_RANGES.tsv), [exact count and margin audit](SCOUT_POLICY3_AUDIT.json), and [Scout replay archive](SCOUT_POLICY3_RECEIPTS.tar.gz) hold the evidence.

This is a finite transport test with unconditional arithmetic. A uniform statement for arbitrarily large \(X\) still requires a Hall bound or an independent estimate of the signed Möbius band.


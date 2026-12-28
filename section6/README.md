# The optimal cost at the classical parameters, in Lean 4

[Paper](https://github.com/kzhang66/kzhang66.github.io/blob/fa45a5cc616ef5d317e7a691380f3e1f3716d66f/assets/Witsenhausen-Counterexample/main.pdf) ·
[doi:10.5281/zenodo.25402366](https://doi.org/10.5281/zenodo.25402366) ·
[Statements](BenchmarkChallenge.lean) · [Proofs](BenchmarkSolution.lean) · [Metadata](formalization.yaml)

**This folder is a migration to Lean 4.36, made for registration in Palomar. It contains no new results.**
The main Lean development is [assets/Lean](https://github.com/kzhang66/kzhang66.github.io/tree/master/assets/Lean),
in Lean 4.19. It is the one that the paper links to, and it already proves
[the results stated here](https://github.com/kzhang66/kzhang66.github.io/tree/master/assets/Lean/24-decimals).

This folder states and proves Theorem 6.1 of *A Constructive Solution to Witsenhausen's
Counterexample* (v14, December 18, 2026) in Lean 4 with Mathlib, together with the table of jumps
that precedes it. The parameters are $k=1/5$ and $\sigma=5$. The results of Sections 2–5, for general
$k,\sigma>0$, are in the [root of this repository](../README.md) and registered as
[PALOMAR-2026-12-23-000013](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000013). Both
parts formalize the same paper and use the same definitions.

The formal proof of this part was completed after version 14 of the paper. Before Theorem 6.1 and in
Appendix E, version 14 still says that the Lean proofs of the sharper lower bound, the jump locations
and the action estimates assume numerical inequalities and structural bounds. These assumptions are
now proved in Lean, and the theorems below have none. Their bounds are the printed ones.

## What is proved

Let $J^\star$ be the infimum of the cost over all pairs of Borel functions with finite cost, and
let $\iota$ be the explicit signal of the paper. It is odd, with nine polynomial branches on
$(0,70.5)$ and a constant value beyond, and the Chebyshev coefficients of the branches are written out in
[BenchmarkChallenge.lean](BenchmarkChallenge.lean). A signal $s$ has the fitted receiver
$h_s(y)=\mathbb E[s(X)\mid s(X)+Z=y]$, and $J(\iota)$ is the cost of $\iota$ with $h_\iota$. The
theorems are in the namespace `Witsenhausen`.

| Paper | Lean theorem | Statement |
| --- | --- | --- |
| Eq. (6.3) | `benchmark_reference` | $0.16692231009554064768261826809<J(\iota)<0.16692231009554064768261826810$. |
| Theorem 6.1, Eqs. (6.4) and (6.6) | `benchmark_cost` | $0<J(\iota)-J^\star<9.82\cdot10^{-26}$ and $0.166922310095540647682618169<J^\star<0.166922310095540647682618269$. To 24 decimal places, $J^\star=0.166922310095540647682618$. |
| Theorem 6.1, Eq. (6.5) and the bound after it | `benchmark_pair` | For every optimal pair and $\iota$ with its fitted receiver, run on the same $X$ and $Z$, the root mean square difference is below $1.3\cdot10^{-4}$ for the first actions and below $1.7\cdot10^{-4}$ for the second. At the same observation $\iota(X)+Z$, the receivers differ by less than $1.34\cdot10^{-7}$ in root mean square. |
| Section 6.3, table of jumps | `benchmark_jumps` | Every right-continuous optimal signal has exactly twelve jumps on $[-49.4,49.4]$, six on each side of zero, with the printed distances and heights. The heights increase away from the origin. |

### Correspondence with the paper

- The paper compares $\iota$ with an optimal signal $t$ and its fitted receiver $h_t$. The theorem
  `benchmark_pair` allows every receiver $h$ for which $(s,h)$ is optimal. The case $h=h_s$ is the
  printed statement.
- Jumps are stated for right-continuous versions, as in the first part. By `benchmark_pair`, every
  optimal signal agrees with such a version up to a null set. The version is strictly increasing, and
  hence `jump` is the difference of its one-sided limits.
- The error bounds in the table are proved as strict inequalities.
- Nothing is assumed about uniqueness. An optimal pair exists by the theorem `compactness` of the first
  part.
- The other statements of Section 6 and the numbered results of Appendix E are not part of these
  statements. The proof follows the argument of Appendix E, with smaller certificates of its own for
  the computer-assisted estimates.

The programs that produced the certificates need not be trusted. Lean's kernel checks every
certificate.

## Layout

| Path | Content |
| --- | --- |
| [BenchmarkChallenge.lean](BenchmarkChallenge.lean) | The statements, with every definition they use, over Mathlib alone |
| [BenchmarkSolution.lean](BenchmarkSolution.lean) | The same statements with their proofs |
| [WitsBenchmark/Statements.lean](WitsBenchmark/Statements.lean) | Proofs of these statements from the theorems of the library |
| [WitsBenchmark/Final.lean](WitsBenchmark/Final.lean) | Theorem 6.1 in the notation of the library |
| [WitsBenchmark/](WitsBenchmark) | The library of this part, 5,235 modules, in addition to [Wits/](../Wits) |

This folder is a Lake project of its own, and depends on the project in the root.

## Checking the proofs

With [elan](https://github.com/leanprover/elan) installed, run the following in this folder.

```sh
lake exe cache get
lake build
```

The build takes about 11 core-hours. With 32 parallel compilers it takes about 70 minutes and up to
110 GiB of memory. A comparison like that of the registry requires Linux with `bwrap`. From the root, run

```sh
bash scripts/verify-comparator.sh section6
```

This script uses the kernels that come with Lean 4.36. The registry takes con-ron from Lean 4.37.0-rc2,
which is much faster on the certificates of this part, and runs NanoDa as an advisory check with a time
limit.

## Relation to the original formalization

This part was first developed in Lean 4.19 and is published with the paper at
[kzhang66.github.io](https://github.com/kzhang66/kzhang66.github.io/tree/b2321facdb315cb9e37ca30cb1a0485922469a73/assets/Lean).
The modules in [WitsBenchmark/](WitsBenchmark) are a port to Lean 4.36 and its module system, with
smaller certificates for the computer-assisted estimates.

## License

[Apache-2.0](../LICENSE)

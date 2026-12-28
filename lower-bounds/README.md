# Lower bounds at other effort weights, in Lean 4

At $\sigma=5$ and four further effort weights $k$, the optimal cost $J^\star$ over all admissible pairs of
Borel control laws has the following strict lower bounds.

| $k$ | Lower bound for $J^\star$ | Statement | Proof |
| --- | --- | --- | --- |
| 0.1 | 0.0523036481898 | [Challenge.lean](https://github.com/kzhang66/witsenhausen-tenth/blob/main/Challenge.lean) | [witsenhausen-tenth](https://github.com/kzhang66/witsenhausen-tenth) |
| 0.3 | 0.3127834805198 | [Challenge.lean](k03/Challenge.lean) | [k03/](k03) |
| 0.4 | 0.4739682537791 | [Challenge.lean](k04/Challenge.lean) | [k04/](k04) |
| 0.5 | 0.6353741076769 | [Challenge.lean](k05/Challenge.lean) | [k05/](k05) |

The bounds for $k=0.2$ are part of Theorem 6.1, in [section6/](../section6). The case $k=0.1$ has a repository
of its own because of the size of its certificates.

Each folder is a Lake project that depends only on Mathlib, and uses the definitions of the model in the
[root of this repository](../README.md). These bounds are not numbered results of the paper.

This folder is a migration to Lean 4.36, made for registration in Palomar. It contains no new results. The same
bounds are already proved in Lean 4.19 in the main development,
[assets/Lean](https://github.com/kzhang66/kzhang66.github.io/tree/master/assets/Lean/other-parameter-lower-bounds).
The certificates for $k=0.3$, $0.4$ and $0.5$ here are smaller, so that they can be checked faster.

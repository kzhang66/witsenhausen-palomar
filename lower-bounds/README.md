# Lower bounds at other effort weights, in Lean 4

**The Lean proofs of these results are already complete in our main development
[assets/Lean](https://github.com/kzhang66/kzhang66.github.io/tree/master/assets/Lean), in Lean 4.19.
This folder migrates them to Lean 4.36 for registration in Palomar. It contains no new results.**
The main development already proves [the same bounds](https://github.com/kzhang66/kzhang66.github.io/tree/master/assets/Lean/other-parameter-lower-bounds).

At $\sigma=5$ and four further effort weights $k$, the optimal cost $J^\star$ over all admissible pairs of
Borel control laws has the following strict lower bounds.

| $k$ | Lower bound for $J^\star$ | Statement | Proof |
| --- | --- | --- | --- |
| 0.1 | 0.0523036481898 | [Challenge.lean](https://github.com/kzhang66/witsenhausen-tenth/blob/main/Challenge.lean) | [witsenhausen-tenth](https://github.com/kzhang66/witsenhausen-tenth) |
| 0.3 | 0.3127834805198 | [Challenge.lean](k03/Challenge.lean) | [k03/](k03) |
| 0.4 | 0.4739682537791 | [Challenge.lean](https://github.com/kzhang66/witsenhausen-four-tenths/blob/main/Challenge.lean) | [witsenhausen-four-tenths](https://github.com/kzhang66/witsenhausen-four-tenths) |
| 0.5 | 0.6353741076769 | [Challenge.lean](https://github.com/kzhang66/witsenhausen-five-tenths/blob/main/Challenge.lean) | [witsenhausen-five-tenths](https://github.com/kzhang66/witsenhausen-five-tenths) |

The bounds for $k=0.2$ are part of Theorem 6.1, in [section6/](../section6). The cases $k=0.1$, $0.4$ and
$0.5$ have repositories of their own.

Each proof is a Lake project that depends only on Mathlib, and uses the definitions of the model in the
[root of this repository](../README.md). These bounds are not numbered results of the paper.

The certificates are smaller than in the main development, so that they can be checked faster.

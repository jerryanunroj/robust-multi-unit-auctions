# Robust Multi-Unit Auctions

This repository contains the Lean formalization of the paper [*Robust Multi-Unit Auctions*](paper/robust-multi-unit-auctions.pdf) ([SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7870258)) by Jerry Anunrojwong. A seller has `k` identical units and faces `n` buyers whose values are i.i.d. draws from an unknown distribution on `[a,b]`. The paper finds the auction with the best worst-case guarantee and measures what the seller loses if she may use only simpler auctions.

Every theorem, proposition, lemma, corollary and numbered example in the paper and its electronic companion is proved here in Lean 4. There is no `sorry` and no project axiom. Every declaration depends only on the three standard axioms of Lean: `propext`, `Classical.choice` and `Quot.sound`.

## Build

You need [Elan](https://github.com/leanprover/elan), which installs the pinned version of Lean (4.30.0-rc2). Mathlib is pinned in `lake-manifest.json`. From this directory:

~~~sh
lake exe cache get
lake build
~~~

The first command downloads the compiled Mathlib files. The build of this project takes a few minutes. To check the axioms:

~~~sh
lake env lean Audit.lean
~~~

This goes through every declaration of the project, fails if one of them uses another axiom, and then prints the axioms of the main results.

## Where each result is

All names are in the namespace `RMUA`, and the files are in [RobustMultiUnitAuctions/](RobustMultiUnitAuctions/). In the comments of these files, a number in parentheses, such as (6) or (A-5), is an equation of the paper.

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1 | `theorem1`, `theorem1_formats`, `theorem1_lottery` | [Theorem1](RobustMultiUnitAuctions/Theorem1.lean) |
| Theorem 2 | `theorem2_printed` | [Lemma5](RobustMultiUnitAuctions/Lemma5.lean) |
| Theorem 3 | `theorem3_printed` | [PrintedForms](RobustMultiUnitAuctions/PrintedForms.lean) |
| Theorem 4 | `theorem4_printed`, `random_reserve_statics` | [PrintedForms](RobustMultiUnitAuctions/PrintedForms.lean), [ReserveStatics](RobustMultiUnitAuctions/ReserveStatics.lean) |
| Theorem 5 | `theorem5_printed` | [PrintedForms](RobustMultiUnitAuctions/PrintedForms.lean) |
| Theorem 6 | `theorem6_printed`, `theorem6` | [SupplyClaims](RobustMultiUnitAuctions/SupplyClaims.lean), [Theorem6](RobustMultiUnitAuctions/Theorem6.lean) |
| Proposition 1 | `proposition1` | [Proposition1](RobustMultiUnitAuctions/Proposition1.lean) |
| Proposition 2 | `Dem.proposition2`, `Dem.proposition2_formats`, `Dem.proposition2_cutoffs` | [Proposition2](RobustMultiUnitAuctions/Proposition2.lean) |
| Proposition 3 | `proposition3_i`, `proposition3_ii` | [SupplyClaims](RobustMultiUnitAuctions/SupplyClaims.lean) |
| Proposition 4 | `proposition4`, `no_saddle_point` | [OrderOfPlay](RobustMultiUnitAuctions/OrderOfPlay.lean), [SupplyClaims](RobustMultiUnitAuctions/SupplyClaims.lean) |
| Proposition 5 | `proposition5_i`, `proposition5_ii` | [SupplyClaims](RobustMultiUnitAuctions/SupplyClaims.lean) |
| Proposition 6 | `proposition6` | [Proposition6](RobustMultiUnitAuctions/Proposition6.lean) |
| Proposition 7 | `proposition7_i`, `proposition7_ii`, `large_bounds`, `large_limit_low`, `large_limit_high` | [LargeMarket](RobustMultiUnitAuctions/LargeMarket.lean), [LargeMarketOpt](RobustMultiUnitAuctions/LargeMarketOpt.lean) |
| Lemma 1 | `Bench_erLaw`, `Mechanism.lemma1_revenue_bound` | [EqualRevenue](RobustMultiUnitAuctions/EqualRevenue.lean), [RevenueBound](RobustMultiUnitAuctions/RevenueBound.lean) |
| Lemma 2 | `HV_strictAntiOn`, `HP_strictAntiOn`, `HV_lt_HP` | [Averages](RobustMultiUnitAuctions/Averages.lean) |
| Lemma 3 | `Lottery.HasDensities.layers`, `slope_strictAntiOn` | [Layer](RobustMultiUnitAuctions/Layer.lean), [Pooling](RobustMultiUnitAuctions/Pooling.lean) |
| Lemma 4 | `lemma4_printed`, `lemma4` | [AcceptBids](RobustMultiUnitAuctions/AcceptBids.lean), [Lemma4](RobustMultiUnitAuctions/Lemma4.lean) |
| Lemma 5 | `lemma5` | [Lemma5](RobustMultiUnitAuctions/Lemma5.lean) |
| Corollary 1 | `corollary1` | [Statics](RobustMultiUnitAuctions/Statics.lean) |
| Proposition A-1 | `theorem1_law`, `theorem1_lottery`, `theorem1`, `full_supply` | [Theorem1](RobustMultiUnitAuctions/Theorem1.lean), [FullSupply](RobustMultiUnitAuctions/FullSupply.lean) |
| Proposition B-1 | `propositionB1`, `reverse_order` | [PropositionB1](RobustMultiUnitAuctions/PropositionB1.lean), [Supplements](RobustMultiUnitAuctions/Supplements.lean) |
| Proposition C-1 | `theorem3` | [Theorem3](RobustMultiUnitAuctions/Theorem3.lean) |
| Proposition C-2 | `theorem4`, `mid_root` | [Theorem4](RobustMultiUnitAuctions/Theorem4.lean), [CapAvg](RobustMultiUnitAuctions/CapAvg.lean) |
| Definition 1 | `vickWins`, `poolWins`, `critPay` | [Auction](RobustMultiUnitAuctions/Auction.lean), [CriticalPrice](RobustMultiUnitAuctions/CriticalPrice.lean) |
| Definition 2 | `Mechanism.IsStandard` | [Model](RobustMultiUnitAuctions/Model.lean) |
| Example 1 | `example1` | [Illustrations](RobustMultiUnitAuctions/Illustrations.lean) |
| Appendix F | `generous_worse_all`, `generous_floor` | [SingleUnit](RobustMultiUnitAuctions/SingleUnit.lean) |
| Table 2 | `table2`, `proposition6_cutoffs32` | [Illustrations](RobustMultiUnitAuctions/Illustrations.lean), [ExampleRatio](RobustMultiUnitAuctions/ExampleRatio.lean) |
| Table 3 | `table3` | [Table3](RobustMultiUnitAuctions/Table3.lean) |

[COVERAGE.md](COVERAGE.md) also lists the figures and the claims without a number. [CORRESPONDENCE.md](CORRESPONDENCE.md) translates the notation and goes through the displayed equations.

## What the statements say

The definitions in [Model.lean](RobustMultiUnitAuctions/Model.lean) decide what the theorems mean, so start there.

* **Distributions.** `Laws a b` contains every Borel probability measure on `[a,b]`, including those with atoms and gaps.
* **Mechanisms.** `Mechanism n k a b` contains every direct mechanism that is feasible, dominant-strategy incentive compatible and ex post individually rational. It need not be symmetric, and payments may be negative. `CoinMechanism` describes the randomization explicitly, and [Implement.lean](RobustMultiUnitAuctions/Implement.lean) shows that the two descriptions agree.
* **Loss.** `loss lam M F` is the `λ`-regret, an extended real number, because expected payments may be `-∞`. `value` is the minimax value of a class, and `ratio` is its maximin ratio.
* **Interval.** Most theorems are stated for `[a,1]`, as in the paper. `normalization` and `theorem1_units` return to `[a,b]`.

Most names follow the paper. The lowest value is `a`, the cutoffs `a̲` and `a̅` are `aLow` and `aHigh`, and the benchmark is `Bench`. Lean names that contain a number, such as `theorem3`, use the numbering of the paper. [CORRESPONDENCE.md](CORRESPONDENCE.md) lists the symbols that are written differently.

The numbers in the paper, such as the entries of Table 3, are proved as inequalities between real numbers. The kernel evaluates the necessary bounds in exact rational arithmetic, so no floating-point computation is involved.

## Files

| File | Content |
| --- | --- |
| [paper/](paper/) | The paper with its electronic companion |
| [RobustMultiUnitAuctions/](RobustMultiUnitAuctions/) | The definitions, statements and proofs |
| [RobustMultiUnitAuctions.lean](RobustMultiUnitAuctions.lean) | Imports all of them |
| [Audit.lean](Audit.lean) | Checks the axioms behind every declaration |
| [COVERAGE.md](COVERAGE.md) | Every result and claim in the paper, with its Lean declarations |
| [CORRESPONDENCE.md](CORRESPONDENCE.md) | How the notation, the model and the displayed equations are written in Lean |
| [checks/KnownBound.lean](checks/KnownBound.lean) | A separate check of one displayed bound in Appendix D.4 |
| [numerics/](numerics/) | The grid computation behind the claim in Section 7.3 that standard mechanisms gain at most 1.3 points, with its output |

`lakefile.toml`, `lake-manifest.json` and `lean-toolchain` fix the versions of Lean and Mathlib.

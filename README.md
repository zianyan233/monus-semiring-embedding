# Finite Threshold Tests for Monus Extensions of Semirings

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25126781.svg)](https://doi.org/10.5281/zenodo.25126781)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Research note, 12 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Formalization](lean/) · [Lean transcript](verification/lean-output.txt) · [Exact computations](verification/python-output.txt) · [Result metadata](RESULT.json)

**Follow-up:** [Undecidability of Embedding Finite Semirings in Semirings with Monus](https://github.com/zianyan233/monus-embedding-undecidability) shows that no general algorithm can decide this embedding property from finite operation tables when multiplication need not commute, for both arbitrary and finite targets. The infinite family of tests below is a characterization, not a decision procedure.

## What the question asks

Paolo Aglianò asks in [Dagstuhl Seminar 25081, §4.3, pp. 105–106](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue02/25081/DagRep.15.2.89/DagRep.15.2.89.pdf#page=17) which semirings are subreducts of semirings with monus. The issue is not just whether the given carrier already contains the least supplement.

A unital semiring embeds if it has an injective map preserving zero, one, addition and multiplication into a semiring whose natural order is partial and where `x ∸ y ≤ z` iff `x ≤ y + z`. The natural comparison means that the larger element is the smaller one plus a supplement. No preservation of a pre-existing subtraction or reflection of order is required. We give both arbitrary and commutative target versions. We do **not** assume that multiplication distributes over monus.

## What the criterion tests

For each finite sample of *n* formal words, start with no forced comparisons. For at most *n*² rounds, add every comparison respected by all legal scalar rows. A row checks saturation of a sum by adding two integer weights and comparing with a common cap. For any fixed sample assignment, the remaining hit bits can be filled using directed reachability.

**The source embeds exactly when no finite sample forces two distinct input names to coincide.** The procedure guesses neither a target algebra nor its multiplication table. Words concatenate literally, with fresh letters for the formal sum and difference syntax. A row uses at most `2(n+1)` as its cap. Each round examines at most `(2n+3)^(n+1)` projected assignments, with graph and diagram work per assignment. The equivalent full matrix uses *n*² rows and at most `f(f(n))` columns, where `f(n)=n+3+5n²`.

The family of tests is infinite. Nonembedding has a finite obstruction; for computable presentations with decidable equality there is a search that terminates on negative inputs. No finite basis, input-dependent bound on the necessary sample size, or general decision algorithm is asserted.

## A sharp four-element example

At cardinality at most four, a naturally ordered semiring embeds exactly when it already has monus or every element squares to itself. For commutative targets the source must also commute. This theorem is structural, not an inference from enumeration.

On `{0,1,a,T}`, make every nonzero sum equal to `T`. Let zero absorb products, one be the unit, and `T` absorb products of nonzero factors. The choice `a²=a` embeds in a product of two capped integer chains. Changing just that entry to `a²=1` makes embedding impossible. Thus the full additive reduct alone cannot decide the question.

## Proof map

All declarations below are in namespace `MonusTest`.

| Main statement | Source |
| --- | --- |
| Additive separation with a common integer cap: `row` | [Caps](lean/Caps.lean), [Ranks](lean/Ranks.lean) |
| Syntax, actual target, both directions: `Embeds`, `rows_of_map`, `classification` | [Words](lean/Words.lean), [Necessity](lean/Necessity.lean), [Assembly](lean/Assembly.lean), [Classification](lean/Classification.lean) |
| Bounded finite matrix: `threshold_criterion`, `bounded_obstruction` | [Finite](lean/Finite.lean), [Checker](lean/Checker.lean), [Bounds](lean/Bounds.lean) |
| Single-row elimination and terminal comparison relation: `pruning_criterion`, `Bounds.terminal` | [Eliminate](lean/Eliminate.lean), [SensorBounds](lean/SensorBounds.lean) |
| Projected weight search and path criterion: `Net.seed_card`, `Net.reachable_iff`, `Net.graph_criterion` | [Reach](lean/Reach.lean) |
| Sharp examples and full classification through size four: `Twin.separation`, `SmallCases.four` | [Sharp](lean/Sharp.lean), [Proper](lean/Proper.lean), [Twin](lean/Twin.lean), [Boundary](lean/Boundary.lean), [SmallCases](lean/SmallCases.lean) |

The formalization constructs the quotient in the source universe. Necessity allows a target in any universe. The axiom-list corollary in the paper (the paragraph “Pure semiring implications”) and the asymptotic cost of the implementation are prose, not separate kernel theorems.

## Reproduction

Use Bash, Python 3, Git, elan and the pinned Lean 4.33.1 / Mathlib release. The manifest fixes Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
sha256sum -c SHA256SUMS
bash verification/python.sh
cd lean
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' *.lean | sort -u)
lake build
cd ..
bash verification/lean.sh
```

The last script compiles all 17 modules in dependency order with fresh local objects, treats warnings as errors and checks 52 axiom reports against the standard Lean axioms. See the [Lean](verification/lean-output.txt) and [Python](verification/python-output.txt) transcripts.

- [matrix.py](verification/matrix.py) checks supplied finite integer matrices, including a noncommutative relation semiring and malformed controls.
- [reach.py](verification/reach.py) runs fixed-sample elimination, reconstructs passing matrices, and compares the graph test with direct branching for small instances. The four names alone pass for both twins.
- [obstruction.py](verification/obstruction.py) certifies a 47-word obstruction by closing necessary implications, not by sampling rows. Its 308,945 local integer cases exhaust all scalar pairs at caps 0 through 96. It also checks an actual passing matrix on this sample for the other square.
- [small_pairs.py](verification/small_pairs.py) enumerates naturally ordered unital semirings of sizes one through four with labels zero and one fixed. At size four, 10 of 57 labelled tables lack internal monus; they give five classes up to relabeling. See [exact census](verification/small_pairs.json).

These scripts are separate checks. The mathematical classification does not depend on Python correctness. The paper builds with Tectonic and Latin Modern fonts.

This note and its code were developed with substantial AI assistance. Formal checking and independent computational replay do not establish priority or constitute peer review. See [citation](CITATION.cff) and [license](LICENSE).

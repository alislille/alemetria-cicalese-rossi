# Alemetria: Two Intervals Suffice for Optimal Search with Erroneous Answers: The Cicalese–Rossi Problem

A.V.Blinkova • RUDN University

Under what conditions do answers to questions justify selecting a single value of an attribute when some answers may be erroneous? For sociology, this concerns the relationship between a measurement procedure and the conclusion it warrants. In his analysis of the work of Yu. N. Tolstova, [N. S. Babich](https://soc4m.ru/index.php/soc4m/article/view/SCPQYW) treats measurement as modelling the relationship under study, rather than merely assigning numbers. In Alemetria, the condition for a justified conclusion is formulated in terms of decision preservation: the conclusion should not vary between states that are equally compatible with the observations. Unlike the earlier studies on [decision preservation](https://github.com/alislille/alemetria-decision-preservation) and [conclusions under data errors](https://github.com/alislille/alemetria-conclusions-under-data-errors), the present setting allows the researcher to select the next question in light of the answers already received.

The construction of the strategy draws on Alemetria's mathematical apparatus. The [Decision Preservation theorem](https://github.com/alislille/alemetria-decision-preservation/blob/main/P102_Lean_v1.0_RU.md#результат) highlighted the need to check preservation of compatibility separately in both branches of the tree. The [theorem on robustness of repetition plans](https://github.com/alislille/alemetria-conclusions-under-data-errors/blob/f5cdf9f4fa79ae0d473edda037de959c2f2a7541/README.md#selected-exact-statements) supplied the threshold of 2e+1 distinguishing answers and enabled us to establish why a precommitted plan is unsuitable. The [criterion for justified classification under observation errors](https://github.com/alislille/alemetria-conclusions-under-data-errors/blob/f5cdf9f4fa79ae0d473edda037de959c2f2a7541/README.md#selected-exact-statements) informed the requirement that the sets of admissible paths for distinct unknown values be disjoint. The recoverability criterion via projection in [LOC-AL, version 0.1, §8.2](https://zenodo.org/records/22863909) distinguished sufficient numerical state characteristics from interval geometry: equal class cardinalities alone do not determine the feasibility of a particular split. These results served as initial analytical criteria, not as direct imports into the final Lean file.

In the [formulation of F. Cicalese and M. Rossi](https://arxiv.org/abs/1708.08738v2), the task is to identify one of 2ᵐ ordered values by asking yes-or-no questions. We prove that, for every fixed number e ≥ 2 of allowable errors and all sufficiently large m, at each step it suffices to ask whether the unknown value belongs to the union of at most two intervals in the original ordering. Even under the worst-case placement of errors, the minimum number of questions is attained: the least integer q satisfying 2^m · Σ(i = 0, …, e) C(q, i) ≤ 2^q. Thus, the number of intervals need not grow with the number of errors: a constant upper bound is incompatible with the Θ(e) conjecture in the original paper's abstract and strengthens the O(e) upper bound proposed in its main text.

The threshold for m depends on e. This result does not establish that two intervals are always necessary. For an application to adaptive surveys, the guarantee requires a stable ordered attribute and an a priori justified bound on the number of errors. It establishes neither the reliability of an individual respondent's answers nor the validity of the scale.

**Author and AI contributions.** A.V.Blinkova formulated the original sociological problem, developed Alemetria's methodological framework, and selected the adaptive formulation to investigate the limits of justified conclusions. AI models constructed the two-interval search strategy, derived sufficient arithmetic slack from the Roth–Ridout theorem, and formalized the proof in Lean. A separate model checked the formal statement against the original source and reviewed the verification logs. The final theorem was checked in Lean 4.36 using an imported [formalized Roth–Ridout result](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/RothRidout.lean#L353-L358); the official Comparator/Palomar verification has not yet been run.

**Terms of use.** Author-owned text and code: [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/deed.ru). Commercial use of these materials is not permitted without separate authorization. This restriction does not apply to mathematical ideas as such; third-party libraries retain their own licenses.


## Formal statement and verification status

The formal conclusion is `RU8.PinnedRidout.two_intervals_all_fixed_error_budgets : RU8.Statement`. The definitions are in [RU8/Statement.lean](RU8/Statement.lean), the proof in [FinalCandidate.lean](FinalCandidate.lean), and the approved abstracts in [Russian](ABSTRACT_RU.md) and [English](ABSTRACT_EN.md).

The statement is unconditional in the Lean environment: no mathematical hypotheses remain beyond those explicitly stated in `RU8.Statement`. The external effective Roth–Ridout result is a credited imported theorem, not an assumed axiom. The mathematical target was independently compared with the cited original formulation. The development imported the 598 required upstream modules, completed strict elaboration of the final proof, and replayed its declarations with Lean's kernel in the pinned environment. The final theorem and its connecting declaration use only `propext`, `Classical.choice`, and `Quot.sound`.

For the source-only layout in this repository, the final module was strictly elaborated again against the already checked dependency artifacts (60.036 s, exit 0); the resulting 24,624-byte object was byte-identical to the earlier accepted object (SHA-256 `c7e5f77018f0e37eef34a89d235edd95126561cab00d90270d9f7eb47f04411b`). Lean's kernel replayed the new object successfully (44.020 s, exit 0). This reused the already built imports; it did not rebuild the 598 modules or perform a fresh end-to-end build.

These checks are not a human peer review, an independent second-kernel check of the entire release, a claim of priority, or a Palomar registration. The legacy upstream source currently prevents importing it into a Lean module-system submission; this repository intentionally preserves the checked legacy architecture. No Challenge/Solution comparator pair is supplied. The source comments on intermediate lemmas describe their local roles; the final theorem is the result claimed here.

### Reproduce

Use a Linux installation with Git, Python 3, Bash, elan and Lean 4.36.0 (revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The Lake files pin Mathlib and the separately licensed `Arithmetic` package (abc-lean) at full commit hashes. The manifest records all transitive package revisions. The verification script checks the exact source hashes and refuses altered dependency revisions. Dependencies are not vendored.

From the repository root:

```sh
elan toolchain install leanprover/lean4:v4.36.0
bash scripts/reproduce.sh
```

By default the script requests the official Mathlib cache before compiling the required upstream target and our sources; use `USE_MATHLIB_CACHE=0 bash scripts/reproduce.sh` to build without that request. This is a substantial computation. The earlier completed 598-module dependency build took approximately 16 hours 23 minutes of active computation on one constrained cloud machine; its final strict elaboration and replay took approximately 114 and 87 seconds, respectively, after dependencies had been built. These are historical measurements, not a clean-build benchmark for this layout. A reasonable provision is at least 16 GiB RAM and 30 GiB free disk; actual requirements vary. The reproduction script is an explicit build recipe starting from pinned sources, not evidence that a fresh clone has already been tested end-to-end. Intermediate modules can emit ordinary tactic-linter warnings; the auxiliary modules and final module are strictly elaborated with warnings as errors.

For a quick integrity check without starting Lean:

```sh
sha256sum -c SHA256SUMS
python3 scripts/check_pins.py --manifest-only
```

### Dependency credit and licensing

The imported theorem is from Luke Sernau's [abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16), a separately credited formalization building on the Alpöge–Anonymous–Claude development. Its own [Apache-2.0 license](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/LICENSE) and attribution notices remain in force. See also the original mathematical result of D. Ridout, [Rational approximations to algebraic numbers](https://doi.org/10.1112/S0025579300001182), Mathematika 4 (1957), 125–131. Mathlib and its packages retain their upstream licenses and attribution. The [LICENSE](LICENSE) here applies only to original author-owned code and text; it does not purport to change third-party terms.

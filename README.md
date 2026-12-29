# Alemetria: Two Intervals Suffice for Optimal Search with Erroneous Answers: The Cicalese–Rossi Problem

A.V.Blinkova • RUDN University

In sociology, researchers must justify the transition from observations to a conclusion about the attribute under study. Respondents' answers can contain errors, and the same set of answers may be compatible with several values of an attribute. This raises a methodological problem: which questions must be asked, and how many suffice, to rule out alternative values and justify identifying the unknown value even when answers are erroneous?

The work of [Yu. N. Tolstova](https://soc4m.ru/index.php/soc4m/article/view/3867) examines the foundations and conditions of applicability of sociological measurement. [N. S. Babich](https://www.soc4m.ru/index.php/soc4m/article/view/SCPQYW), in his analysis of Tolstova's theoretical legacy, elucidates measurement as model-based observation encompassing concept formation, the selection of observational means, and the interpretation of results. In this approach, the justification of a conclusion depends not only on the answers but also on which alternative states the measurement procedure itself can distinguish. Alemetria formalizes this problem in terms of decision preservation and the informational limitations of observations.

The proof draws on Alemetria's analytical principles: the [Decision Preservation theorem](https://github.com/alislille/alemetria-decision-preservation), the [theorem on robustness of repetition plans and the criterion for justified classification under observation errors](https://github.com/alislille/alemetria-conclusions-under-data-errors), and the [recoverability criterion via projection LOC-AL](https://zenodo.org/records/22863909). These principles enabled the transition from conditions for justified conclusions to the construction of an adaptive sequence of questions.

We consider the task of adaptively identifying one of 2ᵐ ordered values by binary answers, allowing at most e errors. [F. Cicalese and M. Rossi](https://arxiv.org/abs/1708.08738v2) posed the question of the number of intervals required to construct an optimal search strategy. A broader question concerning the optimality of bi-interval queries was formulated by [A. Pelc](https://doi.org/10.1016/S0304-3975%2801%2900303-6) in 2002.

We prove that, for every fixed e ≥ 2, there exists a threshold M(e) such that, for all m ≥ M(e), questions asking whether the unknown value belongs to the union of at most two intervals in the original ordered scale suffice. The strategy attains the information-theoretic minimum number of questions q, namely the least integer q satisfying

2ᵐ · Σᵢ₌₀ᵉ C(q,i) ≤ 2ᵠ.

The resulting constant upper bound is incompatible with the Θ(e) conjecture stated in the abstract of the original paper and strengthens the O(e) upper bound proposed in its main text. The result does not establish that two intervals are necessary and does not automatically extend to arbitrary m and e. In sociological research, the theorem establishes a mathematical bound on the efficiency of adaptive measurement of a stable ordered attribute when the error bound has been justified in advance; it does not establish the empirical validity of a scale or the reliability of answers.

The proof is implemented in the Lean 4.36.0 module system using the formalized [Roth–Ridout theorem](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/RothRidout.lean#L353-L358). Lean kernel verification completed successfully, with no unproved hypotheses in the final proof and no additional axioms beyond Lean's standard axioms.

**Author and AI contributions.** A.V.Blinkova: development of the scientific concept and theoretical-methodological foundations of Alemetria; formulation of the principle of justified conclusions through decision preservation across all states compatible with the observations; formulation of the research problem and selection of the Cicalese–Rossi problem to test the applicability of the developed apparatus. AI: construction of the two-interval strategy, derivation of arithmetic slack using the Roth–Ridout theorem, mathematical proof, formalization, and independent verification in Lean.

[Original code publication](https://github.com/alislille/alemetria-cicalese-rossi/tree/51d3c70a0488dad996107d7f6e25cd12929b6034). Author-owned materials are distributed under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/); commercial use without separate authorization is prohibited. This restriction does not apply to mathematical ideas as such. Third-party libraries retain their own licenses.

## Formal statement and verification status

This source candidate is a module-system port of the exact [published legacy proof](https://github.com/alislille/alemetria-cicalese-rossi/tree/51d3c70a0488dad996107d7f6e25cd12929b6034). The compared theorem is `RU8.PinnedRidout.two_intervals_all_fixed_error_budgets : RU8.Statement`. [Challenge](RossiCicalese/Challenge.lean) independently contains the statement and its necessary definitions, uses only approved Mathlib/core imports, and has the deliberate theorem hole required by this format. [Solution](RossiCicalese/Solution.lean) supplies the actual proof and does not import the Challenge. Its theorem body is byte-for-byte identical to the new checked FinalCandidate source. The two versions are not separate mathematical results.

The 598-module external closure and 28 independent project modules were strictly elaborated separately in Lean 4.36. The original final proof was strictly elaborated in the new module-system environment and then replayed by Lean's kernel: exit 0 in both cases (22.007 s and 46.032 s respectively, after imports had been built). The effective Roth–Ridout result, its connecting lemma and the final search theorem depend on only `propext`, `Classical.choice`, and `Quot.sound`. The separately named Solution in this package also passed strict elaboration (14.009 s) and kernel replay (58.071 s). The exact target declaration and recursive statement closure were compared locally using Lean 4.36’s `Lake.Check.compareAt`; equality passed. This check compares the actual target declaration and the exported type/dependency closure, not the entire exported proof. The official sandboxed Comparator and independent kernels must still be run. The local computer could not start the required bubblewrap isolation; no isolation was bypassed. These are local results, not official Comparator or Palomar verdicts, a human review, or evidence of priority.

## Mathematical proof outline

The universe is the original ordered finite line, and the remaining lie budget for each candidate is updated after each answer. The weight records its remaining compatible answer sequences through binomial sums. The construction splits the state using the original line without reordering or wrapping intervals, first controlling weight/approximation and then using sparse marked states and a bounded endgame. This produces the full exact-depth winning tree under the arithmetic slack whose sufficiency is proved in `RU8.GlobalConstruction`. The arithmetic part derives eventual slack for each fixed error budget and each residue class, using roots of binomial polynomials and the effective Roth–Ridout lower bound for rational approximants. `Bridge` and `CheckedInterface` express the specialization, and `RossiCicalese.Solution` proves its required premise by applying the actual upstream theorem, not an assumed axiom. Neither the result nor its proof asserts that two intervals are necessary in all cases.

## Related mathematical work

The two-error case was already addressed by [Mundici and Trombetta (1997)](https://www.sciencedirect.com/science/article/pii/S0304397597000303) and [Xing, Liu and Meng (2016)](https://doi.org/10.1016/j.dam.2015.12.007); we make no novelty claim for e=2 in isolation. [Pelc (2002), §9](https://doi.org/10.1016/S0304-3975%2801%2900303-6), discusses a broader bi-interval question on arbitrary universe sizes. The present theorem addresses the eventual power-of-two setting in the interval convention of Cicalese and Rossi; it does not settle Pelc's broader question in full. [Bereg (2025/2026)](https://doi.org/10.3390/proceedings2026135001) reports a three-interval result for three errors on bounded sizes. The recent work by [Jandhyala](https://doi.org/10.5281/zenodo.24526533) addresses even splitting of lie classes at arbitrary intermediate positions; its counterexamples for three or more lies concern a different assertion. The present proof does not assume universal optimality of equal splitting in every lie class, but uses a scalar weight, arithmetic slack, auxiliary potential bounds and an endgame condition.

## Reproduce

Use Linux, elan/Lean 4.36.0 (revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Git and Bash. The Lake manifest pins Mathlib and its complete package set. The 598-file abc-lean source closure is vendored as an explicit modified module-system port, with its exact upstream SHA, Apache LICENSE, NOTICE, ATTRIBUTION and diff. `SOURCE_PROVENANCE.json` identifies all source files and hashes. No compiled Lean artifacts or cache is included. A separate clean Lake rebuild is a reproduction recipe, not a claimed observed clean clone run.

```sh
sha256sum -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
lake build +RossiCicalese.Solution
lake env leanchecker -v RossiCicalese.Solution
bash scripts/verify-comparator.sh
```

The Comparator script prepares a separate local configuration for the toolchain’s NanoDa and con-ron checkers, as in the [official template](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh). It requires supported isolation and independent kernel resources. The submitted `comparator.json` remains unmodified. Do not treat a local import/replay test as its verified result. A fresh build may be substantial, including Mathlib if its cache is not present.

## Third-party components

The dependency theorem is from Luke Sernau’s [abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16), building on the Alpöge–Anonymous–Claude formal development. Only author-owned materials are covered by this repository’s CC BY-NC 4.0 license. The separate [vendor port](vendor/abc-lean-modular/PORTING.md) retains the full Apache-2.0 terms and original attribution and notice for that material. See its `upstream-to-modular.diff` for precise modifications. Mathlib and its dependencies retain their own licenses.

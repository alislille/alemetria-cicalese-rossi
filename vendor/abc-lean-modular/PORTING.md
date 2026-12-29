# abc-lean module-system port

The 598 files in `src/` are the required source closure of [abc-lean at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16), separately licensed Apache-2.0. Each modified file has a modification notice. The original LICENSE, NOTICE and ATTRIBUTION remain here. The exact source-to-source modifications are in `upstream-to-modular.diff`; `../../SOURCE_PROVENANCE.json` records per-file hashes. No legacy binary artifact is included. This is a modified port, not the unmodified upstream commit.

All 598 files were strictly elaborated anew as Lean 4.36 modules with the upstream Mathlib pin. The port makes imports/public definitions explicit and adjusts a small number of visibility and elaboration details (explicit already-present arguments and reductions). No theorem statement or mathematical assumption is weakened. The final package adds only the leading modification notice to each of those checked source files; stripping precisely that notice gives the byte-identical verified file. The actual dependency theorem is `Subspace.effective_roth_ridout` in `src/New/Corollaries/Subspace/RothRidout.lean`.

The author-owned repository's CC BY-NC 4.0 does not apply to this directory; original upstream Apache-2.0 and referenced material's applicable licenses remain in force.

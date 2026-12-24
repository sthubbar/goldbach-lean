# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Helfgott major arcs entry needs:
341 modules, the import closure of
`LeanLab.HelfgottMajor.SplitGaussian123.major_arcs_of_book_zero_count`, in
`LeanLab/HelfgottMajor/SPLIT_tail_mass_of_book_zero_count.lean`. They are taken from the lab at
commit 551beb769dbc03baea5dd0958497db0cf6583a18, where the root was merged at 7eaffab7e6 on
2026-12-12 from lab task codex-task803, on Lean and Mathlib v4.35.0, and converted to the Lean
module system for Lean and Mathlib v4.35.0-rc3. The root proves Theorem 1.1 on page 3 of H. A.
Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897 v4, from two hypotheses, and
nothing else. Binary Goldbach remains open; nothing here claims it.

## Who wrote the code

* The lab code was written by AI agents of the Lean Lab under Steve Hubbard's direction: mainly
  Claude by Anthropic, with Codex by OpenAI and other lab prover agents. Codex wrote the root in
  lab task 803 and the files whose headers name a CODEX task. Files whose headers say only that
  AI wrote the Lean code come from the lab's route runs and repairs, which run Claude; some of
  their proofs may be by Codex or other lab prover agents.
* Ported code was written by its authors, listed below and in THIRD_PARTY.md; the lab only
  ported it.
* Claude did the packaging for this repository.

## Ported code

* `LeanLab/PNTPort/StrongPNT/`, 16 files, from PrimeNumberTheoremAnd commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0, written by the PrimeNumberTheoremAnd
  project contributors: Mellin calculus, residue calculus on rectangles, bounds for ζ, the
  conjugation symmetry of ζ'/ζ and the strong prime number theorem. Each file carries a notice.
  They are the files of the Bhowmik and Grimmelt 2026 entry, except as noted for
  `Tactic/AdditiveCombination.lean` below. `StrongPNT/Bridge.lean` is lab-written.
  `StrongPNT/Auxiliary.lean` keeps its upstream line, Copyright (c) 2024 Michael Stoll, author
  Michael Stoll.
* `LeanLab/PNTSieve/AuxResults.lean`, `Basic.lean`, `Selberg.lean`, `SelbergBounds.lean` and
  `BrunTitchmarsh.lean`, from the same commit, Apache-2.0, written by Arend Mellendijk: the
  Selberg sieve, its bounds and the Brun-Titchmarsh inequality. Each file keeps its copyright line
  and carries a notice of the port. They are the copies in the Gallagher 1975 entry.
  `PNTSieve/BrunTitchmarshAP.lean` is lab-written.
* Other lab files, among them `PNTPort/PsiChi/SmoothedDirichlet.lean` and several files of
  `PNTPort/DirichletZF/` and `PNTPort/ZetaZeros/`, are lab code that uses or adapts lemmas of
  the ported StrongPNT files and says so in its header.

## The two tactic files

`PNTPort/StrongPNT/ResidueCalcOnRectangles.lean` uses the `additive_combination` tactic, so
`Tactic/AdditiveCombination.lean` and `Tactic/LinearCombinationPrime.lean`, which it imports,
are vendored. In the lab both files carried, inside the usage example of the tactic's
docstring, the upstream example that declares `qc : ℚ` and `hqc : qc = 2*qc` as global
constants by the `axiom` keyword. That text is a comment and declares nothing, but to keep the
keyword out of the entry:

* `Tactic/LinearCombinationPrime.lean` is a re-export of Mathlib's
  `Mathlib.Tactic.LinearCombinationPrime`, which Mathlib v4.35.0-rc3 has, so the lab copy of
  the tactic and its docstring, from the example to the end, are not in the entry.
* In `Tactic/AdditiveCombination.lean` the last docstring example now takes `qc` and `hqc` as
  hypotheses of the example, with a line saying so. The Lean code of the tactic is unchanged.

## Changes made for this repository

* Every file is in the Lean module system: a `module` header, `public import`, and
  `@[expose] public section`, or `public meta section` for tactic files. `#print axioms` lines
  are removed.
* The lab states results of the literature that it has not proved with placeholder proofs, so
  that other lab files can cite them, and some lab leaves were left open. None is used by the
  root. Declarations whose proofs were left open and that the root does not use were removed
  from the copy, from these files: `DERZ1997/Statements.lean`, `Dudek2014/Statements.lean`,
  `GRHComputations/Statements.lean`, `HeathBrown1985/Lemma2.lean`,
  `HelfgottArcs/Statements.lean`, and in `HelfgottMajor/`: `BookZeroSplit1122.lean`,
  `DQSaddleSegmentBound.lean`, `Decomp269a.lean`, `Decomp457b.lean`, `Decomp503a.lean`,
  `Gaussian123Base.lean`, `Lemma41Leaf123.lean`, `MainLemma41Split123.lean`,
  `MainTail123.lean`, `PV420Split1122.lean`, `PVCases1122.lean`, `PVEvenTrunc1122.lean`,
  `Prep1121ContourRect.lean`, `Prep1122BinetSplit.lean`, `S11TailSmallLayer.lean`,
  `S11TailSplit.lean`, `S16LargeCount.lean`, `S16LargeNumeric.lean`, `S16LargeSide.lean`,
  `S16OneSided.lean`, `SPLIT_Gaussian123Base_residue_log_derivative_bound.lean`,
  `SPLIT_principal_contour_identity.lean`, `SPLIT_residue_log_derivative_bound.lean` and
  `ZeroCount1623.lean`, the last with the lab's leaf `book_zero_count`, which the root takes as
  its hypothesis instead.
  Removing a declaration also removes every declaration that cites it, and the `example`
  checks that compare it with another statement. Four leaves that the root's chain names only
  through `type_of%`, `Lemma41Leaf123.lemma_4_1_gaussian_corrected`,
  `MainTail123.tail_mass_bound_leaf`, `SplitGaussian123.tail_mass_of_corollary` (in
  `Gaussian123Base.lean`) and `Lemma41Corrected123.low_zero_bound_slack`, the last two with lab
  proofs that rest on open leaves, are kept as named `Prop` definitions (statements, no proof),
  in the same way as `MainHyps123.BookZeroCount`; the `type_of% @` uses of the last two now
  name the `Prop` directly. The declarations removed, by file:

  - `DERZ1997/Statements.lean`: `zinoviev`, `derz_lemma`, `dtr`, `derz_main`
  - `GRHComputations/Statements.lean`: `platt`
  - `HelfgottArcs/Statements.lean`: `minorArcs_small`, `minorArcs_large`, `major_1_1`, `major_1_2`, `major_1_3`, `major_1_4`, `major_1_4_q1`, `helfgottInput`, `major_1_1'`
  - `HelfgottMajor/BookZeroSplit1122.lean`: `book_395_nontrivial`, `zeta_first_zero`, `zeta_362_363_first`, `zeta_362_363_second`, `zeta_case`, `book_zero_count_assembled`, 1 example check
  - `HelfgottMajor/Decomp123.lean`: `gaussian_explicit_estimate`, `theorem_1_1`
  - `HelfgottMajor/Decomp457b.lean`: `principal_log_weight_budget`, `principal_log_weight_L2`, `principal_contour_bound`
  - `HelfgottMajor/Decomp526a.lean`: `signed_count_bound`, `middle_mass_small_product`, `middle_mass_small_height`, `middle_mass_large`, `middle_mass_bound`
  - `HelfgottMajor/Gaussian123Base.lean`: `very_low_mass_bound`, `middle_mass_bound`, `lemma_4_1_gaussian`, `explicit_formula_of_pieces`, `tail_shell_count_le_quadratic`, `tail_mass_integral`, `residue_log_derivative_bound`, `residueMain_bound`
  - `HelfgottMajor/Decomp269a.lean`: `high_zero_bound`, `gaussian_explicit_estimate`, `low_zero_bound`, `explicit_formula_remainder`
  - `HelfgottMajor/DecompJ1124.lean`: `explicit_formula_remainder_E`, `explicit_formula_remainder`
  - `HelfgottMajor/Lemma41Corrected123.lean`: `explicit_formula_remainder_corrected`, `gaussian_explicit_estimate_corrected`
  - `HelfgottMajor/Lemma41Frontier1122.lean`: 1 example check
  - `HelfgottMajor/MainBook123.lean`: 8 example checks
  - `HelfgottMajor/MainHyps123.lean`: `book_zero_count_named_match`
  - `HelfgottMajor/MainLemma41Split123.lean`: `vertical_integral_bound`, `lemma_4_1_gaussian_corrected_of_leaves`, `lemma_4_1_gaussian_corrected_of_leaves_type_match`
  - `HelfgottMajor/MiddleSlack123.lean`: `middle_mass_bound_slack`
  - `HelfgottMajor/MainTail123.lean`: `tail_mass_of_corollary_of_book`, 1 example check
  - `HelfgottMajor/PV420Split1122.lean`: `pomerance_even_case`, `pomerance_odd_case`, `polya_vinogradov_4_20`
  - `HelfgottMajor/PV420Wire1122.lean`: `polya_vinogradov_4_20`
  - `HelfgottMajor/PolyaVinogradov123.lean`: 3 example checks against removed declarations
  - `HelfgottMajor/PVCases1122.lean`: `even_truncated`, `odd_truncated`, `pomerance_even_case`, `pomerance_odd_case`, 2 example checks
  - `HelfgottMajor/PVCotTail1122.lean`: 1 example check
  - `HelfgottMajor/PVEvenTrunc1122.lean`: `cot_tail`, `even_truncated`, 1 example check
  - `HelfgottMajor/PVEvenWire1122.lean`: `even_truncated`, `pomerance_even_case`, 2 example checks
  - `HelfgottMajor/PVLemmasWire1122.lean`: `polya_vinogradov_4_20`
  - `HelfgottMajor/PVOddChainWire1122.lean`: 2 example checks
  - `HelfgottMajor/PVOddTrunc1122.lean`: 1 example check
  - `HelfgottMajor/PVTailWire1122.lean`: 4 example checks
  - `HelfgottMajor/Prep1121ContourRect.lean`: `poles_off_origin`
  - `HelfgottMajor/S11TailFinal.lean`: `small_side_mass_le_final`, `tail_mass_of_corollary_S11c`, 1 example check
  - `HelfgottMajor/S11TailLemma43.lean`: `up_count_le_hc`, `one_sided_small_env`, `lemma_4_3_small_env_S11`, 1 example check
  - `HelfgottMajor/S11TailSmallLayer.lean`: `smallEnv_eq_integral`, `small_ibp`, `small_density_le`, `lemma_4_3_small_env_layer`, 1 example check
  - `HelfgottMajor/S11TailSmallProofs.lean`: `lemma_4_3_small_env_proved`, 4 example checks
  - `HelfgottMajor/S11TailSplit.lean`: `lemma_4_3_small_env`, `small_side_mass_le`, `large_side_mass_le`, `tail_mass_of_corollary_S11`, 1 example check
  - `HelfgottMajor/S11TailWire.lean`: `small_side_mass_le_wired`, `tail_mass_of_corollary_S11b`, 1 example check
  - `HelfgottMajor/S16LargeCount.lean`: `up_count_le_hc`, `lemma_16_9_one_sided`, `lemma_16_9_one_sided_zeta`, `lemma_16_9_large_side_S16`, `lemma_16_9_large_side_zeta_S16`, 2 example checks
  - `HelfgottMajor/S16LargeNumeric.lean`: `large_scalar`, `large_scalar_zeta`, `large_budget_numeric_S16`, `large_budget_numeric_zeta_S16`, 2 example checks
  - `HelfgottMajor/S16LargeSide.lean`: `up_count_le_hc`, `lemma_16_9_one_sided_s16`, `lemma_16_9_large_side`, `lemma_16_9_large_side_zeta`, `large_budget_numeric`, `large_budget_numeric_zeta`, `large_side_mass_le_S16`, `tail_mass_of_corollary_S16`, 2 example checks
  - `HelfgottMajor/S16OneSided.lean`: `up_count_le_hc`, `up_count_le`, `up_count_le_zeta`, `lemma_16_9_one_sided_S16`, `lemma_16_9_one_sided_zeta_S16`, 2 example checks
  - `HelfgottMajor/S16TailClosed.lean`: `large_budget_numeric_closed`, `large_budget_numeric_zeta_closed`, `large_side_mass_le_closed`, `tail_mass_of_corollary_closed`, 4 example checks
  - `HelfgottMajor/S16TailFinal.lean`: `lemma_16_9_large_side_final`, `lemma_16_9_large_side_zeta_final`, `large_side_mass_le_final`, `tail_mass_of_corollary_final`, 4 example checks
  - `HelfgottMajor/S16TailWired.lean`: `lemma_16_9_one_sided_wired`, `lemma_16_9_one_sided_zeta_wired`, `lemma_16_9_large_side_wired`, `lemma_16_9_large_side_zeta_wired`, `large_side_mass_le_wired`, `tail_mass_of_corollary_wired`, 6 example checks
  - `HelfgottMajor/ResidueZeros123.lean`: `explicit_formula_of_pieces_of_zeros`
  - `HelfgottMajor/SPLIT_explicit_formula_remainder_E.lean`: `explicit_formula_remainder_E_zero_frequency`, `explicit_formula_remainder_E_principal_conductor`, `explicit_formula_remainder_E_small_shift`, `explicit_formula_remainder_E_large_shift`, `explicit_formula_remainder_E_split`
  - `HelfgottMajor/SplitGaussian123.lean`: `high_zero_bound`, `explicit_formula_remainder`, `low_zero_bound`
  - `HelfgottMajor/S16UpCount.lean`: `up_count_le_S16`, `up_count_le_zeta_S16`, 2 example checks
  - `HelfgottMajor/SPLIT_Gaussian123Base_residue_log_derivative_bound.lean`: `residue_finite_period_supply`
  - `HelfgottMajor/SPLIT_Gaussian123Base_tail_mass_of_corollary.lean`: `tail_mass_window_nonneg_shift`
  - `HelfgottMajor/SPLIT_residue_log_derivative_bound.lean`: `log_derivative_norm_le`, `residue_log_derivative_bound_split`
  - `HelfgottMajor/SPLIT_tail_mass_window_nonneg_shift.lean`: `wtw_lower_count_le`, `tail_window_lower_bookEnv_sum_le`
  - `HelfgottMajor/ZeroCount1623.lean`: `book_zero_count`, `zero_count_two_sided`, `arxiv_zero_count`, `very_low_count`, `strip_count`
* Fixes for Mathlib v4.35.0-rc3. The lab builds on Lean v4.35.0; this entry builds on
  v4.35.0-rc3, where these proof steps needed changes. Statements are unchanged.

  - `HelfgottMajor/PVOddSmall1122.lean`, `odd_small`, case `q = 2`: the `rw` on
    `(-1 : ZMod 2)` no longer matches; replaced by `convert map_one χ using 2 <;> decide`.
  - `HelfgottMajor/PVCases1122.lean`, `odd_small`, case `q = 2`: the same change.
  - `HelfgottMajor/StripBound123.lean`, `strip_bound_of_le`: the final `linarith` needs more
    time; `set_option maxHeartbeats 800000 in` on that one declaration.
  - `VanDerCorput1939/Statements.lean`, `euler_factor`: `field_simp` leaves a goal; replaced by
    explicit `one_add_div`, `one_sub_div`, `div_mul_div_comm`, `div_eq_div_iff` and `ring`.
  - `HelfgottMajor/Decomp510a.lean`, `exists_primitive_odd_mod163`: the `rw` with
    `quadraticChar_neg_one` no longer matches; replaced by `refine (quadraticChar_neg_one _).trans ?_`.
  - `ChebyshevExplicit/Psi30.lean`: `Nat.Prime.dvd_factorial` is no longer imported
    transitively; added `import Mathlib.Data.Nat.Prime.Factorial`.
  - `HelfgottMajor/DQSaddleSegmentBound.lean`: `field_simp` leaves goals in `c1_mul_radius`
    (closed with `mul_div_cancel_left₀`) and in two `hQv` steps (closed with `div_mul_cancel₀`
    and `0 < v ^ 2 - v`).
  - `HardyLittlewood1923/EulerE.lean`, `local_identity`, and
    `HelfgottMajor/Decomp639Contour.lean`, `a33_c1_mul_rho_u`, with its twin
    `HelfgottMajor/Prep1121A33Reduce.lean`, `c1_mul_rho_u`: `field_simp` leaves an inverse;
    replaced by explicit `one_add_div`, `one_sub_div`, `div_div`, `div_mul_div_comm`,
    `div_eq_div_iff` or `div_eq_iff`, and `ring`.
  - `HelfgottMajor/SPLIT_bookE_hasDerivAt.lean`, `hd`: `field_simp` leaves `(u - 1) / (u - 1) = 1`;
    closed with `div_self`.

## What is proved and what is assumed

`major_arcs_of_book_zero_count (hB : MainHyps123.BookZeroCount) : Decomp123.Theorem11`, and
`Theorem11` quantifies over `hG : HelfgottInput`. The two hypotheses are arguments, never
axioms. `BookZeroCount` is the zero count of display 3.95, page 86, of Helfgott's book, Part I:
`N(T, χ) = T/(2π) log(qT/(2πe)) + O*(0.15 log qT + 3.389)` for primitive χ and `T ≥ 1`.
`HelfgottInput` is Platt's verification of GRH as Helfgott quotes it in the paper: zeros with
`0 < Re s < 1` lie on `Re s = 1/2` up to height `10^8/q` for odd `q ≤ 3·10^5`, and up to
`max(10^8/q, 200 + 7.5·10^7/q)` for even `q ≤ 4·10^5`. `#print axioms` of the root gives exactly
`propext`, `Classical.choice` and `Quot.sound`.

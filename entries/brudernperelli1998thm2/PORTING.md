# Provenance of the LeanLab files

`LeanLab/` is the part of Steve Hubbard's Lean Lab that the Brüdern and Perelli 1998 Theorem 2
entry needs: the import closure of `LeanLab.ExceptionalSet.Lemma9Proved1129`, 428 modules and
about 128700 lines, taken from lab main at commit 120103be91, which builds on Lean and Mathlib
v4.35.0, and converted to the Lean module system for Lean and Mathlib v4.35.0-rc3. The root
proves `U1539.KaracubaSplit.theorem2_proved`, Theorem 2 of J. Brüdern and A. Perelli, Goldbach
numbers in sparse sequences, Ann. Inst. Fourier 48, 1998, pages 353 to 378, page 354, with no
hypothesis. Goldbach's problem remains open; nothing here claims it.

## What changed from version 1

Version 1, registered as PALOMAR-2026-11-19-000032, proved `U1539.theorem2_of_named_dq5`, Theorem
2 from the explicit hypothesis `Lemma10DQ5`, the paper's Lemma 10 on pages 370 and 371, which is
Theorem 1 of A. A. Karacuba, Trudy Mat. Inst. Steklov 112 (1971) 241-255, page 244. It had 4
modules. Since then the lab has proved Lemma 10: Karacuba's Lemma 2 on pages 243 to 244 for
degrees `n ≥ 12`, with the triangular elimination of I. M. Vinogradov's 1947 monograph, Chapter
VI, pages 99 to 100, the mean value theorem of Karacuba's Lemma 1, a padding of the degrees below
12 to degree 12, and the assembly of Theorem 1 on page 248. Version 2 therefore:

* compares `U1539.KaracubaSplit.theorem2_proved : Theorem2`, with no binder, instead of
  `theorem2_of_named_dq5 (h10 : Lemma10DQ5) : Theorem2`;
* drops `KClass`, `Lemma10DQ5` and `theorem2_of_named_dq5` from the Challenge and the comparator
  file; `F`, `eC`, `expSumF` and `Theorem2` are restated exactly as in version 1;
* carries the whole closure, 428 modules, instead of 4. The four files of version 1,
  `ExceptionalSet/BrudernPerelli1998`, `State1539Data264`, `Decomp1539a` and `DQ5Decisions`, are
  in the closure and are replaced by their copies at the new lab commit; no version 1 file was set
  aside. `DQ5Decisions` keeps the lab's import of `State1539` and `UpJ200.Decomp527a`, which
  version 1 had cut.

## Who wrote the code

* The lab code was written by AI agents of the Lean Lab under Steve Hubbard's direction, mainly
  Claude by Anthropic, as the file headers say. The five files of the lab burst of 2026-11-29,
  `SPLIT_fable1129_weyl_estimate`, `SPLIT_fable1129_weyl_estimate2`, `Lemma9EndToEnd1129`,
  `SmallCasePad1129` and `Lemma9Proved1129`, which close Karacuba's Lemma 2 and the chain to
  Theorem 2, were written by Claude Fable 5.2.
* Codex by OpenAI wrote, in lab tasks named in the headers: the proof bodies of the 25 leaf lemmas
  of `ExceptionalSet/Decomp1539a` (task 140, GPT-6 Codex, statements unchanged); the files
  `HardyLittlewood1923/Cover448`, `Geometry448`, `Decomp105`, `Decomp276a`, `Decomp296Farey` and
  `Decomp354h`; `Tchudakov1938/Decomp113`, `Decomp113b`, `Decomp362f`, `Euler113`,
  `Lemma4Abs113`, `Positive113` and `PrimeValues113`; `Zinoviev1997/TotientTail`; and the port of
  `BakerHarmanPintz1997/PortedVanDerCorput` (task 219).
* `BakerHarmanPintz1997/PortedVanDerCorput.lean` is ported from the Prove2Me submission
  `ExponentialSums.vdC_second_derivative`, Copyright 2026 Jason Hickey, authors Jason Hickey and
  Claude, Apache-2.0; the file keeps its copyright and licence lines. Its part on interval and
  iterated differencing is by Shuze Chen, from openai/math, commit 1581d4c, Apache-2.0.
* Commit messages of the lab's Open Math OS runner name DeepSeek V4.1 Flash for proofs of leaf
  lemmas, in files such as `KarLemma2Split`, `SPLIT_s5_S5_03_mvt_range` and
  `SPLIT_leaf_s1_case`.
* Gemini, Google, run as Jules: `Perelli1996/Triad22.lean`, and smaller parts of
  `Perelli1996/DecompJ228`, `ExceptionalSet/DecompJ200` and `BhowmikGrimmelt2026/DecompJ249`.
* Lab FREE runs, commits co-authored by Copilot: `ExceptionalSet/ParityDetector3382.lean` and
  `ExceptionalSet/WBoundMoments1678.lean`.
* `PNTPort/StrongPNT/`, all but the lab-written `Bridge.lean`, and `PNTSieve/`, all but the
  lab-written `BrunTitchmarshAP.lean`, are ported from PrimeNumberTheoremAnd, see THIRD_PARTY.md.
  The other folders under `PNTPort/` are lab-written, except that `PsiChi/SmoothedDirichlet.lean`
  is adapted from the ported `StrongPNT/MediumPNT.lean`, commit
  c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0, original authors the
  PrimeNumberTheoremAnd project contributors; some of their docstrings say which
  PrimeNumberTheoremAnd argument they follow.
* Claude Opus 5.5 did the packaging for this repository.

## Where the files come from

* 129 modules are taken from `entries/helfgottmajor` of this repository, which carries the same
  lab files converted for v4.35.0-rc3: every file under `PNTPort/` except `Gallagher/Basic`, all
  of `PNTSieve/` and `Routes/`, 25 files of `HardyLittlewood1923/`, 4 of `HeathBrown1985/`, 6 of
  `VanDerCorput1939/`, and `ChebyshevExplicit/Psi30`, `ChenExplicit/Statements`,
  `Common/Goldbach` and `DERZ1997/Statements`. 123 are byte for byte the helfgottmajor copies. Six
  differ in comments or by a removal: `ChenExplicit/Statements` and four `HardyLittlewood1923`
  files (`U1468SingR`, `U1473Explicit`, `U1479Split`, `U1482ZeroCount`) in one comment line each,
  and `HeathBrown1985/Statements`, see below. The changes those copies carry against the lab,
  among them the rc3 fixes in `VanDerCorput1939/Statements` (`euler_factor`),
  `HardyLittlewood1923/EulerE` (`local_identity`) and `ChebyshevExplicit/Psi30` (an added
  `Mathlib.Data.Nat.Prime.Factorial` import), the removals in `DERZ1997/Statements`
  (`derz_lemma`, `derz_main`, `dtr`, `zinoviev`) and `HeathBrown1985/Lemma2`, and the PrimeNumberTheoremAnd tactic
  files, are listed in `entries/helfgottmajor/PORTING.md`.
* The other 299 modules, 173 of them under `ExceptionalSet/`, 81 under `Perelli1996/`, were
  converted here from the lab sources at 120103be91.

## Changes made for this repository

* Every converted file is in the Lean module system: a `module` header, `public import` of the
  lab imports, and `@[expose] public section`. 455 `#print`, `#eval` and `#check` lines in 62
  files were removed.
* The lab states results of the literature that it has not proved with placeholder proofs, so
  that other lab files can cite them, and some lab leaves were left open. None is used by the
  root. They were removed from this copy, together with every declaration that cites one of them
  and every `example` check that compares one with another statement: 189 declarations in 49
  files. Nothing the root reaches was removed. Per file:

  - `BhowmikGrimmelt2026/Statements.lean`: `theorem31`, `meanSquare38`, `theorem51`, `prop52`, `theorem61`, `theorem62`, `theorem63`, `prop64_consequence`, `lemma73`, `lemma74`, `prop75`, `prop81`, `theorem82`
  - `ExceptionalSet/BhowmikGrimmelt2026.lean`: `theorem31`, `theorem51`, `prop64_E`, `theorem82`
  - `ExceptionalSet/BrudernPerelli1998.lean`: `brudernPerelli`
  - `ExceptionalSet/DQ5Decisions.lean`: `leaf_large_value_shift_dq5`, `leaf_shift_minor_dq5`, `lemma10_named_match_dq5`, `lemma4_named_match_dq5`, `pointwise_named_match_dq5`
  - `ExceptionalSet/DecompJ200.lean`: `leaf_minor_truncated_moment`, `leaf_minor_bound`, `leaf_major_fractional_boundary`, `leaf_major_coefficient_lower`, `leaf_major_bound`, `block_bound`, `leaf_dyadic_bound`, `brudernPerelli_assembly`
  - `ExceptionalSet/Feed1122LeafEvenMoment.lean`: `leaf_even_good_moment`, `leaf_even_moment_of_leaves`
  - `ExceptionalSet/Feed1122LeafOddMoment.lean`: `leaf_odd_good_moment`, `leaf_odd_moment_of_leaves`
  - `ExceptionalSet/KaracubaSplit.lean`: `leaf_karLemma1_mvt`, `leaf_karLemma2`, `leaf_W_bound`, `leaf_small_case`, `leaf_large_case`, `karacubaTheorem1`, `lemma10_of_karacuba`
  - `ExceptionalSet/Lemma6FromKaracuba736.lean`: `parity_moment_closed_of_lemma10`, `lemma6_of_lemma10`
  - `ExceptionalSet/Lemma9Proved1129.lean`: `lemma6_proved`, 5 `example` checks
  - `ExceptionalSet/Pintz2021.lean`: `perelliPintz`
  - `ExceptionalSet/Prep1121SingSeries.lean`: `leaf_absent_selected_of_lemma2_only`, `leaf_coprime_selected_of_two_hyps`
  - `ExceptionalSet/Prep1122MainWire.lean`: `full_boundary_of_lemma4`, `shifted_moment_of_inputs`, `parity_moment_of_inputs`, `odd_moment_of_inputs`, `even_lower_of_adjacent`, `coefficient_lower_of_inputs`, `major_bound_of_inputs`, `minor_bound_of_lemma10`, `block_bound_of_arc_inputs`, `theorem1_of_named_citation_walls`
  - `ExceptionalSet/SPLIT_Decomp559b_leaf_near_zero_selected.lean`: `leaf_empty_product_relative_window`, `near_zero_selected_of_relative_window`
  - `ExceptionalSet/SPLIT_fable1129_weyl_estimate.lean`: `leaf_karLemma2_power_mean_bound`, `leaf_karLemma2_shifted_average_bound_of_leaves`, 1 `example` check
  - `ExceptionalSet/SPLIT_fable1129_weyl_estimate2.lean`: 1 `example` check
  - `ExceptionalSet/SPLIT_leaf_even_good_moment.lean`: `leaf_even_good_moment_of_inputs`, `leaf_even_good_moment_split`, 1 `example` check
  - `ExceptionalSet/SPLIT_leaf_mvt_threshold.lean`: `leaf_solution_count_deep`, `leaf_mvt_threshold_split`
  - `ExceptionalSet/SPLIT_leaf_small_block_sum_bound.lean`: `leaf_polynomial_block_sum`, `leaf_small_block_sum_bound_split`
  - `ExceptionalSet/SPLIT_leaf_small_case.lean`: `leaf_small_block_sum_bound`, `leaf_small_case_split`
  - `ExceptionalSet/SPLIT_lemma6.lean`: `leaf_even_moment`, `leaf_odd_moment`, `lemma6_split`
  - `ExceptionalSet/State1539.lean`: `lemma10`, `theorem2`, `lemma4`, `lemma6`, `lemma7`, `lemma8`, `lemma9`, `theorem2_via_karacuba`
  - `ExceptionalSet/Statements.lean`: `montgomeryVaughan`, `li`, `lu`, `pintz`, `zhao`
  - `ExceptionalSet/UpJ200/DQDecomp559bAssembly.lean`: `pointwise_major_character_twin`, `pointwise_major_character_of_six_hyps`
  - `ExceptionalSet/UpJ200/DQDecomp559bRoute.lean`: `pointwiseMajorCharacterDQ5_of_hyps`, `pointwiseMajorCharacterDQ5_iff`, `pointwise_lower_of_hyps`, `pointwise_lower_twin`, `adjacent_count_of_hyps`, `adjacent_count_twin`
  - `ExceptionalSet/UpJ200/DQLeafAbsentSelectedDecisions.lean`: 1 `example` check
  - `ExceptionalSet/UpJ200/DQLeafCoprimeSelectedDecisions.lean`: `leaf_coprime_selected_twin`
  - `ExceptionalSet/UpJ200/DQLeafNearZeroSelectedDecisions.lean`: `leaf_near_zero_selected_twin`
  - `ExceptionalSet/UpJ200/DQLeafPrimeProductSelectedDecisions.lean`: `hyp_of_leaf`
  - `ExceptionalSet/UpJ200/Decomp505a.lean`: `leaf_even_lower`, `leaf_even_parity_moment`, `leaf_odd_parity_moment`, `odd_moment_uniform`, `coefficient_lower_assembly`
  - `ExceptionalSet/UpJ200/Decomp509a.lean`: `full_boundary_at_rate`, `leaf_shifted_parity_moment`, `parity_moment_from_shifted`
  - `ExceptionalSet/UpJ200/Decomp527a.lean`: `leaf_pointwise_major_character`, `pointwise_lower_from_cases`, `adjacent_count_from_inputs`, `even_index_from_inputs`, `odd_index_from_inputs`, `even_coefficient_from_inputs`
  - `ExceptionalSet/UpJ200/Decomp539a.lean`: `leaf_parity_gap`, `parity_moment_from_gap`
  - `ExceptionalSet/UpJ200/Decomp559b.lean`: `leaf_absent_selected`, `leaf_coprime_selected`, `leaf_prime_product_selected`, `leaf_near_zero_selected`, `pointwise_major_character_from_selected_cases`
  - `ExceptionalSet/UpJ200/MajorBoundLeavesJ200.lean`: `leaf_major_fractional_boundary`, `leaf_major_coefficient_lower`, `boundary_at_rate`
  - `HardyLittlewood1923/Decomp105.lean`: `exists_nonreal_zeta_zero`, `theta_lower_bound`, `finite_approximation_lower`, `finite_approximation`, `printedA3`, `printedA_all`
  - `HardyLittlewood1923/Decomp276a.lean`: `coefficient_to_farey`, `farey_to_finite`, `finite_approximation_of_farey`, `finite_approximation_lower`
  - `HardyLittlewood1923/DecompJ203.lean`: `minor_arcs_bound`, `uniform_rational_arc`, `rational_arc_integral`, `error_bounded_exponential`, `exponential_approximation`, `integral_line_segment`, `tail_integral_bound`, `minor_arcs_integral_combine`, `bounded_combined_integral`, `finite_approximation_lower_assembly`
  - `HeathBrown1985/Statements.lean`: `Cited`
  - `LanguascoPerelli1996/Decomp597a.lean`: `corrected_major_arc_raw`, `corrected_major_arc`, `theorem2_decomposed`
  - `LanguascoPerelli1996/SPLIT_Decomp597a_828.lean`: `leaf_corrected_initial_character_mean`, `leaf_major_residue_remainder_mass`, `leaf_major_model_remainder`
  - `LanguascoPerelli1996/Statements.lean`: `theorem1`, `estimate3`, `theorem2`, `theorem3`, `hardyLittlewood`, `theorem4`, `corollary1`, `lab_powerBound_of_GMC`, `lab_HL`, `chain_of_GMC`
  - `Perelli1996/Decomp400a.lean`: `theorem1`, `corollary1b`
  - `Perelli1996/Decomp582a.lean`: `leaf_zero_density`, `leaf_short_character_mean`, `remainder_mean`
  - `Perelli1996/Decomp88.lean`: `leaf_character`, `theorem1`
  - `Perelli1996/DecompJ228.lean`: `leaf_prime_mean_estimate`, `theorem2`
  - `Perelli1996/Statements.lean`: `perelli_theorem1`, `perelli_cor1b`
  - `Perelli1996/StatementsA.lean`: `theorem1`, `corollary1b`, `corollary1bShort`, `theorem2`, `corollary2`, `weylLemma`, `corollary1a`, `perelli54`
  - `PerelliPintz1992/Statements.lean`: `perelliPintz`, `hardyLittlewood`, `corollary`, `zhaoStrength_of_GRH`

  `HeathBrown1985/Statements.lean` loses the proved but unused structure `Cited`, whose fields
  name the removed cited statements; in `State1539.lean` the lab's sealed forms of Lemmas 4 and 6 to
  10 and Theorem 2 go, while the `Prop`s they state stay in `State1539Data264.lean`.
* `ExceptionalSet/Lemma9EndToEnd1129.lean`, `karLemma2_power_mean_bound_of_elimination`: the lab
  states its conclusion as `type_of% @leaf_karLemma2_power_mean_bound`, the open leaf of
  `SPLIT_fable1129_weyl_estimate`, which is removed here. The conclusion is now that statement
  written out, copied from `SPLIT_fable1129_weyl_estimate.lean`; it is the same proposition, and
  the proof is unchanged.
* Lean module system: `KarLemma1Interval`, `KarLemma1MomentIdentity` and `KarLemma1Selections`
  use `open private` on `collision_le_of_injection` of `KarLemma1RegularEstimate` and
  `equal_moments_translate` of `KarLemma1RegularBlock`. Private declarations are not exported
  from a module, so these three files add `public import Batteries.Tactic.OpenPrivate` and
  `import all` of the module that declares the private name, as `entries/linnik1951` does.
* Fixes for Mathlib v4.35.0-rc3, where `memLp_indicator_const` and `MemLp.indicator` take a
  `MeasurableSet`, not a `NullMeasurableSet`; the lab's `.nullMeasurableSet` is dropped:
  `ExceptionalSet/TriangleKernel264.lean`, `box_memLp`; `ExceptionalSet/WindowParseval264.lean`,
  `window_memLp` and `fourier_window`; `BhowmikGrimmelt2026/Minor84.lean`, `minor_bessel84`, the
  same fix as in `entries/gallagher1975`. No statement changed.
* Comments only: lab comments in 55 files that spoke of placeholder proofs, of axioms or of the
  build logs were reworded, and the module comments of `Lemma9Proved1129` and
  `Lemma9EndToEnd1129` now describe this copy. `Lemma9Proved1129` cites Karacuba both in Trudy
  Mat. Inst. Steklov 112 (1971) and in the translation Proc. Steklov Inst. Math. 112. Docstrings
  still carry the lab's history marks LEAF, SPLIT, CITED and CONDITIONAL ON; no declaration left
  in this copy has a placeholder proof. The header of
  `Lemma9EndToEnd1129` says CONDITIONAL ON the elimination statement; `Lemma9Proved1129`
  discharges it with the proved `leaf_karLemma2_elimination`.
* The lab builds on Lean and Mathlib v4.35.0; this entry pins v4.35.0-rc3, because Palomar's
  Challenge renderer fails on v4.35.0 and later, PalomarRegistry/PalomarSubmission issue 161.
  218 of the 428 modules had not been built on rc3 in any earlier entry. The rc3 build
  needed these changes, none of them to a statement: `attribute [-instance]
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent` in `PrimeValues113` and
  `KarLemma1Congruences`, since that rc3 instance hides the negation of `ZMod p` from `ring`;
  nonzero facts for `field_simp` in `State1539`, `Decomp404b` and `DecompJ200`; a raised
  heartbeat limit on `s1_saving_core`; a dangling doc comment in `MajorBoundLeavesJ200` made an
  ordinary comment; and the copies in `SPLIT_fable1129_weyl_estimate`,
  `SPLIT_fable1129_weyl_estimate2` and `Lemma9EndToEnd1129` of lemmas also declared in
  `SPLIT_s5_S5_03_mvt_range` renamed with the suffix `_w`, since both now sit in one import
  closure.

## What is proved

`LeanLab.ExceptionalSet.U1539.KaracubaSplit.theorem2_proved : LeanLab.ExceptionalSet.U1539.Theorem2`
has no hypothesis. The header of `Lemma9Proved1129` records that the lab build prints only
`propext`, `Classical.choice` and `Quot.sound` for it; the Palomar preflight checks the same on
v4.35.0-rc3.

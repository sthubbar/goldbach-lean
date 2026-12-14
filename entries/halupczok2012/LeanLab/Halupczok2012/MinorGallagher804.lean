module

public import LeanLab.Halupczok2012.Split398aMinor

/-!
Perelli and Pintz 1993 page 47 display 21.
The existing real frequency version of Gallagher's lemma gives the bound.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorGallagher

open Finset MeasureTheory
open LeanLab.Halupczok2012.Decomp398a
open scoped Classical ArithmeticFunction.vonMangoldt

/-- PP1993 page 47 display 21. The real frequency Gallagher inequality gives the
bound with the two spatial intervals used in the paper. -/
theorem pp1993_gallagher : Split398aMinor.StmtB9 := by
  refine ⟨Real.pi ^ 2, by positivity, ?_⟩
  intro Y h q inst χ hY hh
  have hh0 : 0 < h := by linarith
  let s := kRange 0 Y
  let a : ℕ → ℂ := fun n => (Λ n : ℂ) * χ n - Split398aMinor.deltaChi χ
  let g : ℝ → ℝ := fun x => ‖Split398aMinor.winSum Y χ x (h / 2)‖ ^ 2
  let U := Set.Icc (100 * h) Y
  let V := Set.Icc (-(h / 2)) (100 * h)
  have hd : 1 / (2 * (1 / h)) = h / 2 := by field_simp
  have hg := LeanLab.ExceptionalSet.WeightedGallagher264.real_frequency_gallagher
    s (fun n => (n : ℝ)) a (T := 1 / h) (by positivity)
  have hf (t : ℝ) : (∑ n ∈ s, a n * Complex.exp ((2 * Real.pi * t * Complex.I) * (n : ℝ))) =
      Split398aMinor.W2 Y χ t := by
    unfold Split398aMinor.W2
    refine sum_congr rfl fun n _ => ?_
    unfold a phase LeanLab.PNTPort.LargeSieve.e
    congr 2
    push_cast
    ring
  simp_rw [hf, hd] at hg
  have hg' :
      (∫ t in Set.Icc (-(1 / h : ℝ)) (1 / h), ‖Split398aMinor.W2 Y χ t‖ ^ 2) ≤
      Real.pi ^ 2 / h ^ 2 * ∫ x, g x := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_self (show (0 : ℝ) ≤ 1 / h by positivity))]
    simpa only [g, Split398aMinor.winSum, s, a, one_div_pow, div_eq_mul_inv, one_mul, inv_pow] using hg
  have hI : Integrable g := by
    let f := LeanLab.ExceptionalSet.WindowParseval264.window {0} (fun _ => 1) (h / 2)
    have hp := LeanLab.ExceptionalSet.WeightedGallagher264.memLp_sum_translates
      s (fun n => (n : ℝ)) a f
      (LeanLab.ExceptionalSet.WindowParseval264.window_memLp _ _ _ 2)
    have hI' := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
    convert hI' using 1
    ext x
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2)
      (LeanLab.ExceptionalSet.WeightedGallagher264.translated_window_sum s _ a (h / 2) x).symm
  have hzero (x : ℝ) (hx : x ∉ Set.Icc (-(h / 2)) Y) : g x = 0 := by
    have hempty : s.filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h / 2) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro n hn hnx
      have hu := (mem_filter.mp (show n ∈ kRange 0 Y from hn)).2
      exact hx ⟨by linarith [hu.1, hnx.2], by linarith [hu.2, hnx.1]⟩
    simp [g, Split398aMinor.winSum, show kRange 0 Y = s by rfl, hempty]
  have hpoint (x : ℝ) : g x ≤ U.indicator g x + V.indicator g x := by
    have hpos : 0 ≤ g x := sq_nonneg _
    by_cases hU : x ∈ U
    · rw [Set.indicator_of_mem hU]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    by_cases hV : x ∈ V
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_mem hV, zero_add]
    · have hx : x ∉ Set.Icc (-(h / 2)) Y := by
        intro hx
        rcases le_or_gt x (100 * h) with ht | ht
        · exact hV ⟨hx.1, ht⟩
        · exact hU ⟨ht.le, hx.2⟩
      rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hV, hzero x hx, add_zero]
  have hab := integral_mono hI ((hI.indicator measurableSet_Icc).add
    (hI.indicator measurableSet_Icc)) hpoint
  change (∫ x, g x) ≤ ∫ x, U.indicator g x + V.indicator g x at hab
  rw [integral_add (hI.indicator measurableSet_Icc) (hI.indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc] at hab
  exact hg'.trans (mul_le_mul_of_nonneg_left hab (by positivity))

end LeanLab.Halupczok2012.Task804MinorGallagher

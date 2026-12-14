module

public import LeanLab.Halupczok2012.MinorCharacters804

/-!
Perelli and Pintz 1993 pages 46 through 48, displays 14, 15, 20 and 26.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorArcClosure

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.Moebius
open LeanLab.Halupczok2012.Decomp398a
open LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Task804MinorCharacters (pp1993_character_energy)

/-- PP1993 pages 46 and 47 displays 14 and 15. The arc energy is at most
twice the sum of the model energy and the remainder energy. -/
theorem arc_energy_split (N Y ε A : ℝ) (q a : ℕ) :
    arcS2 N Y ε A q a ≤
      2 * (∫ α in fareyArc Y ε q a ∩ Split398aMinor.minorArcs N Y ε A,
        ‖((μ q : ℂ) / q.totient) * T2 Y (α - (a : ℝ) / q)‖ ^ 2) +
      2 * (∫ α in fareyArc Y ε q a ∩ Split398aMinor.minorArcs N Y ε A,
        ‖R2 Y q a (α - (a : ℝ) / q)‖ ^ 2) := by
  let S := fareyArc Y ε q a ∩ Split398aMinor.minorArcs N Y ε A
  let u (α : ℝ) : ℂ := ((μ q : ℂ) / q.totient) * T2 Y (α - (a : ℝ) / q)
  let v (α : ℝ) : ℂ := R2 Y q a (α - (a : ℝ) / q)
  have huc : Continuous u := by
    unfold u T2 phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hvc : Continuous v := by
    unfold v R2 T2 secondPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hs : MeasurableSet S := measurableSet_Icc.inter (measurableSet_minorArcs N Y ε A)
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f S :=
    hf.integrableOn_Icc.mono_set Set.inter_subset_left
  have hi1 := hi (secondPoly_continuous Y)
  have hiu : IntegrableOn (fun α => 2 * ‖u α‖ ^ 2) S := (hi (huc.norm.pow 2)).const_mul 2
  have hiv : IntegrableOn (fun α => 2 * ‖v α‖ ^ 2) S := (hi (hvc.norm.pow 2)).const_mul 2
  have hpt (α : ℝ) : ‖secondPoly Y α‖ ^ 2 ≤ 2 * ‖u α‖ ^ 2 + 2 * ‖v α‖ ^ 2 := by
    have he := display15_split Y q a (α - (a : ℝ) / q)
    rw [show (a : ℝ) / q + (α - (a : ℝ) / q) = α by ring] at he
    change secondPoly Y α = u α + v α at he
    rw [he]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u α) (v α)) 2
    nlinarith [sq_nonneg (‖u α‖ - ‖v α‖)]
  have hmain := setIntegral_mono_on hi1 (hiu.add hiv) hs (fun α _ => hpt α)
  change (∫ α in S, ‖secondPoly Y α‖ ^ 2) ≤ ∫ α in S, 2 * ‖u α‖ ^ 2 + 2 * ‖v α‖ ^ 2 at hmain
  rw [integral_add hiu hiv, integral_const_mul, integral_const_mul] at hmain
  exact hmain

/-- PP1993 page 48 after display 26. The character moment, the remainder
estimate and the Farey cover give display 5. CONDITIONAL ON the zero free
and density inputs in displays 16 through 18 and the good character
moment at display 26. The character predicate uses the lab rectangle. -/
theorem display5_of_character_moment (hZ : ZeroFreeHyp) (hD : DensityHyp)
    (h26 : ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ K N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Qs Y ε →
      (q : ℝ) / q.totient *
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ),
          ∫ η in Set.Icc (-(1 / ((q : ℝ) * Qs Y ε))) (1 / ((q : ℝ) * Qs Y ε)),
            ‖W2 Y χ η‖ ^ 2) ≤ K * Y * Real.log N ^ (-(2 * A + 3))) :
    ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → Display5 ε A := by
  intro ε A hε hε' hA
  obtain ⟨N3, h3⟩ := leaf_B3 ε A hε hA
  obtain ⟨C4, N4, h4⟩ := leaf_B4 ε A hε hA
  obtain ⟨C8, N8, h8⟩ := pp1993_character_energy hZ hD ε A hε hA
  obtain ⟨K, N26, hm⟩ := h26 ε A hε hε' hA
  refine ⟨4 * (C4 + |C8| * (K + 1)), max 3 (max (max N3 N4) (max N8 N26)), ?_⟩
  intro N Y hN hlo hhi ξ
  have hN' := (le_max_right _ _).trans hN
  have hN3 := (le_max_left N3 N4).trans ((le_max_left _ _).trans hN')
  have hN4 := (le_max_right N3 N4).trans ((le_max_left _ _).trans hN')
  have hN8 := (le_max_left N8 N26).trans ((le_max_right _ _).trans hN')
  have hN26 := (le_max_right N8 N26).trans ((le_max_right _ _).trans hN')
  let E := Y * Real.log N ^ (-(2 * A + 3))
  have hNp : 0 < N := by linarith [((le_max_left (3 : ℝ) _).trans hN)]
  have hYp := (Real.rpow_pos_of_pos hNp (7 / 12 + ε)).trans_le hlo
  have hE : 0 ≤ E := by dsimp [E]; exact mul_nonneg hYp.le (Real.rpow_nonneg (Real.log_nonneg (by linarith [((le_max_left (3 : ℝ) _).trans hN)])) _)
  have hArc (q a : ℕ) (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Qs Y ε) (ha : a.Coprime q) :
      arcS2 N Y ε A q a ≤ 2 * (C4 + |C8| * (K + 1)) * E := by
    let _ : NeZero q := ⟨by omega⟩
    let G := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)
    let J := Set.Icc (-(1 / ((q : ℝ) * Qs Y ε))) (1 / ((q : ℝ) * Qs Y ε))
    let U := (q : ℝ) / q.totient * ∑ χ ∈ G, ∫ η in J, ‖W2 Y χ η‖ ^ 2
    have hU : 0 ≤ U := mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    have hU' : U ≤ K * E := by simpa only [U, G, J, E, mul_assoc] using hm N Y hN26 hlo hhi q hqQ
    have hbound := h8 N Y hN8 hlo hhi q a hqQ ha
    change (∫ α in fareyArc Y ε q a ∩ Split398aMinor.minorArcs N Y ε A,
      ‖R2 Y q a (α - (a : ℝ) / q)‖ ^ 2) ≤ C8 * (U + E) at hbound
    have h4' := h4 N Y hN4 hlo hhi q a hq hqQ ha
    rw [mul_assoc] at h4'
    have hR : C8 * (U + E) ≤ |C8| * ((K + 1) * E) := by
      calc
        _ ≤ |C8| * (U + E) := mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hU hE)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact (arc_energy_split N Y ε A q a).trans
      ((add_le_add (mul_le_mul_of_nonneg_left h4' (by norm_num))
        (mul_le_mul_of_nonneg_left (hbound.trans hR) (by norm_num))).trans_eq (by ring))
  have hlast := h3 N Y hN3 hlo hhi _ hArc ξ
  convert hlast using 1
  dsimp [E]
  ring

end LeanLab.Halupczok2012.Task804MinorArcClosure

module

public import LeanLab.Halupczok2012.Split398aMinor

/-!
Perelli and Pintz 1993 page 44 display 3.
The finite kernel argument and Parseval are available in Languasco2004.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorEnergy

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Decomp398a LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Split398aMajorLeaves
open LeanLab.Languasco2004.Decomp531a LeanLab.Languasco2004.FiniteParseval489

open LeanLab.Languasco2004.Decomp413a (kernel)

/-- PP1993 page 44 display 3. The two formal kernel conventions agree off the
countable set of half integer displacements when the cap is the same. -/
theorem kernel_pole_ae (x : ℝ) :
    ∀ᵐ y : ℝ, 2 * (y - x) ≠ (round (2 * (y - x)) : ℤ) := by
  apply ae_iff.mpr
  refine measure_mono_null (t := Set.range (fun m : ℤ => x + (m : ℝ) / 2)) ?_
    ((Set.countable_range _).measure_zero volume)
  intro y hy
  push_neg at hy
  change 2 * (y - x) = (round (2 * (y - x)) : ℤ) at hy
  exact ⟨round (2 * (y - x)), by linarith⟩

/-- PP1993 page 43. The two formal exponential phase conventions agree. -/
theorem phase_compat (v : ℝ) :
    phase v = LeanLab.Languasco2004.Decomp279b.phase v := by
  unfold phase LeanLab.PNTPort.LargeSieve.e LeanLab.Languasco2004.Decomp279b.phase
  congr 1
  push_cast
  ring

/-- PP1993 page 44 display 3. The even phase sum is bounded by the capped
reciprocal distance kernel on the entire line. -/
theorem even_window_cap {N H : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H) (t : ℝ) :
    ‖∑ k ∈ kRange (N / 2) (H / 2), phase ((2 * k : ℕ) * t)‖ ≤ kernel (2 * H) (2 * t) := by
  have hc : ‖∑ k ∈ kRange (N / 2) (H / 2), phase ((2 * k : ℕ) * t)‖ ≤ 2 * H := by
    refine (norm_sum_le _ _).trans ?_
    have hcard := card_kRange_le (X := N / 2) (R := H / 2) (by linarith)
    simp only [show ∀ a : ℝ, ‖phase a‖ = 1 by intro a; exact LeanLab.PNTPort.LargeSieve.norm_e a,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  unfold LeanLab.Languasco2004.Decomp413a.kernel
  split_ifs with ht
  · exact hc
  refine le_min hc ?_
  have hform : ∀ k : ℕ, phase ((2 * k : ℕ) * t) =
      LeanLab.Languasco2004.Decomp279b.phase ((k : ℝ) * (2 * t)) := by
    intro k
    rw [phase_compat]
    congr 1
    push_cast
    ring
  rw [kRange_eq_floor_Ioc (by linarith) (by linarith), ← Ico_add_one_add_one_eq_Ioc]
  simp_rw [hform]
  rw [phase_interval_geometric, norm_mul, LeanLab.Languasco2004.Decomp489g.phase_norm, one_mul]
  exact geometric_nearest_inverse ht _

/-- PP1993 page 44 display 3. The kernel bound and two Cauchy Schwarz applications
give the coefficient energy from the weighted second polynomial and the two
Mangoldt masses. -/
theorem pp1993_minor_energy : type_of% @Split398aMinor.leaf_B1 := by
  refine ⟨2, by norm_num, ?_⟩
  intro ε A N Y c M hε _ hN hY hYN hc hM hfirst hsecond hweighted
  let H := Split398aMinor.Hs Y ε
  let s := kRange (N / 2) (H / 2)
  let F := firstPoly N Y
  let G := secondPoly Y
  let μ := volume.restrict (minorArcs N Y ε A)
  let p : ℕ → ℝ → ℂ := fun k x => phase (-((2 * k : ℕ) : ℝ) * x)
  let K : ℝ → ℝ → ℝ := fun x y => kernel (2 * H) (2 * (y - x))
  let T := c * Y * Real.log N
  have hH : 1 ≤ H := by
    dsimp [H, Split398aMinor.Hs]
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 + ε) := (Real.one_rpow _).symm
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hY (by linarith)
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg (by linarith))
  have hsub : minorArcs N Y ε A ⊆ arcBase Y ε := Set.diff_subset
  have hF : Continuous F := by
    unfold F firstPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hG : Continuous G := by
    unfold G secondPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hLp {f : ℝ → ℂ} (hf : Continuous f) : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      ((hf.norm.pow 2).integrableOn_Icc.mono_set hsub)
  have hphase (k : ℕ) : Continuous (p k) := by
    dsimp [p, phase, LeanLab.PNTPort.LargeSieve.e]
    fun_prop
  have hk0 (x y : ℝ) : 0 ≤ K x y := by
    dsimp [K, LeanLab.Languasco2004.Decomp413a.kernel]
    split_ifs <;> positivity
  have hkcap (x y : ℝ) : K x y ≤ 2 * H := by
    dsimp [K, LeanLab.Languasco2004.Decomp413a.kernel]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hkAE (x : ℝ) : ∀ᵐ y ∂μ, K x y ≤ 2 * kern H (y - x) := by
    filter_upwards [ae_restrict_of_ae (kernel_pole_ae x)] with y hy
    dsimp [K, LeanLab.Languasco2004.Decomp413a.kernel]
    rw [if_neg hy]
    unfold kern nnd
    rw [one_div, mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ))]
    exact min_le_min le_rfl (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hmass (x : ℝ) : ∫ y, ‖G y‖ ^ 2 * K x y ^ 2 ∂μ ≤ (2 * M) ^ 2 := by
    have hgi : Integrable (fun y => ‖G y‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp (hLp hG)
    have hkm (x : ℝ) : Measurable (K x) :=
      (capped_kernel_measurable _).comp (by fun_prop)
    have hwi : Integrable (fun y => ‖G y‖ ^ 2 * K x y ^ 2) μ := by
      refine Integrable.mono' (hgi.mul_const ((2 * H) ^ 2))
        ((hG.norm.measurable.pow_const _).mul ((hkm x).pow_const _)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hk0 x y) (hkcap x y) 2) (sq_nonneg _)
    have hkm' : Measurable (fun y => kern H (y - x)) := by
      unfold kern nnd
      simp_rw [abs_sub_round_eq_min]
      fun_prop
    have hwi' : Integrable (fun y => ‖G y‖ ^ 2 * kern H (y - x) ^ 2) μ := by
      refine Integrable.mono' (hgi.mul_const (H ^ 2))
        ((hG.norm.measurable.pow_const _).mul (hkm'.pow_const _)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by unfold nnd; positivity) (min_le_left _ _) 2) (sq_nonneg _)
    calc
      _ ≤ ∫ y, 4 * (‖G y‖ ^ 2 * kern H (y - x) ^ 2) ∂μ := by
        apply integral_mono_ae hwi (hwi'.const_mul _)
        filter_upwards [hkAE x] with y hy
        have hp := pow_le_pow_left₀ (hk0 x y) hy 2
        calc _ ≤ ‖G y‖ ^ 2 * (2 * kern H (y - x)) ^ 2 :=
          mul_le_mul_of_nonneg_left hp (sq_nonneg _)
          _ = _ := by ring
      _ = 4 * weightedS2 N Y ε A x := by rw [integral_const_mul]; rfl
      _ ≤ _ := by nlinarith [hweighted x]
  have hw (x : ℝ) : MemLp (fun y => ‖G y‖ * K x y) 2 μ := by
    refine ((hLp hG).norm.const_mul (2 * H)).mono' ?_ ?_
    · exact (hG.norm.measurable.mul ((capped_kernel_measurable _).comp (by fun_prop))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hk0 x y))]
        simpa only [mul_comm (2 * H)] using mul_le_mul_of_nonneg_left (hkcap x y) (norm_nonneg (G y))
  have hbound := finite_energy_of_kernel μ s F G p K (sq_nonneg (2 * M))
    (hLp hF) (hLp hG)
    (fun k _ => ((hF.mul hG).mul (hphase k)).integrableOn_Icc.mono_set hsub)
    (fun x y => by
      simp_rw [p, phase_compat,
        phase_mul_conj,
        show ∀ k : ℕ, -((2 * k : ℕ) : ℝ) * x - -((2 * k : ℕ) : ℝ) * y =
          ((2 * k : ℕ) : ℝ) * (y - x) by intro k; ring]
      simpa only [phase_compat] using even_window_cap (N := N) (by linarith) hH (y - x))
    hw hmass
  have hwgt (s : Finset ℕ) (hs : ∀ n ∈ s, (n : ℝ) ≤ N) (hS : (∑ n ∈ s, Λ n) ≤ c * Y) :
      (∫ x in minorArcs N Y ε A, ‖∑ n ∈ s, (Λ n : ℂ) * phase ((n : ℝ) * x)‖ ^ 2) ≤ T := by
    have hi : IntegrableOn (fun x : ℝ => ‖∑ n ∈ s, (Λ n : ℂ) * phase ((n : ℝ) * x)‖ ^ 2)
        (arcBase Y ε) := by
      apply Continuous.integrableOn_Icc
      unfold phase LeanLab.PNTPort.LargeSieve.e
      fun_prop
    refine (setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans ?_
    have hpars := finite_parseval s (fun n => (Λ n : ℂ))
      (1 / (Real.sqrt (Y ^ (1 / 3 + ε)) / 2))
    rw [show arcBase Y ε = Set.Icc (1 / (Real.sqrt (Y ^ (1 / 3 + ε)) / 2))
      (1 / (Real.sqrt (Y ^ (1 / 3 + ε)) / 2) + 1) by unfold arcBase; congr 1; ring]
    simp_rw [phase_compat]
    rw [hpars]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ ∑ n ∈ s, (Λ n) * Real.log N := by
        refine sum_le_sum fun n hn => ?_
        have hnn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
        by_cases hn0 : n = 0
        · simp [hn0]
        have hnN := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (hs n hn)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans hnN) hnn
      _ = (∑ n ∈ s, Λ n) * Real.log N := (Finset.sum_mul _ _ _).symm
      _ ≤ T := mul_le_mul_of_nonneg_right hS (Real.log_nonneg (by linarith))
  have hFmass : (∫ x, ‖F x‖ ^ 2 ∂μ) ≤ T :=
    hwgt _ (fun n hn => by
      have h := (Fourier398.window_mem _ _ _).mp hn
      linarith [h.2]) hfirst
  have hGmass : (∫ x, ‖G x‖ ^ 2 ∂μ) ≤ T :=
    hwgt _ (fun n hn => by
      have h := (Fourier398.window_mem _ _ _).mp hn
      linarith [h.2]) hsecond
  have hfinal : (∑ k ∈ s, ‖arcCoeff N Y (2 * k) (minorArcs N Y ε A)‖ ^ 2) ^ 2 ≤
      (2 * T ^ (3 / 2 : ℝ) * M) ^ 2 := by
    refine hbound.trans ?_
    have hP : (T ^ (3 / 2 : ℝ)) ^ 2 = T ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
      norm_num [Real.rpow_natCast]
    calc
      _ ≤ T ^ 2 * T * (2 * M) ^ 2 := by gcongr
      _ = _ := by
        rw [show (2 * T ^ (3 / 2 : ℝ) * M) ^ 2 = (T ^ (3 / 2 : ℝ)) ^ 2 * (2 * M) ^ 2 by ring, hP]
        ring
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) hfinal

end LeanLab.Halupczok2012.Task804MinorEnergy

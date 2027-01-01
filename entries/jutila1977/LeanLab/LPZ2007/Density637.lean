module

public import LeanLab.LPZ2007.SPLIT_Density637_837

/-!
Analytic inputs for Jutila 1977 pages 52 to 54, displays 3.2 to 3.7.
DOI https://doi.org/10.7146/math.scand.a-11701.
The fixed auxiliary epsilon is one hundredth. Normalization moves q over phi q
into each evaluation vector and divides the polynomial by log D.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.Density637

open Finset Real Complex

attribute [local instance] Classical.propDecidable

/-- Jutila pages 53 and 54, display 3.7, phases chosen before smoothing.
Mathlib supplies unit phases for every complex evaluation, including zero. -/
theorem aligned_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ) :
    ∃ ν : ι → ℂ, (∀ j, ‖ν j‖ = 1) ∧
      (∑ j ∈ s, ν j * F j) = ((∑ j ∈ s, ‖F j‖ : ℝ) : ℂ) := by
  classical
  choose ν hν hF using (fun j => Complex.exists_norm_eq_mul_self (F j))
  refine ⟨ν, hν, ?_⟩
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun j _ => (hF j).symm)

/-- Jutila pages 50 and 52, Lemma 6 and display 3.2.
The constant term and the exponential tail transfer the shifted series estimate
to the normalized finite detector after the proved Mellin shift. -/
theorem zero_detector :
    ∃ c : ℝ, 0 < c ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ z ∈ EZero X H T P,
          c ≤ ‖∑ n ∈ support (P ^ 2 * T),
            coefficient X H (P ^ 2 * T) n * vector X H (P ^ 2 * T) z n‖ := by
  exact SplitDensity837.jutila_zero_detector_of_smooth837 SplitDensity837.detector_smooth_small

/-- Jutila pages 52 to 54, displays 3.4 to 3.7.
The finite Gram form is bounded by its full averaged form.
It uses the sieve energy and the pointwise principal residue estimate, both proved in
`SPLIT_Density637_837`. -/
theorem integrated_residue :
    ∀ c : ℝ, 0 < c → ∃ B : ℝ, 0 < B ∧
      ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ z ∈ s, z ∈ EZero X H T P) →
          (∀ z ∈ s, ∀ w ∈ s, z ≠ w →
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
              1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        ∀ ν : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ,
          (∀ z, ‖ν z‖ = 1) → ∃ ξ η : ℝ,
          (99 / 100 : ℝ) * Real.log ((P ^ 2 * T) ^ (57 / 100 : ℝ)) ≤ ξ ∧
          ξ ≤ Real.log ((P ^ 2 * T) ^ (57 / 100 : ℝ)) ∧
          Real.log ((P ^ 2 * T) ^ (28 / 25 : ℝ) * Real.log (P ^ 2 * T) ^ 2) ≤ η ∧
          η ≤ (101 / 100 : ℝ) * Real.log
            ((P ^ 2 * T) ^ (28 / 25 : ℝ) * Real.log (P ^ 2 * T) ^ 2) ∧
          ξ < η ∧
            (∑ n ∈ support (P ^ 2 * T),
                ‖coefficient X H (P ^ 2 * T) n‖ ^ 2 / window ξ η n) *
              (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) *
                (∑ n ∈ support (P ^ 2 * T), (window ξ η n : ℂ) *
                  vector X H (P ^ 2 * T) z n * star (vector X H (P ^ 2 * T) w n))).re ≤
              B * Real.exp ((15 / 4 : ℝ) * H) * s.card +
                (c ^ 2 / 2) * (s.card : ℝ) ^ 2 := by
  classical
  intro c hc
  obtain ⟨A, D₁, hA, henergy⟩ := SplitDensity837.coefficient_energy
  obtain ⟨C₁, D₂, hC₁, hdiag⟩ := SplitDensity837.diagonal_residue
  obtain ⟨C₂, hC₂, hoff⟩ := SplitDensity837.off_diagonal_residue
  obtain ⟨D₃, _, hscale⟩ := SplitDensity837.detector_support_scale
  let δ := c ^ 2 / (2 * A)
  have hδ : 0 < δ := by positivity
  refine ⟨A * (C₁ + C₂), by positivity, ?_⟩
  intro H T hH hT
  obtain ⟨X₁, hX₁⟩ := hdiag H T hH hT
  obtain ⟨X₂, D₄, hX₂⟩ := hoff δ hδ H T hH hT
  let M := max D₁ (max D₂ (max D₃ D₄))
  obtain ⟨X₃, hX₃⟩ := SplitDensity837.bounded_moduli_empty837 H T M
  refine ⟨max (Real.exp (2 * H)) (max X₁ (max X₂ X₃)), ?_⟩
  intro X P hX hP hTP hPX s hs hsep ν hν
  let D := P ^ 2 * T
  let a := Real.log (D ^ (57 / 100 : ℝ))
  let b := Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)
  have hD4 : 4 ≤ D := by
    dsimp [D]
    calc
      4 ≤ P ^ 2 := by nlinarith
      _ ≤ P ^ 2 * T := le_mul_of_one_le_right (sq_nonneg _) hT
  have hDe : Real.exp 1 ≤ D := Real.exp_one_lt_three.le.trans (by linarith)
  have hDp := (Real.exp_pos _).trans_le hDe
  have hL : 1 ≤ Real.log D := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hDe
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [Real.log_rpow hDp]
    positivity
  have hab : a < b := by
    dsimp [a, b]
    apply Real.log_lt_log (by positivity)
    calc
      _ < D ^ (28 / 25 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hXexp := (le_max_left _ _).trans hX
  have hXp := (Real.exp_pos _).trans_le hXexp
  have hlogX := (Real.le_log_iff_exp_le hXp).mpr hXexp
  have hXone : 1 < X := (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * H)).trans_le hXexp
  have hlogXp : 0 < Real.log X := by linarith
  have hα₀ : 1 / 2 ≤ 1 - H / Real.log X := by
    have h : H / Real.log X ≤ 1 / 2 := by rw [div_le_iff₀ hlogXp]; linarith
    linarith
  have hα₁ : 1 - H / Real.log X ≤ 1 := sub_le_self _ (by positivity)
  have hx₁ := (le_max_left X₁ (max X₂ X₃)).trans ((le_max_right _ _).trans hX)
  have hx₂ := (le_max_left X₂ X₃).trans ((le_max_right X₁ _).trans ((le_max_right _ _).trans hX))
  have hx₃ := (le_max_right X₂ X₃).trans ((le_max_right X₁ _).trans ((le_max_right _ _).trans hX))
  have hb0 : 0 ≤ b := ha.trans hab.le
  refine ⟨a, b, ?_, le_rfl, le_rfl, ?_, hab, ?_⟩
  · change (99 / 100 : ℝ) * a ≤ a
    linarith
  · change b ≤ (101 / 100 : ℝ) * b
    linarith
  by_cases hs0 : s = ∅
  · subst s
    simp
  have hPD : P ≤ D := by
    dsimp [D]
    calc
      P ≤ P ^ 2 := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hT
  have hMD : M ≤ D := by
    by_contra hMD
    have hPM := hPD.trans (le_of_not_ge hMD)
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hs0
    have h := hs z hz
    rw [hX₃ X P hx₃ hPM] at h
    exact h.elim
  have hD₁ := (le_max_left D₁ _).trans hMD
  have hD₂ := (le_max_left D₂ _).trans ((le_max_right D₁ _).trans hMD)
  have hD₃ := (le_max_left D₃ D₄).trans ((le_max_right D₂ _).trans ((le_max_right D₁ _).trans hMD))
  have hD₄ := (le_max_right D₃ D₄).trans ((le_max_right D₂ _).trans ((le_max_right D₁ _).trans hMD))
  have hDX : D ≤ X ^ (3 / 2 : ℝ) := by
    dsimp [D]
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul hXp.le,
      ← Real.sqrt_eq_rpow, Real.rpow_ofNat]
    calc
      P ^ 2 * T ≤ P ^ 2 * P := by gcongr
      _ = P ^ 3 := by ring
      _ ≤ _ := by gcongr
  let E := Real.exp ((15 / 4 : ℝ) * H)
  let J : ℝ := s.card
  let L := Real.log D
  let W := ∑ n ∈ support D, ‖coefficient X H D n‖ ^ 2 / window a b n
  let G := (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) *
    (∑ n ∈ support D, (window a b n : ℂ) * vector X H D z n *
      star (vector X H D w n))).re
  have hW : W ≤ A * E / L ^ 2 := by
    refine (henergy X H D hD₁ hα₀ hα₁).trans ?_
    gcongr
    exact SplitDensity837.detector_support_weight (by linarith) hXone (by linarith)
      hDX (hscale D hD₃)
  have hGram := SplitDensity837.gram_le_averaged hDe s
    (fun z hz => (hs z hz).2.2.2.2.1) ν
  have hdiag' : (∑ z ∈ s, (SplitDensity837.averagedGramTerm X H D z z).re) ≤
      C₁ * L ^ 2 * J := by
    calc
      _ ≤ ∑ _z ∈ s, C₁ * L ^ 2 :=
        sum_le_sum fun z hz => hX₁ X P hx₁ hP hTP hPX hD₂ z (hs z hz)
      _ = _ := by simp [J, mul_comm, mul_left_comm]
  have hoff' := hX₂ X P hx₂ hP hTP hPX hD₄ s hs hsep ν hν
  have hbound : G ≤ (C₁ + C₂) * L ^ 2 * J + δ * E⁻¹ * L ^ 2 * J ^ 2 := by
    have h := hGram.2
    rw [SplitDensity837.averaged_gram_split s ν hν] at h
    refine h.trans ((add_le_add hdiag' hoff').trans_eq ?_)
    dsimp [E, L, J, D]
    rw [← Real.exp_neg]
    ring
  change W * G ≤ A * (C₁ + C₂) * E * J + (c ^ 2 / 2) * J ^ 2
  calc
    _ ≤ (A * E / L ^ 2) * ((C₁ + C₂) * L ^ 2 * J + δ * E⁻¹ * L ^ 2 * J ^ 2) :=
      mul_le_mul hW hbound hGram.1 (by positivity)
    _ = _ := by
      have hL0 : L ≠ 0 := by dsimp [L]; linarith
      have hE : E ≠ 0 := (Real.exp_pos _).ne'
      dsimp only [δ]
      field_simp

/-- Jutila page 53, absorption after the integrated inequality.
This purely algebraic step also treats the empty selected family. -/
theorem absorb {J c B E : ℝ} (hJ : 0 ≤ J) (hc : 0 < c) (hBE : 0 ≤ B * E)
    (h : (c * J) ^ 2 ≤ B * E * J + (c ^ 2 / 2) * J ^ 2) :
    J ≤ (2 * B / c ^ 2) * E := by
  by_cases hzero : J = 0
  · subst J
    rw [div_mul_eq_mul_div]
    exact div_nonneg (by nlinarith) (sq_nonneg c)
  · have hJpos : 0 < J := lt_of_le_of_ne hJ (Ne.symm hzero)
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    have hprod : (c ^ 2 * J - 2 * B * E) * J ≤ 0 := by nlinarith [h]
    have hbound : c ^ 2 * J - 2 * B * E ≤ 0 :=
      nonpos_of_mul_nonpos_left hprod hJpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
    nlinarith

end LeanLab.LPZ2007.Density637


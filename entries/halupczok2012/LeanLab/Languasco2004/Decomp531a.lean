module

public import LeanLab.Languasco2004.CoefficientGlue489

/-!
Finite Fourier kernel support for PP1993 page 44 display 3.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
The six existing helpers move here with identical statements and names.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Languasco2004.Decomp489g
open Finset Real MeasureTheory Decomp279b Decomp413a
noncomputable section

/-- Page 43: each phase has norm one. -/
theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Page 44 display 3: a finite unit circle geometric sum is bounded
by two divided by the chord to one. -/
theorem unit_geometric_sum_bound {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, z ^ k‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [hz]

/-- Page 44 display 3: Jordan's inequality controls the phase chord
on a nearest integer cell. -/
theorem phase_gap_lower {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖phase t - 1‖ := by
  have hs := Real.mul_abs_le_abs_sin (x := Real.pi * t) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  have hcancel : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by
    field_simp
  rw [abs_mul, abs_of_pos Real.pi_pos, hcancel] at hs
  have heq : phase t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [heq, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * t) / 2 = Real.pi * t by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Page 44 display 3: the reciprocal distance bound for a finite
geometric progression on a punctured nearest integer cell. -/
theorem local_geometric_inverse_bound {t : ℝ} (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, phase t ^ k‖ ≤ |t|⁻¹ := by
  have ha : 0 < |t| := abs_pos.mpr ht0
  have hgap := phase_gap_lower ht
  have hden : 0 < ‖phase t - 1‖ := by linarith
  have hne : phase t ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hden
    exact (lt_irrefl 0) hden
  have hgeom := unit_geometric_sum_bound (phase_norm t) hne n
  have hfrac := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (show 0 < 4 * |t| by positivity) hgap
  have hlast : (2 : ℝ) / (4 * |t|) ≤ |t|⁻¹ := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * |t|) ha).mpr
    linarith
  exact hgeom.trans (hfrac.trans hlast)

end
end LeanLab.Languasco2004.Decomp489g

namespace LeanLab.Languasco2004.Decomp531a
open Finset Real MeasureTheory Decomp279b Decomp413a Decomp489g
noncomputable section

/-- Page 44 display 3 support: translating a phase by an integer changes nothing. -/
theorem phase_integer_translate (x : ℝ) (k : ℤ) : phase (x + k) = phase x := by
  unfold phase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x + k : ℝ) : ℂ) =
    2 * Real.pi * Complex.I * (x : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Page 44 display 3 support: the reciprocal distance bound holds on every cell. -/
theorem geometric_nearest_inverse {x : ℝ} (hx : x ≠ (round x : ℤ)) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, phase x ^ k‖ ≤ |x - (round x : ℤ)|⁻¹ := by
  have h := local_geometric_inverse_bound (abs_sub_round x) (sub_ne_zero.mpr hx) n
  rw [show phase (x - (round x : ℤ)) = phase x by
    simpa only [Int.cast_neg, sub_eq_add_neg] using phase_integer_translate x (-(round x))] at h
  exact h

/-- Page 44 display 3 support: natural multiples of a phase are its powers. -/
theorem phase_nat_mul (n : ℕ) (x : ℝ) : phase ((n : ℝ) * x) = phase x ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Page 44 display 3 support: addition multiplies phases. -/
theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Page 44 display 3 support: an offset phase interval is one geometric progression. -/
theorem phase_interval_geometric (a b : ℕ) (x : ℝ) :
    (∑ k ∈ Ico a b, phase ((k : ℝ) * x)) =
      phase ((a : ℝ) * x) * ∑ k ∈ range (b - a), phase x ^ k := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [Nat.cast_add, add_mul, phase_add, phase_nat_mul]
  rw [Finset.mul_sum]

/-- Page 44 display 3 support: a phase times a conjugate has difference argument. -/
theorem phase_mul_conj (u v : ℝ) :
    phase u * (starRingEnd ℂ) (phase v) = phase (u - v) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  norm_num
  rw [map_ofNat]
  ring

/-- Page 44 display 3 support: the capped reciprocal kernel is measurable. -/
theorem capped_kernel_measurable (H : ℝ) : Measurable (kernel H) := by
  have habs : Measurable fun x : ℝ => |x - (round x : ℤ)| := by
    simp_rw [abs_sub_round_eq_min]
    exact measurable_fract.min (measurable_const.sub measurable_fract)
  have hset : MeasurableSet {x : ℝ | x = (round x : ℤ)} := by
    have heq : {x : ℝ | x = (round x : ℤ)} = {x : ℝ | |x - (round x : ℤ)| = 0} := by
      ext x
      simp [abs_eq_zero, sub_eq_zero]
    rw [heq]
    exact habs (measurableSet_singleton 0)
  exact Measurable.ite hset measurable_const (measurable_const.min habs.inv)

/-- Page 44 display 3 support: finite coefficient energy is an iterated kernel integral.
The only hypotheses are integrability of the finitely many coefficient integrands. -/
theorem coefficient_double_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ℕ) (f : α → ℂ) (p : ℕ → α → ℂ)
    (hf : ∀ m ∈ s, Integrable (fun x => f x * p m x) μ) :
    ((∑ m ∈ s, ‖∫ x, f x * p m x ∂μ‖ ^ 2 : ℝ) : ℂ) =
      ∫ x, f x * (∫ y, (starRingEnd ℂ) (f y) *
        (∑ m ∈ s, p m x * (starRingEnd ℂ) (p m y)) ∂μ) ∂μ := by
  classical
  have hinner (x : α) :
      (∫ y, (starRingEnd ℂ) (f y) *
        (∑ m ∈ s, p m x * (starRingEnd ℂ) (p m y)) ∂μ) =
        ∑ m ∈ s, p m x * (starRingEnd ℂ) (∫ y, f y * p m y ∂μ) := by
    calc _ = ∫ y, ∑ m ∈ s, p m x * (starRingEnd ℂ) (f y * p m y) ∂μ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by
            dsimp only
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m hm
            rw [map_mul]
            ring
      _ = ∑ m ∈ s, ∫ y, p m x * (starRingEnd ℂ) (f y * p m y) ∂μ :=
        integral_finsetSum s (fun m hm => ((Complex.conjCLE.integrable_comp_iff.mpr (hf m hm))).const_mul _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [integral_const_mul, integral_conj]
  simp_rw [hinner]
  rw [show (fun x => f x * ∑ m ∈ s, p m x *
      (starRingEnd ℂ) (∫ y, f y * p m y ∂μ)) =
      (fun x => ∑ m ∈ s, (f x * p m x) *
      (starRingEnd ℂ) (∫ y, f y * p m y ∂μ)) by
        funext x
        rw [Finset.mul_sum]
        simp_rw [mul_assoc]]
  rw [integral_finsetSum s (fun m hm => (hf m hm).mul_const _)]
  push_cast
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral_mul_const]
  exact (Complex.mul_conj' _).symm

/-- Page 44 display 3 support: two integral Cauchy Schwarz steps bound finite energy.
The real kernel majorizes the finite phase kernel and its weighted square mass
has the explicit uniform bound K. No prime or density hypothesis occurs. -/
theorem finite_energy_of_kernel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ℕ) (f g : α → ℂ) (p : ℕ → α → ℂ)
    (k : α → α → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hc : ∀ m ∈ s, Integrable (fun x => (f x * g x) * p m x) μ)
    (hk : ∀ x y, ‖∑ m ∈ s, p m x * (starRingEnd ℂ) (p m y)‖ ≤ k x y)
    (hw : ∀ x, MemLp (fun y => ‖g y‖ * k x y) 2 μ)
    (hmass : ∀ x, (∫ y, ‖g y‖ ^ 2 * k x y ^ 2 ∂μ) ≤ K) :
    (∑ m ∈ s, ‖∫ x, (f x * g x) * p m x ∂μ‖ ^ 2) ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2 ∂μ) ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂μ) * K := by
  classical
  let E₁ := ∫ x, ‖f x‖ ^ 2 ∂μ
  let E₂ := ∫ x, ‖g x‖ ^ 2 ∂μ
  let I := ∫ x, ‖f x‖ * ‖g x‖ ∂μ
  let J := ∑ m ∈ s, ‖∫ x, (f x * g x) * p m x ∂μ‖ ^ 2
  have hE₁ : 0 ≤ E₁ := integral_nonneg (fun _ => sq_nonneg _)
  have hE₂ : 0 ≤ E₂ := integral_nonneg (fun _ => sq_nonneg _)
  have hI : 0 ≤ I := integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hJ : 0 ≤ J := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have houter : I ^ 2 ≤ E₁ * E₂ := CoefficientGlue489.integral_cauchy_squared μ
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hf.norm hg.norm
  have hinner (x : α) :
      ‖∫ y, (starRingEnd ℂ) (f y * g y) *
        (∑ m ∈ s, p m x * (starRingEnd ℂ) (p m y)) ∂μ‖ ≤ Real.sqrt (E₁ * K) := by
    have hk0 (y : α) : 0 ≤ k x y := (norm_nonneg _).trans (hk x y)
    have hcs := CoefficientGlue489.integral_cauchy_squared μ
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun y => mul_nonneg (norm_nonneg _) (hk0 y)) hf.norm (hw x)
    have hcs' : (∫ y, ‖f y‖ * (‖g y‖ * k x y) ∂μ) ^ 2 ≤ E₁ * K := by
      calc _ ≤ E₁ * (∫ y, (‖g y‖ * k x y) ^ 2 ∂μ) := hcs
        _ = E₁ * (∫ y, ‖g y‖ ^ 2 * k x y ^ 2 ∂μ) := by simp_rw [mul_pow]
        _ ≤ E₁ * K := mul_le_mul_of_nonneg_left (hmass x) hE₁
    have hi0 : 0 ≤ ∫ y, ‖f y‖ * (‖g y‖ * k x y) ∂μ :=
      integral_nonneg (fun y => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hk0 y)))
    calc _ ≤ ∫ y, ‖f y‖ * (‖g y‖ * k x y) ∂μ := by
          apply norm_integral_le_of_norm_le (hf.norm.integrable_mul (hw x))
          exact Filter.Eventually.of_forall fun y => by
            simp only [norm_mul, RCLike.norm_conj]
            calc ‖f y‖ * ‖g y‖ * ‖∑ m ∈ s, p m x * (starRingEnd ℂ) (p m y)‖ ≤
                ‖f y‖ * ‖g y‖ * k x y :=
                  mul_le_mul_of_nonneg_left (hk x y) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              _ = _ := by dsimp only [Pi.mul_apply]; ring
      _ ≤ Real.sqrt (E₁ * K) := CoefficientGlue489.inner_bound_of_square hE₁ hK hi0 hcs'
  have hbilinear := coefficient_double_integral μ s (fun x => f x * g x) p hc
  have hbound : J ≤ I * Real.sqrt (E₁ * K) := by
    calc J = ‖∫ x, (f x * g x) * (∫ y, (starRingEnd ℂ) (f y * g y) *
          (∑ m ∈ s, p m x * (starRingEnd ℂ) (p m y)) ∂μ) ∂μ‖ := by
            rw [← hbilinear, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ]
      _ ≤ ∫ x, (‖f x‖ * ‖g x‖) * Real.sqrt (E₁ * K) ∂μ := by
        apply norm_integral_le_of_norm_le ((hf.norm.integrable_mul hg.norm).mul_const _)
        exact Filter.Eventually.of_forall fun x => by
          simp only [norm_mul]
          exact mul_le_mul_of_nonneg_left (hinner x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = I * Real.sqrt (E₁ * K) := integral_mul_const _ _
  exact CoefficientGlue489.two_cauchy_bounds hE₁ hE₂ hK hI hJ houter hbound

end
end LeanLab.Languasco2004.Decomp531a

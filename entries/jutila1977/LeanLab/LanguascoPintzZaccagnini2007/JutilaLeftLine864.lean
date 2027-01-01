module

public import LeanLab.BHP1997.Decomp530a

@[expose] public section

namespace LeanLab.LPZ2007

open MeasureTheory

noncomputable section

/-- The L-function factor on the shifted line in Jutila 1977 page 53.
The real part is between epsilon and three epsilon. Convexity leaves
a square root of the conductor and the original height.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_shifted_L_bound864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (σ t u T : ℝ),
      ε ≤ σ → σ ≤ 3 * ε → 1 ≤ T → |t| ≤ 2 * T →
      ‖χ.LFunction ((σ : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I)‖ ≤
        C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * (|u| + 3) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hL⟩ := LeanLab.BHP1997.Decomp530a.convexity_from_edges (ε / 2) (by positivity)
  refine ⟨3 * C, by positivity, ?_⟩
  intro q _ χ σ t u T hσε hσ hT ht
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hσ₀ : 0 ≤ σ := hε.le.trans hσε
  have hσ₁ : σ ≤ 1 / 2 := by linarith
  let z := (σ : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I
  have hz : z.re = σ := by simp [z, Complex.mul_re]
  have hdist : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
    have h := Complex.abs_re_le_norm (z - 1)
    rw [Complex.sub_re, hz, Complex.one_re, abs_of_nonpos (by linarith)] at h
    linarith
  have hz₁ : z ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [hz, Complex.one_re] at hh
    linarith
  have hinv : 1 / ‖z - 1‖ ≤ 2 := by
    convert one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hdist using 1
    norm_num
  let X := (q : ℝ) * T * (|u| + 3)
  let Y := (q : ℝ) * (|t + u| + 1)
  have hY : 1 ≤ Y := by dsimp [Y]; nlinarith [abs_nonneg (t + u)]
  have hYX : Y ≤ X := by
    dsimp [Y, X]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    have htri := abs_add_le t u
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (abs_nonneg u)]
  have hX : 1 ≤ X := hY.trans hYX
  have hXpow : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hmono : Y ^ ((1 - σ) / 2 + ε / 2) ≤ X ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hY (by linarith)).trans
      (Real.rpow_le_rpow (by linarith) hYX (by norm_num))
  calc
    ‖χ.LFunction z‖ ≤ C * (Y ^ ((1 - σ) / 2 + ε / 2) + 1 / ‖z - 1‖) :=
      hL q hq χ σ (t + u) hσ₀ (by linarith) hz₁
    _ ≤ C * (X ^ (1 / 2 : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hmono hinv) hC.le
    _ ≤ (3 * C) * X ^ (1 / 2 : ℝ) := by nlinarith
    _ = _ := by rw [show X = _ from rfl, Real.mul_rpow (by positivity) (by positivity)]; ring

end

end LeanLab.LPZ2007


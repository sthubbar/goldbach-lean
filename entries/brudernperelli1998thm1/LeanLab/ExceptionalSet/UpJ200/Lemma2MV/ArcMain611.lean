module

public import Mathlib
public import LeanLab.ExceptionalSet.State1539Data264

/-!
# P0015 displays 6.10 and 6.11, the main term of one major arc

Source P0015, Montgomery and Vaughan, The exceptional set in Goldbach's problem,
Acta Arith. 27, 1975, 353-370, page 363, displays 6.10 and 6.11.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MV

open Real Finset
open LeanLab.ExceptionalSet.U1539 (eC)

/-- P0015 page 363, display 6.10: the additive character is a homomorphism. -/
theorem arc611_eC_add (a b : ℝ) : eC a * eC b = eC (a + b) := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- P0015 page 363, the bound `|e(η) - 1| ≥ 4|η|` for `|η| ≤ 1/2` used for 6.10. -/
theorem arc611_sub_one (η : ℝ) (h1 : |η| ≤ 1 / 2) : 4 * |η| ≤ ‖eC η - 1‖ := by
  have he : eC η = Complex.exp (Complex.I * ((2 * π * η : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpi := Real.pi_pos
  have key : 2 * |η| ≤ |Real.sin (2 * π * η / 2)| := by
    rw [show 2 * π * η / 2 = π * η by ring]
    rcases le_or_gt 0 η with h | h
    · rw [abs_of_nonneg h] at h1 ⊢
      have := Real.mul_le_sin (x := π * η) (by positivity) (by nlinarith)
      have e : 2 / π * (π * η) = 2 * η := by field_simp
      rw [e] at this; rw [abs_of_nonneg (by linarith)]; exact this
    · rw [abs_of_neg h] at h1 ⊢
      have := Real.mul_le_sin (x := π * -η) (by nlinarith) (by nlinarith)
      have e : 2 / π * (π * -η) = 2 * -η := by field_simp
      rw [e] at this
      rw [show π * η = -(π * -η) by ring, Real.sin_neg, abs_neg, abs_of_nonneg (by linarith)]
      exact this
  have : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  rw [this]; linarith

/-- P0015 display 6.10, page 363: `T(η) ≪ ‖η‖⁻¹`, precisely `|T(η)| ≤ 1/(2|η|)`. -/
theorem arc611_T_bound (A B : ℕ) (hAB : A ≤ B) (η : ℝ) (h0 : 0 < |η|) (h1 : |η| ≤ 1 / 2) :
    ‖∑ m ∈ Ioc A B, eC (η * m)‖ ≤ 1 / (2 * |η|) := by
  set z := eC η with hz
  have hpow : ∀ m : ℕ, eC (η * m) = z ^ m := by
    intro m; rw [hz]; unfold eC; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz1 : ‖z‖ = 1 := by
    rw [hz]; unfold eC
    rw [show (2 * π * Complex.I * (η : ℂ)) = ((2 * π * η : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsub := arc611_sub_one η h1
  have hpos : 0 < ‖z - 1‖ := by linarith
  have hne : z ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
  have hI : Ioc A B = Ico (A + 1) (B + 1) := by ext; simp
  simp_rw [hpow]
  rw [hI, geom_sum_Ico hne (by omega), norm_div]
  have hnum : ‖z ^ (B + 1) - z ^ (A + 1)‖ ≤ 2 := by
    calc _ ≤ ‖z ^ (B + 1)‖ + ‖z ^ (A + 1)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, hz1]; norm_num
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith


end LeanLab.ExceptionalSet.UpJ200.Lemma2MV

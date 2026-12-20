module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_abel_bound728

/-!
P0015 page 364 display 6.10 tilde. The integration of the reciprocal square bound.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroTail728
open Real Finset

/-- LEAF. P0015 page 364 display 6.10 tilde. Class MEDIUM.
For a continuous function of period one with norm at most one quarter times
the reciprocal square away from zero, removing both tails costs at most
one half times the reciprocal arc half width. -/
theorem arc_difference728 (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f 1)
    (hb : ∀ η : ℝ, 0 < |η| → |η| ≤ 1 / 2 → ‖f η‖ ≤ 1 / 4 * η ^ (-2 : ℤ))
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ‖(∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η‖ ≤ 1 / 2 * r⁻¹ := by
  have hii : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have ht (a b : ℝ) (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Set.uIcc a b)
      (hη : ∀ η ∈ Set.Ioc a b, 0 < |η| ∧ |η| ≤ 1 / 2) :
      ‖∫ η in a..b, f η‖ ≤ 1 / 4 * (a⁻¹ - b⁻¹) := by
    have hg : IntervalIntegrable (fun η : ℝ => 1 / 4 * η ^ (-2 : ℤ)) MeasureTheory.volume a b :=
      (intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun η hm => hb η (hη η hm).1 (hη η hm).2) hg).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
    norm_num
    ring
  have hsplit : (∫ η in (-(1 / 2) : ℝ)..(1 / 2), f η) =
      (∫ η in (-(1 / 2) : ℝ)..(-r), f η) + (∫ η in (-r)..r, f η) + ∫ η in r..(1 / 2), f η := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have hfull : (∫ η in (-(1 / 2) : ℝ)..(1 / 2), f η) = ∫ η in (0 : ℝ)..1, f η := by
    convert hp.intervalIntegral_add_eq (-(1 / 2)) 0 using 1 <;> norm_num
  have hL := ht (-(1 / 2)) (-r) (by linarith)
    (by rw [Set.uIcc_of_le (by linarith)]; intro h; simp only [Set.mem_Icc] at h; linarith)
    (by intro η hm; obtain ⟨h1, h2⟩ := hm; rw [abs_of_neg (by linarith)]; constructor <;> linarith)
  have hR := ht r (1 / 2) hr1
    (by rw [Set.uIcc_of_le hr1]; intro h; simp only [Set.mem_Icc] at h; linarith)
    (by intro η hm; obtain ⟨h1, h2⟩ := hm; rw [abs_of_pos (by linarith)]; constructor <;> linarith)
  have he : (∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η =
      -(∫ η in (-(1 / 2) : ℝ)..(-r), f η) - ∫ η in r..(1 / 2), f η := by
    rw [← hfull, hsplit]
    ring
  rw [he]
  calc _ ≤ ‖∫ η in (-(1 / 2) : ℝ)..(-r), f η‖ + ‖∫ η in r..(1 / 2), f η‖ := by
        simpa only [norm_neg] using norm_sub_le (-(∫ η in (-(1 / 2) : ℝ)..(-r), f η)) _
    _ ≤ 1 / 4 * ((-(1 / 2))⁻¹ - (-r)⁻¹) + 1 / 4 * (r⁻¹ - (1 / 2)⁻¹) := add_le_add hL hR
    _ ≤ _ := by rw [inv_neg, inv_neg]; norm_num; linarith

end LeanLab.ExceptionalSet.UpJ200.NearZeroTail728

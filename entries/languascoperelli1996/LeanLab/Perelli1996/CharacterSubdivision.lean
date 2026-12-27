module

public import Mathlib
public import LeanLab.PNTPort.Gallagher.Basic

/-!
Subdivision of the discrete Gallagher windows used in Perelli 1996 equation 25.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Perelli1996.CharacterSubdivision
open Finset
open LeanLab.PNTPort.Gallagher (win)

/-- Split a Gallagher window into two consecutive windows. The translated
window is zero when its center is negative. -/
theorem win_add_length (a : ℕ → ℂ) (M r s m : ℕ) :
    win a M (r + s) m =
      win a M r m + if r ≤ m then win a M s (m - r) else 0 := by
  simp only [LeanLab.PNTPort.Gallagher.win, Finset.sum_filter]
  by_cases hm : r ≤ m
  · rw [ite_eq_left hm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hr : n ≤ m ∧ m < n + r
    · have hwhole : n ≤ m ∧ m < n + (r + s) := by omega
      have hs : ¬ (n ≤ m - r ∧ m - r < n + s) := by omega
      simp [hr, hwhole, hs]
    · have hwhole : (n ≤ m ∧ m < n + (r + s)) ↔
          (n ≤ m - r ∧ m - r < n + s) := by omega
      simp [hr, hwhole]
  · rw [ite_eq_right hm, add_zero]
    apply Finset.sum_congr rfl
    intro n _
    have hwhole : (n ≤ m ∧ m < n + (r + s)) ↔ (n ≤ m ∧ m < n + r) := by omega
    simp only [hwhole]

/-- The squared norm sum of a window of length r plus s is bounded by
the length weighted squared norm sums of the two shorter windows. -/
theorem window_square_sum_add (a : ℕ → ℂ) (M r s : ℕ) :
    (r : ℝ) * s * ∑ m ∈ range (M + (r + s)), ‖win a M (r + s) m‖ ^ 2 ≤
      ((r : ℝ) + s) *
        ((s : ℝ) * (∑ m ∈ range (M + r), ‖win a M r m‖ ^ 2) +
          (r : ℝ) * ∑ m ∈ range (M + s), ‖win a M s m‖ ^ 2) := by
  let b (m : ℕ) := if r ≤ m then win a M s (m - r) else 0
  have hrange : ∑ m ∈ range (M + (r + s)), ‖win a M r m‖ ^ 2 =
      ∑ m ∈ range (M + r), ‖win a M r m‖ ^ 2 := by
    rw [← Nat.add_assoc, Finset.sum_range_add]
    have hz (i : ℕ) : win a M r (M + r + i) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      omega
    simp [hz]
  have hshift : ∑ m ∈ range (M + (r + s)), ‖b m‖ ^ 2 =
      ∑ m ∈ range (M + s), ‖win a M s m‖ ^ 2 := by
    rw [show M + (r + s) = r + (M + s) by omega, Finset.sum_range_add]
    have hz : ∑ m ∈ range r, ‖b m‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      simp only [b, ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hm)), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro m _
    have hm : r ≤ r + m := Nat.le_add_right _ _
    simp [b, hm]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ m ∈ range (M + (r + s)),
        ((r : ℝ) + s) * ((s : ℝ) * ‖win a M r m‖ ^ 2 + (r : ℝ) * ‖b m‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro m _
      rw [win_add_length]
      change (r : ℝ) * s * ‖win a M r m + b m‖ ^ 2 ≤ _
      calc
        _ ≤ (r : ℝ) * s * (‖win a M r m‖ + ‖b m‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (by positivity)
        _ ≤ _ := by
          nlinarith only [sq_nonneg ((s : ℝ) * ‖win a M r m‖ - (r : ℝ) * ‖b m‖)]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrange, hshift]

/-- A uniform squared window bound on lengths D through 2D minus one
extends to every length at least D. The weights can select good characters. -/
theorem weighted_window_square_sum_le_of_band {ι : Type*} [Fintype ι]
    (a : ι → ℕ → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (M D : ℕ) (hD : 0 < D)
    (K : ℝ) (hband : ∀ L : ℕ, D ≤ L → L < 2 * D →
      ∑ i, w i * ∑ m ∈ range (M + L), ‖win (a i) M L m‖ ^ 2 ≤ K * (L : ℝ) ^ 2)
    (L : ℕ) (hL : D ≤ L) :
    ∑ i, w i * ∑ m ∈ range (M + L), ‖win (a i) M L m‖ ^ 2 ≤ K * (L : ℝ) ^ 2 := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
      by_cases hs : L < 2 * D
      · exact hband L hL hs
      · let s := L - D
        have hDs : D ≤ s := by dsimp [s]; omega
        have hsL : s < L := by dsimp [s]; omega
        have heq : D + s = L := by dsimp [s]; omega
        have hDR : (0 : ℝ) < D := by exact_mod_cast hD
        have hsR : (0 : ℝ) < s := by exact_mod_cast hD.trans_le hDs
        let v (l : ℕ) (i : ι) := ∑ m ∈ range (M + l), ‖win (a i) M l m‖ ^ 2
        let E (l : ℕ) := ∑ i, w i * v l i
        change E L ≤ _
        have hDe : E D ≤ K * (D : ℝ) ^ 2 := hband D le_rfl (by omega)
        have hse : E s ≤ K * (s : ℝ) ^ 2 := ih s hsL hDs
        have hsum : (D : ℝ) * s * E (D + s) ≤
            ((D : ℝ) + s) * ((s : ℝ) * E D + (D : ℝ) * E s) := by
          dsimp only [E]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro i _
          have h := window_square_sum_add (a i) M D s
          change (D : ℝ) * s * v (D + s) i ≤
            ((D : ℝ) + s) * ((s : ℝ) * v D i + (D : ℝ) * v s i) at h
          convert mul_le_mul_of_nonneg_left h (hw i) using 1 <;> ring
        rw [← heq, Nat.cast_add]
        apply le_of_mul_le_mul_left _ (mul_pos hDR hsR)
        calc
          _ ≤ ((D : ℝ) + s) * ((s : ℝ) * E D + (D : ℝ) * E s) := hsum
          _ ≤ ((D : ℝ) + s) * ((s : ℝ) * (K * (D : ℝ) ^ 2) +
              (D : ℝ) * (K * (s : ℝ) ^ 2)) := by gcongr
          _ = _ := by ring

/-- The sum on consecutive integer intervals is controlled by the dyadic
sums. A shorter last block uses the bound for a truncated interval. -/
theorem sum_Ico_le_of_dyadic (f : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (D M : ℕ) (hD : 0 < D)
    (hblock : ∀ a b : ℕ, D ≤ a → a ≤ b → b ≤ M → b ≤ 2 * a →
      ∑ n ∈ Ico a b, f n ≤ K * a) (a b : ℕ) (ha : D ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    ∑ n ∈ Ico a b, f n ≤ K * (2 * (b : ℝ) - a) := by
  have go (l : ℕ) : ∀ a b : ℕ, D ≤ a → a ≤ b → b ≤ M → b - a = l →
      ∑ n ∈ Ico a b, f n ≤ K * (2 * (b : ℝ) - a) := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro a b ha hab hb hl
      by_cases hd : b ≤ 2 * a
      · have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
        exact (hblock a b ha hab hb hd).trans
          (mul_le_mul_of_nonneg_left (by linarith) hK)
      · let c := 2 * a
        have hac : a ≤ c := by dsimp [c]; omega
        have hcb : c ≤ b := by dsimp [c]; omega
        have hlt : b - c < l := by dsimp [c]; omega
        have hfirst := hblock a c ha hac (hcb.trans hb) le_rfl
        have hrest := ih (b - c) hlt c b (ha.trans hac) hcb hb rfl
        rw [← Finset.sum_Ico_consecutive f hac hcb]
        have hc : (c : ℝ) = 2 * (a : ℝ) := by simp [c]
        rw [hc] at hrest
        linarith only [hfirst, hrest]
  exact go (b - a) a b ha hab hb rfl

end LeanLab.Perelli1996.CharacterSubdivision

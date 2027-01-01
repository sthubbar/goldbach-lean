module

public import LeanLab.LPZ2007.GrahamFinite942
public import LeanLab.LPZ2007.GrahamLogPrimitive942

/-!
A comparison between Graham's two product ranges and the exact
complementary divisor changes of variables.

AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction

/-- The floor replacement, including the removal of index one, for Graham's two logarithmic weights. -/
private theorem graham_rounding_error_from_two {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (hz2 : 1 ≤ z2)
    {m : ℕ} (hm : 1 ≤ m) :
    |(∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
        (moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
        (moebius e : ℝ) * Real.log (z2 / (e : ℝ)))) -
      (m : ℝ) * (∑ d ∈ Ioc 0 ⌊z1⌋₊, ∑ e ∈ Ioc 0 ⌊z2⌋₊,
        ((moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
        ((moebius e : ℝ) * Real.log (z2 / (e : ℝ))) / (d.lcm e : ℝ))| ≤
      2 * (z1 * z2) := by
  let a (d : ℕ) : ℝ := (moebius d : ℝ) * Real.log (z1 / (d : ℝ))
  let b (e : ℕ) : ℝ := (moebius e : ℝ) * Real.log (z2 / (e : ℝ))
  let F (n : ℕ) : ℝ :=
    (∑ d ∈ n.divisors.filter (fun d => d ≤ ⌊z1⌋₊), a d) *
    (∑ e ∈ n.divisors.filter (fun e => e ≤ ⌊z2⌋₊), b e)
  let Q : ℝ := (m : ℝ) * (∑ d ∈ Ioc 0 ⌊z1⌋₊, ∑ e ∈ Ioc 0 ⌊z2⌋₊,
    a d * b e / (d.lcm e : ℝ))
  simp only [← Nat.le_floor_iff (show 0 ≤ z1 by linarith),
    ← Nat.le_floor_iff (show 0 ≤ z2 by linarith)]
  change |(∑ n ∈ Icc 2 m, F n) - Q| ≤ _
  have hround : |(∑ n ∈ Ioc 0 m, F n) - Q| ≤ z1 * z2 := by
    have hQ :
        Q = ∑ d ∈ Ioc 0 ⌊z1⌋₊, ∑ e ∈ Ioc 0 ⌊z2⌋₊,
          a d * b e * ((m : ℝ) / d.lcm e) := by
      dsimp only [Q]
      simp_rw [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hQ]
    simpa only [F, a, b, ← Nat.le_floor_iff (show 0 ≤ z1 by linarith),
      ← Nat.le_floor_iff (show 0 ≤ z2 by linarith)] using
      graham_log_bilinear_rounding_le m hz1 hz2
  have hsplit : (∑ n ∈ Ioc 0 m, F n) = F 1 + ∑ n ∈ Icc 2 m, F n := by
    rw [← show Icc 1 m = Ioc 0 m from Icc_add_one_left_eq_Ioc 0 m,
      ← add_sum_Ioc_eq_sum_Icc hm, ← show Icc 2 m = Ioc 1 m from Icc_add_one_left_eq_Ioc 1 m]
  have hz1f : 1 ≤ ⌊z1⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hz1)
  have hz2f : 1 ≤ ⌊z2⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hz2)
  have hfirst : |F 1| ≤ z1 * z2 := by
    simp only [F, Nat.divisors_one, filter_singleton, hz1f, hz2f, ite_true, sum_singleton,
      a, b, moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one, div_one, abs_mul,
      abs_of_nonneg (Real.log_nonneg hz1), abs_of_nonneg (Real.log_nonneg hz2)]
    exact mul_le_mul (Real.log_le_self (by linarith)) (Real.log_le_self (by linarith))
      (Real.log_nonneg hz2) (by linarith)
  have heq : (∑ n ∈ Icc 2 m, F n) - Q = ((∑ n ∈ Ioc 0 m, F n) - Q) + -F 1 := by
    rw [hsplit]
    ring
  rw [heq]
  calc
    _ ≤ |(∑ n ∈ Ioc 0 m, F n) - Q| + |F 1| := by
      simpa only [abs_neg] using abs_add_le ((∑ n ∈ Ioc 0 m, F n) - Q) (-F 1)
    _ ≤ _ := by linarith

/-- The small-product form of Graham's bilinear theorem from the large-product form, which is
the hypothesis `hlarge`. -/
theorem graham_small_prod_of_large
    (hlarge : ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z2 ≤ (m : ℝ) → (m : ℝ) < z1 * z2 →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
            (moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
            (moebius e : ℝ) * Real.log (z2 / (e : ℝ)))) -
          (m : ℝ) * Real.log z1| ≤ C * (m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z1 * z2 ≤ (m : ℝ) →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
            (moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
            (moebius e : ℝ) * Real.log (z2 / (e : ℝ)))) -
          (m : ℝ) * Real.log z1| ≤ C * (m : ℝ) := by
  let F (z : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
    (moebius d : ℝ) * Real.log (z / (d : ℝ))
  let S (a b : ℝ) (m : ℕ) : ℝ := ∑ n ∈ Icc 2 m, F a n * F b n
  let Q (a b : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊a⌋₊, ∑ e ∈ Ioc 0 ⌊b⌋₊,
    ((moebius d : ℝ) * Real.log (a / (d : ℝ))) *
    ((moebius e : ℝ) * Real.log (b / (e : ℝ))) / (d.lcm e : ℝ)
  obtain ⟨C, hC, hlarge⟩ := hlarge
  change ∀ a b : ℝ, 1 < a → a ≤ b → ∀ m : ℕ,
    b ≤ (m : ℝ) → (m : ℝ) < a * b →
      |S a b m - (m : ℝ) * Real.log a| ≤ C * (m : ℝ) at hlarge
  have hbig (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (m : ℕ) (hbm : b ≤ (m : ℝ)) :
      |S a b m - (m : ℝ) * Real.log a| ≤ (C + 6) * (m : ℝ) := by
    have ha1 : 1 < a := by linarith
    have hb : 2 ≤ b := ha.trans hab
    have hm : 1 ≤ m := by
      exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) by linarith)
    have hm0 := Nat.cast_nonneg (α := ℝ) m
    by_cases h : (m : ℝ) < a * b
    · exact (hlarge a b ha1 hab m hbm h).trans (by nlinarith)
    · have hprod : a * b ≤ (m : ℝ) := le_of_not_gt h
      let k := ⌊a * b / 2⌋₊ + 1
      have hk : 1 ≤ k := by dsimp [k]; omega
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hpk : a * b / 2 < (k : ℝ) := by
        simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (a * b / 2)
      have hkb : b ≤ (k : ℝ) := by nlinarith
      have hkp : (k : ℝ) < a * b := by
        have hf := Nat.floor_le (a := a * b / 2) (by positivity)
        have hp : 4 ≤ a * b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
        dsimp [k]
        push_cast
        linarith
      have hroundk : |S a b k - (k : ℝ) * Q a b| ≤ 2 * (a * b) :=
        graham_rounding_error_from_two ha1.le (ha1.le.trans hab) hk
      have htargetk := hlarge a b ha1 hab k hkb hkp
      have hdiagk : |(k : ℝ) * (Q a b - Real.log a)| ≤ (C + 4) * (k : ℝ) := by
        rw [show (k : ℝ) * (Q a b - Real.log a) =
          ((k : ℝ) * Q a b - S a b k) + (S a b k - (k : ℝ) * Real.log a) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_sub_comm ((k : ℝ) * Q a b) (S a b k)]
        linarith
      rw [abs_mul, abs_of_nonneg hkpos.le, mul_comm (k : ℝ)] at hdiagk
      have hdiag : |Q a b - Real.log a| ≤ C + 4 := le_of_mul_le_mul_right hdiagk hkpos
      have hroundm : |S a b m - (m : ℝ) * Q a b| ≤ 2 * (a * b) :=
        graham_rounding_error_from_two ha1.le (ha1.le.trans hab) hm
      rw [show S a b m - (m : ℝ) * Real.log a =
        (S a b m - (m : ℝ) * Q a b) + (m : ℝ) * (Q a b - Real.log a) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hm0]
      linarith [mul_le_mul_of_nonneg_left hdiag hm0]
  refine ⟨C + 9, by linarith, ?_⟩
  intro a b ha hab m hprod
  change |S a b m - (m : ℝ) * Real.log a| ≤ _
  have hb0 : 0 ≤ b := by linarith
  have hbm : b ≤ (m : ℝ) := le_trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha.le hb0) hprod
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  by_cases ha2 : 2 ≤ a
  · exact (hbig a b ha2 hab m hbm).trans (by nlinarith)
  · exact (graham_bilinear_lower_cutoff_below_two ha hab (lt_of_not_ge ha2) hbm).trans
      (by nlinarith)

end LeanLab.LPZ2007.SplitDensity837

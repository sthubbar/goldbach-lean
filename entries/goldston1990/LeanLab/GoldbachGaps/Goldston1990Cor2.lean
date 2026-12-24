module

public import Mathlib
public import LeanLab.SchnirelmannGoldbach.S2

/-!
# The mean square of the singular product on short intervals

Ported from the lab file of the same name, only the two lemmas that are used.
-/

@[expose] public section

namespace LeanLab.GoldbachGaps.Goldston1990
open Real Finset Filter
open LeanLab.SchnirelmannGoldbach (singProd singProd_nonneg singProd_le_sum_divisors g g_nonneg
  g_summable g_mul_bound)

/-- Multiples of `d ≥ 1` in `[N, N + K]`, `N ≥ 1`: at most `(K + 1)/d + 1`. -/
theorem card_dvd_Icc (N K d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    (#{n ∈ Icc N (N + K) | d ∣ n} : ℝ) ≤ (K + 1) / d + 1 := by
  have hU : (Ioc 0 (N + K)).filter (fun n => d ∣ n)
      = (Ioc 0 (N - 1)).filter (fun n => d ∣ n) ∪ (Icc N (N + K)).filter (fun n => d ∣ n) := by
    ext n; simp only [mem_filter, mem_union, mem_Ioc, mem_Icc]; omega
  have hdisj : Disjoint ((Ioc 0 (N - 1)).filter (fun n => d ∣ n))
      ((Icc N (N + K)).filter (fun n => d ∣ n)) :=
    Finset.disjoint_left.mpr (fun n h1 h2 => by
      simp only [mem_filter, mem_Ioc, mem_Icc] at h1 h2; omega)
  have hc := card_union_of_disjoint hdisj
  rw [← hU, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hC : #{n ∈ Icc N (N + K) | d ∣ n} = (N + K) / d - (N - 1) / d := by omega
  rw [hC]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : (N - 1) / d ≤ (N + K) / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle]
  have h1 : ((N + K) / d : ℕ) ≤ ((N + K : ℕ) : ℝ) / d := Nat.cast_div_le
  have h2 : ((N - 1 : ℕ) : ℝ) / d - 1 < ((N - 1) / d : ℕ) := by
    have := Nat.lt_div_mul_add (a := N - 1) hd
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd']
    have : ((N - 1 : ℕ) : ℝ) < (((N - 1) / d : ℕ) : ℝ) * d + d := by
      have h := Nat.lt_div_mul_add (a := N - 1) hd
      exact_mod_cast h
    linarith
  have h3 : ((N + K : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) + (K + 1) := by
    push_cast [Nat.cast_sub hN]; ring
  rw [h3, add_div] at h1
  linarith

/-- Display 26, Goldston's estimate: the mean square of `singProd` on a short interval. -/
theorem singProd_sq_Icc (N K : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc N (N + K), singProd n ^ 2
      ≤ (K + 1) * (∑' d, g d) ^ 2 + (1 + Real.log (N + K)) ^ 2 := by
  set M := N + K with hM
  have hM1 : 1 ≤ M := by omega
  set D := Icc 1 M with hD
  have key : ∀ n ∈ Icc N M, singProd n ^ 2 ≤
      ∑ d1 ∈ D, ∑ d2 ∈ D,
        (if d1 ∣ n then 1 / (d1 : ℝ) else 0) * (if d2 ∣ n then 1 / (d2 : ℝ) else 0) := by
    intro n hn
    rw [mem_Icc] at hn
    have hsum : ∑ d ∈ n.divisors, 1 / (d : ℝ) =
        ∑ d ∈ D, (if d ∣ n then 1 / (d : ℝ) else 0) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [Nat.mem_divisors, mem_filter, hD, mem_Icc]
      constructor
      · rintro ⟨hd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
      · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩
    rw [← Finset.sum_mul_sum, ← sq, ← hsum]
    gcongr
    · exact singProd_nonneg n
    · exact singProd_le_sum_divisors n (by omega)
  have pair : ∀ d1 ∈ D, ∀ d2 ∈ D,
      ∑ n ∈ Icc N M, (if d1 ∣ n then 1 / (d1 : ℝ) else 0) * (if d2 ∣ n then 1 / (d2 : ℝ) else 0)
        ≤ (K + 1) * (g d1 * g d2) + 1 / (d1 : ℝ) * (1 / d2) := by
    intro d1 hd1 d2 hd2
    have h1 : 1 ≤ d1 := (mem_Icc.mp hd1).1
    have h2 : 1 ≤ d2 := (mem_Icc.mp hd2).1
    have hd1' : (0 : ℝ) < d1 := by exact_mod_cast h1
    have hd2' : (0 : ℝ) < d2 := by exact_mod_cast h2
    -- bound by the multiples of the larger of d1, d2
    have hb : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
        ∑ n ∈ Icc N M, (if a ∣ n then 1 / (a : ℝ) else 0) * (if b ∣ n then 1 / (b : ℝ) else 0)
          ≤ (K + 1) * (g a * g b) + 1 / (a : ℝ) * (1 / b) := by
      intro a b ha hab
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have hb' : (0 : ℝ) < b := by exact_mod_cast (le_trans ha hab)
      calc ∑ n ∈ Icc N M, (if a ∣ n then 1 / (a : ℝ) else 0) * (if b ∣ n then 1 / (b : ℝ) else 0)
          ≤ ∑ n ∈ Icc N M, 1 / (a : ℝ) * (if b ∣ n then 1 / (b : ℝ) else 0) := by
            apply Finset.sum_le_sum; intro n _
            apply mul_le_mul_of_nonneg_right
            · split_ifs
              · exact le_rfl
              · positivity
            · split_ifs <;> positivity
        _ = 1 / (a : ℝ) * (1 / b) * #{n ∈ Icc N M | b ∣ n} := by
            rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 / (a : ℝ) * (1 / b) * ((K + 1) / b + 1) := by
            gcongr; exact card_dvd_Icc N K b hN (le_trans ha hab)
        _ = (K + 1) * (1 / ((a : ℝ) * b * b)) + 1 / (a : ℝ) * (1 / b) := by
            field_simp
        _ ≤ (K + 1) * (g a * g b) + 1 / (a : ℝ) * (1 / b) := by
            gcongr; exact g_mul_bound a b ha hab
    rcases le_total d1 d2 with h | h
    · exact hb d1 d2 h1 h
    · have := hb d2 d1 h2 h
      simp_rw [mul_comm (if d2 ∣ _ then _ else _)] at this
      calc _ ≤ (K + 1) * (g d2 * g d1) + 1 / (d2 : ℝ) * (1 / d1) := this
        _ = _ := by ring
  have hH : ∑ d ∈ D, 1 / (d : ℝ) ≤ 1 + Real.log M := by
    have := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [hD, one_div] using this
  calc ∑ n ∈ Icc N M, singProd n ^ 2
      ≤ ∑ n ∈ Icc N M, ∑ d1 ∈ D, ∑ d2 ∈ D,
        (if d1 ∣ n then 1 / (d1 : ℝ) else 0) * (if d2 ∣ n then 1 / (d2 : ℝ) else 0) :=
        Finset.sum_le_sum key
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ n ∈ Icc N M,
        (if d1 ∣ n then 1 / (d1 : ℝ) else 0) * (if d2 ∣ n then 1 / (d2 : ℝ) else 0) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; rw [Finset.sum_comm]
    _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, ((K + 1) * (g d1 * g d2) + 1 / (d1 : ℝ) * (1 / d2)) := by
        apply Finset.sum_le_sum; intro d1 hd1; apply Finset.sum_le_sum; intro d2 hd2
        exact pair d1 hd1 d2 hd2
    _ = (K + 1) * (∑ d ∈ D, g d) ^ 2 + (∑ d ∈ D, 1 / (d : ℝ)) ^ 2 := by
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro _ _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ (K + 1) * (∑' d, g d) ^ 2 + (1 + Real.log M) ^ 2 := by
        have hg0 : 0 ≤ ∑ d ∈ D, g d := Finset.sum_nonneg (fun d _ => g_nonneg d)
        have hg1 : ∑ d ∈ D, g d ≤ ∑' d, g d := g_summable.sum_le_tsum _ (fun d _ => g_nonneg d)
        have hh0 : 0 ≤ ∑ d ∈ D, 1 / (d : ℝ) := Finset.sum_nonneg (fun d _ => by positivity)
        gcongr
    _ = _ := by rw [hM]; push_cast; ring

end LeanLab.GoldbachGaps.Goldston1990

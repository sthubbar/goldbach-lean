module

public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic

/-!
The bilinear totient expansion used in Graham 1978, Section 3.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- The reciprocal least common multiple kernel diagonalizes through Euler's
totient. See Graham 1978, page 89, the main term preceding display 17. -/
theorem graham_bilinear_totient (D E : ℕ) (f g : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 E, f d * g e / (d.lcm e : ℝ)) =
      ∑ r ∈ Ioc 0 (min D E), (r.totient : ℝ) *
        (∑ d ∈ (Ioc 0 D).filter (r ∣ ·), f d / d) *
        (∑ e ∈ (Ioc 0 E).filter (r ∣ ·), g e / e) := by
  classical
  have hgcd (d e : ℕ) (hd : d ∈ Ioc 0 D) (he : e ∈ Ioc 0 E) :
      (∑ r ∈ Ioc 0 (min D E), if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) =
        (d.gcd e : ℝ) := by
    have hd0 := (mem_Ioc.mp hd).1
    have he0 := (mem_Ioc.mp he).1
    rw [← sum_filter]
    have hs : (Ioc 0 (min D E)).filter (fun r ↦ r ∣ d ∧ r ∣ e) = (d.gcd e).divisors := by
      ext r
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      refine ⟨fun h ↦ ⟨h.2, (Nat.gcd_pos_of_pos_left e hd0).ne'⟩, ?_⟩
      intro h
      have hrpos := Nat.pos_of_dvd_of_pos h.1.1 hd0
      have hrd := (Nat.le_of_dvd hd0 h.1.1).trans (mem_Ioc.mp hd).2
      have hre := (Nat.le_of_dvd he0 h.1.2).trans (mem_Ioc.mp he).2
      exact ⟨⟨hrpos, le_min hrd hre⟩, h.1⟩
    rw [hs, ← Nat.cast_sum, Nat.sum_totient]
  calc
    _ = ∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 E, ∑ r ∈ Ioc 0 (min D E),
        if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (f d / d) * (g e / e) else 0 := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      have hde : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * e := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp he).1.ne'
      have hlcm : (d.lcm e : ℝ) ≠ 0 := by
        intro h
        rw [h, mul_zero] at hde
        exact mul_ne_zero hd0 he0 hde.symm
      calc
        _ = (d.gcd e : ℝ) * (f d / d) * (g e / e) := by
          field_simp
          linear_combination -(f d * g e) * hde
        _ = _ := by
          rw [← hgcd d e hd he, sum_mul, sum_mul]
          apply sum_congr rfl
          intro r _
          split_ifs <;> simp
    _ = _ := by
      simp_rw [sum_filter]
      conv_lhs =>
        enter [2, d]
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      calc
        _ = ∑ d ∈ Ioc 0 D,
            ((r.totient : ℝ) * (if r ∣ d then f d / d else 0)) *
              (∑ e ∈ Ioc 0 E, if r ∣ e then g e / e else 0) := by
          apply sum_congr rfl
          intro d _
          rw [mul_sum]
          apply sum_congr rfl
          intro e _
          by_cases hd : r ∣ d <;> by_cases he : r ∣ e <;> simp [hd, he]
        _ = _ := by rw [← sum_mul, ← mul_sum]

end LeanLab.LPZ2007.SplitDensity837

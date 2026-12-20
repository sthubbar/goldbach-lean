module

public import Mathlib

/-!
lab proof, AI wrote this file, known mathematics, no cited input
-/

@[expose] public section


namespace LeanLab.PNTPort.BV

open Finset Real ArithmeticFunction

/-! ### The sum of `1 / φ(m)` -/

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- `g(d) = μ(d)² / φ(d)`. -/
noncomputable def sqfTot : ArithmeticFunction ℝ :=
  ⟨fun n => ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ), by simp⟩

lemma sqfTot_apply (n : ℕ) : sqfTot n = ((μ n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) := rfl

lemma sqfTot_nonneg (n : ℕ) : 0 ≤ sqfTot n := by
  rw [sqfTot_apply]; positivity

lemma sqfTot_le (n : ℕ) : sqfTot n ≤ 1 / (n.totient : ℝ) := by
  rw [sqfTot_apply]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := abs_moebius_le_one (n := n)
  have h' : |((μ n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
  have := sq_abs ((μ n : ℤ) : ℝ)
  nlinarith [abs_nonneg ((μ n : ℤ) : ℝ)]

lemma sqfTot_mult : sqfTot.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [sqfTot_apply], fun {m n} _ _ hmn => ?_⟩
  simp only [sqfTot_apply]
  rw [isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.totient_mul hmn]
  push_cast
  rw [mul_pow, mul_div_mul_comm]

/-- `n / φ(n)`. -/
noncomputable def idTot : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) / (n.totient : ℝ), by simp⟩

lemma idTot_mult : idTot.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [idTot], fun {m n} _ _ hmn => ?_⟩
  simp only [idTot, coe_mk]
  rw [Nat.totient_mul hmn]
  push_cast
  rw [mul_div_mul_comm]

lemma idTot_eq : idTot = sqfTot * (ζ : ArithmeticFunction ℝ) := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ idTot_mult _
    (sqfTot_mult.mul isMultiplicative_zeta.natCast)]
  intro p i hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rcases i with _ | k
  · simp [idTot, sqfTot_apply]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : ∀ j ∈ Finset.range k, sqfTot (p ^ (j + 1 + 1)) = 0 := by
      intro j _
      rw [sqfTot_apply, moebius_apply_prime_pow hp (by omega)]
      simp
    rw [Finset.sum_eq_zero hz]
    simp only [idTot, coe_mk, sqfTot_apply, zero_add, pow_one, pow_zero,
      moebius_apply_prime hp, Nat.totient_prime hp, Nat.totient_prime_pow hp (by omega : 0 < k + 1)]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le]; simp
    simp only [Nat.add_sub_cancel, Nat.totient_one, moebius_apply_one]
    push_cast
    rw [hp2]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring

lemma inv_totient_eq {m : ℕ} (hm : m ≠ 0) :
    1 / (m.totient : ℝ) = (1 / (m : ℝ)) * ∑ d ∈ m.divisors, sqfTot d := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f m) idTot_eq
  simp only [idTot, coe_mk, coe_mul_zeta_apply] at h
  rw [← h]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp

/-- Swapping a Dirichlet sum. -/
lemma sum_divisors_le_mul (Q : ℕ) (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    ∑ m ∈ Icc 1 Q, ∑ d ∈ m.divisors, a d * b (m / d) ≤
      (∑ d ∈ Icc 1 Q, a d) * ∑ j ∈ Icc 1 Q, b j := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set S := (Icc 1 Q ×ˢ Icc 1 Q).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ Q)
  have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ Icc 1 Q := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hx.2⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun x => a x.1 * b x.2)
  have key : ∀ m ∈ Icc 1 Q, ∑ d ∈ m.divisors, a d * b (m / d) =
      ∑ x ∈ S with x.1 * x.2 = m, a x.1 * b x.2 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [← Nat.sum_divisorsAntidiagonal (fun i j => a i * b j)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ⟨d, j⟩
    simp only [Nat.mem_divisorsAntidiagonal, S, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at h1; omega)
      have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at h1; omega)
      have hdm : d ≤ m := h1 ▸ Nat.le_mul_of_pos_right d hj
      have hjm : j ≤ m := h1 ▸ Nat.le_mul_of_pos_left j hd
      refine ⟨⟨⟨⟨hd, by omega⟩, ⟨hj, by omega⟩⟩, by omega⟩, h1⟩
    · rintro ⟨_, h⟩
      exact ⟨h, by omega⟩
  rw [Finset.sum_congr rfl key, hfib]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro x _ _
  exact mul_nonneg (ha _) (hb _)

lemma sum_inv_mul_totient_le (Q : ℕ) :
    ∑ m ∈ Icc 1 Q, sqfTot m / m ≤ 4 := by
  have hsq : ∑ j ∈ Icc 1 Q, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (Q + 1)
    have hI : Ioo 0 (Q + 1) = Icc 1 Q := by
      ext n; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
    rw [hI] at h
    simpa [one_div] using h
  have step : ∀ m ∈ Icc 1 Q, sqfTot m / m ≤
      ∑ d ∈ m.divisors, (sqfTot d / (d : ℝ) ^ 2) * (1 / (((m / d : ℕ) : ℝ)) ^ 2) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have e : ∀ d ∈ m.divisors, (sqfTot d / (d : ℝ) ^ 2) * (1 / (((m / d : ℕ) : ℝ)) ^ 2) =
        sqfTot d / (m : ℝ) ^ 2 := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      have hd0 : d ≠ 0 := by rintro rfl; exact hm0 (Nat.eq_zero_of_zero_dvd hd.1)
      rw [Nat.cast_div hd.1 (by exact_mod_cast hd0)]
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      field_simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_div]
    have h1 : sqfTot m / m ≤ (1 / (m.totient : ℝ)) / m :=
      div_le_div_of_nonneg_right (sqfTot_le m) hmR.le
    rw [inv_totient_eq hm0] at h1
    refine h1.trans (le_of_eq ?_)
    field_simp
  calc ∑ m ∈ Icc 1 Q, sqfTot m / m
      ≤ ∑ m ∈ Icc 1 Q, ∑ d ∈ m.divisors,
          (sqfTot d / (d : ℝ) ^ 2) * (1 / (((m / d : ℕ) : ℝ)) ^ 2) := Finset.sum_le_sum step
    _ ≤ (∑ d ∈ Icc 1 Q, sqfTot d / (d : ℝ) ^ 2) * ∑ j ∈ Icc 1 Q, 1 / ((j : ℝ)) ^ 2 :=
        sum_divisors_le_mul Q (fun d => sqfTot d / (d : ℝ) ^ 2) (fun j => 1 / ((j : ℝ)) ^ 2)
          (fun n => by have := sqfTot_nonneg n; positivity) (fun n => by positivity)
    _ ≤ 2 * 2 := by
        apply mul_le_mul _ hsq (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        refine le_trans (Finset.sum_le_sum fun d hd => ?_) hsq
        rw [Finset.mem_Icc] at hd
        have h1 := sqfTot_le d
        have ht : (1 : ℝ) ≤ d.totient := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simp; omega)
        have h2 : sqfTot d ≤ 1 := h1.trans (by rw [div_le_one (by linarith)]; exact ht)
        apply div_le_div_of_nonneg_right h2 (by positivity)
    _ = 4 := by norm_num

theorem sum_inv_totient_le : ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ,
    ∑ m ∈ Icc 1 Q, (1 : ℝ) / m.totient ≤ C * (1 + Real.log Q) := by
  refine ⟨4, by norm_num, fun Q => ?_⟩
  have hH : ∑ j ∈ Icc 1 Q, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log Q := by
    have h := harmonic_le_one_add_log Q
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [one_div] using h
  have step : ∀ m ∈ Icc 1 Q, (1 : ℝ) / m.totient =
      ∑ d ∈ m.divisors, (sqfTot d / (d : ℝ)) * (1 / (((m / d : ℕ) : ℝ))) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    have e : ∀ d ∈ m.divisors, (sqfTot d / (d : ℝ)) * (1 / (((m / d : ℕ) : ℝ))) =
        sqfTot d / (m : ℝ) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      have hd0 : d ≠ 0 := by rintro rfl; exact hm0 (Nat.eq_zero_of_zero_dvd hd.1)
      rw [Nat.cast_div hd.1 (by exact_mod_cast hd0)]
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      field_simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, inv_totient_eq hm0]
    ring
  rw [Finset.sum_congr rfl step]
  calc _ ≤ (∑ d ∈ Icc 1 Q, sqfTot d / (d : ℝ)) * ∑ j ∈ Icc 1 Q, 1 / (j : ℝ) :=
        sum_divisors_le_mul Q (fun d => sqfTot d / (d : ℝ)) (fun j => 1 / (j : ℝ))
          (fun n => by have := sqfTot_nonneg n; positivity) (fun n => by positivity)
    _ ≤ 4 * (1 + Real.log Q) := by
        apply mul_le_mul (sum_inv_mul_totient_le Q) hH
          (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

end LeanLab.PNTPort.BV

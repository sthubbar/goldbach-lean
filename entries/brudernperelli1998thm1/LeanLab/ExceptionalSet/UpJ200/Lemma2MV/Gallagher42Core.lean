module

public import Mathlib
public import LeanLab.ExceptionalSet.State1539Data264

/-!
# A discrete Gallagher lemma, the analysis behind P0015 Lemma 4.2

Source P0015, Montgomery and Vaughan, The exceptional set in Goldbach's problem,
Acta Arith. 27, 1975, 353-370, Lemma 4.2 on page 357, Gallagher's Lemma 1, as used in the first
display of section 7 on page 366.

For coefficients `a n` on a finite set `s` of naturals put `S(η) = Σ a n e(nη)` and, for an
integer `H ≥ 1`, `B(m) = Σ_{m-H<n≤m} a n`. Then `S(η) Σ_{j<H} e(jη) = Σ_m B(m) e(mη)`,
Parseval for trigonometric polynomials on a unit period gives `∫ |S D_H|² = Σ |B(m)|²`, and
`|D_H(η)| ≥ H/2` for `|η| H ≤ 1/8`. Hence `∫_{-κ}^{κ} |S|² ≤ 4 H⁻² Σ_m |B(m)|²` when `κ H ≤ 1/8`.
This discrete form avoids Plancherel on the real line.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MV

open Real Finset
open LeanLab.ExceptionalSet.U1539 (eC)

/-- Continuity of `e(x)`, used for every integral in P0015 Lemma 4.2, page 357. -/
lemma gall42_continuous_eC : Continuous eC := by
  unfold eC; fun_prop

/-- Additivity `e(x) e(y) = e(x + y)`, P0015 page 354 notation. -/
lemma gall42_eC_add (x y : ℝ) : eC x * eC y = eC (x + y) := by
  unfold eC; rw [← Complex.exp_add]; push_cast; ring_nf

/-- Conjugation `conj e(x) = e(-x)`, P0015 page 354 notation. -/
lemma gall42_conj_eC (x : ℝ) : starRingEnd ℂ (eC x) = eC (-x) := by
  unfold eC; rw [← Complex.exp_conj]; congr 1
  simp [Complex.conj_ofReal, map_ofNat]

/-- Orthogonality `∫_{-1/2}^{1/2} e(kη) dη` is `1` at `k = 0` and `0` otherwise, the step of
Parseval behind P0015 Lemma 4.2, page 357. -/
lemma gall42_integral_eC_int (k : ℤ) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2), eC (η * k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]; norm_num
  · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero, hk']
    have hfun : (fun η : ℝ => eC (η * k)) =
        fun η : ℝ => Complex.exp ((2 * Real.pi * Complex.I * k) * η) := by
      funext η; simp only [eC]; push_cast; ring_nf
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * k) * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp ((2 * Real.pi * Complex.I * k) * ((-(1 / 2) : ℝ) : ℂ)) := by
      have : (2 * Real.pi * Complex.I * k) * ((1 / 2 : ℝ) : ℂ) =
          (2 * Real.pi * Complex.I * k) * ((-(1 / 2) : ℝ) : ℂ) + k * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1, sub_self, zero_div]

/-- Parseval for a trigonometric polynomial on a unit period,
`∫_{-1/2}^{1/2} |Σ c m e(mη)|² dη = Σ |c m|²`, used in the proof of P0015 Lemma 4.2, page 357. -/
lemma gall42_parseval (t : Finset ℕ) (c : ℕ → ℂ) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2), ‖∑ m ∈ t, c m * eC (η * m)‖ ^ 2 =
      ∑ m ∈ t, ‖c m‖ ^ 2 := by
  have hcont : ∀ k : ℝ, Continuous (fun η : ℝ => eC (η * k)) := fun k =>
    gall42_continuous_eC.comp (by fun_prop)
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ η : ℝ, (((‖∑ m ∈ t, c m * eC (η * m)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ m ∈ t, ∑ m' ∈ t, (c m * starRingEnd ℂ (c m')) * eC (η * (((m : ℤ) - m' : ℤ) : ℝ)) := by
    intro η
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl (fun m _ => sum_congr rfl (fun m' _ => ?_))
    rw [map_mul, gall42_conj_eC]
    have : eC (η * m) * eC (-(η * m')) = eC (η * (((m : ℤ) - m' : ℤ) : ℝ)) := by
      rw [gall42_eC_add]; congr 1; push_cast; ring
    rw [← this]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    refine sum_congr rfl (fun m hm => ?_)
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      have : ∀ m' ∈ t, c m * starRingEnd ℂ (c m') *
          (∫ η in (-(1 / 2 : ℝ))..(1 / 2), eC (η * ((m : ℝ) - m'))) =
          if m = m' then c m * starRingEnd ℂ (c m') else 0 := by
        intro m' _
        rw [show ((m : ℝ) - m') = (((m : ℤ) - m' : ℤ) : ℝ) by push_cast; ring,
          gall42_integral_eC_int]
        by_cases h : m = m'
        · subst h; simp
        · have : ((m : ℤ) - m' : ℤ) ≠ 0 := by omega
          simp [h, this]
      rw [sum_congr rfl this, Finset.sum_ite_eq, if_pos hm, Complex.mul_conj']
    · intro m' _
      exact ((hcont _).const_mul _ |>.intervalIntegrable _ _)
  · intro m _
    exact (continuous_finsetSum _ (fun m' _ => (hcont _).const_mul _)).intervalIntegrable _ _

end LeanLab.ExceptionalSet.UpJ200.Lemma2MV

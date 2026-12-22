module

public import LeanLab.LZCesaroShort.Theorem1PProved
public import LeanLab.PNTPort.ExplicitPsi1.Final

/-!
# The zero sum of Theorem 1 converges absolutely

Added for the Palomar entry. AI wrote this file. It shows that the `tsum` inside `ZH N H` is a
genuine sum and not the junk value `0` of a divergent family. Unconditional.
-/

@[expose] public section

namespace LeanLab.LZCesaroShort

open Complex

/-- One power of the second difference gives a summable family over the nontrivial zeros. -/
lemma summable_zero_power (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun ρ : PNTPort.ExplicitPsi1.Zall => (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
      ((x : ℂ) ^ (ρ.1 + 2) / (ρ.1 * (ρ.1 + 1) * (ρ.1 + 2)))) := by
  have hre : ∀ ρ : PNTPort.ExplicitPsi1.Zall, 0 < ρ.1.re := fun ρ => by
    have h : ρ.1 ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} :=
      PNTPort.ExplicitPsi1.Zall_eq ▸ ρ.2
    exact h.2.1
  rcases hx.eq_or_lt with h0 | hpos
  · refine summable_zero.congr fun ρ => ?_
    have h2 : ρ.1 + 2 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      have := hre ρ
      linarith
    rw [← h0, Complex.ofReal_zero, Complex.zero_cpow h2, zero_div, mul_zero]
  · have hs := ((PNTPort.ExplicitPsi1.summable_zterm hpos).norm.mul_left (x * x))
    refine Summable.of_norm_bounded hs fun ρ => ?_
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have h2 : (1 : ℝ) ≤ ‖ρ.1 + 2‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      have := hre ρ
      simp
      linarith
    have e : (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
        ((x : ℂ) ^ (ρ.1 + 2) / (ρ.1 * (ρ.1 + 1) * (ρ.1 + 2)))
        = (x : ℂ) * x * PNTPort.ExplicitPsi1.zterm x ρ.1 / (ρ.1 + 2) := by
      simp only [PNTPort.ExplicitPsi1.zterm]
      rw [show ρ.1 + 2 = ρ.1 + 1 + 1 by ring, cpow_add _ (1 : ℂ) hx0, cpow_add _ (1 : ℂ) hx0,
        cpow_one]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [e, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact div_le_self (by positivity) h2

/-- **The zero sum of Theorem 1 converges absolutely.** For integers `H ≤ N` the family summed in
`ZH N H` is summable over the nontrivial zeros of `ζ`. -/
theorem lz_cesaro_zeroSum_summable (N H : ℕ) (hHN : H ≤ N) :
    Summable (fun ρ : NontrivialZero => (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
      ((((N : ℂ) + H) ^ (ρ.1 + 2) - 2 * (N : ℂ) ^ (ρ.1 + 2) + ((N : ℂ) - H) ^ (ρ.1 + 2))
        / (ρ.1 * (ρ.1 + 1) * (ρ.1 + 2)))) := by
  have hHN' : (H : ℝ) ≤ N := by exact_mod_cast hHN
  have h1 := summable_zero_power ((N : ℝ) + H) (by positivity)
  have h2 := (summable_zero_power (N : ℝ) (by positivity)).mul_left 2
  have h3 := summable_zero_power ((N : ℝ) - H) (by linarith)
  have h := (h1.sub h2).add h3
  push_cast at h
  have h' : Summable (fun ρ : PNTPort.ExplicitPsi1.Zall => (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
      ((((N : ℂ) + H) ^ (ρ.1 + 2) - 2 * (N : ℂ) ^ (ρ.1 + 2) + ((N : ℂ) - H) ^ (ρ.1 + 2))
        / (ρ.1 * (ρ.1 + 1) * (ρ.1 + 2)))) := h.congr fun ρ => by ring
  rw [PNTPort.ExplicitPsi1.Zall_eq] at h'
  exact h'

end LeanLab.LZCesaroShort

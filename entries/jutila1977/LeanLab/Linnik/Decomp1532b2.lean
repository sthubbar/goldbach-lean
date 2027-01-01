module

public import Mathlib
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import LeanLab.PNTPort.DirichletZF.LogDerivStrip
public import LeanLab.PNTPort.DirichletZF.ZeroFree

/-!
Local bounds for the logarithmic derivative of Dirichlet L-functions and local zero sums, after
P. X. Gallagher 1970, A large sieve density estimate near sigma = 1, pages 334 and 335. This copy
keeps only the declarations that the Jutila entry uses.
AI wrote the Lean code, Codex, lab task 262. Goldbach is open.
-/

@[expose] public section

open Polynomial Finset Metric Complex
open Finset MeasureTheory

open Complex Set Filter Metric Finset
open scoped LSeries.notation
namespace LeanLab.Linnik.Decomp1532b2

/-- Gallagher 1970 p.334 the right half plane logarithmic derivative bound. -/
theorem norm_logDeriv_right_halfplane : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t d : ℝ), d ∈ Set.Ioo 0 1 →
      ‖deriv χ.LFunction (1 + d + I * t) / χ.LFunction (1 + d + I * t)‖ ≤ 1 / d + A := by
  obtain ⟨A, hA, hbound⟩ := ShiftZeroBound
  refine ⟨A, hA, ?_⟩
  intro q hq χ t d hd
  let s : ℂ := 1 + d + I * t
  have hs : 1 < s.re := by dsimp [s]; simp; linarith [hd.1]
  have hsr : s.re = 1 + d := by dsimp [s]; simp
  have hs' : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd.1]
  have hm := ArithmeticFunction.LSeriesSummable_vonMangoldt hs'
  have hc := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hterm (n : ℕ) : ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s n‖ ≤
      (LSeries.term ↗ArithmeticFunction.vonMangoldt ((1 + d : ℝ) : ℂ) n).re := by
    by_cases hn : n = 0
    · subst n; simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hp : 0 < (n : ℝ) ^ (1 + d) := Real.rpow_pos_of_pos hn0 _
    have hcp : (n : ℂ) ^ ((1 + d : ℝ) : ℂ) = (((n : ℝ) ^ (1 + d) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
    simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply, norm_div, norm_mul]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hsr, hcp, ← Complex.ofReal_div, Complex.ofReal_re]
    have hmpos : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmpos]
    apply div_le_div_of_nonneg_right _ hp.le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ.norm_le_one _) hmpos
  have hle : ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s‖ ≤
      (LSeries ↗ArithmeticFunction.vonMangoldt ((1 + d : ℝ) : ℂ)).re := by
    rw [LSeries, LSeries, Complex.re_tsum hm]
    exact (norm_tsum_le_tsum_norm hc.norm).trans
      (hc.norm.tsum_le_tsum hterm (Complex.reCLM.summable hm))
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs'] at hle
  have he := LeanLab.PNTPort.DirichletZF.neg_logDeriv_eq_LSeries χ hs
  have hn : ‖deriv χ.LFunction s / χ.LFunction s‖ =
      ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s‖ := by
    rw [← he, neg_div, norm_neg]
  change ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ _
  rw [hn]
  apply hle.trans
  have hz := hbound d hd
  simpa only [Complex.ofReal_add, Complex.ofReal_one, neg_div, neg_re] using hz

/-- Gallagher p.333 local density lemma, elementary reciprocal pole estimate. -/
theorem reciprocal_pole_re_ge {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hzre : z.re ≤ 0) (hzn : ‖z‖ ≤ r) :
    1 / (4 * r) ≤ (((r : ℂ) - z)⁻¹).re := by
  have hvre : r ≤ ((r : ℂ) - z).re := by simp; linarith
  have hv0 : (r : ℂ) - z ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hvn : ‖(r : ℂ) - z‖ ≤ 2 * r := by
    calc
      _ ≤ ‖(r : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 * r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; linarith
  rw [Complex.inv_re]
  apply (div_le_div_iff₀ (by positivity : 0 < 4 * r) (Complex.normSq_pos.mpr hv0)).2
  have hs : Complex.normSq ((r : ℂ) - z) = ‖(r : ℂ) - z‖ ^ 2 := (Complex.sq_norm _).symm
  rw [hs]
  nlinarith [norm_nonneg ((r : ℂ) - z)]
end LeanLab.Linnik.Decomp1532b2

namespace LeanLab.Linnik.Decomp1532b2
open LeanLab.PNTPort.DirichletZF

/-- Gallagher 1970 p.333 Linnik local density bound, with multiplicity.
The zeros are expressed in the existing shifted coordinates centered at three halves plus i t. -/
theorem local_disc_order_sum_nonprincipal_add_one : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t r : ℝ),
      0 < r → r ≤ 1 / 8 →
      (∑ ρ ∈ (zset hχ t).filter (fun ρ => ‖ρ + (1 / 2 : ℂ)‖ ≤ r),
        (analyticOrderNatAt (fShift χ t) ρ : ℝ)) ≤ C * (1 + r * Real.log (Bt q t)) := by
  obtain ⟨A, hA, hnorm⟩ := norm_logDeriv_right_halfplane
  refine ⟨4 * (K0 + A + 1), by have := K0_pos; positivity, ?_⟩
  intro q hq χ hχ t r hr hrl
  have hr1 : r < 1 := by linarith
  let z : ℂ := (r : ℂ) - 1 / 2
  let T : Finset ℂ := zset hχ t
  let S : Finset ℂ := T.filter (fun ρ => ‖ρ + (1 / 2 : ℂ)‖ ≤ r)
  let F : ℂ := deriv χ.LFunction (1 + r + I * t) / χ.LFunction (1 + r + I * t)
  let V : ℂ := ∑ ρ ∈ T, (analyticOrderNatAt (fShift χ t) ρ : ℂ) / (z - ρ)
  obtain ⟨hz, he⟩ := shift_setup hχ t ⟨hr, hr1⟩
  have hkey := logDeriv_sub_sum_le hχ t hz
  have hd : deriv (fShift χ t) z = deriv χ.LFunction (1 + r + I * t) := by
    unfold fShift
    rw [deriv_comp_add_const]
    exact congrArg (deriv χ.LFunction) he
  have hv : fShift χ t z = χ.LFunction (1 + r + I * t) := by
    unfold fShift
    exact congrArg χ.LFunction he
  have hkey' : ‖F - V‖ ≤ K0 * Real.log (Bt q t) := by
    change ‖deriv (fShift χ t) z / fShift χ t z - V‖ ≤ _ at hkey
    rw [hd, hv] at hkey
    exact hkey
  have hV : V.re ≤ 1 / r + A + K0 * Real.log (Bt q t) := by
    calc
      V.re ≤ ‖V‖ := Complex.re_le_norm _
      _ = ‖F - (F - V)‖ := by congr 1; ring
      _ ≤ ‖F‖ + ‖F - V‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hnorm q χ t r ⟨hr, hr1⟩) hkey'
  have hzeroRe (ρ : ℂ) (hρ : ρ ∈ T) : (ρ + (1 / 2 : ℂ)).re ≤ 0 := by
    have hz0 := (mem_zset.mp hρ).2
    have hreal : (ρ + ((3 : ℂ) / 2 + I * t)).re < 1 := by
      by_contra h
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp h) hz0
    norm_num at hreal ⊢
    linarith
  have hpositive (ρ : ℂ) (hρ : ρ ∈ T) :
      0 ≤ ((analyticOrderNatAt (fShift χ t) ρ : ℂ) / (z - ρ)).re := by
    apply re_natCast_div_nonneg
    dsimp [z]
    have := hzeroRe ρ hρ
    norm_num [z] at this ⊢
    linarith
  have hnear (ρ : ℂ) (hρ : ρ ∈ S) :
      (analyticOrderNatAt (fShift χ t) ρ : ℝ) / (4 * r) ≤
        ((analyticOrderNatAt (fShift χ t) ρ : ℂ) / (z - ρ)).re := by
    obtain ⟨hρT, hρn⟩ := mem_filter.mp hρ
    have hp := reciprocal_pole_re_ge hr (hzeroRe ρ hρT) hρn
    have hez : z - ρ = (r : ℂ) - (ρ + 1 / 2) := by dsimp [z]; ring
    rw [hez]
    simp only [div_eq_mul_inv, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    simpa only [one_div, one_mul] using mul_le_mul_of_nonneg_left hp
      (Nat.cast_nonneg (analyticOrderNatAt (fShift χ t) ρ) : (0 : ℝ) ≤ _)
  have hsum : (∑ ρ ∈ S, (analyticOrderNatAt (fShift χ t) ρ : ℝ)) / (4 * r) ≤
      1 / r + A + K0 * Real.log (Bt q t) := by
    apply le_trans _ hV
    dsimp only [V]
    rw [Complex.re_sum, sum_div]
    exact (sum_le_sum (fun ρ hρ => hnear ρ hρ)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ρ hρ _ => hpositive ρ hρ))
  have hnum := (div_le_iff₀ (by positivity : 0 < 4 * r)).mp hsum
  have hex : (1 / r + A + K0 * Real.log (Bt q t)) * (4 * r) =
      4 + 4 * A * r + 4 * K0 * (r * Real.log (Bt q t)) := by field_simp
  rw [hex] at hnum
  have hAr : A * r ≤ A := mul_le_of_le_one_right (by linarith) hr1.le
  have hrt : 0 ≤ r * Real.log (Bt q t) := mul_nonneg hr.le (Real.log_nonneg (one_lt_Bt t).le)
  change (∑ ρ ∈ S, (analyticOrderNatAt (fShift χ t) ρ : ℝ)) ≤ _
  have hK := K0_pos
  nlinarith [mul_nonneg (show 0 ≤ A + 1 by linarith) hrt]

end LeanLab.Linnik.Decomp1532b2

namespace LeanLab.Linnik.Decomp1532b2
open LeanLab.PNTPort.DirichletZF
end LeanLab.Linnik.Decomp1532b2

namespace LeanLab.Linnik.Decomp1532b2
open LeanLab.PNTPort.DirichletZF
/-- Gallagher p.333 local density bound in the original L-function coordinates. -/
theorem local_zero_order_sum_nonprincipal : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ t r : ℝ, 0 < r → r ≤ 1 / 8 → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ ‖ρ - (1 + I * t)‖ ≤ r) →
      (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
        C * (1 + r * Real.log (Bt q t)) := by
  classical
  obtain ⟨C, hC, hcount⟩ := local_disc_order_sum_nonprincipal_add_one
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ t r hr hrl S hS
  let c : ℂ := 3 / 2 + I * t
  let U : Finset ℂ := S.image (fun ρ => ρ - c)
  let T : Finset ℂ := (zset hχ t).filter (fun ρ => ‖ρ + (1 / 2 : ℂ)‖ ≤ r)
  have hsub : U ⊆ T := by
    intro u hu
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hu
    have hzero := (hS ρ hρ).1
    have hnear := (hS ρ hρ).2
    apply mem_filter.mpr
    have he : ρ - c + 1 / 2 = ρ - (1 + I * t) := by dsimp [c]; ring
    refine ⟨mem_zset.mpr ⟨?_, ?_⟩, by rwa [he]⟩
    · have hn : ‖ρ - c‖ ≤ ‖ρ - (1 + I * t)‖ + 1 / 2 := by
        have he' : ρ - c = (ρ - (1 + I * t)) - (1 / 2 : ℂ) := by dsimp [c]; ring
        rw [he']
        simpa using norm_sub_le (ρ - (1 + I * t)) (1 / 2 : ℂ)
      linarith
    · simpa only [fShift, c, sub_add_cancel] using hzero
  have hord (ρ : ℂ) : analyticOrderNatAt (fShift χ t) (ρ - c) = analyticOrderNatAt χ.LFunction ρ := by
    unfold fShift
    change analyticOrderNatAt (fun z => χ.LFunction (z + c)) (ρ - c) = _
    rw [analyticOrderNatAt_fun_comp_add_right, sub_add_cancel]
  have heq : (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ)) =
      ∑ u ∈ U, (analyticOrderNatAt (fShift χ t) u : ℝ) := by
    dsimp only [U]
    rw [sum_image (fun a ha b hb h => by
      have hh := congrArg (fun x : ℂ => x + c) h
      simpa only [sub_add_cancel] using hh)]
    simp only [hord]
  rw [heq]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
    (hcount q χ hχ t r hr hrl)

end LeanLab.Linnik.Decomp1532b2

namespace LeanLab.Linnik.Decomp1532b2
open Set MeasureTheory Finset

end LeanLab.Linnik.Decomp1532b2

namespace LeanLab.Linnik.Decomp1532b2
open Finset MeasureTheory Real
end LeanLab.Linnik.Decomp1532b2

open Complex Set Filter LSeries
open scoped LSeries.notation Topology

open Complex Set Filter Metric Finset
open scoped Topology

namespace LeanLab.Linnik.Decomp1532b2
open LeanLab.PNTPort.DirichletZF
end LeanLab.Linnik.Decomp1532b2
namespace LeanLab.Linnik.Decomp1532b2
open LeanLab.PNTPort.DirichletZF
end LeanLab.Linnik.Decomp1532b2
namespace LeanLab.Linnik.Decomp1532b2
open LeanLab.PNTPort.DirichletZF
end LeanLab.Linnik.Decomp1532b2

open Complex Set Filter Metric Finset
open scoped Topology
namespace LeanLab.Linnik.Decomp1532b2
open LeanLab.PNTPort.DirichletZF
end LeanLab.Linnik.Decomp1532b2

open Finset Complex

open Finset

open Finset Complex
open LeanLab.PNTPort.DirichletZF

open Finset Complex
open LeanLab.PNTPort.DirichletZF
namespace LeanLab.Linnik.Decomp1532b2
end LeanLab.Linnik.Decomp1532b2

open Complex LSeries LeanLab.PNTPort.DirichletZF
open scoped LSeries.notation

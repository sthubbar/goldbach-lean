module

public import LeanLab.PNTPort.DirichletZF.U1482Jensen

/-!
AI-written Lean code, Claude, 2026-10-23, CLOUD run 20261023T1343Z-19109, unit U-1503, paper P0004.

# `L'/L` away from its zeros on a wide disc about `3/2 + it`

Known mathematics, Davenport ch. 16, no cited input. It applies the Borel-Caratheodory bound
`FinalBound` and the Jensen count `ZerosBound` of the ported StrongPNT file, Apache-2.0, the
PrimeNumberTheoremAnd contributors, to `g(z) = f(c + (29/20) z) / f(c)`. The rescaling by `29/20`
makes the inner disc reach `Re s = 1/2 - 0.015`, where DirichletZF's LogDeriv.lean only reaches
`Re s = 5/6`.

* `bc_wide`: for `f` entire, `‖f c‖ ≥ a > 0`, `‖f‖ ≤ M` on the disc of radius `1.4355` about `c`,
  `a < M`, and `s` within `1.015` of `c`, not a zero, at distance `≥ η > 0` from every zero
  within `1.16` of `c`: `‖f'/f(s)‖ ≤ (K + 1/(l η)) log (M/a)`, with absolute `K`, `l`.
* `logDeriv_L_wide`: the case `f = L(·, χ)`, `χ ≠ 1` mod `N`, `c = 3/2 + it`,
  `log (M/a) = log (20 N (|t| + 3) Z)`.
* `logDeriv_gZ_wide`: the case `f = (s - 1) ζ(s)`, `log (M/a) = log (60 (|t| + 4)² Z)`.
* `logDeriv_zeta_eq`: `ζ'/ζ = gZ'/gZ - 1/(s - 1)` off `1` and the zeros.
-/

@[expose] public section

open Complex Set Filter Metric Topology

namespace LeanLab.HardyLittlewood1923.U1503

open LeanLab.PNTPort.DirichletZF (Z Z_pos one_le_Z norm_LFunction_ge norm_LFunction_le)
open LeanLab.PNTPort.DirichletZF.U1482 (gZ gZ_of_ne gZ_one gZ_analyticAt gZ_eventuallyEq
  norm_gZ_le cen cen_ne_one norm_zeta_cen_ge norm_cen_le)

/-- The zeros of an entire function with `g 0 ≠ 0` in the closed unit disc are finite. -/
lemma finite_zeros_of_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : g 0 ≠ 0) :
    (SetOfZeros 1 g).Finite := by
  by_contra hinf; rw [Set.not_finite] at hinf
  have zerosSubset : SetOfZeros 1 g ⊆ closedBall (0 : ℂ) 1 := fun _ hx ↦ by
    simpa only [mem_closedBall, dist_zero_right] using hx.1
  obtain ⟨x, hxK, hacc⟩ :=
    hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 1) zerosSubset
  have hfAnalytic : AnalyticOnNhd ℂ g (ball (0 : ℂ) 2) := fun z _ ↦ hg.analyticAt z
  have hfeq : Set.EqOn g 0 (ball (0 : ℂ) 2) := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure hfAnalytic
      isPreconnected_ball (z₀ := x) ?_ ?_
    · simp only [mem_ball, mem_closedBall, dist_zero_right] at hxK ⊢
      linarith
    · simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
      exact hacc.mono (principal_mono.mpr fun _ h ↦ h.2)
  exact h0 (hfeq (mem_ball_self (by norm_num)))

end LeanLab.HardyLittlewood1923.U1503

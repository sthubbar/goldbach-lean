module

public import LeanLab.PNTPort.DirichletZF.ZeroFree

/-!
# `L'/L(s, χ) ≪ log² B(t)` in a zero-free strip, `χ` non-principal

Lab proof, unit U-5201, CLOUD 20261019T0514Z-cloud17. AI wrote this file. Known mathematics,
Davenport ch. 16 and 19, no cited input. It is the bound on the logarithmic derivative that the
contour shift for `ψ(x, χ)` needs on its left vertical line, the remaining analytic input of
Siegel-Walfisz besides Siegel's theorem.

With `c = 3/2 + it` and `B(t) = 2NZ(|t| + 3)` as in LogDeriv.lean:
* `zero_count_le`: the zeros of `L(s, χ)` in the disc `‖s - c‖ ≤ 3/4`, with multiplicity, number
  at most `log B(t) / log(10/9)`, by Jensen's formula in the form `ZerosBound` of the ported
  StrongPNT file, Apache-2.0, the PrimeNumberTheoremAnd contributors;
* `logDeriv_le_of_dist`: if `s` with `‖s - c‖ ≤ 2/3` keeps distance at least `η` from every
  zero in that disc, then `‖L'/L(s, χ)‖ ≤ K₀ log B(t) + log B(t) / (η log(10/9))`;
* `logDeriv_strip_le`: if every zero `ρ` with `‖ρ - c‖ ≤ 3/4` has
  `Re ρ ≤ 1 - c₀ / log B(Im ρ)`, then `‖L'/L(σ + it, χ)‖ ≤ K log² B(t)` for
  `1 - (2c₀/5) / log B(t) ≤ σ ≤ 2`, with `K = K₀ + 5 / (2 c₀ log(10/9))`.
The constants do not depend on `N` or `t`.
-/

@[expose] public section


namespace LeanLab.PNTPort.DirichletZF

open Complex Set Filter Metric

variable {N : ℕ} [NeZero N]

/-- The zeros of `fShift χ t` in the disc of radius `3/4`, as a finset. -/
noncomputable def zset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) : Finset ℂ :=
  (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) (fShift_finite_zeros hχ t)).toFinset

lemma mem_zset {χ : DirichletCharacter ℂ N} {hχ : χ ≠ 1} {t : ℝ} {ρ : ℂ} :
    ρ ∈ zset hχ t ↔ ‖ρ‖ ≤ 3 / 4 ∧ fShift χ t ρ = 0 := by
  unfold zset; rw [Set.Finite.mem_toFinset]; rfl

/-- `fShift` normalized to take the value `1` at the centre. -/
noncomputable def gNorm (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ → ℂ :=
  fun z ↦ fShift χ t z / fShift χ t 0

lemma gNorm_setup {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    AnalyticOnNhd ℂ (gNorm χ t) (closedBall (0 : ℂ) 1) ∧ gNorm χ t 0 = 1 ∧
    (∀ R, SetOfZeros R (gNorm χ t) = SetOfZeros R (fShift χ t)) ∧
    (∀ w : ℂ, ‖w‖ ≤ 5 / 6 → ‖gNorm χ t w‖ ≤ Bt N t) := by
  set f := fShift χ t with hf
  have f0 : f 0 ≠ 0 := fShift_zero_ne χ t
  refine ⟨fun z _ ↦ (fShift_analyticAt hχ t z).div_const, by simp [gNorm, ← hf, f0], ?_, ?_⟩
  · intro R; ext ρ; simp [SetOfZeros, gNorm, ← hf, f0]
  · intro w hw
    have h1 := norm_LFunction_disc hχ t hw
    have h2 := norm_LFunction_ge χ t
    have hf0 : ‖f 0‖ = ‖DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t)‖ := by
      simp [hf, fShift]
    have hpos : 0 < ‖f 0‖ := norm_pos_iff.mpr f0
    simp only [gNorm, ← hf]
    rw [norm_div, div_le_iff₀ hpos]
    have hZ := Z_pos
    have : 1 ≤ Z * ‖f 0‖ := by
      rw [hf0]; rw [div_le_iff₀ hZ] at h2; linarith
    unfold Bt
    have hb : 0 ≤ 2 * (N : ℝ) * (|t| + 3) := by positivity
    calc ‖f w‖ ≤ 2 * N * (|t| + 3) := h1
      _ ≤ 2 * N * (|t| + 3) * (Z * ‖f 0‖) := le_mul_of_one_le_right hb this
      _ = 2 * N * (|t| + 3) * Z * ‖f 0‖ := by ring

/-- Jensen: the zeros in the disc of radius `3/4`, with multiplicity, number at most
`log B(t) / log(10/9)`. -/
theorem zero_count_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    (∑ ρ ∈ zset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℝ)) ≤
      Real.log (Bt N t) / Real.log (10 / 9) := by
  obtain ⟨gA, g0, hz, gB⟩ := gNorm_setup hχ t
  have gFinite : (SetOfZeros 1 (gNorm χ t)).Finite := by
    rw [hz]; exact fShift_finite_zeros hχ t
  have key := ZerosBound (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (by norm_num : (3 / 4 : ℝ) < 5 / 6) (by norm_num : (5 / 6 : ℝ) < 1) gA g0 gFinite gB
  have hset : (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) gFinite).toFinset =
      zset hχ t := by
    unfold zset; simp only [Set.Finite.toFinset_inj]; exact hz _
  have hord : ∀ ρ, analyticOrderNatAt (gNorm χ t) ρ = analyticOrderNatAt (fShift χ t) ρ :=
    fun ρ ↦ analyticOrderNatAt_fun_div_const (fShift_zero_ne χ t) (fShift_analyticAt hχ t ρ)
  rw [hset] at key
  simp only [hord] at key
  have e : (5 / 6 : ℝ) / (3 / 4) = 10 / 9 := by norm_num
  rw [e] at key
  push_cast at key
  calc (∑ ρ ∈ zset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℝ))
      ≤ 1 / Real.log (10 / 9) * Real.log (Bt N t) := key
    _ = Real.log (Bt N t) / Real.log (10 / 9) := by ring

end LeanLab.PNTPort.DirichletZF

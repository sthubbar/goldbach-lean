module

public import LeanLab.ExceptionalSet.Decomp547a

/-!
The cancellation estimate used at each translated frequency in P0082 page 370.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.Task767

open Filter Finset U1539
open BrudernPerelli1998 (F)

/-- A positive power of the logarithm tends to infinity, as in the scales of
P0082 page 354 Theorem 2 and page 359 Lemma 4. -/
theorem log_power_tendsto (p : ℝ) (hp : 0 < p) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- LEAF. Class MEDIUM. P0082 page 370 after display 41.
The upper half sum has the required cancellation away from zero.
CONDITIONAL ON P0082 Theorem 2 on page 354. -/
theorem lemma9_shift_minor_arc (hT : Theorem2) (γ δ : ℝ) (hγ1 : 1 < γ)
    (hγ2 : γ < 3 / 2) (hδ : 0 < δ) (hδγ : δ < (γ - 1) / 8) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop, ∀ β : ℝ,
      F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ →
      ‖∑ n ∈ Ioc (N / 2) N, eC (β * F γ n)‖ ≤ N / calE γ κ N := by
  set C : ℝ := (γ - 1) / 2
  have hC : 0 < C := by dsimp [C]; linarith
  have hmargin : 0 < C / 2 - δ := by dsimp [C]; linarith
  obtain ⟨η, A, hη, hsum⟩ := hT γ hγ1 hγ2 (1 - δ) C
    (by linarith) (by linarith) hC (by dsimp [C]; linarith)
  set p : ℝ := 3 - 2 * γ
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : 0 < 1 - p := by dsimp [p]; linarith
  set κ : ℝ := η / 4
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hηκ : η = 4 * κ := by dsimp [κ]; ring
  refine ⟨κ, hκ, ?_⟩
  have hpowγ := eventually_atTop.mpr
    (Decomp547a.upper_half_power_lower γ (1 / 2) (by linarith) (by norm_num))
  have hpowp := eventually_atTop.mpr
    (Decomp547a.upper_half_power_lower p (1 / 2) hp (by norm_num))
  filter_upwards [eventually_ge_atTop (16 : ℕ), hpowγ, hpowp,
    (log_power_tendsto γ (by linarith)).eventually_ge_atTop (Real.log 2 / (C / 2 - δ)),
    (log_power_tendsto (1 - p) hp1).eventually_ge_atTop (2 * κ),
    (log_power_tendsto p hp).eventually_ge_atTop (Real.log (|A| + 1) / κ)]
    with N hN hγpow hppow hfreq hunit hconst
  intro β hβlo hβhi
  let M : ℕ := (N + 1) / 2
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by dsimp [M]; omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogp : 0 ≤ Real.log (N : ℝ) ^ p := Real.rpow_nonneg hlog.le _
  have hlower : F γ (2 * M) ^ (-(1 - δ)) ≤ |β| := by
    refine le_trans ?_ hβlo.le
    have hNM : (N : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (show N ≤ 2 * M by dsimp [M]; omega)
    have hlogs := Real.rpow_le_rpow hlog.le (Real.log_le_log hNpos hNM)
      (show 0 ≤ γ by linarith)
    simp only [F, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hupper : |β| ≤ F γ M ^ C := by
    refine hβhi.trans ?_
    rw [F, F, ← Real.exp_mul, ← Real.exp_mul,
      ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := (div_le_iff₀ hmargin).mp hfreq
    have h₂ := mul_le_mul_of_nonneg_right hγpow hC.le
    change (1 - 1 / 2) * Real.log (N : ℝ) ^ γ * C ≤ Real.log (M : ℝ) ^ γ * C at h₂
    nlinarith
  let u := κ * Real.log (N : ℝ) ^ p
  have hdec : Real.exp (-η * Real.log (M : ℝ) ^ p) ≤ Real.exp (-2 * u) := by
    apply Real.exp_le_exp.mpr
    change (1 - 1 / 2) * Real.log (N : ℝ) ^ p ≤ Real.log (M : ℝ) ^ p at hppow
    have h := mul_le_mul_of_nonneg_left hppow hη.le
    rw [hηκ] at h
    dsimp only [u]
    nlinarith
  have hscale : 2 * u ≤ Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hunit hlogp
    rw [← Real.rpow_add hlog, show 1 - p + p = 1 by ring, Real.rpow_one] at h
    dsimp [u]
    nlinarith
  have h1 : 1 ≤ (N : ℝ) * Real.exp (-2 * u) := by
    have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hscale)
      (Real.exp_pos (-2 * u)).le
    rwa [Real.exp_log hNpos, ← Real.exp_add,
      show 2 * u + -2 * u = 0 by ring, Real.exp_zero] at h
  have hA : |A| + 1 ≤ Real.exp u := by
    rw [← Real.exp_log (by positivity : 0 < |A| + 1)]
    apply Real.exp_le_exp.mpr
    simpa only [u, mul_comm] using (div_le_iff₀ hκ).mp hconst
  have hraw : ‖expSumF γ β M‖ ≤ |A| * N * Real.exp (-2 * u) := by
    refine (hsum M hM β hlower hupper).trans ?_
    calc
      _ ≤ |A| * M * Real.exp (-η * Real.log (M : ℝ) ^ p) := by
        gcongr
        exact le_abs_self A
      _ ≤ _ := by gcongr
  calc
    _ ≤ ‖expSumF γ β M‖ + 1 := Decomp547a.upper_half_sum_norm_le γ β N
    _ ≤ (|A| + 1) * N * Real.exp (-2 * u) := by
      linarith [hraw, h1]
    _ ≤ Real.exp u * N * Real.exp (-2 * u) := by gcongr
    _ = N / calE γ κ N := by
      rw [calE, mul_comm (Real.exp u), mul_assoc, ← Real.exp_add, div_eq_mul_inv,
        ← Real.exp_neg]
      congr 2
      dsimp [u, p]
      ring

end LeanLab.ExceptionalSet.Task767

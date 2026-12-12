module

public import LeanLab.Vendor.GoldbachRH.Prop13ZeroSums

/-!
# The `𝒯` row of Proposition 13: arithmetic inputs

(L2) after partial summation against the kernel (`l2W_of_l2`), and the arithmetic inputs at
`e^V` from (L2) and Schoenfeld's bound for `ψ` (`arithInputs_of`).

## Provenance

Vendored from `lean/GoldbachRH/Prop13Arith.lean` of
https://github.com/anser-software/goldbach-numbers-in-short-intervals, commit
471d1c374c326bb26730940269cca3677e5c0817, Zenodo doi:10.5281/zenodo.24441477.
Copyright (c) 2026 Anton Vynohradov. MIT License; the licence text is in
`THIRD_PARTY/GoldbachRH-LICENSE` of this entry.
The proof of the script T row of Proposition 13 from cited results, the `Prop13*`
files, is by Avinash Bhojanapalli, pull request 2 of that repository.
Changes made in this copy are listed in `PORTING.md`.
-/

@[expose] public section


set_option linter.unusedSectionVars false

open Real

namespace GoldbachRH.Prop13

open scoped ENNReal

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ### The arithmetic inputs from the cited results -/

/-- **(L2)**: under RH, `Σ_{n ≤ t} Λ(n)²/n ≤ ½ log² t + 0.04` for `t ≥ 1`. -/
def L2 : Prop :=
  RiemannHypothesis → ∀ t : ℝ, 1 ≤ t →
    ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, Λ n ^ 2 / (n : ℝ) ≤ log t ^ 2 / 2 + 0.04

/-- (L2) after partial summation against `W(log t)`, with (K2); proved below as `l2W_of_l2`. -/
def L2W : Prop :=
  RiemannHypothesis → ∀ V : ℝ, log 73.2 ≤ V →
    ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, Λ n ^ 2 / (n : ℝ) * W V (log n) ≤ 0.04 + V ^ 2 / π ^ 2

/-- One step of the partial summation: `W(b)(b² - a²)/2 ≤ ∫_a^b v W(v) dv` for
`0 ≤ a ≤ b ≤ V`. -/
lemma step_integral {V a b : ℝ} (hV : 0 < V) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ V) :
    W V b * ((b ^ 2 - a ^ 2) / 2) ≤ ∫ v in a..b, v * W V v := by
  have hc : Continuous fun v : ℝ => v * W V v := continuous_id.mul (continuous_W hV)
  have h1 : ∫ v in a..b, v * W V b = W V b * ((b ^ 2 - a ^ 2) / 2) := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  rw [← h1]
  refine intervalIntegral.integral_mono_on hab
    ((continuous_id.mul continuous_const).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) fun v hv => ?_
  exact mul_le_mul_of_nonneg_left (W_antitone hV (ha.trans hv.1) hv.2 hb) (ha.trans hv.1)

/-- **(L2) after partial summation.** -/
theorem l2W_of_l2 (h2 : L2) : L2W := by
  intro hRH V hV
  have hV0 : 0 < V := lt_of_lt_of_le (log_pos (by norm_num)) hV
  have h73 : (73.2 : ℝ) ≤ exp V := by
    rw [← log_le_iff_le_exp (by norm_num)]; exact hV
  set N := ⌊exp V⌋₊ with hN
  have hNle : (N : ℝ) ≤ exp V := Nat.floor_le (exp_pos V).le
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  let x : ℕ → ℝ := fun n => Λ n ^ 2 / (n : ℝ)
  let w : ℕ → ℝ := fun n => W V (log n)
  have hx0 : ∀ n, 0 ≤ x n := fun n => by positivity
  have hw0 : ∀ n, 0 ≤ w n := fun n => W_nonneg hV0 _
  have hc : Continuous fun v : ℝ => v * W V v := continuous_id.mul (continuous_W hV0)
  have hS : ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Finset.Icc 1 m, x n ≤ log m ^ 2 / 2 + 0.04 := by
    intro m hm
    have := h2 hRH m (by exact_mod_cast hm)
    rwa [Nat.floor_natCast] at this
  have hlogle : ∀ m : ℕ, 1 ≤ m → m ≤ N → log m ≤ V := by
    intro m hm hmN
    rw [log_le_iff_le_exp (by exact_mod_cast hm)]
    exact (Nat.cast_le.2 hmN).trans hNle
  -- the invariant
  have key : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∑ n ∈ Finset.Icc 1 m, x n * w n
        + (log m ^ 2 / 2 + 0.04 - ∑ n ∈ Finset.Icc 1 m, x n) * w m
        ≤ 0.04 + ∫ v in (0 : ℝ)..log m, v * W V v := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have hx1 : x 1 = 0 := by simp [x]
      have hw1 : w 1 ≤ 1 := W_le_one hV0 _
      simp only [Finset.Icc_self, Finset.sum_singleton, hx1, Nat.cast_one, log_one]
      simp only [intervalIntegral.integral_same]
      nlinarith [hw0 1]
    | succ m hm ih =>
      intro hmN
      have ih' := ih (by omega)
      have ha : (0 : ℝ) ≤ log m := log_nonneg (by exact_mod_cast hm)
      have hab : log (m : ℝ) ≤ log ((m + 1 : ℕ) : ℝ) :=
        log_le_log (by exact_mod_cast hm) (by push_cast; linarith)
      have hb : log ((m + 1 : ℕ) : ℝ) ≤ V := hlogle (m + 1) (by omega) hmN
      have hstep := step_integral hV0 ha hab hb
      have hadd : (∫ v in (0 : ℝ)..log m, v * W V v)
          + ∫ v in log (m : ℝ)..log ((m + 1 : ℕ) : ℝ), v * W V v
          = ∫ v in (0 : ℝ)..log ((m + 1 : ℕ) : ℝ), v * W V v :=
        intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (log m))
          (hc.intervalIntegrable (log m) (log ((m + 1 : ℕ) : ℝ)))
      have hanti : w (m + 1) ≤ w m := W_antitone hV0 ha hab hb
      have hgap : 0 ≤ log m ^ 2 / 2 + 0.04 - ∑ n ∈ Finset.Icc 1 m, x n := by
        linarith [hS m hm]
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ← hadd]
      have h1 := mul_le_mul_of_nonneg_left hanti hgap
      simp only [w] at hstep h1 ih' ⊢
      nlinarith [h1, hstep, ih']
  have hfin := key N hN1 le_rfl
  have hgapN : 0 ≤ (log N ^ 2 / 2 + 0.04 - ∑ n ∈ Finset.Icc 1 N, x n) * w N :=
    mul_nonneg (by linarith [hS N hN1]) (hw0 N)
  have hlogN : log N ≤ V := hlogle N hN1 le_rfl
  have hlogN0 : (0 : ℝ) ≤ log N := log_nonneg (by exact_mod_cast hN1)
  have htail : 0 ≤ ∫ v in log (N : ℝ)..V, v * W V v :=
    intervalIntegral.integral_nonneg hlogN fun v hv =>
      mul_nonneg (hlogN0.trans hv.1) (W_nonneg hV0 v)
  have hadd : (∫ v in (0 : ℝ)..log N, v * W V v) + ∫ v in log (N : ℝ)..V, v * W V v
      = ∫ v in (0 : ℝ)..V, v * W V v :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (log N)) (hc.intervalIntegrable (log N) V)
  have hK2 := K2 hV0
  have hsub : ∑ n ∈ Finset.Icc 2 N, x n * w n ≤ ∑ n ∈ Finset.Icc 1 N, x n * w n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => mul_nonneg (hx0 n) (hw0 n)
    intro n hn
    have := Finset.mem_Icc.1 hn
    exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
  have hgoal : ∑ n ∈ Finset.Icc 2 N, x n * w n ≤ 0.04 + V ^ 2 / π ^ 2 := by
    have e : 2 * V ^ 2 / π ^ 2 = 2 * (V ^ 2 / π ^ 2) := by ring
    rw [e] at hK2
    linarith
  exact hgoal

/-- **Schoenfeld's bound for `ψ` under RH** (Schoenfeld 1976, Thm. 10, (6.2)). -/
def SchoenfeldPsi : Prop :=
  RiemannHypothesis → ∀ u : ℝ, 73.2 ≤ u → |Chebyshev.psi u - u| ≤ √u * log u ^ 2 / (8 * π)

lemma vonMangoldt_le_sq_div {n : ℕ} : Λ n ≤ Λ n ^ 2 / log 2 := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  rw [ArithmeticFunction.vonMangoldt_apply]
  split_ifs with h
  · have hn1 : n ≠ 1 := fun h1 => not_isPrimePow_one (h1 ▸ h)
    have h2 : (2 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast (Nat.minFac_prime hn1).two_le
    have h3 : log 2 ≤ log (n.minFac : ℝ) := log_le_log (by norm_num) h2
    nlinarith
  · simp

theorem arithInputs_of (h2 : L2) (h2W : L2W) (hSch : SchoenfeldPsi) : ArithInputs := by
  intro hRH V hV
  have hV0 : 0 < V := lt_of_lt_of_le (log_pos (by norm_num)) hV
  have h73 : (73.2 : ℝ) ≤ exp V := by
    rw [← log_le_iff_le_exp (by norm_num)]; exact hV
  refine ⟨h2W hRH V hV, ?_, ?_⟩
  · have := (abs_le.1 (hSch hRH (exp V) h73)).2
    rw [log_exp, ← exp_half] at this
    have e : exp (V / 2) * V ^ 2 / (8 * π) = exp (V / 2) * V ^ 2 / (8 * π) := rfl
    linarith
  · have hl2 : 0 < log 2 := log_pos (by norm_num)
    have hS := h2 hRH (exp V) (by linarith)
    rw [log_exp] at hS
    calc ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, Λ n / (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, Λ n ^ 2 / (n : ℝ) / log 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn0 : (0 : ℝ) < n := by
            have := (Finset.mem_Icc.1 hn).1
            exact_mod_cast (by omega : 0 < n)
          rw [div_right_comm]
          exact div_le_div_of_nonneg_right vonMangoldt_le_sq_div hn0.le
      _ = (∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, Λ n ^ 2 / (n : ℝ)) / log 2 := by
          rw [Finset.sum_div]
      _ ≤ (∑ n ∈ Finset.Icc 1 ⌊exp V⌋₊, Λ n ^ 2 / (n : ℝ)) / log 2 := by
          apply div_le_div_of_nonneg_right _ hl2.le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro n hn
          have := Finset.mem_Icc.1 hn
          exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
      _ ≤ (V ^ 2 / 2 + 0.04) / log 2 := div_le_div_of_nonneg_right hS hl2.le

end GoldbachRH.Prop13

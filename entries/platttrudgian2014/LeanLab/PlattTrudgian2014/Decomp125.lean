module

public import Mathlib
public import LeanLab.PlattTrudgian2014.PRSavings
public import LeanLab.PlattTrudgian2014.Polynomial125
public import LeanLab.PlattTrudgian2014.Pressure125

/-!
AI wrote this Lean code. Binary Goldbach is open.
P0026 is Pintz and Ruzsa 2003, cited by Platt and Trudgian 2014.
This file decomposes Corollary 1 on page 185 through the existing PRHalfInput.
The analytic norm moment transfer is proved in HalfBridge421. The finite pressure data are certified.
-/

@[expose] public section


namespace LeanLab.PlattTrudgian2014

open MeasureTheory Filter
open scoped Topology

/-- LEAF. P0026 page 184, exponential Markov inequality before display 7.1.
A uniform norm moment estimate bounds the large values measure. -/
theorem large_values_of_norm_moment125 {t A b lam : ℝ} (ht : 0 < t)
    (hm : ∀ L : ℕ, (∫ x : ℝ in 0..1, Real.exp (t * ‖G L x‖)) ≤
      A * Real.exp (b * L)) (N : ℕ) :
    (volume (bigSet N lam)).toReal ≤
      A * Real.exp (-(t * lam - b) * Lof N) := by
  let L := Lof N
  have hf : Continuous (fun x : ℝ => Real.exp (t * ‖G L x‖)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_G L).norm)
  have hmkv := mul_meas_ge_le_integral_of_nonneg
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (f := fun x : ℝ => Real.exp (t * ‖G L x‖))
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
    hf.integrableOn_Icc (Real.exp (t * (lam * L)))
  have hset : {x : ℝ | Real.exp (t * (lam * L)) ≤ Real.exp (t * ‖G L x‖)} =
      {x : ℝ | lam * L ≤ ‖G L x‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ ht]
  rw [hset, Measure.real, Measure.restrict_apply' measurableSet_Icc] at hmkv
  have hsub : bigSet N lam ⊆ {x : ℝ | lam * L ≤ ‖G L x‖} ∩ Set.Icc 0 1 :=
    fun x hx => ⟨hx.2.le, hx.1⟩
  have hfin : volume ({x : ℝ | lam * L ≤ ‖G L x‖} ∩ Set.Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc])
      (measure_mono Set.inter_subset_right)
  have hmono := ENNReal.toReal_mono hfin (measure_mono hsub)
  have hprod := mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg (t * (lam * L)))
  have hbound : Real.exp (t * (lam * L)) * (volume (bigSet N lam)).toReal ≤
      A * Real.exp (b * L) := by
    apply hprod.trans
    apply le_trans _ (hm L)
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc] using hmkv
  calc
    _ ≤ A * Real.exp (b * L) / Real.exp (t * (lam * L)) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hbound)
    _ = A * Real.exp (-(t * lam - b) * Lof N) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [L]
      ring

/-- LEAF. P0026 pages 184 to 185, strict saving in display 7.1 absorbs L to power 100.
The generic version retains any natural logarithmic saving and the floor in Lof. -/
theorem powerLogBound_of_exp_decay125 {c lam C b : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hgap : c * Real.log 2 < b)
    (hvol : ∀ N : ℕ, 2 ≤ N → (volume (bigSet N lam)).toReal ≤
      C * Real.exp (-b * Lof N)) (k : ℕ) : PowerLogBound c lam k := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := b - c * Real.log 2
  have hδ : 0 < δ := sub_pos.mpr hgap
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-δ * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) δ hδ).comp
        tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (Lof_tendsto_atTop.eventually_ge_atTop M)
  refine ⟨C * Real.exp (c * Real.log 2), mul_nonneg hC (Real.exp_nonneg _), N0, ?_⟩
  intro N hN hN2
  have hL := hM (Lof N) (hN0 N hN)
  have hLp : (0 : ℝ) < Lof N := by exact_mod_cast (one_le_Lof hN2)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfloor : Real.log (N : ℝ) < ((Lof N : ℝ) + 1) * Real.log 2 :=
    (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (Real.log (N : ℝ) / Real.log 2))
  have he : Real.exp (-(c * Real.log 2) * Lof N) ≤
      Real.exp (c * Real.log 2) * (N : ℝ) ^ (-c) := by
    rw [Real.rpow_def_of_pos hNp, ← Real.exp_add, Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left hfloor.le hc
    nlinarith
  have hfactor : (Lof N : ℝ) ^ k * Real.exp (-b * Lof N) ≤
      Real.exp (-(c * Real.log 2) * Lof N) := by
    have heq : -b * (Lof N : ℝ) =
        -δ * Lof N + -(c * Real.log 2) * Lof N := by dsimp [δ]; ring
    rw [heq, Real.exp_add, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hL (Real.exp_nonneg _)).trans_eq (one_mul _)
  rw [le_div_iff₀ (pow_pos hLp k)]
  calc
    _ ≤ (C * Real.exp (-b * Lof N)) * (Lof N : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (hvol N hN2) (pow_nonneg hLp.le k)
    _ = C * ((Lof N : ℝ) ^ k * Real.exp (-b * Lof N)) := by ring
    _ ≤ C * Real.exp (-(c * Real.log 2) * Lof N) :=
      mul_le_mul_of_nonneg_left hfactor hC
    _ ≤ C * (Real.exp (c * Real.log 2) * (N : ℝ) ^ (-c)) :=
      mul_le_mul_of_nonneg_left he hC
    _ = _ := by ring

set_option format.width 200


end LeanLab.PlattTrudgian2014

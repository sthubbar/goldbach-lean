module

public import Mathlib
public import LeanLab.HelfgottMajor.LogResidue669
public import LeanLab.LanguascoPerelli1996.Theorem2Data597
public import LeanLab.Linnik.ExplicitFormula.Heights
public import LeanLab.PNTPort.ExplicitPsi1.CharContour1122
public import LeanLab.PNTPort.ExplicitPsi1.CharDiscExpansion1122
public import LeanLab.PNTPort.ExplicitPsi1.CharPerronHalf1122
public import LeanLab.Perelli1996.CharacterDerivative784
public import LeanLab.Perelli1996.CharacterMoment632
public import LeanLab.Perelli1996.CharacterSubdivision
public import LeanLab.Perelli1996.CharacterWindow784
public import LeanLab.Perelli1996.Decomp582a
public import LeanLab.PerelliPintz1992.InducedZeros

@[expose] public section

namespace LeanLab.LanguascoPerelli1996.Decomp597a
open Real Filter Topology ArithmeticFunction MeasureTheory Finset Complex Classical

set_option maxHeartbeats 1000000

private theorem zero_window_count_line_k7q2 :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (t : ℝ) (Z : Finset ℂ),
      (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ ρ.re = 1 / 2 ∧ |ρ.im - t| ≤ 1) →
      (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        A * Real.log ((q : ℝ) * (|t| + 2)) := by
  classical
  let Zc : ℝ := LeanLab.PNTPort.DirichletZF.Z
  have hZc1 : 1 ≤ Zc := LeanLab.PNTPort.DirichletZF.one_le_Z
  have hlog76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  refine ⟨868 * Zc / Real.log (7 / 6), by positivity, ?_⟩
  intro q _ χ t Z hZ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ht2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  let A0 : ℝ := (q : ℝ) * (|t| + 2)
  have hA0ge2 : (2 : ℝ) ≤ A0 := by
    have := mul_le_mul hq1 ht2 (by norm_num) (by positivity)
    simpa only [one_mul, A0] using this
  have hA0pos : 0 < A0 := by linarith
  have hlogA0pos : 0 < Real.log A0 := Real.log_pos (by linarith)
  have hlogA0_half : (1 / 2 : ℝ) < Real.log A0 := by
    have h2 : Real.log 2 ≤ Real.log A0 := Real.log_le_log (by norm_num) hA0ge2
    have hl2 := Real.log_two_gt_d9
    linarith
  have hlogA0_nonneg : 0 ≤ Real.log A0 := by linarith
  have hbound_half : ∀ c : ℝ, |c - t| ≤ 1 / 2 →
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - c| ≤ 1 / 2),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        (434 * Zc / Real.log (7 / 6)) * Real.log A0 := by
    intro c hc
    let W := Z.filter (fun ρ => |ρ.im - c| ≤ 1 / 2)
    have hW : ∀ ρ ∈ W, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧
        |ρ.im - c| ≤ 1 / 2 := by
      intro ρ hρ
      obtain ⟨hρZ, hρc⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, hre, him⟩ := hZ ρ hρZ
      rw [hre]
      exact ⟨hz, le_refl _, by norm_num, hρc⟩
    have hbase := LeanLab.Perelli1996.Decomp582a.zero_order_window_bound q χ c W hW
    have hc_abs : |c| ≤ |t| + 1 / 2 := by
      have h1 : |c| ≤ |t| + |c - t| := by
        have := abs_add_le t (c - t)
        simpa only [add_sub_cancel] using this
      linarith
    have hc4 : |c| + 4 ≤ 3 * (|t| + 2) := by
      have : |t| + 1 / 2 + 4 ≤ 3 * (|t| + 2) := by nlinarith [abs_nonneg t]
      linarith
    have hpowle : (|c| + 4) ^ 2 ≤ 9 * (|t| + 2) ^ 2 := by
      have hpc := pow_le_pow_left₀ (by positivity : 0 ≤ |c| + 4) hc4 2
      nlinarith [sq_nonneg (|t| + 2)]
    have hqle : (q : ℝ) * (|c| + 4) ^ 2 ≤ 9 * A0 ^ 2 := by
      have h1 : (q : ℝ) * (|c| + 4) ^ 2 ≤ (q : ℝ) * (9 * (|t| + 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hpowle (by positivity)
      have h2 : (q : ℝ) * (9 * (|t| + 2) ^ 2) ≤ 9 * ((q : ℝ) * (|t| + 2)) ^ 2 := by
        have : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith [hq1]
        nlinarith [mul_nonneg (by positivity : 0 ≤ 9 * (|t| + 2) ^ 2)
          (sub_nonneg.mpr this)]
      dsimp only [A0]
      linarith
    have harg_le : 24 * Zc * (q : ℝ) * (|c| + 4) ^ 2 ≤ 216 * Zc * A0 ^ 2 := by
      have h1 : 24 * Zc * (q : ℝ) * (|c| + 4) ^ 2 = 24 * Zc * ((q : ℝ) * (|c| + 4) ^ 2) := by ring
      have h2 : 24 * Zc * (9 * A0 ^ 2) = 216 * Zc * A0 ^ 2 := by ring
      rw [h1, ← h2]
      exact mul_le_mul_of_nonneg_left hqle (by positivity)
    have hlog_le : Real.log (24 * Zc * (q : ℝ) * (|c| + 4) ^ 2) ≤
        434 * Zc * Real.log A0 := by
      have hpos1 : 0 < 24 * Zc * (q : ℝ) * (|c| + 4) ^ 2 := by positivity
      have hl := Real.log_le_log hpos1 harg_le
      have hlogsplit : Real.log (216 * Zc * A0 ^ 2) =
          Real.log (216 * Zc) + 2 * Real.log A0 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        norm_num
      have hlogZ : Real.log (216 * Zc) ≤ 216 * Zc := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 216 * Zc by positivity)
        have : 0 ≤ 216 * Zc := by positivity
        linarith
      have hZhalf : Real.log (216 * Zc) ≤ 432 * Zc * Real.log A0 := by
        have hZle : Zc ≤ 432 * Zc * Real.log A0 := by
          have h1 : 1 ≤ 432 * Real.log A0 := by nlinarith [hlogA0_half]
          nlinarith [hZc1]
        nlinarith
      have h2part : 2 * Real.log A0 ≤ 2 * Zc * Real.log A0 := by
        have : 1 ≤ Zc := hZc1
        nlinarith [hlogA0_nonneg]
      have hsum_le : Real.log (216 * Zc) + 2 * Real.log A0 ≤
          434 * Zc * Real.log A0 := by
        have hZterm : Real.log (216 * Zc) ≤ 432 * Zc * Real.log A0 := hZhalf
        have h2p : 2 * Real.log A0 ≤ 2 * Zc * Real.log A0 := h2part
        linarith
      calc
        Real.log (24 * Zc * (q : ℝ) * (|c| + 4) ^ 2) ≤
            Real.log (216 * Zc * A0 ^ 2) := hl
        _ = Real.log (216 * Zc) + 2 * Real.log A0 := hlogsplit
        _ ≤ 434 * Zc * Real.log A0 := hsum_le
    have hbase' : (∑ ρ ∈ W, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        Real.log (24 * Zc * (q : ℝ) * (|c| + 4) ^ 2) / Real.log (7 / 6) := by
      simpa only [Zc] using hbase
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog76.le
    have heq : (434 * Zc * Real.log A0) / Real.log (7 / 6) =
        (434 * Zc / Real.log (7 / 6)) * Real.log A0 := by ring
    exact hbase'.trans (hdiv.trans (le_of_eq heq))
  have hsplit : (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) =
      (∑ ρ ∈ Z.filter (fun ρ => t ≤ ρ.im),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) +
      ∑ ρ ∈ Z.filter (fun ρ => ¬ t ≤ ρ.im),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not Z (fun ρ => t ≤ ρ.im) _).symm
  have hpos_sub : Z.filter (fun ρ => t ≤ ρ.im) ⊆
      Z.filter (fun ρ => |ρ.im - (t + 1 / 2)| ≤ 1 / 2) := by
    intro ρ hρ
    obtain ⟨hρZ, hρge⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr ⟨hρZ, ?_⟩
    have him := (hZ ρ hρZ).2.2
    rw [abs_le] at him ⊢
    constructor <;> linarith [him.1, him.2, hρge]
  have hneg_sub : Z.filter (fun ρ => ¬ t ≤ ρ.im) ⊆
      Z.filter (fun ρ => |ρ.im - (t - 1 / 2)| ≤ 1 / 2) := by
    intro ρ hρ
    obtain ⟨hρZ, hρlt⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr ⟨hρZ, ?_⟩
    have him := (hZ ρ hρZ).2.2
    rw [abs_le] at him ⊢
    have hlt : ρ.im < t := lt_of_not_ge hρlt
    constructor <;> linarith [him.1, him.2, hlt]
  have hsum_pos : (∑ ρ ∈ Z.filter (fun ρ => t ≤ ρ.im),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
      ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - (t + 1 / 2)| ≤ 1 / 2),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hpos_sub (fun ρ _ _ => Nat.cast_nonneg _)
  have hsum_neg : (∑ ρ ∈ Z.filter (fun ρ => ¬ t ≤ ρ.im),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
      ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - (t - 1 / 2)| ≤ 1 / 2),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hneg_sub (fun ρ _ _ => Nat.cast_nonneg _)
  have hbp := hbound_half (t + 1 / 2) (by rw [show t + 1 / 2 - t = 1 / 2 by ring, abs_of_nonneg (by norm_num)])
  have hbn := hbound_half (t - 1 / 2) (by rw [show t - 1 / 2 - t = -(1 / 2) by ring, abs_neg, abs_of_nonneg (by norm_num)])
  have htotal : (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
      2 * ((434 * Zc / Real.log (7 / 6)) * Real.log A0) := by
    rw [hsplit]
    have h1 := le_trans hsum_pos hbp
    have h2 := le_trans hsum_neg hbn
    linarith
  calc
    (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
        ≤ 2 * ((434 * Zc / Real.log (7 / 6)) * Real.log A0) := htotal
    _ = (868 * Zc / Real.log (7 / 6)) * Real.log A0 := by ring
    _ = (868 * Zc / Real.log (7 / 6)) * Real.log ((q : ℝ) * (|t| + 2)) := rfl


private theorem zero_weight_sum_k7q2 (hGRH : GRH) :
    ∃ CW : ℝ, 0 < CW ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Z : Finset ℂ) (T θ : ℝ), 2 ≤ T → 0 < θ → θ ≤ 1 →
      (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2) ≤
        CW * θ * (1 + Real.log (T + 2)) * Real.log (q * (T + 4)) := by
  classical
  obtain ⟨A, hA0, hcount⟩ := zero_window_count_line_k7q2
  refine ⟨12 * A + 12, by positivity, ?_⟩
  intro q _ χ Z T θ hT hθ0 hθ1 hZ
  let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
  let B := A * Real.log ((q : ℝ) * (T + 4))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hlogarg : (1 : ℝ) ≤ (q : ℝ) * (T + 4) := by nlinarith
  have hB0 : 0 ≤ B := mul_nonneg hA0 (Real.log_nonneg hlogarg)
  have hm0 : ∀ ρ ∈ Z, 0 ≤ m ρ := fun ρ _ => Nat.cast_nonneg _
  have hunit : ∀ τ : ℝ,
      ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), m ρ ≤ B := by
    intro τ
    let S := Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2)
    change ∑ ρ ∈ S, m ρ ≤ B
    by_cases hS : S.Nonempty
    · obtain ⟨ρ₁, hρ₁⟩ := hS
      have hτ : |τ| ≤ T + 1 / 2 := by
        have hρ₁S := Finset.mem_filter.mp hρ₁
        have h1 : |ρ₁.im - τ| ≤ 1 / 2 := hρ₁S.2
        have h2 : |ρ₁.im| ≤ T := (hZ ρ₁ hρ₁S.1).2.2.2
        have htri := abs_add_le (τ - ρ₁.im) ρ₁.im
        rw [sub_add_cancel, abs_sub_comm τ ρ₁.im] at htri
        linarith
      have hkc := hcount q χ τ S (by
        intro ρ hρ
        obtain ⟨hρZ, hρτ⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hz, h0, h1, him⟩ := hZ ρ hρZ
        refine ⟨hz, hGRH q χ ρ hz h0 h1, ?_⟩
        rw [abs_le] at hρτ ⊢
        constructor <;> linarith [hρτ.1, hρτ.2])
      have hle : Real.log ((q : ℝ) * (|τ| + 2)) ≤ Real.log ((q : ℝ) * (T + 4)) := by
        apply Real.log_le_log
        · positivity
        · have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (Nat.zero_le q)
          have h4 : |τ| + 2 ≤ T + 4 := by linarith
          nlinarith
      exact hkc.trans (mul_le_mul_of_nonneg_left hle hA0)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp only [Finset.sum_empty]
      exact hB0
  have hheight : ∀ ρ ∈ Z, |ρ.im - (0 : ℝ)| ≤ ((⌈T⌉₊ : ℕ) : ℝ) := by
    intro ρ hρ
    rw [sub_zero]
    exact (hZ ρ hρ).2.2.2.trans (Nat.le_ceil T)
  have hrow := LeanLab.PerelliPintz1992.Section6.zero_kernel_row_bound
    Z m (fun ρ : ℂ => ρ.im) 0 B ⌈T⌉₊ hm0 hB0 hheight hunit
  have hpt : ∀ ρ ∈ Z,
      m ρ * (min θ (3 / ‖ρ‖)) ^ 2 ≤ (3 * θ) * (m ρ / max 1 |ρ.im|) := by
    intro ρ hρ
    have hγnn : 0 ≤ |ρ.im| := abs_nonneg _
    have hmn : 0 ≤ m ρ := hm0 ρ hρ
    by_cases hγ : 1 ≤ |ρ.im|
    · rw [max_eq_right hγ]
      have hnorm_ge : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      have hnorm_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith) hnorm_ge
      have hmin_le_θ : min θ (3 / ‖ρ‖) ≤ θ := min_le_left _ _
      have hmin_nonneg : 0 ≤ min θ (3 / ‖ρ‖) := le_min hθ0.le (by positivity)
      by_cases hcase : θ ≤ 3 / ‖ρ‖
      · have hmin_eq : min θ (3 / ‖ρ‖) = θ := min_eq_left hcase
        rw [hmin_eq]
        have hθle : θ ≤ 3 / |ρ.im| := hcase.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith : 0 < |ρ.im|) hnorm_ge)
        have hsquare : θ ^ 2 ≤ (3 / |ρ.im|) * θ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hθle hθ0.le
        have hrew : (3 * θ) * (m ρ / |ρ.im|) = m ρ * ((3 / |ρ.im|) * θ) := by
          field_simp
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hsquare hmn
      · push_neg at hcase
        have hmin_eq : min θ (3 / ‖ρ‖) = 3 / ‖ρ‖ := min_eq_right hcase.le
        rw [hmin_eq]
        have hθlt := hcase
        have hsquare : (3 / ‖ρ‖) ^ 2 ≤ (3 / |ρ.im|) * θ := by
          rw [div_pow]
          have h1 : (3 : ℝ) ^ 2 = 9 := by norm_num
          rw [h1]
          have hstep : (9 : ℝ) / ‖ρ‖ ^ 2 ≤ (3 / |ρ.im|) * (3 / ‖ρ‖) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            have hnorm2 : ‖ρ‖ ^ 2 * 3 = 3 * ‖ρ‖ ^ 2 := by ring
            nlinarith [hnorm_ge, hnorm_pos, hγ]
          have hstep2 : (3 / |ρ.im|) * (3 / ‖ρ‖) ≤ (3 / |ρ.im|) * θ :=
            mul_le_mul_of_nonneg_left hcase.le (by positivity)
          exact hstep.trans hstep2
        have hrew : (3 * θ) * (m ρ / |ρ.im|) = m ρ * ((3 / |ρ.im|) * θ) := by
          field_simp
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hsquare hmn
    · push_neg at hγ
      rw [max_eq_left hγ.le]
      have hmin_le_θ : min θ (3 / ‖ρ‖) ≤ θ := min_le_left _ _
      have hmin_nn : 0 ≤ min θ (3 / ‖ρ‖) := le_min hθ0.le (by positivity)
      have hsq : (min θ (3 / ‖ρ‖)) ^ 2 ≤ θ ^ 2 := by
        exact pow_le_pow_left₀ hmin_nn hmin_le_θ 2
      have hθ2 : θ ^ 2 ≤ 3 * θ := by nlinarith [hθ0, hθ1]
      have hrew : (3 * θ) * (m ρ / 1) = m ρ * (3 * θ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hsq.trans hθ2) hmn
  have hsum1 : (∑ ρ ∈ Z, m ρ * (min θ (3 / ‖ρ‖)) ^ 2) ≤
      (3 * θ) * ∑ ρ ∈ Z, m ρ / max 1 |ρ.im| := by
    calc
      _ ≤ ∑ ρ ∈ Z, (3 * θ) * (m ρ / max 1 |ρ.im|) := Finset.sum_le_sum hpt
      _ = (3 * θ) * ∑ ρ ∈ Z, m ρ / max 1 |ρ.im| := by rw [Finset.mul_sum]
  have hrow' : (∑ ρ ∈ Z, m ρ / max 1 |ρ.im|) ≤
      4 * B * (1 + Real.log (((⌈T⌉₊ : ℕ) : ℝ) + 1)) := by
    simpa only [sub_zero] using hrow
  have hlogK : 1 + Real.log (((⌈T⌉₊ : ℕ) : ℝ) + 1) ≤ 1 + Real.log (T + 2) := by
    have hKle : ((⌈T⌉₊ : ℕ) : ℝ) + 1 ≤ T + 2 := by
      have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ T)
      push_cast at hlt ⊢
      linarith
    have hKpos : 0 < ((⌈T⌉₊ : ℕ) : ℝ) + 1 := by positivity
    have hTpos : 0 < T + 2 := by linarith
    have := Real.log_le_log hKpos hKle
    linarith
  calc
    _ ≤ (3 * θ) * (4 * B * (1 + Real.log (((⌈T⌉₊ : ℕ) : ℝ) + 1))) :=
      hsum1.trans (mul_le_mul_of_nonneg_left hrow' (by positivity))
    _ ≤ (3 * θ) * (4 * B * (1 + Real.log (T + 2))) := by
      gcongr
    _ = (12 * A) * θ * (1 + Real.log (T + 2)) * Real.log ((q : ℝ) * (T + 4)) := by
      dsimp only [B]
      ring
    _ ≤ (12 * A + 12) * θ * (1 + Real.log (T + 2)) * Real.log ((q : ℝ) * (T + 4)) := by
      have hθl : 0 < θ := hθ0
      have hlogl : 0 ≤ Real.log ((q : ℝ) * (T + 4)) := Real.log_nonneg hlogarg
      have h1l : 0 ≤ 1 + Real.log (T + 2) := by
        have hT2 : 1 ≤ T + 2 := by linarith
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 2)
        linarith
      have hprod0 : 0 ≤ θ * (1 + Real.log (T + 2)) * Real.log ((q : ℝ) * (T + 4)) :=
        mul_nonneg (mul_nonneg hθl.le h1l) hlogl
      have hcoef : 12 * A ≤ 12 * A + 12 := by linarith
      -- multiply inequality by positive factor
      have := mul_le_mul_of_nonneg_right hcoef hprod0
      linarith [show (12 * A) * (θ * (1 + Real.log (T + 2)) * Real.log ((q : ℝ) * (T + 4))) =
          (12 * A) * θ * (1 + Real.log (T + 2)) * Real.log ((q : ℝ) * (T + 4)) by ring,
        show (12 * A + 12) * (θ * (1 + Real.log (T + 2)) * Real.log ((q : ℝ) * (T + 4))) =
          (12 * A + 12) * θ * (1 + Real.log (T + 2)) * Real.log ((q : ℝ) * (T + 4)) by ring]


private theorem relative_zero_window_mean_k7q2 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (Z : Finset ℂ) {T N θ : ℝ} (_hT : 0 ≤ T) (hN : 0 < N) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (B : ℝ) (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, (∑ ρ ∈ Z.filter (fun ρ => |ρ.im-τ| ≤ 1/2),
      (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ B) :
    (1 / N) * (∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z,
      (analyticOrderNatAt χ.LFunction ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
      40 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 2) := by
  classical
  let m := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  let u := fun ρ : ℂ => ((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)
  let a := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℂ) * u ρ
  let w := fun ρ : ℂ => min θ (3 / ‖ρ‖) * N ^ (ρ.re - 1)
  let K := ⌈2 * T⌉₊
  have hm (ρ : ℂ) : 0 ≤ m ρ := Nat.cast_nonneg _
  have hw (ρ : ℂ) : 0 ≤ w ρ := by dsimp [w]; exact mul_nonneg (le_min hθ (by positivity)) (by positivity)
  have hu (ρ : ℂ) (ha : ρ ∈ Z) : ‖u ρ‖ ≤ min θ (3 / ‖ρ‖) := by
    have hb := (hZ ρ ha).1
    exact LeanLab.PerelliPintz1992.Section6.zero_increment_min_bound hθ hθ' (hZ ρ ha).2.1.le
      (by intro he; rw [he, Complex.zero_re] at hb; linarith)
  have hB := (Finset.sum_nonneg (fun ρ _ => hm ρ)).trans (hunit 0)
  have hrow (ρ : ℂ) (ha : ρ ∈ Z) : (∑ z ∈ Z, m z / max 1 |ρ.im - z.im|) ≤
      4 * B * (1 + Real.log (K + 1 : ℝ)) := by
    simp_rw [abs_sub_comm ρ.im]
    apply LeanLab.PerelliPintz1992.Section6.zero_kernel_row_bound Z m (fun z => z.im) ρ.im B K (fun z _ => hm z) hB _ hunit
    intro z hz
    exact (abs_sub _ _).trans ((add_le_add (hZ z hz).2.2 (hZ ρ ha).2.2).trans
      (by rw [← two_mul]; exact Nat.le_ceil _))
  have hpair := LeanLab.PerelliPintz1992.Section6.weighted_zero_pair_schur Z m w (fun z => z.im) _ (fun z _ => hm z) hrow
  have hp := LeanLab.PerelliPintz1992.Section6.finite_zero_mean_square_bound Z a hN (by
    intro ρ ha
    obtain ⟨hl, hu', _⟩ := hZ ρ ha
    exact ⟨by linarith, hu'.le⟩)
  have hterm (ρ : ℂ) (ha : ρ ∈ Z) : ‖a ρ‖ * N ^ (ρ.re - 1) ≤ m ρ * w ρ := by
    dsimp only [a, w, m]
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu _ ha) (hm _)) (by positivity)
  have hpair' : (∑ ρ ∈ Z, ∑ z ∈ Z, ‖a ρ‖ * ‖a z‖ * N ^ (ρ.re + z.re - 2) /
      max 1 |ρ.im - z.im|) ≤ 4 * B * (1 + Real.log (K + 1 : ℝ)) * ∑ ρ ∈ Z, m ρ * w ρ ^ 2 := by
    refine le_trans (Finset.sum_le_sum (fun ρ hρ => Finset.sum_le_sum (fun z hz => ?_))) hpair
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := mul_le_mul (hterm ρ hρ) (hterm z hz) (by positivity) (mul_nonneg (hm _) (hw _))
    rw [show ρ.re + z.re - 2 = (ρ.re - 1) + (z.re - 1) by ring, Real.rpow_add hN]
    linarith only [h]
  have hid (x : ℝ) (hx : 0 < x) (ρ : ℂ) :
      (analyticOrderNatAt χ.LFunction ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ) =
        a ρ * (x : ℂ) ^ (ρ - 1) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by linarith) hx.le,
      Complex.cpow_sub _ _ (by exact_mod_cast hx.ne'), Complex.cpow_one]
    dsimp [a, u]
    ring
  have hint : (∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) =
      ∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z, a ρ * (x : ℂ) ^ (ρ - 1)‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp_rw [hid x (by linarith [hx.1])]
  have hw2 (ρ : ℂ) : m ρ * w ρ ^ 2 =
      m ρ * min θ (3 / ‖ρ‖) ^ 2 * N ^ (2 * ρ.re - 2) := by
    dsimp only [w]
    rw [mul_pow, ← Real.rpow_mul_natCast hN.le, show (ρ.re - 1) * (2 : ℕ) = 2 * ρ.re - 2 by push_cast; ring]
    ring
  rw [hint]
  refine hp.trans ((mul_le_mul_of_nonneg_left hpair' (by norm_num : (0 : ℝ) ≤ 10)).trans_eq ?_)
  simp_rw [hw2]
  dsimp only [K, m]
  ring



private theorem relative_window_le_zero_sum_k7q2 (hGRH : GRH) :
    ∃ H : ℝ, 0 < H ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) (T θ : ℝ),
      2 ≤ T → (q : ℝ) * T ≤ N ^ 2 → 0 ≤ θ → θ ≤ 1 →
      (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
        H * Real.log N ^ 2 * ∑ ρ ∈ Z,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (min θ (3 / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1) := by
  classical
  obtain ⟨A, hA0, hcount⟩ := zero_window_count_line_k7q2
  let D := (A + 1) * (2 + Real.log 3)
  let E := 3 + Real.log 3
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; linarith
  refine ⟨40 * D * E, by positivity, ?_⟩
  intro N hNexp q _ χ Z T θ hT hp hθ hθ' hZ
  have hN0 : 0 < N := (Real.exp_pos 1).trans_le hNexp
  let L := Real.log N
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hNexp
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hTN : T ≤ N ^ 2 := (le_mul_of_one_le_left hT0.le hq1).trans hp
  have hN2 : (2 : ℝ) ≤ N := by
    have := Real.exp_one_gt_two
    linarith
  have hunit (τ : ℝ) :
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤ D * L := by
    let S := Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2)
    change ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤ D * L
    rcases S.eq_empty_or_nonempty with hs | ⟨z, hz⟩
    · rw [hs, Finset.sum_empty]
      positivity
    obtain ⟨hzmem, hzτ⟩ := Finset.mem_filter.mp hz
    have ht : |τ| ≤ T + 1 / 2 := by
      have htri := abs_add_le (τ - z.im) z.im
      rw [sub_add_cancel, abs_sub_comm τ z.im] at htri
      linarith [(hZ z hzmem).2.2.2]
    have hkc := hcount q χ τ S (by
      intro ρ hρ
      obtain ⟨hρZ, hρ_τ⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hzero, hb, hb', him⟩ := hZ ρ hρZ
      refine ⟨hzero, hGRH q χ ρ hzero hb hb', ?_⟩
      rw [abs_le] at hρ_τ
      rw [abs_le]
      constructor <;> linarith [hρ_τ.1, hρ_τ.2])
    change ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      A * Real.log ((q : ℝ) * (|τ| + 2)) at hkc
    have harg : (q : ℝ) * (|τ| + 2) ≤ 3 * N ^ 2 := by
      calc
        _ ≤ (q : ℝ) * (3 * T) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        _ = 3 * ((q : ℝ) * T) := by ring
        _ ≤ 3 * N ^ 2 := by
          have := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 3)
          linarith
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 2 hN0.ne'), Real.log_pow] at hlog
    have hscale := le_mul_of_one_le_right hl3 hL1
    have hlog' : Real.log ((q : ℝ) * (|τ| + 2)) ≤ (2 + Real.log 3) * L := by
      dsimp only [L] at *; push_cast at hlog; linarith
    exact hkc.trans ((mul_le_mul_of_nonneg_left hlog' hA0).trans (by
      dsimp only [D]
      nlinarith only [mul_nonneg (show 0 ≤ 2 + Real.log 3 by linarith) hL.le]))
  have hsecond : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ E * L := by
    have hh : (⌈2 * T⌉₊ + 1 : ℝ) ≤ 3 * N ^ 2 := by
      have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * T)
      have hN2sq : 4 ≤ N ^ 2 := by nlinarith
      linarith
    have hl := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (x := 3) (by norm_num) (pow_ne_zero 2 hN0.ne'), Real.log_pow] at hl
    have hscale := le_mul_of_one_le_right hl3 hL1
    dsimp [E, L] at *
    linarith
  let Iχ := ∫ x : ℝ in N / 2..3 * N,
    ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
      ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2
  have hr := relative_zero_window_mean_k7q2 q χ Z hT0.le hN0 hθ hθ' (D * L)
    (fun ρ hρ => ⟨(hZ ρ hρ).2.1, (hZ ρ hρ).2.2.1, (hZ ρ hρ).2.2.2⟩) hunit
  change (1 / N) * Iχ ≤ _ at hr
  have hfac := mul_le_mul_of_nonneg_left hsecond (show 0 ≤ 40 * (D * L) by positivity)
  have hstep := hr.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
  rw [one_div, ← div_eq_inv_mul] at hstep
  have hh := (div_le_iff₀ hN0).mp hstep
  refine hh.trans ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ _
  have hpow : N ^ (2 * ρ.re - 2) * N = N ^ (2 * ρ.re - 1) := by
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  rw [← hpow]
  dsimp only [L]
  ring_nf
  exact le_rfl

private theorem relative_zero_energy_le_k7q2 (hGRH : GRH) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Z : Finset ℂ) (Trel N θ : ℝ),
      1 ≤ q → 2 ≤ Trel → (q : ℝ) ≤ N → Trel ≤ N → 8 ≤ N →
      0 < θ → θ ≤ 1 → (q : ℝ) * Trel ≤ N ^ 2 →
      (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Trel) →
      (∫ x in N / 2..3 * N, ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
        Cr * θ * (Real.log (N + 2)) ^ 4 := by
  classical
  obtain ⟨CW, hCW, hzw⟩ := zero_weight_sum_k7q2 hGRH
  obtain ⟨H, hH, hrel⟩ := relative_window_le_zero_sum_k7q2 hGRH
  refine ⟨16 * H * CW, by positivity, ?_⟩
  intro q _ χ Z Trel N θ hq1 hTrel hqN hTN hN8 hθ0 hθ1 hqT hZ
  have hN0 : (0 : ℝ) < N := by linarith
  have hNexp : Real.exp 1 ≤ N := by
    have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    linarith
  have hrel' := hrel N hNexp q χ Z Trel θ hTrel hqT hθ0.le hθ1 hZ
  have hpow_eq : (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1)) =
      (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hre : ρ.re = 1 / 2 := hGRH q χ ρ (hZ ρ hρ).1 (hZ ρ hρ).2.1 (hZ ρ hρ).2.2.1
    rw [hre]
    have hexp : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    rw [hexp, Real.rpow_zero, mul_one]
  have hmain : (∫ x in N / 2..3 * N, ‖∑ ρ ∈ Z,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
      H * Real.log N ^ 2 * (∑ ρ ∈ Z,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2) := by
    rw [← hpow_eq]
    exact hrel'
  calc
    _ ≤ H * Real.log N ^ 2 * (∑ ρ ∈ Z,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2) := hmain
    _ ≤ H * Real.log N ^ 2 * (CW * θ * (1 + Real.log (Trel + 2)) * Real.log ((q : ℝ) * (Trel + 4))) := by
      have hsum := hzw q χ Z Trel θ hTrel hθ0 hθ1 hZ
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 16 * H * CW * θ * (Real.log (N + 2)) ^ 4 := by
      have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
      have hlogNle : Real.log N ≤ Real.log (N + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog2 : 1 ≤ Real.log (N + 2) := by
        have h3 : Real.exp 1 ≤ N + 2 := by
          have := Real.exp_one_lt_three
          linarith
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
      have hlogNn : 0 ≤ Real.log (N + 2) := by linarith
      have hlogq_nn : 0 ≤ Real.log ((q : ℝ) * (Trel + 4)) := by
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hT4 : (1 : ℝ) ≤ Trel + 4 := by linarith only [hTrel]
        exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1R hT4)
      have hlogA : 1 + Real.log (Trel + 2) ≤ 2 * Real.log (N + 2) := by
        have hle : Trel + 2 ≤ N + 2 := by linarith
        have := Real.log_le_log (by positivity : (0 : ℝ) < Trel + 2) hle
        linarith
      have hlogB : Real.log ((q : ℝ) * (Trel + 4)) ≤ 3 * Real.log (N + 2) := by
        have hqle : (q : ℝ) ≤ N + 2 := by linarith
        have hT4 : Trel + 4 ≤ 2 * (N + 2) := by linarith
        have hprodle : (q : ℝ) * (Trel + 4) ≤ 2 * (N + 2) ^ 2 := by
          have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast Nat.zero_le q
          have hpos : (0 : ℝ) < 2 * (N + 2) := by linarith
          calc (q : ℝ) * (Trel + 4) ≤ (N + 2) * (2 * (N + 2)) := by gcongr
            _ = 2 * (N + 2) ^ 2 := by ring
        have hpos : (0 : ℝ) < (q : ℝ) * (Trel + 4) := by positivity
        have hl := Real.log_le_log hpos hprodle
        have hlogsplit : Real.log (2 * (N + 2) ^ 2) = Real.log 2 + 2 * Real.log (N + 2) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          norm_num
        have hlog2le : Real.log 2 ≤ Real.log (N + 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hprod : (1 + Real.log (Trel + 2)) * Real.log ((q : ℝ) * (Trel + 4)) ≤
          6 * (Real.log (N + 2)) ^ 2 := by
        have hA0 : 0 ≤ 1 + Real.log (Trel + 2) := by
          have : 0 ≤ Real.log (Trel + 2) := Real.log_nonneg (by linarith)
          linarith
        calc (1 + Real.log (Trel + 2)) * Real.log ((q : ℝ) * (Trel + 4))
            ≤ (2 * Real.log (N + 2)) * (3 * Real.log (N + 2)) :=
              mul_le_mul hlogA hlogB hlogq_nn (by positivity)
          _ = 6 * (Real.log (N + 2)) ^ 2 := by ring
      have hlogNsq : (Real.log N) ^ 2 ≤ (Real.log (N + 2)) ^ 2 := by
        exact pow_le_pow_left₀ hlogN0 hlogNle 2
      have hprod_nonneg : 0 ≤ (1 + Real.log (Trel + 2)) * Real.log ((q : ℝ) * (Trel + 4)) := by
        apply mul_nonneg
        · have : 0 ≤ Real.log (Trel + 2) := Real.log_nonneg (by linarith)
          linarith
        · exact hlogq_nn
      have hstep := mul_le_mul hlogNsq hprod hprod_nonneg (sq_nonneg (Real.log (N + 2)))
      have hstep2 := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ H * CW * θ)
      calc
        H * Real.log N ^ 2 * (CW * θ * (1 + Real.log (Trel + 2)) * Real.log ((q : ℝ) * (Trel + 4)))
            = H * CW * θ * ((Real.log N) ^ 2 * ((1 + Real.log (Trel + 2)) * Real.log ((q : ℝ) * (Trel + 4)))) := by ring
        _ ≤ H * CW * θ * ((Real.log (N + 2)) ^ 2 * (6 * (Real.log (N + 2)) ^ 2)) := hstep2
        _ = 6 * H * CW * θ * (Real.log (N + 2)) ^ 4 := by ring
        _ ≤ 16 * H * CW * θ * (Real.log (N + 2)) ^ 4 := by
          have hlog4 : 0 ≤ (Real.log (N + 2)) ^ 4 := by positivity
          have hfac : 0 ≤ H * CW * θ := by positivity
          nlinarith


private lemma continuous_zero_sum_comp_k7q2 (s : ℝ → ℝ) (hsc : Continuous s)
    (hspos : ∀ x, 0 < s x) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) :
    Continuous (fun x : ℝ => ∑ ρ ∈ Z,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((s x : ℝ) : ℂ) ^ ρ / ρ) := by
  apply continuous_finsetSum
  intro ρ _
  apply Continuous.div_const
  apply continuous_const.mul
  exact continuous_iff_continuousAt.mpr (fun x =>
    ((continuousAt_cpow_const (b := ρ) (Complex.ofReal_mem_slitPlane.mpr (hspos x))).comp
      (Complex.continuous_ofReal.continuousAt (x := s x))).comp hsc.continuousAt)

open MeasureTheory Set in
private theorem fixed_window_energy_le_average_k7q2 {ι : Type*} [Fintype ι] {a b h : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (F : ι → ℝ → ℂ)
    (hF : ∀ i, Measurable (F i)) (K : ι → ℝ) (hFK : ∀ i t, ‖F i t‖ ≤ K i) :
    h * (∫ t in a..b, ∑ i, ‖F i (t+h) - F i t‖ ^ 2) ≤
      4 * (b+h) * (∫ δ in h/(2*(b+h))..(3*h/a),
        ∫ t in a..(b+h), ∑ i, ‖F i (t+δ*t) - F i t‖ ^ 2) := by
  classical
  let E : ℝ → ℝ → ℝ := fun t u => ∑ i, ‖F i (t + u) - F i t‖ ^ 2
  let low : ℝ := h / (2 * (b+h))
  let high : ℝ := 3 * h / a
  let J : ℝ → ℝ := fun x => ∫ δ in low..high, E x (δ * x)
  have hb : 0 < b := ha.trans_le hab
  have hlow : 0 < low := by dsimp [low]; positivity
  have hlowhigh : low ≤ high := by
    dsimp [low, high]
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_le_mul_of_nonneg_left hab hh.le]
  have hb' : 0 < b+h := by linarith
  have bounded_interval_integrable {g : ℝ → ℝ} (hg : Measurable g)
      (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (l r : ℝ) : IntervalIntegrable g volume l r :=
    intervalIntegrable_iff.mpr (IntegrableOn.of_bound (measure_Ioc_lt_top (a := min l r) (b := max l r))
      hg.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
  have hEmeas : Measurable (Function.uncurry E) := by
    dsimp [Function.uncurry, E]
    exact Finset.measurable_fun_sum _ (fun i _ => by fun_prop)
  have hE0 : ∀ x u, 0 ≤ E x u :=
    fun x u => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let W := ∑ i : ι, (2 * K i) ^ 2
  have hEbound : ∀ x u, ‖E x u‖ ≤ W := by
    intro x u
    rw [Real.norm_of_nonneg (hE0 x u)]
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith [hFK i (x+u), hFK i x])
  have hEint {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (u v : ℝ) :
      IntervalIntegrable (fun x => E (f x) (g x)) volume u v :=
    bounded_interval_integrable (hEmeas.comp (hf.prodMk hg)) _ (fun _ => hEbound _ _) _ _
  have hJ0 : ∀ x, 0 ≤ J x :=
    fun x => intervalIntegral.integral_nonneg hlowhigh (fun δ _ => hE0 x (δ * x))
  have hJm2 : Measurable (fun v : ℝ × ℝ => E v.1 (v.2 * v.1)) :=
    by
      dsimp only [E]
      exact Finset.measurable_fun_sum _ (fun i _ => by fun_prop)
  have hJm : Measurable J := by
    simp only [J, intervalIntegral.integral_of_le hlowhigh]
    exact (hJm2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc low high))).measurable
  have hJbd : ∀ x, ‖J x‖ ≤ (high - low) * W := by
    intro x
    rw [Real.norm_of_nonneg (hJ0 x)]
    have hm := intervalIntegral.integral_mono_on hlowhigh
      (hEint (measurable_const (a := x)) (measurable_id.mul measurable_const) low high)
      (intervalIntegrable_const (c := W))
      (fun δ _ => (Real.le_norm_self _).trans (hEbound x (δ * x)))
    simpa only [J, intervalIntegral.integral_const, smul_eq_mul, Pi.mul_apply, id_eq] using hm
  have hJint : ∀ u v, IntervalIntegrable J volume u v :=
    bounded_interval_integrable hJm _ hJbd
  have hchange {x l r : ℝ} (hx : 0 < x) :
      (∫ u in l..r, E x u) = x * (∫ δ in (l / x)..(r / x), E x (δ * x)) := by
    have he (u : ℝ) : E x (u * x⁻¹ * x) = E x u := by rw [mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]
    have hc := intervalIntegral.integral_comp_mul_right
      (fun δ => E x (δ * x)) (a := l) (b := r) (inv_ne_zero hx.ne')
    simpa only [he, inv_inv, div_eq_mul_inv, smul_eq_mul] using hc
  have hlocal {x l r : ℝ} (hx : x ∈ Set.Icc a (b+h))
      (hl : h ≤ l) (hlr : l ≤ r) (hr : r ≤ 3 * h) :
      (∫ u in l..r, E x u) ≤ (b+h) * J x := by
    have hx0 : 0 < x := ha.trans_le hx.1
    have h1 : low ≤ l / x :=
      div_le_div₀ (hh.le.trans hl) hl hx0 (by linarith only [hx.2, hb'])
    have h2 : r / x ≤ high :=
      div_le_div₀ (by positivity) hr ha hx.1
    rw [hchange hx0]
    have hbnd := intervalIntegral.integral_mono_interval h1
      (div_le_div_of_nonneg_right hlr hx0.le) h2
      (Filter.Eventually.of_forall (fun δ => hE0 x (δ * x)))
      (hEint (measurable_const (a := x)) (measurable_id.mul measurable_const) low high)
    exact (mul_le_mul_of_nonneg_left hbnd hx0.le).trans
      (mul_le_mul_of_nonneg_right hx.2 (hJ0 x))
  have haverage (x : ℝ) (hx : x ∈ Set.Icc a b) :
      h * E x h ≤ 2 * (b+h) * (J x + J (x + h)) := by
    have hdiff (u : ℝ) :
        E x h ≤ 2 * (E x u + E (x + h) (u - h)) := by
      dsimp only [E]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [show x + h + (u - h) = x + u by ring]
      have hn := norm_sub_le (F i (x+u) - F i x) (F i (x+u) - F i (x+h))
      rw [show F i (x+u) - F i x - (F i (x+u) - F i (x+h)) = F i (x+h) - F i x by abel] at hn
      have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖F i (x+u) - F i x‖ - ‖F i (x+u) - F i (x+h)‖)]
    have hu1 := hEint (measurable_const (a := x)) measurable_id (2 * h) (3 * h)
    have hu2 := hEint (measurable_const (a := x + h))
      (measurable_id.sub (measurable_const (a := h))) (2 * h) (3 * h)
    have hi := intervalIntegral.integral_mono_on (show 2 * h ≤ 3 * h by linarith)
      (intervalIntegrable_const (c := E x h)) ((hu1.add hu2).const_mul 2)
      (fun u _ => hdiff u)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hu1 hu2] at hi
    have h1 := hlocal ⟨hx.1, by linarith [hx.2]⟩ (show h ≤ 2 * h by linarith) (show 2 * h ≤ 3 * h by linarith) le_rfl
    have h2 : (∫ u in 2 * h..3 * h, E (x + h) (u - h)) ≤ (b+h) * J (x + h) := by
      rw [intervalIntegral.integral_comp_sub_right]
      rw [show (2 * h - h) = h by ring, show (3 * h - h) = 2 * h by ring]
      exact hlocal ⟨by linarith [hx.1], by linarith [hx.2]⟩ le_rfl (by linarith) (by linarith)
    change (3 * h - 2 * h) * E x h ≤
      2 * ((∫ u in 2 * h..3 * h, E x u) + ∫ u in 2 * h..3 * h, E (x + h) (u - h)) at hi
    linarith
  have hJa : (∫ t in a..b, J t) ≤ ∫ t in a..(b+h), J t :=
    intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
      (Filter.Eventually.of_forall hJ0) (hJint a (b+h))
  have hJshift : (∫ t in a..b, J (t + h)) ≤ ∫ t in a..(b+h), J t := by
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) le_rfl (Filter.Eventually.of_forall hJ0) (hJint a (b+h))
  have hJshiftInt := bounded_interval_integrable
    (hJm.comp (measurable_id.add measurable_const)) _ (fun x => hJbd (x + h)) a b
  have hbound := intervalIntegral.integral_mono_on hab
    ((hEint measurable_id measurable_const a b).const_mul h)
    (((hJint a b).add hJshiftInt).const_mul (2 * (b+h)))
    haverage
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hJint a b) hJshiftInt] at hbound
  have hJswap : (∫ t in a..(b+h), J t) = ∫ δ in low..high, ∫ t in a..(b+h), E t (δ * t) := by
    simp only [J, intervalIntegral.integral_of_le (show a ≤ b+h by linarith), intervalIntegral.integral_of_le hlowhigh]
    exact integral_integral_swap (Integrable.of_bound hJm2.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun v => hEbound v.1 (v.2 * v.1)))
  change _ ≤ 4 * (b+h) * (∫ δ in low..high, ∫ t in a..(b+h), E t (δ * t))
  rw [← hJswap]
  change h * (∫ t in a..b, E t h) ≤
    2 * (b+h) * ((∫ t in a..b, J t) + ∫ t in a..b, J (t + h)) at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ 2 * (b+h) * ((∫ t in a..(b+h), J t) + ∫ t in a..(b+h), J t) :=
      mul_le_mul_of_nonneg_left (add_le_add hJa hJshift) (by positivity)
    _ = _ := by ring

private theorem zero_continuous_bound_k7q2 (hGRH : GRH) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Z : Finset ℂ) (Trel h N : ℝ),
      1 ≤ q → 2 ≤ Trel → (q : ℝ) ≤ N → Trel ≤ N → 8 ≤ N →
      1 ≤ h → 8 * h ≤ N → (q : ℝ) * Trel ≤ N ^ 2 →
      (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Trel) →
      (∫ x in N..2 * N, ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2) ≤
        Cc * N * h * (Real.log (N + 2)) ^ 4 := by
  classical
  obtain ⟨Cr, hCr, hrel⟩ := relative_zero_energy_le_k7q2 hGRH
  refine ⟨972 * Cr, by positivity, ?_⟩
  intro q _ χ Z Trel h N hq1 hTrel hqN hTN hN8 hh1 h8h hqT hZ
  have hqpos : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hN0 : (0 : ℝ) < N := by linarith
  have hNexp : Real.exp 1 ≤ N := by
    have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hNh : h ≤ N / 8 := by linarith
  let L := Real.log (N + 2)
  let s : ℝ → ℝ := fun x => max (N / 2) (min x (6 * N))
  have hs0 : ∀ x, 0 < s x := fun x =>
    lt_of_lt_of_le (by linarith : 0 < N / 2) (le_max_left _ _)
  have hsc : Continuous s := by dsimp [s]; fun_prop
  let F0 : ℝ → ℂ := fun t =>
    ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
      ((t : ℝ) : ℂ) ^ ρ / ρ
  let Fs : ℝ → ℂ := fun x => F0 (s x)
  have hFs_cont : Continuous Fs := by
    dsimp only [Fs, F0]
    exact continuous_zero_sum_comp_k7q2 s hsc hs0 q χ Z
  let F : Unit → ℝ → ℂ := fun _ x => Fs x
  have hFmeas : ∀ i : Unit, Measurable (F i) := by
    intro i; rw [Subsingleton.elim i ()]; exact hFs_cont.measurable
  have hZρ_ne : ∀ ρ ∈ Z, ρ ≠ 0 := by
    intro ρ hρ hz
    have hre := (hZ ρ hρ).2.1
    rw [hz] at hre
    simp at hre
  let Kval : ℝ := (6 * N) * ∑ ρ ∈ Z,
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖
  have hFK : ∀ (i : Unit) (t : ℝ), ‖F i t‖ ≤ Kval := by
    intro i t
    rw [Subsingleton.elim i ()]
    have hterm : ∀ ρ ∈ Z,
        ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            ((s t : ℝ) : ℂ) ^ ρ / ρ‖ ≤
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (6 * N) / ‖ρ‖ := by
      intro ρ hρ
      have hre := (hZ ρ hρ).2.1
      have hre1 := (hZ ρ hρ).2.2.1
      have hnz : ρ ≠ 0 := hZρ_ne ρ hρ
      have hst0 : 0 < s t := hs0 t
      have hstle : s t ≤ 6 * N := by
        dsimp [s]; exact max_le (by linarith) (min_le_right _ _)
      calc
        ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            ((s t : ℝ) : ℂ) ^ ρ / ρ‖
            = ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)‖ *
                ‖((s t : ℝ) : ℂ) ^ ρ‖ / ‖ρ‖ := by
              rw [norm_div, norm_mul]
        _ = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                (s t) ^ ρ.re / ‖ρ‖ := by
              rw [Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hst0]
        _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (6 * N) / ‖ρ‖ := by
              have hpow : (s t) ^ ρ.re ≤ (6 * N) ^ (1 : ℝ) := by
                have hbase : (6 * N) ≥ 1 := by nlinarith
                exact (Real.rpow_le_rpow hst0.le hstle hre.le).trans
                  (Real.rpow_le_rpow_of_exponent_le hbase hre1.le)
              have hpow' : (s t) ^ ρ.re ≤ 6 * N := by simpa using hpow
              have hmul : (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (s t) ^ ρ.re ≤
                  (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (6 * N) :=
                mul_le_mul_of_nonneg_left hpow' (Nat.cast_nonneg _)
              exact div_le_div_of_nonneg_right hmul (norm_nonneg _)
    calc
      ‖F () t‖ = ‖Fs t‖ := rfl
      _ = ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          ((s t : ℝ) : ℂ) ^ ρ / ρ‖ := rfl
      _ ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          ((s t : ℝ) : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (6 * N) / ‖ρ‖ :=
          Finset.sum_le_sum hterm
      _ = Kval := by
          dsimp only [Kval]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ρ _
          ring
  have hav := fixed_window_energy_le_average_k7q2
    (ι := Unit) (a := N) (b := 2 * N) (h := h)
    (by linarith : 0 < N) (by linarith : N ≤ 2 * N) hh0 F hFmeas
    (fun _ => Kval) hFK
  let l := h / (2 * (2 * N + h))
  let r := 3 * h / N
  have hl : 0 < l := by dsimp [l]; positivity
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    rw [div_le_one hN0]
    linarith
  have hlr : l ≤ r := by
    dsimp [l, r]
    rw [div_le_div_iff₀ (by positivity) hN0]
    nlinarith [hh0, hN0]
  have hs_eq : ∀ t : ℝ, N / 2 ≤ t → t ≤ 6 * N → s t = t := by
    intro t ht1 ht2
    dsimp [s]
    rw [min_eq_left ht2, max_eq_right ht1]
  let E : ℝ → ℝ → ℝ := fun t δ =>
    ∑ i : Unit, ‖F i (t + δ * t) - F i t‖ ^ 2
  let Mconst : ℝ := 27 * Cr * N * h * L ^ 4
  have hMconst0 : 0 ≤ Mconst := by dsimp [Mconst]; positivity
  have hrelC_eq : ∀ (δ x : ℝ), 0 ≤ δ → δ ≤ 1 → N / 2 ≤ x → x ≤ 3 * N →
      ((Fs (x + δ * x) - Fs x) / (s x : ℂ)) =
        ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          ((((1 + δ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ) := by
    intro δ x hδ0 hδ1 hx1 hx2
    have hx0 : 0 ≤ x := by linarith
    have hsx : s x = x := hs_eq x hx1 (by linarith)
    have hsxδ : s (x + δ * x) = x + δ * x := by
      apply hs_eq
      · nlinarith [hx1, hx0, hδ0]
      · nlinarith [hx2, hδ1, hδ0]
    have hxpos : 0 < x := by linarith
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
    have hrel_eq : (1 + δ) * x = x + δ * x := by ring
    dsimp only [Fs, F0]
    simp only [hsx, hsxδ]
    rw [hrel_eq, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hρne : ρ ≠ 0 := hZρ_ne ρ hρ
    field_simp [hxne, hρne]
  have hlocal : ∀ δ : ℝ, l ≤ δ → δ ≤ r →
      (∫ t in N..(2 * N + h), E t δ) ≤ Mconst := by
    intro δ hdl hdr
    have hδ0 : 0 < δ := lt_of_lt_of_le hl hdl
    have hδ1 : δ ≤ 1 := le_trans hdr hr1
    have hrel_int := hrel q χ Z Trel N δ hq1 hTrel hqN hTN hN8 hδ0 hδ1 hqT hZ
    let relC : ℝ → ℂ := fun x => (Fs (x + δ * x) - Fs x) / (s x : ℂ)
    have hrelC_cont : Continuous relC := by
      apply Continuous.div
      · exact (hFs_cont.comp (by fun_prop)).sub hFs_cont
      · exact Complex.continuous_ofReal.comp hsc
      · intro x
        exact_mod_cast (hs0 x).ne'
    have hrelC_eq' : ∀ x : ℝ, N / 2 ≤ x → x ≤ 3 * N →
        relC x = ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          ((((1 + δ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ) :=
      fun x hx1 hx2 => hrelC_eq δ x hδ0.le hδ1 hx1 hx2
    have hrel_intC : (∫ x in N / 2..3 * N, ‖relC x‖ ^ 2) ≤ Cr * δ * L ^ 4 := by
      have hcongr : (∫ x in N / 2..3 * N, ‖∑ ρ ∈ Z,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            ((((1 + δ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) =
          (∫ x in N / 2..3 * N, ‖relC x‖ ^ 2) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by linarith : N / 2 ≤ 3 * N)] at hx
        exact congrArg (fun z => ‖z‖ ^ 2) (hrelC_eq' x hx.1 hx.2).symm
      rw [← hcongr]
      simpa only [L] using hrel_int
    have hEeq : ∀ t ∈ Set.Icc N (2 * N + h), E t δ = t ^ 2 * ‖relC t‖ ^ 2 := by
      intro t ht
      have ht1 := ht.1
      have ht2 := ht.2
      have hst : s t = t := hs_eq t (by linarith) (by nlinarith [hNh])
      have ht0 : 0 ≤ t := by linarith
      have hstδ : s (t + δ * t) = t + δ * t := by
        apply hs_eq
        · nlinarith [ht1, ht0, hδ0.le]
        · nlinarith [ht2, hδ1, ht0, hNh]
      have htpos : 0 < t := by linarith
      have htne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
      have hrel_eq : (1 + δ) * t = t + δ * t := by ring
      have hsum_eq : F () (t + δ * t) - F () t =
          (t : ℂ) * (∑ ρ ∈ Z,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
              ((((1 + δ) * t : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ((t : ℂ) * ρ)) := by
        simp only [F, Fs, F0, hstδ, hst]
        rw [hrel_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ρ hρ
        have hρne : ρ ≠ 0 := hZρ_ne ρ hρ
        field_simp [htne, hρne]
      have hR : relC t = ∑ ρ ∈ Z,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            ((((1 + δ) * t : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ((t : ℂ) * ρ) :=
        hrelC_eq' t (by linarith) (by nlinarith [ht2, hNh])
      simp only [E, Finset.univ_unique, Finset.sum_singleton]
      rw [hsum_eq, hR, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos, mul_pow]
    have hEqInt : (∫ t in N..(2 * N + h), E t δ) =
        (∫ t in N..(2 * N + h), t ^ 2 * ‖relC t‖ ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith : N ≤ 2 * N + h)] at ht
      exact hEeq t ht
    rw [hEqInt]
    have hcont1 : Continuous (fun t : ℝ => t ^ 2 * ‖relC t‖ ^ 2) := by fun_prop
    have hcont2 : Continuous (fun t : ℝ => (3 * N) ^ 2 * ‖relC t‖ ^ 2) := by fun_prop
    have hstep1 : (∫ t in N..(2 * N + h), t ^ 2 * ‖relC t‖ ^ 2) ≤
        ∫ t in N..(2 * N + h), (3 * N) ^ 2 * ‖relC t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on (by linarith : N ≤ 2 * N + h)
        (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)
      intro t ht
      have htle : t ≤ 3 * N := by linarith [ht.2]
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hsq : t ^ 2 ≤ (3 * N) ^ 2 := by
        apply pow_le_pow_left₀ ht0 htle
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hstep2 : (∫ t in N..(2 * N + h), (3 * N) ^ 2 * ‖relC t‖ ^ 2) ≤
        ∫ t in N / 2..3 * N, (3 * N) ^ 2 * ‖relC t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_interval (by linarith : N / 2 ≤ N)
        (by linarith : N ≤ 2 * N + h) (by linarith : 2 * N + h ≤ 3 * N)
        (Filter.Eventually.of_forall fun _ => by positivity)
        (hcont2.intervalIntegrable (N / 2) (3 * N))
    have hstep3 : (∫ t in N / 2..3 * N, (3 * N) ^ 2 * ‖relC t‖ ^ 2) =
        (3 * N) ^ 2 * ∫ t in N / 2..3 * N, ‖relC t‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
    have hN2 : 0 ≤ (3 * N) ^ 2 := by positivity
    calc
      (∫ t in N..(2 * N + h), t ^ 2 * ‖relC t‖ ^ 2)
          ≤ ∫ t in N..(2 * N + h), (3 * N) ^ 2 * ‖relC t‖ ^ 2 := hstep1
      _ ≤ ∫ t in N / 2..3 * N, (3 * N) ^ 2 * ‖relC t‖ ^ 2 := hstep2
      _ = (3 * N) ^ 2 * ∫ t in N / 2..3 * N, ‖relC t‖ ^ 2 := hstep3
      _ ≤ (3 * N) ^ 2 * (Cr * δ * L ^ 4) := mul_le_mul_of_nonneg_left hrel_intC hN2
      _ ≤ (3 * N) ^ 2 * (Cr * r * L ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ hN2
        have h1 : Cr * δ ≤ Cr * r := mul_le_mul_of_nonneg_left hdr hCr.le
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Mconst := by
        have hrdef : r = 3 * h / N := rfl
        dsimp only [Mconst, L]
        rw [hrdef]
        field_simp [hN0.ne']
        ring
  have houter : (∫ δ in l..r, ∫ t in N..(2 * N + h), E t δ) ≤ Mconst * (r - l) := by
    apply (Real.le_norm_self _).trans
    have hh' := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := Mconst)
      (f := fun δ => ∫ t in N..(2 * N + h), E t δ) (by
        intro δ hδ
        rw [Set.uIoc_of_le hlr] at hδ
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
          (fun t _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
        exact hlocal δ hδ.1.le hδ.2)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hlr), mul_comm] using hh'
  have hbound := hav.trans (mul_le_mul_of_nonneg_left houter (by positivity))
  have harea : 4 * (2 * N + h) * (Mconst * (r - l)) ≤ h * (972 * Cr * N * h * L ^ 4) := by
    have hrl : r - l ≤ r := by linarith [hl]
    have h1 : 4 * (2 * N + h) * (Mconst * (r - l)) ≤ 4 * (2 * N + h) * (Mconst * r) := by
      gcongr
    have h2 : 4 * (2 * N + h) ≤ 12 * N := by nlinarith [hNh, hN0]
    have h3 : 4 * (2 * N + h) * (Mconst * r) ≤ (12 * N) * (Mconst * r) := by
      gcongr
    have h4 : (12 * N) * (Mconst * r) = h * (972 * Cr * N * h * L ^ 4) := by
      dsimp only [Mconst, r]
      field_simp [hN0.ne']
      ring
    exact h1.trans (h3.trans (le_of_eq h4))
  have hfin := le_of_mul_le_mul_left (hbound.trans harea) hh0
  apply le_trans (le_of_eq ?_) hfin
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by linarith : N ≤ 2 * N)] at hx
  have hsx : s x = x := hs_eq x (by linarith [hx.1]) (by nlinarith [hx.2, hN0])
  have hsxh : s (x + h) = x + h := by
    apply hs_eq
    · linarith [hx.1]
    · linarith [hx.2, hNh, hN0]
  have hFeq : F () (x + h) - F () x =
      ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ := by
    simp only [F, Fs, F0, hsx, hsxh]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  simp only [E, Finset.univ_unique, Finset.sum_singleton]
  rw [hFeq]

private theorem sampled_zero_block_k7q2 (hGRH : GRH) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Z : Finset ℂ) (Trel h N : ℝ) (a b : ℕ),
      1 ≤ q → 2 ≤ Trel → (q : ℝ) ≤ N → Trel ≤ N → 8 ≤ N →
      1 ≤ h → 8 * h ≤ N → (q : ℝ) * Trel ≤ N ^ 2 →
      (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Trel) →
      N ≤ (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * N →
      (∑ n ∈ Finset.Ico a b, ‖∑ ρ ∈ Z,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            ((((n : ℝ) + h : ℝ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ‖ ^ 2) ≤
        Cs * N * h * (Real.log (N + 2)) ^ 4 := by
  classical
  obtain ⟨Cc, hCc, hcont⟩ := zero_continuous_bound_k7q2 hGRH
  obtain ⟨CW, hCW, hzw⟩ := zero_weight_sum_k7q2 hGRH
  obtain ⟨A, hA0, hcount⟩ := zero_window_count_line_k7q2
  refine ⟨2 * Cc + 30720 * A * CW, by positivity, ?_⟩
  intro q _ χ Z Trel h N a b hq1 hTrel hqN hTN hN8 hh1 h8h hqT hZ hNa hab hbN
  have hN0 : (0 : ℝ) < N := by linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hNh : h ≤ N / 8 := by linarith
  let L := Real.log (N + 2)
  have hL1 : 1 ≤ L := by
    have h10 : (10 : ℝ) ≤ N + 2 := by linarith
    have hlog10 : (1 : ℝ) ≤ Real.log 10 := by
      have h2 : Real.exp 1 < 10 := Real.exp_one_lt_three.trans (by norm_num)
      have := Real.log_le_log (Real.exp_pos 1) h2.le
      simpa using this
    exact hlog10.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 10) h10)
  have hL0 : 0 ≤ L := by linarith
  let m : ℂ → ℕ := fun ρ => analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ
  have hm0 : ∀ ρ ∈ Z, 0 ≤ (m ρ : ℝ) := fun ρ _ => Nat.cast_nonneg _
  let B := A * Real.log ((q : ℝ) * (Trel + 4))
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hlogarg : (1 : ℝ) ≤ (q : ℝ) * (Trel + 4) := by nlinarith
  have hB0 : 0 ≤ B := mul_nonneg hA0 (Real.log_nonneg hlogarg)
  have hunit : ∀ τ : ℝ,
      ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B := by
    intro τ
    let S := Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2)
    change ∑ ρ ∈ S, (m ρ : ℝ) ≤ B
    by_cases hS : S.Nonempty
    · obtain ⟨ρ₁, hρ₁⟩ := hS
      have hτ : |τ| ≤ Trel + 1 / 2 := by
        have hρ₁S := Finset.mem_filter.mp hρ₁
        have h1 : |ρ₁.im - τ| ≤ 1 / 2 := hρ₁S.2
        have h2 : |ρ₁.im| ≤ Trel := (hZ ρ₁ hρ₁S.1).2.2.2
        have htri := abs_add_le (τ - ρ₁.im) ρ₁.im
        rw [sub_add_cancel, abs_sub_comm τ ρ₁.im] at htri
        linarith
      have hkc := hcount q χ τ S (by
        intro ρ hρ
        obtain ⟨hρZ, hρτ⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hz, h0, h1, him⟩ := hZ ρ hρZ
        refine ⟨hz, hGRH q χ ρ hz h0 h1, ?_⟩
        rw [abs_le] at hρτ ⊢
        constructor <;> linarith [hρτ.1, hρτ.2])
      have hle : Real.log ((q : ℝ) * (|τ| + 2)) ≤ Real.log ((q : ℝ) * (Trel + 4)) := by
        apply Real.log_le_log
        · positivity
        · have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (Nat.zero_le q)
          have h4 : |τ| + 2 ≤ Trel + 4 := by linarith
          nlinarith
      have hkc' : ∑ ρ ∈ S, (m ρ : ℝ) ≤ A * Real.log ((q : ℝ) * (|τ| + 2)) := by
        simpa only [m, S] using hkc
      exact hkc'.trans (mul_le_mul_of_nonneg_left hle hA0)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp only [Finset.sum_empty]
      exact hB0
  have hZ' : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ Trel := by
    intro ρ hρ
    exact ⟨(hZ ρ hρ).2.1, (hZ ρ hρ).2.2.1.le, (hZ ρ hρ).2.2.2⟩
  have ha0 : 0 < a := by
    have hR : (0 : ℝ) < a := by linarith
    exact_mod_cast hR
  have hTN : Trel ≤ N := hTN
  have hsample := LeanLab.Perelli1996.CharacterDerivative784.sampled_zero_increment_le_weighted_sum
    Z m a b ha0 hab h hh1 (by linarith : (1 : ℝ) ≤ N) hB0 hTN
    (by linarith [hNa] : N / 2 ≤ (a : ℝ))
    (by linarith [hab, hbN] : (b : ℝ) + h ≤ 3 * N) hZ' hunit
  have hsum_eq : (∑ n ∈ Finset.Ico a b, ‖∑ ρ ∈ Z,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((n : ℝ) + h : ℝ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ‖ ^ 2) =
      (∑ n ∈ Finset.Ico a b, ‖∑ ρ ∈ Z, (m ρ : ℂ) *
        ((((n : ℝ) + h : ℝ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ‖ ^ 2) := by
    rfl
  rw [hsum_eq]
  refine hsample.trans ?_
  -- bound the continuous integral
  have hcontI : (∫ x in (a : ℝ)..(b : ℝ), ‖∑ ρ ∈ Z, (m ρ : ℂ) *
      (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2) ≤
      ∫ x in N..2 * N, ‖∑ ρ ∈ Z, (m ρ : ℂ) *
        (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2 := by
    let g : ℝ → ℝ := fun x => ‖∑ ρ ∈ Z, (m ρ : ℂ) *
      (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2
    have hgcont : ContinuousOn g (Set.Icc (N / 2) (3 * N)) := by
      apply ContinuousOn.pow _ 2
      apply ContinuousOn.norm
      apply continuousOn_finsetSum
      intro ρ _
      have hpow1 : ContinuousOn (fun x : ℝ => (((x + h : ℝ) : ℂ) ^ ρ))
          (Set.Icc (N / 2) (3 * N)) := by
        intro x hx
        have hxpos : 0 < x + h := by linarith [hx.1]
        have hcontx : ContinuousAt (fun y : ℝ => (((y + h : ℝ) : ℂ))) x :=
          (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).continuousAt
        have hcp : ContinuousAt (fun z : ℂ => z ^ ρ) (((x + h : ℝ) : ℂ)) :=
          continuousAt_cpow_const (a := (((x + h : ℝ) : ℂ))) (b := ρ)
            (Complex.ofReal_mem_slitPlane.mpr hxpos)
        exact (hcp.comp (f := fun y : ℝ => (((y + h : ℝ) : ℂ))) hcontx).continuousWithinAt
      have hpow2 : ContinuousOn (fun x : ℝ => ((x : ℂ) ^ ρ))
          (Set.Icc (N / 2) (3 * N)) := by
        intro x hx
        have hxpos : 0 < x := by linarith [hx.1]
        have hcontx : ContinuousAt (fun y : ℝ => (y : ℂ)) x :=
          Complex.continuous_ofReal.continuousAt
        have hcp : ContinuousAt (fun z : ℂ => z ^ ρ) ((x : ℂ)) :=
          continuousAt_cpow_const (a := ((x : ℂ))) (b := ρ)
            (Complex.ofReal_mem_slitPlane.mpr hxpos)
        exact (hcp.comp (f := fun y : ℝ => (y : ℂ)) hcontx).continuousWithinAt
      exact ((hpow1.sub hpow2).const_mul (m ρ : ℂ)).div_const ρ
    have hgint : IntervalIntegrable g MeasureTheory.volume N (2 * N) := by
      apply ContinuousOn.intervalIntegrable_of_Icc (by linarith : N ≤ 2 * N)
      exact hgcont.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hnonneg : ∀ x ∈ Set.Icc (a : ℝ) b, 0 ≤ g x := by
      intro x _; dsimp [g]; positivity
    have hcont_ab : ContinuousOn g (Set.Icc (a : ℝ) b) := by
      apply hgcont.mono
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2, hbN]⟩
    have hgint_ab : IntervalIntegrable g MeasureTheory.volume (a : ℝ) b :=
      hcont_ab.intervalIntegrable_of_Icc (by exact_mod_cast hab)
    exact intervalIntegral.integral_mono_interval (by linarith : N ≤ a)
      (by exact_mod_cast hab) (by linarith : b ≤ 2 * N)
      (Filter.Eventually.of_forall fun x => by dsimp [g]; positivity) hgint
  have hcont_bound := hcont q χ Z Trel h N hq1 hTrel hqN hTN hN8 hh1 h8h hqT hZ
  have hcont_le : (∫ x in (a : ℝ)..(b : ℝ), ‖∑ ρ ∈ Z, (m ρ : ℂ) *
      (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2) ≤
      Cc * N * h * L ^ 4 := by
    have heq : (∫ x in N..2 * N, ‖∑ ρ ∈ Z, (m ρ : ℂ) *
        (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2) =
        (∫ x in N..2 * N, ‖∑ ρ ∈ Z,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2) := by
      rfl
    exact hcontI.trans (heq.le.trans (by simpa only [L] using hcont_bound))
  -- bound the weighted zero term
  have hθ0 : 0 < h / N := by positivity
  have hθ1 : h / N ≤ 1 := by
    rw [div_le_one hN0]; linarith
  have hweight := hzw q χ Z Trel (h / N) hTrel hθ0 hθ1 hZ
  have hmin_id : ∀ ρ : ℂ,
      min 1 ((N / h) / ‖ρ‖) = (N / h) * min (h / N) (1 / ‖ρ‖) := by
    intro ρ
    have hU : 0 ≤ N / h := by positivity
    calc
      min 1 ((N / h) / ‖ρ‖) = min ((N / h) * (h / N)) ((N / h) * (1 / ‖ρ‖)) := by
        congr 2
        · field_simp [hN0.ne', hh0.ne']
        · ring
      _ = (N / h) * min (h / N) (1 / ‖ρ‖) := by
        rw [mul_min_of_nonneg _ _ hU]
  have hpowN : ∀ ρ ∈ Z, N ^ (2 * ρ.re - 1) = 1 := by
    intro ρ hρ
    have hre : ρ.re = 1 / 2 := hGRH q χ ρ (hZ ρ hρ).1 (hZ ρ hρ).2.1 (hZ ρ hρ).2.2.1
    rw [hre]
    have hexp : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    rw [hexp, Real.rpow_zero]
  have hW2 : (∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1)) ≤
      CW * (N / h) * (1 + Real.log (Trel + 2)) * Real.log ((q : ℝ) * (Trel + 4)) := by
    have hsum_eq2 : (∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1)) =
        (∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [hpowN ρ hρ, mul_one]
    rw [hsum_eq2]
    have hweighted : (∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2) ≤
        (N / h) ^ 2 * (∑ ρ ∈ Z, (m ρ : ℝ) * (min (h / N) (3 / ‖ρ‖)) ^ 2) := by
      have hfactor : ∀ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2 =
          (N / h) ^ 2 * ((m ρ : ℝ) * (min (h / N) (1 / ‖ρ‖)) ^ 2) := by
        intro ρ _
        rw [hmin_id ρ, mul_pow]
        ring
      calc
        (∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2)
            = ∑ ρ ∈ Z, (N / h) ^ 2 * ((m ρ : ℝ) * (min (h / N) (1 / ‖ρ‖)) ^ 2) :=
              Finset.sum_congr rfl hfactor
        _ = (N / h) ^ 2 * ∑ ρ ∈ Z, (m ρ : ℝ) * (min (h / N) (1 / ‖ρ‖)) ^ 2 := by
              rw [Finset.mul_sum]
        _ ≤ (N / h) ^ 2 * ∑ ρ ∈ Z, (m ρ : ℝ) * (min (h / N) (3 / ‖ρ‖)) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum
              intro ρ hρ
              apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              have hnrmpos : 0 < ‖ρ‖ := norm_pos_iff.mpr (by
                intro hz
                have hre := (hZ ρ hρ).2.1
                rw [hz] at hre
                simp at hre)
              have hfrac : 1 / ‖ρ‖ ≤ 3 / ‖ρ‖ := by
                rw [div_le_div_iff₀ hnrmpos hnrmpos]
                nlinarith [norm_nonneg ρ]
              exact pow_le_pow_left₀ (le_min hθ0.le (by positivity))
                (min_le_min (le_refl _) hfrac) 2
    calc
      (∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2)
          ≤ (N / h) ^ 2 * (∑ ρ ∈ Z, (m ρ : ℝ) * (min (h / N) (3 / ‖ρ‖)) ^ 2) := hweighted
      _ ≤ (N / h) ^ 2 * (CW * (h / N) * (1 + Real.log (Trel + 2)) *
            Real.log ((q : ℝ) * (Trel + 4))) := by
            gcongr
      _ = CW * (N / h) * (1 + Real.log (Trel + 2)) *
            Real.log ((q : ℝ) * (Trel + 4)) := by
            field_simp [hN0.ne', hh0.ne']
  have hlog1 : 1 + Real.log (Trel + 2) ≤ 2 * L := by
    have hle := Real.log_le_log (by linarith : (0 : ℝ) < Trel + 2)
      (by linarith : Trel + 2 ≤ N + 2)
    linarith
  have hlog2 : Real.log ((q : ℝ) * (Trel + 4)) ≤ 2 * L := by
    have hargpos : 0 < (q : ℝ) * (Trel + 4) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      positivity
    have hlearg : (q : ℝ) * (Trel + 4) ≤ (N + 2) ^ 2 := by
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.zero_le q)
      nlinarith [hqN, hTN, hq0, hN0]
    have h := Real.log_le_log hargpos hlearg
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hlog3 : 1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1) ≤ 3 * L := by
    have hceil_lt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * Trel)
    have hKle : ((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1 ≤ 2 * N + 2 := by
      linarith
    have h3 : 2 * N + 2 ≤ 3 * N := by linarith
    have hargpos : 0 < ((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1 := by positivity
    have hlogK : Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1) ≤ 2 * L := by
      have h := Real.log_le_log hargpos (hKle.trans h3)
      have hsq : 3 * N ≤ (N + 2) ^ 2 := by nlinarith
      have h2 := Real.log_le_log (by linarith : 0 < 3 * N) hsq
      rw [Real.log_pow] at h2
      norm_num at h2
      linarith
    linarith
  have hterm_deriv : 1280 * B * (1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) *
      h ^ 2 * (∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2 *
        N ^ (2 * ρ.re - 1)) ≤ 30720 * A * CW * N * h * L ^ 4 := by
    have hA1nn : 0 ≤ 1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1) := by
      apply add_nonneg zero_le_one
      apply Real.log_nonneg
      have hKpos : 0 ≤ ((⌈2 * Trel⌉₊ : ℕ) : ℝ) := by positivity
      linarith
    have hprod : (1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) *
        (1 + Real.log (Trel + 2)) * Real.log ((q : ℝ) * (Trel + 4)) ^ 2 ≤
        24 * L ^ 4 := by
      have hB1nn : 0 ≤ 1 + Real.log (Trel + 2) := by
        apply add_nonneg zero_le_one
        apply Real.log_nonneg
        linarith
      have hC1nn : 0 ≤ Real.log ((q : ℝ) * (Trel + 4)) := Real.log_nonneg hlogarg
      have h1m : (1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) *
            (1 + Real.log (Trel + 2)) ≤ (3 * L) * (2 * L) :=
        mul_le_mul hlog3 hlog1 (by linarith) (by linarith)
      have h2m : Real.log ((q : ℝ) * (Trel + 4)) *
            Real.log ((q : ℝ) * (Trel + 4)) ≤ (2 * L) * (2 * L) :=
        mul_le_mul hlog2 hlog2 hC1nn (by linarith [hL0])
      have hfinal : ((1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) *
            (1 + Real.log (Trel + 2))) *
            (Real.log ((q : ℝ) * (Trel + 4)) *
              Real.log ((q : ℝ) * (Trel + 4))) ≤
            ((3 * L) * (2 * L)) * ((2 * L) * (2 * L)) :=
        mul_le_mul h1m h2m (by positivity) (by positivity)
      calc
        (1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) *
            (1 + Real.log (Trel + 2)) * Real.log ((q : ℝ) * (Trel + 4)) ^ 2
            = ((1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) *
                (1 + Real.log (Trel + 2))) *
              (Real.log ((q : ℝ) * (Trel + 4)) * Real.log ((q : ℝ) * (Trel + 4))) := by ring
        _ ≤ ((3 * L) * (2 * L)) * ((2 * L) * (2 * L)) := hfinal
        _ = 24 * L ^ 4 := by ring
    have hW2' := mul_le_mul_of_nonneg_left hW2 (show 0 ≤ 1280 * B * (1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) * h ^ 2 by
      have : 0 ≤ B := hB0
      positivity)
    calc
      1280 * B * (1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) * h ^ 2 *
          (∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1))
          ≤ 1280 * B * (1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) * h ^ 2 *
              (CW * (N / h) * (1 + Real.log (Trel + 2)) *
                Real.log ((q : ℝ) * (Trel + 4))) := hW2'
      _ = 1280 * A * CW * N * h *
            ((1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) *
              (1 + Real.log (Trel + 2)) *
              (Real.log ((q : ℝ) * (Trel + 4)) * Real.log ((q : ℝ) * (Trel + 4)))) := by
            dsimp only [B]
            field_simp [hN0.ne', hh0.ne']
      _ ≤ 1280 * A * CW * N * h * (24 * L ^ 4) := by
            apply mul_le_mul_of_nonneg_left
            · simpa only [sq] using hprod
            · positivity
      _ = 30720 * A * CW * N * h * L ^ 4 := by ring
  calc
    (2 * (∫ x in (a : ℝ)..(b : ℝ), ‖∑ ρ ∈ Z, (m ρ : ℂ) *
        (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2) +
      1280 * B * (1 + Real.log (((⌈2 * Trel⌉₊ : ℕ) : ℝ) + 1)) * h ^ 2 *
        (∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1)))
        ≤ 2 * (Cc * N * h * L ^ 4) + 30720 * A * CW * N * h * L ^ 4 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hcont_le (by norm_num)
          · exact hterm_deriv
    _ = (2 * Cc + 30720 * A * CW) * N * h * L ^ 4 := by ring

private theorem gamma_factor_ne_zero_k7q2 {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

private theorem gamma_factor_analyticAt_k7q2 {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ χ.gammaFactor s := by
  classical
  have hinv : AnalyticAt ℂ (fun z => (χ.gammaFactor z)⁻¹) s := by
    apply Differentiable.analyticAt
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact Complex.differentiable_Gammaℝ_inv
    · exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have h := hinv.inv (inv_ne_zero (gamma_factor_ne_zero_k7q2 χ hs))
  have he : (fun z => (χ.gammaFactor z)⁻¹)⁻¹ = χ.gammaFactor := by
    funext z
    simp only [Pi.inv_apply, inv_inv]
  rwa [he] at h

private theorem primitive_order_reflection_le_k7q2 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≤
      analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
  have hi : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let H : ℂ → ℂ := fun s => (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ⁻¹ *
    χ.gammaFactor s * (χ⁻¹.gammaFactor (1 - s))⁻¹
  have hρ1 : ρ ≠ 1 := by intro h; simp [h] at h1
  have hH : AnalyticAt ℂ H ρ := by
    have hpow : AnalyticAt ℂ (fun s : ℂ => (q : ℂ) ^ (s - 1 / 2)) ρ := by
      apply Differentiable.analyticAt
      intro s
      exact (differentiableAt_id.sub_const _).const_cpow (Or.inl hq)
    have hg2 : AnalyticAt ℂ (fun s : ℂ => (χ⁻¹.gammaFactor (1 - s))⁻¹) ρ := by
      classical
      apply Differentiable.analyticAt
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.const_sub 1)
      · exact Complex.differentiable_Gammaℝ_inv.comp
          ((differentiable_id.const_sub 1).add_const 1)
    exact ((hpow.mul analyticAt_const).mul (gamma_factor_analyticAt_k7q2 χ h0)).mul hg2
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := by
    have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {(1 : ℂ)}ᶜ := fun s hs =>
      (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hρ1)
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (DirichletCharacter.LFunction χ⁻¹ ∘ fun s : ℂ => 1 - s) =ᶠ[𝓝 ρ]
      H * DirichletCharacter.LFunction χ := by
    filter_upwards [hopen.mem_nhds (show ρ ∈ {s : ℂ | 0 < s.re ∧ s.re < 1} from ⟨h0, h1⟩)]
      with s hs
    have hs0 : s ≠ 0 := by
      intro h
      have := hs.1
      simp [h] at this
    have hr : 1 - s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
      linarith [hs.2]
    have hg := gamma_factor_ne_zero_k7q2 χ hs.1
    have hc : DirichletCharacter.completedLFunction χ s =
        DirichletCharacter.LFunction χ s * χ.gammaFactor s := by
      rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0), div_mul_cancel₀ _ hg]
    have he := hi.completedLFunction_one_sub s
    rw [inv_inv] at he
    simp only [Function.comp_apply, Pi.mul_apply, H]
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hr), he, hc,
      div_eq_mul_inv]
    ring
  have hcomp : analyticOrderAt (DirichletCharacter.LFunction χ⁻¹ ∘ fun s : ℂ => 1 - s) ρ =
      analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
    have hg : AnalyticAt ℂ (fun s : ℂ => 1 - s) ρ :=
      (differentiable_id.const_sub (1 : ℂ)).analyticAt ρ
    have hd : deriv (fun s : ℂ => 1 - s) ρ ≠ 0 := by
      rw [deriv_const_sub, deriv_id'']
      norm_num
    exact analyticOrderAt_comp_of_deriv_ne_zero hg hd
  rw [← hcomp, analyticOrderAt_congr hev, analyticOrderAt_mul hH hL]
  exact le_add_self


/-- Davenport ch. 16 p. 102 display (3) at `t = ±1`, with multiplicity: the strip zeros with
`|Im ρ| ≤ 2` have total multiplicity `O(log q)`. From the lab count
`BhowmikGrimmelt2026.zero_window_count_full508`. -/
private theorem strip_mult_count_k7q2 (hGRH : GRH) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q), 2 ≤ q → ∀ Y : Finset ℂ,
      (∀ ρ ∈ Y, DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 2) →
      ∑ ρ ∈ Y, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
        A * Real.log q := by
  obtain ⟨A, hA0, hA⟩ := zero_window_count_line_k7q2
  refine ⟨6 * A, by positivity, ?_⟩
  intro q _ ψ hq Y hY
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have hl2 := Real.log_two_gt_d9
  have hlog3q : Real.log ((q : ℝ) * (|(1 : ℝ)| + 2)) ≤ 3 * Real.log q := by
    have : Real.log ((q : ℝ) * (|(1 : ℝ)| + 2)) = Real.log q + Real.log 3 := by
      rw [Real.log_mul (by positivity) (by norm_num)]; norm_num
    rw [this]
    have h3 : Real.log 3 ≤ 2 * Real.log 2 := by
      rw [← Real.log_rpow (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hlog3q' : Real.log ((q : ℝ) * (|(-1 : ℝ)| + 2)) ≤ 3 * Real.log q := by
    simpa using hlog3q
  have hsplit := Finset.sum_filter_add_sum_filter_not Y (fun ρ : ℂ => 0 ≤ ρ.im)
    (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ))
  have h1 : ∑ ρ ∈ Y with 0 ≤ ρ.im,
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      A * Real.log ((q : ℝ) * (|(1 : ℝ)| + 2)) := by
    apply hA q ψ 1 (Y.filter (fun ρ : ℂ => 0 ≤ ρ.im))
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hz, h0, h1, him⟩ := hY ρ hρ.1
    refine ⟨hz, hGRH q ψ ρ hz h0 h1, ?_⟩
    rw [abs_le] at him ⊢
    constructor <;> linarith [hρ.2]
  have h2 : ∑ ρ ∈ Y with ¬ 0 ≤ ρ.im,
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
      A * Real.log ((q : ℝ) * (|(-1 : ℝ)| + 2)) := by
    apply hA q ψ (-1) (Y.filter (fun ρ : ℂ => ¬ 0 ≤ ρ.im))
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hz, h0, h1, him⟩ := hY ρ hρ.1
    refine ⟨hz, hGRH q ψ ρ hz h0 h1, ?_⟩
    rw [abs_le] at him ⊢
    have := hρ.2
    push_neg at this
    constructor <;> linarith
  rw [← hsplit]
  have e1 := mul_le_mul_of_nonneg_left hlog3q hA0
  have e2 := mul_le_mul_of_nonneg_left hlog3q' hA0
  nlinarith

/-- The zeros of `L(s, ψ)`, `ψ ≠ 1`, in a closed disc are finitely many. -/
private lemma zeros_closedBall_finite_k7q2 {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1)
    (c : ℂ) (r : ℝ) :
    {ρ : ℂ | DirichletCharacter.LFunction ψ ρ = 0 ∧ ‖ρ - c‖ ≤ r}.Finite := by
  have hK : IsCompact (Metric.closedBall c r) := isCompact_closedBall c r
  have ha : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) Set.univ :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hψ).analyticAt z
  have hn : DirichletCharacter.LFunction ψ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num)
  have hd := ha.preimage_zero_mem_codiscrete hn
  have := hK.finite_sdiff_of_mem_codiscreteWithin
    (Filter.codiscreteWithin_mono (Set.subset_univ _) hd)
  refine this.subset ?_
  rintro ρ ⟨hz, hr⟩
  refine ⟨Metric.mem_closedBall.2 (by rwa [dist_eq_norm]), ?_⟩
  simp [hz]

/-- A sum of `m(ρ)/(1 - ρ)` with every `‖1 - ρ‖ ≥ 1/2` is at most `2 Σ m(ρ)`. -/
private lemma norm_sum_le_two_mul_k7q2 {f : ℂ → ℂ} (Y : Finset ℂ) (hY : ∀ ρ ∈ Y, 1 / 2 ≤ ‖1 - ρ‖) :
    ‖∑ ρ ∈ Y, (analyticOrderNatAt f ρ : ℂ) / (1 - ρ)‖ ≤
      2 * ∑ ρ ∈ Y, (analyticOrderNatAt f ρ : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have h := hY ρ hρ
  have hpos : 0 < ‖1 - ρ‖ := by linarith
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
  have hm : (0 : ℝ) ≤ (analyticOrderNatAt f ρ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Davenport, Multiplicative Number Theory, second edition, ch. 16 p. 102 display (4) at
`s = 1`, `t = 0`, in the window form `|Im ρ| < 1` over the strip zeros, from the disc form
`LeanLab.PNTPort.ExplicitPsi1.CharDiscExpansion1122.disc_expansion_one` and the zero count `strip_mult_count`. -/
private theorem local_expansion_one_k7q2 (hGRH : GRH) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive → ψ ≠ 1 →
      ∀ W : Finset ℂ, (∀ ρ : ℂ, ρ ∈ W ↔ DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1) →
      ‖deriv (DirichletCharacter.LFunction ψ) 1 / DirichletCharacter.LFunction ψ 1 -
        ∑ ρ ∈ W, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) / (1 - ρ)‖ ≤
        C * Real.log q := by
  obtain ⟨C, hC, hdisc⟩ := LeanLab.PNTPort.ExplicitPsi1.CharDiscExpansion1122.disc_expansion_one
  obtain ⟨A, hA, hcount⟩ := strip_mult_count_k7q2 hGRH
  refine ⟨C + 4 * A, by positivity, ?_⟩
  intro q _ ψ hψ hne W hW
  have hq2 : 2 ≤ q := by
    have h1 := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.modulus_ne_one hne
    have := NeZero.ne q
    omega
  set f := DirichletCharacter.LFunction ψ
  set V : Finset ℂ := (zeros_closedBall_finite_k7q2 ψ hne (3 / 2) (29 / 25)).toFinset with hVdef
  have hV : ∀ ρ : ℂ, ρ ∈ V ↔ f ρ = 0 ∧ ‖ρ - 3 / 2‖ ≤ 29 / 25 := by
    intro ρ; rw [hVdef, Set.Finite.mem_toFinset]; rfl
  have hD := hdisc q ψ hψ hne V hV
  -- every zero of the disc lies in the open strip with `|Im ρ| ≤ 2`
  have hVstrip : ∀ ρ ∈ V, f ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 2 := by
    intro ρ hρ
    obtain ⟨hz, hr⟩ := (hV ρ).1 hρ
    have hre : |(ρ - 3 / 2).re| ≤ ‖ρ - 3 / 2‖ := Complex.abs_re_le_norm _
    have him : |(ρ - 3 / 2).im| ≤ ‖ρ - 3 / 2‖ := Complex.abs_im_le_norm _
    simp only [Complex.sub_re, Complex.sub_im] at hre him
    norm_num at hre him
    rw [abs_le] at hre
    refine ⟨hz, by linarith [hre.1], ?_, by linarith⟩
    by_contra h
    push_neg at h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hne) h hz
  have hWstrip : ∀ ρ ∈ W, f ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 2 := by
    intro ρ hρ
    obtain ⟨hz, h0, h1, him⟩ := (hW ρ).1 hρ
    exact ⟨hz, h0, h1, by linarith⟩
  have hVW : ∀ ρ ∈ V \ W, 1 / 2 ≤ ‖1 - ρ‖ := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    obtain ⟨hz, h0, h1, -⟩ := hVstrip ρ hρ.1
    have him : 1 ≤ |ρ.im| := by
      by_contra h
      push_neg at h
      exact hρ.2 ((hW ρ).2 ⟨hz, h0, h1, h⟩)
    have := Complex.abs_im_le_norm (1 - ρ)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
    linarith
  have hWV : ∀ ρ ∈ W \ V, 1 / 2 ≤ ‖1 - ρ‖ := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    have hz := ((hW ρ).1 hρ.1).1
    have hr : 29 / 25 < ‖ρ - 3 / 2‖ := by
      by_contra h
      push_neg at h
      exact hρ.2 ((hV ρ).2 ⟨hz, h⟩)
    have htri : ‖ρ - 3 / 2‖ ≤ ‖1 - ρ‖ + ‖(1 / 2 : ℂ)‖ := by
      have e : ρ - 3 / 2 = -(1 - ρ) - 1 / 2 := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hcVW := hcount q ψ hq2 (V \ W) fun ρ hρ => hVstrip ρ (Finset.mem_sdiff.1 hρ).1
  have hcWV := hcount q ψ hq2 (W \ V) fun ρ hρ => hWstrip ρ (Finset.mem_sdiff.1 hρ).1
  have hn1 := norm_sum_le_two_mul_k7q2 (f := f) (V \ W) hVW
  have hn2 := norm_sum_le_two_mul_k7q2 (f := f) (W \ V) hWV
  have hdiff := Finset.sum_sdiff_sub_sum_sdiff (s₁ := V) (s₂ := W)
    (f := fun ρ => (analyticOrderNatAt f ρ : ℂ) / (1 - ρ))
  set SV := ∑ ρ ∈ V, (analyticOrderNatAt f ρ : ℂ) / (1 - ρ)
  set SW := ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℂ) / (1 - ρ)
  set D := deriv f 1 / f 1
  have he : D - SW = (D - SV) - ((∑ ρ ∈ W \ V, (analyticOrderNatAt f ρ : ℂ) / (1 - ρ)) -
      ∑ ρ ∈ V \ W, (analyticOrderNatAt f ρ : ℂ) / (1 - ρ)) := by
    rw [hdiff]; ring
  rw [he]
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  calc _ ≤ ‖D - SV‖ + (‖∑ ρ ∈ W \ V, (analyticOrderNatAt f ρ : ℂ) / (1 - ρ)‖ +
          ‖∑ ρ ∈ V \ W, (analyticOrderNatAt f ρ : ℂ) / (1 - ρ)‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ C * Real.log q + (2 * (A * Real.log q) + 2 * (A * Real.log q)) := by
        gcongr
        · exact hn2.trans (by linarith)
        · exact hn1.trans (by linarith)
    _ = (C + 4 * A) * Real.log q := by ring

/-- Davenport ch. 9: `L(s, χ)` is analytic away from `s = 1`. -/
private lemma analyticAt_L_of_ne_one_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hρ1 : ρ ≠ 1) : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := by
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {(1 : ℂ)}ᶜ := fun s hs =>
    (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hρ1)

/-- Davenport ch. 9: for primitive `χ` the order of `L(s, χ)` at a strip point `ρ` equals the
order of `L(s, χ̄)` at `1 - ρ`. -/
private theorem order_reflection_k7q2 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) =
      analyticOrderAt (DirichletCharacter.LFunction χ) ρ := by
  have hi : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have ha := primitive_order_reflection_le_k7q2 χ hχ h0 h1
  have hb := primitive_order_reflection_le_k7q2 χ⁻¹ hi
    (ρ := 1 - ρ) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  rw [inv_inv, sub_sub_cancel] at hb
  exact le_antisymm hb ha

/-- Davenport ch. 9: `ρ` is a strip zero of `L(s, χ)` iff `1 - ρ` is one of `L(s, χ̄)`. -/
private theorem zero_reflection_k7q2 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 ↔ DirichletCharacter.LFunction χ ρ = 0 := by
  have hρ1 : ρ ≠ 1 := by intro h; simp [h] at h1
  have hρ1' : 1 - ρ ≠ 1 := by intro h; simp [sub_eq_self] at h; simp [h] at h0
  rw [← (analyticAt_L_of_ne_one_k7q2 χ hρ1).analyticOrderAt_ne_zero,
    ← (analyticAt_L_of_ne_one_k7q2 χ⁻¹ hρ1').analyticOrderAt_ne_zero, order_reflection_k7q2 χ hχ h0 h1]

/-- An odd character is not even, as `χ(-1)` cannot be both `1` and `-1` in `ℂ`. -/
private lemma not_even_of_odd_k7q2 {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ.Odd) : ¬ χ.Even := by
  intro he
  have h1 : χ (-1) = 1 := he
  have h2 : χ (-1) = -1 := h
  rw [h1] at h2
  norm_num at h2

/-- Davenport ch. 19 p. 116 with ch. 9: the `b` of `CharTrivial1122.b_regroup_leaf`, defined by
parity as `L'/L(0, χ)` or as the constant term of `L'/L` at `0`, equals
`log(2π/q) + γ - conj(L'/L(1, χ))`. -/
private theorem b_eq_closed_form_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (b : ℂ)
    (hb : (χ.Odd ∧ b = deriv (DirichletCharacter.LFunction χ) 0 /
          DirichletCharacter.LFunction χ 0) ∨
        (χ.Even ∧ Tendsto (fun s => deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s - 1 / s) (𝓝[≠] 0) (𝓝 b))) :
    b = (((Real.log (2 * π / q) + Real.eulerMascheroniConstant : ℝ) : ℂ)) -
        (starRingEnd ℂ) (logDeriv (DirichletCharacter.LFunction χ) 1) := by
  have hq : q ≠ 1 := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.modulus_ne_one hne
  have hlim := LeanLab.HelfgottMajor.LogResidue669.logDeriv_regular_limit χ hχ hq
  rcases hb with ⟨hodd, rfl⟩ | ⟨heven, hb⟩
  · have hne' := not_even_of_odd_k7q2 hodd
    simp only [if_neg hne', sub_zero] at hlim
    have hL0 : DirichletCharacter.LFunction χ 0 ≠ 0 :=
      (LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.residue_zero_odd hχ hne hodd (x := 1) one_pos).1
    have hA : AnalyticAt ℂ (DirichletCharacter.LFunction χ) 0 :=
      analyticAt_L_of_ne_one_k7q2 χ (by norm_num)
    have hc : ContinuousAt (logDeriv (DirichletCharacter.LFunction χ)) 0 := by
      have : ContinuousAt (fun s => deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s) 0 :=
        (hA.deriv.continuousAt).div hA.continuousAt hL0
      have e : logDeriv (DirichletCharacter.LFunction χ) = fun s =>
          deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
        funext s; exact logDeriv_apply _ _
      rw [e]; exact this
    have h2 : Tendsto (logDeriv (DirichletCharacter.LFunction χ)) (𝓝[≠] 0)
        (𝓝 (logDeriv (DirichletCharacter.LFunction χ) 0)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique h2 hlim
    rw [← this, logDeriv_apply]
  · simp only [if_pos heven] at hlim
    have hb' : Tendsto (fun s => logDeriv (DirichletCharacter.LFunction χ) s - 1 / s)
        (𝓝[≠] 0) (𝓝 b) := by
      simpa only [logDeriv_apply] using hb
    exact tendsto_nhds_unique hb' hlim

/-- The real constant `log(2π/q) + γ` is at most `13 log q` in size once `q ≥ 2`. -/
private lemma abs_closed_const_le_k7q2 {q : ℕ} (hq : 2 ≤ q) :
    |Real.log (2 * π / q) + Real.eulerMascheroniConstant| ≤ 13 * Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have hl2 := Real.log_two_gt_d9
  have hsplit : Real.log (2 * π / q) = Real.log (2 * π) - Real.log q := by
    rw [Real.log_div (by positivity) hq0.ne']
  have h2pi : Real.log (2 * π) ≤ 2 * π - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2pi0 : 0 ≤ Real.log (2 * π) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hpi := Real.pi_lt_d2
  have hg0 := Real.one_half_lt_eulerMascheroniConstant
  have hg1 := Real.eulerMascheroniConstant_lt_two_thirds
  rw [hsplit, abs_le]
  constructor <;> nlinarith

/-- Davenport, Multiplicative Number Theory, second edition, ch. 19 p. 118, the display
`b(χ) = O(log q) - Σ_{|γ|<1} 1/ρ` after display (8). Exactly the statement of
`CharTrivial1122.b_regroup_leaf`, PROVED. -/
private theorem b_regroup_k7q2 (hGRH : GRH) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → χ ≠ 1 → ∀ b : ℂ,
      ((χ.Odd ∧ b = deriv (DirichletCharacter.LFunction χ) 0 /
          DirichletCharacter.LFunction χ 0) ∨
        (χ.Even ∧ Tendsto (fun s => deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s - 1 / s) (𝓝[≠] 0) (𝓝 b))) →
      ∀ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1) →
      ‖b + ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤
        C * Real.log q := by
  obtain ⟨C, hC, hloc⟩ := local_expansion_one_k7q2 hGRH
  refine ⟨13 + C, by linarith, ?_⟩
  intro q _ χ hχ hne b hb Z hZ
  have hq1 : q ≠ 1 := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.modulus_ne_one hne
  have hq2 : 2 ≤ q := by have := NeZero.ne q; omega
  have hi : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have hine : χ⁻¹ ≠ 1 := inv_ne_one.mpr hne
  -- the reflected zero set
  set W : Finset ℂ := Z.image (fun ρ => 1 - ρ) with hWdef
  have hW : ∀ ρ : ℂ, ρ ∈ W ↔ DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1 := by
    intro ρ'
    rw [hWdef, Finset.mem_image]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨hz, h0, h1, him⟩ := (hZ ρ).1 hρ
      refine ⟨(zero_reflection_k7q2 χ hχ h0 h1).2 hz, ?_, ?_, ?_⟩
      · simp only [Complex.sub_re, Complex.one_re]; linarith
      · simp only [Complex.sub_re, Complex.one_re]; linarith
      · simpa only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] using him
    · rintro ⟨hz, h0, h1, him⟩
      have h0' : 0 < (1 - ρ').re := by simp only [Complex.sub_re, Complex.one_re]; linarith
      have h1' : (1 - ρ').re < 1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
      refine ⟨1 - ρ', (hZ _).2 ⟨?_, h0', h1', ?_⟩, sub_sub_cancel 1 ρ'⟩
      · rw [← zero_reflection_k7q2 χ hχ h0' h1', sub_sub_cancel]; exact hz
      · simpa only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] using him
  have hsum : ∑ ρ ∈ W, (analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) ρ : ℂ) /
      (1 - ρ) = ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ := by
    rw [hWdef, Finset.sum_image (fun x _ y _ h => by simpa using h)]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨-, h0, h1, -⟩ := (hZ ρ).1 hρ
    rw [sub_sub_cancel]
    unfold analyticOrderNatAt
    rw [order_reflection_k7q2 χ hχ h0 h1]
  have hloc' := hloc q χ⁻¹ hi hine W hW
  rw [hsum, LeanLab.HelfgottMajor.Conjugate669.logDeriv_inv_one χ hne] at hloc'
  have hbv := b_eq_closed_form_k7q2 χ hχ hne b hb
  rw [logDeriv_apply] at hbv
  set K : ℝ := Real.log (2 * π / q) + Real.eulerMascheroniConstant with hK
  set S : ℂ := ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ
  set D : ℂ := (starRingEnd ℂ) (deriv (DirichletCharacter.LFunction χ) 1 /
    DirichletCharacter.LFunction χ 1)
  have he : b + S = (K : ℂ) - (D - S) := by rw [hbv]; ring
  have hKn : ‖(K : ℂ)‖ ≤ 13 * Real.log q := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_closed_const_le_k7q2 hq2
  rw [he]
  calc ‖(K : ℂ) - (D - S)‖ ≤ ‖(K : ℂ)‖ + ‖D - S‖ := norm_sub_le _ _
    _ ≤ 13 * Real.log q + C * Real.log q := add_le_add hKn hloc'
    _ = (13 + C) * Real.log q := by ring

private theorem one_le_mult_k7q2 {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {ρ : ℂ}
    (hρ : ψ.LFunction ρ = 0) : 1 ≤ analyticOrderNatAt ψ.LFunction ρ := by
  have hent : AnalyticOnNhd ℂ ψ.LFunction Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hψ).analyticAt z
  have h2 : analyticOrderAt ψ.LFunction 2 ≠ ⊤ := by
    rw [(hent 2 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num))]
    simp
  have htop : analyticOrderAt ψ.LFunction ρ ≠ ⊤ :=
    hent.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ ρ) h2
  have h0 : analyticOrderAt ψ.LFunction ρ ≠ 0 := by
    rw [ne_eq, analyticOrderAt_eq_zero]
    push Not
    exact ⟨hent ρ (Set.mem_univ _), hρ⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [analyticOrderNatAt, ← hn, ENat.toNat_natCast]
  rw [← hn] at h0
  exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h0)

/-- Davenport chapter 16 page 102 display (3), in the form of a window count: for `ψ ≠ 1` mod
`q`, the zeros of `L(s, ψ)` in the open critical strip with `|γ - c| ≤ 1` form a finite set
of at most `A log (q (|c| + 2))` elements, `A` absolute. From the multiplicity count
`BhowmikGrimmelt2026.zero_window_count_full508` and `one_le_mult_k7q2`. -/
private theorem window_count_k7q2 (hGRH : GRH) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
    ψ ≠ 1 → ∀ c : ℝ,
      ∃ hf : {ρ : ℂ | ψ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - c| ≤ 1}.Finite,
        (hf.toFinset.card : ℝ) ≤ A * Real.log ((q : ℝ) * (|c| + 2)) := by
  obtain ⟨A, hA0, hA⟩ := zero_window_count_line_k7q2
  refine ⟨A, hA0, fun q _ ψ hψ c => ?_⟩
  set S := {ρ : ℂ | ψ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - c| ≤ 1} with hS
  have hcard : ∀ W : Finset ℂ, (↑W : Set ℂ) ⊆ S →
      (W.card : ℝ) ≤ A * Real.log ((q : ℝ) * (|c| + 2)) := by
    intro W hW
    have hsum := hA q ψ c W (fun ρ hρ => by
      obtain ⟨hz, h0, h1, him⟩ := hW hρ
      exact ⟨hz, hGRH q ψ ρ hz h0 h1, him⟩)
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro ρ hρ
    have h1 := one_le_mult_k7q2 hψ (hW hρ).1
    have h2 : (1 : ℝ) ≤ (analyticOrderNatAt ψ.LFunction ρ : ℝ) := Nat.one_le_cast.mpr h1
    simpa using h2
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨W, hWS, hWc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌈A * Real.log ((q : ℝ) * (|c| + 2))⌉₊ + 1)
    have h1 := hcard W hWS
    rw [hWc] at h1
    push_cast at h1
    have := Nat.le_ceil (A * Real.log ((q : ℝ) * (|c| + 2)))
    linarith
  exact ⟨hfin, hcard _ (by simp)⟩

/-- elementary: for `q ≥ 1`, `T ≥ 5` and `0 ≤ u ≤ T + 4`, `log (q u) ≤ 2 log (q T)`, and
`1 ≤ log (q T)`. -/
private theorem log_qT_facts_k7q2 {q : ℕ} [NeZero q] {T : ℝ} (hT : 5 ≤ T) :
    1 ≤ Real.log ((q : ℝ) * T) ∧ ∀ u : ℝ, 0 < u → u ≤ T + 4 →
      Real.log ((q : ℝ) * u) ≤ 2 * Real.log ((q : ℝ) * T) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  refine ⟨?_, fun u hu hu4 => ?_⟩
  · rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith
  · rw [← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    have e : ((q : ℝ) * T) ^ (2 : ℝ) = (q * T) ^ 2 := by norm_cast
    rw [e]
    have hT4 : T + 4 ≤ T ^ 2 := by nlinarith
    have : u ≤ T ^ 2 := by linarith
    have hqq : (q : ℝ) ≤ q ^ 2 := by nlinarith
    calc (q : ℝ) * u ≤ q * T ^ 2 := by gcongr
      _ ≤ q ^ 2 * T ^ 2 := by gcongr
      _ = (q * T) ^ 2 := by ring

/-- Davenport chapter 17 page 108 with chapter 16 page 102 display (3): for `ψ ≠ 1` mod `q`
and `T ≥ 5`, the absolute ordinates `|γ|` of the zeros `ρ` of `L(s, ψ)` in the open critical
strip with `||γ| - (T + 1/2)| ≤ 83/50` lie in a finite set of at most `8 A log (qT)` reals,
`A` absolute. Four windows of `window_count1122`. -/
private theorem near_ordinates_k7q2 (hGRH : GRH) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → ∀ T : ℝ, 5 ≤ T → ∃ F : Finset ℝ,
      (F.card : ℝ) ≤ 8 * A * Real.log ((q : ℝ) * T) ∧
      ∀ ρ : ℂ, ψ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        |(|ρ.im|) - (T + 1 / 2)| ≤ 83 / 50 → |ρ.im| ∈ F := by
  classical
  obtain ⟨A, hA0, hW⟩ := window_count_k7q2 hGRH
  refine ⟨A, hA0, fun q _ ψ hψ T hT => ?_⟩
  obtain ⟨hℓ1, hℓu⟩ := log_qT_facts_k7q2 (q := q) hT
  obtain ⟨f1, b1⟩ := hW q ψ hψ (T + 1 / 2 - 4 / 5)
  obtain ⟨f2, b2⟩ := hW q ψ hψ (T + 1 / 2 + 4 / 5)
  obtain ⟨f3, b3⟩ := hW q ψ hψ (-(T + 1 / 2 - 4 / 5))
  obtain ⟨f4, b4⟩ := hW q ψ hψ (-(T + 1 / 2 + 4 / 5))
  have hlc : ∀ c : ℝ, |c| ≤ T + 2 → A * Real.log ((q : ℝ) * (|c| + 2)) ≤
      A * (2 * Real.log ((q : ℝ) * T)) := fun c hc =>
    mul_le_mul_of_nonneg_left (hℓu _ (by positivity) (by linarith)) hA0
  have a1 : |T + 1 / 2 - 4 / 5| ≤ T + 2 := by rw [abs_le]; constructor <;> linarith
  have a2 : |T + 1 / 2 + 4 / 5| ≤ T + 2 := by rw [abs_le]; constructor <;> linarith
  have a3 : |-(T + 1 / 2 - 4 / 5)| ≤ T + 2 := by rw [abs_neg]; exact a1
  have a4 : |-(T + 1 / 2 + 4 / 5)| ≤ T + 2 := by rw [abs_neg]; exact a2
  refine ⟨(f1.toFinset ∪ f2.toFinset ∪ f3.toFinset ∪ f4.toFinset).image
    (fun ρ : ℂ => |ρ.im|), ?_, ?_⟩
  · have h1 := Finset.card_image_le (s := f1.toFinset ∪ f2.toFinset ∪ f3.toFinset ∪ f4.toFinset)
      (f := fun ρ : ℂ => |ρ.im|)
    have h2 := Finset.card_union_le (f1.toFinset ∪ f2.toFinset ∪ f3.toFinset) f4.toFinset
    have h3 := Finset.card_union_le (f1.toFinset ∪ f2.toFinset) f3.toFinset
    have h4 := Finset.card_union_le f1.toFinset f2.toFinset
    have h5 : ((((f1.toFinset ∪ f2.toFinset ∪ f3.toFinset ∪ f4.toFinset).image
        (fun ρ : ℂ => |ρ.im|)).card : ℕ) : ℝ) ≤
        (f1.toFinset.card : ℝ) + f2.toFinset.card + f3.toFinset.card + f4.toFinset.card := by
      exact_mod_cast h1.trans (h2.trans (by omega))
    linarith [b1.trans (hlc _ a1), b2.trans (hlc _ a2), b3.trans (hlc _ a3),
      b4.trans (hlc _ a4)]
  · intro ρ hz h0 h1 hρ
    rw [Finset.mem_image]
    refine ⟨ρ, ?_, rfl⟩
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [abs_le] at hρ
    rcases le_or_gt 0 ρ.im with hs | hs
    · rw [abs_of_nonneg hs] at hρ
      by_cases hc : ρ.im ≤ T + 1 / 2
      · left; left; left
        exact ⟨hz, h0, h1, by rw [abs_le]; constructor <;> linarith [hρ.1, hρ.2]⟩
      · left; left; right
        exact ⟨hz, h0, h1, by rw [abs_le]; constructor <;> linarith [hρ.1, hρ.2]⟩
    · rw [abs_of_neg hs] at hρ
      by_cases hc : -(T + 1 / 2) ≤ ρ.im
      · left; right
        exact ⟨hz, h0, h1, by rw [abs_le]; constructor <;> linarith [hρ.1, hρ.2]⟩
      · right
        exact ⟨hz, h0, h1, by rw [abs_le]; constructor <;> linarith [hρ.1, hρ.2]⟩

/-- Davenport chapter 19 page 116, the choice of a modified `T` by the lemma of §16, in the
half `1/2 ≤ σ ≤ 2`, following chapter 17 page 108: among the ordinates of the zeros near
height `T`, which number `O(log qT)` by chapter 16 page 102 display (3), there is a gap, so for
some `T'` in `[T, T + 1]` every zero is at distance `≫ (log qT)⁻¹` from `±T'`, and then by
chapter 16 page 102 display (4) each of the `O(log qT)` terms of the local expansion is
`O(log qT)`. One `T'` serves `χ` and `χ⁻¹` at both `T'` and `-T'`, for every nonprincipal
`χ` mod `q`, primitive or not, with an absolute constant. -/
private theorem char_good_height_right_k7q2 (hGRH : GRH) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ T : ℝ, 5 ≤ T → ∃ T' ∈ Set.Icc T (T + 1),
      ∀ ψ ∈ ({χ, χ⁻¹} : Set (DirichletCharacter ℂ q)), ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
        ∀ τ ∈ ({T', -T'} : Set ℝ), ψ.LFunction (σ + τ * I) ≠ 0 ∧
          ‖deriv ψ.LFunction (σ + τ * I) / ψ.LFunction (σ + τ * I)‖ ≤
            C * Real.log ((q : ℝ) * T) ^ 2 := by
  classical
  obtain ⟨A, hA0, hN⟩ := near_ordinates_k7q2 hGRH
  have hKW := LeanLab.HardyLittlewood1923.U1503.KW_pos
  have hlZ := LeanLab.HardyLittlewood1923.U1503.lZ_pos
  have hZ := LeanLab.PNTPort.DirichletZF.one_le_Z
  have hK1p : 0 ≤ Real.log (20 * LeanLab.PNTPort.DirichletZF.Z) + 2 := by
    have : 0 ≤ Real.log (20 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by linarith)
    linarith
  refine ⟨(LeanLab.HardyLittlewood1923.U1503.KW + 2 / LeanLab.HardyLittlewood1923.U1503.lZ + 32 * A / LeanLab.HardyLittlewood1923.U1503.lZ) * (Real.log (20 * LeanLab.PNTPort.DirichletZF.Z) + 2), by positivity,
    fun q _ χ hχ T hT => ?_⟩
  have hχi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨hℓ1, hℓu⟩ := log_qT_facts_k7q2 (q := q) hT
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log ((q : ℝ) * T) := ⟨_, rfl⟩
  rw [← hℓ] at hℓ1 hℓu ⊢
  obtain ⟨F1, hF1c, hF1⟩ := hN q χ hχ T hT
  obtain ⟨F2, hF2c, hF2⟩ := hN q χ⁻¹ hχi T hT
  rw [← hℓ] at hF1c hF2c
  have hGcard : ((F1 ∪ F2).card : ℝ) ≤ 16 * A * ℓ := by
    have h1 : ((F1 ∪ F2).card : ℝ) ≤ F1.card + F2.card := by
      exact_mod_cast Finset.card_union_le F1 F2
    linarith
  obtain ⟨T', hT'I, hfar⟩ := LeanLab.PNTPort.ZetaZeros.exists_far (F1 ∪ F2) T
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (2 * (((F1 ∪ F2).card : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hfar
  have hδpos : 0 < δ := by rw [hδ]; positivity
  refine ⟨T', hT'I, fun ψ hψ σ hσ τ hτ => ?_⟩
  have hψ1 : ψ ≠ 1 := by rcases hψ with rfl | rfl; exacts [hχ, hχi]
  have hmem : ∀ ρ : ℂ, ψ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |(|ρ.im|) - (T + 1 / 2)| ≤ 83 / 50 → |ρ.im| ∈ F1 ∪ F2 := by
    intro ρ hz h0 h1 hρ
    rcases hψ with rfl | rfl
    · exact Finset.mem_union_left _ (hF1 ρ hz h0 h1 hρ)
    · exact Finset.mem_union_right _ (hF2 ρ hz h0 h1 hρ)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ
  have hτabs : |τ| = T' := by
    rcases hτ with h | h
    · rw [h]; exact abs_of_nonneg (by linarith [hT'I.1])
    · rw [h, abs_neg]; exact abs_of_nonneg (by linarith [hT'I.1])
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = σ + τ * I := ⟨_, rfl⟩
  rw [← hs]
  have hsc : ‖s - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤ 29 / 20 * (7 / 10) := by
    have e : s - LeanLab.PNTPort.DirichletZF.U1482.cen τ = ((σ - 3 / 2 : ℝ) : ℂ) := by rw [hs, LeanLab.PNTPort.DirichletZF.U1482.cen]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have hfarρ : ∀ ρ : ℂ, ψ.LFunction ρ = 0 → ‖ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤ 29 / 20 * (4 / 5) →
      δ ≤ |τ - ρ.im| := by
    intro ρ hz hd
    have hre : |(ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ).re| ≤ ‖ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ := Complex.abs_re_le_norm _
    have him : |(ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ).im| ≤ ‖ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ := Complex.abs_im_le_norm _
    have ere : (ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ).re = ρ.re - 3 / 2 := by simp [LeanLab.PNTPort.DirichletZF.U1482.cen]
    have eim : (ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ).im = ρ.im - τ := by simp [LeanLab.PNTPort.DirichletZF.U1482.cen]
    rw [ere] at hre; rw [eim] at him
    have hre' := abs_le.mp (hre.trans hd)
    have hre1 : ρ.re < 1 := by
      by_contra hc; push Not at hc
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) hc hz
    have h3 := abs_abs_sub_abs_le ρ.im τ
    rw [hτabs] at h3
    have hnear : |(|ρ.im|) - (T + 1 / 2)| ≤ 83 / 50 := by
      have h4 := him.trans hd
      rw [abs_le] at h3 ⊢
      constructor <;> linarith [hT'I.1, hT'I.2, h3.1, h3.2]
    have hfa := hfar _ (hmem ρ hz (by linarith [hre'.1]) hre1 hnear)
    have h5 := abs_abs_sub_abs_le τ ρ.im
    rw [hτabs] at h5
    linarith
  have hsim : s.im = τ := by rw [hs]; simp
  have hne : ψ.LFunction s ≠ 0 := by
    intro hz
    have := hfarρ s hz (hsc.trans (by norm_num))
    rw [hsim, sub_self, abs_zero] at this
    linarith
  refine ⟨hne, ?_⟩
  have hd : ∀ ρ : ℂ, ψ.LFunction ρ = 0 → ‖ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤ 29 / 20 * (4 / 5) →
      δ ≤ ‖s - ρ‖ := by
    intro ρ hz hdd
    have h1 := hfarρ ρ hz hdd
    have h2 : |(s - ρ).im| ≤ ‖s - ρ‖ := Complex.abs_im_le_norm _
    have e : (s - ρ).im = τ - ρ.im := by rw [Complex.sub_im, hsim]
    rw [e] at h2; linarith
  have hb' := LeanLab.HardyLittlewood1923.U1503.logDeriv_L_wide hψ1 τ hsc hne hδpos hd
  refine hb'.trans ?_
  have hlog1 : Real.log (20 * q * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z) ≤ (Real.log (20 * LeanLab.PNTPort.DirichletZF.Z) + 2) * ℓ := by
    have e : (20 : ℝ) * q * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z = (20 * LeanLab.PNTPort.DirichletZF.Z) * (q * (|τ| + 3)) := by ring
    have hZ0 : (0 : ℝ) < 20 * LeanLab.PNTPort.DirichletZF.Z := by linarith
    rw [e, Real.log_mul hZ0.ne' (by positivity)]
    have h1 : Real.log ((q : ℝ) * (|τ| + 3)) ≤ 2 * ℓ :=
      hℓu _ (by positivity) (by rw [hτabs]; linarith [hT'I.2])
    have h0 : 0 ≤ Real.log (20 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by linarith)
    nlinarith
  have hinv : 1 / (LeanLab.HardyLittlewood1923.U1503.lZ * δ) = 2 * (((F1 ∪ F2).card : ℝ) + 1) / LeanLab.HardyLittlewood1923.U1503.lZ := by
    rw [hδ, mul_one_div, one_div_div]
  have hfac : LeanLab.HardyLittlewood1923.U1503.KW + 1 / (LeanLab.HardyLittlewood1923.U1503.lZ * δ) ≤ (LeanLab.HardyLittlewood1923.U1503.KW + 2 / LeanLab.HardyLittlewood1923.U1503.lZ + 32 * A / LeanLab.HardyLittlewood1923.U1503.lZ) * ℓ := by
    rw [hinv]
    have e1 : 2 * (((F1 ∪ F2).card : ℝ) + 1) / LeanLab.HardyLittlewood1923.U1503.lZ =
        2 / LeanLab.HardyLittlewood1923.U1503.lZ + 2 * ((F1 ∪ F2).card : ℝ) / LeanLab.HardyLittlewood1923.U1503.lZ := by ring
    rw [e1]
    have h2 : 2 * ((F1 ∪ F2).card : ℝ) / LeanLab.HardyLittlewood1923.U1503.lZ ≤ 32 * A / LeanLab.HardyLittlewood1923.U1503.lZ * ℓ := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hlZ.le
      linarith
    have h3 : LeanLab.HardyLittlewood1923.U1503.KW + 2 / LeanLab.HardyLittlewood1923.U1503.lZ ≤ (LeanLab.HardyLittlewood1923.U1503.KW + 2 / LeanLab.HardyLittlewood1923.U1503.lZ) * ℓ := by
      have : 0 ≤ LeanLab.HardyLittlewood1923.U1503.KW + 2 / LeanLab.HardyLittlewood1923.U1503.lZ := by positivity
      nlinarith
    have e2 : (LeanLab.HardyLittlewood1923.U1503.KW + 2 / LeanLab.HardyLittlewood1923.U1503.lZ + 32 * A / LeanLab.HardyLittlewood1923.U1503.lZ) * ℓ = (LeanLab.HardyLittlewood1923.U1503.KW + 2 / LeanLab.HardyLittlewood1923.U1503.lZ) * ℓ + 32 * A / LeanLab.HardyLittlewood1923.U1503.lZ * ℓ := by
      ring
    rw [e2]; linarith
  have hfac0 : 0 ≤ LeanLab.HardyLittlewood1923.U1503.KW + 1 / (LeanLab.HardyLittlewood1923.U1503.lZ * δ) := by positivity
  have hlog0 : 0 ≤ Real.log (20 * q * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by
    have h3 : (1 : ℝ) ≤ |τ| + 3 := by linarith [abs_nonneg τ]
    have h20 : (1 : ℝ) ≤ 20 * q := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h20 h3) hZ)
  have hℓ0 : 0 ≤ ℓ := by linarith
  calc (LeanLab.HardyLittlewood1923.U1503.KW + 1 / (LeanLab.HardyLittlewood1923.U1503.lZ * δ)) * Real.log (20 * q * (|τ| + 3) * LeanLab.PNTPort.DirichletZF.Z)
      ≤ ((LeanLab.HardyLittlewood1923.U1503.KW + 2 / LeanLab.HardyLittlewood1923.U1503.lZ + 32 * A / LeanLab.HardyLittlewood1923.U1503.lZ) * ℓ) * ((Real.log (20 * LeanLab.PNTPort.DirichletZF.Z) + 2) * ℓ) :=
        mul_le_mul hfac hlog1 hlog0 (by positivity)
    _ = (LeanLab.HardyLittlewood1923.U1503.KW + 2 / LeanLab.HardyLittlewood1923.U1503.lZ + 32 * A / LeanLab.HardyLittlewood1923.U1503.lZ) * (Real.log (20 * LeanLab.PNTPort.DirichletZF.Z) + 2) * ℓ ^ 2 := by ring

/-- **Good heights for primitive characters, uniform in `q`.** Davenport chapter 19 page 116:
"In the choice of a modified value of T, we have to appeal to the lemma of §16 instead of that
of §15, and accordingly we get L'/L(σ ± iT, χ) = O(log² qT)", here on `-1/2 ≤ σ ≤ 2`. There
is an absolute `C > 0` such that for every `q`, every primitive `χ` mod `q` and every `T ≥ 5`,
some `T'` in `[T, T + 1]` has `L(σ ± iT', χ) ≠ 0` and `‖L'/L(σ ± iT', χ)‖ ≤ C log² (qT)` for all
`σ` in `[-1/2, 2]`. The case `q = 1` is `good_height_pm`; for `q ≠ 1` the half `σ ≥ 1/2` is
`char_good_height_right_k7q2 hGRH` and the half `σ < 1/2` follows from it for `χ⁻¹` at `1 - s` by the
functional equation, Davenport chapter 9, and Stirling, chapter 10. -/
private theorem char_good_height_pm_k7q2 (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T : ℝ, 5 ≤ T → ∃ T' ∈ Set.Icc T (T + 1),
      ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ τ ∈ ({T', -T'} : Set ℝ),
        χ.LFunction (σ + τ * I) ≠ 0 ∧
        ‖deriv χ.LFunction (σ + τ * I) / χ.LFunction (σ + τ * I)‖ ≤
          C * Real.log ((q : ℝ) * T) ^ 2 := by
  obtain ⟨Cz, hCz, hz⟩ := LeanLab.PNTPort.ExplicitPsi1.good_height_pm
  obtain ⟨CR, hCR, hR⟩ := char_good_height_right_k7q2 hGRH
  obtain ⟨CG, hCG, hGm⟩ := LeanLab.Linnik.ExplicitFormula.logDeriv_gf_strip
  refine ⟨Cz + CR + 1 + 4 * CG, by positivity, fun q _ χ hχ T hT => ?_⟩
  rcases eq_or_ne q 1 with rfl | hq
  · -- `q = 1`: the zeta function
    obtain ⟨T', hT', hb⟩ := hz T hT
    refine ⟨T', hT', fun σ hσ τ hτ => ?_⟩
    obtain ⟨hne, hle⟩ := hb σ hσ τ hτ
    rw [DirichletCharacter.LFunction_modOne_eq]
    refine ⟨hne, hle.trans ?_⟩
    rw [Nat.cast_one, one_mul]
    have h0 : 0 ≤ Real.log T ^ 2 := sq_nonneg _
    nlinarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨hℓ1, hℓu⟩ := log_qT_facts_k7q2 (q := q) hT
  set ℓ := Real.log ((q : ℝ) * T) with hℓ
  have hℓ2 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hχ1 : χ ≠ 1 := LeanLab.Linnik.ExplicitFormula.ne_one_of_primitive hχ hq
  obtain ⟨T', hT'I, hb⟩ := hR q χ hχ1 T hT
  refine ⟨T', hT'I, fun σ hσ τ hτ => ?_⟩
  have hL2 : 1 ≤ ℓ ^ 2 := by nlinarith
  have hτabs : |τ| = T' := by
    rcases hτ with rfl | rfl
    · exact abs_of_nonneg (by linarith [hT'I.1])
    · rw [abs_neg]; exact abs_of_nonneg (by linarith [hT'I.1])
  have hτ1 : 2 ≤ |τ| := by rw [hτabs]; linarith [hT'I.1]
  have hτT : |τ| ≤ T + 1 := by rw [hτabs]; exact hT'I.2
  have htau : Real.log (|τ| + 2) ≤ 2 * ℓ ^ 2 := by
    have h1 : Real.log (|τ| + 2) ≤ Real.log ((q : ℝ) * (|τ| + 2)) :=
      Real.log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) hq1)
    have h2 := hℓu (|τ| + 2) (by positivity) (by linarith)
    linarith
  by_cases hσ2 : 1 / 2 ≤ σ
  · obtain ⟨hne, hle⟩ := hb χ (by simp) σ ⟨hσ2, hσ.2⟩ τ hτ
    refine ⟨hne, hle.trans ?_⟩
    have : 0 ≤ (Cz + 1 + 4 * CG) * ℓ ^ 2 := by positivity
    nlinarith
  · push Not at hσ2
    set s : ℂ := σ + τ * I with hs
    have hre : s.re = σ := by simp [hs]
    have him : s.im = τ := by simp [hs]
    have h1s : 1 - s = ((1 - σ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I := by rw [hs]; push_cast; ring
    have hτ' : -τ ∈ ({T', -T'} : Set ℝ) := by
      rcases hτ with rfl | rfl
      · right; rfl
      · left; simp
    obtain ⟨hne', hle'⟩ := hb χ⁻¹ (by simp) (1 - σ) ⟨by linarith, by linarith [hσ.1]⟩ (-τ) hτ'
    rw [← h1s] at hne' hle'
    have himne : s.im ≠ 0 := by rw [him]; intro h0; rw [h0, abs_zero] at hτ1; linarith
    obtain ⟨hne, heq⟩ := LeanLab.Linnik.ExplicitFormula.logDeriv_fe_strip hχ (by rw [hre]; exact hσ2.le) himne hne'
    refine ⟨hne, ?_⟩
    rw [heq]
    have hg1 : ‖logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - s)‖ ≤
        CG * (2 * ℓ ^ 2) := by
      rw [h1s]
      refine (hGm q χ⁻¹ (1 - σ) (-τ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
        (by rw [abs_neg]; exact hτ1)).trans ?_
      rw [abs_neg]
      exact mul_le_mul_of_nonneg_left htau hCG
    have hg2 : ‖logDeriv (DirichletCharacter.gammaFactor χ) s‖ ≤ CG * (2 * ℓ ^ 2) :=
      (hGm q χ σ τ ⟨hσ.1, by linarith⟩ hτ1).trans (mul_le_mul_of_nonneg_left htau hCG)
    have hlogq : ‖(-(Real.log q : ℂ))‖ ≤ 1 * ℓ ^ 2 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_natCast_nonneg q)]
      have : Real.log q ≤ ℓ := Real.log_le_log (by positivity)
        (le_mul_of_one_le_right (by positivity) (by linarith))
      linarith
    have hfin : (1 * ℓ ^ 2 + CG * (2 * ℓ ^ 2) + CG * (2 * ℓ ^ 2)) + CR * ℓ ^ 2 ≤
        (Cz + CR + 1 + 4 * CG) * ℓ ^ 2 := by
      have : 0 ≤ Cz * ℓ ^ 2 := by positivity
      nlinarith
    refine le_trans ?_ hfin
    calc _ ≤ ‖-(Real.log q : ℂ) - logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - s)
            - logDeriv (DirichletCharacter.gammaFactor χ) s‖ +
          ‖deriv (χ⁻¹).LFunction (1 - s) / (χ⁻¹).LFunction (1 - s)‖ := norm_sub_le _ _
      _ ≤ (‖-(Real.log q : ℂ)‖ + ‖logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - s)‖ +
            ‖logDeriv (DirichletCharacter.gammaFactor χ) s‖) +
          ‖deriv (χ⁻¹).LFunction (1 - s) / (χ⁻¹).LFunction (1 - s)‖ := by
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ (1 * ℓ ^ 2 + CG * (2 * ℓ ^ 2) + CG * (2 * ℓ ^ 2)) + CR * ℓ ^ 2 := by gcongr


/-- For `T ≥ 2`, use the good height from `char_good_height_pm_k7q2` at `max T 5`. -/
private theorem good_height_ge_two_k7q2 (hGRH : GRH) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 4 ∧ 5 ≤ T' ∧
      ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ τ ∈ ({T', -T'} : Set ℝ),
        χ.LFunction (σ + τ * I) ≠ 0 ∧
        ‖deriv χ.LFunction (σ + τ * I) / χ.LFunction (σ + τ * I)‖ ≤
          C * Real.log ((q : ℝ) * max T 5) ^ 2 := by
  obtain ⟨C, hC, hG⟩ := char_good_height_pm_k7q2 hGRH
  refine ⟨C, hC, fun q _ χ hχ T hT => ?_⟩
  obtain ⟨T', ⟨h1, h2⟩, hb⟩ := hG q χ hχ (max T 5) (le_max_right _ _)
  refine ⟨T', (le_max_left _ _).trans h1, ?_, (le_max_right _ _).trans h1, hb⟩
  rcases le_total T 5 with h | h
  · rw [max_eq_right h] at h2; linarith
  · rw [max_eq_left h] at h2; linarith

private lemma term_le_k7q2 {f : ℂ → ℂ} {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) {ρ : ℂ}
    (hre : ρ.re < 1) (him : T ≤ |ρ.im|) :
    ‖(analyticOrderNatAt f ρ : ℂ) * (n : ℂ) ^ ρ / ρ‖ ≤
      (analyticOrderNatAt f ρ : ℝ) * ((n : ℝ) / T) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow : ‖(n : ℂ) ^ ρ‖ ≤ n := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    calc (n : ℝ) ^ ρ.re ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hre.le
      _ = n := Real.rpow_one _
  have hρ : T ≤ ‖ρ‖ := him.trans (Complex.abs_im_le_norm ρ)
  have hρ0 : 0 < ‖ρ‖ := lt_of_lt_of_le hT hρ
  rw [norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ hρ0]
  have hm : (0 : ℝ) ≤ (analyticOrderNatAt f ρ : ℝ) := Nat.cast_nonneg _
  calc (analyticOrderNatAt f ρ : ℝ) * ‖(n : ℂ) ^ ρ‖ ≤ (analyticOrderNatAt f ρ : ℝ) * n :=
        mul_le_mul_of_nonneg_left hpow hm
    _ = (analyticOrderNatAt f ρ : ℝ) * ((n : ℝ) / T) * T := by field_simp
    _ ≤ (analyticOrderNatAt f ρ : ℝ) * ((n : ℝ) / T) * ‖ρ‖ :=
        mul_le_mul_of_nonneg_left hρ (by positivity)

/-- Davenport, Multiplicative Number Theory, second edition, ch. 19 p. 117, passing from the
modified height `T'` back to `T`: by ch. 16 display (3), p. 102, the zeros with
`T ≤ |γ| < T'`, `T' ≤ T + 4`, counted with multiplicity, are `O(log qT)` in number, and each
term satisfies `|n^ρ/ρ| ≤ n/T`. PROVED from the multiplicity window count
`BhowmikGrimmelt2026.zero_window_count_full508` over four unit windows. -/
private theorem window_switch_k7q2 (hGRH : GRH) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 → ∀ T T' : ℝ, 2 ≤ T → T ≤ T' →
      T' ≤ T + 4 → ∀ n : ℕ, 2 ≤ n → ∀ W : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ W ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T ≤ |ρ.im| ∧ |ρ.im| < T') →
      ‖∑ ρ ∈ W, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (n : ℂ) ^ ρ / ρ‖ ≤ A * ((n : ℝ) / T * Real.log ((q : ℝ) * T)) := by
  obtain ⟨A0, hA0, hA⟩ := zero_window_count_line_k7q2
  refine ⟨8 * A0, by positivity, ?_⟩
  intro q _ χ _ hne T T' hT hTT' hT' n hn W hW
  set f := DirichletCharacter.LFunction χ
  have hq2 : 2 ≤ q := by
    have h1 := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.modulus_ne_one hne
    have := NeZero.ne q
    omega
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- the window bound in the form needed
  have hlog : ∀ t : ℝ, |t| ≤ T + 3 → Real.log ((q : ℝ) * (|t| + 2)) ≤ 2 * Real.log ((q : ℝ) * T) := by
    intro t ht
    have h4 : (4 : ℝ) ≤ q * T := by nlinarith
    have hlq : Real.log 4 ≤ Real.log ((q : ℝ) * T) := Real.log_le_log (by norm_num) h4
    have hl4 : (1 : ℝ) < Real.log 4 := by
      have := Real.log_two_gt_d9
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have hle : (q : ℝ) * (|t| + 2) ≤ ((q : ℝ) * T) ^ 2 := by nlinarith [abs_nonneg t]
    calc Real.log ((q : ℝ) * (|t| + 2)) ≤ Real.log (((q : ℝ) * T) ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * Real.log ((q : ℝ) * T) := by rw [Real.log_pow]; norm_num
  have hcount : ∀ t : ℝ, |t| ≤ T + 3 → ∀ S ⊆ W, (∀ ρ ∈ S, |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℝ) ≤ 2 * A0 * Real.log ((q : ℝ) * T) := by
    intro t ht S hS hSt
    have h := hA q χ t S fun ρ hρ => by
      obtain ⟨hz, h0, h1, -, -⟩ := (hW ρ).1 (hS hρ)
      exact ⟨hz, hGRH q χ ρ hz h0 h1, hSt ρ hρ⟩
    calc _ ≤ A0 * Real.log ((q : ℝ) * (|t| + 2)) := h
      _ ≤ A0 * (2 * Real.log ((q : ℝ) * T)) := mul_le_mul_of_nonneg_left (hlog t ht) hA0
      _ = _ := by ring
  -- four windows
  classical
  let P1 : ℂ → Prop := fun ρ => 0 ≤ ρ.im
  let P2 : ℂ → Prop := fun ρ => |ρ.im| ≤ T + 2
  have hsplit : ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ) =
      ∑ ρ ∈ (W.filter P1).filter P2, (analyticOrderNatAt f ρ : ℝ) +
      ∑ ρ ∈ (W.filter P1).filter (fun ρ => ¬ P2 ρ), (analyticOrderNatAt f ρ : ℝ) +
      (∑ ρ ∈ (W.filter (fun ρ => ¬ P1 ρ)).filter P2, (analyticOrderNatAt f ρ : ℝ) +
      ∑ ρ ∈ (W.filter (fun ρ => ¬ P1 ρ)).filter (fun ρ => ¬ P2 ρ),
        (analyticOrderNatAt f ρ : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have hmem : ∀ ρ ∈ W, T ≤ |ρ.im| ∧ |ρ.im| < T + 4 := fun ρ hρ => by
    obtain ⟨-, -, -, h1, h2⟩ := (hW ρ).1 hρ
    exact ⟨h1, by linarith⟩
  have sub1 : ∀ (Q R : ℂ → Prop) [DecidablePred Q] [DecidablePred R],
      (W.filter Q).filter R ⊆ W := fun Q R _ _ ρ h =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
  have w1 := hcount (T + 1) (by rw [abs_of_pos (by linarith)]; linarith) _ (sub1 P1 P2)
    fun ρ hρ => by
      simp only [Finset.mem_filter, P1, P2] at hρ
      obtain ⟨⟨hρW, hp⟩, hq'⟩ := hρ
      have := hmem ρ hρW
      rw [abs_of_nonneg hp] at this hq'
      rw [abs_le]; constructor <;> linarith
  have w2 := hcount (T + 3) (by rw [abs_of_pos (by linarith)]) _ (sub1 P1 (fun ρ => ¬ P2 ρ))
    fun ρ hρ => by
      simp only [Finset.mem_filter, P1, P2, not_le] at hρ
      obtain ⟨⟨hρW, hp⟩, hq'⟩ := hρ
      have := hmem ρ hρW
      rw [abs_of_nonneg hp] at this hq'
      rw [abs_le]; constructor <;> linarith
  have w3 := hcount (-(T + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) _
    (sub1 (fun ρ => ¬ P1 ρ) P2)
    fun ρ hρ => by
      simp only [Finset.mem_filter, P1, P2, not_le] at hρ
      obtain ⟨⟨hρW, hp⟩, hq'⟩ := hρ
      have := hmem ρ hρW
      rw [abs_of_neg hp] at this hq'
      rw [abs_le]; constructor <;> linarith
  have w4 := hcount (-(T + 3)) (by rw [abs_neg, abs_of_pos (by linarith)]) _
    (sub1 (fun ρ => ¬ P1 ρ) (fun ρ => ¬ P2 ρ))
    fun ρ hρ => by
      simp only [Finset.mem_filter, P1, P2, not_le] at hρ
      obtain ⟨⟨hρW, hp⟩, hq'⟩ := hρ
      have := hmem ρ hρW
      rw [abs_of_neg hp] at this hq'
      rw [abs_le]; constructor <;> linarith
  have htot : ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ) ≤ 8 * A0 * Real.log ((q : ℝ) * T) := by
    rw [hsplit]; linarith
  have hterm : ∀ ρ ∈ W, ‖(analyticOrderNatAt f ρ : ℂ) * (n : ℂ) ^ ρ / ρ‖ ≤
      (analyticOrderNatAt f ρ : ℝ) * ((n : ℝ) / T) := fun ρ hρ => by
    obtain ⟨-, -, h1, h2, -⟩ := (hW ρ).1 hρ
    exact term_le_k7q2 hn hT0 h1 h2
  calc _ ≤ ∑ ρ ∈ W, ‖(analyticOrderNatAt f ρ : ℂ) * (n : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ) * ((n : ℝ) / T) := Finset.sum_le_sum hterm
    _ = (∑ ρ ∈ W, (analyticOrderNatAt f ρ : ℝ)) * ((n : ℝ) / T) := by rw [Finset.sum_mul]
    _ ≤ 8 * A0 * Real.log ((q : ℝ) * T) * ((n : ℝ) / T) :=
        mul_le_mul_of_nonneg_right htot (by positivity)
    _ = _ := by ring


/-! ## Elementary helpers -/

/-- A good height for every `T ≥ 2`: apply `good_height` at `max T 5`. -/

private theorem trivSum_bound_k7q2 {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 2 ≤ n) :
    |(if χ.Even then -(1 / 2) * Real.log (1 - ((n : ℝ)⁻¹) ^ 2) else (1 / 2) * (Real.log (1 + (n : ℝ)⁻¹) - Real.log (1 - (n : ℝ)⁻¹)))| ≤ 1 := by
  have hx : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hx2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / ((n : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  obtain ⟨⟨e0, e1⟩, ⟨o0, o1⟩⟩ := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.trivial_sum_le hx
  split_ifs
  · rw [abs_of_nonneg e0]; linarith
  · rw [abs_of_nonneg o0]; linarith

/-- `zeroLog` lies in `[0, log n]`. -/
private theorem zeroLog_bound_k7q2 {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 2 ≤ n) :
    |(if χ.Even then Real.log n else 0)| ≤ Real.log n := by
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  split_ifs
  · rw [abs_of_nonneg hl]
  · simpa using hl

/-- The constant `b(χ)` exists for every primitive `χ ≠ 1`. -/
private theorem exists_isB_k7q2 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) : ∃ b : ℂ, ((χ.Odd ∧ b = deriv (DirichletCharacter.LFunction χ) 0 /
          DirichletCharacter.LFunction χ 0) ∨
        (χ.Even ∧ Tendsto (fun s => deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s - 1 / s) (𝓝[≠] 0) (𝓝 b))) := by
  rcases χ.even_or_odd with he | ho
  · obtain ⟨b, hb⟩ := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.exists_b_even hprim hχ he
    exact ⟨b, Or.inr ⟨he, hb⟩⟩
  · exact ⟨_, Or.inl ⟨ho, rfl⟩⟩

/-! ## The assembly -/

set_option maxHeartbeats 1000000 in
/-- PROVED: `contour_good_height_leaf`, `good_height`, `window_switch`
and `b_regroup_k7q2 hGRH` are all PROVED. Davenport, Multiplicative Number
Theory, second edition, ch. 19 p. 117 display (4) with the error (6) at an integer `x = n`,
and p. 118 for `b(χ)`: the half weighted integer character sum plus the zero sum up to height
`T` minus the low reciprocal sum is `O(n/T log² qnT + log q + log n)`, uniformly. This is the
statement of `BhowmikGrimmelt2026.davenport_integer_half_formula592` with `mult χ ρ` unfolded. -/
private theorem davenport_half_formula_k7q2 (hGRH : GRH) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      ∀ n : ℕ, 2 ≤ n →
      ‖((∑ m ∈ Finset.range n,
          (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
          (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) +
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤
        D * ((n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 +
          Real.log q + Real.log n) := by
  obtain ⟨CP, hCP, hP⟩ := LeanLab.PNTPort.ExplicitPsi1.CharPerronHalf1122.char_perron_half1122
  obtain ⟨CG, hCG, hG⟩ := good_height_ge_two_k7q2 hGRH
  obtain ⟨DC, hDC, hC⟩ := LeanLab.PNTPort.ExplicitPsi1.CharContour1122.contour_bound
  obtain ⟨AW, hAW, hW⟩ := window_switch_k7q2 hGRH
  obtain ⟨Cb, hCb, hB⟩ := b_regroup_k7q2 hGRH
  set a1 : ℝ := CP + DC * (4 * CG + 1) + AW with ha1
  set a2 : ℝ := Cb + DC with ha2
  set a3 : ℝ := CP + 3 * DC + 3 with ha3
  refine ⟨a1 + a2 + a3, by rw [ha1, ha2, ha3]; positivity, ?_⟩
  intro q _ χ hprim hχ T hT Z hZ n hn
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hnpos : 0 < n := by omega
  have hT0 : 0 < T := by linarith
  -- real facts
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log n := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
    linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  set L : ℝ := Real.log ((q : ℝ) * n * T) with hL
  have hqT2 : 2 ≤ (q : ℝ) * T := by nlinarith
  have hqnT' : (q : ℝ) * n * T = (n : ℝ) * ((q : ℝ) * T) := by ring
  have hqnT : 4 ≤ (q : ℝ) * n * T := by rw [hqnT']; nlinarith
  have hnqnT : (n : ℝ) ≤ (q : ℝ) * n * T := by rw [hqnT']; nlinarith
  have hqTqnT : (q : ℝ) * T ≤ (q : ℝ) * n * T := by rw [hqnT']; nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL]
    have h4 : Real.log 4 ≤ Real.log ((q : ℝ) * n * T) := Real.log_le_log (by norm_num) hqnT
    have : (1 : ℝ) < Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9; push_cast; linarith
    linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hnL : Real.log n ≤ L := by
    rw [hL]; exact Real.log_le_log (by linarith) hnqnT
  have hqTL : Real.log ((q : ℝ) * T) ≤ L := by
    rw [hL]; exact Real.log_le_log (by positivity) hqTqnT
  have hqT0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by linarith)
  have hmaxL : Real.log ((q : ℝ) * max T 5) ≤ 2 * L := by
    have hm : max T 5 ≤ 3 * T := max_le (by linarith) (by linarith)
    have hm' : (q : ℝ) * max T 5 ≤ (q : ℝ) * (3 * T) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h3 : Real.log ((q : ℝ) * max T 5) ≤ Real.log (3 * ((q : ℝ) * n * T)) :=
      Real.log_le_log (mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) (le_max_right T 5)))
        (by have := hqTqnT; linarith)
    rw [Real.log_mul (x := 3) (y := (q : ℝ) * n * T) (by norm_num) (by positivity)] at h3
    have : Real.log 3 ≤ Real.log ((q : ℝ) * n * T) := Real.log_le_log (by norm_num) (by linarith)
    rw [hL]; linarith
  have hmax0 : 0 ≤ Real.log ((q : ℝ) * max T 5) := by
    have h5 : (5 : ℝ) ≤ max T 5 := le_max_right T 5
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
  have hK : CG * Real.log ((q : ℝ) * max T 5) ^ 2 ≤ 4 * CG * L ^ 2 := by
    have : Real.log ((q : ℝ) * max T 5) ^ 2 ≤ (2 * L) ^ 2 := by
      exact pow_le_pow_left₀ hmax0 hmaxL 2
    nlinarith
  set X : ℝ := (n : ℝ) / T * L ^ 2 with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  -- the good height
  obtain ⟨T', hTT', hT'4, hT'5, hgood⟩ := hG q χ hprim T hT
  -- the zeros up to height `T'`
  have hfin : {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T'}.Finite := by
    refine (LeanLab.PNTPort.ExplicitPsi1.CharRect1122.charZeros_rect_finite χ hχ 1 T').subset ?_
    rintro ρ ⟨h0, hr0, hr1, hi⟩
    refine ⟨Complex.mem_reProdIm.mpr ⟨?_, ?_⟩, h0⟩
    · show ρ.re ∈ Set.uIcc (-1 / 2 : ℝ) 1
      rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith, hr1.le⟩
    · show ρ.im ∈ Set.uIcc (-T') T'
      rw [abs_lt] at hi
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨hi.1.le, hi.2.le⟩
  set Z' := hfin.toFinset with hZ'
  have hZ'mem : ∀ ρ : ℂ, ρ ∈ Z' ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T' := fun ρ => by
    rw [hZ', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  set W := Z'.filter (fun ρ => ¬ |ρ.im| < T) with hWdef
  have hWmem : ∀ ρ : ℂ, ρ ∈ W ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T ≤ |ρ.im| ∧ |ρ.im| < T' := fun ρ => by
    rw [hWdef, Finset.mem_filter, hZ'mem, not_lt]
    tauto
  have hsplitZ : Z'.filter (fun ρ => |ρ.im| < T) = Z.filter (fun ρ => |ρ.im| < T) := by
    ext ρ
    rw [Finset.mem_filter, Finset.mem_filter, hZ'mem, hZ]
    constructor
    · rintro ⟨⟨h0, h1, h2, _⟩, h4⟩; exact ⟨⟨h0, h1, h2, h4.le⟩, h4⟩
    · rintro ⟨⟨h0, h1, h2, _⟩, h4⟩; exact ⟨⟨h0, h1, h2, by linarith⟩, h4⟩
  have hZ1mem : ∀ ρ : ℂ, ρ ∈ Z.filter (fun ρ => |ρ.im| < 1) ↔
      DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1 := fun ρ => by
    rw [Finset.mem_filter, hZ]
    constructor
    · rintro ⟨⟨h0, h1, h2, _⟩, h4⟩; exact ⟨h0, h1, h2, h4⟩
    · rintro ⟨h0, h1, h2, h4⟩; exact ⟨⟨h0, h1, h2, by linarith⟩, h4⟩
  -- the constant `b(χ)`
  obtain ⟨b, hb⟩ := exists_isB_k7q2 hprim hχ
  -- raw notation for the two elementary terms
  let zeroLog : ℝ := if χ.Even then Real.log n else 0
  let trivSum : ℝ := if χ.Even then -(1 / 2) * Real.log (1 - ((n : ℝ)⁻¹) ^ 2)
    else (1 / 2) * (Real.log (1 + (n : ℝ)⁻¹) - Real.log (1 - (n : ℝ)⁻¹))
  -- notation
  set f : ℂ → ℂ := fun ρ =>
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ with hf
  set P₀ : ℂ := (∑ m ∈ Finset.range n,
      (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
      (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) with hP₀
  let J : ℂ := (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T')..T',
      -(deriv (DirichletCharacter.LFunction χ)
          (((1 + 1 / Real.log n : ℝ) : ℂ) + t * I) /
        DirichletCharacter.LFunction χ (((1 + 1 / Real.log n : ℝ) : ℂ) + t * I)) *
      (n : ℂ) ^ (((1 + 1 / Real.log n : ℝ) : ℂ) + t * I) /
        (((1 + 1 / Real.log n : ℝ) : ℂ) + t * I))
  set SZ : ℂ := ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T), f ρ with hSZ
  set SW : ℂ := ∑ ρ ∈ W, f ρ with hSW
  set S1 : ℂ := ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ with hS1
  change ‖P₀ + SZ - S1‖ ≤ (a1 + a2 + a3) * (X + Real.log q + Real.log n)
  have hsum : ∑ ρ ∈ Z', f ρ = SZ + SW := by
    rw [← Finset.sum_filter_add_sum_filter_not Z' (fun ρ => |ρ.im| < T), hsplitZ]
  -- the five bounds
  have hT'0 : 0 < T' := by linarith
  have hPer : ‖P₀ - J‖ ≤ CP * ((n : ℝ) * Real.log n ^ 2 / T' + Real.log n) :=
    hP q χ n hn T' (by linarith)
  have hK0 : 0 ≤ CG * Real.log ((q : ℝ) * max T 5) ^ 2 := by positivity
  have hCon : ‖J + (SZ + SW) + (zeroLog : ℂ) + b - (trivSum : ℂ)‖ ≤
      DC * ((CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * n / T' +
        Real.log ((q : ℝ) * T') / T' + Real.log n) := by
    have h := hC q χ hprim hχ T' _ (by linarith) hK0 hgood b hb n hn Z' hZ'mem
    rw [← hsum]
    exact h
  have hWb : ‖SW‖ ≤ AW * ((n : ℝ) / T * Real.log ((q : ℝ) * T)) :=
    hW q χ hprim hχ T T' hT hTT' hT'4 n hn W hWmem
  have hbb : ‖b + S1‖ ≤ Cb * Real.log q := hB q χ hprim hχ b hb _ hZ1mem
  have htriv := trivSum_bound_k7q2 χ hn
  have hzl := zeroLog_bound_k7q2 χ hn
  clear_value f P₀ J SZ SW S1
  -- the identity
  have hid : P₀ + SZ - S1 = (P₀ - J) + (J + (SZ + SW) + (zeroLog : ℂ) + b -
      (trivSum : ℂ)) - SW - (zeroLog : ℂ) - (b + S1) + (trivSum : ℂ) := by ring
  have hnT : (n : ℝ) / T' ≤ (n : ℝ) / T := div_le_div_of_nonneg_left (by positivity) hT0 hTT'
  -- bound 1: Perron
  have b1 : ‖P₀ - J‖ ≤ CP * X + CP * Real.log n := by
    refine hPer.trans ?_
    have : (n : ℝ) * Real.log n ^ 2 / T' ≤ X := by
      rw [hX, mul_div_right_comm]
      have h1 : Real.log n ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogn hnL 2
      have h2 : (n : ℝ) / T' * Real.log n ^ 2 ≤ (n : ℝ) / T * Real.log n ^ 2 :=
        mul_le_mul_of_nonneg_right hnT (by positivity)
      have h3 : (n : ℝ) / T * Real.log n ^ 2 ≤ (n : ℝ) / T * L ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left this hCP
    linarith
  -- bound 2: contour
  have b2 : ‖J + (SZ + SW) + (zeroLog : ℂ) + b - (trivSum : ℂ)‖ ≤
      DC * (4 * CG + 1) * X + DC * Real.log q + 3 * DC * Real.log n := by
    refine hCon.trans ?_
    have e1 : (CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * n / T' ≤ (4 * CG + 1) * X := by
      have hA : CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1 ≤ (4 * CG + 1) * L ^ 2 := by
        have hL2 : 1 ≤ L ^ 2 := by linarith
        linarith
      have := mul_le_mul hA hnT (by positivity) (by positivity)
      have e : (CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * n / T' =
          (CG * Real.log ((q : ℝ) * max T 5) ^ 2 + 1) * ((n : ℝ) / T') := by ring
      rw [e, hX]
      linarith
    have e2 : Real.log ((q : ℝ) * T') / T' ≤ Real.log q + 2 * Real.log n := by
      rw [Real.log_mul (by positivity) (by positivity), add_div]
      have h1 : Real.log q / T' ≤ Real.log q := div_le_self hlogq (by linarith)
      have h2 : Real.log T' / T' ≤ 1 := by
        rw [div_le_one hT'0]
        have := Real.log_le_sub_one_of_pos hT'0
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) (le_refl (Real.log n))) hDC
    linarith
  -- bound 3: window
  have b3 : ‖SW‖ ≤ AW * X := by
    refine hWb.trans (mul_le_mul_of_nonneg_left ?_ hAW)
    rw [hX]
    exact mul_le_mul_of_nonneg_left (hqTL.trans hLL) (by positivity)
  -- bound 4, 5, 6
  have b4 : ‖(zeroLog : ℂ)‖ ≤ Real.log n := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hzl
  have b5 : ‖b + S1‖ ≤ Cb * Real.log q := hbb
  have b6 : ‖(trivSum : ℂ)‖ ≤ 2 * Real.log n := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  -- combine
  rw [hid]
  have htri : ‖(P₀ - J) + (J + (SZ + SW) + (zeroLog : ℂ) + b -
      (trivSum : ℂ)) - SW - (zeroLog : ℂ) - (b + S1) + (trivSum : ℂ)‖ ≤
      ‖P₀ - J‖ + ‖J + (SZ + SW) + (zeroLog : ℂ) + b - (trivSum : ℂ)‖ + ‖SW‖ +
        ‖(zeroLog : ℂ)‖ + ‖b + S1‖ + ‖(trivSum : ℂ)‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  refine htri.trans ?_
  have hsum6 : ‖P₀ - J‖ + ‖J + (SZ + SW) + (zeroLog : ℂ) + b - (trivSum : ℂ)‖ +
      ‖SW‖ + ‖(zeroLog : ℂ)‖ + ‖b + S1‖ + ‖(trivSum : ℂ)‖ ≤
      a1 * X + a2 * Real.log q + a3 * Real.log n := by
    rw [ha1, ha2, ha3]; linarith
  refine hsum6.trans ?_
  have ha10 : 0 ≤ a1 := by rw [ha1]; positivity
  have ha20 : 0 ≤ a2 := by rw [ha2]; positivity
  have ha30 : 0 ≤ a3 := by rw [ha3]; positivity
  nlinarith [mul_nonneg ha10 hlogq, mul_nonneg ha10 hlogn, mul_nonneg ha20 hX0,
    mul_nonneg ha20 hlogn, mul_nonneg ha30 hX0, mul_nonneg ha30 hlogq]

/-- Davenport chapter 19, the sharp and half weighted character sums differ by half a log. -/
private lemma sharp_half_weight_error_k7q2 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(∑ m ∈ Finset.range (n + 1),
        (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) -
      ((∑ m ∈ Finset.range n,
        (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
        (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
      Real.log n / 2 := by
  rw [Finset.sum_range_succ]
  have he (A v : ℂ) : A + v - (A + (1 / 2 : ℂ) * v) = (1 / 2 : ℂ) * v := by ring
  rw [mul_assoc (1 / 2 : ℂ), he]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  norm_num only [norm_div, norm_one, Complex.norm_ofNat]
  have hχ := χ.norm_le_one (n : ZMod q)
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log
  nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

private theorem davenport_integer_formula_k7q2 (hGRH : GRH) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      ∀ n : ℕ, 2 ≤ n →
      ‖(∑ m ∈ Finset.range (n + 1),
          (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤
        D * ((n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 +
          Real.log q + Real.log n) := by
  obtain ⟨D, hD, hhalf⟩ := davenport_half_formula_k7q2 hGRH
  refine ⟨D + 1, by linarith, ?_⟩
  intro q _ χ hprim hχ T hT Z hzeros n hn
  let P : ℂ := ∑ m ∈ Finset.range (n + 1),
    (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)
  let P₀ : ℂ := (∑ m ∈ Finset.range n,
    (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) +
    (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)
  let E : ℝ := (n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 + Real.log q + Real.log n
  have hendpoint : ‖P - P₀‖ ≤ Real.log n / 2 := sharp_half_weight_error_k7q2 χ n
  have hf := hhalf q χ hprim hχ T hT Z hzeros n hn
  change ‖P₀ + (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
    ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤ D * E at hf
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hT0 : 0 < T := by linarith
  have hbudget : Real.log n ≤ E := by
    have hnonneg : 0 ≤ (n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 := by positivity
    dsimp [E]
    linarith
  change ‖P + (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
    ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤ (D + 1) * E
  have heq : P + (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ) =
      (P - P₀) + (P₀ + (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ)) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hendpoint hf).trans (by nlinarith))

private theorem window_changeLevel_bound_k7q2 {q d : ℕ} [NeZero q] (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) (M L m : ℕ) (hM : 1 ≤ M) :
    ‖LeanLab.PNTPort.Gallagher.win (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
        DirichletCharacter.changeLevel hd χ (n : ZMod q)) (M + 1) L m -
      LeanLab.PNTPort.Gallagher.win (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
        χ (n : ZMod d)) (M + 1) L m‖ ≤ Real.log q / Real.log 2 * Real.log M := by
  classical
  let S := (range (M + 1)).filter (fun n => n ≤ m ∧ m < n + L)
  let f := fun n : ℕ => if Nat.Coprime n q then 0 else ArithmeticFunction.vonMangoldt n
  have hf (n : ℕ) : 0 ≤ f n := by
    dsimp [f]; split <;> positivity
  have hterm (n : ℕ) : ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
        DirichletCharacter.changeLevel hd χ (n : ZMod q) -
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤ f n := by
    by_cases hcop : Nat.Coprime n q
    · have he := χ.changeLevel_eq_cast_of_dvd hd (ZMod.unitOfCoprime n hcop)
      simp only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd] at he
      rw [he, sub_self, norm_zero]
      exact hf n
    · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
      rw [(DirichletCharacter.changeLevel hd χ).map_nonunit hnu]
      simp only [mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, f, ite_eq_right hcop]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (χ.norm_le_one (n : ZMod d))
  unfold LeanLab.PNTPort.Gallagher.win
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, f n := Finset.sum_le_sum fun n _ => hterm n
    _ ≤ ∑ n ∈ range (M + 1), f n := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun n _ _ => hf n)
    _ = LeanLab.PNTPort.BV.psiBad (M : ℝ) q := by
      unfold LeanLab.PNTPort.BV.psiBad
      rw [Nat.floor_natCast, Finset.sum_filter]
      have hr : range (M + 1) = insert 0 (Finset.Icc 1 M) := by ext n; simp; omega
      rw [hr, Finset.sum_insert (by simp)]
      simp [f, ite_not]
    _ ≤ _ := LeanLab.PNTPort.BV.psiBad_le (by exact_mod_cast hM)
      (Nat.pos_of_ne_zero (NeZero.ne q))


/-- Perelli and Pintz 1993 page 48, equation 22, used on Perelli 1996
page 485. Subtract the sharp integer explicit formula at both ends of
a Gallagher window. The low reciprocal terms cancel for the same height.
This form covers primitive nonprincipal characters and integer endpoints. -/
private theorem primitive_window_formula_k7q2 (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T) ∧
      ∀ a b : ℕ, 2 ≤ a → a ≤ b →
        ‖LeanLab.PNTPort.Gallagher.win (fun m => (ArithmeticFunction.vonMangoldt m : ℂ) *
          χ (m : ZMod q)) (b + 1) (b - a) b + ∑ ρ ∈ Z,
            (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
          C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * T) ^ 2 + Real.log q + Real.log b) := by
  classical
  obtain ⟨D, hD, hformula⟩ := davenport_integer_formula_k7q2 hGRH
  refine ⟨2 * D + 1, by linarith, ?_⟩
  intro q _ χ hprim hχ T hT
  have hfin : {ρ : ℂ | χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}.Finite := by
    refine (LeanLab.PNTPort.ExplicitPsi1.CharRect1122.charZeros_rect_finite χ hχ 1 T).subset ?_
    rintro ρ ⟨hz, hl, hu, ht⟩
    refine ⟨Complex.mem_reProdIm.mpr ⟨?_, ?_⟩, hz⟩
    · show ρ.re ∈ Set.uIcc (-1 / 2 : ℝ) 1
      rw [Set.uIcc_of_le (by norm_num)]
      exact ⟨by linarith, hu.le⟩
    · show ρ.im ∈ Set.uIcc (-T) T
      rw [Set.uIcc_of_le (by linarith)]
      exact abs_le.mp ht
  let S := hfin.toFinset
  have hS (ρ : ℂ) : ρ ∈ S ↔ χ.LFunction ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := Set.Finite.mem_toFinset _
  let Z := S.filter (fun ρ => |ρ.im| < T)
  refine ⟨Z, ?_, ?_⟩
  · intro ρ
    simp only [Z, Finset.mem_filter, hS]
    constructor
    · rintro ⟨⟨hz, hl, hu, _⟩, ht⟩
      exact ⟨hz, hl, hu, ht⟩
    · rintro ⟨hz, hl, hu, ht⟩
      exact ⟨⟨hz, hl, hu, ht.le⟩, ht⟩
  intro a b ha hab
  let f := fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)
  let P := fun n : ℕ => ∑ m ∈ Finset.range (n + 1), f m
  let M := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℂ)
  let U := fun n : ℕ => ∑ ρ ∈ Z, M ρ * (n : ℂ) ^ ρ / ρ
  let V := ∑ ρ ∈ S.filter (fun ρ => |ρ.im| < 1), M ρ / ρ
  let E := fun n : ℕ => (n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 + Real.log q + Real.log n
  have herr (n : ℕ) (hn : 2 ≤ n) : ‖P n + U n - V‖ ≤ D * E n :=
    hformula q χ hprim hχ T hT S hS n hn
  have hwin : LeanLab.PNTPort.Gallagher.win f (b + 1) (b - a) b = P b - P a := by
    unfold LeanLab.PNTPort.Gallagher.win
    have hset : (Finset.range (b + 1)).filter (fun n => n ≤ b ∧ b < n + (b - a)) =
        Finset.Ico (a + 1) (b + 1) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sub f (by omega)]
  have hsum : (∑ ρ ∈ Z, M ρ * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) = U b - U a := by
    rw [show U b - U a = ∑ ρ ∈ Z, (M ρ * (b : ℂ) ^ ρ / ρ - M ρ * (a : ℂ) ^ ρ / ρ) by
      simp only [U, Finset.sum_sub_distrib]]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hx : 1 ≤ (q : ℝ) * a * T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hq1 ha1) hT1
  have hxy : (q : ℝ) * a * T ≤ (q : ℝ) * b * T := by gcongr
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hxy
  have hE : E a ≤ E b := by
    unfold E
    have hqlog := Real.log_nonneg hx
    gcongr
  have hb0 : 0 ≤ E b := by
    unfold E
    positivity [Real.log_nonneg hq1, Real.log_nonneg (ha1.trans hab')]
  change ‖LeanLab.PNTPort.Gallagher.win f (b + 1) (b - a) b +
    ∑ ρ ∈ Z, M ρ * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ (2 * D + 1) * E b
  rw [hwin, hsum, show P b - P a + (U b - U a) = (P b + U b - V) - (P a + U a - V) by abel]
  calc
    _ ≤ ‖P b + U b - V‖ + ‖P a + U a - V‖ := norm_sub_le _ _
    _ ≤ D * E b + D * E a := add_le_add (herr b (ha.trans hab)) (herr a ha)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE hD]

/-- Perelli and Pintz 1993 page 48, equation 22, used at Perelli page 485.
The sharp integer window formula for every nonprincipal character. Zeros
and their multiplicities belong to the character at its stated level.
The additional log product pays for the primes lost through induction. -/
private theorem nonprincipal_window_formula_k7q2 (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T) ∧
      ∀ a b : ℕ, 2 ≤ a → a ≤ b →
        ‖LeanLab.PNTPort.Gallagher.win (fun m => (ArithmeticFunction.vonMangoldt m : ℂ) *
          χ (m : ZMod q)) (b + 1) (b - a) b + ∑ ρ ∈ Z,
            (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
          C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * T) ^ 2 + Real.log q + Real.log b) +
            Real.log q / Real.log 2 * Real.log b := by
  classical
  obtain ⟨C, hC, hform⟩ := primitive_window_formula_k7q2 hGRH
  refine ⟨C, hC, ?_⟩
  intro q _ χ hχ T hT
  let r := χ.conductor
  let ψ := χ.primitiveCharacter
  have hq0 := NeZero.pos q
  have hr0 : 0 < r := Nat.pos_of_ne_zero χ.conductor_ne_zero
  letI : NeZero r := ⟨hr0.ne'⟩
  have hd : r ∣ q := χ.conductor_dvd_level
  have heq : DirichletCharacter.changeLevel hd ψ = χ := χ.changeLevel_primitiveCharacter
  have hψ : ψ ≠ 1 := by
    intro he
    rw [he, DirichletCharacter.changeLevel_one] at heq
    exact hχ heq.symm
  obtain ⟨Z, hZ, hwin⟩ := hform r ψ χ.primitiveCharacter_isPrimitive hψ T hT
  have hzero (ρ : ℂ) (hβ : 0 < ρ.re) : χ.LFunction ρ = 0 ↔ ψ.LFunction ρ = 0 := by
    have hfun := DirichletCharacter.LFunction_changeLevel hd ψ (s := ρ) (Or.inl hψ)
    rw [heq] at hfun
    rw [hfun, mul_eq_zero]
    have hp : (∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-ρ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact LeanLab.PerelliPintz1992.Section6.euler_factor_ne_zero
        (q := ⟨r, hr0⟩) ψ (Nat.prime_of_mem_primeFactors hp) hβ
    simp [hp]
  refine ⟨Z, ?_, ?_⟩
  · intro ρ
    rw [hZ]
    constructor
    · rintro ⟨hz, hb, hu, ht⟩
      exact ⟨(hzero ρ hb).mpr hz, hb, hu, ht⟩
    · rintro ⟨hz, hb, hu, ht⟩
      exact ⟨(hzero ρ hb).mp hz, hb, hu, ht⟩
  intro a b ha hab
  have hb : 1 ≤ b := by omega
  let S := fun (d : ℕ) (ξ : DirichletCharacter ℂ d) =>
    LeanLab.PNTPort.Gallagher.win (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * ξ (n : ZMod d))
      (b + 1) (b - a) b
  let V := fun (d : ℕ) [NeZero d] (ξ : DirichletCharacter ℂ d) => ∑ ρ ∈ Z,
    (analyticOrderNatAt ξ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ
  have he : V q χ = V r ψ := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨_, hl, hu, _⟩ := (hZ ρ).mp hρ
    have ho := LeanLab.PerelliPintz1992.Section6.analyticOrderAt_changeLevel
      (r := ⟨r, hr0⟩) (q := ⟨q, hq0⟩) hd ψ hl hu
    change analyticOrderAt (DirichletCharacter.changeLevel hd ψ).LFunction ρ = _ at ho
    rw [heq] at ho
    exact congrArg (fun n : ℕ => (n : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) (congrArg ENat.toNat ho)
  have hdiff : ‖S q χ - S r ψ‖ ≤ Real.log q / Real.log 2 * Real.log b := by
    simpa only [S, heq] using window_changeLevel_bound_k7q2 hd ψ b (b-a) b hb
  have hrq : (r : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq0 hd
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hT1 : 1 ≤ T := by linarith
  have hx := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr1 hb1) hT1
  have hl := Real.log_le_log (zero_lt_one.trans_le hx)
    (show (r : ℝ) * b * T ≤ (q : ℝ) * b * T by gcongr)
  have hl' := Real.log_le_log (zero_lt_one.trans_le hr1) hrq
  have hmaj : C * ((b : ℝ) / T * Real.log ((r : ℝ) * b * T) ^ 2 + Real.log r + Real.log b) ≤
      C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * T) ^ 2 + Real.log q + Real.log b) := by
    have hlog0 := Real.log_nonneg hx
    gcongr
  change ‖S q χ + V q χ‖ ≤ _
  rw [he, show S q χ + V r ψ = (S r ψ + V r ψ) + (S q χ - S r ψ) by abel]
  exact (norm_add_le _ _).trans (add_le_add ((hwin a b ha hab).trans hmaj) hdiff)


/-- Perelli and Pintz 1993 page 48 equation 22, used in Perelli 1996 page 485.
A single height controls the explicit formulas for all characters of every
modulus. The principal formula includes the height and the nonprincipal
formula uses the open height interval. -/
private theorem common_window_formula_k7q2 (hGRH : GRH) :
    ∃ C T₀ : ℝ, 0 < C ∧ 5 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ U ∈ Set.Icc T (T + 1),
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∃ Z : Finset ℂ,
        (∀ ρ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          (if χ = 1 then |ρ.im| ≤ U else |ρ.im| < U)) ∧
        ∀ a b M : ℕ, T + 1 ≤ (a : ℝ) → a ≤ b → b < M →
          ‖LeanLab.PNTPort.Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0))
              M (b - a) b +
            ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
              ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
            C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * U) ^ 2 +
              (1 + Real.log ((q : ℝ) * b * U)) ^ 2) := by
  classical
  obtain ⟨P, T₀, hP, hT₀, hprincipal⟩ := LeanLab.Perelli1996.CharacterWindow784.principal_window_formula_sharp
  obtain ⟨D, hD, hnonprincipal⟩ := nonprincipal_window_formula_k7q2 hGRH
  refine ⟨P + D + 2, T₀, by positivity, hT₀, ?_⟩
  intro T hT
  obtain ⟨U, hU, hprincipal⟩ := hprincipal T hT
  have hT5 := hT₀.trans hT
  have hT0 : 0 < T := by linarith
  have hU2 : 2 ≤ U := by linarith [hU.1]
  refine ⟨U, hU, ?_⟩
  intro q _ χ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hb1 (a b : ℕ) (ha : T + 1 ≤ (a : ℝ)) (hab : a ≤ b) : (1 : ℝ) ≤ b := by
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hlogs (b : ℕ) (hb : (1 : ℝ) ≤ b) :
      Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * b * U) := by
    have hb0 : (0 : ℝ) < b := by linarith
    exact Real.log_le_log (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hlog0 (b : ℕ) (hb : (1 : ℝ) ≤ b) : 0 ≤ Real.log ((q : ℝ) * b) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 hb)
  by_cases hχ : χ = 1
  · subst χ
    let hf := LeanLab.DERZ1997.Decomp1529a.LZeros_finite (1 : DirichletCharacter ℂ q) U
    refine ⟨hf.toFinset, ?_, ?_⟩
    · intro ρ
      simp only [Set.Finite.mem_toFinset, LeanLab.DERZ1997.Decomp1529a.LZeros, Set.mem_ofPred_eq, ite_true]
    · intro a b M ha hab hbM
      have hb := hb1 a b ha hab
      have hmain := hprincipal q a b M ha hab hbM hf
      have hlog := hlogs b hb
      have hlogpos := hlog0 b hb
      simp only [LeanLab.DERZ1997.Decomp1529a.LMult, ite_true] at hmain ⊢
      refine hmain.trans ?_
      have hquot : 0 ≤ (b : ℝ) / T := by positivity
      have hmono : Real.log ((q : ℝ) * b) ^ 2 ≤ Real.log ((q : ℝ) * b * U) ^ 2 :=
        pow_le_pow_left₀ hlogpos hlog 2
      have hmono' : Real.log ((q : ℝ) * b) ^ 2 ≤ (1 + Real.log ((q : ℝ) * b * U)) ^ 2 :=
        pow_le_pow_left₀ hlogpos (by linarith) 2
      calc
        _ = P * ((b : ℝ) / T * Real.log ((q : ℝ) * b) ^ 2 + Real.log ((q : ℝ) * b) ^ 2) := by ring
        _ ≤ P * ((b : ℝ) / T * Real.log ((q : ℝ) * b * U) ^ 2 +
              (1 + Real.log ((q : ℝ) * b * U)) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmono hquot) hmono') hP.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨Z, hZ, hf⟩ := hnonprincipal q χ hχ U hU2
    refine ⟨Z, by simpa only [hχ, ite_false] using hZ, ?_⟩
    intro a b M ha hab hbM
    have ha2 : 2 ≤ a := by
      exact_mod_cast (show (2 : ℝ) ≤ a by linarith)
    have hh := hf a b ha2 hab
    have hcut :
        LeanLab.PNTPort.Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q)) M (b - a) b =
        LeanLab.PNTPort.Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q)) (b + 1) (b - a) b := by
      unfold LeanLab.PNTPort.Gallagher.win
      congr 1
      ext n
      simp only [mem_filter, mem_range]
      omega
    simp only [hχ, ite_false, sub_zero, hcut]
    refine hh.trans ?_
    let x := Real.log ((q : ℝ) * b * U)
    have hb := hb1 a b ha hab
    have hb0 : (0 : ℝ) < b := by linarith
    have hx : 0 ≤ x := (hlog0 b hb).trans (hlogs b hb)
    have hlogq : Real.log q ≤ x :=
      (Real.log_le_log hq0 (le_mul_of_one_le_right hq0.le hb)).trans (hlogs b hb)
    have hlogb : Real.log b ≤ x :=
      (Real.log_le_log hb0 (le_mul_of_one_le_left hb0.le hq1)).trans (hlogs b hb)
    have hlogq0 := Real.log_nonneg hq1
    have hlogb0 := Real.log_nonneg hb
    have hr : Real.log q + Real.log b ≤ (1 + x) ^ 2 := by
      nlinarith only [hlogq, hlogb, sq_nonneg x]
    have hprod : Real.log q / Real.log 2 * Real.log b ≤ 2 * (1 + x) ^ 2 := by
      have h2 : 1 / Real.log 2 ≤ 2 :=
        (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
          (by linarith [Real.log_two_gt_d9])
      calc
        _ = (1 / Real.log 2) * (Real.log q * Real.log b) := by ring
        _ ≤ 2 * (x * x) :=
          mul_le_mul h2 (mul_le_mul hlogq hlogb hlogb0 hx) (by positivity) (by norm_num)
        _ ≤ _ := by nlinarith only [hx]
    have hbT : (b : ℝ) / U ≤ (b : ℝ) / T :=
      div_le_div_of_nonneg_left hb0.le hT0 hU.1
    have hquot : (b : ℝ) / U * x ^ 2 ≤ (b : ℝ) / T * x ^ 2 :=
      mul_le_mul_of_nonneg_right hbT (sq_nonneg x)
    change D * ((b : ℝ) / U * x ^ 2 + Real.log q + Real.log b) +
      Real.log q / Real.log 2 * Real.log b ≤
        (P + D + 2) * ((b : ℝ) / T * x ^ 2 + (1 + x) ^ 2)
    have hterm : 0 ≤ (b : ℝ) / T * x ^ 2 := by positivity
    have hstep : (b : ℝ) / U * x ^ 2 + Real.log q + Real.log b ≤
        (b : ℝ) / T * x ^ 2 + (1 + x) ^ 2 := by linarith only [hquot, hr]
    nlinarith only [mul_le_mul_of_nonneg_left hstep hD.le, hprod,
      mul_nonneg hP.le (add_nonneg hterm (sq_nonneg (1 + x))), hterm]

/-- Under GRH, the prefix sum up to r of Lambda times chi, less the main term for the principal
character, is at most a constant times sqrt M times the square of 1 + log M, for q and r up to M
and M large. -/

private theorem prefix_point_bound_k7q2 (hGRH : GRH) :
    ∃ Cp Mp : ℝ, 0 < Cp ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (M : ℝ) (r : ℕ),
      Mp ≤ M → (q : ℝ) ≤ M → (r : ℝ) ≤ M →
      ‖∑ n ∈ Finset.range (r + 1),
          ((Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0))‖ ≤
        Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by
  classical
  obtain ⟨Cw, T0, hCw, hT0, hcommon⟩ := common_window_formula_k7q2 hGRH
  obtain ⟨A, hA0, hcount⟩ := zero_window_count_line_k7q2
  let R0 : ℕ := Nat.ceil ((T0 + 5) ^ 2)
  let Mp : ℝ := max 4 (Real.exp 1)
  let Cp : ℝ := (R0 : ℝ) + 1 + 3 + 64 * Cw + 256 * (A + 1)
  have hCp : 0 < Cp := by dsimp [Cp]; positivity
  refine ⟨Cp, Mp, hCp, ?_⟩
  intro q _ χ M r hM hqM hrM
  have hqpos : 0 < q := NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have hM4 : 4 ≤ M := le_trans (le_max_left 4 (Real.exp 1)) hM
  have hMexp : Real.exp 1 ≤ M := le_trans (le_max_right 4 (Real.exp 1)) hM
  have hM0 : 0 < M := by linarith
  have hlogM1 : 1 ≤ Real.log M := by
    simpa using Real.log_le_log (Real.exp_pos 1) hMexp
  have hlogM0 : 0 ≤ Real.log M := by linarith
  have hsqrtM1 : 1 ≤ Real.sqrt M := by
    rw [Real.le_sqrt (by norm_num) hM0.le]
    norm_num
    linarith
  have hsqrtM_le : Real.sqrt M ≤ M := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith only [hM4]
    · calc
        (M : ℝ) = (M : ℝ) * 1 := by ring
        _ ≤ (M : ℝ) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith only [hM4]) hM0.le
        _ = (M : ℝ) ^ 2 := by ring
  let f : ℕ → ℂ := fun n =>
    (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)
  change ‖∑ n ∈ Finset.range (r + 1), f n‖ ≤
    Cp * Real.sqrt M * (1 + Real.log M) ^ 2
  by_cases hrR : r < R0
  · have hterm : ∀ n ∈ Finset.range (r + 1), ‖f n‖ ≤ 1 + Real.log M := by
      intro n hn
      have hnr : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hnR : (n : ℝ) ≤ M := by
        exact le_trans (by exact_mod_cast hnr) hrM
      have hΛ : Λ n ≤ Real.log M := by
        by_cases hn0 : n = 0
        · subst hn0; simp; linarith [hlogM0]
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          have hln : Real.log n ≤ Real.log M := by
            apply Real.log_le_log
            · exact_mod_cast hn1
            · exact hnR
          exact ArithmeticFunction.vonMangoldt_le_log.trans hln
      have hchi : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hδ : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
      calc
        ‖f n‖ = ‖(Λ n : ℂ) * χ (n : ZMod q) -
            (if χ = 1 then (1 : ℂ) else 0)‖ := rfl
        _ ≤ ‖(Λ n : ℂ) * χ (n : ZMod q)‖ +
            ‖(if χ = 1 then (1 : ℂ) else 0)‖ := norm_sub_le _ _
        _ ≤ Λ n * 1 + 1 := by
            gcongr
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
              exact mul_le_mul_of_nonneg_left hchi hΛ0
        _ ≤ Real.log M + 1 := by linarith
        _ = 1 + Real.log M := by ring
    calc
      ‖∑ n ∈ Finset.range (r + 1), f n‖ ≤ ∑ n ∈ Finset.range (r + 1), ‖f n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range (r + 1), (1 + Real.log M) := Finset.sum_le_sum hterm
      _ = ((r + 1 : ℕ) : ℝ) * (1 + Real.log M) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((R0 : ℕ) : ℝ) * (1 + Real.log M) := by
        have hrle1 : (r : ℝ) + 1 ≤ (R0 : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hrR
        have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        exact mul_le_mul_of_nonneg_right hrle1 (by linarith [hlogM0])
      _ ≤ ((R0 : ℝ) + 1) * Real.sqrt M * (1 + Real.log M) ^ 2 := by
        have hR0nonneg : 0 ≤ (R0 : ℝ) := by positivity
        have hsq : 1 ≤ (1 + Real.log M) ^ 2 := by
          have : 1 ≤ 1 + Real.log M := by linarith
          simpa using pow_le_pow_left₀ zero_le_one this 2
        have hsqrt : 1 ≤ Real.sqrt M := hsqrtM1
        have h1 : (R0 : ℝ) * (1 + Real.log M) ≤ ((R0 : ℝ) + 1) * (1 + Real.log M) := by
          nlinarith
        have h2 : ((R0 : ℝ) + 1) * (1 + Real.log M) ≤
            ((R0 : ℝ) + 1) * Real.sqrt M * (1 + Real.log M) := by
          have hnn : 0 ≤ ((R0 : ℝ) + 1) * (1 + Real.log M) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hsqrt hnn]
        have h3 : ((R0 : ℝ) + 1) * Real.sqrt M * (1 + Real.log M) ≤
            ((R0 : ℝ) + 1) * Real.sqrt M * (1 + Real.log M) ^ 2 := by
          have hnn : 0 ≤ ((R0 : ℝ) + 1) * Real.sqrt M := by positivity
          exact mul_le_mul_of_nonneg_left (by nlinarith [hlogM0]) hnn
        exact h1.trans (h2.trans h3)
      _ ≤ Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by
        have hfac : 0 ≤ Real.sqrt M * (1 + Real.log M) ^ 2 := by positivity
        have hcoef : (R0 : ℝ) + 1 ≤ Cp := by
          have : 0 ≤ 3 + 32 * Cw + 256 * (A + 1) := by positivity
          dsimp [Cp]; linarith
        calc
          ((R0 : ℝ) + 1) * Real.sqrt M * (1 + Real.log M) ^ 2
              = ((R0 : ℝ) + 1) * (Real.sqrt M * (1 + Real.log M) ^ 2) := by ring
          _ ≤ Cp * (Real.sqrt M * (1 + Real.log M) ^ 2) :=
              mul_le_mul_of_nonneg_right hcoef hfac
          _ = Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by ring
  · have hrRle : R0 ≤ r := Nat.le_of_not_lt hrR
    have hR0real : (T0 + 5) ^ 2 ≤ (R0 : ℝ) := Nat.le_ceil _
    have hrT0 : T0 + 5 ≤ Real.sqrt r := by
      have hrge : (T0 + 5) ^ 2 ≤ (r : ℝ) :=
        hR0real.trans (by exact_mod_cast hrRle)
      have hpos : 0 ≤ T0 + 5 := by linarith
      calc
        T0 + 5 = Real.sqrt ((T0 + 5) ^ 2) := (Real.sqrt_sq hpos).symm
        _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hrge
    let T := Real.sqrt (r : ℝ)
    have hTge : T0 ≤ T := by dsimp [T]; linarith
    obtain ⟨U, hU, hformula⟩ := hcommon T hTge
    obtain ⟨Z, hZprop, hwin⟩ := hformula q χ
    let a : ℕ := Nat.ceil (T + 1)
    have ha_ge : T + 1 ≤ (a : ℝ) := Nat.le_ceil (T + 1)
    have ha_lt' : (a : ℝ) < T + 1 + 1 :=
      Nat.ceil_lt_add_one (R := ℝ) (a := T + 1) (by positivity)
    have ha_lt : (a : ℝ) < T + 2 := by linarith only [ha_lt']
    have hT10 : 10 ≤ T := by linarith
    have haR_le : (a : ℝ) ≤ (r : ℝ) := by
      have hsq : T ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [ha_lt, hT10, hsq, sq_nonneg (T - 2)]
    have har : a ≤ r := by exact_mod_cast haR_le
    have ha2r : (a : ℝ) ≤ 2 * T := by nlinarith [ha_lt, hT10]
    have hUinc : T ≤ U := hU.1
    have hUhi : U ≤ T + 1 := hU.2
    have hT_eq : T = Real.sqrt (r : ℝ) := rfl
    have hsqr : T ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
    have hwinIco : LeanLab.PNTPort.Gallagher.win f (r + 1) (r - a) r =
        ∑ n ∈ Finset.Ico (a + 1) (r + 1), f n := by
      unfold LeanLab.PNTPort.Gallagher.win
      have hset : (Finset.range (r + 1)).filter (fun n => n ≤ r ∧ r < n + (r - a)) =
          Finset.Ico (a + 1) (r + 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hset]
    have hform := hwin a r (r + 1) ha_ge har (Nat.lt_succ_self r)
    have hwin' : LeanLab.PNTPort.Gallagher.win f (r + 1) (r - a) r =
        LeanLab.PNTPort.Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) -
          (if χ = 1 then (1 : ℂ) else 0)) (r + 1) (r - a) r := rfl
    -- split the prefix
    have hsplit : (∑ n ∈ Finset.range (r + 1), f n) =
        (∑ n ∈ Finset.range (a + 1), f n) +
          ∑ n ∈ Finset.Ico (a + 1) (r + 1), f n :=
      (Finset.sum_range_add_sum_Ico f (by omega : a + 1 ≤ r + 1)).symm
    have hQa : ‖∑ n ∈ Finset.range (a + 1), f n‖ ≤
        3 * Real.sqrt M * (1 + Real.log M) := by
      have hterm : ∀ n ∈ Finset.range (a + 1), ‖f n‖ ≤ 1 + Real.log M := by
        intro n hn
        have hna : n ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hnM : (n : ℝ) ≤ M := by
          have h1 : (n : ℝ) ≤ (a : ℝ) := by exact_mod_cast hna
          have h2 : (a : ℝ) ≤ (r : ℝ) := haR_le
          have h3 : (r : ℝ) ≤ M := hrM
          linarith
        have hΛ : Λ n ≤ Real.log M := by
          by_cases hn0 : n = 0
          · subst hn0; simp; linarith [hlogM0]
          · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
            have hln : Real.log n ≤ Real.log M := by
              apply Real.log_le_log
              · exact_mod_cast hn1
              · exact hnM
            exact ArithmeticFunction.vonMangoldt_le_log.trans hln
        have hchi : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hδ : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
        have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        calc
          ‖f n‖ ≤ ‖(Λ n : ℂ) * χ (n : ZMod q)‖ +
              ‖(if χ = 1 then (1 : ℂ) else 0)‖ := norm_sub_le _ _
          _ ≤ Λ n * 1 + 1 := by
              gcongr
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
              exact mul_le_mul_of_nonneg_left hchi hΛ0
          _ ≤ Real.log M + 1 := by linarith
          _ = 1 + Real.log M := by ring
      calc
        ‖∑ n ∈ Finset.range (a + 1), f n‖ ≤ ∑ n ∈ Finset.range (a + 1), ‖f n‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range (a + 1), (1 + Real.log M) := Finset.sum_le_sum hterm
        _ = ((a + 1 : ℕ) : ℝ) * (1 + Real.log M) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (3 * T) * (1 + Real.log M) := by
          have hcast : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
          rw [hcast]; nlinarith [ha2r, hlogM0]
        _ ≤ (3 * Real.sqrt M) * (1 + Real.log M) := by
          have hTle : T ≤ Real.sqrt M := by
            dsimp [T]; exact Real.sqrt_le_sqrt hrM
          nlinarith [hlogM0]
    -- zero sum bound
    have hZ' : ∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ U := by
      intro ρ hρ
      obtain ⟨h0, h1, h2, h3⟩ := (hZprop ρ).1 hρ
      refine ⟨h0, h1, h2, ?_⟩
      by_cases hχ : χ = 1
      · subst χ
        simpa using h3
      · rw [if_neg hχ] at h3
        exact le_of_lt h3
    let m : ℂ → ℝ := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
    let B := A * Real.log ((q : ℝ) * (U + 4))
    have hlogarg : (1 : ℝ) ≤ (q : ℝ) * (U + 4) := by
      have hU4 : 0 ≤ U + 4 := by linarith
      nlinarith [hq1, hU4, hUinc, hTge, hT0]
    have hB0 : 0 ≤ B := mul_nonneg hA0 (Real.log_nonneg hlogarg)
    have hm0 : ∀ ρ ∈ Z, 0 ≤ m ρ := fun ρ _ => Nat.cast_nonneg _
    have hunit : ∀ τ : ℝ,
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), m ρ ≤ B := by
      intro τ
      let S := Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2)
      change ∑ ρ ∈ S, m ρ ≤ B
      by_cases hS : S.Nonempty
      · obtain ⟨ρ₁, hρ₁⟩ := hS
        have hτ : |τ| ≤ U + 1 / 2 := by
          have hρ₁S := Finset.mem_filter.mp hρ₁
          have h1 : |ρ₁.im - τ| ≤ 1 / 2 := hρ₁S.2
          have h2 : |ρ₁.im| ≤ U := (hZ' ρ₁ hρ₁S.1).2.2.2
          have htri := abs_add_le (τ - ρ₁.im) ρ₁.im
          rw [sub_add_cancel, abs_sub_comm τ ρ₁.im] at htri
          linarith
        have hkc := hcount q χ τ S (by
          intro ρ hρ
          obtain ⟨hρZ, hρτ⟩ := Finset.mem_filter.mp hρ
          obtain ⟨hz, h0, h1, him⟩ := hZ' ρ hρZ
          refine ⟨hz, hGRH q χ ρ hz h0 h1, ?_⟩
          rw [abs_le] at hρτ ⊢
          constructor <;> linarith [hρτ.1, hρτ.2])
        have hle : Real.log ((q : ℝ) * (|τ| + 2)) ≤ Real.log ((q : ℝ) * (U + 4)) := by
          apply Real.log_le_log
          · positivity
          · have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (Nat.zero_le q)
            nlinarith
        have hkc' : ∑ ρ ∈ S, m ρ ≤ A * Real.log ((q : ℝ) * (|τ| + 2)) := by
          simpa only [m, S] using hkc
        exact hkc'.trans (mul_le_mul_of_nonneg_left hle hA0)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
        simp only [Finset.sum_empty]
        exact hB0
    have hheight : ∀ ρ ∈ Z, |ρ.im - (0 : ℝ)| ≤ ((⌈U⌉₊ : ℕ) : ℝ) := by
      intro ρ hρ
      rw [sub_zero]
      exact (hZ' ρ hρ).2.2.2.trans (Nat.le_ceil U)
    have hrow := LeanLab.PerelliPintz1992.Section6.zero_kernel_row_bound
      Z m (fun ρ : ℂ => ρ.im) 0 B ⌈U⌉₊ hm0 hB0 hheight hunit
    have hrow' : (∑ ρ ∈ Z, m ρ / max 1 |ρ.im|) ≤ 4 * B * (1 + Real.log (U + 2)) := by
      have hKle : (((⌈U⌉₊ : ℕ) : ℝ) + 1) ≤ U + 2 := by
        have hU0 : (0 : ℝ) ≤ U := by linarith [hUinc, hTge, hT0]
        have hlt : ((⌈U⌉₊ : ℕ) : ℝ) < U + 1 :=
          Nat.ceil_lt_add_one (R := ℝ) (a := U) hU0
        exact le_of_lt (by linarith only [hlt] : ((⌈U⌉₊ : ℕ) : ℝ) + 1 < U + 2)
      have hKpos : 0 < (((⌈U⌉₊ : ℕ) : ℝ) + 1) := by positivity
      have hlogK : Real.log (((⌈U⌉₊ : ℕ) : ℝ) + 1) ≤ Real.log (U + 2) :=
        Real.log_le_log hKpos hKle
      have hres := hrow
      simp only [sub_zero] at hres
      calc
        (∑ ρ ∈ Z, m ρ / max 1 |ρ.im|)
            ≤ 4 * B * (1 + Real.log (((⌈U⌉₊ : ℕ) : ℝ) + 1)) := hres
        _ ≤ 4 * B * (1 + Real.log (U + 2)) := by gcongr
    have hzero_le : ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
        16 * Real.sqrt r * B * (1 + Real.log (U + 2)) := by
      let mC : ℂ → ℂ := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
      have hR0ge1 : (1 : ℝ) ≤ (R0 : ℝ) := by
        have h1 : (100 : ℝ) ≤ (T0 + 5) ^ 2 := by nlinarith [hT0]
        exact le_trans (by norm_num : (1 : ℝ) ≤ 100) (h1.trans hR0real)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := hR0ge1.trans (by exact_mod_cast hrRle)
      have hrpos : 0 < (r : ℝ) := by linarith
      have hapos : 0 < a := by
        have h1 : (0 : ℝ) < (a : ℝ) := by linarith [ha_ge, hT10]
        exact_mod_cast h1
      have hsum := norm_sum_le Z
        (fun ρ => mC ρ * ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)
      have hterm : ∀ ρ ∈ Z,
          ‖mC ρ * ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
            4 * Real.sqrt r * (m ρ / max 1 |ρ.im|) := by
        intro ρ hρ
        have hre : ρ.re = 1 / 2 := hGRH q χ ρ (hZ' ρ hρ).1 (hZ' ρ hρ).2.1 (hZ' ρ hρ).2.2.1
        have hnz : ρ ≠ 0 := by
          intro hz
          have h0 := (hZ' ρ hρ).2.1
          rw [hz] at h0
          simp at h0
        have hnrm : 0 < ‖ρ‖ := norm_pos_iff.mpr hnz
        have hnorm_r : ‖(r : ℂ) ^ ρ‖ = Real.sqrt r := by
          rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (by omega : r ≠ 0)), hre]
          exact (Real.sqrt_eq_rpow r).symm
        have hnorm_a : ‖(a : ℂ) ^ ρ‖ = Real.sqrt a := by
          rw [Complex.norm_natCast_cpow_of_pos hapos, hre]
          exact (Real.sqrt_eq_rpow a).symm
        have hsqrt_a_le : Real.sqrt a ≤ Real.sqrt r := by
          apply Real.sqrt_le_sqrt
          exact haR_le
        have hM1 : 1 / ‖ρ‖ ≤ 2 / max 1 |ρ.im| := by
          by_cases him : 1 ≤ |ρ.im|
          · rw [max_eq_right him]
            have hle : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
            have hpos : 0 < |ρ.im| := by linarith
            have h2 : (1 : ℝ) ≤ 2 := by norm_num
            calc
              1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le hpos hle
              _ ≤ 2 / |ρ.im| := div_le_div_of_nonneg_right h2 (by positivity)
          · push_neg at him
            rw [max_eq_left (by linarith)]
            have hnorm_ge : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
              have := Complex.abs_re_le_norm ρ
              rw [abs_of_pos (hZ' ρ hρ).2.1] at this
              rw [hre] at this
              exact this
            have h2 : (1 : ℝ) / ‖ρ‖ ≤ 2 := by
              rw [div_le_iff₀ hnrm]
              nlinarith
            linarith [h2]
        have hfrac : ‖((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
            2 * Real.sqrt r / ‖ρ‖ := by
          rw [norm_div]
          apply div_le_div_of_nonneg_right _ hnrm.le
          calc
            ‖(r : ℂ) ^ ρ - (a : ℂ) ^ ρ‖ ≤ ‖(r : ℂ) ^ ρ‖ + ‖(a : ℂ) ^ ρ‖ :=
              norm_sub_le _ _
            _ = Real.sqrt r + Real.sqrt a := by rw [hnorm_r, hnorm_a]
            _ ≤ Real.sqrt r + Real.sqrt r := by linarith
            _ = 2 * Real.sqrt r := by ring
        have hmnn : 0 ≤ m ρ := hm0 ρ hρ
        calc
          ‖mC ρ * ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖
              = m ρ * ‖((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ := by
                rw [norm_div, norm_mul, norm_div]
                have hnormC : ‖mC ρ‖ = m ρ := by
                  dsimp [mC, m]
                  exact Complex.norm_natCast _
                rw [hnormC]
                ring
          _ ≤ m ρ * (2 * Real.sqrt r / ‖ρ‖) :=
                mul_le_mul_of_nonneg_left hfrac hmnn
          _ = 2 * Real.sqrt r * (m ρ / ‖ρ‖) := by ring
          _ ≤ 2 * Real.sqrt r * ((m ρ / max 1 |ρ.im|) * 2) := by
                have hmfrac : m ρ / ‖ρ‖ ≤ (m ρ / max 1 |ρ.im|) * 2 := by
                  calc
                    m ρ / ‖ρ‖ = m ρ * (1 / ‖ρ‖) := by rw [div_eq_mul_inv, one_div]
                    _ ≤ m ρ * (2 / max 1 |ρ.im|) :=
                        mul_le_mul_of_nonneg_left hM1 hmnn
                    _ = (m ρ / max 1 |ρ.im|) * 2 := by ring
                exact mul_le_mul_of_nonneg_left hmfrac (by positivity)
          _ = 4 * Real.sqrt r * (m ρ / max 1 |ρ.im|) := by ring
      calc
        ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖
            ≤ ∑ ρ ∈ Z, ‖mC ρ * ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ := hsum
        _ ≤ ∑ ρ ∈ Z, 4 * Real.sqrt r * (m ρ / max 1 |ρ.im|) := Finset.sum_le_sum hterm
        _ = 4 * Real.sqrt r * ∑ ρ ∈ Z, m ρ / max 1 |ρ.im| := by
              rw [Finset.mul_sum]
        _ ≤ 4 * Real.sqrt r * (4 * B * (1 + Real.log (U + 2))) := by
              apply mul_le_mul_of_nonneg_left hrow' (by positivity)
        _ = 16 * Real.sqrt r * B * (1 + Real.log (U + 2)) := by ring
    -- bounds on logarithms and the explicit formula error
    have hlog_arg_le : Real.log ((q : ℝ) * (r : ℝ) * U) ≤ 4 * (1 + Real.log M) := by
      have hargpos : 0 < (q : ℝ) * (r : ℝ) * U := by
        have : (0 : ℝ) < r := by
          have hR0ge1 : (1 : ℝ) ≤ (R0 : ℝ) := by
            have h1 : (100 : ℝ) ≤ (T0 + 5) ^ 2 := by nlinarith [hT0]
            exact le_trans (by norm_num : (1 : ℝ) ≤ 100) (h1.trans hR0real)
          exact lt_of_lt_of_le (by norm_num) (hR0ge1.trans (by exact_mod_cast hrRle))
        have hU4 : 0 < U := by linarith [hUinc, hTge, hT0]
        positivity
      have hle : (q : ℝ) * (r : ℝ) * U ≤ M ^ 4 := by
        have hrM' : (r : ℝ) ≤ M := hrM
        have hTle : T ≤ Real.sqrt M := by
          dsimp [T]; exact Real.sqrt_le_sqrt hrM
        have hUle : U ≤ 2 * M := by
          have h1 : U ≤ T + 1 := hUhi
          have h2 : U ≤ Real.sqrt M + 1 := by linarith only [h1, hTle]
          have h3 : Real.sqrt M + 1 ≤ M + 1 := by linarith only [hsqrtM_le]
          have h4 : M + 1 ≤ 2 * M := by linarith only [hM4]
          linarith only [h2, h3, h4]
        have hqM' : (q : ℝ) ≤ M := hqM
        have hr0 : 0 ≤ (r : ℝ) := by positivity
        have hq0 : 0 ≤ (q : ℝ) := by positivity
        have hU0 : 0 ≤ U := by linarith [hUinc, hTge, hT0]
        calc
          (q : ℝ) * (r : ℝ) * U ≤ M * M * (2 * M) := by gcongr
          _ = 2 * M ^ 3 := by ring
          _ ≤ M ^ 4 := by
            have h2M : (2 : ℝ) ≤ M := by linarith only [hM4]
            calc
              2 * M ^ 3 ≤ M * M ^ 3 := by
                apply mul_le_mul_of_nonneg_right h2M (by positivity)
              _ = M ^ 4 := by ring
      have hlog := Real.log_le_log hargpos hle
      rw [Real.log_pow] at hlog
      norm_num at hlog
      linarith only [hlog]
    have hlog_arg_nonneg : 0 ≤ Real.log ((q : ℝ) * (r : ℝ) * U) := by
      have harg1 : (1 : ℝ) ≤ (q : ℝ) * (r : ℝ) * U := by
        have hR0ge1 : (1 : ℝ) ≤ (R0 : ℝ) := by
          have h1 : (100 : ℝ) ≤ (T0 + 5) ^ 2 := by nlinarith [hT0]
          exact le_trans (by norm_num : (1 : ℝ) ≤ 100) (h1.trans hR0real)
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := hR0ge1.trans (by exact_mod_cast hrRle)
        have hU1 : (1 : ℝ) ≤ U := by linarith [hUinc, hTge, hT0]
        have hq0 : 0 ≤ (q : ℝ) := by positivity
        have hr0 : 0 ≤ (r : ℝ) := by positivity
        have hqr1 : (1 : ℝ) ≤ (q : ℝ) * (r : ℝ) := by
          nlinarith only [hq1, hr1, hq0, hr0]
        have hqr0 : 0 ≤ (q : ℝ) * (r : ℝ) := by positivity
        have hmul := mul_le_mul hqr1 hU1 (by norm_num : (0 : ℝ) ≤ 1) hqr0
        simpa using hmul
      exact Real.log_nonneg harg1
    have hTpos : 0 < T := by linarith [hTge, hT0]
    have hrT_eq : (r : ℝ) / T = Real.sqrt r := by
      have hrpos : 0 < (r : ℝ) := by
        have hR0ge1 : (1 : ℝ) ≤ (R0 : ℝ) := by
          have h1 : (100 : ℝ) ≤ (T0 + 5) ^ 2 := by nlinarith [hT0]
          exact le_trans (by norm_num : (1 : ℝ) ≤ 100) (h1.trans hR0real)
        exact lt_of_lt_of_le (by norm_num) (hR0ge1.trans (by exact_mod_cast hrRle))
      have hTne : T ≠ 0 := ne_of_gt hTpos
      rw [div_eq_iff hTne]
      dsimp only [T]
      rw [Real.mul_self_sqrt hrpos.le]
    have hsqr_le : Real.sqrt r ≤ Real.sqrt M := Real.sqrt_le_sqrt hrM
    have hwerr : Cw * (((r : ℝ) / T) * Real.log ((q : ℝ) * (r : ℝ) * U) ^ 2 +
        (1 + Real.log ((q : ℝ) * (r : ℝ) * U)) ^ 2) ≤
        64 * Cw * Real.sqrt M * (1 + Real.log M) ^ 2 := by
      have hX := hlog_arg_le
      have hX0 := hlog_arg_nonneg
      have hLnn : 0 ≤ 1 + Real.log M := by linarith only [hlogM0]
      have h1log : 1 + Real.log ((q : ℝ) * (r : ℝ) * U) ≤ 5 * (1 + Real.log M) := by
        linarith only [hX, hlogM0]
      have hXsq : Real.log ((q : ℝ) * (r : ℝ) * U) ^ 2 ≤ 16 * (1 + Real.log M) ^ 2 := by
        have hsq := pow_le_pow_left₀ hX0 hX 2
        have hR : (4 * (1 + Real.log M)) ^ 2 = 16 * (1 + Real.log M) ^ 2 := by ring
        rwa [hR] at hsq
      have h1sq : (1 + Real.log ((q : ℝ) * (r : ℝ) * U)) ^ 2 ≤
          25 * (1 + Real.log M) ^ 2 := by
        have hnn : 0 ≤ 1 + Real.log ((q : ℝ) * (r : ℝ) * U) := by linarith only [hX0]
        have hsq := pow_le_pow_left₀ hnn h1log 2
        have hR : (5 * (1 + Real.log M)) ^ 2 = 25 * (1 + Real.log M) ^ 2 := by ring
        rwa [hR] at hsq
      have hfirst : ((r : ℝ) / T) * Real.log ((q : ℝ) * (r : ℝ) * U) ^ 2 ≤
          16 * Real.sqrt M * (1 + Real.log M) ^ 2 := by
        rw [hrT_eq]
        calc
          Real.sqrt r * Real.log ((q : ℝ) * (r : ℝ) * U) ^ 2
              ≤ Real.sqrt M * (16 * (1 + Real.log M) ^ 2) := by
                exact mul_le_mul hsqr_le hXsq (by positivity) (Real.sqrt_nonneg M)
          _ = 16 * Real.sqrt M * (1 + Real.log M) ^ 2 := by ring
      have hsecond : (1 + Real.log ((q : ℝ) * (r : ℝ) * U)) ^ 2 ≤
          25 * Real.sqrt M * (1 + Real.log M) ^ 2 := by
        have hfac : 0 ≤ 25 * (1 + Real.log M) ^ 2 := by
          have : 0 ≤ 1 + Real.log M := by linarith only [hlogM0]
          positivity
        calc
          (1 + Real.log ((q : ℝ) * (r : ℝ) * U)) ^ 2
              ≤ 25 * (1 + Real.log M) ^ 2 := h1sq
          _ = 25 * (1 + Real.log M) ^ 2 * 1 := by ring
          _ ≤ 25 * (1 + Real.log M) ^ 2 * Real.sqrt M :=
                mul_le_mul_of_nonneg_left hsqrtM1 hfac
          _ = 25 * Real.sqrt M * (1 + Real.log M) ^ 2 := by ring
      have hsum : ((r : ℝ) / T) * Real.log ((q : ℝ) * (r : ℝ) * U) ^ 2 +
          (1 + Real.log ((q : ℝ) * (r : ℝ) * U)) ^ 2 ≤
          41 * Real.sqrt M * (1 + Real.log M) ^ 2 := by
        linarith only [hfirst, hsecond]
      calc
        Cw * (((r : ℝ) / T) * Real.log ((q : ℝ) * (r : ℝ) * U) ^ 2 +
            (1 + Real.log ((q : ℝ) * (r : ℝ) * U)) ^ 2)
            ≤ Cw * (41 * Real.sqrt M * (1 + Real.log M) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum hCw.le
        _ ≤ 64 * Cw * Real.sqrt M * (1 + Real.log M) ^ 2 := by
              have hfactor : 0 ≤ Real.sqrt M * (1 + Real.log M) ^ 2 := by
                apply mul_nonneg (Real.sqrt_nonneg M) (sq_nonneg _)
              have hcoef : 41 * Cw ≤ 64 * Cw := by
                have := mul_le_mul_of_nonneg_right (show (41 : ℝ) ≤ 64 by norm_num) hCw.le
                linarith only [this]
              calc
                Cw * (41 * Real.sqrt M * (1 + Real.log M) ^ 2)
                    = (41 * Cw) * (Real.sqrt M * (1 + Real.log M) ^ 2) := by ring
                _ ≤ (64 * Cw) * (Real.sqrt M * (1 + Real.log M) ^ 2) :=
                      mul_le_mul_of_nonneg_right hcoef hfactor
                _ = 64 * Cw * Real.sqrt M * (1 + Real.log M) ^ 2 := by ring
    have hexp2_ge7 : (7 : ℝ) ≤ Real.exp 2 := by
      have hsplit : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have hgt : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hsq := mul_le_mul hgt hgt (by norm_num : (0 : ℝ) ≤ 2.7) hpos.le
      norm_num at hsq
      rw [hsplit]
      linarith only [hsq]
    have hB_le : B ≤ 4 * A * (1 + Real.log M) := by
      have harg1 : (1 : ℝ) ≤ (q : ℝ) * (U + 4) := hlogarg
      have hTle : T ≤ Real.sqrt M := by
        dsimp [T]; exact Real.sqrt_le_sqrt hrM
      have hUle : U + 4 ≤ 6 * M := by
        have h1 : U ≤ T + 1 := hUhi
        have h2 : U + 4 ≤ Real.sqrt M + 5 := by linarith only [h1, hTle]
        have h3 : Real.sqrt M + 5 ≤ M + 5 := by linarith only [hsqrtM_le]
        have h4 : M + 5 ≤ 6 * M := by linarith only [hM4]
        linarith only [h2, h3, h4]
      have hle : (q : ℝ) * (U + 4) ≤ 6 * M ^ 2 := by
        have hq0 : 0 ≤ (q : ℝ) := by positivity
        have hU4nn : 0 ≤ U + 4 := by linarith only [hU.1, hTge, hT0]
        have hqU : (q : ℝ) * (U + 4) ≤ M * (U + 4) :=
          mul_le_mul_of_nonneg_right hqM hU4nn
        have hMU : M * (U + 4) ≤ M * (6 * M) :=
          mul_le_mul_of_nonneg_left hUle hM0.le
        have hM2 : M * (6 * M) = 6 * M ^ 2 := by ring
        linarith only [hqU, hMU, hM2]
      have hlog := Real.log_le_log (by linarith only [harg1] : 0 < (q : ℝ) * (U + 4)) hle
      have hlog6 : Real.log (6 * M ^ 2) = Real.log 6 + 2 * Real.log M := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hM0.ne'), Real.log_pow]
        norm_num
      have hexp2_ge6 : (6 : ℝ) ≤ Real.exp 2 := by linarith only [hexp2_ge7]
      have hlog6le : Real.log 6 ≤ 2 := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 6) hexp2_ge6
        simpa using this
      have hlogbound : Real.log ((q : ℝ) * (U + 4)) ≤ 4 * (1 + Real.log M) := by
        linarith only [hlog, hlog6, hlog6le, hlogM0]
      calc
        B = A * Real.log ((q : ℝ) * (U + 4)) := rfl
        _ ≤ A * (4 * (1 + Real.log M)) := mul_le_mul_of_nonneg_left hlogbound hA0
        _ = 4 * A * (1 + Real.log M) := by ring
    have hlogU_le : 1 + Real.log (U + 2) ≤ 4 * (1 + Real.log M) := by
      have hU2pos : 0 < U + 2 := by linarith [hUinc, hTge, hT0]
      have hTle : T ≤ Real.sqrt M := by
        dsimp [T]; exact Real.sqrt_le_sqrt hrM
      have hUle : U + 2 ≤ 4 * M := by
        have h1 : U ≤ T + 1 := hUhi
        have h2 : U + 2 ≤ Real.sqrt M + 3 := by linarith only [h1, hTle]
        have h3 : Real.sqrt M + 3 ≤ M + 3 := by linarith only [hsqrtM_le]
        have h4 : M + 3 ≤ 4 * M := by linarith only [hM4]
        linarith only [h2, h3, h4]
      have hlog := Real.log_le_log hU2pos hUle
      have hlog4 : Real.log (4 * M) = Real.log 4 + Real.log M := by
        rw [Real.log_mul (by norm_num) hM0.ne']
      have hexp2_ge4 : (4 : ℝ) ≤ Real.exp 2 := by linarith only [hexp2_ge7]
      have hlog4le : Real.log 4 ≤ 2 := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hexp2_ge4
        simpa using this
      linarith only [hlog, hlog4, hlog4le, hlogM0]
    have hzero_final : ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
        256 * (A + 1) * Real.sqrt M * (1 + Real.log M) ^ 2 := by
      have hBnn : 0 ≤ B := hB0
      have hLU0 : 0 ≤ 1 + Real.log (U + 2) := by
        apply add_nonneg zero_le_one
        apply Real.log_nonneg
        linarith [hUinc, hTge, hT0]
      have h1 : 16 * Real.sqrt r * B * (1 + Real.log (U + 2)) ≤
          16 * Real.sqrt M * (4 * A * (1 + Real.log M)) *
            (4 * (1 + Real.log M)) := by
        gcongr
      have h2 : 16 * Real.sqrt M * (4 * A * (1 + Real.log M)) *
            (4 * (1 + Real.log M)) =
          256 * A * Real.sqrt M * (1 + Real.log M) ^ 2 := by ring
      have h3 : 256 * A * Real.sqrt M * (1 + Real.log M) ^ 2 ≤
          256 * (A + 1) * Real.sqrt M * (1 + Real.log M) ^ 2 := by
        have hfac : 0 ≤ Real.sqrt M * (1 + Real.log M) ^ 2 := by positivity
        have hcoef : 256 * A ≤ 256 * (A + 1) := by linarith only []
        calc
          256 * A * Real.sqrt M * (1 + Real.log M) ^ 2
              = (256 * A) * (Real.sqrt M * (1 + Real.log M) ^ 2) := by ring
          _ ≤ (256 * (A + 1)) * (Real.sqrt M * (1 + Real.log M) ^ 2) :=
                mul_le_mul_of_nonneg_right hcoef hfac
          _ = 256 * (A + 1) * Real.sqrt M * (1 + Real.log M) ^ 2 := by ring
      exact hzero_le.trans (h1.trans (le_of_eq h2 |>.trans h3))
    have hwin_norm : ‖∑ n ∈ Finset.Ico (a + 1) (r + 1), f n‖ ≤
        64 * Cw * Real.sqrt M * (1 + Real.log M) ^ 2 +
          256 * (A + 1) * Real.sqrt M * (1 + Real.log M) ^ 2 := by
      rw [← hwinIco]
      have hzero_sum_eq :
          (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
              ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) =
          (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
              ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) := rfl
      have hsplit_norm : LeanLab.PNTPort.Gallagher.win f (r + 1) (r - a) r =
          (LeanLab.PNTPort.Gallagher.win f (r + 1) (r - a) r + 
            ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
              ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) -
            ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
              ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ := by ring
      have hform' := hwin a r (r + 1) ha_ge har (Nat.lt_succ_self r)
      have hform'' : ‖LeanLab.PNTPort.Gallagher.win f (r + 1) (r - a) r +
          ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
          Cw * (((r : ℝ) / T) * Real.log ((q : ℝ) * (r : ℝ) * U) ^ 2 +
            (1 + Real.log ((q : ℝ) * (r : ℝ) * U)) ^ 2) := by
        simpa only [f] using hform'
      calc
        ‖LeanLab.PNTPort.Gallagher.win f (r + 1) (r - a) r‖
            ≤ ‖LeanLab.PNTPort.Gallagher.win f (r + 1) (r - a) r +
                ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
                  ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ +
              ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
                  ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ := by
                have := norm_sub_le
                  (LeanLab.PNTPort.Gallagher.win f (r + 1) (r - a) r +
                    ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
                      ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)
                  (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
                      ((r : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)
                simpa only [add_sub_cancel_right] using this
        _ ≤ Cw * (((r : ℝ) / T) * Real.log ((q : ℝ) * (r : ℝ) * U) ^ 2 +
              (1 + Real.log ((q : ℝ) * (r : ℝ) * U)) ^ 2) +
            256 * (A + 1) * Real.sqrt M * (1 + Real.log M) ^ 2 :=
              add_le_add hform'' hzero_final
        _ ≤ 64 * Cw * Real.sqrt M * (1 + Real.log M) ^ 2 +
            256 * (A + 1) * Real.sqrt M * (1 + Real.log M) ^ 2 :=
              add_le_add hwerr le_rfl
    calc
      ‖∑ n ∈ Finset.range (r + 1), f n‖
          = ‖(∑ n ∈ Finset.range (a + 1), f n) +
              ∑ n ∈ Finset.Ico (a + 1) (r + 1), f n‖ := by rw [hsplit]
      _ ≤ ‖∑ n ∈ Finset.range (a + 1), f n‖ +
            ‖∑ n ∈ Finset.Ico (a + 1) (r + 1), f n‖ := norm_add_le _ _
      _ ≤ 3 * Real.sqrt M * (1 + Real.log M) +
            (64 * Cw * Real.sqrt M * (1 + Real.log M) ^ 2 +
              256 * (A + 1) * Real.sqrt M * (1 + Real.log M) ^ 2) :=
            add_le_add hQa hwin_norm
      _ ≤ Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by
            have hlog1 : 1 ≤ 1 + Real.log M := by linarith only [hlogM0]
            have hsqM : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
            have hA1 : 0 ≤ A + 1 := by linarith only [hA0]
            have hCw0 : 0 ≤ Cw := hCw.le
            have hlin : 3 * Real.sqrt M * (1 + Real.log M) ≤
                3 * Real.sqrt M * (1 + Real.log M) ^ 2 := by
              have hsq : (1 + Real.log M) ≤ (1 + Real.log M) ^ 2 := by
                nlinarith only [hlog1]
              have hnn : 0 ≤ 3 * Real.sqrt M := by positivity
              exact mul_le_mul_of_nonneg_left hsq hnn
            have hcoef : (3 + 64 * Cw + 256 * (A + 1)) ≤ Cp := by
              dsimp only [Cp]
              have : 0 ≤ (R0 : ℝ) + 1 := by positivity
              linarith only [this]
            have hfactor : 0 ≤ Real.sqrt M * (1 + Real.log M) ^ 2 := by positivity
            have hsumcoef := mul_le_mul_of_nonneg_right hcoef hfactor
            calc
              3 * Real.sqrt M * (1 + Real.log M) +
                  (64 * Cw * Real.sqrt M * (1 + Real.log M) ^ 2 +
                    256 * (A + 1) * Real.sqrt M * (1 + Real.log M) ^ 2)
                  ≤ 3 * Real.sqrt M * (1 + Real.log M) ^ 2 +
                    (64 * Cw * Real.sqrt M * (1 + Real.log M) ^ 2 +
                      256 * (A + 1) * Real.sqrt M * (1 + Real.log M) ^ 2) := by
                    linarith only [hlin]
              _ = (3 + 64 * Cw + 256 * (A + 1)) * Real.sqrt M *
                    (1 + Real.log M) ^ 2 := by ring
              _ ≤ Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by
                    calc
                      (3 + 64 * Cw + 256 * (A + 1)) * Real.sqrt M *
                          (1 + Real.log M) ^ 2
                          = (3 + 64 * Cw + 256 * (A + 1)) *
                              (Real.sqrt M * (1 + Real.log M) ^ 2) := by ring
                      _ ≤ Cp * (Real.sqrt M * (1 + Real.log M) ^ 2) := hsumcoef
                      _ = Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by ring

private lemma e_period_int_k7q2 (x : ℝ) (n : ℤ) :
    LeanLab.Perelli1996.Kernel.e (x + n) = LeanLab.Perelli1996.Kernel.e x := by
  unfold LeanLab.Perelli1996.Kernel.e
  have harg : Complex.I * (((2 * Real.pi * (x + n) : ℝ) : ℂ)) =
      Complex.I * (((2 * Real.pi * x : ℝ) : ℂ)) +
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma twistedRemainder_periodic_k7q2 (M : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    Function.Periodic (fun η : ℝ =>
      LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η) 1 := by
  intro η
  unfold LeanLab.Perelli1996.Decomp582a.twistedRemainder LeanLab.Perelli1996.Kernel.T
  have hterm (n : ℕ) : LeanLab.Perelli1996.Kernel.e (((n : ℝ) * (η + 1))) =
      LeanLab.Perelli1996.Kernel.e (((n : ℝ) * η)) := by
    rw [show (n : ℝ) * (η + 1) = (n : ℝ) * η + (n : ℤ) by push_cast; ring]
    exact e_period_int_k7q2 _ _
  simp only [Nat.zero_add]
  simp_rw [hterm]

private lemma sq_add_le_two_k7q2 (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - b)]

private lemma win_shift_iff_k7q2 (m L n : ℕ) :
    m < n + L ↔ m + 1 - L ≤ n := by
  constructor
  · intro h
    by_cases hL : L ≤ m + 1
    · have heq : m + 1 - L + L = m + 1 := Nat.sub_add_cancel hL
      omega
    · have hsub : m + 1 - L = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hL)
      omega
  · intro h
    by_cases hL : L ≤ m + 1
    · have heq : m + 1 - L + L = m + 1 := Nat.sub_add_cancel hL
      omega
    · have hsub : m + 1 - L = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hL)
      omega

private lemma win_eq_prefix_sub_k7q2 (f : ℕ → ℂ) (M L m : ℕ) (hm : m ≤ M + L) :
    LeanLab.PNTPort.Gallagher.win f (M + 1) L m =
      (∑ n ∈ Finset.range (min (M + 1) (m + 1)), f n) -
        ∑ n ∈ Finset.range (max 0 (m + 1 - L)), f n := by
  classical
  unfold LeanLab.PNTPort.Gallagher.win
  let lo := max 0 (m + 1 - L)
  let hi := min (M + 1) (m + 1)
  have hlo_le_hi : lo ≤ hi := by
    have h2 : m + 1 - L ≤ M + 1 := (win_shift_iff_k7q2 m L (M + 1)).mp (by omega)
    have h1 : m + 1 - L ≤ m + 1 := Nat.sub_le _ _
    exact le_min (max_le (Nat.zero_le _) h2) (max_le (Nat.zero_le _) h1)
  have hset : (Finset.range (M + 1)).filter (fun n => n ≤ m ∧ m < n + L) =
      Finset.Ico lo hi := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lo, hi,
      max_le_iff, lt_min_iff, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hnM, hnm, hml⟩
      exact ⟨⟨Nat.zero_le n, (win_shift_iff_k7q2 m L n).mp hml⟩, hnM, hnm⟩
    · rintro ⟨⟨-, hnl⟩, hnM, hnm⟩
      exact ⟨hnM, hnm, (win_shift_iff_k7q2 m L n).mpr hnl⟩
  rw [hset]
  exact eq_sub_of_add_eq (by
    rw [add_comm]
    exact Finset.sum_range_add_sum_Ico f hlo_le_hi)

private theorem win_point_bound_k7q2 (hGRH : GRH) :
    ∃ Cp Mp : ℝ, 0 < Cp ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (M L m : ℕ), Mp ≤ (M : ℝ) → (q : ℝ) ≤ (M : ℝ) →
      Real.exp 1 ≤ (M : ℝ) → m ≤ M + L →
      ‖LeanLab.PNTPort.Gallagher.win
          (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0))
          (M + 1) L m‖ ≤
        2 * Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by
  obtain ⟨Cp, Mp, hCp, hpref⟩ := prefix_point_bound_k7q2 hGRH
  refine ⟨Cp, Mp, hCp, ?_⟩
  intro q _ χ M L m hM hqM hMexp hmML
  let f : ℕ → ℂ := fun n =>
    (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)
  have hM1 : 1 ≤ M := by
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) :=
      (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hMexp
    exact_mod_cast hMge1
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
  let lo := max 0 (m + 1 - L)
  let hi := min (M + 1) (m + 1)
  have hhi_le : hi ≤ M + 1 := min_le_left _ _
  have hhi_pos : 1 ≤ hi := by
    dsimp only [hi]
    exact le_min (Nat.succ_le_succ (Nat.zero_le M)) (Nat.succ_le_succ (Nat.zero_le m))
  let rhi := hi - 1
  have hrhi_le : (rhi : ℝ) ≤ (M : ℝ) := by
    have : rhi ≤ M := by dsimp [rhi]; omega
    exact_mod_cast this
  have hhi_sum : (∑ n ∈ Finset.range hi, f n) =
      ∑ n ∈ Finset.range (rhi + 1), f n := by
    dsimp only [rhi]
    rw [Nat.sub_add_cancel hhi_pos]
  have hup : ‖∑ n ∈ Finset.range hi, f n‖ ≤
      Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by
    rw [hhi_sum]
    exact hpref q χ M rhi hM hqM hrhi_le
  have hlo_le_hi : lo ≤ hi := by
    dsimp [lo, hi]
    omega
  have hlow : ‖∑ n ∈ Finset.range lo, f n‖ ≤
      Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by
    by_cases hlo0 : lo = 0
    · rw [hlo0]
      simp
      have hCp0 : 0 ≤ Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by positivity
      exact hCp0
    · have hlolehi : lo ≤ hi := hlo_le_hi
      have hlo_le_M1 : lo ≤ M + 1 := hlolehi.trans hhi_le
      let rlo := lo - 1
      have hrlo_le : (rlo : ℝ) ≤ (M : ℝ) := by
        have : rlo ≤ M := by dsimp [rlo]; omega
        exact_mod_cast this
      have hlo_pos : 1 ≤ lo := Nat.one_le_iff_ne_zero.mpr hlo0
      have hlo_sum : (∑ n ∈ Finset.range lo, f n) =
          ∑ n ∈ Finset.range (rlo + 1), f n := by
        dsimp only [rlo]
        rw [Nat.sub_add_cancel hlo_pos]
      rw [hlo_sum]
      exact hpref q χ M rlo hM hqM hrlo_le
  have hwin_eq := win_eq_prefix_sub_k7q2 f M L m hmML
  change ‖LeanLab.PNTPort.Gallagher.win f (M + 1) L m‖ ≤ _
  rw [hwin_eq]
  calc
    ‖(∑ n ∈ Finset.range hi, f n) - ∑ n ∈ Finset.range lo, f n‖
        ≤ ‖∑ n ∈ Finset.range hi, f n‖ + ‖∑ n ∈ Finset.range lo, f n‖ :=
          norm_sub_le _ _
    _ ≤ Cp * Real.sqrt M * (1 + Real.log M) ^ 2 +
          Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := add_le_add hup hlow
    _ = 2 * Cp * Real.sqrt M * (1 + Real.log M) ^ 2 := by ring

private theorem window_sum_bound_k7q2 (hGRH : GRH) :
    ∃ Cwin Mwin : ℝ, 0 < Cwin ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (M L : ℕ),
      Mwin ≤ (M : ℝ) → (q : ℝ) ≤ (M : ℝ) → 1 ≤ L → (q : ℝ) ≤ 8 * (L : ℝ) →
      (∑ m ∈ Finset.range (M + 1 + L),
        ‖LeanLab.PNTPort.Gallagher.win
          (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0))
          (M + 1) L m‖ ^ 2) ≤
        Cwin * (M : ℝ) * (L : ℝ) * (Real.log ((M : ℝ) + 2)) ^ 4 := by
  classical
  obtain ⟨Cw, T0, hCw, hT0, hcommon⟩ :=
    common_window_formula_k7q2 hGRH
  obtain ⟨Cp, Mp, hCp, hwinpt⟩ := win_point_bound_k7q2 hGRH
  obtain ⟨Cs, hCs, hsample⟩ := sampled_zero_block_k7q2 hGRH
  let CA : ℝ := max 8 ((Nat.ceil (2 * T0) : ℕ) : ℝ)
  have hCA0 : 0 ≤ CA := by positivity
  have hCA8 : (8 : ℝ) ≤ CA := le_max_left _ _
  have hCAc : ((Nat.ceil (2 * T0) : ℕ) : ℝ) ≤ CA := le_max_right _ _
  let Cblk : ℝ := 2 * Cs + 16384 * Cw ^ 2
  have hCblk0 : 0 ≤ Cblk := by dsimp [Cblk]; positivity
  let Cwin : ℝ := 192 * Cp ^ 2 + 64 * Cp ^ 2 * (CA + 2) + 2 * Cblk + 1
  have hCwin0 : 0 < Cwin := by
    dsimp [Cwin]
    positivity
  let Mwin : ℝ := max Mp (max (Real.exp 1) 4)
  refine ⟨Cwin, Mwin, hCwin0, ?_⟩
  intro q _ χ M L hMwin hqM hL1 hq8L
  have hM : Mp ≤ (M : ℝ) := le_trans (le_max_left _ _) hMwin
  have hMexp : Real.exp 1 ≤ (M : ℝ) :=
    le_trans ((le_max_left _ _).trans (le_max_right _ _)) hMwin
  have hM4 : (4 : ℝ) ≤ (M : ℝ) :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) hMwin
  have hMpos : (0 : ℝ) < M := by linarith
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have h8Lle : 8 ≤ 8 * L := by simpa using Nat.mul_le_mul_left 8 hL1
  let Lx : ℝ := Real.log ((M : ℝ) + 2)
  have hLx1 : 1 ≤ Lx := by
    dsimp only [Lx]
    simpa using Real.log_le_log (Real.exp_pos 1) (by linarith [hMexp])
  have hLx0 : 0 ≤ Lx := by linarith
  have hlogM_le : Real.log (M : ℝ) ≤ Lx := by
    dsimp only [Lx]
    exact Real.log_le_log hMpos (by linarith)
  let f : ℕ → ℂ := fun n =>
    (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)
  let Wg : ℕ → ℝ := fun m => ‖LeanLab.PNTPort.Gallagher.win f (M + 1) L m‖ ^ 2
  let Bwin : ℝ := 64 * Cp ^ 2 * (M : ℝ) * Lx ^ 4
  have hBwin0 : 0 ≤ Bwin := by dsimp [Bwin]; positivity
  have hpt (m : ℕ) (hm : m ≤ M + L) : Wg m ≤ Bwin := by
    have h := hwinpt q χ M L m hM hqM hMexp hm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hsq' : Wg m ≤ (2 * Cp * Real.sqrt M * (1 + Real.log M) ^ 2) ^ 2 := by
      simpa only [Wg, f] using hsq
    have hsqM : (Real.sqrt M) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
    have hsquare : (2 * Cp * Real.sqrt M * (1 + Real.log M) ^ 2) ^ 2 =
        4 * Cp ^ 2 * (M : ℝ) * (1 + Real.log M) ^ 4 := by
      calc
        (2 * Cp * Real.sqrt M * (1 + Real.log M) ^ 2) ^ 2
            = 4 * Cp ^ 2 * (Real.sqrt M) ^ 2 * ((1 + Real.log M) ^ 2) ^ 2 := by ring
        _ = 4 * Cp ^ 2 * (M : ℝ) * (1 + Real.log M) ^ 4 := by
            rw [hsqM]
            ring
    have hbase0 : 0 ≤ 1 + Real.log M := by
      have : 0 ≤ Real.log M := Real.log_nonneg (by
        have hm1 : (1 : ℝ) ≤ (M : ℝ) := by
          have := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hMexp
          exact this
        exact hm1)
      linarith
    have h16 : (1 + Real.log M) ^ 4 ≤ 16 * Lx ^ 4 := by
      have hle : 1 + Real.log M ≤ 2 * Lx := by linarith
      have hpow := pow_le_pow_left₀ hbase0 hle 4
      have h2 : (2 * Lx) ^ 4 = 16 * Lx ^ 4 := by ring
      exact hpow.trans (le_of_eq h2)
    calc
      Wg m ≤ 4 * Cp ^ 2 * (M : ℝ) * (1 + Real.log M) ^ 4 :=
        hsq'.trans (le_of_eq hsquare)
      _ ≤ 4 * Cp ^ 2 * (M : ℝ) * (16 * Lx ^ 4) := by
        apply mul_le_mul_of_nonneg_left h16
        positivity
      _ = Bwin := by dsimp [Bwin]; ring
  have hgoal_change :
      (∑ m ∈ Finset.range (M + 1 + L),
        ‖LeanLab.PNTPort.Gallagher.win
          (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0))
          (M + 1) L m‖ ^ 2) ≤ Cwin * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by
    change (∑ m ∈ Finset.range (M + 1 + L), Wg m) ≤ Cwin * (M : ℝ) * (L : ℝ) * Lx ^ 4
    by_cases hLM : M ≤ L
    · have hcast : ((M + 1 + L : ℕ) : ℝ) ≤ 3 * (L : ℝ) := by
        have hML : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLM
        push_cast
        linarith
      calc
        (∑ m ∈ Finset.range (M + 1 + L), Wg m)
            ≤ ∑ _m ∈ Finset.range (M + 1 + L), Bwin := by
              apply Finset.sum_le_sum
              intro m hm
              apply hpt m
              have := Finset.mem_range.mp hm
              omega
        _ = ((M + 1 + L : ℕ) : ℝ) * Bwin := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (3 * (L : ℝ)) * Bwin := by
              exact mul_le_mul_of_nonneg_right hcast hBwin0
        _ = 192 * Cp ^ 2 * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by
              dsimp [Bwin]; ring
        _ ≤ Cwin * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by
              have hcoef : 192 * Cp ^ 2 ≤ Cwin := by
                dsimp [Cwin]
                have h1 : 0 ≤ 64 * Cp ^ 2 * (CA + 2) := by positivity
                have h2 : 0 ≤ 2 * Cblk := by linarith [hCblk0]
                linarith
              have hfac : 0 ≤ (M : ℝ) * (L : ℝ) * Lx ^ 4 := by positivity
              calc
                192 * Cp ^ 2 * (M : ℝ) * (L : ℝ) * Lx ^ 4
                    = (192 * Cp ^ 2) * ((M : ℝ) * (L : ℝ) * Lx ^ 4) := by ring
                _ ≤ Cwin * ((M : ℝ) * (L : ℝ) * Lx ^ 4) :=
                    mul_le_mul_of_nonneg_right hcoef hfac
                _ = Cwin * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by ring
    · have hLM' : L < M := Nat.lt_of_not_le hLM
      let E : ℕ := M - L + 1
      have hE : E + L = M + 1 := by dsimp [E]; omega
      let A0 : ℕ := max (8 * L) (Nat.ceil (2 * T0))
      have hA0_ge8L : 8 * L ≤ A0 := le_max_left _ _
      have hA0_ceil : Nat.ceil (2 * T0) ≤ A0 := le_max_right _ _
      have hA0_ge8 : 8 ≤ A0 := by omega
      have hA0_le : (A0 : ℝ) ≤ CA * (L : ℝ) := by
        dsimp only [A0, CA]
        rw [Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
        rw [max_le_iff]
        constructor
        · exact mul_le_mul_of_nonneg_right hCA8 (by linarith only [hL1R])
        · refine le_trans hCAc ?_
          simpa using mul_le_mul_of_nonneg_left hL1R hCA0
      have hA0_8L_R : 8 * (L : ℝ) ≤ (A0 : ℝ) := by
        exact_mod_cast hA0_ge8L
      have hA0_2T0 : 2 * T0 ≤ (A0 : ℝ) := by
        have h1 := Nat.le_ceil (2 * T0)
        have h2 : ((Nat.ceil (2 * T0) : ℕ) : ℝ) ≤ (A0 : ℝ) := by exact_mod_cast hA0_ceil
        exact h1.trans h2
      have hA0_pos : (0 : ℝ) < A0 := by
        have : (8 : ℝ) ≤ (A0 : ℝ) := by exact_mod_cast hA0_ge8
        linarith
      by_cases hAE : E ≤ A0
      · have hcount : ((M + 1 + L : ℕ) : ℝ) ≤ (CA + 2) * (L : ℝ) := by
          have hMeq : M + 1 + L = E + 2 * L := by
            have := hE
            omega
          rw [hMeq]
          push_cast
          have hER : (E : ℝ) ≤ (A0 : ℝ) := by exact_mod_cast hAE
          nlinarith [hA0_le, hER, hL1R]
        calc
          (∑ m ∈ Finset.range (M + 1 + L), Wg m)
              ≤ ∑ _m ∈ Finset.range (M + 1 + L), Bwin := by
                apply Finset.sum_le_sum
                intro m hm
                apply hpt m
                have := Finset.mem_range.mp hm
                omega
          _ = ((M + 1 + L : ℕ) : ℝ) * Bwin := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((CA + 2) * (L : ℝ)) * Bwin := by
                exact mul_le_mul_of_nonneg_right hcount hBwin0
          _ = 64 * Cp ^ 2 * (CA + 2) * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by
                dsimp [Bwin]; ring
          _ ≤ Cwin * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by
                have hcoef : 64 * Cp ^ 2 * (CA + 2) ≤ Cwin := by
                  dsimp [Cwin]
                  have h1 : 0 ≤ 192 * Cp ^ 2 := by positivity
                  have h2 : 0 ≤ 2 * Cblk := by linarith [hCblk0]
                  linarith
                have hfac : 0 ≤ (M : ℝ) * (L : ℝ) * Lx ^ 4 := by positivity
                calc
                  64 * Cp ^ 2 * (CA + 2) * (M : ℝ) * (L : ℝ) * Lx ^ 4
                      = (64 * Cp ^ 2 * (CA + 2)) *
                          ((M : ℝ) * (L : ℝ) * Lx ^ 4) := by ring
                  _ ≤ Cwin * ((M : ℝ) * (L : ℝ) * Lx ^ 4) :=
                      mul_le_mul_of_nonneg_right hcoef hfac
                  _ = Cwin * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by ring
      · have hAE' : A0 < E := Nat.lt_of_not_le hAE
        let F : ℕ → ℝ := fun n => Wg (n + L)
        have hdecomp :
            (∑ m ∈ Finset.range (M + 1 + L), Wg m) =
              (∑ m ∈ Finset.range L, Wg m) +
                ((∑ k ∈ Finset.range E, F k) +
                  ∑ j ∈ Finset.range L, Wg (M + 1 + j)) := by
          have h1 := (Finset.sum_range_add_sum_Ico Wg
            (show L ≤ M + 1 + L by omega)).symm
          have h2 := (Finset.sum_Ico_consecutive Wg
            (show L ≤ M + 1 by omega)
            (show M + 1 ≤ M + 1 + L by omega)).symm
          have hmid : (∑ m ∈ Finset.Ico L (M + 1), Wg m) =
              ∑ k ∈ Finset.range E, F k := by
            have hsum := Finset.sum_Ico_eq_sum_range Wg L (M + 1)
            have hdiff : (M + 1) - L = E := by dsimp [E]; omega
            rw [hdiff] at hsum
            rw [hsum]
            apply Finset.sum_congr rfl
            intro k _
            dsimp [F]
            rw [Nat.add_comm]
          have htail : (∑ m ∈ Finset.Ico (M + 1) (M + 1 + L), Wg m) =
              ∑ j ∈ Finset.range L, Wg (M + 1 + j) := by
            have hsum := Finset.sum_Ico_eq_sum_range Wg (M + 1) (M + 1 + L)
            have hdiff : (M + 1 + L) - (M + 1) = L := by omega
            rw [hdiff] at hsum
            exact hsum
          rw [h1, h2, hmid, htail]
        have hsplitE : (∑ k ∈ Finset.range E, F k) =
            (∑ k ∈ Finset.range A0, F k) +
              ∑ n ∈ Finset.Ico A0 E, F n :=
          (Finset.sum_range_add_sum_Ico F (le_of_lt hAE')).symm
        have hsmall1 : (∑ m ∈ Finset.range L, Wg m) ≤ (L : ℝ) * Bwin := by
          calc
            _ ≤ ∑ _m ∈ Finset.range L, Bwin := by
                  apply Finset.sum_le_sum
                  intro m hm
                  apply hpt m
                  have := Finset.mem_range.mp hm
                  omega
            _ = (L : ℝ) * Bwin := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsmall2 : (∑ k ∈ Finset.range A0, F k) ≤ (A0 : ℝ) * Bwin := by
          calc
            _ ≤ ∑ _k ∈ Finset.range A0, Bwin := by
                  apply Finset.sum_le_sum
                  intro k hk
                  dsimp only [F]
                  apply hpt (k + L)
                  have hkE : k < E := by
                    have := Finset.mem_range.mp hk
                    omega
                  omega
            _ = (A0 : ℝ) * Bwin := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsmall3 : (∑ j ∈ Finset.range L, Wg (M + 1 + j)) ≤
            (L : ℝ) * Bwin := by
          calc
            _ ≤ ∑ _j ∈ Finset.range L, Bwin := by
                  apply Finset.sum_le_sum
                  intro j hj
                  apply hpt (M + 1 + j)
                  have := Finset.mem_range.mp hj
                  omega
            _ = (L : ℝ) * Bwin := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsmall_total : (∑ m ∈ Finset.range L, Wg m) +
              (∑ k ∈ Finset.range A0, F k) +
                ∑ j ∈ Finset.range L, Wg (M + 1 + j) ≤
            (CA + 2) * (L : ℝ) * Bwin := by
          have hsum_le : (∑ m ∈ Finset.range L, Wg m) +
                (∑ k ∈ Finset.range A0, F k) +
                  ∑ j ∈ Finset.range L, Wg (M + 1 + j) ≤
              (L : ℝ) * Bwin + (A0 : ℝ) * Bwin + (L : ℝ) * Bwin := by
            linarith [hsmall1, hsmall2, hsmall3]
          have hcard : (L : ℝ) + (A0 : ℝ) + (L : ℝ) ≤ (CA + 2) * (L : ℝ) := by
            nlinarith [hA0_le, hL1R]
          calc
            _ ≤ (L : ℝ) * Bwin + (A0 : ℝ) * Bwin + (L : ℝ) * Bwin := hsum_le
            _ = ((L : ℝ) + (A0 : ℝ) + (L : ℝ)) * Bwin := by ring
            _ ≤ ((CA + 2) * (L : ℝ)) * Bwin :=
                  mul_le_mul_of_nonneg_right hcard hBwin0
        have hblock : ∀ a0 b0 : ℕ, A0 ≤ a0 → a0 ≤ b0 → b0 ≤ E → b0 ≤ 2 * a0 →
            ∑ n ∈ Finset.Ico a0 b0, F n ≤
              (Cblk * (L : ℝ) * Lx ^ 4) * (a0 : ℝ) := by
          intro a0 b0 ha0 hab hb0E hb02
          have ha0_ge8L : 8 * L ≤ a0 := le_trans hA0_ge8L ha0
          have ha0_ge8 : 8 ≤ a0 := by omega
          have ha0R : (0 : ℝ) < a0 := by exact_mod_cast (show 0 < a0 by omega)
          have ha0M : (a0 : ℝ) ≤ (M : ℝ) := by
            have : a0 ≤ M := by
              have hbM : b0 ≤ M := by
                have : E ≤ M := by dsimp [E]; omega
                omega
              omega
            exact_mod_cast this
          have hL_le_a0 : (L : ℝ) ≤ (a0 : ℝ) / 8 := by
            have h8L : (8 : ℝ) * (L : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast ha0_ge8L
            linarith
          let T : ℝ := (a0 : ℝ) / 2
          have hTge : T0 ≤ T := by
            have h2 : 2 * T0 ≤ (a0 : ℝ) := le_trans hA0_2T0 (by exact_mod_cast ha0)
            dsimp [T]; linarith
          obtain ⟨U, hU, hformula⟩ := hcommon T hTge
          obtain ⟨Z, hZprop, hwin⟩ := hformula q χ
          have hTpos : 0 < T := by linarith [hT0, hTge]
          have hU2 : 2 ≤ U := by linarith [hU.1, hT0, hTge]
          have hUpos : 0 < U := by linarith
          have hUle_a0 : U ≤ (a0 : ℝ) := by
            have hUT : U ≤ T + 1 := hU.2
            have hT1 : T + 1 ≤ (a0 : ℝ) := by
              dsimp [T]
              have h8R : (8 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast ha0_ge8
              linarith
            linarith
          have hZ' : ∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ U := by
            intro ρ hρ
            obtain ⟨h0, h1, h2, h3⟩ := (hZprop ρ).1 hρ
            refine ⟨h0, h1, h2, ?_⟩
            by_cases hχ : χ = 1
            · subst χ
              simpa using h3
            · rw [if_neg hχ] at h3
              exact le_of_lt h3
          let Zterm : ℕ → ℂ := fun n =>
            ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
              ((((n : ℝ) + (L : ℝ) : ℝ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ
          have hzero_eq : ∀ n : ℕ,
              (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
                (((n + L : ℕ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ) = Zterm n := by
            intro n
            apply Finset.sum_congr rfl
            intro ρ _
            have hcast : (((n + L : ℕ) : ℂ)) =
                (((((n : ℝ) + (L : ℝ) : ℝ) : ℂ))) := by
              push_cast
              ring
            rw [hcast]
          have hq_le_a0 : (q : ℝ) ≤ (a0 : ℝ) := by
            have hq8 : (q : ℝ) ≤ 8 * (L : ℝ) := hq8L
            have h8L : 8 * (L : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast ha0_ge8L
            linarith
          have hsample_blk := hsample q χ Z U (L : ℝ) (a0 : ℝ) a0 b0
            (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
            (by linarith [hT0, hTge, hU.1])
            hq_le_a0
            hUle_a0
            (by exact_mod_cast ha0_ge8)
            hL1R
            (by exact_mod_cast ha0_ge8L)
            (by
              have h1 : (q : ℝ) * U ≤ (a0 : ℝ) * (a0 : ℝ) :=
                mul_le_mul hq_le_a0 hUle_a0 (by positivity) (by positivity)
              simpa [sq] using h1)
            hZ'
            (le_refl (a0 : ℝ))
            hab
            (by exact_mod_cast hb02)
          have hlog_a0_le : Real.log ((a0 : ℝ) + 2) ≤ Lx := by
            dsimp only [Lx]
            apply Real.log_le_log (by linarith only [ha0R])
            linarith only [ha0M]
          have hlog_a0_nonneg : 0 ≤ Real.log ((a0 : ℝ) + 2) :=
            Real.log_nonneg (by linarith only [ha0R])
          have hsample_le : (∑ n ∈ Finset.Ico a0 b0, ‖Zterm n‖ ^ 2) ≤
              Cs * (a0 : ℝ) * (L : ℝ) * Lx ^ 4 := by
            have hsum_eq : (∑ n ∈ Finset.Ico a0 b0, ‖Zterm n‖ ^ 2) =
                ∑ n ∈ Finset.Ico a0 b0, ‖∑ ρ ∈ Z,
                  (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
                    (((((n : ℝ) + (L : ℝ) : ℝ) : ℂ)) ^ ρ - (n : ℂ) ^ ρ) / ρ‖ ^ 2 := by
              rfl
            rw [hsum_eq]
            have hpow := pow_le_pow_left₀ hlog_a0_nonneg hlog_a0_le 4
            calc
              _ ≤ Cs * (a0 : ℝ) * (L : ℝ) * (Real.log ((a0 : ℝ) + 2)) ^ 4 := hsample_blk
              _ ≤ Cs * (a0 : ℝ) * (L : ℝ) * Lx ^ 4 := by
                    apply mul_le_mul_of_nonneg_left hpow
                    positivity
          have hcnt_le : ((b0 - a0 : ℕ) : ℝ) ≤ 2 * (a0 : ℝ) := by
            have hb_le : (b0 : ℝ) ≤ 2 * (a0 : ℝ) := by exact_mod_cast hb02
            have hsub : ((b0 - a0 : ℕ) : ℝ) ≤ (b0 : ℝ) := by
              exact_mod_cast Nat.sub_le b0 a0
            linarith only [hb_le, hsub]
          have hsum_block : (∑ n ∈ Finset.Ico a0 b0, F n) ≤
              (Cblk * (L : ℝ) * Lx ^ 4) * (a0 : ℝ) := by
            have hpern : ∀ n ∈ Finset.Ico a0 b0,
                F n ≤ 2 * ‖Zterm n‖ ^ 2 + 8192 * Cw ^ 2 * Lx ^ 4 := by
              intro n hn
              have hnI := Finset.mem_Ico.mp hn
              have hna0 : a0 ≤ n := hnI.1
              have hnb0 : n < b0 := hnI.2
              have hnM : (n : ℝ) ≤ (M : ℝ) := by
                have hbM : b0 ≤ M := by
                  have : E ≤ M := by dsimp [E]; omega
                  omega
                have : n ≤ M := by omega
                exact_mod_cast this
              have hnL_M : ((n + L : ℕ) : ℝ) ≤ (M : ℝ) := by
                have : n + L ≤ M := by
                  have hbM : b0 ≤ M := by
                    have : E ≤ M := by dsimp [E]; omega
                    omega
                  have hEeq : E = M - L + 1 := rfl
                  omega
                exact_mod_cast this
              have hTp1_le : T + 1 ≤ (n : ℝ) := by
                have hT1 : T + 1 ≤ (a0 : ℝ) := by
                  dsimp [T]
                  have h8R : (8 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast ha0_ge8
                  linarith
                have hnR : (a0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna0
                linarith
              let Zsum : ℂ := ∑ ρ ∈ Z,
                (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
                  (((n + L : ℕ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ
              have hnbM : n + L ≤ M := by
                have hbM : b0 ≤ M := by
                  have : E ≤ M := by dsimp [E]; omega
                  omega
                have : E = M - L + 1 := rfl
                omega
              have hform := hwin n (n + L) (M + 1) hTp1_le (by omega) (by omega)
              have hform' : ‖LeanLab.PNTPort.Gallagher.win f (M + 1) L (n + L) + Zsum‖ ≤
                  Cw * (((n + L : ℕ) : ℝ) / T *
                    Real.log ((q : ℝ) * ((n + L : ℕ) : ℝ) * U) ^ 2 +
                    (1 + Real.log ((q : ℝ) * ((n + L : ℕ) : ℝ) * U)) ^ 2) := by
                simpa only [Zsum, f, Nat.add_sub_cancel_left] using hform
              let xlog : ℝ := Real.log ((q : ℝ) * ((n + L : ℕ) : ℝ) * U)
              have harg_pos : 0 < (q : ℝ) * ((n + L : ℕ) : ℝ) * U := by
                have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
                have hnLpos : (0 : ℝ) < ((n + L : ℕ) : ℝ) := by
                  have : 0 < n + L := by omega
                  exact_mod_cast this
                positivity
              have hprod_le : (q : ℝ) * ((n + L : ℕ) : ℝ) * U ≤ ((M : ℝ) + 2) ^ 3 := by
                have hq2 : (q : ℝ) ≤ (M : ℝ) + 2 := by linarith
                have hnL2 : ((n + L : ℕ) : ℝ) ≤ (M : ℝ) + 2 := by linarith
                have hU2' : U ≤ (M : ℝ) + 2 := by
                  have hUa : U ≤ (a0 : ℝ) := hUle_a0
                  linarith
                have hq0 : 0 ≤ (q : ℝ) := by positivity
                have hnL0 : 0 ≤ ((n + L : ℕ) : ℝ) := by positivity
                have hU0 : 0 ≤ U := by positivity
                have h1 : (q : ℝ) * ((n + L : ℕ) : ℝ) ≤
                    ((M : ℝ) + 2) * ((M : ℝ) + 2) :=
                  mul_le_mul hq2 hnL2 hnL0 (by linarith only [hq2])
                have h2 : (q : ℝ) * ((n + L : ℕ) : ℝ) * U ≤
                    (((M : ℝ) + 2) * ((M : ℝ) + 2)) * ((M : ℝ) + 2) :=
                  mul_le_mul h1 hU2' hU0 (by positivity)
                have h3 : (((M : ℝ) + 2) * ((M : ℝ) + 2)) * ((M : ℝ) + 2) =
                    ((M : ℝ) + 2) ^ 3 := by ring
                linarith only [h2, h3]
              have hx_le : xlog ≤ 3 * Lx := by
                dsimp only [xlog]
                have hle := Real.log_le_log harg_pos hprod_le
                have hlog3 : Real.log (((M : ℝ) + 2) ^ 3) = 3 * Lx := by
                  rw [Real.log_pow]
                  dsimp [Lx]
                linarith only [hle, hlog3]
              have harg1 : 1 ≤ (q : ℝ) * ((n + L : ℕ) : ℝ) * U := by
                have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
                have hnL1 : (1 : ℝ) ≤ ((n + L : ℕ) : ℝ) := by
                  have : 1 ≤ n + L := by omega
                  exact_mod_cast this
                have hU1 : (1 : ℝ) ≤ U := by linarith
                exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1' hnL1) hU1
              have hx_sq : xlog ^ 2 ≤ 9 * Lx ^ 2 := by
                have h := pow_le_pow_left₀ (Real.log_nonneg harg1) hx_le 2
                have h9 : (3 * Lx) ^ 2 = 9 * Lx ^ 2 := by ring
                exact h.trans (le_of_eq h9)
              have h1x_sq : (1 + xlog) ^ 2 ≤ 16 * Lx ^ 2 := by
                have h1x : 1 + xlog ≤ 4 * Lx := by linarith only [hx_le, hLx1]
                have h0 : 0 ≤ 1 + xlog := by
                  have := Real.log_nonneg harg1
                  linarith
                have h := pow_le_pow_left₀ h0 h1x 2
                have h16 : (4 * Lx) ^ 2 = 16 * Lx ^ 2 := by ring
                exact h.trans (le_of_eq h16)
              have hquot : ((n + L : ℕ) : ℝ) / T ≤ 5 := by
                have hTne : T ≠ 0 := ne_of_gt hTpos
                rw [div_le_iff₀ hTpos]
                have hb02R : (b0 : ℝ) ≤ 2 * (a0 : ℝ) := by exact_mod_cast hb02
                have hnlt : (n : ℝ) < (b0 : ℝ) := by exact_mod_cast hnb0
                have hnLle : ((n + L : ℕ) : ℝ) ≤ 2 * (a0 : ℝ) + (L : ℝ) := by
                  push_cast; linarith
                have h5T : 5 * T = (5 / 2 : ℝ) * (a0 : ℝ) := by dsimp [T]; ring
                have hle5 : 2 * (a0 : ℝ) + (L : ℝ) ≤ 5 * T := by
                  rw [h5T]
                  linarith only [hL_le_a0, ha0R]
                linarith only [hnLle, hle5]
              have herr_le : Cw * (((n + L : ℕ) : ℝ) / T * xlog ^ 2 + (1 + xlog) ^ 2) ≤
                  64 * Cw * Lx ^ 2 := by
                have hfirst : ((n + L : ℕ) : ℝ) / T * xlog ^ 2 ≤ 45 * Lx ^ 2 := by
                  calc
                    _ ≤ 5 * (9 * Lx ^ 2) := by
                      exact mul_le_mul hquot hx_sq (sq_nonneg _) (by norm_num)
                    _ = 45 * Lx ^ 2 := by ring
                have hsum : ((n + L : ℕ) : ℝ) / T * xlog ^ 2 + (1 + xlog) ^ 2 ≤
                    61 * Lx ^ 2 := by linarith only [hfirst, h1x_sq]
                have hsum' : ((n + L : ℕ) : ℝ) / T * xlog ^ 2 + (1 + xlog) ^ 2 ≤
                    64 * Lx ^ 2 := by
                  have hLx2 : 0 ≤ Lx ^ 2 := sq_nonneg _
                  linarith
                calc
                  Cw * (((n + L : ℕ) : ℝ) / T * xlog ^ 2 + (1 + xlog) ^ 2)
                      ≤ Cw * (64 * Lx ^ 2) := mul_le_mul_of_nonneg_left hsum' hCw.le
                  _ = 64 * Cw * Lx ^ 2 := by ring
              have herr_sq : (Cw * (((n + L : ℕ) : ℝ) / T * xlog ^ 2 + (1 + xlog) ^ 2)) ^ 2 ≤
                  4096 * Cw ^ 2 * Lx ^ 4 := by
                have h := pow_le_pow_left₀ (by positivity) herr_le 2
                have hcalc : (64 * Cw * Lx ^ 2) ^ 2 = 4096 * Cw ^ 2 * Lx ^ 4 := by ring
                exact h.trans (le_of_eq hcalc)
              have hwin_norm : ‖LeanLab.PNTPort.Gallagher.win f (M + 1) L (n + L)‖ ≤
                  Cw * (((n + L : ℕ) : ℝ) / T * xlog ^ 2 + (1 + xlog) ^ 2) +
                    ‖Zterm n‖ := by
                have h2 : ‖LeanLab.PNTPort.Gallagher.win f (M + 1) L (n + L)‖ ≤
                    ‖LeanLab.PNTPort.Gallagher.win f (M + 1) L (n + L) + Zsum‖ +
                      ‖Zsum‖ := by
                  have := norm_sub_le
                    (LeanLab.PNTPort.Gallagher.win f (M + 1) L (n + L) + Zsum) Zsum
                  simpa only [add_sub_cancel_right] using this
                have hZeq : ‖Zsum‖ = ‖Zterm n‖ := by
                  simpa only [Zsum] using congrArg norm (hzero_eq n)
                have h1 := hform'
                have hxeq : Real.log ((q : ℝ) * ((n + L : ℕ) : ℝ) * U) = xlog := rfl
                rw [hxeq] at h1
                exact h2.trans (add_le_add h1 (le_of_eq hZeq))
              have hsqn := pow_le_pow_left₀ (norm_nonneg _) hwin_norm 2
              have hsq_split := sq_add_le_two_k7q2
                (Cw * (((n + L : ℕ) : ℝ) / T * xlog ^ 2 + (1 + xlog) ^ 2)) ‖Zterm n‖
              have hF_eq : F n = ‖LeanLab.PNTPort.Gallagher.win f (M + 1) L (n + L)‖ ^ 2 := by
                dsimp [F, Wg]
              rw [hF_eq]
              calc
                ‖LeanLab.PNTPort.Gallagher.win f (M + 1) L (n + L)‖ ^ 2
                    ≤ (Cw * (((n + L : ℕ) : ℝ) / T * xlog ^ 2 + (1 + xlog) ^ 2) +
                        ‖Zterm n‖) ^ 2 := hsqn
                _ ≤ 2 * (Cw * (((n + L : ℕ) : ℝ) / T * xlog ^ 2 + (1 + xlog) ^ 2)) ^ 2 +
                      2 * ‖Zterm n‖ ^ 2 := hsq_split
                _ ≤ 2 * (4096 * Cw ^ 2 * Lx ^ 4) + 2 * ‖Zterm n‖ ^ 2 := by
                      have := mul_le_mul_of_nonneg_left herr_sq (by norm_num : (0 : ℝ) ≤ 2)
                      nlinarith [this]
                _ = 2 * ‖Zterm n‖ ^ 2 + 8192 * Cw ^ 2 * Lx ^ 4 := by ring
            calc
              ∑ n ∈ Finset.Ico a0 b0, F n
                  ≤ ∑ n ∈ Finset.Ico a0 b0,
                      (2 * ‖Zterm n‖ ^ 2 + 8192 * Cw ^ 2 * Lx ^ 4) :=
                    Finset.sum_le_sum hpern
              _ = 2 * (∑ n ∈ Finset.Ico a0 b0, ‖Zterm n‖ ^ 2) +
                    ((b0 - a0 : ℕ) : ℝ) * (8192 * Cw ^ 2 * Lx ^ 4) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              _ ≤ 2 * (Cs * (a0 : ℝ) * (L : ℝ) * Lx ^ 4) +
                    (2 * (a0 : ℝ)) * (8192 * Cw ^ 2 * Lx ^ 4) := by
                    have h1 := mul_le_mul_of_nonneg_left hsample_le (by norm_num : (0 : ℝ) ≤ 2)
                    have h2 := mul_le_mul_of_nonneg_right hcnt_le (by positivity : 0 ≤ 8192 * Cw ^ 2 * Lx ^ 4)
                    linarith
              _ ≤ (Cblk * (L : ℝ) * Lx ^ 4) * (a0 : ℝ) := by
                    have hLx4 : 0 ≤ Lx ^ 4 := by positivity
                    have hCw2 : 0 ≤ Cw ^ 2 := sq_nonneg Cw
                    have hCs0 : 0 ≤ Cs := hCs.le
                    have hstep : 2 * (Cs * (a0 : ℝ) * (L : ℝ) * Lx ^ 4) +
                        (2 * (a0 : ℝ)) * (8192 * Cw ^ 2 * Lx ^ 4) ≤
                        2 * (Cs * (a0 : ℝ) * (L : ℝ) * Lx ^ 4) +
                        (2 * (a0 : ℝ)) * (L : ℝ) * (8192 * Cw ^ 2 * Lx ^ 4) := by
                      have hfac : 0 ≤ 2 * (a0 : ℝ) * (8192 * Cw ^ 2 * Lx ^ 4) := by positivity
                      have := mul_le_mul_of_nonneg_left hL1R hfac
                      linarith [this]
                    have heq : 2 * (Cs * (a0 : ℝ) * (L : ℝ) * Lx ^ 4) +
                        (2 * (a0 : ℝ)) * (L : ℝ) * (8192 * Cw ^ 2 * Lx ^ 4) =
                        (2 * Cs + 16384 * Cw ^ 2) * (L : ℝ) * Lx ^ 4 * (a0 : ℝ) := by ring
                    have htarget : (2 * Cs + 16384 * Cw ^ 2) * (L : ℝ) * Lx ^ 4 * (a0 : ℝ) =
                        (Cblk * (L : ℝ) * Lx ^ 4) * (a0 : ℝ) := by dsimp [Cblk]
                    linarith [hstep, heq, htarget]
          exact hsum_block
        have hK0 : 0 ≤ Cblk * (L : ℝ) * Lx ^ 4 := by
          apply mul_nonneg (mul_nonneg hCblk0 (by linarith only [hL1R])) (by positivity)
        have hdyad := LeanLab.Perelli1996.CharacterSubdivision.sum_Ico_le_of_dyadic
          F (Cblk * (L : ℝ) * Lx ^ 4) hK0 A0 E (by omega) hblock A0 E le_rfl
            (le_of_lt hAE') le_rfl
        have hE_le_M : (E : ℝ) ≤ (M : ℝ) := by
          have : E ≤ M := by dsimp [E]; omega
          exact_mod_cast this
        have hinterior : (∑ n ∈ Finset.Ico A0 E, F n) ≤
            2 * Cblk * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by
          have h2E : 2 * (E : ℝ) - (A0 : ℝ) ≤ 2 * (M : ℝ) := by linarith [hE_le_M, hA0_pos]
          calc
            _ ≤ (Cblk * (L : ℝ) * Lx ^ 4) * (2 * (E : ℝ) - (A0 : ℝ)) := hdyad
            _ ≤ (Cblk * (L : ℝ) * Lx ^ 4) * (2 * (M : ℝ)) := by
                  apply mul_le_mul_of_nonneg_left h2E hK0
            _ = 2 * Cblk * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by ring
        calc
          (∑ m ∈ Finset.range (M + 1 + L), Wg m)
              = (∑ m ∈ Finset.range L, Wg m) +
                  ((∑ k ∈ Finset.range E, F k) +
                    ∑ j ∈ Finset.range L, Wg (M + 1 + j)) := hdecomp
          _ = (∑ m ∈ Finset.range L, Wg m) +
                (((∑ k ∈ Finset.range A0, F k) + ∑ n ∈ Finset.Ico A0 E, F n) +
                  ∑ j ∈ Finset.range L, Wg (M + 1 + j)) := by rw [hsplitE]
          _ = ((∑ m ∈ Finset.range L, Wg m) +
                (∑ k ∈ Finset.range A0, F k) +
                  ∑ j ∈ Finset.range L, Wg (M + 1 + j)) +
                ∑ n ∈ Finset.Ico A0 E, F n := by ring
          _ ≤ (CA + 2) * (L : ℝ) * Bwin + 2 * Cblk * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by
                have hs := hsmall_total
                have hi := hinterior
                linarith
          _ ≤ 64 * Cp ^ 2 * (CA + 2) * (M : ℝ) * (L : ℝ) * Lx ^ 4 +
                2 * Cblk * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by
                have hBwin_eq : Bwin = 64 * Cp ^ 2 * (M : ℝ) * Lx ^ 4 := rfl
                rw [hBwin_eq]
                have hcoef : (CA + 2) * (L : ℝ) * (64 * Cp ^ 2 * (M : ℝ) * Lx ^ 4) =
                    64 * Cp ^ 2 * (CA + 2) * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by ring
                linarith [hcoef]
          _ ≤ Cwin * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by
                have hcoef : 64 * Cp ^ 2 * (CA + 2) + 2 * Cblk ≤ Cwin := by
                  dsimp [Cwin]
                  have h1 : 0 ≤ 192 * Cp ^ 2 := by positivity
                  linarith
                have hfac : 0 ≤ (M : ℝ) * (L : ℝ) * Lx ^ 4 := by positivity
                calc
                  64 * Cp ^ 2 * (CA + 2) * (M : ℝ) * (L : ℝ) * Lx ^ 4 +
                      2 * Cblk * (M : ℝ) * (L : ℝ) * Lx ^ 4
                      = (64 * Cp ^ 2 * (CA + 2) + 2 * Cblk) *
                          ((M : ℝ) * (L : ℝ) * Lx ^ 4) := by ring
                  _ ≤ Cwin * ((M : ℝ) * (L : ℝ) * Lx ^ 4) :=
                      mul_le_mul_of_nonneg_right hcoef hfac
                  _ = Cwin * (M : ℝ) * (L : ℝ) * Lx ^ 4 := by ring
  simpa only [Lx] using hgoal_change

theorem corrected_initial_character_mean_k7q2 :
    GRH → ∃ C M0 : ℝ, 0 ≤ C ∧ ∀ (M q : ℕ) [NeZero q] (Q : ℝ),
      M0 ≤ (M : ℝ) → 1 ≤ M → (q : ℝ) ≤ Q → Q ≤ (M : ℝ) / 2 →
      ∀ χ : DirichletCharacter ℂ q,
        (∫ η in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η +
            (if χ = 1 then 1 else 0)‖ ^ 2) ≤
        C * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
  intro hGRH
  obtain ⟨Cwin, Mwin, hCwin, hwin⟩ := window_sum_bound_k7q2 hGRH
  obtain ⟨CP, NP, hCP, hNP, hp2⟩ :=
    LeanLab.Perelli1996.Parseval103.prime_second_moment_scaled 1 one_pos
  let Cbig : ℝ := 64 * Real.pi ^ 2 * Cwin + 4
  let Csmall : ℝ := 16 * CP + 40
  let C : ℝ := max Cbig Csmall
  let M0 : ℝ := max (max (max Mwin NP) (Real.exp 1)) 4
  have hCbig0 : 0 ≤ Cbig := by dsimp [Cbig]; positivity
  have hC0 : 0 ≤ C := le_trans hCbig0 (le_max_left _ _)
  refine ⟨C, M0, hC0, ?_⟩
  intro M q _ Q hM0 hM1 hqQ hQM χ
  have hB0 : max (max Mwin NP) (Real.exp 1) ≤ (M : ℝ) :=
    le_trans (le_max_left _ _) hM0
  have hMwin : Mwin ≤ (M : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB0
  have hMNP : NP ≤ (M : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB0
  have hMexp : Real.exp 1 ≤ (M : ℝ) :=
    le_trans (le_max_right _ _) hB0
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := le_trans (le_max_right _ _) hM0
  have hMpos : (0 : ℝ) < M := by linarith only [hM4]
  have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hlogM1 : 1 ≤ Real.log (M : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hMexp
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := by linarith
  have hqposNat : 0 < q := NeZero.pos q
  have hq1nat : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1nat
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqposNat
  have hQpos : (0 : ℝ) < Q := by linarith [hq1, hqQ]
  have hqQpos : (0 : ℝ) < (q : ℝ) * Q := mul_pos hqpos hQpos
  have hqQ1 : (1 : ℝ) ≤ (q : ℝ) * Q := by nlinarith [hq1, hQpos]
  let δ : ℂ := if χ = 1 then 1 else 0
  have hδnorm : ‖δ‖ ≤ 1 := by dsimp [δ]; split_ifs <;> simp
  have hδsq : ‖δ‖ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (norm_nonneg δ) hδnorm 2
    simpa using this
  have hcont_tw : Continuous (fun η : ℝ =>
      ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) :=
    ((LeanLab.Perelli1996.Decomp582a.continuous_twistedRemainder M χ).add
      continuous_const).norm.pow 2
  have hcont_G : Continuous (fun η : ℝ =>
      ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) :=
    ((LeanLab.Perelli1996.Decomp582a.continuous_twistedRemainder M χ).norm).pow 2
  have hpoint : ∀ η : ℝ,
      ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2 ≤
        2 * ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2 + 2 := by
    intro η
    have htriangle := norm_add_le
      (LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η) δ
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    have hsplit := sq_add_le_two_k7q2
      ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ‖δ‖
    nlinarith
  have hlogM2_le : Real.log ((M : ℝ) + 2) ≤ 2 * Real.log (M : ℝ) := by
    calc
      Real.log ((M : ℝ) + 2) ≤ Real.log (2 * (M : ℝ)) := by
        apply Real.log_le_log (by positivity)
        linarith
      _ = Real.log 2 + Real.log (M : ℝ) := by
        rw [Real.log_mul (by norm_num) hMpos.ne']
      _ ≤ Real.log (M : ℝ) + Real.log (M : ℝ) := by
        have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (Real.exp_one_gt_two.le)
          simpa using this
        linarith
      _ = 2 * Real.log (M : ℝ) := by ring
  have hlog_pow_le : (Real.log ((M : ℝ) + 2)) ^ 4 ≤ 16 * (Real.log (M : ℝ)) ^ 4 := by
    have h0 : 0 ≤ Real.log ((M : ℝ) + 2) := by
      apply Real.log_nonneg
      exact (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans (by linarith [hMexp])
    have hpow := pow_le_pow_left₀ h0 hlogM2_le 4
    have h2 : (2 * Real.log (M : ℝ)) ^ 4 = 16 * (Real.log (M : ℝ)) ^ 4 := by ring
    exact hpow.trans (le_of_eq h2)
  have hmain : (∫ η in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
      ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
      C * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le
        (by linarith [one_div_pos.mpr hqQpos] : -(1 / ((q : ℝ) * Q)) ≤ 1 / ((q : ℝ) * Q))]
    change (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
      ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
      C * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q))
    by_cases horder : 2 ≤ (q : ℝ) * Q
    · have hqM : (q : ℝ) ≤ (M : ℝ) := by linarith [hqQ, hQM]
      obtain ⟨L, hLpos, hLlow, hLup, hgall⟩ :=
        LeanLab.Perelli1996.Decomp88.character_gallagher_real_order M q hqposNat Q hQpos
          horder χ δ
      have hL1nat : 1 ≤ L := Nat.succ_le_of_lt hLpos
      have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1nat
      have hq_le_8L : (q : ℝ) ≤ 8 * (L : ℝ) := by
        have h1 : (q : ℝ) * Q ≤ 4 * (L : ℝ) := by linarith [hLlow]
        have h2 : (q : ℝ) * (q : ℝ) ≤ (q : ℝ) * Q :=
          mul_le_mul_of_nonneg_left hqQ (by positivity)
        have h3 : (q : ℝ) ≤ (q : ℝ) * (q : ℝ) := by nlinarith [hq1, hqpos]
        linarith
      have hwinS := hwin q χ M L hMwin hqM hL1nat hq_le_8L
      have hS_le : (∑ m ∈ Finset.range (M + 1 + L),
          ‖LeanLab.PNTPort.Gallagher.win
            (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0))
            (M + 1) L m‖ ^ 2) ≤
          16 * Cwin * (M : ℝ) * (L : ℝ) * (Real.log (M : ℝ)) ^ 4 := by
        calc
          _ ≤ Cwin * (M : ℝ) * (L : ℝ) * (Real.log ((M : ℝ) + 2)) ^ 4 := hwinS
          _ ≤ Cwin * (M : ℝ) * (L : ℝ) * (16 * (Real.log (M : ℝ)) ^ 4) := by
                apply mul_le_mul_of_nonneg_left hlog_pow_le
                positivity
          _ = 16 * Cwin * (M : ℝ) * (L : ℝ) * (Real.log (M : ℝ)) ^ 4 := by ring
      have hgall' : (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) ≤
          (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
            (16 * Cwin * (M : ℝ) * (L : ℝ) * (Real.log (M : ℝ)) ^ 4) := by
        have hG_eq : ∀ η : ℝ,
            (∑ n ∈ Finset.range (M + 1), (Λ n : ℂ) * χ n *
                LeanLab.Perelli1996.Kernel.e ((n : ℝ) * η)) -
              δ * LeanLab.Perelli1996.Kernel.T 0 (M + 1) η =
              LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η := by
          intro η
          have hdef : LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η =
              (∑ n ∈ Finset.range (M + 1), (Λ n : ℂ) * χ n *
                  LeanLab.Perelli1996.Kernel.e ((n : ℝ) * η)) -
                (if χ = 1 then LeanLab.Perelli1996.Kernel.T 0 (M + 1) η else 0) := by
            unfold LeanLab.Perelli1996.Decomp582a.twistedRemainder
            by_cases hχ : χ = 1 <;> simp [hχ]
          have hd : δ * LeanLab.Perelli1996.Kernel.T 0 (M + 1) η =
              if χ = 1 then LeanLab.Perelli1996.Kernel.T 0 (M + 1) η else 0 := by
            by_cases hχ : χ = 1 <;> simp [δ, hχ]
          rw [hdef, hd]
        have hg_norm : (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
            ‖(∑ n ∈ Finset.range (M + 1), (Λ n : ℂ) * χ n *
                LeanLab.Perelli1996.Kernel.e ((n : ℝ) * η)) -
              δ * LeanLab.Perelli1996.Kernel.T 0 (M + 1) η‖ ^ 2) =
            ∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
              ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2 := by
          apply intervalIntegral.integral_congr
          intro η _
          dsimp only
          rw [hG_eq η]
        rw [← hg_norm]
        refine hgall.trans ?_
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [δ] using hS_le
      have hint_le : (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
          2 * (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) +
            4 / ((q : ℝ) * Q) := by
        have hr_le : -(1 / ((q : ℝ) * Q)) ≤ 1 / ((q : ℝ) * Q) := by
          linarith [one_div_pos.mpr hqQpos]
        have hint_mono : (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
            ∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
              (2 * ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2 + 2) :=
          intervalIntegral.integral_mono_on hr_le
            (hcont_tw.intervalIntegrable _ _)
            (((hcont_G.const_mul 2).add continuous_const).intervalIntegrable _ _)
            (fun η _ => hpoint η)
        calc
          ∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
              ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2
              ≤ ∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
                  (2 * ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2 + 2) :=
                hint_mono
          _ = 2 * (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
                ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) +
                4 / ((q : ℝ) * Q) := by
                rw [intervalIntegral.integral_add ((hcont_G.const_mul 2).intervalIntegrable _ _)
                  (continuous_const.intervalIntegrable _ _),
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
                  smul_eq_mul]
                field_simp [hqQpos.ne']
                ring
      have hLG : (L : ℝ) ≤ (q : ℝ) * Q / 2 := hLup
      have hfactor : (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
            (16 * Cwin * (M : ℝ) * (L : ℝ) * (Real.log (M : ℝ)) ^ 4) ≤
          32 * Real.pi ^ 2 * Cwin * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
        have hpos : 0 < (q : ℝ) * Q := hqQpos
        have hLscale : 16 * Cwin * (M : ℝ) * (L : ℝ) * (Real.log (M : ℝ)) ^ 4 ≤
            16 * Cwin * (M : ℝ) * (((q : ℝ) * Q) / 2) * (Real.log (M : ℝ)) ^ 4 := by
          have h0 : 0 ≤ 16 * Cwin * (M : ℝ) * (Real.log (M : ℝ)) ^ 4 := by positivity
          calc
            16 * Cwin * (M : ℝ) * (L : ℝ) * (Real.log (M : ℝ)) ^ 4
                = (16 * Cwin * (M : ℝ) * (Real.log (M : ℝ)) ^ 4) * (L : ℝ) := by ring
            _ ≤ (16 * Cwin * (M : ℝ) * (Real.log (M : ℝ)) ^ 4) *
                  (((q : ℝ) * Q) / 2) := mul_le_mul_of_nonneg_left hLG h0
            _ = 16 * Cwin * (M : ℝ) * (((q : ℝ) * Q) / 2) *
                  (Real.log (M : ℝ)) ^ 4 := by ring
        have hscale := mul_le_mul_of_nonneg_left hLscale
          (show 0 ≤ 4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2 by positivity)
        calc
          (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
              (16 * Cwin * (M : ℝ) * (L : ℝ) * (Real.log (M : ℝ)) ^ 4)
              ≤ (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
                  (16 * Cwin * (M : ℝ) * (((q : ℝ) * Q) / 2) *
                    (Real.log (M : ℝ)) ^ 4) := hscale
          _ = 32 * Real.pi ^ 2 * Cwin *
                ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
                field_simp [hpos.ne']
                ring
      have hbig_bound : (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
          Cbig * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
        have h2 := hint_le
        have h1 := mul_le_mul_of_nonneg_left hgall' (by norm_num : (0 : ℝ) ≤ 2)
        have h3 : 2 * ((4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
            (16 * Cwin * (M : ℝ) * (L : ℝ) * (Real.log (M : ℝ)) ^ 4)) ≤
            2 * (32 * Real.pi ^ 2 * Cwin * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q))) :=
          mul_le_mul_of_nonneg_left hfactor (by norm_num)
        have h4 : 4 / ((q : ℝ) * Q) ≤
            4 * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
          have hMlog : 1 ≤ (M : ℝ) * Real.log (M : ℝ) ^ 4 := by
            have h4pow : 1 ≤ (Real.log (M : ℝ)) ^ 4 := by
              have hpow := pow_le_pow_right₀ hlogM1 (by norm_num : (1 : ℕ) ≤ 4)
              have h1m : 1 ≤ (Real.log (M : ℝ)) ^ 1 := by simpa using hlogM1
              exact h1m.trans (by simpa using hpow)
            have := mul_le_mul hM1R h4pow (by norm_num : (0 : ℝ) ≤ 1)
              (by positivity : 0 ≤ (M : ℝ))
            simpa using this
          have hmul := mul_le_mul_of_nonneg_left hMlog (by positivity : 0 ≤ 4 / ((q : ℝ) * Q))
          have heq : (4 / ((q : ℝ) * Q)) * ((M : ℝ) * Real.log (M : ℝ) ^ 4) =
              4 * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by ring
          linarith
        calc
          _ ≤ 2 * (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
                ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) +
              4 / ((q : ℝ) * Q) := h2
          _ ≤ 2 * ((4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
                (16 * Cwin * (M : ℝ) * (L : ℝ) * (Real.log (M : ℝ)) ^ 4)) +
              4 / ((q : ℝ) * Q) := by linarith [h1]
          _ ≤ 2 * (32 * Real.pi ^ 2 * Cwin *
                ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q))) +
              4 * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
                linarith [h3, h4]
          _ = (64 * Real.pi ^ 2 * Cwin + 4) *
                ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by ring
          _ = Cbig * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by dsimp [Cbig]
      calc
        _ ≤ Cbig * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := hbig_bound
        _ ≤ C * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
              apply mul_le_mul_of_nonneg_right
              · exact le_max_left _ _
              · positivity
    · have horderlt : (q : ℝ) * Q < 2 := lt_of_not_ge horder
      let r : ℝ := 1 / ((q : ℝ) * Q)
      change (∫ η in (-r)..r,
        ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
        C * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q))
      have hrpos : 0 < r := by dsimp [r]; positivity
      have hr1 : r ≤ 1 := by
        dsimp [r]
        rw [div_le_one hqQpos]
        exact hqQ1
      have hperG : Function.Periodic (fun η : ℝ =>
          LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ) 1 := by
        intro η
        change LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ (η + 1) + δ =
          LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ
        have hp := twistedRemainder_periodic_k7q2 M χ η
        dsimp only at hp
        rw [hp]
      have hper_g : Function.Periodic (fun η : ℝ =>
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) 1 := by
        intro η
        simpa only using congrArg (fun z : ℂ => ‖z‖ ^ 2) (hperG η)
      have hint_per : ∀ a b : ℝ, IntervalIntegrable (fun η : ℝ =>
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2)
          MeasureTheory.volume a b :=
        fun a b => hcont_tw.intervalIntegrable a b
      have harc_le : (∫ η in (-r)..r,
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
          ∫ η in (-1 : ℝ)..1,
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2 := by
        apply intervalIntegral.integral_mono_interval (by linarith : (-1 : ℝ) ≤ -r)
          (by linarith : -r ≤ r) hr1
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (hint_per (-1) 1)
      have hplus : (∫ η in (-1 : ℝ)..1,
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) =
          2 * (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hint_per (-1) 0) (hint_per 0 1)
        rw [← hsplit]
        have h0 : (∫ η in (-1 : ℝ)..0,
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) =
            ∫ η in (0 : ℝ)..1,
              ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2 := by
          simpa only [neg_add_cancel, zero_add] using hper_g.intervalIntegral_add_eq (-1) 0
        have h1 : (∫ η in (0 : ℝ)..1,
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) =
            ∫ η in (-(1 / 2) : ℝ)..(-(1 / 2) + 1),
              ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2 := by
          simpa only [zero_add] using hper_g.intervalIntegral_add_eq 0 (-(1 / 2))
        have h1' : (∫ η in (-(1 / 2) : ℝ)..(-(1 / 2) + 1),
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) =
            ∫ η in (-(1 / 2) : ℝ)..(1 / 2),
              ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2 := by
          congr 1
          norm_num
        rw [h0, h1, h1']
        ring
      have hfull_G : (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) ≤
          2 * (∫ α in Set.Icc (0 : ℝ) 1,
              ‖LeanLab.Perelli1996.Decomp88.primeSum M α‖ ^ 2) + 2 * ((M : ℝ) + 1) := by
        have hfull := LeanLab.Perelli1996.Decomp88.character_full_period_bound M q χ δ hδnorm
        have hcongr : (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
            ‖(∑ n ∈ Finset.range (M + 1), (Λ n : ℂ) * χ n *
                LeanLab.Perelli1996.Kernel.e ((n : ℝ) * η)) -
              δ * LeanLab.Perelli1996.Kernel.T 0 (M + 1) η‖ ^ 2) =
            ∫ η in (-(1 / 2) : ℝ)..(1 / 2),
              ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2 := by
          apply intervalIntegral.integral_congr
          intro η _
          dsimp only
          have hdef : LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η =
              (∑ n ∈ Finset.range (M + 1), (Λ n : ℂ) * χ n *
                  LeanLab.Perelli1996.Kernel.e ((n : ℝ) * η)) -
                (if χ = 1 then LeanLab.Perelli1996.Kernel.T 0 (M + 1) η else 0) := by
            unfold LeanLab.Perelli1996.Decomp582a.twistedRemainder
            by_cases hχ : χ = 1 <;> simp [hχ]
          have hd : δ * LeanLab.Perelli1996.Kernel.T 0 (M + 1) η =
              if χ = 1 then LeanLab.Perelli1996.Kernel.T 0 (M + 1) η else 0 := by
            by_cases hχ : χ = 1 <;> simp [δ, hχ]
          rw [hdef, hd]
        rw [hcongr] at hfull
        exact hfull
      have hfull_now : (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
          2 * (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
              ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) + 2 := by
        have hmono : (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
            ∫ η in (-(1 / 2) : ℝ)..(1 / 2),
              (2 * ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2 + 2) :=
          intervalIntegral.integral_mono_on
            (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)
            (hcont_tw.intervalIntegrable _ _)
            (((hcont_G.const_mul 2).add continuous_const).intervalIntegrable _ _)
            (fun η _ => hpoint η)
        calc
          _ ≤ ∫ η in (-(1 / 2) : ℝ)..(1 / 2),
                (2 * ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2 + 2) :=
              hmono
          _ = 2 * (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
                ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) +
                2 * ((1 / 2) - (-(1 / 2))) := by
                rw [intervalIntegral.integral_add ((hcont_G.const_mul 2).intervalIntegrable _ _)
                  (continuous_const.intervalIntegrable _ _),
                  intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
                  smul_eq_mul]
                ring
          _ = 2 * (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
                ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) + 2 := by ring
      have hpMraw := hp2 (M : ℝ) hMNP
      have hfloor : ⌊(1 : ℝ) * (M : ℝ)⌋₊ = M := by
        rw [one_mul, Nat.floor_natCast]
      have hpM : (∫ α in Set.Icc (0 : ℝ) 1,
          ‖LeanLab.Perelli1996.Decomp88.primeSum M α‖ ^ 2) ≤
          CP * (M : ℝ) * Real.log (M : ℝ) := by
        simpa only [hfloor] using hpMraw
      have hsmall_bound : (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
          Csmall * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
        have h2 := hfull_now
        have h3 := hfull_G
        have h4 := hpM
        have hper_bound : (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
            4 * CP * (M : ℝ) * Real.log (M : ℝ) + 4 * (M : ℝ) + 6 := by
          calc
            _ ≤ 2 * (∫ η in (-(1 / 2) : ℝ)..(1 / 2),
                  ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η‖ ^ 2) + 2 := h2
            _ ≤ 2 * (2 * (∫ α in Set.Icc (0 : ℝ) 1,
                  ‖LeanLab.Perelli1996.Decomp88.primeSum M α‖ ^ 2) + 2 * ((M : ℝ) + 1)) + 2 := by
                  linarith [h3]
            _ ≤ 2 * (2 * (CP * (M : ℝ) * Real.log (M : ℝ)) + 2 * ((M : ℝ) + 1)) + 2 := by
                  linarith [h4]
            _ = 4 * CP * (M : ℝ) * Real.log (M : ℝ) + 4 * (M : ℝ) + 6 := by ring
        have htotal : (∫ η in (-1 : ℝ)..1,
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
            8 * CP * (M : ℝ) * Real.log (M : ℝ) + 8 * (M : ℝ) + 12 := by
          rw [hplus]
          linarith [hper_bound]
        have hlog_le : Real.log (M : ℝ) ≤ Real.log (M : ℝ) ^ 4 := by
          have hpow : Real.log (M : ℝ) ^ 1 ≤ Real.log (M : ℝ) ^ 4 :=
            pow_le_pow_right₀ hlogM1 (by norm_num)
          simpa using hpow
        have hfinal_small : (∫ η in (-1 : ℝ)..1,
            ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2) ≤
            (8 * CP + 20) * ((M : ℝ) * Real.log (M : ℝ) ^ 4) := by
          have hlog4 : 0 ≤ Real.log (M : ℝ) ^ 4 := by positivity
          have hMlog : 1 ≤ (M : ℝ) * Real.log (M : ℝ) ^ 4 := by
            have h1 : 1 ≤ Real.log (M : ℝ) ^ 4 := by
              have hpow := pow_le_pow_right₀ hlogM1 (by norm_num : (1 : ℕ) ≤ 4)
              have h1m : 1 ≤ (Real.log (M : ℝ)) ^ 1 := by simpa using hlogM1
              exact h1m.trans (by simpa using hpow)
            nlinarith [hM1R, h1, hlog4]
          have hlin : 8 * CP * (M : ℝ) * Real.log (M : ℝ) + 8 * (M : ℝ) + 12 ≤
              (8 * CP + 20) * ((M : ℝ) * Real.log (M : ℝ) ^ 4) := by
            let X : ℝ := (M : ℝ) * Real.log (M : ℝ) ^ 4
            have hX1 : 1 ≤ X := hMlog
            have h1 : 8 * CP * (M : ℝ) * Real.log (M : ℝ) ≤ 8 * CP * X := by
              have hbase : 0 ≤ 8 * CP * (M : ℝ) := by positivity
              have hleq : Real.log (M : ℝ) ≤ Real.log (M : ℝ) ^ 4 := hlog_le
              have := mul_le_mul_of_nonneg_left hleq hbase
              dsimp only [X]
              calc
                8 * CP * (M : ℝ) * Real.log (M : ℝ) =
                    (8 * CP * (M : ℝ)) * Real.log (M : ℝ) := by ring
                _ ≤ (8 * CP * (M : ℝ)) * (Real.log (M : ℝ) ^ 4) := this
                _ = 8 * CP * ((M : ℝ) * Real.log (M : ℝ) ^ 4) := by ring
            have h2 : 8 * (M : ℝ) + 12 ≤ 20 * X := by
              have hmul := mul_le_mul_of_nonneg_left hX1 (by positivity : (0 : ℝ) ≤ (M : ℝ))
              have hmul2 := mul_le_mul_of_nonneg_left hX1 (by norm_num : (0 : ℝ) ≤ 12)
              dsimp only [X] at hmul hmul2 ⊢
              nlinarith [hmul, hmul2]
            dsimp only [X] at h1 h2 ⊢
            nlinarith [h1, h2]
          exact htotal.trans hlin
        have hinv : 1 ≤ 2 / ((q : ℝ) * Q) := by
          rw [le_div_iff₀ hqQpos]
          linarith
        calc
          (∫ η in (-r)..r,
              ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2)
              ≤ ∫ η in (-1 : ℝ)..1,
                ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η + δ‖ ^ 2 := harc_le
          _ ≤ (8 * CP + 20) * ((M : ℝ) * Real.log (M : ℝ) ^ 4) := hfinal_small
          _ ≤ (8 * CP + 20) * ((M : ℝ) * Real.log (M : ℝ) ^ 4) * (2 / ((q : ℝ) * Q)) := by
                have hnonneg : 0 ≤ (8 * CP + 20) * ((M : ℝ) * Real.log (M : ℝ) ^ 4) := by
                  positivity
                have := mul_le_mul_of_nonneg_left hinv hnonneg
                linarith
          _ = (16 * CP + 40) * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
                field_simp [hqQpos.ne']
                ring
          _ = Csmall * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
                dsimp only [Csmall]
      calc
        _ ≤ Csmall * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := hsmall_bound
        _ ≤ C * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
              apply mul_le_mul_of_nonneg_right
              · exact le_max_right _ _
              · positivity
  have hgoal_eq : (∫ η in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
        ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η +
          (if χ = 1 then 1 else 0)‖ ^ 2) ≤
      C * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
    simpa only [δ] using hmain
  exact hgoal_eq

end LeanLab.LanguascoPerelli1996.Decomp597a

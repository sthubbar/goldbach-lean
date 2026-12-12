module

public import LeanLab.Routes.GoldbachSub.Defs
public import LeanLab.Vendor.GoldbachRH.Range

/-!
# The range inequality for `H = (L - 2 log L)^2 + K L`

AI-written Lean code (Claude), checked only by the Lean kernel. Pure real analysis.

For `L >= 42.8`, `9/4 <= K <= 5/2`, `H = HA K L = (L - 2 log L)^2 + K L` and `delta = H exp(-L)`:
`(sqrt T + sqrt E + sqrt B)^2 < H (2 m - 2 delta - L^2 / (2 pi exp(L/2)))`, where `T, E, B` are
the rows `Tbg`, `Ebg`, `Bbg` at `delta` and `m = 1/2 - 9.55/V^2 - exp(-V)`.

Route (all bounds uniform in `L`):
* `gamma > 0.57025` from `harmonic 71 - log 72`, and `log pi >= 1.140656`;
* `3.7545 <= log L <= 0.023461 L + 2.75574`, hence `log L <= 0.08785 L`;
* `log H >= 2 log L - 0.3918 + K / L`, so the main term is at most `(M - 1.0122 - K/L)^2`
  with `M = L - 2 log L`;
* `L^2 E <= 83`, `L^2 B <= 0.0008`, `R_T <= 1`, `L^4 exp(-L) <= 0.001`.
-/

@[expose] public section


open Real

namespace LeanLab.Routes.GoldbachSub

open GoldbachRH

/-- The interval length `H = (L - 2 log L)^2 + K L`. -/
noncomputable def HA (K L : ℝ) : ℝ := (L - 2 * log L) ^ 2 + K * L

/-- `log y >= 8 (1 - 1/r)` when `r^8 <= y`. -/
lemma log_ge_of_pow8 {y r : ℝ} (hr : 0 < r) (h : r ^ 8 ≤ y) : 8 * (1 - r⁻¹) ≤ log y := by
  have h1 := log_le_log (pow_pos hr 8) h
  rw [log_pow] at h1
  have h2 := one_sub_inv_le_log_of_pos hr
  push_cast at h1
  linarith

/-- `gamma > 0.57025`, from `harmonic 71 - log 72 < gamma`. -/
lemma gamma_gt : (0.57025 : ℝ) < eulerMascheroniConstant := by
  have h := eulerMascheroniSeq_lt_eulerMascheroniConstant 71
  unfold eulerMascheroniSeq at h
  have hq : (484692 / 100000 : ℚ) ≤ harmonic 71 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hh : (((484692 / 100000 : ℚ)) : ℝ) ≤ ((harmonic 71 : ℚ) : ℝ) := Rat.cast_le.2 hq
  push_cast at hh
  have h72 : log (((71 : ℕ) : ℝ) + 1) = 3 * log 2 + 2 * log 3 := by
    rw [show (((71 : ℕ) : ℝ) + 1) = 2 ^ 3 * 3 ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    push_cast; ring
  rw [h72] at h
  have := log_two_lt_d9
  have := log_three_lt_d9
  linarith

/-- `log pi >= 1.140656`. -/
lemma log_pi_ge : (1.140656 : ℝ) ≤ log π := by
  have h := log_ge_of_pow8 (y := π / 4) (r := 0.97021) (by norm_num)
    (by rw [le_div_iff₀ (by norm_num)]; nlinarith [pi_gt_d6])
  rw [log_div pi_pos.ne' (by norm_num)] at h
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have := log_two_gt_d9
  norm_num at h
  linarith

/-- Monotonicity shape used for `R_T`. -/
lemma mono_shape {d D A B : ℝ} (hd : 0 ≤ d) (hD : d ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    d * A + d * (1 + d) * B ≤ D * A + D * (1 + D) * B := by
  have h1 : d * (1 + d) ≤ D * (1 + D) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right hD hA
  have h3 := mul_le_mul_of_nonneg_right h1 hB
  linarith

section
variable {L : ℝ} (hL : (42.8 : ℝ) ≤ L)
include hL

lemma logL_ge : (3.7545 : ℝ) ≤ log L := by
  have h1 : log 42.8 ≤ log L := log_le_log (by norm_num) hL
  have h3 : (0.28877 : ℝ) ≤ log (1 + 0.3375) :=
    le_trans (by norm_num) (le_log_one_add_of_nonneg (by norm_num))
  have e : log (42.8 : ℝ) = 5 * log 2 + log (1 + 0.3375) := by
    rw [show (42.8 : ℝ) = 2 ^ 5 * (1 + 0.3375) by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  have := log_two_gt_d9
  linarith

lemma logL_le : log L ≤ 0.023461 * L + 2.75574 := by
  have hL0 := L_pos hL
  have hq := quadratic_le_exp_of_nonneg (x := 0.29) (by norm_num)
  have hq' : (1.33205 : ℝ) ≤ exp 0.29 := by norm_num at hq ⊢; linarith
  have hpos : 0 < L / (32 * exp 0.29) := by positivity
  have h1 := log_le_sub_one_of_pos hpos
  rw [log_div hL0.ne' (by positivity), log_mul (by norm_num) (exp_pos _).ne', log_exp] at h1
  have h32 : log 32 = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]; push_cast; ring
  have h2 : L / (32 * exp 0.29) ≤ L / (32 * 1.33205) := by gcongr
  have h3 : L / (32 * 1.33205) ≤ 0.023461 * L := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have := log_two_lt_d9
  linarith

lemma logL_le_frac : log L ≤ 0.08785 * L := by
  have := logL_le hL
  linarith

/-- `L^4 exp(-L) <= 0.001`. -/
lemma L4_exp_le : L ^ 4 * exp (-L) ≤ 0.001 := by
  have hL0 := L_pos hL
  have h := pow_div_factorial_le_exp L hL0.le 10
  norm_num [Nat.factorial] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos L)]
  have hL6 : (42.8 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL 6
  have h10 : L ^ 4 * 42.8 ^ 6 ≤ L ^ 10 := by
    calc L ^ 4 * 42.8 ^ 6 ≤ L ^ 4 * L ^ 6 := mul_le_mul_of_nonneg_left hL6 (pow_nonneg hL0.le 4)
      _ = L ^ 10 := by ring
  have h4 : 0 ≤ L ^ 4 := pow_nonneg hL0.le 4
  norm_num at h10
  nlinarith

/-- `R_T` is monotone in `delta`. -/
lemma RTg_le_RT {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ dl L) : RTg δ L ≤ RT L := by
  have hL0 := L_pos hL
  have hsg := sg_nonneg hL
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hV : 0 ≤ Vp L := by linarith [Vp_ge hL]
  have key : ∀ d : ℝ, RTg d L =
      d * ((L ^ 2 + 3 * L) + (8 / 3 * L ^ 3 + 33 * L ^ 2 + 136 * L + 250) + 0.1
        + 2.02 * (exp (Vp L) + exp (Vp L / 2) * Vp L ^ 2 / (8 * π)
          + 2.4 * (Vp L ^ 2 / 2 + 0.04) / log 2))
      + d * (1 + d) * (0.06 * (1 / 4 + sg L ^ 2)
        + 0.5 * (sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2)) := by
    intro d; unfold RTg; ring
  have hRT : RT L = RTg (dl L) L := rfl
  rw [hRT, key δ, key (dl L)]
  exact mono_shape hδ0 hδ (by positivity) (by positivity)

/-- `L^2 E <= 83` for tiny `delta`. -/
lemma L2_Ebg_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 0.000001) : L ^ 2 * Ebg δ L ≤ 83 := by
  have hL0 := L_pos hL
  have hu := uL_ge hL
  have hs := sqrtL_ge hL
  have hs2 := sqrtL_sq hL
  have hl2 := log_two_gt_d9
  have hl2pos : 0 < log 2 := by linarith
  have hV : Vp L ≤ 0.4588 * L := by unfold Vp; nlinarith
  have hV0 : 0 ≤ Vp L := by linarith [Vp_ge hL]
  have hLu : L ≤ 1.85 * uL L := by unfold uL Vp; nlinarith
  set u := uL L with hudef
  set e1 := exp (-(1 / 2 * u)) with he1
  set e2 := exp (-(2 / 3 * u)) with he2
  have he1' : exp (-u / 2) = e1 := by rw [he1]; congr 1; ring
  have he2' : exp (-(2 * u) / 3) = e2 := by rw [he2]; congr 1; ring
  have he3 : exp (-u) ≤ e1 := by rw [he1]; exact exp_le_exp.2 (by linarith)
  have he10 : 0 ≤ e1 := (exp_pos _).le
  have he20 : 0 ≤ e2 := (exp_pos _).le
  set X := (u + 2) * exp (-u / 2) + u / log 2 * (u / 2 + 0.75) * exp (-(2 * u) / 3)
    + 3 * exp (-u) with hX
  have hX0 : 0 ≤ X := by rw [hX]; have := (exp_pos (-u)).le; positivity
  have hXle : X ≤ 1.22 * u * e1 + 0.773 * u ^ 2 * e2 := by
    rw [hX, he1', he2']
    have a : (u + 2) * e1 + 3 * exp (-u) ≤ 1.22 * u * e1 := by nlinarith
    have hinv : u / log 2 ≤ 1.45 * u := by
      rw [div_le_iff₀ hl2pos]; nlinarith
    have b : u / log 2 * (u / 2 + 0.75) * e2 ≤ 0.773 * u ^ 2 * e2 := by
      have : u / log 2 * (u / 2 + 0.75) ≤ 1.45 * u * (0.533 * u) :=
        mul_le_mul hinv (by linarith) (by linarith) (by positivity)
      nlinarith
    linarith
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have hEb : Ebg δ L = (2 * (L + Vp L + 1) * (1 + δ)) * X := by
    unfold Ebg; rw [← hudef, h4, hX]; field_simp
  have hpref : L ^ 2 * (2 * (L + Vp L + 1) * (1 + δ)) ≤ 18.77 * u ^ 3 := by
    have h1 : L + Vp L + 1 ≤ 1.4822 * L := by linarith
    have h2 : 2 * (L + Vp L + 1) * (1 + δ) ≤ 2.96441 * L := by
      have : (L + Vp L + 1) * (1 + δ) ≤ 1.4822 * L * 1.000001 :=
        mul_le_mul h1 (by linarith) (by linarith) (by positivity)
      linarith
    have hL3 : L ^ 3 ≤ (1.85 * u) ^ 3 := pow_le_pow_left₀ hL0.le hLu 3
    have hu3 : 0 ≤ u ^ 3 := by positivity
    calc L ^ 2 * (2 * (L + Vp L + 1) * (1 + δ)) ≤ L ^ 2 * (2.96441 * L) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2.96441 * L ^ 3 := by ring
      _ ≤ 18.77 * u ^ 3 := by nlinarith
  have hm4 := pow_mul_exp_neg_le (k := 4) (c := 1 / 2) (u0 := 23.15) (u := u)
    (by norm_num) (by norm_num) hu
  have hm5 := pow_mul_exp_neg_le (k := 5) (c := 2 / 3) (u0 := 23.15) (u := u)
    (by norm_num) (by norm_num) hu
  have n4 := num_u4
  have n5 := num_u5
  calc L ^ 2 * Ebg δ L = (L ^ 2 * (2 * (L + Vp L + 1) * (1 + δ))) * X := by
        rw [hEb]; ring
    _ ≤ (18.77 * u ^ 3) * X := mul_le_mul_of_nonneg_right hpref hX0
    _ ≤ (18.77 * u ^ 3) * (1.22 * u * e1 + 0.773 * u ^ 2 * e2) :=
        mul_le_mul_of_nonneg_left hXle (by positivity)
    _ = 22.8994 * (u ^ 4 * e1) + 14.50921 * (u ^ 5 * e2) := by ring
    _ ≤ 22.8994 * 2.76 + 14.50921 * 1.34 := by
        rw [he1, he2]; gcongr <;> linarith
    _ ≤ 83 := by norm_num

end

section
variable {L H : ℝ}

/-- `-log pi + a1 <= -1.404`. -/
lemma cst_hi : -log π + a1 ≤ -1.404 := by
  have := log_pi_ge
  have := gamma_gt
  have := log_two_gt_d9
  unfold a1; linarith

/-- `-log pi + a1 >= -1.76`. -/
lemma cst_lo : -1.76 ≤ -log π + a1 := by
  have hpi' : log π ≤ 2 * log 2 := by
    have h := log_le_log pi_pos (show π ≤ (2 : ℝ) ^ 2 by nlinarith [pi_lt_d6])
    rw [log_pow] at h; push_cast at h; linarith
  have := Real.eulerMascheroniConstant_lt_two_thirds
  have := log_two_lt_d9
  unfold a1; linarith

/-- Facts on `delta = H exp(-L)` for `0 < H <= L^2`. -/
lemma delta_facts (hL : 42.8 ≤ L) (hH0 : 0 < H) (hHle : H ≤ L ^ 2) :
    0 ≤ H * exp (-L) ∧ H * exp (-L) ≤ dl L ∧ L ^ 2 * (H * exp (-L)) ≤ 0.001
      ∧ H * exp (-L) ≤ 0.000001 := by
  have hL0 := L_pos hL
  have hL2 : (42.8 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
  set δ := H * exp (-L) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδdl : δ ≤ dl L := by
    rw [hδ]; unfold dl; exact mul_le_mul_of_nonneg_right hHle (exp_pos _).le
  have hL4 := L4_exp_le hL
  have hL2δ : L ^ 2 * δ ≤ 0.001 := by
    have : L ^ 2 * δ ≤ L ^ 2 * dl L := mul_le_mul_of_nonneg_left hδdl (by positivity)
    have e : L ^ 2 * dl L = L ^ 4 * exp (-L) := by unfold dl; ring
    linarith
  have hδs : δ ≤ 0.000001 := by
    norm_num at hL2
    nlinarith
  exact ⟨hδ0, hδdl, hL2δ, hδs⟩

/-- The `T` row in terms of `X = L - log H - log pi + a1`. -/
lemma Tbg_le (hL : 42.8 ≤ L) (hH0 : 0 < H) (hHle : H ≤ L ^ 2) :
    0 ≤ Tbg (H * exp (-L)) L ∧
    Tbg (H * exp (-L)) L ≤ (L - log H + (-log π + a1)) ^ 2 + 1.8238 * L + 2.9025 := by
  have hL0 := L_pos hL
  obtain ⟨hδ0, hδdl, -, -⟩ := delta_facts hL hH0 hHle
  have hlogδ : log (H * exp (-L)) = log H - L := by
    rw [log_mul hH0.ne' (exp_pos _).ne', log_exp]; ring
  set δ := H * exp (-L) with hδ
  have hpa := pi_gt_d6
  have hpb := pi_lt_d6
  have hpi2a : (3.141592 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hpa.le 2
  have hpi2b : π ^ 2 ≤ (3.141593 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le hpb.le 2
  have hTpr : Tpr L ≤ 1.8238 * L + 0.08 := by
    unfold Tpr; rw [Vp_sq hL]
    have : 2 * (9 * L) / π ^ 2 ≤ 1.8238 * L := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hpi2a hL0.le
      norm_num at this
      linarith
    linarith
  have hTpr0 : 0 ≤ Tpr L := by unfold Tpr; positivity
  have hRT : RTg δ L ≤ 1 := (RTg_le_RT hL hδ0 hδdl).trans (RT_le_one hL)
  have hRT0 : 0 ≤ RTg δ L := by
    have := sg_nonneg hL
    have : 0 < log 2 := log_pos (by norm_num)
    have : 0 ≤ Vp L := by linarith [Vp_ge hL]
    unfold RTg
    positivity
  have e : Tbg δ L = (L - log H + (-log π + a1)) ^ 2 + (1 + π ^ 2 / 12) + Tpr L + RTg δ L := by
    unfold Tbg; rw [hlogδ]; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  norm_num at hpi2b
  linarith

/-- The square of the sum of the three roots is at most `T + 18.35` when `T <= L^2`. -/
lemma sum_sq_le (hL : 42.8 ≤ L) (hH0 : 0 < H) (hHle : H ≤ L ^ 2)
    (hTL2 : Tbg (H * exp (-L)) L ≤ L ^ 2) :
    (√(Tbg (H * exp (-L)) L) + √(Ebg (H * exp (-L)) L) + √(Bbg (H * exp (-L)) L)) ^ 2
      ≤ Tbg (H * exp (-L)) L + 18.35 := by
  have hL0 := L_pos hL
  obtain ⟨hδ0, hδdl, hL2δ, hδs⟩ := delta_facts hL hH0 hHle
  have hT0 := (Tbg_le hL hH0 hHle).1
  set δ := H * exp (-L) with hδ
  have hTL : √(Tbg δ L) ≤ L := (sqrt_le_left hL0.le).2 hTL2
  have hE := L2_Ebg_le hL hδ0 hδs
  have hE0 : 0 ≤ Ebg δ L := by
    have hu := uL_ge hL
    have : 0 < log 2 := log_pos (by norm_num)
    have : 0 ≤ L + Vp L + 1 := by linarith [Vp_ge hL]
    unfold Ebg
    positivity
  have hB0 : 0 ≤ Bbg δ L := by unfold Bbg; positivity
  have hB : L ^ 2 * Bbg δ L ≤ 0.0008 := by
    have hu := uL_ge hL
    have he : exp (-5 * uL L) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have hD0 : 0 ≤ L ^ 2 * δ := by positivity
    unfold Bbg
    calc L ^ 2 * (0.8 * δ * exp (-5 * uL L)) = 0.8 * (L ^ 2 * δ) * exp (-5 * uL L) := by ring
      _ ≤ 0.8 * (L ^ 2 * δ) * 1 := by gcongr
      _ ≤ 0.0008 := by linarith
  have hEs0 := sqrt_nonneg (Ebg δ L)
  have hBs0 := sqrt_nonneg (Bbg δ L)
  have hEL : L * √(Ebg δ L) ≤ 9.12 := by
    have h2 : (L * √(Ebg δ L)) ^ 2 = L ^ 2 * Ebg δ L := by rw [mul_pow, sq_sqrt hE0]
    nlinarith [mul_nonneg hL0.le hEs0]
  have hBL : L * √(Bbg δ L) ≤ 0.03 := by
    have h2 : (L * √(Bbg δ L)) ^ 2 = L ^ 2 * Bbg δ L := by rw [mul_pow, sq_sqrt hB0]
    nlinarith [mul_nonneg hL0.le hBs0]
  set b := √(Ebg δ L) + √(Bbg δ L) with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hLb : L * b ≤ 9.15 := by rw [hbdef]; nlinarith
  have hb : b ≤ 0.22 := by nlinarith [mul_le_mul_of_nonneg_right hL hb0]
  have hb2 : b ^ 2 ≤ 0.05 := by nlinarith
  have e : (√(Tbg δ L) + √(Ebg δ L) + √(Bbg δ L)) ^ 2
      = Tbg δ L + 2 * √(Tbg δ L) * b + b ^ 2 := by
    rw [hbdef]; nlinarith [sq_sqrt hT0]
  rw [e]
  have h1 : 2 * √(Tbg δ L) * b ≤ 2 * L * b := by
    have := mul_le_mul_of_nonneg_right hTL hb0; linarith
  nlinarith

/-- The right side is at least `H - (19.1/9) (H/L) - 0.212`. -/
lemma rhs_ge (hL : 42.8 ≤ L) (hH0 : 0 < H) (hHle : H ≤ L ^ 2) :
    H - 19.1 / 9 * (H / L) - 0.212
      ≤ H * (2 * (1 / 2 - 9.55 / Vp L ^ 2 - exp (-Vp L)) - 2 * (H * exp (-L))
          - L ^ 2 / (2 * π * exp (L / 2))) := by
  have hL0 := L_pos hL
  obtain ⟨hδ0, hδdl, hL2δ, hδs⟩ := delta_facts hL hH0 hHle
  set δ := H * exp (-L) with hδ
  have hV2 := Vp_sq hL
  have hXv := two_L2_exp_neg_V hL
  have hQ := L4_div_exp_half_le hL
  have hR0 : 2 * H * (1 / 2 - 9.55 / Vp L ^ 2 - exp (-Vp L))
      = H - 19.1 / 9 * (H / L) - 2 * H * exp (-Vp L) := by
    rw [hV2]; field_simp; ring
  have hHV : 2 * H * exp (-Vp L) ≤ 0.05 := by
    have : 2 * H * exp (-Vp L) ≤ 2 * L ^ 2 * exp (-Vp L) :=
      mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    linarith
  have hHδ : 2 * (H * δ) ≤ 0.002 := by
    have : H * δ ≤ L ^ 2 * δ := mul_le_mul_of_nonneg_right hHle hδ0
    linarith
  have hQ0 : 0 ≤ L ^ 2 / (2 * π * exp (L / 2)) := by positivity
  have hQ' : H * (L ^ 2 / (2 * π * exp (L / 2))) ≤ 0.16 := by
    have h1 : H * (L ^ 2 / (2 * π * exp (L / 2))) ≤ L ^ 2 * (L ^ 2 / (2 * π * exp (L / 2))) :=
      mul_le_mul_of_nonneg_right hHle hQ0
    have e : L ^ 2 * (L ^ 2 / (2 * π * exp (L / 2))) = L ^ 4 / exp (L / 2) / (2 * π) := by
      field_simp
    have h2 : L ^ 4 / exp (L / 2) / (2 * π) ≤ 0.16 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [pi_gt_d6]
    linarith
  have hR : H * (2 * (1 / 2 - 9.55 / Vp L ^ 2 - exp (-Vp L)) - 2 * δ
        - L ^ 2 / (2 * π * exp (L / 2)))
      = 2 * H * (1 / 2 - 9.55 / Vp L ^ 2 - exp (-Vp L)) - 2 * (H * δ)
        - H * (L ^ 2 / (2 * π * exp (L / 2))) := by ring
  rw [hR, hR0]
  linarith

end

/-! ### Family A: `H = (L - 2 log L)^2 + K L` -/

section
variable {K L : ℝ}

theorem HA_le_sq (_hK1 : 9 / 4 ≤ K) (hK2 : K ≤ 5 / 2) (hL : 42.8 ≤ L) : HA K L ≤ L ^ 2 := by
  have hL0 := L_pos hL
  have h1 := logL_ge hL
  have h2 := logL_le_frac hL
  unfold HA
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (show (0 : ℝ) ≤ log L by linarith),
    mul_nonneg (sub_nonneg.2 h1) hL0.le]

theorem HA_ge_two (hK1 : 9 / 4 ≤ K) (_hK2 : K ≤ 5 / 2) (hL : 42.8 ≤ L) : 2 ≤ HA K L := by
  unfold HA
  nlinarith [sq_nonneg (L - 2 * log L)]

set_option maxHeartbeats 800000 in
/-- **Range inequality** for `H = (L - 2 log L)^2 + K L`, `9/4 <= K <= 5/2`. -/
theorem range_A (hK1 : 9 / 4 ≤ K) (hK2 : K ≤ 5 / 2) (hL : 42.8 ≤ L) :
    (√(Tbg (HA K L * exp (-L)) L) + √(Ebg (HA K L * exp (-L)) L)
        + √(Bbg (HA K L * exp (-L)) L)) ^ 2
      < HA K L * (2 * (1 / 2 - 9.55 / Vp L ^ 2 - exp (-Vp L)) - 2 * (HA K L * exp (-L))
          - L ^ 2 / (2 * π * exp (L / 2))) := by
  have hL0 := L_pos hL
  have hl1 := logL_ge hL
  have hl2 := logL_le_frac hL
  have hHle := HA_le_sq hK1 hK2 hL
  have hH2 := HA_ge_two hK1 hK2 hL
  have hHdef : HA K L = (L - 2 * log L) ^ 2 + K * L := rfl
  set H := HA K L with hH
  set l := log L with hl
  set M := L - 2 * l with hM
  have hH0 : 0 < H := by linarith
  have hML : 0.8243 * L ≤ M := by rw [hM]; linarith
  have hM0 : 0 < M := by nlinarith
  have hlogM : l - 0.1959 ≤ log M := by
    have h := log_ge_of_pow8 (y := M / L) (r := 0.9761) (by norm_num)
      (by rw [le_div_iff₀ hL0]; norm_num; linarith)
    rw [log_div hM0.ne' hL0.ne'] at h
    norm_num at h
    linarith
  have hlogH : 2 * log M + K / L ≤ log H := by
    have hM2 : 0 < M ^ 2 := by positivity
    have h := one_sub_inv_le_log_of_pos (x := H / M ^ 2) (by positivity)
    rw [log_div hH0.ne' hM2.ne', log_pow, inv_div] at h
    have e : 1 - M ^ 2 / H = K * L / H := by
      rw [hHdef]; field_simp; ring
    have h2 : K / L ≤ K * L / H := by
      rw [div_le_div_iff₀ hL0 hH0]
      nlinarith [mul_le_mul_of_nonneg_left hHle (show (0 : ℝ) ≤ K by linarith)]
    push_cast at h
    linarith
  have hlogH' : log H ≤ 2 * l := by
    have h := log_le_log hH0 hHle
    rw [log_pow] at h; push_cast at h; linarith
  have hc1 := cst_hi
  have hc2 := cst_lo
  set c := -log π + a1 with hc
  set q := K / L with hq
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (by linarith) hL0.le
  have hq1 : q ≤ 0.0585 := by rw [hq, div_le_iff₀ hL0]; nlinarith
  have hMq : 0.8243 * K ≤ M * q := by
    rw [hq, ← mul_div_assoc, le_div_iff₀ hL0]
    nlinarith [mul_le_mul_of_nonneg_right hML (show (0 : ℝ) ≤ K by linarith)]
  obtain ⟨-, hT⟩ := Tbg_le hL hH0 hHle
  rw [← hc] at hT
  set X := L - log H + c with hX
  have hXhi : X ≤ M - 1.0122 - q := by rw [hX]; linarith
  have hX0 : 0 ≤ X := by rw [hX]; linarith
  have hXsq : X ^ 2 ≤ M ^ 2 - 2.0244 * M - 1.6486 * K + 1.147 := by
    have h1 : X ^ 2 ≤ (M - 1.0122 - q) ^ 2 := pow_le_pow_left₀ hX0 hXhi 2
    have h2 : (1.0122 + q) ^ 2 ≤ 1.147 := by nlinarith
    have e : (M - 1.0122 - q) ^ 2 = M ^ 2 - 2.0244 * M - 2 * (M * q) + (1.0122 + q) ^ 2 := by
      ring
    linarith
  have hTL2 : Tbg (H * exp (-L)) L ≤ L ^ 2 := by
    have : M ^ 2 ≤ L ^ 2 - 13 * L := by
      rw [hM]
      nlinarith [mul_nonneg (sub_nonneg.2 hl2) (show (0 : ℝ) ≤ l by linarith),
        mul_nonneg (sub_nonneg.2 hl1) hL0.le]
    linarith
  have hS := sum_sq_le hL hH0 hHle hTL2
  have hR := rhs_ge hL hH0 hHle
  have hHL : H / L ≤ L - 3.6486 * l + K := by
    rw [div_le_iff₀ hL0, hHdef]
    nlinarith [mul_nonneg (sub_nonneg.2 hl2) (show (0 : ℝ) ≤ l by linarith)]
  have hfin : 0 < (K - 1.92163) * L + 3.6943 * l - 0.4737 * K - 22.62 := by
    have hp : 0 ≤ (K - 9 / 4) * (L - 42.8) :=
      mul_nonneg (sub_nonneg.2 hK1) (sub_nonneg.2 hL)
    have e : (K - 9 / 4) * (L - 42.8) = K * L - 9 / 4 * L - 42.8 * K + 96.3 := by ring
    have e2 : (K - 1.92163) * L = K * L - 1.92163 * L := by ring
    linarith
  have hHM : H = M ^ 2 + K * L := hHdef
  linarith

end

/-- The case `K = 5/2`. -/
theorem range_A_five_halves {L : ℝ} (hL : 42.8 ≤ L) :
    (√(Tbg (HA (5 / 2) L * exp (-L)) L) + √(Ebg (HA (5 / 2) L * exp (-L)) L)
        + √(Bbg (HA (5 / 2) L * exp (-L)) L)) ^ 2
      < HA (5 / 2) L * (2 * (1 / 2 - 9.55 / Vp L ^ 2 - exp (-Vp L))
          - 2 * (HA (5 / 2) L * exp (-L)) - L ^ 2 / (2 * π * exp (L / 2))) :=
  range_A (by norm_num) le_rfl hL

/-- The case `K = 9/4`. -/
theorem range_A_nine_quarters {L : ℝ} (hL : 42.8 ≤ L) :
    (√(Tbg (HA (9 / 4) L * exp (-L)) L) + √(Ebg (HA (9 / 4) L * exp (-L)) L)
        + √(Bbg (HA (9 / 4) L * exp (-L)) L)) ^ 2
      < HA (9 / 4) L * (2 * (1 / 2 - 9.55 / Vp L ^ 2 - exp (-Vp L))
          - 2 * (HA (9 / 4) L * exp (-L)) - L ^ 2 / (2 * π * exp (L / 2))) :=
  range_A le_rfl (by norm_num) hL

/-! ### Family B: `H = L^2 - 3 L log L` -/

/-- The interval length `H = L^2 - 3 L log L`. -/
noncomputable def HB (L : ℝ) : ℝ := L ^ 2 - 3 * L * log L

section
variable {L : ℝ}

theorem HB_le_sq (hL : 42.8 ≤ L) : HB L ≤ L ^ 2 := by
  have hL0 := L_pos hL
  have h1 := logL_ge hL
  unfold HB
  nlinarith [mul_nonneg hL0.le (show (0 : ℝ) ≤ log L by linarith)]

theorem HB_ge_two (hL : 42.8 ≤ L) : 2 ≤ HB L := by
  have hL0 := L_pos hL
  have h2 := logL_le_frac hL
  unfold HB
  nlinarith [mul_nonneg hL0.le (sub_nonneg.2 h2)]

set_option maxHeartbeats 800000 in
/-- **Range inequality** for `H = L^2 - 3 L log L`. -/
theorem range_B (hL : 42.8 ≤ L) :
    (√(Tbg (HB L * exp (-L)) L) + √(Ebg (HB L * exp (-L)) L)
        + √(Bbg (HB L * exp (-L)) L)) ^ 2
      < HB L * (2 * (1 / 2 - 9.55 / Vp L ^ 2 - exp (-Vp L)) - 2 * (HB L * exp (-L))
          - L ^ 2 / (2 * π * exp (L / 2))) := by
  have hL0 := L_pos hL
  have hl1 := logL_ge hL
  have hl2 := logL_le_frac hL
  have hHle := HB_le_sq hL
  have hH2 := HB_ge_two hL
  have hHdef : HB L = L ^ 2 - 3 * L * log L := rfl
  set H := HB L with hH
  set l := log L with hl
  have hH0 : 0 < H := by linarith
  have hHL2 : 0.73645 ≤ H / L ^ 2 := by
    rw [le_div_iff₀ (by positivity), hHdef]
    nlinarith [mul_nonneg hL0.le (sub_nonneg.2 hl2)]
  have hlogH : 2 * l - 0.31256 ≤ log H := by
    have h := log_ge_of_pow8 (y := H / L ^ 2) (r := 0.9624) (by norm_num)
      (le_trans (by norm_num) hHL2)
    rw [log_div hH0.ne' (by positivity), log_pow] at h
    push_cast at h
    norm_num at h
    linarith
  have hlogH' : log H ≤ 2 * l := by
    have h := log_le_log hH0 hHle
    rw [log_pow] at h; push_cast at h; linarith
  have hc1 := cst_hi
  have hc2 := cst_lo
  set c := -log π + a1 with hc
  obtain ⟨-, hT⟩ := Tbg_le hL hH0 hHle
  rw [← hc] at hT
  set M := L - 2 * l with hM
  set X := L - log H + c with hX
  have hXhi : X ≤ M - 1.0914 := by rw [hX, hM]; linarith
  have hX0 : 0 ≤ X := by rw [hX]; linarith
  have hXsq : X ^ 2 ≤ M ^ 2 - 2.1828 * M + 1.1912 := by
    have h1 : X ^ 2 ≤ (M - 1.0914) ^ 2 := pow_le_pow_left₀ hX0 hXhi 2
    nlinarith
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hlL : 2.435 * L ≤ l * L - 4 * l ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl2) (show (0 : ℝ) ≤ l by linarith),
      mul_nonneg (sub_nonneg.2 hl1) hL0.le]
  have hM2 : M ^ 2 = L ^ 2 - 4 * (l * L) + 4 * l ^ 2 := by rw [hM]; ring
  have hTL2 : Tbg (H * exp (-L)) L ≤ L ^ 2 := by
    have : 3.25 * L ≤ l * L - l ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hl2) (show (0 : ℝ) ≤ l by linarith),
        mul_nonneg (sub_nonneg.2 hl1) hL0.le]
    linarith
  have hS := sum_sq_le hL hH0 hHle hTL2
  have hR := rhs_ge hL hH0 hHle
  have hHL : H / L = L - 3 * l := by
    rw [hHdef]; field_simp
  have hHe : H = L ^ 2 - 3 * (l * L) := by rw [hHdef]; ring
  rw [hHL] at hR
  linarith

end

end LeanLab.Routes.GoldbachSub

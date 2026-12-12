module

public import LeanLab.Routes.GoldbachSub.Defs
public import LeanLab.Vendor.GoldbachRH.Main

/-!
# Goldbach numbers in intervals shorter than `log² x`: the master theorem

Delta-general copies of three vendored steps (`GoldbachRH.primePowerBound`,
`GoldbachRH.wms_of_lemmas` and the large `x` branch of `GoldbachRH.goldbach_log_sq`), with the
relative length `δ` free in `[2 / x, log² x / x]` instead of fixed at `log² x / x`.

* `primePowerG`: the prime power row for `0 ≤ δ ≤ dl (log x)`.
* `wmsG`: the weighted mean square bound for `2 / x ≤ δ ≤ dl (log x)`.
* `masterG`: a Goldbach number in `(x, x + H]` for `2 ≤ H ≤ log² x`, given the range condition.
-/

@[expose] public section


open Real MeasureTheory Set
open scoped ENNReal

namespace LeanLab.Routes.GoldbachSub

open GoldbachRH

/-- `δ² * 2 x e^V ≤ 4` for `0 ≤ δ ≤ dl (log x)`. -/
lemma small_paramG {x δ : ℝ} (hx0 : 0 < x) (hL : (42.8 : ℝ) ≤ log x) (hd0 : 0 ≤ δ)
    (hd : δ ≤ dl (log x)) : δ ^ 2 * (2 * (x * exp (Vp (log x)))) ≤ 4 := by
  have h1 : δ ^ 2 ≤ dl (log x) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have h2 : (0 : ℝ) ≤ 2 * (x * exp (Vp (log x))) := by positivity
  exact (mul_le_mul_of_nonneg_right h1 h2).trans (small_param hx0 hL)

set_option maxSynthPendingDepth 3 in
/-- **The prime power row for a general `δ`.** Copy of `GoldbachRH.primePowerBound`. -/
theorem primePowerG {x δ : ℝ} (hx : 3.9e18 ≤ x) (hd0 : 0 ≤ δ) (hd : δ ≤ dl (log x)) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Pfun δ y ^ 2 * weight x (Vp (log x)) y)
      ≤ ENNReal.ofReal (δ * x ^ 2 * Ebg δ (log x)) := by
  have hx0 : 0 < x := by linarith
  have hL := log_ge_of_ge hx
  have hsmall0 := small_paramG hx0 hL hd0 hd
  have hδ1 : δ ≤ 0.29 := hd.trans (dl_le hL)
  set L := log x with hLdef
  set V := Vp L with hVdef
  set u := uL L with hudef
  have hV : 0 < V := by linarith [Vp_ge hL]
  have hδ0 : 0 ≤ δ := hd0
  have hu : (23.15 : ℝ) ≤ u := uL_ge hL
  have hy0 : x * exp (-V) = exp u := x_exp_neg_Vp hx0
  have hθ : ∀ t : ℝ, 0 < t → Chebyshev.theta t ≤ log 4 * t := fun t ht =>
    Chebyshev.theta_le_log4_mul_x ht.le
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  set Y1 := x * exp V with hY1
  set M : ℕ := ⌊2 * Y1⌋₊ + 1 with hM
  set N : ℕ := ⌊(L + V + 1) / log 2⌋₊ with hN
  have hY1pos : 0 < Y1 := by positivity
  have hlogY1 : log Y1 = L + V := by rw [hY1, log_mul hx0.ne' (exp_pos _).ne', log_exp]
  have hexpu : 3 ≤ exp u := by linarith [add_one_le_exp u]
  -- the pointwise bound
  set T : ℕ → ℕ → ℝ → ℝ := fun k p y =>
    (if y < (p : ℝ) ^ k ∧ (p : ℝ) ^ k ≤ (1 + δ) * y then (N : ℝ) * log p ^ 2 else 0)
      * weight x V y with hT
  have hTnn : ∀ k p y, 0 ≤ T k p y := by
    intro k p y
    simp only [hT]
    exact mul_nonneg (by split_ifs <;> positivity) (weight_nonneg (x := x) hV y)
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (Pfun δ y ^ 2 * weight x V y)
      ≤ ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ENNReal.ofReal (T k p y) := by
    intro y hy
    have hy : 0 < y := hy
    have hsum : ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ENNReal.ofReal (T k p y)
        = ENNReal.ofReal (∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, T k p y) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun p _ => hTnn k p y]
      exact Finset.sum_congr rfl fun k _ =>
        (ENNReal.ofReal_sum_of_nonneg fun p _ => hTnn k p y).symm
    rw [hsum]
    apply ENNReal.ofReal_le_ofReal
    by_cases hw : weight x V y = 0
    · rw [hw, mul_zero]
      exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun p _ => hTnn k p y
    have hy0' : exp u < y := by
      rw [← hy0]; by_contra h; exact hw (weight_eq_zero hx0 hV hy (not_lt.1 h))
    have hyY : y < Y1 := by
      by_contra h; exact hw (weight_eq_zero_of_ge hx0 hV (not_lt.1 h))
    have hy2 : 2 ≤ y := by linarith
    have hb2 : (1 + δ) * y ≤ 2 * Y1 := by nlinarith
    have hbM : (1 + δ) * y ≤ M := by
      have := Nat.lt_floor_add_one (2 * Y1)
      rw [hM]; push_cast; linarith
    have hNb : ⌊log ((1 + δ) * y) / log 2⌋₊ ≤ N := by
      apply Nat.floor_le_floor
      apply div_le_div_of_nonneg_right _ hl2.le
      rw [log_mul (by positivity) hy.ne']
      have h1 : log (1 + δ) ≤ δ := by linarith [log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)]
      have h2 : log y ≤ L + V := by rw [← hlogY1]; exact log_le_log hy hyY.le
      linarith
    have hsm : δ ^ 2 * ((1 + δ) * y) ≤ 4 := by
      calc δ ^ 2 * ((1 + δ) * y) ≤ δ ^ 2 * (2 * Y1) := by gcongr
        _ ≤ 4 := hsmall0
    rw [Pfun_eq hδ0 hy2 hbM hNb]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 2 N) (f := fun k => Pk δ M k y)
    have hcard : ((Finset.Icc 2 N).card : ℝ) ≤ N := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 2 ≤ N)
    have hR : ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, T k p y
        = (N : ℝ) * (∑ k ∈ Finset.Icc 2 N, Pk δ M k y ^ 2) * weight x V y := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Pk_sq hδ0 (Finset.mem_Icc.1 hk).1 hsm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hT]
      split_ifs <;> ring
    rw [hR]
    have hw0 := weight_nonneg (x := x) hV y
    have hsq : (∑ k ∈ Finset.Icc 2 N, Pk δ M k y) ^ 2
        ≤ (N : ℝ) * ∑ k ∈ Finset.Icc 2 N, Pk δ M k y ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hcard
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact mul_le_mul_of_nonneg_right hsq hw0
  -- integrate term by term
  have hmeas : ∀ k p, Measurable fun y => ENNReal.ofReal (T k p y) := fun k p =>
    measurable_window x V δ _ _
  have hwin : ∀ k ∈ Finset.Icc 2 N, ∀ p ∈ Pset M,
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (T k p y)
        ≤ ENNReal.ofReal (if exp u < (p : ℝ) ^ k then
            (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0) := by
    intro k _ p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.one_lt.le
    rw [← hy0]
    exact lintegral_window hx0 hV hδ0 (by positivity) (by positivity)
  -- the real sum
  set Sk : ℕ → ℝ := fun k => ∑ p ∈ Pset M,
    (if exp u < (p : ℝ) ^ k then log p ^ 2 / (p : ℝ) ^ k else 0) with hSk
  have hSk_le : ∀ k ∈ Finset.Icc 2 N, Sk k ≤ log 4 * Bk u (k - 2) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by have := (Finset.mem_Icc.1 hk).1; omega⟩
    simp only [hSk, Nat.add_sub_cancel]
    have := sum_k_bound (log_nonneg (by norm_num)) hθ j u M
    simpa [Pset, Bk, Gk] using this
  have hsumB : ∑ k ∈ Finset.Icc 2 N, Bk u (k - 2) ≤ (u + 2) * exp (-u / 2)
      + u / log 2 * (u / 2 + 3 / 4) * exp (-(2 * u) / 3) + 3 * exp (-u) := by
    rw [show Finset.Icc 2 N = Finset.Ico 2 (N + 1) by ext; simp,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact sum_Bk_le hu _
  have hreal : ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, (if exp u < (p : ℝ) ^ k then
      (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0)
      ≤ δ * x ^ 2 * Ebg δ L := by
    have e : ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, (if exp u < (p : ℝ) ^ k then
        (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0)
        = (N : ℝ) * δ * (1 + δ) * x ^ 2 * ∑ k ∈ Finset.Icc 2 N, Sk k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hSk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [e]
    have hS1 : ∑ k ∈ Finset.Icc 2 N, Sk k ≤ log 4 * ((u + 2) * exp (-u / 2)
        + u / log 2 * (u / 2 + 3 / 4) * exp (-(2 * u) / 3) + 3 * exp (-u)) := by
      calc ∑ k ∈ Finset.Icc 2 N, Sk k ≤ ∑ k ∈ Finset.Icc 2 N, log 4 * Bk u (k - 2) :=
            Finset.sum_le_sum hSk_le
        _ = log 4 * ∑ k ∈ Finset.Icc 2 N, Bk u (k - 2) := by rw [Finset.mul_sum]
        _ ≤ _ := by gcongr
    have hNle : (N : ℝ) ≤ (L + V + 1) / log 2 := Nat.floor_le (by have := Vp_ge hL; positivity)
    have hSnn : 0 ≤ ∑ k ∈ Finset.Icc 2 N, Sk k :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun p _ => by
        split_ifs
        · have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; positivity
        · exact le_refl 0
    have hEb : δ * x ^ 2 * Ebg δ L = (L + V + 1) / log 2 * δ * (1 + δ) * x ^ 2 * (log 4 *
        ((u + 2) * exp (-u / 2) + u / log 2 * (u / 2 + 3 / 4) * exp (-(2 * u) / 3)
          + 3 * exp (-u))) := by
      rw [Ebg, ← hVdef, ← hudef]; norm_num; ring
    rw [hEb]
    have hA : 0 ≤ δ * (1 + δ) * x ^ 2 := by positivity
    calc (N : ℝ) * δ * (1 + δ) * x ^ 2 * ∑ k ∈ Finset.Icc 2 N, Sk k
        ≤ (L + V + 1) / log 2 * δ * (1 + δ) * x ^ 2 * ∑ k ∈ Finset.Icc 2 N, Sk k := by
          have := mul_le_mul_of_nonneg_right hNle (mul_nonneg hA hSnn)
          nlinarith [this]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left hS1
          have := Vp_ge hL
          positivity
  calc ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Pfun δ y ^ 2 * weight x V y)
      ≤ ∫⁻ y in Ioi (0 : ℝ), ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ENNReal.ofReal (T k p y) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (T k p y) := by
        rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun p _ => hmeas k p]
        exact Finset.sum_congr rfl fun k _ => lintegral_finsetSum _ fun p _ => hmeas k p
    _ ≤ ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ENNReal.ofReal (if exp u < (p : ℝ) ^ k then
          (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun p hp => hwin k hk p hp
    _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, (if exp u < (p : ℝ) ^ k then
          (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0)) := by
        have hnn : ∀ k p : ℕ, 0 ≤ (if exp u < (p : ℝ) ^ k then
            (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0) := by
          intro k p; split_ifs
          · have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; positivity
          · exact le_refl 0
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun p _ => hnn k p]
        exact Finset.sum_congr rfl fun k _ =>
          (ENNReal.ofReal_sum_of_nonneg fun p _ => hnn k p).symm
    _ ≤ ENNReal.ofReal (δ * x ^ 2 * Ebg δ L) := ENNReal.ofReal_le_ofReal hreal

/-! ### Nonnegativity of the rows -/

lemma RTg_nonneg {δ L : ℝ} (hL : (42.8 : ℝ) ≤ L) (hδ : 0 ≤ δ) : 0 ≤ RTg δ L := by
  have := sg_nonneg hL
  have : 0 < log 2 := log_pos (by norm_num)
  have : 0 ≤ Vp L := by linarith [Vp_ge hL]
  unfold RTg
  positivity

lemma Tbg_pos {δ L : ℝ} (hL : (42.8 : ℝ) ≤ L) (hδ : 0 ≤ δ) : 0 < Tbg δ L := by
  have h1 := RTg_nonneg hL hδ
  have h2 : 0 < (-log δ - log π + a1) ^ 2 + (1 + π ^ 2 / 12) + Tpr L := by
    unfold Tpr; positivity
  unfold Tbg
  linarith

lemma Ebg_pos {δ L : ℝ} (hL : (42.8 : ℝ) ≤ L) (hδ : 0 ≤ δ) : 0 < Ebg δ L := by
  have hu : 0 < uL L := by linarith [uL_ge hL]
  have hV : 0 < Vp L := by linarith [Vp_ge hL]
  have hL0 : 0 < L := by linarith
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hl4 : 0 < log 4 := log_pos (by norm_num)
  have h1 : 0 < (L + Vp L + 1) / log 2 := by positivity
  have h2 : 0 < 1 + δ := by linarith
  have h3 : 0 < (uL L + 2) * exp (-uL L / 2)
      + uL L / log 2 * (uL L / 2 + 0.75) * exp (-(2 * uL L) / 3) + 3 * exp (-uL L) := by
    positivity
  unfold Ebg
  exact mul_pos (mul_pos (mul_pos h1 h2) hl4) h3

lemma Bbg_pos {δ L : ℝ} (hδ : 0 < δ) : 0 < Bbg δ L := by
  unfold Bbg; positivity

/-! ### The weighted mean square bound -/

/-- **The weighted mean square bound for a general `δ`.** Copy of `GoldbachRH.wms_of_lemmas`. -/
theorem wmsG (hT : TRowG) (hRH : RiemannHypothesis) (hEF : ExplicitFormulaPsi) {x δ : ℝ}
    (hx : 3.9e18 ≤ x) (hlo : 2 / x ≤ δ) (hhi : δ ≤ dl (log x)) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Vθ δ y ^ 2 * weight x (Vp (log x)) y)
      ≤ ENNReal.ofReal (δ * x ^ 2 *
          (√(Tbg δ (log x)) + √(Ebg δ (log x)) + √(Bbg δ (log x))) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hL := log_ge_of_ge hx
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hlo
  have hTrow := hT hRH x hx δ hlo hhi
  have hPP := primePowerG hx hδ.le hhi
  set L := log x with hLdef
  set V := Vp L with hVdef
  have hV : 0 < V := by linarith [Vp_ge hL]
  have hu := uL_ge hL
  have hy0 : x * exp (-V) = exp (uL L) := x_exp_neg_Vp hx0
  have hexpu : 3 ≤ exp (uL L) := by linarith [add_one_le_exp (uL L)]
  have hTb : 0 < Tbg δ L := Tbg_pos hL hδ.le
  have hEb : 0 < Ebg δ L := Ebg_pos hL hδ.le
  have hBb : 0 < Bbg δ L := Bbg_pos hδ
  -- the three bounds
  have hA : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Afun δ y ^ 2 * weight x V y)
      ≤ ENNReal.ofReal (δ * x ^ 2 * √(Tbg δ L) ^ 2) := by
    calc _ ≤ ENNReal.ofReal (x ^ 2) * Tsum δ V :=
          lemma7 hRH hEF x V δ hx0 hV hδ.le (by rw [hy0]; linarith)
      _ ≤ ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (δ * Tbg δ L) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg x), sq_sqrt hTb.le]; congr 1; ring
  have hB : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Bfun δ y ^ 2 * weight x V y)
      ≤ ENNReal.ofReal (δ * x ^ 2 * √(Bbg δ L) ^ 2) := by
    calc _ ≤ ENNReal.ofReal (4 / 5 * δ ^ 2 * x ^ 2 / (x * exp (-V)) ^ 5) :=
          lemma8 hx0 hV hδ.le (by rw [hy0]; exact hexpu)
      _ = _ := by
        rw [sq_sqrt hBb.le, hy0, ← exp_nat_mul]
        congr 1
        unfold Bbg
        rw [show -5 * uL L = -((5 : ℕ) * uL L) by push_cast; ring, exp_neg]
        field_simp
        norm_num
  have hP : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Pfun δ y ^ 2 * weight x V y)
      ≤ ENNReal.ofReal (δ * x ^ 2 * √(Ebg δ L) ^ 2) := by
    rw [sq_sqrt hEb.le]; exact hPP
  have hmain := lintegral_three (ω := weight x V) (A := Afun δ) (B := Bfun δ) (P := Pfun δ)
    (weight_nonneg hV) (((measurable_Afun δ).pow_const 2).mul (measurable_weight x V))
    (((measurable_Bfun δ).pow_const 2).mul (measurable_weight x V))
    (by positivity) (sqrt_pos.2 hTb) (sqrt_pos.2 hBb) (sqrt_pos.2 hEb) hA hB hP
  calc ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Vθ δ y ^ 2 * weight x V y)
      = ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal ((Afun δ y + Bfun δ y - Pfun δ y) ^ 2 * weight x V y) := by
        simp_rw [Vθ_eq]
    _ ≤ _ := hmain
    _ = _ := by congr 1; ring

/-! ### The master theorem -/

/-- **Master theorem.** Under RH, Schoenfeld's bound, the explicit formula and the general
`𝒯` row: if `2 ≤ H ≤ log² x` and the range condition `hcond` holds at `δ = H / x`, then
`(x, x + H]` contains a Goldbach number. Copy of the large `x` branch of
`GoldbachRH.goldbach_log_sq`. -/
theorem masterG (hRH : RiemannHypothesis) (hSch : RiemannHypothesis → SchoenfeldTheta)
    (hEF : ExplicitFormulaPsi) (hT : TRowG) {x H : ℝ} (hx : 3.9e18 ≤ x) (hH2 : 2 ≤ H)
    (hHL : H ≤ log x ^ 2)
    (hcond : (√(Tbg (H / x) (log x)) + √(Ebg (H / x) (log x)) + √(Bbg (H / x) (log x))) ^ 2
        < H * (2 * (1 / 2 - 9.55 / Vp (log x) ^ 2 - exp (-Vp (log x))) - 2 * (H / x)
            - log x ^ 2 / (2 * π * √x))) :
    ∃ n : ℕ, IsGoldbachNumber n ∧ x < n ∧ (n : ℝ) ≤ x + H := by
  by_contra hcon
  push Not at hcon
  have hx0 : 0 < x := by linarith
  have hL : (42.8 : ℝ) ≤ log x := log_ge_of_ge hx
  have hlo : 2 / x ≤ H / x := div_le_div_of_nonneg_right hH2 hx0.le
  have hhi : H / x ≤ dl (log x) := by
    rw [dl_log hx0]; exact div_le_div_of_nonneg_right hHL hx0.le
  have hup := wmsG hT hRH hEF hx hlo hhi
  have hδ1 : H / x ≤ 1 := by linarith [dl_le hL]
  have hδx : H / x * x = H := by field_simp
  have hδ : 0 < H / x := by positivity
  -- `x e^{-V} = e^{u}` with `u ≥ 23.15`
  have hxe : x * exp (-Vp (log x)) = exp (uL (log x)) := x_exp_neg_Vp hx0
  have hV : 0 < Vp (log x) := by linarith [Vp_ge hL]
  have hy0 : 599 ≤ x * exp (-Vp (log x)) := by
    rw [hxe]
    have hu := uL_ge hL
    have h3 := pow_div_factorial_le_exp (uL (log x)) (by linarith) 3
    norm_num [Nat.factorial] at h3
    have hu3 : (23.15 : ℝ) ^ 3 ≤ uL (log x) ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
    norm_num at hu3
    linarith
  have hy0' : x * exp (-Vp (log x)) ≤ x / 2 := by
    have h1 : exp (-Vp (log x)) ≤ exp (-1) := exp_le_exp.2 (by linarith [Vp_ge hL])
    have h2 : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
      linarith [exp_one_gt_d9]
    nlinarith
  -- no Goldbach number in `(x, (1+δ)x]`
  have hNG : ∀ n : ℕ, IsGoldbachNumber n → x < n → (n : ℝ) ≤ (1 + H / x) * x → False := by
    intro n hn h1 h2
    have := hcon n hn h1
    have e : (1 + H / x) * x = x + H := by rw [add_mul, one_mul, hδx]
    linarith
  have hlow := cover_lower_bound_fm hx0 hV hδ hδ1 hy0 hy0' (hSch hRH) hNG
  set δ := H / x with hδdef
  set L := log x with hLdef
  set V := Vp L with hVdef
  set S := √(Tbg δ L) + √(Ebg δ L) + √(Bbg δ L) with hS
  set m := 2 * (1 / 2 - 9.55 / V ^ 2 - exp (-V)) - 2 * δ - L ^ 2 / (2 * π * √x) with hm
  have hRHS0 : 0 ≤ δ * x ^ 2 * S ^ 2 := by positivity
  have hcomb : δ ^ 2 * x ^ 3 * m ≤ δ * x ^ 2 * S ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff hRHS0).1 (hlow.trans hup)
  have hpos : 0 < δ * x ^ 2 := by positivity
  have h1 : δ * x ^ 2 * (H * m) ≤ δ * x ^ 2 * S ^ 2 := by
    calc δ * x ^ 2 * (H * m) = δ ^ 2 * x ^ 3 * m := by rw [← hδx]; ring
      _ ≤ _ := hcomb
  have h2 := le_of_mul_le_mul_left h1 hpos
  linarith

end LeanLab.Routes.GoldbachSub

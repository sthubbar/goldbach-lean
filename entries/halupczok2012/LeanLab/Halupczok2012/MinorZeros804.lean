module

public import LeanLab.Halupczok2012.MinorWindows804

/-!
Perelli and Pintz 1993 page 48 displays 22 and 25.
The finite mean square estimate uses the zero pair kernel proved from
Perelli and Pintz 1992 page 366 display 32.
Sources https://doi.org/10.1112/jlms/s2-47.1.41 and https://www.numdam.org/item/CM_1992__82_3_355_0/.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorZeros

open Finset MeasureTheory Set
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Split398aMajorLeaves (kRange_eq_floor_Ioc)
open LeanLab.PerelliPintz1992.Section6

/-- PP1993 page 48 before display 25. The coefficient of a zero in the
relative window is bounded by the squared weight used in the density step. -/
theorem relative_zero_coefficient {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)‖ ^ 2 ≤
      10 * (θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2)) := by
  have hρ : ρ ≠ 0 := by intro h; simp [h] at hρ0
  have hx : 0 < 1 + θ := by linarith
  have hsmall := LeanLab.Perelli1996.WindowZeroS142.window_zero_bound (1 + θ) θ hθ
    (by linarith) ρ hρ
  have hsmall' : ‖((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)‖ ≤ θ := by
    rw [show 1 + θ - θ = (1 : ℝ) by ring, Complex.ofReal_one, Complex.one_cpow,
      Real.one_rpow, max_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))] at hsmall
    simpa using hsmall
  let z := ((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)
  have hnorm : ‖(((1 + θ : ℝ) : ℂ) ^ ρ)‖ ≤ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    calc
      _ ≤ (1 + θ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hρ1
      _ ≤ _ := by rw [Real.rpow_one]; linarith
  have him : ‖z‖ * |ρ.im| ≤ 3 := by
    calc
      _ ≤ ‖z‖ * ‖ρ‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (norm_nonneg _)
      _ = ‖(((1 + θ : ℝ) : ℂ) ^ ρ - 1)‖ := by dsimp [z]; rw [norm_div]; field_simp
      _ ≤ ‖(((1 + θ : ℝ) : ℂ) ^ ρ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; linarith [hnorm]
  have ha := pow_le_pow_left₀ (norm_nonneg _) hsmall' 2
  have hb := pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) (abs_nonneg _)) him 2
  rw [mul_pow, sq_abs] at hb
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  change ‖z‖ ^ 2 * (1 + θ ^ 2 * ρ.im ^ 2) ≤ 10 * θ ^ 2
  nlinarith only [ha, mul_le_mul_of_nonneg_left hb (sq_nonneg θ)]

set_option maxHeartbeats 800000 in
/-- PP1993 page 48 before display 25. The mean square of a finite family of
relative zero increments is controlled by the multiplicity weighted zero sum.
The unit height count is the only input about the family. -/
theorem relative_zero_mean (Z : Finset ℂ) (m : ℂ → ℕ) {M θ Y B : ℝ}
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ Y)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B) :
    (∫ x in Icc M (3 * M), ‖∑ ρ ∈ Z, (m ρ : ℂ) *
          (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ)‖ ^ 2) ≤
      3600 * M * B * (1 + Real.log (⌈2 * Y⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * M ^ (2 * ρ.re) * (θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2)) := by
  let b (ρ : ℂ) : ℂ := ((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)
  let a (ρ : ℂ) : ℂ := (m ρ : ℂ) * b ρ
  let w (ρ : ℂ) : ℝ := ‖b ρ‖ * M ^ (ρ.re - 1)
  let K := ⌈2 * Y⌉₊
  let L := 1 + Real.log ((K : ℝ) + 1)
  let D (x : ℝ) := ‖∑ ρ ∈ Z, a ρ * (x : ℂ) ^ (ρ - 1)‖ ^ 2
  have hrow (ρ : ℂ) (hρ : ρ ∈ Z) :
      (∑ z ∈ Z, (m z : ℝ) / max 1 |ρ.im - z.im|) ≤ 4 * B * L := by
    simp_rw [abs_sub_comm ρ.im]
    refine zero_kernel_row_bound Z (fun z => (m z : ℝ)) Complex.im ρ.im B K
      (fun _ _ => Nat.cast_nonneg _) hB ?_ hunit
    intro z hz
    exact (abs_sub _ _).trans ((add_le_add (hZ z hz).2.2 (hZ ρ hρ).2.2).trans
      (by rw [← two_mul]; exact Nat.le_ceil _))
  have hm := finite_zero_mean_square_bound Z a hM (fun ρ hρ => ⟨(hZ ρ hρ).1.le, (hZ ρ hρ).2.1⟩)
  have hpow (ρ z : ℂ) : M ^ (ρ.re + z.re - 2) =
      M ^ (ρ.re - 1) * M ^ (z.re - 1) := by
    rw [← Real.rpow_add hM]
    congr 1
    ring
  have hmm (ρ z : ℂ) :
      ‖a ρ‖ * ‖a z‖ * M ^ (ρ.re + z.re - 2) =
        (m ρ : ℝ) * (m z : ℝ) * w ρ * w z := by
    simp only [a, w, norm_mul, Complex.norm_natCast, hpow]
    ring
  simp_rw [hmm] at hm
  have hschur := weighted_zero_pair_schur Z (fun z => (m z : ℝ)) w Complex.im (4 * B * L)
    (fun _ _ => Nat.cast_nonneg _) hrow
  change (1 / M) * (∫ x in M / 2..3 * M, D x) ≤ _ at hm
  have hD : (∫ x in M / 2..3 * M, D x) ≤
      M * (40 * B * L * ∑ ρ ∈ Z, (m ρ : ℝ) * w ρ ^ 2) := by
    rw [one_div, ← div_eq_inv_mul] at hm
    have h := hm.trans (mul_le_mul_of_nonneg_left hschur (by norm_num))
    have h := (div_le_iff₀ hM).mp h
    convert h using 1
    ring
  have hDc : ContinuousOn D (Icc (M / 2) (3 * M)) := by
    apply ContinuousOn.pow _ 2
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro ρ _
    refine ContinuousOn.const_mul ?_ _
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [hx.1]))).continuousWithinAt
  have hDi : IntegrableOn D (Icc (M / 2) (3 * M)) :=
    hDc.integrableOn_Icc
  have hpt (x : ℝ) (hx : x ∈ Icc M (3 * M)) :
      ‖∑ ρ ∈ Z, (m ρ : ℂ) *
          (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ)‖ ^ 2 = x ^ 2 * D x := by
    have hx0 : 0 < x := hM.trans_le hx.1
    have he (ρ : ℂ) : (m ρ : ℂ) * (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ) =
        (x : ℂ) * (a ρ * (x : ℂ) ^ (ρ - 1)) := by
      have hpow : (x : ℂ) ^ ρ = (x : ℂ) ^ (ρ - 1) * (x : ℂ) := by
        nth_rw 1 [show ρ = (ρ - 1) + 1 by ring]
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'), Complex.cpow_one]
      rw [show x + θ * x = x * (1 + θ) by ring, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hx0.le (by linarith), hpow]
      unfold a b
      ring
    simp_rw [he, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
      mul_pow, D]
  have hI : (∫ x in Icc M (3 * M), x ^ 2 * D x) ≤
      (3 * M) ^ 2 * (∫ x in M / 2..3 * M, D x) := by
    have hb : (∫ x in Icc M (3 * M), D x) ≤ ∫ x in M / 2..3 * M, D x := by
      rw [intervalIntegral.integral_of_le (by linarith : M / 2 ≤ 3 * M),
        ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_mono_set hDi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (Icc_subset_Icc (by linarith) le_rfl))
    have hmono := setIntegral_mono_on (μ := volume)
      ((continuous_pow 2 |>.continuousOn.mul hDc).integrableOn_Icc.mono_set
        (Icc_subset_Icc (by linarith : M / 2 ≤ M) le_rfl))
      ((hDi.mono_set (Icc_subset_Icc (by linarith : M / 2 ≤ M) le_rfl)).const_mul ((3 * M) ^ 2))
      measurableSet_Icc (fun x (hx : x ∈ Icc M (3 * M)) =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2) (sq_nonneg _))
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  have hW : M ^ 2 * ∑ ρ ∈ Z, (m ρ : ℝ) * w ρ ^ 2 ≤
      10 * ∑ ρ ∈ Z, (m ρ : ℝ) * M ^ (2 * ρ.re) * (θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun ρ hρ => ?_
    have hp : M ^ 2 * (M ^ (ρ.re - 1)) ^ 2 = M ^ (2 * ρ.re) := by
      rw [← Real.rpow_natCast (M ^ (ρ.re - 1)) 2, ← Real.rpow_mul hM.le,
        ← Real.rpow_two, ← Real.rpow_add hM]
      congr 1
      push_cast
      ring
    calc
      _ =  M ^ 2 * (M ^ (ρ.re - 1)) ^ 2 * (m ρ : ℝ) * ‖b ρ‖ ^ 2 := by dsimp [w]; ring
      _ ≤ _ := by
        rw [hp]
        have hb : ‖b ρ‖ ^ 2 ≤ 10 * (θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2)) :=
          relative_zero_coefficient hθ hθ1 (hZ ρ hρ).1 (hZ ρ hρ).2.1
        have hmb := mul_le_mul_of_nonneg_left hb
          (show 0 ≤ M ^ (2 * ρ.re) * (m ρ : ℝ) by positivity)
        nlinarith only [hmb]
  rw [setIntegral_congr_fun measurableSet_Icc hpt]
  refine hI.trans ((mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans ?_)
  have hL : 0 ≤ L := by
    have hlog := Real.log_nonneg (show 1 ≤ (K : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) K])
    dsimp [L]
    linarith
  calc
    _ = 360 * M * B * L * (M ^ 2 * ∑ ρ ∈ Z, (m ρ : ℝ) * w ρ ^ 2) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hW (show 0 ≤ 360 * M * B * L by positivity) using 1
      dsimp [L]
      ring

/-- PP1993 page 48 display 22. Reflection of a strip zero and conjugation
show that a good character has no strip zero near the origin. -/
theorem good_zero_away {N Y ε A : ℝ} {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hgood : ¬ badChar N Y ε A χ)
    (hrect : 1 / Real.log Y ≤ rectWidth ε A N) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1)
    (ht : |ρ.im| ≤ Y) :
    1 / Real.log Y ≤ ‖ρ‖ := by
  by_contra! h
  let z := 1 - (starRingEnd ℂ) ρ
  have hzr : z.re = 1 - ρ.re := by simp [z]
  have hzi : z.im = ρ.im := by simp [z]
  have hzc : (starRingEnd ℂ) z = 1 - ρ := by simp [z]
  have hzne : z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hzr
    linarith
  have hzeros := LeanLab.BhowmikGrimmelt2026.character_zero_reflection508 χ hρ hre0 hre1
  have hconj := LeanLab.HelfgottMajor.ZeroCount1623.LFunction_inv_conj χ hzne
  rw [hzc, hzeros] at hconj
  have hz : χ.LFunction z = 0 := by
    apply (starRingEnd ℂ).injective
    simpa using hconj.symm
  refine hgood ⟨z, hz, ?_, ?_, ?_⟩
  · rw [hzr]
    have he : ρ.re ≤ ‖ρ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith
  · rw [hzr]; linarith
  · rwa [hzi]

/-- PP1993 page 48 before display 25. The two real endpoints differ by less
than one from their floor difference. The error in passing from the two
explicit formulas to a single relative window is therefore bounded. -/
theorem short_delta_explicit (hEF : ExplicitFormulaHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (x θ : ℝ), 2 ≤ Y → (q : ℝ) ≤ Y → 4 ≤ x → 0 ≤ θ → x + θ * x ≤ 2 * Y →
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / Real.log Y ≤ ‖ρ‖) →
      ‖shortDelta χ x θ +
        ∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
          (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ)‖ ≤ C * Real.log Y ^ 2 := by
  obtain ⟨C, hC, hE⟩ := hEF
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  refine ⟨2 * C + (l ^ 2)⁻¹, by positivity, ?_⟩
  intro Y q inst χ x θ hY hq hx hθ hmid hz
  let y := x + θ * x
  let d := deltaChi χ
  let A (u : ℝ) := ∑ n ∈ kRange 0 u, (Λ n : ℂ) * χ n
  let Z (u : ℝ) := ∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) * (u : ℂ) ^ ρ / ρ
  have hxy : x ≤ y := by dsimp [y]; nlinarith [mul_nonneg hθ (show 0 ≤ x by linarith)]
  have hy : 4 ≤ y := hx.trans hxy
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hA (u : ℝ) (hu : 0 ≤ u) :
      kRange 0 u = Finset.Ioc 0 ⌊u⌋₊ := by rw [kRange_eq_floor_Ioc (by norm_num) hu, Nat.floor_zero, zero_add]
  have hAadd : A y - A x = ∑ n ∈ kRange x (θ * x), (Λ n : ℂ) * χ n := by
    dsimp [A]
    rw [hA _ hx0, hA _ hy0, kRange_eq_floor_Ioc hx0 (by positivity)]
    have hsum := sum_Ioc_consecutive (fun n : ℕ => (Λ n : ℂ) * χ n)
      (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono hxy)
    exact sub_eq_of_eq_add (by simpa only [y, add_comm] using hsum.symm)
  have hcount : ((kRange x (θ * x)).card : ℝ) = (⌊y⌋₊ : ℝ) - ⌊x⌋₊ := by
    rw [kRange_eq_floor_Ioc hx0 (by positivity), Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hxy)]
  have hδ : ‖d‖ ≤ 1 := by dsimp [d, deltaChi]; split_ifs <;> simp
  have hfloor : |y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊)| ≤ 1 := by
    have h1 := Nat.floor_le hy0
    have h2 := Nat.floor_le hx0
    have h3 := Nat.lt_floor_add_one y
    have h4 := Nat.lt_floor_add_one x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS : shortDelta χ x θ = (A y - d * (y : ℂ)) -
      (A x - d * (x : ℂ)) + d * ((y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) : ℝ) : ℂ) := by
    unfold shortDelta
    rw [sum_sub_distrib, ← hAadd, sum_const, nsmul_eq_mul]
    have hcountC : ((kRange x (θ * x)).card : ℂ) = (⌊y⌋₊ : ℂ) - ⌊x⌋₊ := by exact_mod_cast hcount
    rw [hcountC]
    push_cast
    dsimp [d]
    ring
  have hfinite : (zeroSet χ 0 Y).Finite := by
    have hZ := LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ Y
    exact hZ.subset (fun ρ hρ => ⟨hρ.1, hρ.2.2⟩)
  have hZadd : (∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
      (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ)) = Z y - Z x := by
    dsimp [Z]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfinite, finsum_mem_eq_finite_toFinset_sum _ hfinite,
      finsum_mem_eq_finite_toFinset_sum _ hfinite, ← sum_sub_distrib]
    exact sum_congr rfl fun ρ _ => by dsimp [y]; ring
  have hE1 := hE Y q χ x hY hq hx (hxy.trans hmid) hz
  have hE2 := hE Y q χ y hY hq hy hmid hz
  have hlog : l ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hone : (1 : ℝ) ≤ (l ^ 2)⁻¹ * Real.log Y ^ 2 := by
    calc (1 : ℝ) = (l ^ 2)⁻¹ * l ^ 2 := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlog 2) (by positivity)
  rw [hS, hZadd, show (A y - d * (y : ℂ) - (A x - d * (x : ℂ)) +
      d * ((y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) : ℝ) : ℂ)) + (Z y - Z x) =
    ((A y - d * (y : ℂ) + Z y) - (A x - d * (x : ℂ) + Z x)) +
      d * ((y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) : ℝ) : ℂ) by ring]
  have hErr : ‖d * ((y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hδ hfloor (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hDiff : ‖(A y - d * (y : ℂ) + Z y) - (A x - d * (x : ℂ) + Z x)‖ ≤
      C * Real.log Y ^ 2 + C * Real.log Y ^ 2 :=
    (norm_sub_le _ _).trans (add_le_add hE2 hE1)
  exact (norm_add_le _ _).trans ((add_le_add hDiff hErr).trans (by linarith))

/-- PP1993 page 48 before display 25. The Jensen count on the right half
of the strip and reflection give a uniform unit height bound on the full
strip with multiplicities. -/
theorem full_strip_unit_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Y : ℝ) (q : ℕ) [NeZero q],
      Real.exp 1 ≤ N → Y ≤ N → (q : ℝ) ≤ N →
      ∀ (χ : DirichletCharacter ℂ q) (τ : ℝ) (S : Finset ℂ),
        (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ Y ∧ |ρ.im - τ| ≤ 1 / 2) →
        (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ C * Real.log N := by
  let Z := LeanLab.PNTPort.DirichletZF.Z
  have hZ : 0 < Z := LeanLab.PNTPort.DirichletZF.Z_pos
  let C := (|Real.log (864 * Z)| + 3) / Real.log (7 / 6)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2 * C, by positivity, ?_⟩
  intro N Y q inst hN hYN hqN χ τ S hS
  have hNp : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hNp).mpr hN
  have hN1 : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  by_cases he : S = ∅
  · rw [he, sum_empty]
    positivity
  obtain ⟨ρ, hρ⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hτ : |τ| ≤ N + 1 := by
    have h := hS ρ hρ
    have h1 : |τ - ρ.im| ≤ 1 / 2 := by rw [abs_sub_comm]; exact h.2.2.2.2
    apply abs_le.mpr
    have h2 := abs_le.mp h1
    have h3 := abs_le.mp h.2.2.2.1
    constructor <;> linarith
  have hlog :
      Real.log (24 * Z * q * (|τ| + 4) ^ 2) / Real.log (7 / 6) ≤ C * Real.log N := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hl : Real.log (24 * Z * q * (|τ| + 4) ^ 2) ≤
        Real.log (864 * Z) + 3 * Real.log N := by
      calc
        _ ≤ Real.log ((864 * Z) * N ^ 3) := by
          apply Real.log_le_log (by positivity)
          calc
            _ ≤ 24 * Z * N * (6 * N) ^ 2 := by
              gcongr
              linarith
            _ = _ := by ring
        _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    have hCl : Real.log (864 * Z) + 3 * Real.log N ≤ (|Real.log (864 * Z)| + 3) * Real.log N := by
      nlinarith [le_abs_self (Real.log (864 * Z)),
        mul_nonneg (abs_nonneg (Real.log (864 * Z))) (show 0 ≤ Real.log N - 1 by linarith)]
    exact (div_le_div_of_nonneg_right (hl.trans hCl) (by positivity)).trans_eq (by dsimp [C]; ring)
  let p : ℂ → Prop := fun z => 1 / 2 ≤ z.re
  let R := S.filter p
  let L := S.filter (fun z => ¬ p z)
  let e : ℂ ↪ ℂ := ⟨fun z => 1 - z, by intro a b hab; exact sub_right_inj.mp hab⟩
  have hR : (∑ z ∈ R, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤ C * Real.log N := by
    refine (LeanLab.Perelli1996.Decomp582a.zero_order_window_bound q χ τ R ?_).trans hlog
    intro z hz
    obtain ⟨hzS, hzre⟩ := mem_filter.mp hz
    exact ⟨(hS z hzS).1, hzre, (hS z hzS).2.2.1, (hS z hzS).2.2.2.2⟩
  have hL : (∑ z ∈ L, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤ C * Real.log N := by
    have hcount := LeanLab.Perelli1996.Decomp582a.zero_order_window_bound q χ⁻¹ (-τ) (L.map e) (by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
      obtain ⟨hwS, hwlow⟩ := mem_filter.mp hw
      obtain ⟨hzero, hre0, hre1, _, him⟩ := hS w hwS
      have hre : w.re < 1 / 2 := lt_of_not_ge hwlow
      change (χ⁻¹).LFunction (1 - w) = 0 ∧ _ ∧ _ ∧ _
      refine ⟨LeanLab.BhowmikGrimmelt2026.character_zero_reflection508 χ hzero hre0 hre1, ?_, ?_, ?_⟩
      · change 1 / 2 ≤ (1 - w).re
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      · change (1 - w).re < 1
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      · change |(1 - w).im - -τ| ≤ 1 / 2
        simp only [Complex.sub_im, Complex.one_im, zero_sub]
        convert him using 1
        rw [show -w.im - -τ = -(w.im - τ) by ring, abs_neg])
    have heq : (∑ z ∈ L.map e, (analyticOrderNatAt (χ⁻¹).LFunction z : ℝ)) =
        ∑ z ∈ L, (analyticOrderNatAt χ.LFunction z : ℝ) := by
      rw [sum_map]
      refine sum_congr rfl fun z hz => ?_
      have hzS := (mem_filter.mp hz).1
      have h := hS z hzS
      exact_mod_cast LeanLab.BhowmikGrimmelt2026.character_mult_reflection508 χ h.2.1 h.2.2.1
    rw [heq, abs_neg] at hcount
    exact hcount.trans hlog
  rw [← sum_filter_add_sum_filter_not S p]
  exact (add_le_add hR hL).trans_eq (by ring)

set_option maxHeartbeats 1400000 in
/-- PP1993 page 48 before display 25. The squared relative window follows
from the finite zero mean square and the uniform unit count.
CONDITIONAL ON the truncated explicit formula in display 22. -/
theorem pp1993_zero_window (hEF : ExplicitFormulaHyp) : StmtB13 := by
  obtain ⟨Ce, hCe, hExplicit⟩ := short_delta_explicit hEF
  obtain ⟨Cz, hCz, hCount⟩ := full_strip_unit_count
  refine ⟨36000 * Cz * (1 + 80 * Cz) + 4 * Ce ^ 2 + 1, by positivity, ?_⟩
  intro ε A hε hA
  let B := Bs ε A
  have hB : 0 < B := by dsimp [B, Bs]; positivity
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 7 / 12 by norm_num)).eventually_ge_atTop 64)
  refine ⟨max N0 (Real.exp (Real.exp (1 + 12 / (7 * B)))), ?_⟩
  intro N Y hN hlow hYN q inst χ hqQ hgood M θ hM hMY hθl hθu
  have hExp : Real.exp (Real.exp (1 + 12 / (7 * B))) ≤ N := (le_max_right _ _).trans hN
  have hNe : Real.exp 1 ≤ N := by
    refine (Real.exp_le_exp.mpr ?_).trans hExp
    exact Real.one_le_exp (by positivity)
  have hNp : 0 < N := (Real.exp_pos _).trans_le hExp
  let L := Real.log N
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNp).mpr hNe
  have hLp : 0 < L := by linarith
  have hN1 : 1 < N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hYlow : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)).trans hlow
  have hY64 : 64 ≤ Y := (hN0 N ((le_max_left _ _).trans hN)).trans hYlow
  have hY2 : 2 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hYp : 0 < Y := by linarith
  have hLYl : (7 / 12 : ℝ) * L ≤ Real.log Y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNp _) hYlow
    rwa [Real.log_rpow hNp] at h
  have hLYu : Real.log Y ≤ L := Real.log_le_log hYp hYN
  have hLYp : 0 < Real.log Y := Real.log_pos (by linarith)
  have hrect : 1 / Real.log Y ≤ rectWidth ε A N := by
    have hA' : 1 + 12 / (7 * B) ≤ Real.log L := by
      apply (Real.le_log_iff_exp_le hLp).mpr
      exact (Real.le_log_iff_exp_le hNp).mpr hExp
    calc
      _ ≤ 1 / ((7 / 12 : ℝ) * L) := one_div_le_one_div_of_le (by positivity) hLYl
      _ = (12 / 7) / L := by ring
      _ ≤ rectWidth ε A N := by
        dsimp [rectWidth, L, B] at *
        apply div_le_div_of_nonneg_right _ (by positivity)
        have ht := mul_le_mul_of_nonneg_left hA' hB.le
        have hq : Bs ε A * (12 / (7 * Bs ε A)) = 12 / 7 := by field_simp
        rw [mul_add, hq] at ht
        linarith
  have hnear (ρ : ℂ) (hρ : χ.LFunction ρ = 0) (hr0 : 0 < ρ.re) (hr1 : ρ.re < 1) :
      1 / Real.log Y ≤ ‖ρ‖ := by
    by_cases hγ : |ρ.im| ≤ Y
    · exact good_zero_away hgood hrect hρ hr0 hr1 hγ
    · have h2 : 1 / Real.log Y ≤ 2 := by
        rw [div_le_iff₀ hLYp]
        have hll := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hY2
        linarith [Real.log_two_gt_d9]
      exact h2.trans (hY2.trans ((le_of_lt (lt_of_not_ge hγ)).trans (Complex.abs_im_le_norm ρ)))
  have hεmax : ε ≤ 5 / 12 := by
    have h := (Real.rpow_le_rpow_left_iff hN1).mp (hlow.trans (hYN.trans_eq (Real.rpow_one N).symm))
    linarith
  let h := (q : ℝ) * Qs Y ε
  have hQ1 : 1 ≤ Qs Y ε := by
    have hp : 4 ≤ Split398aMinor.Hs Y ε := by
      calc
        4 = (64 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num [Real.rpow_natCast],
            ← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ Y ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hY64 (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have hs := Real.sqrt_le_sqrt hp
    rw [show Real.sqrt 4 = 2 by norm_num] at hs
    dsimp [Qs]
    linarith
  have hQY : Qs Y ε ≤ Y := by
    have hv : Split398aMinor.Hs Y ε ≤ Y ^ 2 := by
      dsimp [Split398aMinor.Hs]
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have hs := Real.sqrt_le_sqrt hv
    rw [Real.sqrt_sq hYp.le] at hs
    dsimp [Qs]
    linarith
  have hh1 : 1 ≤ h := by dsimp [h]; exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos q) hQ1
  have hh0 : 0 < h := by linarith
  have hM4 : 4 ≤ M := by linarith
  have hMp : 0 < M := by linarith
  have hθp : 0 < θ := (show 0 < h / (64 * M) by positivity).trans_le hθl
  have hθ1 : θ ≤ 1 := hθu.trans ((div_le_one hMp).mpr (by dsimp [h] at *; linarith))
  have hθM : θ * M ≤ 4 * h := (le_div_iff₀ hMp).mp hθu
  have hqY := hqQ.trans hQY
  have hZfinite : (zeroSet χ 0 Y).Finite := by
    have hf := LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ Y
    exact hf.subset (fun ρ hρ => ⟨hρ.1, hρ.2.2⟩)
  let Z := hZfinite.toFinset
  let m (ρ : ℂ) := analyticOrderNatAt χ.LFunction ρ
  let W (ρ : ℂ) := (m ρ : ℝ) * M ^ (2 * ρ.re) * (θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2))
  let R := Z.filter (fun ρ => (1 / 2 : ℝ) ≤ ρ.re)
  let D := Z.filter (fun ρ => ρ.re < 1 / 2)
  have hZ (ρ : ℂ) (hρ : ρ ∈ Z) :
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := by
    have h := (Set.Finite.mem_toFinset hZfinite).mp hρ
    exact ⟨h.1, h.2.2⟩
  have hBin (S : Finset ℂ) (hsub : S ⊆ Z) (τ : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤ Cz * L := by
    refine hCount N Y q hNe hYN (hqY.trans hYN) χ τ _ ?_
    intro ρ hρ
    obtain ⟨hmem, hdist⟩ := mem_filter.mp hρ
    have h := hZ ρ (hsub hmem)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hdist⟩
  have hLog (u : ℝ) (hu : 0 ≤ u) (huY : u ≤ 2 * Y) :
      1 + Real.log ((⌈u⌉₊ : ℝ) + 1) ≤ 5 * L := by
    have hp : (⌈u⌉₊ : ℝ) + 1 ≤ 4 * N := by linarith [Nat.ceil_lt_add_one hu]
    have hl := Real.log_le_log (by positivity : 0 < (⌈u⌉₊ : ℝ) + 1) hp
    rw [Real.log_mul (by norm_num) hNp.ne'] at hl
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))]
  have hWeight (ρ : ℂ) : θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2) ≤ θ / max 1 |ρ.im| := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_or_gt |ρ.im| 1 with hh | hh
    · rw [max_eq_left hh]
      have hθ2 : θ ^ 2 ≤ θ := by nlinarith [mul_nonneg hθp.le (show 0 ≤ 1 - θ by linarith)]
      calc
        _ ≤ θ * 1 := by simpa using hθ2
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hθp.le
    · rw [max_eq_right hh.le, ← sq_abs ρ.im]
      nlinarith only [mul_nonneg hθp.le (sq_nonneg (θ * |ρ.im| - 1 / 2)), hθp.le]
  have hDr : (∑ ρ ∈ D, (m ρ : ℝ) / max 1 |ρ.im|) ≤ 4 * (Cz * L) * (5 * L) := by
    have hDsub : D ⊆ Z := filter_subset _ _
    have h := zero_kernel_row_bound D (fun ρ => (m ρ : ℝ)) Complex.im 0 (Cz * L) ⌈Y⌉₊
      (fun _ _ => Nat.cast_nonneg _) (by positivity)
      (fun ρ hρ => by rw [sub_zero]; exact (hZ ρ (hDsub hρ)).2.2.2.trans (Nat.le_ceil _))
      (hBin D hDsub)
    simp only [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hLog Y hYp.le (by linarith)) (by positivity))
  have hDW : (∑ ρ ∈ D, W ρ) ≤ 80 * Cz * h * L ^ 2 := by
    calc
      _ ≤ ∑ ρ ∈ D, M * θ * ((m ρ : ℝ) / max 1 |ρ.im|) := by
        refine sum_le_sum fun ρ hρ => ?_
        have hβ : ρ.re < 1 / 2 := (mem_filter.mp hρ).2
        have hMβ : M ^ (2 * ρ.re) ≤ M := by
          calc
            _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = M := Real.rpow_one M
        calc
          W ρ ≤ (m ρ : ℝ) * M * (θ / max 1 |ρ.im|) := by
            dsimp [W]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hMβ (Nat.cast_nonneg _)) (hWeight ρ)
              (by positivity) (by positivity)
          _ = _ := by ring
      _ = M * θ * (∑ ρ ∈ D, (m ρ : ℝ) / max 1 |ρ.im|) := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * h) * (4 * (Cz * L) * (5 * L)) :=
        mul_le_mul (by simpa only [mul_comm M θ] using hθM) hDr (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  have hRsum : (∑ ρ ∈ R, W ρ) = zeroWeight χ M θ Y := by
    have he : (zeroSet χ (1 / 2) Y).Finite := hZfinite.subset (fun ρ hρ =>
      ⟨hρ.1, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hρ.2.1, hρ.2.2⟩)
    unfold zeroWeight
    rw [finsum_mem_eq_finite_toFinset_sum _ he]
    have hset : R = he.toFinset := by
      ext ρ
      simp only [R, Z, mem_filter, Set.Finite.mem_toFinset, zeroSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hz, _, h0, h1, ht⟩, hs⟩
        exact ⟨hz, hs, h0, h1, ht⟩
      · rintro ⟨hz, hs, h0, h1, ht⟩
        exact ⟨⟨hz, h0.le, h0, h1, ht⟩, hs⟩
    rw [hset]
  have hWsum : (∑ ρ ∈ Z, W ρ) ≤ zeroWeight χ M θ Y + 80 * Cz * h * L ^ 2 := by
    have he := sum_filter_add_sum_filter_not Z (fun ρ => (1 / 2 : ℝ) ≤ ρ.re) W
    simp only [not_le] at he
    rw [← he, ← hRsum]
    exact add_le_add (show (∑ ρ ∈ R, W ρ) ≤ ∑ ρ ∈ R, W ρ from le_rfl) hDW
  let T (x : ℝ) : ℂ := ∑ ρ ∈ Z, (m ρ : ℂ) *
        (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ)
  have hT : (∫ x in Icc M (3 * M), ‖T x‖ ^ 2) ≤
      18000 * M * Cz * L ^ 2 * (zeroWeight χ M θ Y + 80 * Cz * h * L ^ 2) := by
    have he := relative_zero_mean Z m hMp hθp hθ1 (show 0 ≤ Cz * L by positivity)
      (fun ρ hρ => ⟨(hZ ρ hρ).2.1, (hZ ρ hρ).2.2.1.le, (hZ ρ hρ).2.2.2⟩) (hBin Z (Finset.Subset.refl _))
    have hh : (∑ ρ ∈ Z, W ρ) ≥ 0 := sum_nonneg (fun _ _ => by dsimp [W]; positivity)
    calc
      _ ≤ 3600 * M * (Cz * L) * (1 + Real.log (⌈2 * Y⌉₊ + 1 : ℝ)) * (∑ ρ ∈ Z, W ρ) := he
      _ ≤ 3600 * M * (Cz * L) * (5 * L) * (zeroWeight χ M θ Y + 80 * Cz * h * L ^ 2) := by
        gcongr
        exact hLog _ (by positivity) le_rfl
      _ = _ := by ring
  have hEnd {x : ℝ} (hx : x ∈ Icc M (3 * M)) : x + θ * x ≤ 2 * Y := by
    have hθx : θ * x ≤ 3 * (θ * M) := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hθp.le]
    nlinarith [hx.2, hθM, hM, hMY]
  have hErr (x : ℝ) (hx : x ∈ Icc M (3 * M)) :
      ‖shortDelta χ x θ + T x‖ ≤ Ce * L ^ 2 := by
    have h := hExplicit Y q χ x θ hY2 hqY (hM4.trans hx.1) hθp.le (hEnd hx) hnear
    rw [finsum_mem_eq_finite_toFinset_sum _ hZfinite] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLYp.le hLYu 2) hCe.le)
  have hpt (x : ℝ) (hx : x ∈ Icc M (3 * M)) :
      ‖shortDelta χ x θ‖ ^ 2 ≤ 2 * ‖T x‖ ^ 2 + 2 * (Ce * L ^ 2) ^ 2 := by
    have hh := norm_sub_le (shortDelta χ x θ + T x) (T x)
    rw [add_sub_cancel_right] at hh
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hh.trans (add_le_add (hErr x hx) le_rfl)) 2
    nlinarith [sq_nonneg (Ce * L ^ 2 - ‖T x‖)]
  have hTc : ContinuousOn (fun x => ‖T x‖ ^ 2) (Icc M (3 * M)) := by
    apply ContinuousOn.pow _ 2
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro ρ _
    apply ContinuousOn.const_mul
    apply ContinuousOn.div_const
    apply ContinuousOn.sub
    · intro x hx
      have hx0 : 0 < x := hMp.trans_le hx.1
      have hxp : 0 < x + θ * x := by positivity
      let f : ℝ → ℂ := fun u => (u : ℂ) ^ ρ
      let g : ℝ → ℝ := fun u => u + θ * u
      have hf : ContinuousAt f (g x) :=
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hxp.ne')
      have hg : ContinuousAt g x := by dsimp [g]; fun_prop
      exact (hf.comp hg).continuousWithinAt
    · intro x hx
      exact (Complex.continuousAt_ofReal_cpow_const x ρ
        (Or.inr (hMp.trans_le hx.1).ne')).continuousWithinAt
  have hSInt : IntegrableOn (fun x => ‖shortDelta χ x θ‖ ^ 2) (Icc M (3 * M)) := by
    let A := kRange 0 (2 * Y)
    let g (x : ℝ) := ‖∑ n ∈ A, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + θ * x then
      ((Λ n : ℂ) * χ n - deltaChi χ) else 0‖ ^ 2
    have hmeas : Measurable g := by
      apply Measurable.pow_const
      apply Measurable.norm
      exact Finset.measurable_sum _ (fun n _ => Measurable.ite
        ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add (measurable_const.mul measurable_id))))
        measurable_const measurable_const)
    have hgc : IntegrableOn g (Icc M (3 * M)) := by
      apply IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable
        ((∑ n ∈ A, ‖(Λ n : ℂ) * χ n - deltaChi χ‖) ^ 2)
      exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _)
        refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
        split_ifs <;> simp)
    refine hgc.congr_fun (fun x hx => ?_) measurableSet_Icc
    have hfilter : A.filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + θ * x) =
        kRange x (θ * x) := by
      ext n
      simp only [A, mem_filter, Fourier398.window_mem, zero_add]
      refine ⟨And.right, fun hn => ⟨⟨?_, ?_⟩, hn⟩⟩
      · linarith [hx.1, hn.1]
      · exact hn.2.trans (hEnd hx)
    dsimp [g, shortDelta]
    rw [← sum_filter, hfilter]
  have hmain := setIntegral_mono_on hSInt
    ((hTc.integrableOn_Icc.const_mul 2).add (integrableOn_const (by simp [Real.volume_Icc])))
    measurableSet_Icc hpt
  change (∫ x in Icc M (3 * M), ‖shortDelta χ x θ‖ ^ 2) ≤
    ∫ x in Icc M (3 * M), 2 * ‖T x‖ ^ 2 + 2 * (Ce * L ^ 2) ^ 2 at hmain
  rw [integral_add (hTc.integrableOn_Icc.const_mul 2) (integrableOn_const (by simp [Real.volume_Icc])),
    integral_const_mul, setIntegral_const, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 3 * M - M), smul_eq_mul] at hmain
  have hZW : 0 ≤ zeroWeight χ M θ Y := by rw [← hRsum]; exact sum_nonneg (fun _ _ => by dsimp [W]; positivity)
  have hL4 : L ^ 4 ≤ L ^ 6 :=
    pow_le_pow_right₀ hL1 (by norm_num : (4 : ℕ) ≤ 6)
  have hL2 : L ^ 2 ≤ L ^ 6 :=
    pow_le_pow_right₀ hL1 (by norm_num : (2 : ℕ) ≤ 6)
  change _ ≤ (36000 * Cz * (1 + 80 * Cz) + 4 * Ce ^ 2 + 1) * M * L ^ 6 *
    (zeroWeight χ M θ Y + h + 1)
  calc
    _ ≤ 2 * (18000 * M * Cz * L ^ 2 * (zeroWeight χ M θ Y + 80 * Cz * h * L ^ 2)) +
        (3 * M - M) * (2 * (Ce * L ^ 2) ^ 2) :=
      hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num)) le_rfl)
    _ = (36000 * Cz) * M * (L ^ 2 * zeroWeight χ M θ Y + 80 * Cz * h * L ^ 4) +
        4 * Ce ^ 2 * M * L ^ 4 := by ring
    _ ≤ (36000 * Cz) * M * (L ^ 6 * zeroWeight χ M θ Y + 80 * Cz * h * L ^ 6) +
        4 * Ce ^ 2 * M * L ^ 6 := by gcongr
    _ ≤ _ := by
      have h1 : 0 ≤ M * L ^ 6 := by positivity
      have h2 : 0 ≤ 36000 * Cz * (1 + 80 * Cz) + 4 * Ce ^ 2 + 1 := by positivity
      nlinarith only [mul_nonneg (mul_nonneg h1 hZW) (show 0 ≤ 36000 * Cz * (80 * Cz) + 4 * Ce ^ 2 + 1 by positivity),
        mul_nonneg (mul_nonneg h1 hh0.le) (show 0 ≤ 36000 * Cz + 4 * Ce ^ 2 + 1 by positivity),
        mul_nonneg h1 (show 0 ≤ 36000 * Cz * (1 + 80 * Cz) + 1 by positivity)]

end LeanLab.Halupczok2012.Task804MinorZeros

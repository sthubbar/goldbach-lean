module

public import LeanLab.Vendor.GoldbachRH.Prop13LemmaMain

/-!
# Lemma 9 (evaluation of `R(γ)`)

`lemmaR_of`: Lemma 9 from the Weil explicit formula for its test function. The bound for `G`
is proved from Chandee's inequality (`gBound_of`) and the pole terms are bounded
unconditionally (`poleBound`).

## Provenance

Vendored from `lean/GoldbachRH/Prop13LemmaR.lean` of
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

section
open MeasureTheory Set

/-! ## Lemma 9 from the explicit formula for the other test function -/

/-- `Ω(r) = Re ψ(1/4 + ir/2) - log π`, with `ψ = Γ'/Γ` the digamma function. -/
noncomputable def Omega (r : ℝ) : ℝ :=
  (Complex.digamma ((1 / 4 : ℂ) + (r / 2 : ℝ) * Complex.I)).re - log π

/-- The archimedean term `G(γ) = (2π)⁻¹ ∫ Ŵ(γ - r) Ω(r) dr` of Lemma 9. -/
noncomputable def Garch (V γ : ℝ) : ℝ := (2 * π)⁻¹ * ∫ r, What V (γ - r) * Omega r

/-- The two pole terms `Ŵ(γ - i/2) + Ŵ(γ + i/2) = 2 ∫ W(v) cosh(v/2) cos(γ v) dv`. -/
noncomputable def Ppole (V γ : ℝ) : ℝ := 2 * ∫ v, W V v * cosh (v / 2) * cos (γ * v)

/-- **The Weil explicit formula for the test function of Lemma 9**, i.e. for
`h(r) = Ŵ(γ - r)`, `g(u) = e^{-iγu} W(u)`, under RH:
`R(γ) = G(γ) + Ŵ(γ - i/2) + Ŵ(γ + i/2) - 2 Σ_n Λ(n) n^{-1/2} W(log n) cos(γ log n)`.
The right-hand side is nonnegative because `R(γ)` is a sum of values of `Ŵ ≥ 0`. -/
def WeilR : Prop :=
  RiemannHypothesis → ∀ V : ℝ, 0 < V → ∀ ρ : ℂ, IsNontrivialZero ρ →
    0 ≤ Garch V ρ.im + Ppole V ρ.im
        - 2 * ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, pc V n * cos (ρ.im * log n) ∧
    Rsum V ρ.im = ENNReal.ofReal (Garch V ρ.im + Ppole V ρ.im
        - 2 * ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, pc V n * cos (ρ.im * log n))

/-- The bound for `G` in Lemma 9. Proved below as `gBound_of` from Chandee's inequality. -/
def GBound : Prop :=
  ∀ V γ : ℝ, 0 < V → 14 < |γ| →
    Garch V γ ≤ log (|γ| / (2 * π)) + (1 / 4 + (π / V) ^ 2) / (2 * γ ^ 2)

/-- **Chandee's inequality** (V. Chandee, *Explicit upper bounds for L-functions on the
critical line*, Lemma 2.3): `Re ψ(z) ≤ log |z|` for `Re z ≥ 1/4`, `ψ = Γ'/Γ`. -/
def Chandee : Prop :=
  ∀ z : ℂ, 1 / 4 ≤ z.re → (Complex.digamma z).re ≤ Real.log ‖z‖

lemma Omega_le (hCh : Chandee) (r : ℝ) : Omega r ≤ log (r ^ 2 + 1 / 4) / 2 - log (2 * π) := by
  unfold Omega
  set z : ℂ := (1 / 4 : ℂ) + (r / 2 : ℝ) * Complex.I with hz
  have hre : z.re = 1 / 4 := by simp [hz]
  have him : z.im = r / 2 := by simp [hz]
  have h := hCh z (by rw [hre])
  have hpos : (0 : ℝ) < r ^ 2 + 1 / 4 := by positivity
  have hn : ‖z‖ = √((r ^ 2 + 1 / 4) / 4) := by
    rw [← sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply, hre, him]
    congr 1; ring
  rw [hn, log_sqrt (by positivity), log_div hpos.ne' (by norm_num)] at h
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  rw [log_mul two_ne_zero pi_pos.ne']
  linarith

lemma What_neg (V ξ : ℝ) : What V (-ξ) = What V ξ := by
  unfold What; simp only [neg_mul, cos_neg]

lemma integrable_What {V : ℝ} (hV : 0 < V) : Integrable (What V) := by
  have := (integrable_scaled hV continuous_Iint abs_Iint_le).const_mul (2 * V)
  refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only; rw [What_eq hV]

lemma integrable_sq_What {V : ℝ} (hV : 0 < V) : Integrable fun ξ => ξ ^ 2 * What V ξ := by
  have := (integrable_scaled hV continuous_Jint abs_Jint_le).const_mul (2 / V)
  refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only; rw [What_eq hV, Jint_eq]; field_simp

lemma continuous_What {V : ℝ} (hV : 0 < V) : Continuous (What V) := by
  have : What V = fun ξ => 2 * V * Iint (V * ξ) := funext (What_eq hV)
  rw [this]
  exact continuous_const.mul (continuous_Iint.comp (continuous_const.mul continuous_id))

lemma integrable_id_What {V : ℝ} (hV : 0 < V) : Integrable fun ξ => ξ * What V ξ := by
  refine Integrable.mono' ((integrable_What hV).add (integrable_sq_What hV))
    (continuous_id.mul (continuous_What hV)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hW := What_nonneg hV ξ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW]
  simp only [Pi.add_apply]
  have : |ξ| ≤ 1 + ξ ^ 2 := by
    rcases abs_cases ξ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (ξ - 1), sq_nonneg (ξ + 1)]
  nlinarith

lemma integral_id_What (V : ℝ) : ∫ ξ, ξ * What V ξ = 0 := by
  have h := integral_neg_eq_self (fun ξ => ξ * What V ξ) volume
  simp only [What_neg, neg_mul] at h
  rw [integral_neg] at h
  linarith

set_option maxHeartbeats 1600000 in
/-- **The bound for `G` from Chandee's inequality.** The concavity of the logarithm enters
through its tangent line at the second moment `γ² + σ² + 1/4`. -/
theorem gBound_of (hCh : Chandee) : GBound := by
  intro V γ hV hγ
  have hγ0 : 0 < |γ| := by linarith
  have hγ2 : 0 < γ ^ 2 := by rw [← sq_abs]; positivity
  set σ2 : ℝ := (π / V) ^ 2 with hσ2
  have hσ20 : 0 ≤ σ2 := sq_nonneg _
  set x0 : ℝ := γ ^ 2 + σ2 + 1 / 4 with hx0
  have hx00 : 0 < x0 := by positivity
  -- the final comparison
  have hfin : log x0 / 2 - log (2 * π) ≤ log (|γ| / (2 * π)) + (1 / 4 + σ2) / (2 * γ ^ 2) := by
    have e : x0 = γ ^ 2 * (1 + (1 / 4 + σ2) / γ ^ 2) := by
      rw [hx0, mul_add, mul_one, mul_div_cancel₀ _ hγ2.ne']; ring
    have hu : 0 ≤ (1 / 4 + σ2) / γ ^ 2 := by positivity
    have h1 : log (1 + (1 / 4 + σ2) / γ ^ 2) ≤ (1 / 4 + σ2) / γ ^ 2 := by
      have := log_le_sub_one_of_pos (show 0 < 1 + (1 / 4 + σ2) / γ ^ 2 by positivity)
      linarith
    have h2 : log (γ ^ 2) = 2 * log |γ| := by
      rw [← sq_abs, log_pow]; push_cast; ring
    rw [e, log_mul hγ2.ne' (by positivity), h2, log_div hγ0.ne' (by positivity)]
    have e2 : (1 / 4 + σ2) / (2 * γ ^ 2) = (1 / 4 + σ2) / γ ^ 2 / 2 := by field_simp
    rw [e2]; linarith
  by_cases hint : Integrable fun r => What V (γ - r) * Omega r
  · -- the linear majorant of Ω
    set B : ℝ := 1 / (2 * x0) with hB
    set c0 : ℝ := log x0 / 2 + (1 / 4 - x0) / (2 * x0) - log (2 * π) with hc0
    have hlin : ∀ r : ℝ, Omega r ≤ c0 + B * r ^ 2 := by
      intro r
      have h1 := Omega_le hCh r
      have hpos : (0 : ℝ) < r ^ 2 + 1 / 4 := by positivity
      have h2 := log_le_sub_one_of_pos (div_pos hpos hx00)
      rw [log_div hpos.ne' hx00.ne'] at h2
      have e : c0 + B * r ^ 2 = (log x0 + ((r ^ 2 + 1 / 4) / x0 - 1)) / 2 - log (2 * π) := by
        rw [hc0, hB]; field_simp; ring
      rw [e]; linarith
    set F : ℝ → ℝ := fun ξ => (c0 + B * γ ^ 2) * What V ξ + (-(2 * B * γ)) * (ξ * What V ξ)
      + B * (ξ ^ 2 * What V ξ) with hF
    have hFi : Integrable F :=
      (((integrable_What hV).const_mul _).add ((integrable_id_What hV).const_mul _)).add
        ((integrable_sq_What hV).const_mul _)
    have hi1 : Integrable fun ξ => (c0 + B * γ ^ 2) * What V ξ := (integrable_What hV).const_mul _
    have hi2 : Integrable fun ξ => -(2 * B * γ) * (ξ * What V ξ) :=
      (integrable_id_What hV).const_mul _
    have hi3 : Integrable fun ξ => B * (ξ ^ 2 * What V ξ) := (integrable_sq_What hV).const_mul _
    have s1 : ∫ ξ, ((c0 + B * γ ^ 2) * What V ξ + -(2 * B * γ) * (ξ * What V ξ))
          + B * (ξ ^ 2 * What V ξ)
        = (∫ ξ, (c0 + B * γ ^ 2) * What V ξ + -(2 * B * γ) * (ξ * What V ξ))
          + ∫ ξ, B * (ξ ^ 2 * What V ξ) := integral_add (hi1.add hi2) hi3
    have s2 : ∫ ξ, (c0 + B * γ ^ 2) * What V ξ + -(2 * B * γ) * (ξ * What V ξ)
        = (∫ ξ, (c0 + B * γ ^ 2) * What V ξ) + ∫ ξ, -(2 * B * γ) * (ξ * What V ξ) :=
      integral_add hi1 hi2
    have hFval : ∫ ξ, F ξ = 2 * π * (log x0 / 2 - log (2 * π)) := by
      simp only [hF]
      rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, integral_What hV,
        integral_id_What, integral_sq_What hV, ← hσ2, hc0, hB]
      field_simp
      ring
    have hFeq : ∀ r : ℝ, F (γ - r) = What V (γ - r) * (c0 + B * r ^ 2) := by
      intro r; simp only [hF]; ring
    have hmaj : Integrable fun r => What V (γ - r) * (c0 + B * r ^ 2) := by
      have := hFi.comp_sub_left γ
      exact this.congr (Filter.Eventually.of_forall hFeq)
    have hmajval : ∫ r, What V (γ - r) * (c0 + B * r ^ 2) = 2 * π * (log x0 / 2 - log (2 * π)) := by
      rw [← hFval, ← integral_sub_left_eq_self F volume γ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun r => (hFeq r).symm)
    have hmono : ∫ r, What V (γ - r) * Omega r ≤ ∫ r, What V (γ - r) * (c0 + B * r ^ 2) :=
      integral_mono hint hmaj fun r =>
        mul_le_mul_of_nonneg_left (hlin r) (What_nonneg hV _)
    unfold Garch
    rw [hmajval] at hmono
    have hpi : (0 : ℝ) < 2 * π := by positivity
    calc (2 * π)⁻¹ * ∫ r, What V (γ - r) * Omega r
        ≤ (2 * π)⁻¹ * (2 * π * (log x0 / 2 - log (2 * π))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = log x0 / 2 - log (2 * π) := by field_simp
      _ ≤ _ := hfin
  · unfold Garch
    rw [integral_undef hint, mul_zero]
    have h1 : 0 ≤ log (|γ| / (2 * π)) := by
      apply log_nonneg
      rw [le_div_iff₀ (by positivity)]; linarith [pi_lt_d2]
    have h2 : 0 ≤ (1 / 4 + σ2) / (2 * γ ^ 2) := by positivity
    linarith

/-- The bound for the pole terms in Lemma 9. Proved below as `poleBound`. -/
def PoleBound : Prop :=
  ∀ V γ : ℝ, 0 < V → γ ≠ 0 →
    |Ppole V γ| ≤ 4 * ((π / V) ^ 2 + π / V + 1 / 4) * exp (V / 2) / γ ^ 2

/-- The kernel on `[0, V]` and its first two derivatives. -/
noncomputable def wp (V v : ℝ) : ℝ := kerProfile (v / V)
noncomputable def wp1 (V v : ℝ) : ℝ := -(π / V) * ((1 - v / V) * sin (π * (v / V)))
noncomputable def wp2 (V v : ℝ) : ℝ :=
  (π / V) ^ 2 * (sin (π * (v / V)) / π - (1 - v / V) * cos (π * (v / V)))
/-- `F(v) = W(v) cosh(v/2)` on `[0, V]` and its first two derivatives. -/
noncomputable def Fp (V v : ℝ) : ℝ := wp V v * cosh (v / 2)
noncomputable def Fp1 (V v : ℝ) : ℝ := wp1 V v * cosh (v / 2) + wp V v * (sinh (v / 2) / 2)
noncomputable def Fp2 (V v : ℝ) : ℝ :=
  wp2 V v * cosh (v / 2) + wp1 V v * sinh (v / 2) + wp V v * cosh (v / 2) / 4

lemma continuous_of_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => (h x).continuousAt

section
variable {V : ℝ} (hV : 0 < V)
include hV

lemma hasDerivAt_wp (v : ℝ) : HasDerivAt (wp V) (wp1 V v) v := by
  have ht : HasDerivAt (fun v : ℝ => v / V) (1 / V) v := by
    simpa using (hasDerivAt_id v).div_const V
  have h := (hasDerivAt_kerProfile (v / V)).comp v ht
  refine h.congr_deriv ?_
  unfold wp1; field_simp

lemma hasDerivAt_wp1 (v : ℝ) : HasDerivAt (wp1 V) (wp2 V v) v := by
  have ht : HasDerivAt (fun v : ℝ => v / V) (1 / V) v := by
    simpa using (hasDerivAt_id v).div_const V
  have hl : HasDerivAt (fun v : ℝ => 1 - v / V) (-(1 / V)) v := ht.const_sub 1
  have hm : HasDerivAt (fun v : ℝ => π * (v / V)) (π * (1 / V)) v := ht.const_mul π
  have hs : HasDerivAt (fun v : ℝ => sin (π * (v / V))) (cos (π * (v / V)) * (π * (1 / V))) v :=
    (Real.hasDerivAt_sin _).comp v hm
  have h := (hl.mul hs).const_mul (-(π / V))
  refine h.congr_deriv ?_
  unfold wp2; field_simp; ring

lemma hasDerivAt_cosh_half (v : ℝ) : HasDerivAt (fun v : ℝ => cosh (v / 2)) (sinh (v / 2) / 2) v := by
  have ht : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) v := by
    simpa using (hasDerivAt_id v).div_const 2
  exact ((Real.hasDerivAt_cosh _).comp v ht).congr_deriv (by ring)

lemma hasDerivAt_sinh_half (v : ℝ) : HasDerivAt (fun v : ℝ => sinh (v / 2)) (cosh (v / 2) / 2) v := by
  have ht : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) v := by
    simpa using (hasDerivAt_id v).div_const 2
  exact ((Real.hasDerivAt_sinh _).comp v ht).congr_deriv (by ring)

lemma hasDerivAt_Fp (v : ℝ) : HasDerivAt (Fp V) (Fp1 V v) v :=
  ((hasDerivAt_wp hV v).mul (hasDerivAt_cosh_half hV v)).congr_deriv (by unfold Fp1; ring)

lemma hasDerivAt_Fp1 (v : ℝ) : HasDerivAt (Fp1 V) (Fp2 V v) v := by
  have h1 := (hasDerivAt_wp1 hV v).mul (hasDerivAt_cosh_half hV v)
  have h2 := (hasDerivAt_wp hV v).mul ((hasDerivAt_sinh_half hV v).div_const 2)
  exact (h1.add h2).congr_deriv (by unfold Fp2; ring)

lemma continuous_wp2 : Continuous (wp2 V) := by
  have ht : Continuous fun v : ℝ => v / V := continuous_id.div_const V
  have hs : Continuous fun v : ℝ => sin (π * (v / V)) :=
    continuous_sin.comp (continuous_const.mul ht)
  have hc : Continuous fun v : ℝ => cos (π * (v / V)) :=
    continuous_cos.comp (continuous_const.mul ht)
  exact continuous_const.mul ((hs.div_const π).sub ((continuous_const.sub ht).mul hc))

lemma continuous_Fp2 : Continuous (Fp2 V) := by
  have hc : Continuous fun v : ℝ => cosh (v / 2) := continuous_of_hasDerivAt (hasDerivAt_cosh_half hV)
  have hs : Continuous fun v : ℝ => sinh (v / 2) := continuous_of_hasDerivAt (hasDerivAt_sinh_half hV)
  have h0 : Continuous (wp V) := continuous_of_hasDerivAt (hasDerivAt_wp hV)
  have h1 : Continuous (wp1 V) := continuous_of_hasDerivAt (hasDerivAt_wp1 hV)
  exact (((continuous_wp2 hV).mul hc).add (h1.mul hs)).add ((h0.mul hc).div_const 4)

/-- `|F''| ≤ (σ² + σ + 1/4) cosh(v/2)` on `[0, V]`. -/
lemma abs_Fp2_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ V) :
    |Fp2 V v| ≤ ((π / V) ^ 2 + π / V + 1 / 4) * cosh (v / 2) := by
  set t : ℝ := v / V with ht
  have ht0 : 0 ≤ t := div_nonneg h0 hV.le
  have ht1 : t ≤ 1 := (div_le_one hV).2 h1
  have hσ : 0 < π / V := by positivity
  have hsin0 : 0 ≤ sin (π * t) := sin_pi_mul_nonneg ht0 ht1
  have hsin1 : sin (π * t) ≤ π * t := sin_le (by positivity)
  have hsin2 : sin (π * t) ≤ 1 := sin_le_one _
  have hcos := abs_cos_le_one (π * t)
  have hw0 : 0 ≤ wp V v := kerProfile_nonneg ht0 ht1
  have hw1 : wp V v ≤ 1 := by
    have := kerProfile_antitoneOn ⟨le_refl 0, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
    have e : kerProfile 0 = 1 := by simp [kerProfile]
    unfold wp; linarith
  have hw1' : |wp1 V v| ≤ π / V := by
    unfold wp1
    rw [abs_mul, abs_neg, abs_of_pos hσ, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t),
      abs_of_nonneg hsin0]
    have : (1 - t) * sin (π * t) ≤ 1 := by nlinarith
    nlinarith
  have hw2' : |wp2 V v| ≤ (π / V) ^ 2 := by
    unfold wp2
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hA : 0 ≤ sin (π * t) / π := div_nonneg hsin0 pi_pos.le
    have hB : sin (π * t) / π ≤ t := by rw [div_le_iff₀ pi_pos]; linarith
    have hC : |(1 - t) * cos (π * t)| ≤ 1 - t := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
      nlinarith [abs_nonneg (cos (π * t))]
    have hD : |sin (π * t) / π - (1 - t) * cos (π * t)| ≤ 1 := by
      have := abs_le.1 hC
      rw [abs_le]; constructor <;> linarith
    nlinarith [sq_nonneg (π / V)]
  have hch : 0 < cosh (v / 2) := cosh_pos _
  have hsh : |sinh (v / 2)| ≤ cosh (v / 2) := by
    rw [abs_le]; constructor
    · linarith [Real.cosh_add_sinh (v / 2), exp_pos (v / 2)]
    · linarith [Real.cosh_sub_sinh (v / 2), exp_pos (-(v / 2))]
  unfold Fp2
  have e1 : |wp2 V v * cosh (v / 2)| ≤ (π / V) ^ 2 * cosh (v / 2) := by
    rw [abs_mul, abs_of_pos hch]; exact mul_le_mul_of_nonneg_right hw2' hch.le
  have e2 : |wp1 V v * sinh (v / 2)| ≤ π / V * cosh (v / 2) := by
    rw [abs_mul]; exact mul_le_mul hw1' hsh (abs_nonneg _) hσ.le
  have e3 : |wp V v * cosh (v / 2) / 4| ≤ 1 / 4 * cosh (v / 2) := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  calc |wp2 V v * cosh (v / 2) + wp1 V v * sinh (v / 2) + wp V v * cosh (v / 2) / 4|
      ≤ |wp2 V v * cosh (v / 2)| + |wp1 V v * sinh (v / 2)| + |wp V v * cosh (v / 2) / 4| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- Two integrations by parts on `[0, V]`. -/
lemma integral_Fp_cos {γ : ℝ} (hγ : γ ≠ 0) :
    ∫ v in (0 : ℝ)..V, Fp V v * cos (γ * v)
      = -(1 / γ ^ 2) * ∫ v in (0 : ℝ)..V, Fp2 V v * cos (γ * v) := by
  have hcF1 : Continuous (Fp1 V) := continuous_of_hasDerivAt (hasDerivAt_Fp1 hV)
  have hcF2 := continuous_Fp2 hV
  have hS : ∀ x : ℝ, HasDerivAt (fun x : ℝ => sin (γ * x) / γ) (cos (γ * x)) x := by
    intro x
    have hm : HasDerivAt (fun x : ℝ => γ * x) γ x := by
      simpa using (hasDerivAt_id x).const_mul γ
    exact (((Real.hasDerivAt_sin _).comp x hm).div_const γ).congr_deriv (by field_simp)
  have hC : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -cos (γ * x) / γ) (sin (γ * x)) x := by
    intro x
    have hm : HasDerivAt (fun x : ℝ => γ * x) γ x := by
      simpa using (hasDerivAt_id x).const_mul γ
    exact ((((Real.hasDerivAt_cos _).comp x hm).neg).div_const γ).congr_deriv (by field_simp)
  have hccos : Continuous fun x : ℝ => cos (γ * x) :=
    continuous_cos.comp (continuous_const.mul continuous_id)
  have hcsin : Continuous fun x : ℝ => sin (γ * x) :=
    continuous_sin.comp (continuous_const.mul continuous_id)
  have hFV : Fp V V = 0 := by unfold Fp wp; rw [div_self hV.ne', kerProfile_one, zero_mul]
  have hF10 : Fp1 V 0 = 0 := by unfold Fp1 wp1; simp
  have hF1V : Fp1 V V = 0 := by
    unfold Fp1 wp1 wp; rw [div_self hV.ne', kerProfile_one]; simp
  have i1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := V)
    (u := Fp V) (u' := Fp1 V) (v := fun x => sin (γ * x) / γ) (v' := fun x => cos (γ * x))
    (fun x _ => hasDerivAt_Fp hV x) (fun x _ => hS x) (hcF1.intervalIntegrable _ _)
    (hccos.intervalIntegrable _ _)
  have i2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := V)
    (u := Fp1 V) (u' := Fp2 V) (v := fun x => -cos (γ * x) / γ) (v' := fun x => sin (γ * x))
    (fun x _ => hasDerivAt_Fp1 hV x) (fun x _ => hC x) (hcF2.intervalIntegrable _ _)
    (hcsin.intervalIntegrable _ _)
  simp only [hFV, hF10, hF1V, mul_zero, zero_mul, sub_zero, zero_div, sin_zero, zero_sub] at i1 i2
  have e1 : ∫ x in (0 : ℝ)..V, Fp1 V x * (sin (γ * x) / γ)
      = (1 / γ) * ∫ x in (0 : ℝ)..V, Fp1 V x * sin (γ * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by field_simp
  have e2 : ∫ x in (0 : ℝ)..V, Fp2 V x * (-cos (γ * x) / γ)
      = -(1 / γ) * ∫ x in (0 : ℝ)..V, Fp2 V x * cos (γ * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by field_simp
  rw [i1, e1, i2, e2]
  field_simp

/-- `|∫_0^V F(v) cos(γ v) dv| ≤ (σ² + σ + 1/4) e^{V/2} / γ²`. -/
lemma abs_integral_Fp_cos {γ : ℝ} (hγ : γ ≠ 0) :
    |∫ v in (0 : ℝ)..V, Fp V v * cos (γ * v)|
      ≤ ((π / V) ^ 2 + π / V + 1 / 4) * exp (V / 2) / γ ^ 2 := by
  set K : ℝ := (π / V) ^ 2 + π / V + 1 / 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hcc : Continuous fun v : ℝ => K * cosh (v / 2) :=
    continuous_const.mul (continuous_of_hasDerivAt (hasDerivAt_cosh_half hV))
  have h1 : ‖∫ v in (0 : ℝ)..V, Fp2 V v * cos (γ * v)‖ ≤ ∫ v in (0 : ℝ)..V, K * cosh (v / 2) :=
    intervalIntegral.norm_integral_le_of_norm_le hV.le
      (Filter.Eventually.of_forall fun v hv => by
        rw [Real.norm_eq_abs, abs_mul]
        have := abs_Fp2_le hV hv.1.le hv.2
        have hc := abs_cos_le_one (γ * v)
        nlinarith [abs_nonneg (Fp2 V v), abs_nonneg (cos (γ * v)), cosh_pos (v / 2)])
      (hcc.intervalIntegrable _ _)
  have h2 : ∫ v in (0 : ℝ)..V, K * cosh (v / 2) ≤ K * exp (V / 2) := by
    have := integral_le_of_antideriv hV.le (φ := fun v => K * cosh (v / 2))
      (G := fun v => K * (2 * sinh (v / 2))) (G' := fun v => K * cosh (v / 2))
      (fun x _ => (((hasDerivAt_sinh_half hV x).const_mul 2).const_mul K).congr_deriv (by ring))
      hcc.continuousOn (fun _ _ => le_rfl)
    simp only [zero_div, sinh_zero, mul_zero, sub_zero] at this
    refine this.trans ?_
    rw [Real.sinh_eq]
    have := exp_pos (-(V / 2))
    nlinarith
  rw [integral_Fp_cos hV hγ, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / γ ^ 2)]
  rw [Real.norm_eq_abs] at h1
  have h3 := h1.trans h2
  have hγ2 : 0 < γ ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right hγ2]
  exact h3
end

/-- **The pole terms of Lemma 9.** -/
theorem poleBound : PoleBound := by
  intro V γ hV hγ
  set f : ℝ → ℝ := fun v => W V v * cosh (v / 2) * cos (γ * v) with hf
  have hfc : Continuous f :=
    ((continuous_W hV).mul (continuous_of_hasDerivAt (hasDerivAt_cosh_half hV))).mul
      (continuous_cos.comp (continuous_const.mul continuous_id))
  have hfeven : ∀ v, f (-v) = f v := by
    intro v
    simp only [hf, W, abs_neg, neg_div, cosh_neg, mul_neg, cos_neg]
  have hf0 : ∀ v, v ∉ Icc (-V) V → f v = 0 := by
    intro v hv
    have : W V v = 0 := by rw [W_eq_rad]; exact rad_eq_zero hv
    simp only [hf, this, zero_mul]
  have h1 : ∫ v, f v = ∫ v in (-V)..V, f v := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  have h2 : ∫ v in (-V)..V, f v = 2 * ∫ v in (0 : ℝ)..V, f v := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := V) f
    simp only [hfeven, neg_zero] at this
    rw [← this]; ring
  have h3 : ∫ v in (0 : ℝ)..V, f v = ∫ v in (0 : ℝ)..V, Fp V v * cos (γ * v) :=
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le hV.le] at hv
      simp only [hf, Fp, wp, W_of_mem hV hv.1 hv.2]
  unfold Ppole
  rw [h1, h2, h3, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := abs_integral_Fp_cos hV hγ
  have e : 4 * ((π / V) ^ 2 + π / V + 1 / 4) * exp (V / 2) / γ ^ 2
      = 2 * (2 * (((π / V) ^ 2 + π / V + 1 / 4) * exp (V / 2) / γ ^ 2)) := by ring
  rw [e]
  linarith

/-- **Lemma 9 from the explicit formula and the two estimates.** -/
theorem lemmaR_of (hW : WeilR) (hG : GBound) (hP : PoleBound) (hLow : NoLowZeros) :
    LemmaR := by
  intro hRH V hV ρ hρ
  obtain ⟨hx0, hRs⟩ := hW hRH V hV ρ hρ
  have hγ : ρ.im ≠ 0 := by
    intro h; have := hLow ρ hρ; rw [h, abs_zero] at this; linarith
  have h1 := hG V ρ.im hV (hLow ρ hρ)
  have h2 := (abs_le.1 (hP V ρ.im hV hγ)).2
  have hle : Garch V ρ.im + Ppole V ρ.im
        - 2 * ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, pc V n * cos (ρ.im * log n) ≤ Rbound V ρ.im := by
    unfold Rbound poleC
    have e : ((1 / 4 + (π / V) ^ 2) / 2 + 4 * ((π / V) ^ 2 + π / V + 1 / 4) * exp (V / 2))
          / ρ.im ^ 2
        = (1 / 4 + (π / V) ^ 2) / (2 * ρ.im ^ 2)
          + 4 * ((π / V) ^ 2 + π / V + 1 / 4) * exp (V / 2) / ρ.im ^ 2 := by
      field_simp
    rw [e]; linarith
  exact ⟨hx0.trans hle, hRs.trans_le (ENNReal.ofReal_le_ofReal hle)⟩

end

end GoldbachRH.Prop13

module

public import LeanLab.Vendor.GoldbachRH.Prop13Bookkeeping

/-!
# The `𝒯` row of Proposition 13: zero sums, the inputs as propositions, and `|c(t)|²`

Definitions of the real sums over zeros, the statements of Lemmas 9–11 and (L4) as propositions,
and the closed form of `|c(t)|²` with its derivative.

## Provenance

Vendored from `lean/GoldbachRH/Prop13ZeroSums.lean` of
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

/-! ## The zero sums -/

/-- The nontrivial zeros of ζ. -/
abbrev Zero := {ρ : ℂ // IsNontrivialZero ρ}

/-- `|c(γ)|²` at the ordinate of `ρ`. -/
noncomputable def c2 (δ : ℝ) (ρ : ℂ) : ℝ := Complex.normSq (cco δ ρ.im)

/-- Absolute summability over the zeros, with multiplicity. -/
def ZSummable (f : ℂ → ℝ) : Prop := Summable fun ρ : Zero => (zeroMult (ρ : ℂ) : ℝ) * f ρ

/-- A real sum over the zeros, with multiplicity. -/
noncomputable def rsum (f : ℂ → ℝ) : ℝ := ∑' ρ : Zero, (zeroMult (ρ : ℂ) : ℝ) * f ρ

/-- The prime coefficient `Λ(n) W(log n) / √n` of Lemma 9. -/
noncomputable def pc (V : ℝ) (n : ℕ) : ℝ := Λ n / √(n : ℝ) * W V (log n)

/-- The coefficient of `γ⁻²` in Lemma 9 (Jensen term plus the two pole terms), `σ = π/V`. -/
noncomputable def poleC (V : ℝ) : ℝ :=
  (1 / 4 + (π / V) ^ 2) / 2 + 4 * ((π / V) ^ 2 + π / V + 1 / 4) * exp (V / 2)

/-- The upper bound for `R(γ)` given by Lemma 9. -/
noncomputable def Rbound (V γ : ℝ) : ℝ :=
  log (|γ| / (2 * π)) + poleC V / γ ^ 2
    - 2 * ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, pc V n * cos (γ * log n)

/-- The right-hand side of Lemma 11. -/
noncomputable def mainBound (δ : ℝ) : ℝ :=
  log (1 + δ) * √(1 + δ) *
      (log (1 / (π * log (1 + δ))) ^ 2 + 2 * a1 * log (1 / (π * log (1 + δ)))
        + (a1 ^ 2 + 1 + π ^ 2 / 12))
    + δ ^ 2 * (8 / 3 * log (1 / log (1 + δ)) ^ 3 + 33 * log (1 / log (1 + δ)) ^ 2
        + 136 * log (1 / log (1 + δ)) + 250)
    + 0.081 * δ ^ 2

/-! ### The inputs, as propositions -/

/-- **Lemma 9** (`lem:R`): `R(γ) ≤ log(|γ|/2π) + (¼+σ²)/(2γ²) + 4(σ²+σ+¼)e^{V/2}/γ²
- 2 Σ_n Λ(n) n^{-1/2} W(log n) cos(γ log n)`, and the right side is nonnegative
(it is at least `R(γ) ≥ 0`). From the Weil explicit formula, Chandee's bound and Jensen. -/
def LemmaR : Prop :=
  RiemannHypothesis → ∀ V : ℝ, 0 < V → ∀ ρ : ℂ, IsNontrivialZero ρ →
    0 ≤ Rbound V ρ.im ∧ Rsum V ρ.im ≤ ENNReal.ofReal (Rbound V ρ.im)

/-- **Lemma 10** (`lem:En`): `Σ_γ |c(γ)|² cos(γ log n) = -δ Λ(n)/√n + E_n` with
`|E_n| ≤ δ²(√n + 2.4/√n)`, for `2 ≤ n ≤ e^V`. From the Weil explicit formula. -/
def LemmaEn : Prop :=
  RiemannHypothesis → ∀ δ V : ℝ, 0 < δ → δ ≤ 1 / 100 → δ * exp V < 1 →
    ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ exp V →
      ZSummable (fun ρ => c2 δ ρ * cos (ρ.im * log n)) ∧
      |rsum (fun ρ => c2 δ ρ * cos (ρ.im * log n)) + δ * Λ n / √(n : ℝ)|
        ≤ δ ^ 2 * (√(n : ℝ) + 2.4 / √(n : ℝ))

/-- **Lemma 11** (`lem:main`): the main zero sum. From Trudgian's bound for `N(T)`. -/
def LemmaMain : Prop :=
  RiemannHypothesis → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 100 →
    ZSummable (fun ρ => c2 δ ρ * log (|ρ.im| / (2 * π))) ∧
    rsum (fun ρ => c2 δ ρ * log (|ρ.im| / (2 * π))) ≤ mainBound δ

/-- **(L4)**: `Σ_γ γ⁻² ≤ 0.12`. -/
def L4 : Prop :=
  ZSummable (fun ρ => 1 / ρ.im ^ 2) ∧ rsum (fun ρ => 1 / ρ.im ^ 2) ≤ 0.12

section
open MeasureTheory Set

/-! ## The function `f(t) = |c(t)|² log(t/2π)` in closed form -/

/-- `ℓ = log(1+δ)`. -/
noncomputable def ell (δ : ℝ) : ℝ := log (1 + δ)
/-- `b = e^{ℓ/2} = √(1+δ)`. -/
noncomputable def bb (δ : ℝ) : ℝ := exp (ell δ / 2)
/-- `|(1+δ)^{1/2+it} - 1|² = (b-1)² + 2b(1 - cos tℓ)`. -/
noncomputable def num (δ t : ℝ) : ℝ := (bb δ - 1) ^ 2 + 2 * bb δ * (1 - cos (t * ell δ))
/-- `|c(t)|²`. -/
noncomputable def cR (δ t : ℝ) : ℝ := num δ t / (1 / 4 + t ^ 2)
/-- The derivative of `|c(t)|²`. -/
noncomputable def cR' (δ t : ℝ) : ℝ :=
  (2 * bb δ * ell δ * sin (t * ell δ) * (1 / 4 + t ^ 2) - num δ t * (2 * t)) / (1 / 4 + t ^ 2) ^ 2
/-- `f(t) = |c(t)|² log(t/2π)`. -/
noncomputable def fR (δ t : ℝ) : ℝ := cR δ t * log (t / (2 * π))
/-- The derivative of `f`. -/
noncomputable def fR' (δ t : ℝ) : ℝ := cR' δ t * log (t / (2 * π)) + cR δ t / t

section
variable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
include hδ

lemma ell_pos : 0 < ell δ := log_pos (by linarith)
lemma ell_le : ell δ ≤ δ := by
  have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + δ by linarith); unfold ell; linarith
lemma bb_sq : bb δ ^ 2 = 1 + δ := by
  unfold bb
  rw [← exp_nat_mul]; push_cast
  rw [show 2 * (ell δ / 2) = ell δ by ring]
  exact exp_log (by linarith)
lemma one_le_bb : 1 ≤ bb δ := one_le_exp (by have := ell_pos hδ; positivity)
lemma bb_le : bb δ ≤ 1 + δ / 2 := by
  have h0 : 0 < bb δ := exp_pos _
  nlinarith [bb_sq hδ]
lemma bb_eq_sqrt : bb δ = √(1 + δ) := by
  unfold bb ell; rw [exp_half, exp_log (by linarith)]

lemma num_nonneg (t : ℝ) : 0 ≤ num δ t := by
  unfold num
  have h0 : 0 < bb δ := exp_pos _
  have := cos_le_one (t * ell δ)
  have : 0 ≤ 2 * bb δ * (1 - cos (t * ell δ)) := by
    apply mul_nonneg (by positivity); linarith
  positivity

lemma num_le (t : ℝ) : num δ t ≤ (1 + bb δ) ^ 2 := by
  unfold num
  have h0 : 0 < bb δ := exp_pos _
  have := neg_one_le_cos (t * ell δ)
  nlinarith

lemma cR_nonneg (t : ℝ) : 0 ≤ cR δ t := div_nonneg (num_nonneg hδ t) (by positivity)

/-- `|c(t)|²` in closed form. -/
theorem normSq_cco_eq (t : ℝ) : Complex.normSq (cco δ t) = cR δ t := by
  have h1 : (0 : ℝ) < 1 + δ := by linarith
  have hz : (((1 + δ : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) + t * Complex.I)
      = Complex.exp ((ell δ : ℂ) * ((1 / 2 : ℂ) + t * Complex.I)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h1.ne'), ell, Complex.ofReal_log h1.le]
  have hwre : ((ell δ : ℂ) * ((1 / 2 : ℂ) + t * Complex.I)).re = ell δ / 2 := by simp; ring
  have hwim : ((ell δ : ℂ) * ((1 / 2 : ℂ) + t * Complex.I)).im = t * ell δ := by simp; ring
  have hsn : Complex.normSq ((1 / 2 : ℂ) + t * Complex.I) = 1 / 4 + t ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  unfold cco cR num
  rw [hz, map_div₀, hsn, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.exp_re, Complex.exp_im, hwre, hwim]
  simp only [Complex.one_re, Complex.one_im, sub_zero]
  congr 1
  unfold bb
  linear_combination (exp (ell δ / 2)) ^ 2 * Real.sin_sq_add_cos_sq (t * ell δ)

/-- `|c(t)|² ≤ δ²(1+δ)`. -/
theorem cR_le (t : ℝ) : cR δ t ≤ δ ^ 2 * (1 + δ) := by
  have hℓ0 := (ell_pos hδ).le
  have hℓδ := ell_le hδ
  have hb1 := one_le_bb hδ
  have hbu := bb_le hδ
  unfold cR num
  rw [div_le_iff₀ (by positivity)]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t * ell δ)
  have h2 : (bb δ - 1) ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : ell δ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hℓ0 hℓδ 2
  have h4 : 2 * bb δ * (1 - cos (t * ell δ)) ≤ bb δ * (t * ell δ) ^ 2 := by nlinarith
  have h5 : bb δ * (t * ell δ) ^ 2 ≤ (1 + δ) * (t ^ 2 * δ ^ 2) := by
    rw [mul_pow]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h3 (sq_nonneg t)) (by positivity)
      (by linarith)
  nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) hδ.le]

theorem cco_normSq_le (t : ℝ) : Complex.normSq (cco δ t) ≤ δ ^ 2 * (1 + δ) :=
  (normSq_cco_eq hδ t).trans_le (cR_le hδ t)

lemma cR_le_inv {t : ℝ} (ht : 0 < t) : cR δ t ≤ (1 + bb δ) ^ 2 / t ^ 2 := by
  unfold cR
  exact div_le_div₀ (by positivity) (num_le hδ t) (by positivity) (by linarith)

lemma hasDerivAt_cR (t : ℝ) : HasDerivAt (cR δ) (cR' δ t) t := by
  have hn : HasDerivAt (num δ) (2 * bb δ * ell δ * sin (t * ell δ)) t := by
    unfold num
    have h1 : HasDerivAt (fun t : ℝ => t * ell δ) (ell δ) t := by
      simpa using (hasDerivAt_id t).mul_const (ell δ)
    have h2 := (h1.cos.const_sub 1).const_mul (2 * bb δ)
    have h3 := h2.const_add ((bb δ - 1) ^ 2)
    convert h3 using 1; ring
  have hd : HasDerivAt (fun t : ℝ => 1 / 4 + t ^ 2) (2 * t) t := by
    have h := (hasDerivAt_pow 2 t).const_add (1 / 4 : ℝ)
    simpa using h
  have := hn.div hd (by positivity : (1 / 4 + t ^ 2 : ℝ) ≠ 0)
  exact this

lemma hasDerivAt_fR {t : ℝ} (ht : 0 < t) : HasDerivAt (fR δ) (fR' δ t) t := by
  have hl : HasDerivAt (fun t : ℝ => log (t / (2 * π))) (1 / t) t := by
    have h1 : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) t := by
      simpa using (hasDerivAt_id t).div_const (2 * π)
    have := h1.log (by positivity)
    convert this using 1
    field_simp
  have h := (hasDerivAt_cR hδ t).mul hl
  have e : fR' δ t = cR' δ t * log (t / (2 * π)) + cR δ t * (1 / t) := by unfold fR'; ring
  rw [e]
  exact h

lemma continuous_cR : Continuous (cR δ) := by
  unfold cR num; fun_prop (disch := intro x; positivity)

lemma continuous_cR' : Continuous (cR' δ) := by
  unfold cR' num; fun_prop (disch := intro x; positivity)

lemma continuousOn_fR' {a T : ℝ} (ha : 0 < a) : ContinuousOn (fR' δ) (Icc a T) := by
  unfold fR'
  have h1 : ContinuousOn (fun t : ℝ => log (t / (2 * π))) (Icc a T) :=
    ContinuousOn.log (by fun_prop) fun t ht => by
      have : 0 < t := ha.trans_le ht.1
      positivity
  have h2 : ContinuousOn (fun t : ℝ => cR δ t / t) (Icc a T) :=
    (continuous_cR hδ).continuousOn.div continuousOn_id fun t ht => (ha.trans_le ht.1).ne'
  exact ((continuous_cR' hδ).continuousOn.mul h1).add h2
end

end

/-- The arithmetic inputs at `e^V`: (L2) after partial summation with (K2), Schoenfeld's bound
for `ψ` under RH, and (L2) again. -/
def ArithInputs : Prop :=
  RiemannHypothesis → ∀ V : ℝ, log 73.2 ≤ V →
    (∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, Λ n ^ 2 / (n : ℝ) * W V (log n) ≤ 0.04 + V ^ 2 / π ^ 2) ∧
    (Chebyshev.psi (exp V) ≤ exp V + exp (V / 2) * V ^ 2 / (8 * π)) ∧
    (∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, Λ n / (n : ℝ) ≤ (V ^ 2 / 2 + 0.04) / log 2)

lemma W_le_one {V : ℝ} (hV : 0 < V) (v : ℝ) : W V v ≤ 1 := by
  unfold W
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ |v| / V := div_nonneg (abs_nonneg v) hV.le
    have h1 : |v| / V ≤ 1 := (div_le_one hV).2 h
    have := kerProfile_antitoneOn ⟨le_refl 0, zero_le_one⟩ ⟨h0, h1⟩ h0
    have e : kerProfile 0 = 1 := by simp [kerProfile]
    linarith
  · norm_num

end GoldbachRH.Prop13

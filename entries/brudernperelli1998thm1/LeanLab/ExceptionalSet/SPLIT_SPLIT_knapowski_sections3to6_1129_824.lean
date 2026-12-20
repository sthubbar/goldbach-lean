module

public import LeanLab.PNTPort.ZetaZeros.GoodHeight
public import LeanLab.HardyLittlewood1923.U1503LogDeriv
public import LeanLab.BHP1997.FiniteOrderPortS64
public import LeanLab.ExceptionalSet.DeuringHeilbronnSplit1129
public import LeanLab.Linnik.ExplicitFormula.Heights
public import LeanLab.ExceptionalSet.PrincipalZeroFree1129
public import LeanLab.Linnik.Decomp1532b2
public import LeanLab.Linnik.ExplicitFormula.Residues
public import LeanLab.Linnik.ExplicitFormula.ZeroSum
public import LeanLab.PNTPort.DirichletZF.U1482Jensen
public import LeanLab.Linnik1951.Burst1122LineShift
public import LeanLab.PNTPort.DirichletZF.ZeroFree
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import LeanLab.ExceptionalSet.TriangleKernel264
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib

/-!
Knapowski, On Linnik's theorem concerning exceptional L-zeros, 1962.

Page 171 gives the zero count. Boundary zeros from the finite Euler factors
are included. Page 172 gives the prime power window through the Fourier
transform of a sinc power. For the contour shift on pages 172 and 173,
choose common horizontal sides for the two Dirichlet factors. The box
bounds on pages 173 to 175 give absolute convergence of the residue sum.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

open Complex Set DirichletCharacter

/-- LEAF: Knapowski pages 171 and 175, displays 2.5 and 6.1. Class MEDIUM. Any zero of the product away from the exceptional point has positive finite order. -/
theorem leaf_knapowski_zero_order_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) {β₁ : ℝ}
    (hχ : χ ≠ 1) (hβ : β₁ < 1) {ρ : ℂ} (hne : ρ ≠ (β₁ : ℂ))
    (hz : χ.LFunction ρ * (χ * χ₁).LFunction (ρ + ((1 - β₁ : ℝ) : ℂ)) = 0) :
    1 ≤ analyticOrderNatAt
      (fun s => χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ))) ρ := by
  let f := fun s : ℂ => χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ))
  let U := ({(β₁ : ℂ)} : Set ℂ)ᶜ
  have hdiff : DifferentiableOn ℂ f U := by
    intro s hs
    have hshift : s + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
      push_cast
      intro h
      apply hs
      change s = _
      linear_combination h
    exact ((χ.differentiableAt_LFunction s (.inr hχ)).mul
      (((χ * χ₁).differentiableAt_LFunction _ (.inl hshift)).comp s
        (differentiableAt_id.add_const _))).differentiableWithinAt
  have ha := hdiff.analyticOnNhd isOpen_compl_singleton
  have ht : (2 : ℂ) ∈ U := by
    intro h
    have := congrArg Complex.re (show (2 : ℂ) = β₁ from h)
    norm_num at this
    linarith
  have hft : f 2 ≠ 0 := by
    apply mul_ne_zero
    · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by norm_num)
    · have H : 1 < ((2 : ℂ) + ((1 - β₁ : ℝ) : ℂ)).re := by simp; linarith
      exact (χ * χ₁).LFunction_ne_zero_of_one_le_re (.inr (by intro he; rw [he, Complex.one_re] at H; exact lt_irrefl _ H)) H.le
  have ho := ha.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected ht hne
    (by rw [(ha 2 ht).analyticOrderAt_eq_zero.mpr hft]; exact ENat.zero_ne_top)
  have hz' := (ha ρ hne).analyticOrderAt_ne_zero.mpr hz
  change 0 < (analyticOrderAt f ρ).toNat
  exact Nat.pos_of_ne_zero (by simpa [ENat.toNat_eq_zero, ho] using hz')

open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264

open Real DirichletCharacter

open Real

open Real

open Complex

/-- LEAF: Knapowski pages 172 to 174, displays 4.1 and 4.2 and the squares of section 5. Class EASY. Take absolute values before bounding the two exponentials at the same displacement. -/
theorem leaf_knapowski_kernel_envelope_824 (B : ℝ) (hB : 0 < B) (w : ℂ) :
    ‖Complex.exp ((2 * B : ℝ) * w) *
      ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w))‖ ≤
        Real.exp (2 * B * w.re + |B * w.re|) / (B * ‖w‖) := by
  have hsub := norm_sub_le (Complex.exp (B * w)) (Complex.exp (-(B * w)))
  simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hsub
  have he : ‖Complex.exp (↑B * w) - Complex.exp (-(↑B * w))‖ ≤
      2 * Real.exp |B * w.re| := by
    linarith [Real.exp_le_exp.mpr (le_abs_self (B * w.re)),
      Real.exp_le_exp.mpr (neg_le_abs (B * w.re))]
  rw [norm_mul, Complex.norm_exp, norm_div, norm_mul, norm_mul]
  simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Real.exp_add]
  calc
    _ ≤ Real.exp (2 * B * w.re) *
      (2 * Real.exp |B * w.re| / (2 * B * ‖w‖)) := by gcongr
    _ = _ := by ring_nf

open Real MeasureTheory FourierTransform LeanLab.ExceptionalSet.TriangleKernel264

open Real MeasureTheory Set LeanLab.ExceptionalSet.TriangleKernel264

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation

/-- Knapowski 1962 page 169, section 2: `f(s, χ) = L(s, χ) L(s + δ₁, χ χ₁)`.
At `s = β₁` the Lean value is not the printed one when `χ = χ₁`, see the
note in `KnapowskiTuran1129`; every statement below excludes `s = β₁`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ :=
  χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ))

/-- Knapowski 1962 page 170, after lemma (i): `λ' = δ' log kU'` with
`δ' = 1 - β'`, `U' = 1 + |γ'|`, for the zero `ρ' = β' + i γ'`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ :=
  (1 - ρ.re) * Real.log (m * (1 + |ρ.im|))

/-- Knapowski 1962 page 172, the kernel in braces in `J_r`:
`e^(Aw) (e^(Bw) - e^(-Bw)) / (2Bw)`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w))

/-- Knapowski 1962 page 172, first display:
`J_r(ρ') = -(1/2πi) ∫_(2) {e^(Aw) (e^(Bw) - e^(-Bw)) / (2Bw)}^r f'/f(ρ' + w) dw`
with `A = 2α/δ'`, `B = α/δ'`, page 171, `δ' = 1 - Re ρ'`. On the line
`w = 2 + it`, `dw = i dt`, so the factor is `-(1/2π)`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ :=
  -(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I))

/-- Knapowski 1962 page 173, after (4.2):
`a_ρ = e^(A(ρ-ρ')) (e^(B(ρ-ρ')) - e^(-B(ρ-ρ'))) / (2B(ρ-ρ'))` for `ρ ≠ ρ'`
and `a_ρ' = 1`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ :=
  if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ)

/-- Knapowski 1962 page 172, (4.1): the zeros `ρ` of `f(s)` over which the
residue sum runs, those right of the line `σ = -1/2` to which the contour is
moved, with `s = β₁` excluded.
AI wrote the Lean code. Binary Goldbach is open. -/
def zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ :=
  {z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0}

/-- Knapowski 1962 page 171 lemma (iii) and page 173: the square
`Q(γ', δ')`: `γ' - δ' ≤ t ≤ γ' + δ'`, `1 - 2δ' ≤ σ ≤ 1`.
AI wrote the Lean code. Binary Goldbach is open. -/
def nearQKnap1129 (ρ : ℂ) : Set ℂ :=
  {z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1}

/-- Knapowski 1962 (4.2), (5.1), (6.1): `Σ_{ρ ∈ S} a_ρ^r`, each zero counted
with its multiplicity, the order of `f` there.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def zeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℂ :=
  ∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ z ^ r) z

/-- Knapowski 1962 page 173, section 5: `I = Σ_{ρ ∈ S} |a_ρ|^r`, each zero
counted with its multiplicity.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def absZeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℝ :=
  ∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) * ‖aKnap1129 α ρ z‖ ^ r) z

/-- Knapowski page 171, the character factor in the coefficient of Λ.
Only prime power indices contribute once the coefficient is multiplied by Λ. -/
noncomputable def charFactor824 {m : ℕ} (χ₁ χ : DirichletCharacter ℂ m) (d : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) * (((n : ℝ) ^ (-d) : ℝ) : ℂ))

/-- LEAF: Knapowski pages 171 and 172 before display 3.3. Class MEDIUM. Expand the logarithmic derivative of the product. -/
theorem leaf_knapowski_log_series_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    {d : ℝ} (hd : 0 ≤ d) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * charFactor824 χ₁ χ d n /
      (n : ℂ) ^ s) (-logDeriv (fKnap1129 χ₁ χ d) s) := by
  have hd' : 1 < (s + (d : ℂ)).re := by simp; linarith
  have hne {z : ℂ} (hz : 1 < z.re) : z ≠ 1 := by intro h; simp [h] at hz
  have ht (ψ : DirichletCharacter ℂ m) {z : ℂ} (hz : 1 < z.re) :
      HasSum (LSeries.term (↗ψ * ↗ArithmeticFunction.vonMangoldt) z)
        (-logDeriv ψ.LFunction z) := by
    rw [logDeriv_apply, ← neg_div, LeanLab.PNTPort.DirichletZF.neg_logDeriv_eq_LSeries ψ hz]
    exact (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hz).hasSum
  have hL := χ.differentiableAt_LFunction s (.inl (hne hs))
  have hL' := (χ * χ₁).differentiableAt_LFunction _ (.inl (hne hd'))
  have hshift := (differentiableAt_id (𝕜 := ℂ) (x := s)).add_const (d : ℂ)
  have hsum := (ht χ hs).add (ht (χ * χ₁) hd')
  have hlog : logDeriv (fKnap1129 χ₁ χ d) s =
      logDeriv χ.LFunction s + logDeriv (χ * χ₁).LFunction (s + (d : ℂ)) := by
    unfold fKnap1129
    rw [logDeriv_fun_mul (f := χ.LFunction) (g := fun z => (χ * χ₁).LFunction (z + (d : ℂ))) s (χ.LFunction_ne_zero_of_one_le_re (.inr (hne hs)) hs.le)
      ((χ * χ₁).LFunction_ne_zero_of_one_le_re (.inr (hne hd')) hd'.le) hL (hL'.comp s hshift)]
    congr 1
    rw [logDeriv_fun_comp (f := (χ * χ₁).LFunction) (g := fun z => z + (d : ℂ)) (x := s) hL' hshift]
    simp
  rw [hlog, neg_add]
  apply hsum.congr_fun
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [Pi.mul_apply, MulChar.mul_apply, charFactor824]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpow : (((n : ℝ) ^ (-d) : ℝ) : ℂ) = ((n : ℂ) ^ (d : ℂ))⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg _) _, Complex.ofReal_inv,
        Complex.ofReal_cpow (Nat.cast_nonneg _)]
      norm_cast
    rw [hpow, Complex.cpow_add _ _ hn']
    ring

/-- LEAF: Knapowski page 172 display 3.3. Class MEDIUM. The right line kernel power has integrable norm. -/
theorem leaf_knapowski_right_integrable_824 {B : ℝ} (hB : 0 < B) {r : ℕ} (hr : 2 ≤ r) :
    Integrable (fun t : ℝ => kerKnap1129 (2 * B) B (2 + t * Complex.I) ^ r) := by
  let w := fun t : ℝ => (2 : ℂ) + t * Complex.I
  have hw (t : ℝ) : w t ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [w] at this
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hkcont : Continuous (fun t : ℝ => kerKnap1129 (2 * B) B (w t) ^ r) := by
    unfold kerKnap1129
    fun_prop (disch := intro t; exact mul_ne_zero (mul_ne_zero (by norm_num) hBc) (hw t))
  apply ((integrable_inv_one_add_sq).const_mul ((Real.exp (6 * B) / B) ^ r)).mono'
    hkcont.aestronglyMeasurable
  filter_upwards with t
  have hre : (w t).re = 2 := by simp [w]
  have ht : ‖w t‖ ^ 2 = 4 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [w]
    ring
  have hpos := norm_pos_iff.mpr (hw t)
  have h1 : 1 ≤ ‖w t‖ := by nlinarith [sq_nonneg t, norm_nonneg (w t)]
  have H := leaf_knapowski_kernel_envelope_824 B hB (w t)
  change ‖kerKnap1129 (2 * B) B (w t)‖ ≤ _ at H
  rw [hre, abs_of_nonneg (by positivity : 0 ≤ B * 2), show 2*B*2+B*2=6*B by ring,
    ← div_div] at H
  rw [norm_pow]
  calc
    _ ≤ (Real.exp (6 * B) / B / ‖w t‖) ^ r := pow_le_pow_left₀ (norm_nonneg _) H r
    _ = (Real.exp (6 * B) / B) ^ r / ‖w t‖ ^ r := div_pow ..
    _ ≤ (Real.exp (6 * B) / B) ^ r / (1 + t ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact (by linarith [ht] : 1 + t ^ 2 ≤ ‖w t‖ ^ 2).trans (pow_le_pow_right₀ h1 hr)
    _ = _ := div_eq_mul_inv ..

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology

/-- LEAF: Knapowski pages 171 and 175, lemma iii. Class MEDIUM. Removing the principal pole gives an entire function with finitely many zeros in the square. -/
theorem leaf_knapowski_near_finite_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    {β : ℝ} (hχ : χ ≠ 1) (hβ : β < 1) (ρ : ℂ) :
    (zerosKnap1129 χ₁ χ β ∩ nearQKnap1129 ρ).Finite := by
  classical
  let d : ℂ := ((1 - β : ℝ) : ℂ)
  let ψ := χ * χ₁
  let H := fun z : ℂ => if ψ = 1 then DirichletCharacter.LFunctionTrivChar₁ m (z + d)
    else ψ.LFunction (z + d)
  have hD : Differentiable ℂ H := by
    by_cases h : ψ = 1
    · simp only [H, if_pos h]
      exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ m).comp (differentiable_id.add_const d)
    · simp only [H, if_neg h]
      exact (DirichletCharacter.differentiable_LFunction h).comp (differentiable_id.add_const d)
  have hright : 1 < ((2 : ℂ) + d).re := by dsimp [d]; linarith
  have hne : (2 : ℂ) + d ≠ 1 := by intro h; simpa [h] using hright
  have hH : H 2 ≠ 0 := by
    by_cases h : ψ = 1
    · simp only [H, h, ite_true, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne]
      exact mul_ne_zero (sub_ne_zero.mpr hne)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hne) hright.le)
    · simpa [H, h] using DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inr hne) hright.le
  let g := fun z : ℂ => χ.LFunction z * H z
  have hg : AnalyticOnNhd ℂ g Set.univ := fun z _ =>
    ((DirichletCharacter.differentiable_LFunction hχ).mul hD).analyticAt z
  have h2 : g 2 ≠ 0 := mul_ne_zero
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num)) hH
  let K := Complex.reProdIm (Set.Icc (1 - 2 * (1 - ρ.re)) 1)
    (Set.Icc (ρ.im - (1 - ρ.re)) (ρ.im + (1 - ρ.re)))
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hf := hK.finite_sdiff_of_mem_codiscreteWithin
    (Filter.codiscreteWithin_mono (Set.subset_univ _) (hg.preimage_zero_mem_codiscrete h2))
  apply hf.subset
  intro z hz
  obtain ⟨⟨hzβ, _, hz0⟩, him, hlo, hup⟩ := hz
  refine ⟨⟨⟨hlo, hup⟩, ?_⟩, ?_⟩
  · obtain ⟨a,b⟩ := abs_le.mp him
    exact ⟨by linarith, by linarith⟩
  · have hzd : z + d ≠ 1 := by
      intro he
      apply hzβ
      dsimp [d] at he
      push_cast at he
      linear_combination he
    change ¬ g z ∈ ({0} : Set ℂ)ᶜ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not]
    obtain ha | hb := mul_eq_zero.mp hz0
    · exact mul_eq_zero_of_left ha _
    · apply mul_eq_zero_of_right
      by_cases h : ψ = 1
      · change ψ.LFunction (z + d) = 0 at hb
        rw [h] at hb
        simp [H, h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hzd, hb]
      · change ψ.LFunction (z + d) = 0 at hb
        simpa only [H, if_neg h] using hb

/-- LEAF: Knapowski pages 173 and 174, the squares left of the central zero. Class EASY. Use the left horizontal displacement and the distance from the center. -/
theorem leaf_knapowski_left_box_824 {α δ u v : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hu : 0 ≤ u) (hv : 0 < v) {w : ℂ} (hx : w.re ≤ -u * δ) (hd : v * δ ≤ ‖w‖) :
    ‖kerKnap1129 (2 * (α / δ)) (α / δ) w‖ ≤ Real.exp (-α * u) / (α * v) := by
  let B := α / δ
  have hB : 0 < B := div_pos hα hδ
  have hw : w.re ≤ 0 := hx.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hδ.le)
  have h1 := leaf_knapowski_kernel_envelope_824 B hB w
  change ‖kerKnap1129 (2 * B) B w‖ ≤ _ at h1
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB.le hw)] at h1
  have hBd : B * δ = α := div_mul_cancel₀ _ hδ.ne'
  have he : 2 * B * w.re - B * w.re ≤ -α * u := by
    nlinarith [mul_le_mul_of_nonneg_left hx hB.le, congrArg (fun a : ℝ => a * u) hBd]
  have hden : α * v ≤ B * ‖w‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hd hB.le, congrArg (fun a : ℝ => a * v) hBd]
  exact h1.trans (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he) (mul_pos hα hv) hden)

/-- LEAF: Knapowski pages 174 and 175, the regions to the right. Class EASY. Bound the kernel by the height displacement and the largest allowed real part. -/
theorem leaf_knapowski_right_box_824 {B x y : ℝ} (hB : 0 < B) (hy : 0 < y)
    {w : ℂ} (hx : 0 ≤ w.re) (hx' : w.re ≤ x) (hd : y ≤ |w.im|) :
    ‖kerKnap1129 (2 * B) B w‖ ≤ Real.exp (3 * B * x) / (B * y) := by
  have h1 := leaf_knapowski_kernel_envelope_824 B hB w
  change ‖kerKnap1129 (2 * B) B w‖ ≤ _ at h1
  rw [abs_of_nonneg (mul_nonneg hB.le hx)] at h1
  refine h1.trans (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) (mul_pos hB hy) ?_)
  · nlinarith [mul_le_mul_of_nonneg_left hx' hB.le]
  · exact mul_le_mul_of_nonneg_left (hd.trans (Complex.abs_im_le_norm w)) hB.le

/-- LEAF: Knapowski page 171, boundary zeros in display 2.5. Class MEDIUM. Jensen bounds the multiplicities from the finite Euler factors in a height window. -/
theorem leaf_knapowski_induced_euler_count_824 {q k : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ k) (t : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, -1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ 1 / 2) :
    let E := fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - ψ (p : ZMod k) * (p : ℂ) ^ (-s))
    ∑ z ∈ S, (analyticOrderNatAt E z : ℝ) ≤ 4 * Real.log q / Real.log (4 / 3) := by
  intro E
  let c := (2 : ℂ) + (t : ℂ) * Complex.I
  have hcre : c.re = 2 := by simp [c]
  have hcim : c.im = t := by simp [c]
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hprod : ∏ p ∈ q.primeFactors, (p : ℝ) ≤ q := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq0 q.prod_primeFactors_dvd
  have hinner {z : ℂ} (hz : z ∈ S) : z ∈ Metric.closedBall c 3 := by
    obtain ⟨ha, hb, hd⟩ := hS z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hn := Complex.norm_le_abs_re_add_abs_im (z - c)
    simp only [Complex.sub_re, Complex.sub_im, hcre, hcim, abs_of_nonpos (show z.re - 2 ≤ 0 by linarith)] at hn
    linarith
  have hnorm (p : ℕ) (hp : p ∈ q.primeFactors) (z : ℂ) :
      ‖ψ (p : ZMod k) * (p : ℂ) ^ (-z)‖ ≤ (p : ℝ) ^ (-z.re) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.prime_of_mem_primeFactors hp).pos,
      Complex.neg_re]
    exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one ψ _)
  have hupper (z : ℂ) (hz : z ∈ Metric.sphere c 4) : ‖E z‖ ≤ (q : ℝ) ^ 3 := by
    have hdist : ‖z - c‖ = 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hre := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re, hcre, hdist, abs_le] at hre
    change ‖∏ p ∈ q.primeFactors, _‖ ≤ _
    rw [norm_prod]
    calc
      _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ 3 := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hpw : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [Real.rpow_two] at hpw
        have ht := norm_sub_le (1 : ℂ) (ψ (p : ZMod k) * (p : ℂ) ^ (-z))
        rw [norm_one] at ht
        nlinarith [hnorm p hp z, mul_nonneg (show 0 ≤ (p : ℝ) ^ 2 by positivity)
          (show 0 ≤ (p : ℝ) - 2 by linarith)]
      _ = (∏ p ∈ q.primeFactors, (p : ℝ)) ^ 3 := Finset.prod_pow _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod 3
  have hlower : (q : ℝ)⁻¹ ≤ ‖E c‖ := by
    change _ ≤ ‖∏ p ∈ q.primeFactors, _‖
    rw [norm_prod]
    have hP : 0 < ∏ p ∈ q.primeFactors, (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    calc
      _ ≤ (∏ p ∈ q.primeFactors, (p : ℝ))⁻¹ := inv_anti₀ hP hprod
      _ = ∏ p ∈ q.primeFactors, (p : ℝ)⁻¹ := by simp
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun p hp => by positivity) fun p hp => ?_
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hpow := hnorm p hp c
        rw [hcre, Real.rpow_neg (by positivity), Real.rpow_two] at hpow
        have ht := norm_sub_norm_le (1 : ℂ) (ψ (p : ZMod k) * (p : ℂ) ^ (-c))
        rw [norm_one] at ht
        have hrec : (p : ℝ)⁻¹ + ((p : ℝ)^2)⁻¹ ≤ 1 := by
          field_simp
          nlinarith [sq_nonneg ((p : ℝ) - 1)]
        linarith
  have hpos : 0 < ‖E c‖ := lt_of_lt_of_le (by positivity) hlower
  have hE : AnalyticOnNhd ℂ E (Metric.closedBall c 4) := by
    intro z _
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hps := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hJ := (LeanLab.PNTPort.DirichletZF.U1482.jensen_count (r := 3) (R := 4)
    (by norm_num) (by norm_num) (by nlinarith [sq_nonneg ((q : ℝ) - 1)] : 1 ≤ (q : ℝ)^3)
    hE (norm_pos_iff.mp hpos) hupper).2 S (fun _ hz => hinner hz)
  refine hJ.trans (div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num)))
  rw [show 4 * Real.log (q : ℝ) = Real.log ((q : ℝ) ^ 4) by simp [Real.log_pow]]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ hpos]
  calc
    (q : ℝ) ^ 3 = (q : ℝ) ^ 4 * (q : ℝ)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)

/-- LEAF: Knapowski page 171, display 2.5 for wide squares. Class MEDIUM. Combine the primitive character count with the finite Euler product. -/
theorem leaf_knapowski_broad_window_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (S : Finset ℂ),
      (∀ z ∈ S, z ≠ 1 ∧ -1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ 1 / 2) →
      ∑ z ∈ S, (analyticOrderNatAt χ.LFunction z : ℝ) ≤ C * Real.log (q * (|t| + 2)) := by
  classical
  obtain ⟨A, hA, hwindow⟩ := LeanLab.Linnik.ExplicitFormula.zero_mult_unit_window
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨A + 4 / Real.log (4 / 3), by positivity, ?_⟩
  intro q hq χ t S hS
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcpos : (0 : ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  let ψ := χ.primitiveCharacter
  let E := fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - ψ (p : ZMod χ.conductor) * (p : ℂ) ^ (-s))
  have hE := leaf_knapowski_induced_euler_count_824 (q := q) ψ t S (fun z hz => (hS z hz).2)
  let T := max 0 (|t| - 1 / 2)
  have ht : 0 ≤ T := le_max_left _ _
  have hT : T ≤ |t| := max_le (abs_nonneg _) (by linarith)
  let W := S.filter (fun z => ψ.LFunction z = 0)
  have hp := hwindow χ.conductor ψ χ.primitiveCharacter_isPrimitive T ht W (by
    intro z hz
    obtain ⟨hz, h0⟩ := Finset.mem_filter.mp hz
    obtain ⟨hne, hlow, _, him⟩ := hS z hz
    have habs := abs_le.mp ((abs_abs_sub_abs_le_abs_sub z.im t).trans him)
    exact ⟨⟨h0, hlow, hne⟩, max_le (abs_nonneg _) (by linarith), by
      linarith [le_max_right 0 (|t| - 1 / 2)]⟩)
  have hP : ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) ≤ A * Real.log (q * (|t| + 2)) := by
    have hsum : ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) =
        ∑ z ∈ W, (analyticOrderNatAt ψ.LFunction z : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hn
      have hne : ψ.LFunction z ≠ 0 := fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩)
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne)]
    rw [hsum]
    refine hp.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hA)
    · positivity
    · exact mul_le_mul (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
        (by linarith) (by linarith) (Nat.cast_nonneg _)
  have horder (z : ℂ) (hz : z ∈ S) : analyticOrderNatAt χ.LFunction z ≤
      analyticOrderNatAt ψ.LFunction z + analyticOrderNatAt E z := by
    have hne := (hS z hz).1
    have hL := LeanLab.Linnik.ExplicitFormula.analyticAt_LFunction ψ (s := z) (.inl hne)
    have hEa : AnalyticAt ℂ E z := by
      apply Finset.analyticAt_fun_prod
      intro p hp
      have hs := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      fun_prop
    have he : χ.LFunction =ᶠ[nhds z] ψ.LFunction * E := by
      filter_upwards [eventually_ne_nhds hne] with w hw
      simpa only [ψ, E, Pi.mul_apply, DirichletCharacter.changeLevel_primitiveCharacter] using
        DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (s := w) (.inr hw)
    simp only [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul hL hEa]
    by_cases h1 : analyticOrderAt ψ.LFunction z = ⊤
    · simp [h1]
    by_cases h2 : analyticOrderAt E z = ⊤
    · simp [h2]
    exact (ENat.toNat_add h1 h2).le
  have he' : 4 * Real.log q / Real.log (4 / 3) ≤
      4 / Real.log (4 / 3) * Real.log (q * (|t| + 2)) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlog.le
    gcongr
    nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (abs_nonneg t)]
  rw [add_mul]
  calc
    _ ≤ ∑ z ∈ S, ((analyticOrderNatAt ψ.LFunction z : ℝ) + (analyticOrderNatAt E z : ℝ)) :=
      Finset.sum_le_sum fun z hz => by exact_mod_cast horder z hz
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hP (hE.trans he')

/-- LEAF: Knapowski page 171, principal factor in display 2.5. Class EASY. Compactness handles the low ordinates in the local zeta bound. -/
theorem leaf_knapowski_zeta_disc_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t r : ℝ, 0 < r → r ≤ 1 / 8 → ∀ S : Finset ℂ,
      (∀ z ∈ S, riemannZeta z = 0 ∧ ‖z - (1 + Complex.I * t)‖ ≤ r) →
      ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤
        C * (1 + r * Real.log (1 + |t|)) := by
  classical
  obtain ⟨A, hA, hhi⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_zeta
  let K := Metric.closedBall (0 : ℂ) 4
  have hfin := (isCompact_closedBall (0 : ℂ) 4).inter_riemannZetaZeros_finite
  let V := ∑ z ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta z : ℝ)
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨A + V, by linarith, ?_⟩
  intro t r hr hsmall S hS
  have hn : 0 ≤ r * Real.log (1 + |t|) :=
    mul_nonneg hr.le (Real.log_nonneg (by linarith [abs_nonneg t]))
  by_cases ht : 2 ≤ |t|
  · refine (hhi t r ht hr hsmall S hS).trans ?_
    have hl : Real.log |t| ≤ Real.log (1 + |t|) := Real.log_le_log (by linarith) (by linarith)
    exact mul_le_mul (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hl hr.le])
      (by nlinarith [mul_nonneg hr.le (Real.log_nonneg (show 1 ≤ |t| by linarith))]) (by linarith)
  · have hsub : S ⊆ hfin.toFinset := by
      intro z hz
      refine (Set.Finite.mem_toFinset hfin).mpr ⟨?_, (hS z hz).1⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + |t| := by
        simpa [norm_mul] using norm_add_le (1 : ℂ) (Complex.I * (t : ℂ))
      linarith [norm_le_norm_sub_add z (1 + Complex.I * (t : ℂ)), (hS z hz).2]
    have hsV : ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤ V :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    exact hsV.trans (by nlinarith [mul_nonneg (add_nonneg hA hV) hn])

/-- LEAF: Knapowski page 171, principal factor in display 2.5. Class EASY. The omitted Euler factors are units in the open right half plane. -/
theorem leaf_knapowski_principal_order_824 {q : ℕ} [NeZero q] {s : ℂ}
    (hpos : 0 < s.re) (hne : s ≠ 1) :
    analyticOrderNatAt (1 : DirichletCharacter ℂ q).LFunction s = analyticOrderNatAt riemannZeta s ∧
      ((1 : DirichletCharacter ℂ q).LFunction s = 0 ↔ riemannZeta s = 0) := by
  let E := fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))
  have hE : AnalyticAt ℂ E s := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hs := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hunit : E s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp hz =>
    hpos.ne' (LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.euler_factor_zero_re1129
      (Nat.prime_of_mem_primeFactors hp).two_le hz))
  have he : (1 : DirichletCharacter ℂ q).LFunction =ᶠ[nhds s] E * riemannZeta := by
    filter_upwards [eventually_ne_nhds hne] with z hz
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz
  have hζ : AnalyticAt ℂ riemannZeta s :=
    (differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds hne))
  constructor
  · simp only [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul hE hζ,
      hE.analyticOrderAt_eq_zero.mpr hunit, zero_add]
  · rw [he.eq_of_nhds, Pi.mul_apply, mul_eq_zero, or_iff_right hunit]

/-- LEAF: Knapowski page 171, display 2.5. Class MEDIUM. Pass from the local disc and unit height bounds to one factor in the square. -/
theorem leaf_knapowski_factor_square_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), 2 ≤ q → ∀ t ω : ℝ, 0 < ω →
    ∀ S : Finset ℂ, (∀ z ∈ S, ψ.LFunction z = 0 ∧ z ≠ 1 ∧ max (-1 / 2) (1 - 2 * ω) ≤ z.re ∧ |z.im - t| ≤ min ω (1 / 2)) →
      ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) ≤
        C * (1 + ω * Real.log (q * (1 + |t|))) := by
  obtain ⟨A, hA, hnon⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_nonprincipal
  obtain ⟨V, hV, hzeta⟩ := leaf_knapowski_zeta_disc_824
  obtain ⟨K, hK, hBt⟩ := LeanLab.Linnik.ExplicitFormula.page_log_Bt_le
  obtain ⟨D, hD, hwindow⟩ := leaf_knapowski_broad_window_824
  refine ⟨A * (1 + 3 * K) + 3 * V + 48 * D, by positivity, ?_⟩
  intro q hq ψ h2 t ω hω S hS
  have hlo (z : ℂ) (hz : z ∈ S) := (max_le_iff.mp (hS z hz).2.2.1)
  have him (z : ℂ) (hz : z ∈ S) := (le_min_iff.mp (hS z hz).2.2.2)
  let X : ℝ := q * (1 + |t|)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have hqX : (q : ℝ) ≤ X := by dsimp [X]; nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (abs_nonneg t)]
  have htX : 1 + |t| ≤ X := le_mul_of_one_le_left (by linarith [abs_nonneg t]) (by linarith)
  have hX : 2 ≤ X := hq2.trans hqX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hprod : 0 ≤ ω * Real.log X := mul_nonneg hω.le hlog
  have hC1 : 0 ≤ A * (1 + 3 * K) := by positivity
  have absorb {B : ℝ} (hb : B ≤ A * (1 + 3 * K) + 3 * V + 48 * D) :
      B * (1 + ω * Real.log X) ≤ _ := mul_le_mul_of_nonneg_right hb (by linarith)
  have hright (z : ℂ) (hz : z ∈ S) : z.re < 1 := by
    by_contra! h
    exact ψ.LFunction_ne_zero_of_one_le_re (.inr (hS z hz).2.1) h (hS z hz).1
  by_cases hn : 3 * ω ≤ 1 / 8
  · have hdisc (z : ℂ) (hz : z ∈ S) : ‖z - (1 + Complex.I * t)‖ ≤ 3 * ω := by
      have h := Complex.norm_le_abs_re_add_abs_im (z - (1 + Complex.I * t))
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_mul_re, Complex.ofReal_im,
        neg_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.I_mul_im,
        Complex.ofReal_re, zero_add, abs_of_nonpos (show z.re - 1 ≤ 0 by linarith [hright z hz])] at h
      linarith [(hlo z hz).2, (him z hz).1]
    by_cases hp : ψ = 1
    · subst ψ
      have hp' (z : ℂ) (hz : z ∈ S) :=
        leaf_knapowski_principal_order_824 (q := q) (s := z)
          (by linarith [(hlo z hz).2]) (hS z hz).2.1
      have hsum := hzeta t (3 * ω) (by positivity) hn S (fun z hz =>
        ⟨(hp' z hz).2.mp (hS z hz).1, hdisc z hz⟩)
      have heq : ∑ z ∈ S, (analyticOrderNatAt (1 : DirichletCharacter ℂ q).LFunction z : ℝ) =
          ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) :=
        Finset.sum_congr rfl fun z hz => by rw [(hp' z hz).1]
      rw [heq]
      refine hsum.trans (le_trans ?_ (absorb (B := 3 * V) (by linarith)))
      have hl := Real.log_le_log (show 0 < 1 + |t| by positivity) htX
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hω.le) hV]
    · have hsum := hnon q ψ hp t (3 * ω) (by positivity) hn S (fun z hz =>
        ⟨(hS z hz).1, hdisc z hz⟩)
      have hk := hBt (q := q) (t := t) hX hqX (by linarith)
      refine hsum.trans (le_trans ?_ (absorb (B := A * (1 + 3 * K)) (by linarith)))
      calc
        _ ≤ A * ((1 + 3 * K) * (1 + ω * Real.log X)) := by
          apply mul_le_mul_of_nonneg_left _ hA
          nlinarith [mul_le_mul_of_nonneg_left hk hω.le]
        _ = _ := by ring
  · have hw := hwindow q ψ t S (fun z hz =>
      ⟨(hS z hz).2.1, (hlo z hz).1, (hright z hz).le,
        (him z hz).2⟩)
    refine hw.trans (le_trans ?_ (absorb (B := 48 * D) (by linarith)))
    have hXX : q * (|t| + 2) ≤ X ^ 2 := by
      have he : q * (|t| + 2) = X + q := by dsimp [X]; ring
      rw [he]; nlinarith [mul_nonneg (show 0 ≤ X by linarith) (show 0 ≤ X - 2 by linarith)]
    have hl := Real.log_le_log (by positivity) hXX
    rw [Real.log_pow] at hl
    norm_num at hl
    nlinarith [mul_le_mul_of_nonneg_left hl hD,
      mul_nonneg (show 0 ≤ 48 * ω - 2 by linarith) (mul_nonneg hD hlog)]

/-- LEAF: Knapowski page 171, display 2.5. Class MEDIUM. Sum the unshifted and translated factor multiplicities away from the exceptional point. -/
theorem leaf_knapowski_product_square_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β t ω : ℝ),
      2 ≤ q → χ ≠ 1 → β < 1 → 0 < ω → ∀ S : Finset ℂ,
      (∀ z ∈ S, z ≠ (β : ℂ) ∧ max (-1 / 2) (1 - 2 * ω) ≤ z.re ∧ |z.im - t| ≤ min ω (1 / 2)) →
        ∑ z ∈ S, (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z : ℝ) ≤
          C * (1 + ω * Real.log (q * (1 + |t|))) := by
  classical
  obtain ⟨C, hC, hcount⟩ := leaf_knapowski_factor_square_824
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ₁ χ β t ω hq hχ hβ hω S hS
  let d : ℂ := ((1 - β : ℝ) : ℂ)
  let ψ := χ * χ₁
  let b := C * (1 + ω * Real.log (q * (1 + |t|)))
  have hraw (ξ : DirichletCharacter ℂ q) (T : Finset ℂ)
      (hT : ∀ z ∈ T, (z ≠ 1 ∨ ξ ≠ 1) ∧ max (-1 / 2) (1 - 2 * ω) ≤ z.re ∧ |z.im - t| ≤ min ω (1 / 2)) :
      ∑ z ∈ T, (analyticOrderNatAt ξ.LFunction z : ℝ) ≤ b := by
    let W := T.filter (fun z => ξ.LFunction z = 0)
    have hz := hcount q ξ hq t ω hω W (by
      intro z hz
      obtain ⟨hz, h0⟩ := Finset.mem_filter.mp hz
      refine ⟨h0, ?_, (hT z hz).2⟩
      intro he
      exact ξ.LFunction_ne_zero_of_one_le_re (hT z hz).1.symm (by simp [he]) h0)
    refine le_trans (le_of_eq ?_) hz
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have hn' : ξ.LFunction z ≠ 0 := fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩)
    simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hn')]
  have h1 := hraw χ S (fun z hz => ⟨Or.inr hχ, (hS z hz).2⟩)
  let T := S.image (fun z : ℂ => z + d)
  have hne (z : ℂ) (hz : z ∈ S) : z + d ≠ 1 := by
    intro he
    apply (hS z hz).1
    dsimp [d] at he
    push_cast at he
    linear_combination he
  have h2 := hraw ψ T (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨Or.inl (hne z hz), ?_, ?_⟩
    · exact (hS z hz).2.1.trans (by dsimp [d]; linarith)
    · simpa [d] using (hS z hz).2.2)
  dsimp only [T] at h2
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)] at h2
  have hord (z : ℂ) (hz : z ∈ S) : analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z ≤
      analyticOrderNatAt χ.LFunction z + analyticOrderNatAt ψ.LFunction (z + d) := by
    have ha := (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
    have hb := LeanLab.Linnik.ExplicitFormula.analyticAt_LFunction ψ (s := z+d) (.inl (hne z hz))
    have hc : AnalyticAt ℂ (fun z : ℂ => z + d) z := analyticAt_id.add analyticAt_const
    have hd : deriv (fun z : ℂ => z + d) z ≠ 0 := by simp
    have ho := analyticOrderAt_comp_of_deriv_ne_zero (f := ψ.LFunction) hc hd
    change (analyticOrderAt (χ.LFunction * (ψ.LFunction ∘ fun w : ℂ => w + d)) z).toNat ≤ _
    rw [analyticOrderAt_mul ha (hb.comp_of_eq hc rfl), ho]
    by_cases h : analyticOrderAt χ.LFunction z = ⊤
    · simp [h]
    by_cases h' : analyticOrderAt ψ.LFunction (z+d) = ⊤
    · simp [h']
    exact (ENat.toNat_add h h').le
  calc
    _ ≤ ∑ z ∈ S, ((analyticOrderNatAt χ.LFunction z : ℝ) + (analyticOrderNatAt ψ.LFunction (z+d) : ℝ)) :=
      Finset.sum_le_sum fun z hz => by exact_mod_cast hord z hz
    _ ≤ b + b := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2
    _ = _ := by dsimp [b]; ring

/-- LEAF: Knapowski page 173 after display 4.2. Class MEDIUM. Continue the coefficient through its central value. -/
theorem leaf_knapowski_coefficient_entire_824 {α : ℝ} (hα : 0 < α) {ρ : ℂ} (hρ : ρ.re < 1) :
    Differentiable ℂ (aKnap1129 α ρ) := by
  let B : ℝ := α / (1 - ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ)
  let g := fun w : ℂ => Complex.sinh ((B : ℂ) * w)
  have hg : Differentiable ℂ (dslope g 0) := by
    apply differentiableOn_univ.mp
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr (by dsimp [g]; fun_prop)
  have hEq : aKnap1129 α ρ = fun z : ℂ => Complex.exp ((2 * B : ℝ) * (z-ρ)) *
      (dslope g 0 (z-ρ) / B) := by
    funext z
    by_cases hz : z = ρ
    · subst z
      have hd : HasDerivAt g (B : ℂ) 0 := by
        simpa [g, Function.comp_def] using (Complex.hasDerivAt_sinh ((B : ℂ) * 0)).comp 0
          ((hasDerivAt_id (0 : ℂ)).const_mul (B : ℂ))
      simp [aKnap1129, dslope_same, hd.deriv, hB.ne']
    · rw [aKnap1129, if_neg hz, dslope_of_ne _ (sub_ne_zero.mpr hz), slope_def_field]
      simp only [g, mul_zero, Complex.sinh_zero, sub_zero, smul_eq_mul, kerKnap1129, Complex.sinh]
      have hA : 2 * α / (1 - ρ.re) = 2 * B := by dsimp [B]; ring
      rw [hA]
      change Complex.exp _ * _ = Complex.exp _ * _
      congr 1
      change (Complex.exp ((B : ℂ) * (z - ρ)) - Complex.exp (-((B : ℂ) * (z - ρ)))) /
          (2 * (B : ℂ) * (z - ρ)) = _
      field_simp [show (B : ℂ) ≠ 0 by exact_mod_cast hB.ne', sub_ne_zero.mpr hz]
      <;> ring
  rw [hEq]
  fun_prop

/-- Knapowski pages 173 to 175, the square index and its reflected half.
The first natural index starts at zero in the strip next to the central zero. -/
noncomputable def farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ :=
  (decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊)

/-- Knapowski page 173, the ordinate at the midpoint of a square or its reflection. -/
noncomputable def boxHeight824 (ρ : ℂ) (side : Bool) (j : ℕ) : ℝ :=
  ρ.im + (if side then 1 else -1) * ((j : ℝ) + 1 / 2) * (1-ρ.re)

/-- LEAF: Knapowski pages 173 and 174. Class EASY. Locate an indexed square and its reflection. -/
theorem leaf_knapowski_box_location_824 {ρ z : ℂ} (hρ : ρ.re < 1)
    {s : Bool} {i j : ℕ} (h : farBoxIndex824 ρ z = (s,i,j)) :
    (1 - ((i : ℝ) + 2) * (1 - ρ.re) ≤ z.re) ∧
    |z.im - boxHeight824 ρ s j| ≤ (1 - ρ.re) / 2 ∧
    (j : ℝ) * (1 - ρ.re) ≤ |z.im - ρ.im| ∧
    |z.im - ρ.im| < (j + 1 : ℝ) * (1 - ρ.re) ∧
    (0 < i → (i : ℝ) * (1 - ρ.re) ≤ ρ.re - z.re) := by
  have hδ := sub_pos.mpr hρ
  simp only [farBoxIndex824, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  let u := (ρ.re - z.re) / (1 - ρ.re)
  let v := |z.im - ρ.im| / (1 - ρ.re)
  have hx := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one u)
  have hy := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one v)
  have hl := (le_div_iff₀ hδ).mp (Nat.floor_le (show 0 ≤ v by dsimp [v]; positivity))
  refine ⟨by linarith, ?_, hl, hy, ?_⟩
  · unfold boxHeight824
    change (⌊v⌋₊ : ℝ) * (1-ρ.re) ≤ _ at hl
    change |z.im - (ρ.im + (if decide (ρ.im ≤ z.im) then 1 else -1) * ((⌊v⌋₊ : ℝ) + 1/2) * (1-ρ.re))| ≤ _
    generalize (⌊v⌋₊ : ℝ) = J at hl hy ⊢
    by_cases hz : ρ.im ≤ z.im
    · simp only [hz, decide_true, ite_true, one_mul]
      rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hl hy
      rw [abs_le]; constructor <;> nlinarith
    · simp [hz]
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz))] at hl hy
      rw [abs_le]; constructor <;> nlinarith
  · intro hi
    have hu : 0 ≤ u := (Nat.floor_pos.mp hi).trans' zero_le_one
    exact (le_div_iff₀ hδ).mp (Nat.floor_le hu)

/-- LEAF: Knapowski page 173. Class EASY. Control the height logarithm at each square midpoint. -/
theorem leaf_knapowski_box_log_824 {q : ℕ} (hq : 2 ≤ q) (ρ : ℂ) (hlo : 1 / 2 ≤ ρ.re)
    (hhi : ρ.re < 1) (s : Bool) (j : ℕ) :
    Real.log (q * (1 + |boxHeight824 ρ s j|)) ≤
      ((j : ℝ) + 2) * Real.log (q * (1 + |ρ.im|)) := by
  let X : ℝ := q * (1 + |ρ.im|)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hX : 2 ≤ X := by dsimp [X]; nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (abs_nonneg ρ.im)]
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hb : |boxHeight824 ρ s j| ≤ |ρ.im| + ((j : ℝ) + 1 / 2) * (1 - ρ.re) := by
    unfold boxHeight824
    refine (abs_add_le _ _).trans_eq ?_
    simp only [abs_mul, abs_of_nonneg (show 0 ≤ (j : ℝ) + 1 / 2 by linarith),
      abs_of_nonneg (sub_pos.mpr hhi).le]
    cases s <;> norm_num
  have he : q * (1 + |boxHeight824 ρ s j|) ≤ X * ((j : ℝ) + 2) := by
    dsimp [X]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hj (abs_nonneg ρ.im), mul_nonneg hj (show 0 ≤ ρ.re by linarith),
      abs_nonneg ρ.im]
  have hp : (j : ℝ) + 2 ≤ (2 : ℝ) ^ (j+1) := by
    exact_mod_cast Nat.succ_le_of_lt (show j+1 < 2^(j+1) from Nat.lt_two_pow_self)
  have hl := Real.log_le_log (show 0 < (j : ℝ)+2 by positivity) hp
  rw [Real.log_pow] at hl
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ)) hX
  have h := Real.log_le_log (show 0 < (q : ℝ) * (1 + |boxHeight824 ρ s j|) by positivity) he
  rw [Real.log_mul (by linarith : X ≠ 0) (by positivity)] at h
  change _ ≤ ((j : ℝ) + 2) * Real.log X
  push_cast at hl
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (j : ℝ)+1 by positivity)]

/-- LEAF: Knapowski pages 173 and 174. Class MEDIUM. Count zeros in one square using the multiplicity bound of lemma iii. -/
theorem leaf_knapowski_box_mass_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β : ℝ) (ρ : ℂ),
      2 ≤ q → χ ≠ 1 → β < 1 → 1 / 2 ≤ ρ.re → ρ.re < 1 → ∀ s i j (S : Finset ℂ),
      (∀ z ∈ S, z ∈ zerosKnap1129 χ₁ χ β ∧ farBoxIndex824 ρ z = (s,i,j)) →
      ∑ z ∈ S, (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ) ≤
        C * ((i : ℝ)+2) * ((j : ℝ)+2) * (1 + lamKnap1129 q ρ) := by
  obtain ⟨C, hC, hcount⟩ := leaf_knapowski_product_square_824
  refine ⟨C,hC,?_⟩
  intro q _ χ₁ χ β ρ hq hχ hβ hlo hhi s i j S hS
  let δ := 1 - ρ.re
  let ω := ((i : ℝ)+2)*δ/2
  have hδ : 0 < δ := sub_pos.mpr hhi
  have hω : 0 < ω := by dsimp [ω]; positivity
  have h := hcount q χ₁ χ β (boxHeight824 ρ s j) ω hq hχ hβ hω S (by
    intro z hz
    obtain ⟨⟨hβz,hxz,_⟩, hidx⟩ := hS z hz
    obtain ⟨hx, hy, _, _, _⟩ := leaf_knapowski_box_location_824 hhi hidx
    refine ⟨hβz, max_le hxz.le ?_, le_min ?_ ?_⟩
    · dsimp [ω,δ]; linarith
    · dsimp [ω,δ]; nlinarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hδ.le]
    · linarith)
  have hl := leaf_knapowski_box_log_824 hq ρ hlo hhi s j
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q * (1 + |ρ.im|)) := Real.log_nonneg
    (by nlinarith [mul_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q) (abs_nonneg ρ.im)])
  have hpos : 0 ≤ (i+2 : ℝ)*(j+2 : ℝ) * (δ * Real.log (q * (1 + |ρ.im|))) := by positivity
  refine h.trans ?_
  rw [show C * ((i:ℝ)+2) * ((j:ℝ)+2) * (1 + lamKnap1129 q ρ) =
      C * (((i:ℝ)+2) * ((j:ℝ)+2) * (1 + δ * Real.log (q * (1 + |ρ.im|)))) by unfold lamKnap1129; dsimp [δ]; ring]
  apply mul_le_mul_of_nonneg_left _ hC
  have hb := mul_le_mul_of_nonneg_left hl hω.le
  dsimp [ω] at hb ⊢
  nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
    Nat.cast_nonneg i (α := ℝ), Nat.cast_nonneg j (α := ℝ)]

/-- LEAF: Knapowski pages 173 and 174. Class EASY. Raise the left kernel estimate to its rth power. -/
theorem leaf_knapowski_left_power_824 {α δ i J : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (hi : 0 ≤ i) (hJ : 1 ≤ J) {w : ℂ} (hx : w.re ≤ -i * δ) (hd : J * δ ≤ ‖w‖)
    {r : ℕ} (hr : 3 ≤ r) :
    ‖kerKnap1129 (2 * (α / δ)) (α / δ) w‖ ^ r ≤
      Real.exp (-i) / (α ^ r * J ^ 3) := by
  have hj : 0 < J := by linarith
  have ha : 0 < α := by linarith
  have h := pow_le_pow_left₀ (norm_nonneg _) (leaf_knapowski_left_box_824 ha hδ hi hj hx hd) r
  rw [div_pow, mul_pow, ← Real.exp_nat_mul] at h
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have he : (r : ℝ) * (-α * i) ≤ -i := by
    have hh : 1 ≤ (r : ℝ) * α := one_le_mul_of_one_le_of_one_le hr' hα.le
    nlinarith [mul_nonneg hi (sub_nonneg.mpr hh)]
  refine h.trans (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he) (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hr) (by positivity)

/-- LEAF: Knapowski pages 174 and 175. Class MEDIUM. Use the strip or tail estimate on the right. -/
theorem leaf_knapowski_right_power_824 {α δ J c : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hJ : 1 ≤ J) (hc : 0 ≤ c) {w : ℂ} (hx : 0 ≤ w.re) (hx' : w.re ≤ δ)
    (hy : J * δ ≤ |w.im|) {r : ℕ} (hr : 12 ≤ r)
    (hreg : 3 * (α / δ) * w.re * r ≤ c ∨ Real.exp (4 * α) ≤ J) :
    ‖kerKnap1129 (2 * (α / δ)) (α / δ) w‖ ^ r ≤
      Real.exp c / (α ^ r * J ^ 3) := by
  have hB : 0 < α / δ := div_pos hα hδ
  have hj : 0 < J := by linarith
  have he := leaf_knapowski_right_box_824 hB (mul_pos hj hδ) hx le_rfl hy
  have hh : α / δ * (J * δ) = α * J := by field_simp
  rw [hh] at he
  have h := pow_le_pow_left₀ (norm_nonneg _) he r
  rw [div_pow, mul_pow, ← Real.exp_nat_mul] at h
  rcases hreg with hb | hb
  · apply h.trans
    refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (by omega : 3 ≤ r)) (by positivity)
  · have hr' : (12 : ℝ) ≤ r := by exact_mod_cast hr
    have hmul : α / δ * w.re ≤ α := by
      simpa [div_mul_cancel₀ _ hδ.ne'] using mul_le_mul_of_nonneg_left hx' hB.le
    have hh' : (r : ℝ) * (3 * (α / δ) * w.re) ≤ ((r - 3 : ℕ) : ℝ) * (4 * α) := by
      rw [Nat.cast_sub (by omega : 3 ≤ r)]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ r by positivity),
        mul_nonneg hα.le (sub_nonneg.mpr hr')]
    have hpow : Real.exp ((r : ℝ) * (3 * (α / δ) * w.re)) ≤ J ^ (r - 3) := by
      refine (Real.exp_le_exp.mpr hh').trans ?_
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hb _
    have hjr : J ^ r = J ^ (r - 3) * J ^ 3 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity), hjr]
    have hc' : 1 ≤ Real.exp c := Real.one_le_exp hc
    calc
      _ ≤ J ^ (r - 3) * (α ^ r * J ^ 3) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 1 * (α ^ r * (J ^ (r - 3) * J ^ 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc' (by positivity)

/-- LEAF: Knapowski pages 173 to 175. Class MEDIUM. Bound one far coefficient in its indexed box. -/
theorem leaf_knapowski_far_coefficient_824 {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c)
    {ρ z : ℂ} (hlo : 1/2 ≤ ρ.re) (hhi : ρ.re < 1) (hz1 : z.re ≤ 1)
    (hz : z ∉ nearQKnap1129 ρ) {r : ℕ} (hr : 12 ≤ r)
    (hreg : ρ.re ≤ z.re → |z.im-ρ.im| ≤ Real.exp (4*α) →
      3 * (α/(1-ρ.re)) * (z.re-ρ.re) * r ≤ c) :
    let p := farBoxIndex824 ρ z
    ‖aKnap1129 α ρ z‖^r ≤ (Real.exp c / α^r) * Real.exp (-(p.2.1 : ℝ)) /
      max 1 (p.2.2 : ℝ)^3 := by
  intro p
  generalize heidx : p = pp
  obtain ⟨s,i,j⟩ := pp
  let δ := 1 - ρ.re
  let w := z-ρ
  let J : ℝ := max 1 (j : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hhi
  have hJ : 1 ≤ J := le_max_left _ _
  have hb := leaf_knapowski_box_location_824 hhi heidx
  have hy : (j : ℝ)*δ ≤ |w.im| := hb.2.2.1
  have hy' : |w.im| < ((j : ℝ)+1)*δ := hb.2.2.2.1
  have hsep : δ ≤ |w.im| ∨ δ ≤ -w.re := by
    by_contra! h
    apply hz
    change |w.im| ≤ δ ∧ 1 - 2*δ ≤ z.re ∧ z.re ≤ 1
    exact ⟨h.1.le, by dsimp [w,δ] at h ⊢; linarith, hz1⟩
  have hn : δ ≤ ‖w‖ := hsep.elim (fun h => h.trans (Complex.abs_im_le_norm _))
    (fun h => h.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _)))
  have hn' : J*δ ≤ ‖w‖ := by
    rw [show J = max 1 (j:ℝ) from rfl, max_mul_of_nonneg _ _ hδ.le, one_mul]
    exact max_le hn (hy.trans (Complex.abs_im_le_norm _))
  have hne : z ≠ ρ := by
    intro h; apply hz
    subst z
    change |ρ.im-ρ.im| ≤ 1-ρ.re ∧ 1-2*(1-ρ.re) ≤ ρ.re ∧ ρ.re ≤ 1
    exact ⟨by rw [sub_self, abs_zero]; linarith, by linarith, hhi.le⟩
  have hA : 2 * α / (1-ρ.re) = 2 * (α/δ) := by dsimp [δ]; ring
  rw [aKnap1129, if_neg hne, hA]
  change ‖kerKnap1129 (2*(α/δ)) (α/δ) w‖ ^ r ≤ _ * Real.exp (-(i:ℝ)) / J^3
  by_cases hx : w.re ≤ 0
  · have hleft : w.re ≤ -(i:ℝ)*δ := by
      by_cases hi : i = 0
      · simpa [hi] using hx
      · have h := hb.2.2.2.2 (Nat.pos_of_ne_zero hi)
        dsimp [w,δ]; linarith
    have h := leaf_knapowski_left_power_824 hα hδ (Nat.cast_nonneg i) hJ hleft hn' (by omega : 3≤r)
    refine h.trans ?_
    have he : 1 ≤ Real.exp c := Real.one_le_exp hc
    have hp : 0 ≤ Real.exp (-(i:ℝ)) / (α^r * J^3) := by positivity
    calc
      _ ≤ Real.exp c * (Real.exp (-(i:ℝ)) / (α^r * J^3)) := le_mul_of_one_le_left hp he
      _ = _ := by ring
  · have hpos : 0 < w.re := lt_of_not_ge hx
    have hi : i = 0 := by
      by_contra hi
      have h := hb.2.2.2.2 (Nat.pos_of_ne_zero hi)
      have hnn := mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hδ.le
      dsimp [w,δ] at hpos hnn; linarith
    have hym : δ ≤ |w.im| := hsep.resolve_right (by linarith)
    have hyJ : J*δ ≤ |w.im| := by
      rw [show J = max 1 (j : ℝ) from rfl, max_mul_of_nonneg _ _ hδ.le, one_mul]
      exact max_le hym hy
    have hright : w.re ≤ δ := by dsimp [w,δ]; linarith
    have hrgn : 3 * (α / δ) * w.re * r ≤ c ∨ Real.exp (4*α) ≤ J := by
      by_cases ht : |w.im| ≤ Real.exp (4*α)
      · exact Or.inl (hreg (by dsimp [w] at hpos; linarith) ht)
      · apply Or.inr
        have he : 1 ≤ Real.exp (4*α) := Real.one_le_exp (by linarith)
        refine le_trans ?_ (le_max_right 1 (j:ℝ))
        have hhalf : δ ≤ 1/2 := by dsimp [δ]; linarith
        nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sub_nonneg.mpr hhalf)]
    have h := leaf_knapowski_right_power_824 (by linarith : 0 < α) hδ hJ hc hpos.le hright hyJ hr hrgn
    simpa only [hi, Nat.cast_zero, neg_zero, Real.exp_zero, mul_one, div_div] using h

/-- LEAF: Knapowski pages 174 and 175. Class EASY. Sum the geometric series and the reciprocal square series on both sides. -/
theorem leaf_knapowski_box_series_824 :
    Summable (fun p : Bool × ℕ × ℕ => ((p.2.1 : ℝ) + 2) * Real.exp (-(p.2.1 : ℝ)) *
      (((p.2.2 : ℝ) + 2) / max 1 (p.2.2 : ℝ) ^ 3)) := by
  let a := fun i : ℕ => ((i : ℝ) + 2) * Real.exp (-(i : ℝ))
  let b := fun j : ℕ => ((j : ℝ) + 2) / max 1 (j : ℝ) ^ 3
  have he : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; norm_num
  have ha : Summable a := by
    have hh := (summable_pow_mul_geometric_of_norm_lt_one 1 he).add
      ((summable_geometric_of_norm_lt_one he).mul_left 2)
    refine hh.congr (fun i => ?_)
    dsimp [a]
    rw [← Real.exp_nat_mul]
    simp only [pow_one, mul_neg, mul_one]
    ring
  have hb : Summable b := by
    apply (summable_nat_add_iff 1).mp
    have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine (hs.mul_left (3 : ℝ)).of_nonneg_of_le (fun j => by dsimp [b]; positivity) ?_
    intro j
    dsimp [b]
    push_cast
    rw [max_eq_right (by linarith [Nat.cast_nonneg j (α := ℝ)] : 1 ≤ (j : ℝ)+1)]
    have hj : 0 < (j : ℝ)+1 := by positivity
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (sq_nonneg ((j:ℝ)+1))]
  have htwo : Summable (fun ij : ℕ × ℕ => a ij.1 * b ij.2) := by
    apply (summable_prod_of_nonneg (fun ij => by dsimp [a,b]; positivity)).mpr
    refine ⟨fun i => hb.mul_left (a i), ?_⟩
    simp only [tsum_mul_left]
    exact ha.mul_right _
  apply (summable_prod_of_nonneg (fun p => by positivity)).mpr
  exact ⟨fun _ => htwo, (hasSum_fintype _).summable⟩

/-- LEAF: Knapowski pages 173 to 175. Class MEDIUM. Pass from estimates on finite subsets of squares to an absolutely convergent sum. -/
theorem leaf_knapowski_sum_boxes_824 {Z : Set ℂ} (idx : ℂ → Bool × ℕ × ℕ)
    (m k : ℂ → ℝ) (hm : ∀ z, 0 ≤ m z) (hk : ∀ z, 0 ≤ k z)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcount : ∀ s i j (T : Finset ℂ), (∀ z ∈ T, z ∈ Z ∧ idx z = (s,i,j)) →
      ∑ z ∈ T, m z ≤ A * ((i:ℝ)+2) * ((j:ℝ)+2))
    (hpoint : ∀ z ∈ Z, k z ≤ B * Real.exp (-( (idx z).2.1 : ℝ)) / max 1 ((idx z).2.2 : ℝ)^3) :
    Summable (Z.indicator (fun z => m z * k z)) ∧
    ∑' z, Z.indicator (fun z => m z * k z) z ≤ A * B *
      ∑' p : Bool × ℕ × ℕ, ((p.2.1 : ℝ)+2) * Real.exp (-(p.2.1 : ℝ)) *
        (((p.2.2 : ℝ)+2) / max 1 (p.2.2 : ℝ)^3) := by
  classical
  let g := fun p : Bool × ℕ × ℕ => ((p.2.1 : ℝ)+2) * Real.exp (-(p.2.1 : ℝ)) *
    (((p.2.2 : ℝ)+2) / max 1 (p.2.2 : ℝ)^3)
  have hg : ∀ p, 0 ≤ g p := fun p => by dsimp [g]; positivity
  have hnn : 0 ≤ Z.indicator (fun z => m z * k z) := fun z =>
    Set.indicator_nonneg (fun x _ => mul_nonneg (hm x) (hk x)) _
  have hfinite (U : Finset ℂ) : ∑ z ∈ U, Z.indicator (fun z => m z * k z) z ≤ A*B * ∑' p, g p := by
    let S := U.filter (fun z => z ∈ Z)
    have hsum : ∑ z ∈ U, Z.indicator (fun z => m z * k z) z = ∑ z ∈ S, m z * k z := by
      simp [S, Finset.sum_filter, Set.indicator_apply]
    rw [hsum, ← Finset.sum_fiberwise_of_maps_to (fun z _ => Finset.mem_image_of_mem idx (by assumption : z ∈ S)) (fun z => m z * k z)]
    have hf (p : Bool × ℕ × ℕ) :
        ∑ z ∈ S with idx z = p, m z * k z ≤ A*B * g p := by
      obtain ⟨s,i,j⟩ := p
      let T := S.filter (fun z => idx z = (s,i,j))
      have hT (z : ℂ) (hz : z ∈ T) : z ∈ Z ∧ idx z = (s,i,j) := by
        obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hz
        exact ⟨(Finset.mem_filter.mp hs).2, hi⟩
      let v := B * Real.exp (-(i:ℝ)) / max 1 (j:ℝ)^3
      have hv : 0 ≤ v := by dsimp [v]; positivity
      calc
        _ ≤ ∑ z ∈ T, m z * v := Finset.sum_le_sum (fun z hz =>
          mul_le_mul_of_nonneg_left (by simpa only [(hT z hz).2] using hpoint z (hT z hz).1) (hm z))
        _ = (∑ z ∈ T, m z) * v := (Finset.sum_mul _ _ _).symm
        _ ≤ A * ((i:ℝ)+2) * ((j:ℝ)+2) * v :=
          mul_le_mul_of_nonneg_right (hcount s i j T hT) hv
        _ = _ := by dsimp [g,v]; ring
    calc
      _ ≤ ∑ p ∈ S.image idx, A*B*g p := Finset.sum_le_sum fun p _ => hf p
      _ = A*B * ∑ p ∈ S.image idx, g p := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (leaf_knapowski_box_series_824.sum_le_tsum _ (fun p _ => hg p)) (mul_nonneg hA hB)
  exact ⟨summable_of_sum_le hnn hfinite, Real.tsum_le_of_sum_le hnn hfinite⟩

/-- LEAF: Knapowski pages 171 and 174. Class EASY. A zero of the product lies left of one. -/
theorem leaf_knapowski_zero_re_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β : ℝ} (hβ : β < 1) (hχ : χ ≠ 1) {z : ℂ} (hz : z ∈ zerosKnap1129 χ₁ χ β) :
    z.re < 1 := by
  by_contra! h
  have hright : 1 < (z + ((1-β : ℝ) : ℂ)).re := by simp; linarith
  apply mul_ne_zero (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) h) _ hz.2.2
  exact (χ*χ₁).LFunction_ne_zero_of_one_le_re (.inr (by intro he; rw [he, Complex.one_re] at hright; exact lt_irrefl _ hright)) hright.le

/-- LEAF: Knapowski page 174. Class EASY. Bound the exponent on the right strip by seven times the upper power constant. -/
theorem leaf_knapowski_height_exponent_824 {α c x δ L H r : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hL : 0 < L) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hx : x ≤ 1 / (α * L)) (hH : H ≤ 2 * L) (hup : r ≤ c * (δ * H)) :
    3 * (α / δ) * x * r ≤ 7 * c := by
  have hx' := (le_div_iff₀ (mul_pos hα hL)).mp hx
  have h1 : 3 * (α / δ) * x * r ≤ 3 * r / (δ * L) := by
    rw [le_div_iff₀ (mul_pos hδ hL)]
    field_simp [hδ.ne']
    nlinarith [mul_le_mul_of_nonneg_right hx' hr]
  apply h1.trans
  rw [div_le_iff₀ (mul_pos hδ hL)]
  nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg hc hδ.le),
    mul_nonneg (mul_nonneg hc hδ.le) hL.le]

open Real

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Sum the absolute residues in the finite central square and the outer boxes. -/
theorem leaf_knapowski_residue_summable_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hχ : χ ≠ 1) {β α : ℝ} (hβ : β < 1) (hα : 1 < α)
    {ρ : ℂ} (hlo : 1/2 ≤ ρ.re) (hhi : ρ.re < 1) {r : ℕ} (hr : 12 ≤ r) :
    Summable ((zerosKnap1129 χ₁ χ β).indicator (fun z =>
      (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ) * ‖aKnap1129 α ρ z‖^r)) := by
  classical
  obtain ⟨C,hC,hmass⟩ := leaf_knapowski_box_mass_824
  let M := fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ)
  let K := fun z => ‖aKnap1129 α ρ z‖^r
  let Z := zerosKnap1129 χ₁ χ β
  let Q := nearQKnap1129 ρ
  let v := lamKnap1129 q ρ
  have ha : 0 < α := by linarith
  have hδ := sub_pos.mpr hhi
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q * (1 + |ρ.im|)) := Real.log_nonneg
    (by nlinarith [mul_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q) (abs_nonneg ρ.im)])
  have hv : 0 ≤ v := mul_nonneg hδ.le hlog
  have hc : 0 ≤ 3*α*r := by positivity
  have hfar := (leaf_knapowski_sum_boxes_824 (Z := Z \ Q) (farBoxIndex824 ρ) M K
    (fun _ => Nat.cast_nonneg _) (fun _ => by dsimp [K]; positivity)
    (show 0 ≤ C*(1+v) by positivity) (show 0 ≤ Real.exp (3*α*r)/α^r by positivity) (by
      intro s i j T hT
      have H := hmass q χ₁ χ β ρ hq hχ hβ hlo hhi s i j T (fun z hz =>
        ⟨(hT z hz).1.1,(hT z hz).2⟩)
      dsimp only [v,M]; nlinarith only [H]) (by
      intro z hz
      have hzr := leaf_knapowski_zero_re_824 χ₁ χ hβ hχ hz.1
      apply leaf_knapowski_far_coefficient_824 hα hc hlo hhi hzr.le hz.2 hr
      intro _ _
      have hm := mul_le_mul_of_nonneg_left (show z.re-ρ.re ≤ 1-ρ.re by linarith)
        (div_pos ha hδ).le
      rw [div_mul_cancel₀ _ hδ.ne'] at hm
      nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg r : (0:ℝ) ≤ r)])).1
  have hfin := leaf_knapowski_near_finite_824 χ₁ χ hχ hβ ρ
  have hnear : Summable ((Z ∩ Q).indicator (fun z => M z * K z)) :=
    summable_of_hasFiniteSupport (hfin.subset Set.support_indicator_subset)
  refine (hfar.add hnear).congr (fun z => ?_)
  change (Z \ Q).indicator _ z + (Z ∩ Q).indicator _ z = Z.indicator _ z
  by_cases hz : z ∈ Z <;> by_cases hqz : z ∈ Q <;> simp [Set.indicator_apply,hz,hqz,M,K]

/-- LEAF: Knapowski page 173 display 4.2. Class EASY. Majorize the kernel on the shifted line by the Cauchy density. -/
theorem leaf_knapowski_left_majorant_824 {B : ℝ} (hB : 0 < B) {w : ℂ} (hw : w.re ≤ -1)
    {r : ℕ} (hr : 3 ≤ r) :
    ‖kerKnap1129 (2*B) B w‖^r * (1 + |w.im|) ≤
      4 * Real.exp (-(B*r)) / (B^r * (1+w.im^2)) := by
  have h1 : 1 ≤ ‖w‖ := (by linarith : 1 ≤ -w.re).trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  have hwpos : 0 < ‖w‖ := by linarith
  have hK := leaf_knapowski_left_box_824 hB (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤1)
    hwpos (w := w) (by simpa using hw) (by simp)
  simp only [div_one, mul_one] at hK
  have hP := pow_le_pow_left₀ (norm_nonneg _) hK r
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, show (r:ℝ)* -B = -(B*r) by ring] at hP
  have hIm := Complex.abs_im_le_norm w
  have hsq : 1+w.im^2 ≤ 2 * ‖w‖^2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg w.im) hIm 2
    rw [sq_abs] at hs
    nlinarith [sq_nonneg (‖w‖-1)]
  have hfac : (1+|w.im|)*(1+w.im^2) ≤ 4 * ‖w‖^r := by
    calc
      _ ≤ (2*‖w‖)*(2*‖w‖^2) := mul_le_mul (by linarith) hsq (by positivity) (by positivity)
      _ = 4 * ‖w‖ ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hr) (by norm_num)
  refine (mul_le_mul_of_nonneg_right hP (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hfac (mul_nonneg (Real.exp_pos (-(B*r))).le (pow_nonneg hB.le r))]

/-- LEAF: Knapowski page 173 display 4.2. Class EASY. Absorb the logarithmic factor using the lower bound on r. -/
theorem leaf_knapowski_left_absorption_824 {α δ X C : ℝ} (hα : 1 < α) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hX : 1 ≤ X) (hC : 0 ≤ C) (hCX : C ≤ X) {r : ℕ}
    (hr : 12 * (δ * Real.log X) ≤ r) :
    C * Real.log X * Real.exp (-(α/δ*r)) / (α/δ)^r ≤ 1 / α^r := by
  have hxp : 0 < X := by linarith
  have hlog := Real.log_nonneg hX
  have ha : 0 < α := by linarith
  have hB : 0 < α/δ := div_pos ha hd
  have hBr : 2 * Real.log X ≤ α/δ*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hα.le) (Nat.cast_nonneg r : (0:ℝ) ≤ r), mul_nonneg hd.le hlog]
  have hex : Real.exp (-(α/δ*r)) ≤ (X^2)⁻¹ := by
    calc
      _ ≤ Real.exp (-(2*Real.log X)) := Real.exp_le_exp.mpr (neg_le_neg hBr)
      _ = _ := by rw [Real.exp_neg, show 2*Real.log X = Real.log (X^2) by simp [Real.log_pow], Real.exp_log (by positivity)]
  have hp : C * Real.log X * Real.exp (-(α/δ*r)) ≤ 1 := by
    have hu : C * Real.log X ≤ X^2 := by
      simpa [pow_two] using mul_le_mul hCX (Real.log_le_self hxp.le) hlog hxp.le
    simpa [(by positivity : X^2 ≠ 0)] using mul_le_mul hu hex (Real.exp_pos _).le (sq_nonneg X)
  have hal : α ≤ α/δ := by rw [le_div_iff₀ hd]; exact mul_le_of_le_one_right ha.le hd1
  exact div_le_div₀ zero_le_one hp (pow_pos ha _) (pow_le_pow_left₀ ha.le hal r)

/-- LEAF: Knapowski pages 172 and 173 display 4.2. Class EASY. Bound one omitted Euler factor. -/
theorem leaf_knapowski_left_euler_factor_824 {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) {s : ℂ} (hs : s.re ≤ -1/4) :
    let e := fun z : ℂ => 1 - χ (p : ZMod q) * (p : ℂ)^(-z)
    e s ≠ 0 ∧ ‖logDeriv e s‖ ≤
      ((2 : ℝ)^(1/4 : ℝ) / ((2 : ℝ)^(1/4 : ℝ)-1)) * Real.log p := by
  intro e
  let a := χ (p : ZMod q)
  let u := a * (p : ℂ)^(-s)
  let L := (2 : ℝ)^(1/4 : ℝ)
  have hL : 1 < L := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  by_cases hu : IsUnit (p : ZMod q)
  · have ha : ‖a‖ = 1 := χ.unit_norm_eq_one hu.unit
    have hn : L ≤ ‖u‖ := by
      dsimp only [u]
      rw [norm_mul, ha, one_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      exact (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num : (0:ℝ) ≤ 1/4)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hden : ‖u‖ - 1 ≤ ‖1-u‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le u (1 : ℂ)
    have hpos : 0 < ‖1-u‖ := by linarith
    refine ⟨norm_pos_iff.mp hpos, ?_⟩
    have hd : HasDerivAt e (u * Complex.log p) s := by
      have h := ((((hasDerivAt_id s).neg).const_cpow (c := (p : ℂ))
        (Or.inl (by exact_mod_cast hp.ne_zero))).const_mul a).const_sub 1
      convert h using 1
      · rfl
      · dsimp [u]; ring
    rw [logDeriv_apply, hd.deriv, norm_div, norm_mul, ← Complex.natCast_log,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
    change ‖u‖ * Real.log p / ‖1-u‖ ≤ L/(L-1) * Real.log p
    rw [div_le_iff₀ hpos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have hb : ‖u‖ * (L-1) ≤ L * ‖1-u‖ := by nlinarith [mul_le_mul_of_nonneg_left hden (by linarith : 0 ≤ L)]
    nlinarith only [mul_le_mul_of_nonneg_right hb hlog]
  · have h0 := χ.map_nonunit hu
    have he : e = fun _ => (1:ℂ) := by funext z; simp [e,h0]
    rw [he]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, logDeriv_const, Pi.zero_apply, norm_zero, true_and]
    exact mul_nonneg (div_nonneg (by linarith : 0 ≤ L) (by linarith : 0 ≤ L-1)) hlog

/-- LEAF: Knapowski pages 172 and 173 display 4.2. Class EASY. Sum the Euler factor bounds over primes dividing the modulus. -/
theorem leaf_knapowski_left_euler_product_824 {q k : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ k) {s : ℂ} (hs : s.re ≤ -1/4) :
    let E := fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - χ (p : ZMod k) * (p : ℂ)^(-z))
    E s ≠ 0 ∧ ‖logDeriv E s‖ ≤
      ((2 : ℝ)^(1/4 : ℝ) / ((2 : ℝ)^(1/4 : ℝ)-1)) * Real.log q := by
  intro E
  let L := (2 : ℝ)^(1/4 : ℝ)
  have hL : 1 < L := Real.one_lt_rpow (by norm_num) (by norm_num)
  let e := fun p : ℕ => fun z : ℂ => 1 - χ (p : ZMod k) * (p : ℂ)^(-z)
  have hn (p : ℕ) (hp : p ∈ q.primeFactors) := leaf_knapowski_left_euler_factor_824 χ
    (Nat.prime_of_mem_primeFactors hp) hs
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun p hp => (hn p hp).1), ?_⟩
  change ‖logDeriv (fun z => ∏ p ∈ q.primeFactors, e p z) s‖ ≤ _
  rw [logDeriv_fun_prod (fun p hp => (hn p hp).1) (fun p hp => by
    dsimp [e]; have hps := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun p hp => (hn p hp).2)).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ L/(L-1) by apply div_nonneg <;> linarith)
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (NeZero.pos q) q.prod_primeFactors_dvd

/-- LEAF: Knapowski pages 172 and 173 display 4.2. Class MEDIUM. Control low heights by compactness on both parity strips. -/
theorem leaf_knapowski_left_gamma_824 : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (z : ℂ),
      (z.re ∈ Set.Icc (-1/2 : ℝ) (-1/4) ∨ z.re ∈ Set.Icc (5/4 : ℝ) (3/2)) →
        ‖logDeriv (DirichletCharacter.gammaFactor χ) z‖ ≤ A * Real.log (|z.im|+2) := by
  let K := Complex.reProdIm (Set.Icc (-1/2 : ℝ) (-1/4) ∪ Set.Icc (1/2 : ℝ) 3) (Set.Icc (-2 : ℝ) 2)
  have hK : IsCompact K := (isCompact_Icc.union isCompact_Icc).reProdIm isCompact_Icc
  have hn (w : ℂ) (hw : w ∈ K) : Complex.Gammaℝ w ≠ 0 := by
    intro h
    obtain ⟨n, he⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    have hneg := congrArg Complex.re he
    simp at hneg
    rcases hw.1 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · cases n with
      | zero => norm_num at hneg; linarith
      | succ n => push_cast at hneg; linarith [Nat.cast_nonneg n (α := ℝ)]
    · linarith [Nat.cast_nonneg n (α := ℝ)]
  have ha (w : ℂ) (hw : w ∈ K) : AnalyticAt ℂ Complex.Gammaℝ w := by
    convert (Complex.differentiable_Gammaℝ_inv.analyticAt w).inv (inv_ne_zero (hn w hw)) using 1
    ext x
    simp
  have hcont : ContinuousOn (fun w : ℂ => ‖logDeriv Complex.Gammaℝ w‖) K := by
    intro w hw
    exact (((ha w hw).deriv.continuousAt.div (ha w hw).continuousAt (hn w hw)).norm).continuousWithinAt
  obtain ⟨M,hM⟩ := hK.bddAbove_image hcont
  obtain ⟨B,hB,hhi⟩ := LeanLab.Linnik.ExplicitFormula.logDeriv_gf_strip
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B + C / Real.log 2, by positivity, ?_⟩
  intro q χ z hz
  have ht : Real.log 2 ≤ Real.log (|z.im|+2) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg z.im])
  by_cases ht2 : 2 ≤ |z.im|
  · have hh := hhi q χ z.re z.im (by rcases hz with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩) ht2
    rw [Complex.re_add_im] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [div_nonneg hC hl.le]) (hl.le.trans ht))
  · obtain ⟨a,ha1,hgf⟩ : ∃ a : ℕ, a ≤ 1 ∧ DirichletCharacter.gammaFactor χ = fun w => Complex.Gammaℝ (w+a) := by
      rcases χ.even_or_odd with he | ho
      · exact ⟨0, by norm_num, funext fun _ => by rw [he.gammaFactor_def]; simp⟩
      · exact ⟨1, le_rfl, funext fun _ => by rw [ho.gammaFactor_def]; simp⟩
    have hw : z+a ∈ K := by
      refine ⟨?_, ?_⟩
      · change (z+(a:ℂ)).re ∈ Set.Icc (-1/2 : ℝ) (-1/4) ∪ Set.Icc (1/2 : ℝ) 3
        simp only [Complex.add_re, Complex.natCast_re, Set.mem_union, Set.mem_Icc]
        interval_cases a <;> norm_num <;> rcases hz with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> first | left; constructor <;> linarith | right; constructor <;> linarith
      · change (z+(a:ℂ)).im ∈ Set.Icc (-2 : ℝ) 2
        simp only [Complex.add_im, Complex.natCast_im, add_zero]
        exact ⟨by linarith [(abs_le.mp (le_of_not_ge ht2)).1], by linarith [(abs_le.mp (le_of_not_ge ht2)).2]⟩
    have he : logDeriv (DirichletCharacter.gammaFactor χ) z = logDeriv Complex.Gammaℝ (z+a) := by
      rw [hgf]
      change logDeriv (Complex.Gammaℝ ∘ fun w : ℂ => w+a) z = _
      rw [logDeriv_comp (g := fun w : ℂ => w+a) (ha _ hw).differentiableAt
        (differentiableAt_id.add_const _)]
      simp
    rw [he]
    have hu : ‖logDeriv Complex.Gammaℝ (z+a)‖ ≤ M := hM (Set.mem_image_of_mem _ hw)
    have hscale : C ≤ C / Real.log 2 * Real.log (|z.im|+2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl]
      exact mul_le_mul_of_nonneg_left ht hC
    nlinarith [hu.trans (le_max_right 0 M), mul_nonneg hB (hl.le.trans ht)]

/-- LEAF: Knapowski pages 172 and 173 display 4.2. Class MEDIUM. Reflect the primitive logarithmic derivative using the functional equation. -/
theorem leaf_knapowski_primitive_left_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ z : ℂ,
      -1/2 ≤ z.re → z.re ≤ -1/4 → z.im ≠ 0 → χ.LFunction z ≠ 0 ∧
      ‖logDeriv χ.LFunction z‖ ≤ C * Real.log (q*(|z.im|+2)) := by
  obtain ⟨A,hA,hgamma⟩ := leaf_knapowski_left_gamma_824
  obtain ⟨D,hD,hseries⟩ := LeanLab.Linnik.Decomp1532b2.norm_logDeriv_right_halfplane
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1+2*A+(4+D)/Real.log 2, by positivity, ?_⟩
  intro q _ χ hp z hlo hhi him
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hr : 1 < (1-z).re := by simp; linarith
  have hn : 1-z ≠ 1 := by intro he; rw [he,Complex.one_re] at hr; exact lt_irrefl _ hr
  have hf := LeanLab.Linnik.ExplicitFormula.logDeriv_fe_strip hp (by linarith : z.re ≤ 1/2)
    him ((χ⁻¹).LFunction_ne_zero_of_one_le_re (.inr hn) hr.le)
  refine ⟨hf.1, ?_⟩
  have hg := hgamma q χ z (Or.inl ⟨hlo,hhi⟩)
  have hg' := hgamma q χ⁻¹ (1-z) (Or.inr (by simp only [Complex.sub_re, Complex.one_re]; exact ⟨by linarith, by linarith⟩))
  simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hg'
  have hh := hseries q χ⁻¹ (-z.im) (-z.re) ⟨by linarith, by linarith⟩
  have he : 1 + ((-z.re : ℝ) : ℂ) + Complex.I*((-z.im : ℝ) : ℂ) = 1-z := by
    apply Complex.ext <;> simp [sub_eq_add_neg]
  rw [he] at hh
  have hrec : 1 / (-z.re) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have ht : 2 ≤ |z.im|+2 := by linarith [abs_nonneg z.im]
  let H := Real.log (q*(|z.im|+2))
  have hq : Real.log q ≤ H := Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) (by linarith))
  have htH : Real.log (|z.im|+2) ≤ H := Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hq1)
  have hH := (Real.log_le_log (by norm_num) ht).trans htH
  have hab : 4+D ≤ (4+D)/Real.log 2 * H := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hH (by linarith)
  rw [logDeriv_apply, hf.2]
  have tri (a b c d : ℂ) : ‖a-b-c-d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := by
    linarith [norm_sub_le (a-b-c) d, norm_sub_le (a-b) c, norm_sub_le a b]
  refine (tri _ _ _ _).trans ?_
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hq1)]
  change _ ≤ (1+2*A+(4+D)/Real.log 2)*H
  nlinarith [mul_le_mul_of_nonneg_left htH hA]

/-- LEAF: Knapowski pages 172 and 173 display 4.2. Class EASY. Restore the omitted Euler product to pass to arbitrary characters. -/
theorem leaf_knapowski_character_left_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      -1/2 ≤ z.re → z.re ≤ -1/4 → z.im ≠ 0 → χ.LFunction z ≠ 0 ∧
      ‖logDeriv χ.LFunction z‖ ≤ C * Real.log (q*(|z.im|+2)) := by
  obtain ⟨C,hC,hp⟩ := leaf_knapowski_primitive_left_824
  let L := (2:ℝ)^(1/4 : ℝ)
  have hL : 1 < L := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hD : 0 ≤ L/(L-1) := div_nonneg (by linarith) (by linarith)
  refine ⟨C+L/(L-1), by linarith, ?_⟩
  intro q _ χ z hlo hhi him
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  let E := fun s : ℂ => ∏ p ∈ q.primeFactors, (1-ψ (p : ZMod χ.conductor)*(p:ℂ)^(-s))
  have hprim := hp χ.conductor ψ χ.primitiveCharacter_isPrimitive z hlo hhi him
  have hE := leaf_knapowski_left_euler_product_824 (q := q) ψ hhi
  have hz : z ≠ 1 := by intro h; simp [h] at him
  have he : χ.LFunction =ᶠ[nhds z] ψ.LFunction * E := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    simpa only [ψ,E,Pi.mul_apply,DirichletCharacter.changeLevel_primitiveCharacter] using
      DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (s := w) (.inr hw)
  have hEa : AnalyticAt ℂ E z := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hps := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  refine ⟨he.eq_of_nhds.trans_ne (mul_ne_zero hprim.1 hE.1), ?_⟩
  rw [(logDeriv_congr_nhds he).eq_of_nhds, logDeriv_mul z hprim.1 hE.1 (ψ.differentiableAt_LFunction _ (.inl hz)) hEa.differentiableAt]
  refine (norm_add_le _ _).trans ?_
  have hqp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcp : (0:ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have ht : 1 ≤ |z.im|+2 := by linarith [abs_nonneg z.im]
  have hcq : (χ.conductor:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  rw [add_mul]
  exact add_le_add (hprim.2.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_right hcq (by linarith))) hC)) (hE.2.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hqp (le_mul_of_one_le_right hqp.le ht)) hD))

/-- LEAF: Knapowski pages 172 and 173 display 4.2. Class EASY. Add the two logarithmic derivatives on the shifted line. -/
theorem leaf_knapowski_product_left_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β : ℝ) (z : ℂ),
      3/4 ≤ β → β < 1 → z.re = -1/2 → z.im ≠ 0 →
      ‖logDeriv (fKnap1129 χ₁ χ (1-β)) z‖ ≤ C * Real.log (q*(|z.im|+2)) := by
  obtain ⟨A,hA,hh⟩ := leaf_knapowski_character_left_824
  refine ⟨2*A, by positivity, ?_⟩
  intro q _ χ₁ χ β z hlo hhi hx him
  let d : ℂ := ((1-β : ℝ) : ℂ)
  have h1 := hh q χ z (by linarith) (by linarith) him
  have hre : (z+d).re = z.re+(1-β) := by simp [d]
  have him' : (z+d).im = z.im := by simp [d]
  have h2 := hh q (χ*χ₁) (z+d) (by linarith) (by linarith) (by rwa [him'])
  rw [him'] at h2
  have hz : z ≠ 1 := by intro e; simp [e] at him
  have hz' : z+d ≠ 1 := by intro e; rw [e,Complex.one_re] at hre; linarith
  have hd := (χ*χ₁).differentiableAt_LFunction _ (.inl hz')
  have ht : DifferentiableAt ℂ (fun z : ℂ => z+d) z := differentiableAt_id.add_const _
  change ‖logDeriv (χ.LFunction * ((χ*χ₁).LFunction ∘ fun s : ℂ => s+d)) z‖ ≤ _
  rw [logDeriv_mul (f := χ.LFunction) (g := (χ*χ₁).LFunction ∘ fun s : ℂ => s+d) z h1.1 h2.1 (χ.differentiableAt_LFunction _ (.inl hz)) (hd.comp z ht),
    logDeriv_comp (f := (χ*χ₁).LFunction) (g := fun s : ℂ => s+d) hd ht]
  have hder : deriv (fun s : ℂ => s+d) z = 1 := ((hasDerivAt_id' z).add_const d).deriv
  rw [hder, mul_one]
  exact (norm_add_le _ _).trans (by linarith [h1.2,h2.2])

/-- LEAF: Knapowski page 173 display 4.2. Class EASY. Bound the translated height logarithm. -/
theorem leaf_knapowski_line_height_log_824 {q : ℕ} [NeZero q] (γ t : ℝ)
    (hx : 1 ≤ Real.log (q*(1+|γ|))) :
    Real.log (q*(|γ+t|+2)) ≤ 2 * Real.log (q*(1+|γ|)) * (1+|t|) := by
  let X : ℝ := q*(1+|γ|)
  have hqp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hX : 0 < X := by dsimp [X]; positivity
  have hprod : q*(|γ+t|+2) ≤ X*(2+|t|) := by
    dsimp [X]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_add_le γ t, mul_nonneg (abs_nonneg γ) (abs_nonneg t), abs_nonneg γ]) hqp.le
  have hh := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul hX.ne' (by positivity)] at hh
  change 1 ≤ Real.log X at hx
  change _ ≤ 2 * Real.log X * (1+|t|)
  nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2+|t|),
    mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg t), abs_nonneg t]

/-- Knapowski page 172 display 4.1, the meromorphic integrand in the zero variable. -/
noncomputable def weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ :=
  aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z

/-- LEAF: Knapowski page 172 display 4.1. Class EASY. Multiply and differentiate meromorphic functions. -/
theorem leaf_knapowski_weighted_mero_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β : ℝ) {α : ℝ} (hα : 0 < α) {ρ : ℂ} (hρ : ρ.re < 1) (r : ℕ) :
    Meromorphic (fKnap1129 χ₁ χ (1-β)) ∧ Meromorphic (weightedLog824 χ₁ χ β α ρ r) := by
  let f := fKnap1129 χ₁ χ (1-β)
  have hf : Meromorphic f := fun z =>
    (LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction χ z).mul
      (meromorphicAt_comp_add_const_iff_meromorphicAt.mpr
        (LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction (χ*χ₁) (z+((1-β:ℝ):ℂ))))
  refine ⟨hf,fun z => ((leaf_knapowski_coefficient_entire_824 hα hρ).analyticAt z).pow r |>.meromorphicAt.mul
    ((hf z).deriv.div (hf z))⟩

/-- LEAF: Knapowski page 172 display 4.1. Class EASY. Translate a vertical line into the zero variable. -/
theorem leaf_knapowski_vertical_param_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    weightedLog824 χ₁ χ β α ρ r ((ρ.re+x : ℝ)+(ρ.im+t : ℝ)*Complex.I) =
      let w : ℂ := (x:ℂ)+t*Complex.I
      kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r *
        logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w) := by
  let w : ℂ := (x:ℂ)+t*Complex.I
  have he : (((ρ.re+x : ℝ):ℂ)+(ρ.im+t : ℝ)*Complex.I) = ρ+w := by
    apply Complex.ext <;> simp [w]
  have hn : ρ+w ≠ ρ := by
    intro e
    have h := congrArg Complex.re e
    simp [w] at h
    exact hx h
  rw [he,weightedLog824,aKnap1129,if_neg hn,add_sub_cancel_left]

/-- Knapowski pages 172 and 173, the normalized integral on the new vertical line in display 4.1. -/
noncomputable def leftIntegral824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    let w : ℂ := ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
    kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w)

/-- LEAF: Knapowski page 173 display 4.2. Class MEDIUM. Integrate the Cauchy majorant and absorb its constant. -/
theorem leaf_knapowski_left_small_824 : ∃ K : ℝ,
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β α : ℝ) (ρ : ℂ) (r : ℕ),
      K ≤ (q:ℝ) → 3/4 ≤ β → β < 1 → 1 < α → 1/2 ≤ ρ.re → ρ.re < 1 →
      12 ≤ r → 12 * lamKnap1129 q ρ ≤ r →
      Integrable (fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((-1/2:ℝ)+t*Complex.I)) ∧
        ‖leftIntegral824 χ₁ χ β α ρ r‖ ≤ 1/α^r := by
  obtain ⟨C,hC,hh⟩ := leaf_knapowski_product_left_824
  refine ⟨max (Real.exp 1) (4*C), ?_⟩
  intro q _ χ₁ χ β α ρ r hK hβ hβ' hα hlo hhi hr hr'
  let δ := 1-ρ.re
  let B := α/δ
  let X : ℝ := q*(1+|ρ.im|)
  have ha : 0 < α := by linarith
  have hd : 0 < δ := sub_pos.mpr hhi
  have hB : 0 < B := div_pos ha hd
  have hqx : (q:ℝ) ≤ X := le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg ρ.im])
  have he : Real.exp 1 ≤ X := ((le_max_left _ _).trans hK).trans hqx
  have hx : 1 ≤ Real.log X := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).mpr he
  let D := 8*C*Real.log X*Real.exp (-(B*r))/B^r
  let w := fun t : ℝ => ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
  let F := fun t : ℝ => kerKnap1129 (2*B) B (w t)^r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w t)
  have hbound : ∀ᵐ t : ℝ, ‖F t‖ ≤ D*(1+t^2)⁻¹ := by
    have hne : ∀ᵐ t : ℝ, t ≠ -ρ.im := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht
    have hwr : (w t).re = -1/2-ρ.re := by simp [w]
    have hwi : (w t).im = t := by simp [w]
    have hir : (ρ+w t).re = -1/2 := by rw [Complex.add_re,hwr]; ring
    have hii : (ρ+w t).im = ρ.im+t := by rw [Complex.add_im,hwi]
    have hlog := hh q χ₁ χ β _ hβ hβ' hir (by rw [hii]; intro he; apply ht; linarith)
    rw [hii] at hlog
    have H := hlog.trans (mul_le_mul_of_nonneg_left (leaf_knapowski_line_height_log_824 ρ.im t hx) hC)
    have hn := leaf_knapowski_left_majorant_824 hB (w := w t) (by linarith) (by omega : 3 ≤ r)
    rw [hwi] at hn
    dsimp only [F]; rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖kerKnap1129 (2*B) B (w t)‖^r * (C*(2*Real.log X*(1+|t|))) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _ = (2*C*Real.log X) * (‖kerKnap1129 (2*B) B (w t)‖^r * (1+|t|)) := by ring
      _ ≤ (2*C*Real.log X) * (4 * Real.exp (-(B*r)) / (B^r * (1+t^2))) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by dsimp [D]; field_simp [hB.ne', show 1+t^2 ≠ 0 by positivity] <;> ring
  have hA : 2*α/(1-ρ.re) = 2*B := by dsimp [B,δ]; ring
  let u := fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((-1/2:ℝ)+t*Complex.I)
  have hu : Measurable u := (leaf_knapowski_weighted_mero_824 χ₁ χ β ha hhi r).2.measurable.comp (by fun_prop)
  constructor
  · apply ((measurePreserving_add_left volume ρ.im).integrable_comp hu.aestronglyMeasurable).mp
    refine (integrable_inv_one_add_sq.const_mul D).mono' ((hu.comp (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [hbound] with t ht
    have e := leaf_knapowski_vertical_param_824 χ₁ χ β α ρ r (x := -1/2-ρ.re) (by linarith) t
    rw [show ρ.re+(-1/2-ρ.re)=-1/2 by ring,hA] at e
    change ‖u (ρ.im+t)‖ ≤ _
    exact (congrArg norm e).le.trans ht
  have hi := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul D) hbound
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hi
  unfold leftIntegral824
  rw [hA]
  change ‖(((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, F t‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  have hpi := Real.pi_pos
  rw [show (2*Real.pi)⁻¹*(D*Real.pi) = 4*C*Real.log X*Real.exp (-(B*r))/B^r by dsimp [D]; field_simp; ring]
  apply leaf_knapowski_left_absorption_824 hα hd (by dsimp [δ]; linarith)
    (Real.one_le_exp (by norm_num : (0:ℝ)≤1) |>.trans he) (by positivity) (((le_max_right _ _).trans hK).trans hqx) hr'

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class EASY. Read the order from the regularized principal L function. -/
theorem leaf_knapowski_principal_pole_824 {q : ℕ} [NeZero q] :
    meromorphicOrderAt (1 : DirichletCharacter ℂ q).LFunction 1 = -1 := by
  apply (meromorphicOrderAt_eq_int_iff (n := -1) (LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction (1 : DirichletCharacter ℂ q) 1)).2
  refine ⟨DirichletCharacter.LFunctionTrivChar₁ q, (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).analyticAt 1,
    DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 1 := hz
  simp [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hn, Algebra.smul_def,
    sub_ne_zero.mpr hn, ← mul_assoc]

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Cancel the exceptional zero against the translated principal pole. -/
theorem leaf_knapowski_exceptional_order_824 : ∃ b : ℝ, 0 < b ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β : ℝ), 2 ≤ q →
      1-b/Real.log q < β → β < 1 → χ₁ ≠ 1 → χ₁*χ₁ = 1 → χ₁.LFunction (β : ℂ) = 0 →
      χ ≠ 1 → meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β : ℂ) = 0 := by
  obtain ⟨b,hb,hsimple⟩ := LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129.simple_exceptional_zero1129
  obtain ⟨c,c',hc,hc',hreg⟩ := LeanLab.PNTPort.DirichletZF.zero_free_region_real
  obtain ⟨K,hK,hBt⟩ := LeanLab.Linnik.ExplicitFormula.page_log_Bt_le
  refine ⟨min b (c/K), lt_min hb (by positivity), ?_⟩
  intro q _ χ₁ χ β hq hβ h1 hχ₁ hquad hz hχ
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  let d : ℂ := ((1-β : ℝ) : ℂ)
  have ht : (β:ℂ)+d=1 := by dsimp [d]; push_cast; ring
  have hne : (β:ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have hm := LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction χ (β:ℂ)
  have hm' := LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction (χ*χ₁) ((β:ℂ)+d)
  change meromorphicOrderAt (χ.LFunction * ((χ*χ₁).LFunction ∘ (·+d))) (β:ℂ) = 0
  rw [meromorphicOrderAt_mul hm (meromorphicAt_comp_add_const_iff_meromorphicAt.mpr hm'),
    meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, ht]
  by_cases he : χ = χ₁
  · subst χ
    have hbound := div_le_div_of_nonneg_right (min_le_left b (c/K)) hlog.le
    have hm := hsimple q hq' q inferInstance χ₁ β le_rfl hχ₁ (by linarith) h1 hz
    rw [hquad, LeanLab.Linnik.ExplicitFormula.order_LFunction_of_ne_one χ₁ hne, hm,
      leaf_knapowski_principal_pole_824]
    norm_num
  · have hp : χ*χ₁ ≠ 1 := by
      intro h
      apply he
      calc χ = χ*(χ₁*χ₁) := by rw [hquad,mul_one]
           _ = χ₁ := by rw [← mul_assoc,h,one_mul]
    have hBt' := hBt (q := q) (T := q) (t := 0) hq' le_rfl (by simp)
    have hBtpos : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) :=
      Real.log_pos (LeanLab.PNTPort.DirichletZF.one_lt_Bt 0)
    have hbq := div_le_div_of_nonneg_right (min_le_right b (c/K)) hlog.le
    have hdiv := div_le_div_of_nonneg_left hc.le hBtpos hBt'
    have heq : c/K/Real.log q = c/(K*Real.log q) := by ring
    have hre : 1-c/Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) ≤ (β:ℂ).re := by
      rw [Complex.ofReal_re]; linarith
    have him : |(β:ℂ).im| ≤ c'/Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) := by
      simp only [Complex.ofReal_im,abs_zero]; positivity
    have hn : χ.LFunction (β:ℂ) ≠ 0 := fun hz' => he ((hreg q χ hχ).2 χ₁ hχ₁ _ _ hz' hz hre him hre him).1
    have hn' := (χ*χ₁).LFunction_ne_zero_of_one_le_re (.inl hp) (by simp : 1 ≤ (1:ℂ).re)
    have a := (DirichletCharacter.differentiable_LFunction hχ).analyticAt (β:ℂ)
    have a' := (DirichletCharacter.differentiable_LFunction hp).analyticAt 1
    rw [a.meromorphicOrderAt_eq,a.analyticOrderAt_eq_zero.mpr hn,
      a'.meromorphicOrderAt_eq,a'.analyticOrderAt_eq_zero.mpr hn']
    simp

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class EASY. Exclude zeros on the left boundary including the real axis. -/
theorem leaf_knapowski_left_nonzero_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hlo : -1/2 ≤ z.re) (hhi : z.re ≤ -1/4) : χ.LFunction z ≠ 0 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hprim : ψ.LFunction z ≠ 0 := by
    intro hz
    have e := LeanLab.Linnik.ExplicitFormula.zero_left_strip χ.primitiveCharacter_isPrimitive hz hlo (by linarith)
    simp [e] at hhi
    norm_num at hhi
  have hz1 : z ≠ 1 := by intro h; norm_num [h] at hhi
  have he := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (s := z) (.inr hz1)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at he
  exact he.trans_ne (mul_ne_zero hprim (leaf_knapowski_left_euler_product_824 (q := q) ψ hhi).1)

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class EASY. Identify the signed orders with the multiplicities in the contour sum. -/
theorem leaf_knapowski_strip_order_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β : ℝ} (hχ : χ ≠ 1) (hβ : 3/4 ≤ β) (hβ' : β < 1)
    (he : meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β:ℂ) = 0)
    (z : ℂ) (hz : -1/2 ≤ z.re) :
    meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) z =
      (((zerosKnap1129 χ₁ χ β).indicator (fun w => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) w : ℤ)) z : ℤ) : WithTop ℤ) := by
  classical
  let f := fKnap1129 χ₁ χ (1-β)
  by_cases e : z = (β : ℂ)
  · subst z; simpa [zerosKnap1129] using he
  let d : ℂ := ((1-β:ℝ):ℂ)
  have hd : z+d ≠ 1 := by intro h; apply e; dsimp [d] at h; push_cast at h; linear_combination h
  have a : AnalyticAt ℂ f z := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z).mul
    ((LeanLab.Linnik.ExplicitFormula.analyticAt_LFunction (χ*χ₁) (.inl hd)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
  by_cases h0 : f z = 0
  · have hh : -1/2 < z.re := by
      apply lt_of_le_of_ne hz
      intro hx
      have hz1 := leaf_knapowski_left_nonzero_824 χ hz (by linarith)
      have hre : (z+d).re = z.re+(1-β) := by simp [d]
      exact (mul_ne_zero hz1 (leaf_knapowski_left_nonzero_824 (χ*χ₁) (by linarith) (by linarith))) h0
    have hm : z ∈ zerosKnap1129 χ₁ χ β := ⟨e,hh,h0⟩
    have hn := leaf_knapowski_zero_order_824 χ₁ χ hχ hβ' e h0
    change 1 ≤ (analyticOrderAt f z).toNat at hn
    have ht : analyticOrderAt f z ≠ ⊤ := by intro h; simp [h] at hn
    rw [Set.indicator_of_mem hm]
    change meromorphicOrderAt f z = _
    rw [a.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt ht]
    simp [f]
  · have hm : z ∉ zerosKnap1129 χ₁ χ β := fun h => h0 h.2.2
    rw [Set.indicator_of_notMem hm]
    change meromorphicOrderAt f z = _
    simp [a.meromorphicOrderAt_eq,a.analyticOrderAt_eq_zero.mpr h0]

/-- Knapowski page 172, remove the principal pole before choosing the horizontal sides in display 4.1. -/
noncomputable def regularChar824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Bound the regularized character function on each high disc. -/
theorem leaf_knapowski_disc_growth_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (regularChar824 χ) ∧ ∃ a C : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < C ∧
      ∀ t : ℝ, 10 ≤ |t| →
        let c := (3:ℂ)/2 + Complex.I*t
        a ≤ ‖regularChar824 χ c‖ ∧
          ∀ z : ℂ, ‖z-c‖ ≤ 5 → ‖regularChar824 χ z‖ ≤ Real.exp (C*(1+|t|)) := by
  classical
  constructor
  · by_cases h : χ = 1
    · simpa [regularChar824,h] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
    · simpa [regularChar824,h] using DirichletCharacter.differentiable_LFunction h
  obtain ⟨E,G,B,hE,hG,hB,hh⟩ := LeanLab.BHP1997.FiniteOrderPortS64.LFunction_bound_high (δ := 6) (by norm_num) χ
  let A := max 1 (E*G)
  have hA : 1 ≤ A := le_max_left _ _
  open LeanLab.PNTPort.DirichletZF in
  refine ⟨min 1 (1/Z), Real.log A+6*B+12, lt_min one_pos (by have := Z_pos; positivity),
    min_le_left _ _, by have := Real.log_nonneg hA; linarith, ?_⟩
  intro t ht c
  have hr : c.re = 3/2 := by simp [c]
  have hi : c.im = t := by simp [c]
  have hl := LeanLab.PNTPort.DirichletZF.norm_LFunction_ge χ t
  change _ ≤ ‖χ.LFunction c‖ at hl
  have hc : c ≠ 1 := by intro h; norm_num [h] at hr
  constructor
  · apply (min_le_right _ _).trans
    by_cases h : χ = 1
    · subst χ
      rw [regularChar824, if_pos rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hc,norm_mul]
      exact hl.trans (le_mul_of_one_le_left (norm_nonneg _) (by
        have := Complex.abs_im_le_norm (c-1); simp [hi] at this; linarith))
    · simpa [regularChar824,h] using hl
  · intro z hz
    have hre := Complex.abs_re_le_norm (z-c)
    have him := Complex.abs_im_le_norm (z-c)
    rw [Complex.sub_re,hr] at hre
    rw [Complex.sub_im,hi] at him
    have h1 := abs_le.mp (hre.trans hz)
    have hu : |z.im| ≤ |t|+5 := by linarith [abs_abs_sub_abs_le z.im t, abs_le.mp (abs_abs_sub_abs_le z.im t)]
    have hd : 1 ≤ |z.im| := by linarith [(abs_le.mp (abs_abs_sub_abs_le z.im t)).1]
    have hz1 : z ≠ 1 := by intro h; norm_num [h] at hd
    have hL := hh z (by linarith) (by linarith) hd
    have hp : ‖z-1‖ ≤ 12+|t| := by
      have h := Complex.norm_le_abs_re_add_abs_im (z-1)
      simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at h
      have hw : |z.re-1| ≤ 7 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith [abs_nonneg t]
    have hw : ‖regularChar824 χ z‖ ≤ (12+|t|)*‖χ.LFunction z‖ := by
      by_cases h : χ=1
      · subst χ
        simp only [regularChar824,if_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,norm_mul]
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      · simpa [regularChar824,h] using le_mul_of_one_le_left (norm_nonneg (χ.LFunction z)) (by linarith [abs_nonneg t] : 1 ≤ 12+|t|)
    refine hw.trans ?_
    calc
      _ ≤ (12+|t|) * (A * Real.exp (B*|z.im|)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hL.trans (by rw [← mul_assoc]; gcongr; exact le_max_right _ _)
      _ ≤ Real.exp (12+|t|) * (Real.exp (Real.log A)*Real.exp (B*|z.im|)) := by
        rw [Real.exp_log (by linarith : 0<A)]
        gcongr
        linarith [Real.add_one_le_exp (12+|t|)]
      _ ≤ _ := by
        rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        have ha := Real.log_nonneg hA
        nlinarith [abs_nonneg t,mul_nonneg ha (abs_nonneg t),mul_le_mul_of_nonneg_left hu hB.le,
          mul_nonneg hB.le (abs_nonneg t)]

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class EASY. Use Jensen to count the excluded ordinates in a disc. -/
theorem leaf_knapowski_disc_ordinates_824 {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} {a M : ℝ} (ha : 0 < a) (hc : a ≤ ‖f c‖) (hM : 1 ≤ M)
    (hupper : ∀ z : ℂ, ‖z-c‖ ≤ 5 → ‖f z‖ ≤ M) :
    ∃ S : Finset ℝ, (S.card : ℝ) ≤ Real.log (M/a) / Real.log (5/4) ∧
      ∀ z : ℂ, ‖z-c‖ ≤ 4 → f z = 0 → z.im ∈ S := by
  classical
  have hc' : f c ≠ 0 := by intro h; simp [h] at hc; linarith
  obtain ⟨hfin,hcount⟩ := LeanLab.PNTPort.DirichletZF.U1482.jensen_count
    (c := c) (r := 4) (R := 5) (by norm_num) (by norm_num) hM
    (fun z _ => hf.analyticAt z) hc' (fun z hz => hupper z (by simpa [Metric.mem_sphere,dist_eq_norm] using hz.le))
  let Z := hfin.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z ∈ Metric.closedBall c 4 ∧ f z = 0 := hfin.mem_toFinset
  have hne (z : ℂ) : analyticOrderAt f z ≠ ⊤ :=
    (show AnalyticOnNhd ℂ f Set.univ from fun x _ => hf.analyticAt x).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (x := c) (by trivial) (Set.mem_univ z) (by simp [(hf.analyticAt c).analyticOrderAt_eq_zero.mpr hc'])
  have hord (z : ℂ) (hz : z ∈ Z) : 1 ≤ analyticOrderNatAt f z := by
    have h0 : analyticOrderAt f z ≠ 0 := fun e => ((hf.analyticAt z).analyticOrderAt_eq_zero.mp e) ((hZ z).mp hz).2
    contrapose! h0
    rw [← Nat.cast_analyticOrderNatAt (hne z), show analyticOrderNatAt f z = 0 by omega, Nat.cast_zero]
  refine ⟨Z.image Complex.im, ?_, fun z hd h => Finset.mem_image.mpr ⟨z,
    (hZ z).mpr ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using hd,h⟩,rfl⟩⟩
  calc
    _ ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ = ∑ z ∈ Z, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun z hz => (by exact_mod_cast hord z hz : (1:ℝ) ≤ analyticOrderNatAt f z))
    _ ≤ _ := hcount Z (fun z hz => ((hZ z).mp hz).1)
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hc'))
        (div_le_div_of_nonneg_left (by linarith) ha hc)) (Real.log_nonneg (by norm_num))

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Rescale the logarithmic derivative estimate on a disc. -/
theorem leaf_knapowski_disc_log_824 {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c s : ℂ}
    {a M η : ℝ} (ha : 0 < a) (hc : a ≤ ‖f c‖) (haM : a < M)
    (hsup : ∀ z : ℂ, ‖z-c‖ ≤ 5 → ‖f z‖ ≤ M) (hs : ‖s-c‖ ≤ 3) (hη : 0 < η)
    (hd : ∀ z : ℂ, ‖z-c‖ ≤ 4 → f z = 0 → η ≤ |s.im-z.im|) :
    f s ≠ 0 ∧ ‖logDeriv f s‖ ≤
      (LeanLab.HardyLittlewood1923.U1503.KW + 3/(LeanLab.HardyLittlewood1923.U1503.lZ*η)) * Real.log (M/a) := by
  have hn : f s ≠ 0 := by intro hz; have := hd s (by linarith) hz; simp at this; linarith
  refine ⟨hn, ?_⟩
  let g := fun z : ℂ => f (3*z)
  have hg : Differentiable ℂ g := hf.comp (differentiable_id.const_mul 3)
  have he (z : ℂ) : 3*(z/3)=z := by ring
  have hnorm (z : ℂ) : ‖3*z-c‖ = 3*‖z-c/3‖ := by
    rw [show 3*z-c=3*(z-c/3) by ring,norm_mul,Complex.norm_ofNat]
  have h := LeanLab.HardyLittlewood1923.U1503.bc_wide (f := g) hg (c := c/3) ha (by simpa [g,he] using hc)
    (M := M) (fun z hz => hsup _ (by rw [hnorm]; linarith)) haM (s := s/3) (by
      have H := hnorm (s/3); rw [he] at H; linarith) (by simpa [g,he] using hn) (η := η/3) (by positivity) (by
      intro z hz hdist
      have hb := hd (3*z) (by rw [hnorm]; linarith) hz
      have h1 := Complex.abs_im_le_norm (s-3*z)
      have h2 : ‖s-3*z‖ = 3*‖s/3-z‖ := by rw [show s-3*z=3*(s/3-z) by ring,norm_mul,Complex.norm_ofNat]
      rw [Complex.sub_im,h2] at h1
      linarith)
  have hder : deriv g (s/3) = deriv f s * 3 := by
    have hh := ((hf s).hasDerivAt.comp_of_eq (s/3) ((hasDerivAt_id' (s/3)).const_mul 3) (he s).symm)
    simpa [g,Function.comp_def] using hh.deriv
  rw [hder,show g (s/3)=f s by simp [g,he],show deriv f s*3/f s=3*logDeriv f s by simp [logDeriv_apply]; ring,
    norm_mul,Complex.norm_ofNat] at h
  have heq : 1/(LeanLab.HardyLittlewood1923.U1503.lZ*(η/3))=3/(LeanLab.HardyLittlewood1923.U1503.lZ*η) := by ring
  rw [heq] at h
  linarith [norm_nonneg (logDeriv f s)]

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class EASY. Remove the pole correction after the ordinate has been chosen. -/
theorem leaf_knapowski_regular_log_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ |s.im|) (hne : regularChar824 χ s ≠ 0) :
    χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv (regularChar824 χ) s‖+1 := by
  by_cases h : χ=1
  · subst χ
    have hn : s ≠ 1 := by intro e; norm_num [e] at hs
    have he : regularChar824 (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        (fun z : ℂ => z-1)*(1 : DirichletCharacter ℂ q).LFunction := by
      filter_upwards [eventually_ne_nhds hn] with z hz
      simp [regularChar824,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz,DirichletCharacter.LFunctionTrivChar]
    have hf : (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 := by
      intro e; apply hne; rw [he.eq_of_nhds,Pi.mul_apply,e,mul_zero]
    refine ⟨hf, ?_⟩
    have hd : HasDerivAt (fun z : ℂ => z-1) 1 s := (hasDerivAt_id' s).sub_const 1
    have hsum := (logDeriv_congr_nhds he).eq_of_nhds
    rw [logDeriv_mul (f := fun z : ℂ => z-1) (g := (1 : DirichletCharacter ℂ q).LFunction) s (sub_ne_zero.mpr hn) hf hd.differentiableAt
      ((1 : DirichletCharacter ℂ q).differentiableAt_LFunction _ (.inl hn))] at hsum
    have hnorm : ‖logDeriv (fun z : ℂ => z-1) s‖ ≤ 1 := by
      rw [logDeriv_apply,hd.deriv,norm_div,norm_one,div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
      exact hs.trans (by simpa using Complex.abs_im_le_norm (s-1))
    rw [show logDeriv (1 : DirichletCharacter ℂ q).LFunction s =
      logDeriv (regularChar824 (1 : DirichletCharacter ℂ q)) s-logDeriv (fun z : ℂ => z-1) s by rw [hsum]; ring]
    exact (norm_sub_le _ _).trans (by linarith)
  · simpa [regularChar824,h] using And.intro (by simpa [regularChar824,h] using hne : χ.LFunction s ≠ 0)
      (by linarith : ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv χ.LFunction s‖+1)

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Exclude a finite set of bad ordinates for one character. -/
theorem leaf_knapowski_character_disc_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 10 ≤ |t| →
      ∃ S : Finset ℝ, (S.card:ℝ) ≤ C*(1+|t|) ∧ ∀ σ τ η : ℝ,
        -1/2 ≤ σ → σ ≤ 13/4 → |τ-t| ≤ 1/2 → 0 < η → (∀ h ∈ S, η ≤ |τ-h|) →
          χ.LFunction (σ+τ*Complex.I) ≠ 0 ∧
          ‖logDeriv χ.LFunction (σ+τ*Complex.I)‖ ≤ C*(1+1/η)*(1+|t|) := by
  open LeanLab.HardyLittlewood1923.U1503 in
  obtain ⟨hf,a,A,ha,ha1,hA,hh⟩ := leaf_knapowski_disc_growth_824 χ
  let D := A+|Real.log a|
  have hD : 0 < D := by dsimp [D]; linarith [abs_nonneg (Real.log a)]
  let K := LeanLab.HardyLittlewood1923.U1503.KW
  let L := LeanLab.HardyLittlewood1923.U1503.lZ
  have hK : 0 < K := LeanLab.HardyLittlewood1923.U1503.KW_pos
  have hL : 0 < L := LeanLab.HardyLittlewood1923.U1503.lZ_pos
  have hl : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  let C := D/Real.log (5/4)+(K+3/L)*D+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro t ht
  let X := 1+|t|
  let M := Real.exp (A*X)
  let c := (3:ℂ)/2+Complex.I*t
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hM : 1 < M := by simpa [M] using (Real.exp_lt_exp.mpr (mul_pos hA (by linarith : 0<X)))
  obtain ⟨hc,hsup⟩ := hh t ht
  obtain ⟨S,hn,hS⟩ := leaf_knapowski_disc_ordinates_824 hf ha hc hM.le hsup
  have hlog : Real.log (M/a) ≤ D*X := by
    rw [Real.log_div (Real.exp_pos _).ne' ha.ne',Real.log_exp]
    dsimp [D]
    nlinarith [neg_le_abs (Real.log a),mul_le_mul_of_nonneg_left hX (abs_nonneg (Real.log a))]
  have hCX : D / Real.log (5/4) ≤ C := by
    have hP : 0 ≤ (K+3/L)*D := by positivity
    dsimp only [C]; linarith
  refine ⟨S,hn.trans ((div_le_div_of_nonneg_right hlog hl.le).trans ?_),?_⟩
  · change D*X/Real.log (5/4) ≤ C*X
    rw [show D*X/Real.log (5/4)=(D/Real.log (5/4))*X by ring]
    gcongr
  intro σ τ η hlo hhi hτ hη hsep
  let s : ℂ := σ+τ*Complex.I
  have hsr : (s-c).re=σ-3/2 := by simp [s,c]
  have hsi : (s-c).im=τ-t := by simp [s,c]
  have hd : ‖s-c‖ ≤ 3 := by
    have hh := Complex.norm_le_abs_re_add_abs_im (s-c)
    rw [hsr,hsi] at hh
    have : |σ-3/2| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have hι : s.im=τ := by simp [s]
  obtain ⟨hs,hdlog⟩ := leaf_knapowski_disc_log_824 hf ha hc (ha1.trans_lt hM) hsup hd hη (by
    intro z hz hzero
    rw [hι]
    exact hsep z.im (hS z hz hzero))
  have hτ1 : 1 ≤ |s.im| := by rw [hι]; linarith [(abs_le.mp (abs_abs_sub_abs_le τ t)).1]
  obtain ⟨hne,hreg⟩ := leaf_knapowski_regular_log_824 χ hτ1 hs
  refine ⟨hne,hreg.trans ?_⟩
  change ‖logDeriv (regularChar824 χ) s‖+1 ≤ C*(1+1/η)*X
  have hbound : K+3/(L*η) ≤ (K+3/L)*(1+1/η) := by
    rw [show 3/(L*η)=(3/L)*(1/η) by ring]
    nlinarith [div_nonneg (by norm_num : (0:ℝ)≤3) hL.le,mul_nonneg hK.le (one_div_nonneg.mpr hη.le)]
  have hB := (mul_le_mul_of_nonneg_left hlog (show 0 ≤ K+3/(L*η) by positivity)).trans
    (mul_le_mul_of_nonneg_right hbound (mul_nonneg hD.le (by linarith)))
  have hle : (K+3/L)*D+1 ≤ C := by dsimp [C]; linarith [div_nonneg hD.le hl.le]
  have ht' : 1 ≤ (1+1/η)*X := one_le_mul_of_one_le_of_one_le (by linarith [one_div_pos.mpr hη]) hX
  have hC' := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ (1+1/η)*X)
  change ‖logDeriv (regularChar824 χ) s‖ ≤ (K+3/(L*η))*Real.log (M/a) at hdlog
  nlinarith

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Choose a common height for both logarithmic derivatives. -/
theorem leaf_knapowski_joint_height_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β : ℝ} (hβ : 3/4 ≤ β) (hβ' : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 10 ≤ |t| → ∃ τ : ℝ, |τ-t| ≤ 1/2 ∧
      ∀ σ : ℝ, -1/2 ≤ σ → σ ≤ 3 →
        fKnap1129 χ₁ χ (1-β) (σ+τ*Complex.I) ≠ 0 ∧
        ‖logDeriv (fKnap1129 χ₁ χ (1-β)) (σ+τ*Complex.I)‖ ≤ C*(1+|t|)^2 := by
  classical
  obtain ⟨A,hA,ha⟩ := leaf_knapowski_character_disc_824 χ
  obtain ⟨B,hB,hb⟩ := leaf_knapowski_character_disc_824 (χ*χ₁)
  refine ⟨(A+B)*(3+2*(A+B)),by positivity,?_⟩
  intro t ht
  obtain ⟨S,hS,hs⟩ := ha t ht
  obtain ⟨U,hU,hu⟩ := hb t ht
  let G := S ∪ U
  obtain ⟨τ,hτ,hfar⟩ := LeanLab.PNTPort.ZetaZeros.exists_far G (t-1/2)
  let η : ℝ := 1/(2*((G.card:ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have ht' : |τ-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨τ,ht',?_⟩
  intro σ hlo hhi
  let s : ℂ := σ+τ*Complex.I
  let d : ℂ := ((1-β:ℝ):ℂ)
  have he : (((σ+(1-β):ℝ):ℂ)+τ*Complex.I) = s+d := by dsimp [s,d]; push_cast; ring
  have h1 := hs σ τ η hlo (by linarith) ht' hη (fun b hh => hfar b (Finset.mem_union_left _ hh))
  have h2 := hu (σ+(1-β)) τ η (by linarith) (by linarith) ht' hη (fun b hh => hfar b (Finset.mem_union_right _ hh))
  rw [he] at h2
  have him : s.im ≠ 0 := by
    simp only [s,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    intro h; simp [h] at ht'; linarith
  have hn : s ≠ 1 := by intro e; simp [e] at him
  have hn' : s+d ≠ 1 := by intro e; have h := congrArg Complex.im e; simp [d] at h; exact him h
  have hd := (χ*χ₁).differentiableAt_LFunction _ (.inl hn')
  have hd' : DifferentiableAt ℂ (fun z : ℂ => z+d) s := differentiableAt_id.add_const _
  refine ⟨mul_ne_zero h1.1 h2.1,?_⟩
  change ‖logDeriv (χ.LFunction * ((χ*χ₁).LFunction ∘ fun z : ℂ => z+d)) s‖ ≤ _
  rw [logDeriv_mul (f := χ.LFunction) (g := (χ*χ₁).LFunction ∘ fun z : ℂ => z+d) s h1.1 h2.1
    (χ.differentiableAt_LFunction _ (.inl hn)) (hd.comp s hd'),
    logDeriv_comp (f := (χ*χ₁).LFunction) (g := fun z : ℂ => z+d) hd hd',
    (show deriv (fun z : ℂ => z+d) s = 1 from ((hasDerivAt_id' s).add_const d).deriv),mul_one]
  have hcard : (G.card:ℝ) ≤ (S.card:ℝ)+(U.card:ℝ) := by exact_mod_cast Finset.card_union_le S U
  have hI : 1/η = 2*((G.card:ℝ)+1) := by simp [η]
  have hB' : 1+1/η ≤ (3+2*(A+B))*(1+|t|) := by rw [hI]; nlinarith [abs_nonneg t]
  refine (norm_add_le _ _).trans ((add_le_add h1.2 h2.2).trans ?_)
  calc
    _ = (A+B)*(1+1/η)*(1+|t|) := by ring
    _ ≤ (A+B)*((3+2*(A+B))*(1+|t|))*(1+|t|) := by gcongr
    _ = _ := by ring

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class EASY. Bound the coefficient uniformly across the horizontal side. -/
theorem leaf_knapowski_horizontal_kernel_824 {α : ℝ} (hα : 0 < α) {ρ : ℂ}
    (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3 →
      2*(1+|ρ.im|) ≤ |z.im| → ‖aKnap1129 α ρ z‖ ≤ D/(1+|z.im|) := by
  let B := α/(1-ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ')
  refine ⟨4*Real.exp (9*B)/B,by positivity,?_⟩
  intro z hlo hhi ht
  let w := z-ρ
  have hw : |w.re| ≤ 3 := by dsimp [w]; rw [abs_le]; constructor <;> linarith
  have hn : 1+|z.im| ≤ 4*‖w‖ := by
    have h := Complex.abs_im_le_norm w
    change |z.im-ρ.im| ≤ ‖w‖ at h
    linarith [(abs_le.mp (abs_abs_sub_abs_le z.im ρ.im)).2,abs_nonneg ρ.im]
  have hnorm : 0 < ‖w‖ := by linarith [abs_nonneg z.im]
  have he : z ≠ ρ := sub_ne_zero.mp (norm_pos_iff.mp hnorm)
  rw [aKnap1129,if_neg he]
  have hA : 2*α/(1-ρ.re)=2*B := by dsimp [B]; ring
  rw [hA]
  refine (leaf_knapowski_kernel_envelope_824 B hB w).trans ?_
  have h1 : 2*B*w.re + |B*w.re| ≤ 9*B := by
    rw [abs_mul,abs_of_pos hB]
    nlinarith [mul_le_mul_of_nonneg_left hw hB.le,
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hw) hB.le]
  have H := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h1) (mul_nonneg hB.le hnorm.le)
  refine H.trans ?_
  rw [div_le_div_iff₀ (mul_pos hB hnorm) (by positivity),
    show 4*Real.exp (9*B)/B*(B*‖w‖) = Real.exp (9*B)*(4*‖w‖) by field_simp <;> ring]
  exact mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class EASY. Integrate the coefficient power on a good horizontal side. -/
theorem leaf_knapowski_horizontal_decay_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β : ℝ) {α : ℝ} (hα : 0 < α) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1)
    {r : ℕ} (hr : 3 ≤ r) {C : ℝ} (hC : 0 < C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t τ : ℝ, 3+2*|ρ.im| ≤ |t| → |τ-t| ≤ 1/2 →
      (∀ σ : ℝ, -1/2 ≤ σ → σ ≤ 3 →
        ‖logDeriv (fKnap1129 χ₁ χ (1-β)) (σ+τ*Complex.I)‖ ≤ C*(1+|t|)^2) →
      ‖HIntegral (weightedLog824 χ₁ χ β α ρ r) (-1/2) (ρ.re+2) τ‖ ≤ A/(1+|t|) := by
  obtain ⟨D,hD,hk⟩ := leaf_knapowski_horizontal_kernel_824 hα hρ hρ'
  let R := ρ.re+2
  have hlr : -1/2 ≤ R := by dsimp [R]; linarith
  refine ⟨(2*D)^r*C*|R-(-1/2)|,by positivity,?_⟩
  intro t τ ht hτ hlog
  let X := 1+|t|
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hXp : 0 < X := by linarith
  have hh := (abs_le.mp (abs_abs_sub_abs_le τ t)).1
  have hb : 2*(1+|ρ.im|) ≤ |τ| := by linarith
  have hXτ : X ≤ 2*(1+|τ|) := by dsimp [X]; linarith [abs_nonneg τ]
  have hp : X^3 ≤ X^r := pow_le_pow_right₀ hX hr
  have bound (σ : ℝ) (hσ : σ ∈ Set.uIoc (-1/2) R) :
      ‖weightedLog824 χ₁ χ β α ρ r (σ+τ*Complex.I)‖ ≤ (2*D)^r*C/X := by
    rw [Set.uIoc_of_le hlr] at hσ
    have hhi : σ ≤ 3 := by dsimp [R] at hσ; linarith [hσ.2]
    have h := hk (σ+τ*Complex.I) (by simpa using hσ.1.le) (by simpa using hhi) (by simpa using hb)
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] at h
    have hker : ‖aKnap1129 α ρ (σ+τ*Complex.I)‖ ≤ (2*D)/X := h.trans (by
      rw [div_le_div_iff₀ (by positivity) hXp]
      nlinarith [mul_le_mul_of_nonneg_left hXτ hD.le])
    rw [weightedLog824,norm_mul,norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hker r) (hlog σ hσ.1.le hhi)
      (norm_nonneg _) (by positivity)).trans ?_
    change (2*D / X)^r*(C*X^2) ≤ _
    rw [div_pow]
    calc
      _ ≤ ((2*D)^r/X^3)*(C*X^2) := by gcongr
      _ = _ := by field_simp <;> ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const bound
  exact h.trans_eq (by dsimp [X]; ring)

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Choose upper and lower sides tending to infinity. -/
theorem leaf_knapowski_horizontal_sequence_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β α : ℝ} (hb : 3/4 ≤ β) (hb' : β < 1) (hα : 0 < α) {ρ : ℂ}
    (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) {r : ℕ} (hr : 3 ≤ r) :
    let g := weightedLog824 χ₁ χ β α ρ r
    ∃ l u : ℕ → ℝ, Tendsto l atTop atBot ∧ Tendsto u atTop atTop ∧ (∀ n, l n ≤ u n) ∧
      (∀ (n : ℕ) (σ : ℝ), -1/2 ≤ σ → σ ≤ 3 → ∀ t ∈ ({l n,u n} : Set ℝ), fKnap1129 χ₁ χ (1-β) (σ+t*Complex.I) ≠ 0) ∧
      Tendsto (fun n => HIntegral g (-1/2) (ρ.re+2) (l n)) atTop (𝓝 0) ∧
      Tendsto (fun n => HIntegral g (-1/2) (ρ.re+2) (u n)) atTop (𝓝 0) := by
  intro g
  obtain ⟨C,hC,hH⟩ := leaf_knapowski_joint_height_824 χ₁ χ hb hb'
  obtain ⟨A,hA,hdecay⟩ := leaf_knapowski_horizontal_decay_824 χ₁ χ β hα hρ hρ' hr hC
  let T := fun n : ℕ => (n:ℝ)+12+2*|ρ.im|
  have hT (n : ℕ) : 10 ≤ T n := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg ρ.im]
  have hp (n : ℕ) : 10 ≤ |T n| := (hT n).trans (le_abs_self _)
  have hm (n : ℕ) : 10 ≤ |-T n| := by simpa using hp n
  choose u hu hU using fun n => hH (T n) (hp n)
  choose l hl hL using fun n => hH (-T n) (hm n)
  have hlow (n : ℕ) : l n ≤ -(n:ℝ) := by
    have h := (abs_le.mp (hl n)).2
    dsimp [T] at h
    linarith [abs_nonneg ρ.im]
  have hupp (n : ℕ) : (n:ℝ) ≤ u n := by
    have h := (abs_le.mp (hu n)).1
    dsimp [T] at h
    linarith [abs_nonneg ρ.im]
  refine ⟨l,u,tendsto_atBot_mono hlow (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
    tendsto_atTop_mono hupp tendsto_natCast_atTop_atTop, fun n => (hlow n).trans
      ((neg_le_self (Nat.cast_nonneg n)).trans (hupp n)), ?_, ?_, ?_⟩
  · intro n σ hσ hσ' t ht
    rcases ht with rfl|rfl
    · exact (hL n σ hσ hσ').1
    · exact (hU n σ hσ hσ').1
  all_goals
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (show Tendsto (fun n : ℕ => A*(1/((n:ℝ)+1))) atTop (𝓝 0) by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A)
    intro n
    have hT' : |T n|=T n := abs_of_nonneg (by linarith [hT n])
    have hneed : 3+2*|ρ.im| ≤ |T n| := by rw [hT']; dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcmp : A/(1+|T n|) ≤ A*(1/((n:ℝ)+1)) := by
      rw [mul_one_div,hT']
      exact div_le_div_of_nonneg_left hA (by positivity) (by dsimp [T]; linarith [abs_nonneg ρ.im])
  · exact (hdecay (-T n) (l n) (by simpa using hneed) (hl n)
      (fun σ hσ hσ' => (hL n σ hσ hσ').2)).trans (by simpa using hcmp)
  · exact (hdecay (T n) (u n) hneed (hu n) (fun σ hσ hσ' => (hU n σ hσ hσ').2)).trans hcmp

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Apply the simple pole residue theorem on the finite rectangle. -/
theorem leaf_knapowski_rectangle_824 {f a : ℂ → ℂ} {u v : ℂ} (n : ℂ → ℤ)
    (hx : u.re ≤ v.re) (hy : u.im ≤ v.im) (hf : MeromorphicOn f (Complex.Rectangle u v))
    (ha : Differentiable ℂ a) (hn : ∀ z ∈ Complex.Rectangle u v, meromorphicOrderAt f z = n z)
    (hb : ∀ z ∈ RectangleBorder u v, n z = 0) :
    RectangleIntegral' (a * logDeriv f) u v =
      ∑' z : ℂ, (Complex.Rectangle u v).indicator (fun z => (n z : ℂ)*a z) z := by
  classical
  let R := Complex.Rectangle u v
  let g := a * logDeriv f
  have hg : MeromorphicOn g R := fun z hz =>
    (ha.analyticAt z).meromorphicAt.mul ((hf z hz).deriv.div (hf z hz))
  have horder (z : ℂ) (hz : z ∈ R) : meromorphicOrderAt g z =
      meromorphicOrderAt a z + meromorphicOrderAt (logDeriv f) z :=
    meromorphicOrderAt_mul (ha.analyticAt z).meromorphicAt ((hf z hz).deriv.div (hf z hz))
  have hnon (z : ℂ) (hz : z ∈ R) (h : n z = 0) : 0 ≤ meromorphicOrderAt g z := by
    rw [horder z hz]
    exact add_nonneg (ha.analyticAt z).meromorphicOrderAt_nonneg
      (meromorphicOrderAt_logDeriv_nonneg (hf z hz) (by simpa [h] using hn z hz))
  have hsimple : HasSimplePolesOn g R := by
    intro z hz
    by_cases h : n z = 0
    · exact (by exact_mod_cast (by norm_num : (-1:ℤ) ≤ 0) : ((-1:ℤ):WithTop ℤ) ≤ 0).trans (hnon z hz h)
    · rw [horder z hz, meromorphicOrderAt_logDeriv_eq_neg_one (hf z hz)
        (by simpa [hn z hz] using h) (by simp [hn z hz])]
      simpa [add_comm] using add_le_add_right (ha.analyticAt z).meromorphicOrderAt_nonneg (-1)
  have hborder : Disjoint (RectangleBorder u v) {z | meromorphicOrderAt g z < 0} := by
    apply Set.disjoint_left.mpr
    intro z hz hp
    exact (hnon z (rectangleBorder_subset_rectangle u v hz) (hb z hz)).not_gt hp
  have hcompact : IsCompact R := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin : (R ∩ {z | meromorphicOrderAt g z < 0}).Finite := by
    apply ((MeromorphicOn.divisor g R).finiteSupport hcompact).subset
    intro z hz
    rw [Function.mem_support,MeromorphicOn.divisor_apply hg hz.1]
    have hh : meromorphicOrderAt g z < 0 := hz.2
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (hh.trans_le le_top))
    rw [← hk]
    have hh : (k : WithTop ℤ) < 0 := hk ▸ hz.2
    simpa using (show k ≠ 0 by exact_mod_cast hh.ne)
  change RectangleIntegral' g u v = _
  rw [RectangleIntegral'_eq_sumResiduesIn hx hy hg hborder hfin hsimple,
    sumResiduesIn,_root_.tsum_subtype]
  apply tsum_congr
  intro z
  by_cases hz : z ∈ R
  · have hres : residue g z = (n z : ℂ)*a z := by
      apply residue_eq_of_tendsto
      have h := (LeanLab.PNTPort.ExplicitPsi1.tendsto_mul_logDeriv_mero (hf z hz) (hn z hz)).mul
        (((ha z).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      apply h.congr
      intro t
      change (t-z)*(deriv f t/f t)*a t = (t-z)*(a t*(deriv f t/f t))
      ring
    rw [Set.indicator_of_mem hz]
    by_cases hp : meromorphicOrderAt g z < 0
    · exact (Set.indicator_of_mem (Set.mem_inter hz hp) _).trans hres
    · rw [Set.indicator_of_notMem (fun h => hp h.2)]
      exact (residue_eq_zero_of_not_pole_of_meromorphicAt (hg z hz) (le_of_not_gt hp)).symm.trans hres
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz h.1)]

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Pass from finite rectangle sums and vertical integrals to their limits. -/
theorem leaf_knapowski_rectangle_limit_824 {g W : ℂ → ℂ} {L R : ℝ} (hLR : L ≤ R)
    (hW : Summable (fun z => ‖W z‖)) (hstrip : ∀ z, W z ≠ 0 → L ≤ z.re ∧ z.re ≤ R)
    {l u : ℕ → ℝ} (hl : Tendsto l atTop atBot) (hu : Tendsto u atTop atTop)
    (hlu : ∀ n, l n ≤ u n)
    (hleft : Integrable (fun t : ℝ => g (L+t*Complex.I)))
    (hright : Integrable (fun t : ℝ => g (R+t*Complex.I)))
    (hbottom : Tendsto (fun n => HIntegral g L R (l n)) atTop (𝓝 0))
    (htop : Tendsto (fun n => HIntegral g L R (u n)) atTop (𝓝 0))
    (hrect : ∀ n, RectangleIntegral' g ⟨L,l n⟩ ⟨R,u n⟩ =
      ∑' z : ℂ, (Complex.Rectangle ⟨L,l n⟩ ⟨R,u n⟩).indicator W z) :
    (((2*Real.pi)⁻¹ : ℝ):ℂ)*((∫ t : ℝ, g (R+t*Complex.I))-(∫ t : ℝ, g (L+t*Complex.I))) =
      ∑' z : ℂ, W z := by
  classical
  let V := fun n => Complex.Rectangle ⟨L,l n⟩ ⟨R,u n⟩
  have hsum : Tendsto (fun n => ∑' z : ℂ, (V n).indicator W z) atTop (𝓝 (∑' z : ℂ,W z)) := by
    apply tendsto_tsum_of_dominated_convergence hW
    · intro z
      by_cases h0 : W z = 0
      · simpa [Set.indicator_apply,h0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
      · apply Filter.Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [hl.eventually_le_atBot z.im,hu.eventually_ge_atTop z.im] with n hn hm
        have hz : z ∈ V n := by
          change z.re ∈ Set.uIcc L R ∧ z.im ∈ Set.uIcc (l n) (u n)
          rw [Set.uIcc_of_le hLR,Set.uIcc_of_le (hlu n)]
          exact ⟨hstrip z h0,hn,hm⟩
        exact (Set.indicator_of_mem hz W).symm
    · exact Filter.Eventually.of_forall (fun n z => by by_cases hz : z ∈ V n <;> simp [Set.indicator_apply,hz])
  have ir := intervalIntegral_tendsto_integral hright hl hu
  have il := intervalIntegral_tendsto_integral hleft hl hu
  have hlim := (((hbottom.sub htop).add (ir.const_mul Complex.I)).sub (il.const_mul Complex.I)).const_mul
    (1/(2*Real.pi*Complex.I))
  have hlim' : Tendsto (fun n => RectangleIntegral' g ⟨L,l n⟩ ⟨R,u n⟩) atTop
      (𝓝 ((1/(2*Real.pi*Complex.I))*(0-0+Complex.I*(∫ t : ℝ,g (R+t*Complex.I))-Complex.I*(∫ t : ℝ,g (L+t*Complex.I))))) := by
    simpa only [RectangleIntegral',RectangleIntegral,VIntegral,smul_eq_mul] using hlim
  have h := tendsto_nhds_unique hlim' (hsum.congr (fun n => (hrect n).symm))
  rw [← h]
  push_cast
  field_simp [Real.pi_ne_zero,Complex.I_ne_zero]
  <;> ring

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class EASY. Translate both infinite height integrals and retain the minus sign in J. -/
theorem leaf_knapowski_vertical_integrals_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (r : ℕ) :
    let g := weightedLog824 χ₁ χ β α ρ r
    let c : ℂ := ((2*Real.pi)⁻¹ : ℝ)
    JrKnap1129 χ₁ χ (1-β) α ρ r = -c*∫ t : ℝ, g ((ρ.re+2:ℝ)+t*Complex.I) ∧
      leftIntegral824 χ₁ χ β α ρ r = c*∫ t : ℝ, g ((-1/2:ℝ)+t*Complex.I) := by
  intro g c
  have he (x : ℝ) (hx : x ≠ 0) :
      (∫ t : ℝ, g ((ρ.re+x:ℝ)+t*Complex.I)) =
      ∫ t : ℝ, let w : ℂ := (x:ℂ)+t*Complex.I
               kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w) := by
    rw [← MeasureTheory.integral_add_left_eq_self (fun t : ℝ => g ((ρ.re+x:ℝ)+t*Complex.I)) ρ.im]
    exact integral_congr_ae (Filter.Eventually.of_forall (leaf_knapowski_vertical_param_824 χ₁ χ β α ρ r hx))
  constructor
  · rw [he 2 (by norm_num)]
    rfl
  · have hh := he (-1/2-ρ.re) (by linarith)
    rw [show ρ.re+(-1/2-ρ.re)=-1/2 by ring] at hh
    rw [hh]; rfl

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class EASY. Dominate the right vertical integrand by the absolute Dirichlet series. -/
theorem leaf_knapowski_vertical_right_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β α : ℝ} (hβ : β < 1) (hα : 0 < α) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1)
    {r : ℕ} (hr : 2 ≤ r) :
    Integrable (fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((ρ.re+2 : ℝ)+t*Complex.I)) := by
  let u := fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((ρ.re+2 : ℝ)+t*Complex.I)
  have hum : Measurable u := (leaf_knapowski_weighted_mero_824 χ₁ χ β hα hρ' r).2.measurable.comp (by fun_prop)
  apply ((measurePreserving_add_left volume ρ.im).integrable_comp hum.aestronglyMeasurable).mp
  let B := α/(1-ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ')
  let w := fun t : ℝ => (2:ℂ)+t*Complex.I
  let a := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)*charFactor824 χ₁ χ (1-β) n
  let H := fun n : ℕ => ‖a n/(n:ℂ)^(ρ+2)‖
  have hd : 0 ≤ 1-β := by linarith
  have hs : 1 < (ρ+2).re := by simp; linarith
  have hsum : Summable H := (leaf_knapowski_log_series_824 χ₁ χ hd hs).summable.norm
  have hker := leaf_knapowski_right_integrable_824 hB hr
  refine (hker.norm.const_mul (∑' n, H n)).mono' ((hum.comp (by fun_prop)).aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro t
  change ‖u (ρ.im+t)‖ ≤ _
  rw [show u (ρ.im+t) = _ from leaf_knapowski_vertical_param_824 χ₁ χ β α ρ r (x := 2) (by norm_num) t,
    show 2*α/(1-ρ.re)=2*B by dsimp [B]; ring,norm_mul]
  have hre : (ρ+w t).re=(ρ+2).re := by simp [w]
  have hnorm (n : ℕ) : ‖a n/(n:ℂ)^(ρ+w t)‖=H n := by
    by_cases hn : n = 0
    · simp [hn,a,H]
    · simp only [H,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),hre]
  have h := leaf_knapowski_log_series_824 χ₁ χ hd (s := ρ+w t) (by rwa [hre])
  have hb := norm_tsum_le_tsum_norm h.summable.norm
  rw [h.tsum_eq,norm_neg] at hb
  change ‖logDeriv _ _‖ ≤ ∑' n, ‖a n/(n:ℂ)^(ρ+w t)‖ at hb
  simp_rw [hnorm] at hb
  rw [mul_comm (∑' n,H n)]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Identify the signed orders inside one good rectangle. -/
theorem leaf_knapowski_finite_shift_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β α : ℝ} (hχ : χ ≠ 1) (hb : 3/4 ≤ β) (hb' : β < 1) (hα : 0 < α)
    {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) (r : ℕ)
    (he : meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β:ℂ) = 0) {l u : ℝ} (hlu : l ≤ u)
    (hsides : ∀ σ : ℝ, -1/2 ≤ σ → σ ≤ 3 → ∀ t ∈ ({l,u} : Set ℝ),
        fKnap1129 χ₁ χ (1-β) (σ+t*Complex.I) ≠ 0) :
    let V := Complex.Rectangle ⟨-1/2,l⟩ ⟨ρ.re+2,u⟩
    let Z := zerosKnap1129 χ₁ χ β
    let W := Z.indicator (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℂ)*aKnap1129 α ρ z ^ r)
    RectangleIntegral' (weightedLog824 χ₁ χ β α ρ r) ⟨-1/2,l⟩ ⟨ρ.re+2,u⟩ = ∑' z : ℂ,V.indicator W z := by
  classical
  intro V Z W
  let f := fKnap1129 χ₁ χ (1-β)
  let n := Z.indicator (fun z => (analyticOrderNatAt f z : ℤ))
  have hx : -1/2 ≤ ρ.re+2 := by linarith
  have hV {z : ℂ} (hz : z ∈ V) : -1/2 ≤ z.re ∧ z.re ≤ ρ.re+2 := by
    have h := hz.1
    change z.re ∈ Set.uIcc (-1/2) (ρ.re+2) at h
    rwa [Set.uIcc_of_le hx] at h
  have hbord (z : ℂ) (hz : z ∈ RectangleBorder ⟨-1/2,l⟩ ⟨ρ.re+2,u⟩) : n z = 0 := by
    apply Set.indicator_of_notMem
    intro hzero
    have hZ : z ∈ zerosKnap1129 χ₁ χ β := hzero
    have hz' := hV (rectangleBorder_subset_rectangle _ _ hz)
    have hs (e : z.im ∈ ({l,u} : Set ℝ)) : False := by
      have hh := hsides z.re hz'.1 (by linarith [hz'.2]) z.im e
      exact hh (by rw [Complex.re_add_im]; exact hZ.2.2)
    rcases hz with ((h|h)|h)|h
    · exact hs (by left; exact h.2)
    · have h' : z.re = -1/2 := h.1
      linarith [hZ.2.1]
    · exact hs (by right; exact h.2)
    · have h' : z.re = ρ.re+2 := h.1
      linarith [leaf_knapowski_zero_re_824 χ₁ χ hb' hχ hZ]
  have hh := leaf_knapowski_rectangle_824 (f := f) (a := fun z => aKnap1129 α ρ z ^ r)
    (u := ⟨-1/2,l⟩) (v := ⟨ρ.re+2,u⟩) n hx hlu
    (fun z _ => (leaf_knapowski_weighted_mero_824 χ₁ χ β hα hρ' r).1 z)
    ((leaf_knapowski_coefficient_entire_824 hα hρ').pow r)
    (fun z hz => leaf_knapowski_strip_order_824 χ₁ χ hχ hb hb' he z (hV hz).1) hbord
  refine hh.trans (tsum_congr (fun z => ?_))
  change V.indicator (fun z => (n z : ℂ)*aKnap1129 α ρ z ^ r) z = V.indicator W z
  by_cases hv : z ∈ V
  · simp only [Set.indicator_of_mem hv]
    by_cases hz : z ∈ Z <;> simp [n,W,hz,f,Set.indicator_apply]
  · exact (Set.indicator_of_notMem hv _).trans (Set.indicator_of_notMem hv _).symm

/-- LEAF: Knapowski pages 172 and 173 display 4.1. Class MEDIUM. Exhaust the strip and account for the orientation of J. -/
theorem leaf_knapowski_shift_identity_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hχ : χ ≠ 1) {β α : ℝ} (hb : 3/4 ≤ β) (hb' : β < 1) (hα : 1 < α)
    {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) {r : ℕ} (hr : 12 ≤ r)
    (he : meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β:ℂ) = 0)
    (hleft : Integrable (fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((-1/2:ℝ)+t*Complex.I))) :
    JrKnap1129 χ₁ χ (1-β) α ρ r = -zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r -
      leftIntegral824 χ₁ χ β α ρ r := by
  classical
  let Z := zerosKnap1129 χ₁ χ β
  let f := fKnap1129 χ₁ χ (1-β)
  let W := Z.indicator (fun z => (analyticOrderNatAt f z : ℂ)*aKnap1129 α ρ z ^ r)
  let g := weightedLog824 χ₁ χ β α ρ r
  have ha : 0 < α := by linarith
  have hsum := leaf_knapowski_residue_summable_824 χ₁ χ hq hχ hb' hα hρ hρ' hr
  have hs : Summable (fun z => ‖W z‖) := hsum.congr (fun z => by
    by_cases h : z ∈ Z
    · change Z.indicator _ z = ‖Z.indicator _ z‖
      simp only [Set.indicator_of_mem h,norm_mul,norm_pow,Complex.norm_natCast]
      rfl
    · change Z.indicator _ z = ‖Z.indicator _ z‖
      simp [h])
  have hstrip (z : ℂ) (hz : W z ≠ 0) : -1/2 ≤ z.re ∧ z.re ≤ ρ.re+2 := by
    have h : z ∈ Z := by contrapose! hz; simp [W,hz]
    exact ⟨h.2.1.le, by linarith [leaf_knapowski_zero_re_824 χ₁ χ hb' hχ h]⟩
  obtain ⟨l,u,hl,hu,hlu,hside,hbot,htop⟩ := leaf_knapowski_horizontal_sequence_824 χ₁ χ hb hb' ha hρ hρ' (by omega : 3 ≤ r)
  have hr' := leaf_knapowski_vertical_right_824 χ₁ χ hb' ha hρ hρ' (by omega : 2 ≤ r)
  have hi := leaf_knapowski_rectangle_limit_824 (g := g) (W := W) (by linarith : -1/2 ≤ ρ.re+2)
    hs hstrip hl hu hlu hleft hr' hbot htop (fun n =>
      leaf_knapowski_finite_shift_824 χ₁ χ hχ hb hb' ha hρ hρ' r he (hlu n) (hside n))
  obtain ⟨hj,hl'⟩ := leaf_knapowski_vertical_integrals_824 χ₁ χ β α hρ r
  rw [hj,hl']
  change _ = -(∑' z : ℂ,W z)-_
  rw [← hi]
  dsimp only [g]
  ring

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

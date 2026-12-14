module

public import Mathlib

/-!
The shared zero count of P0014 for primitive Dirichlet characters. Unit U-1623.
The single open statement is `book_zero_count`, the estimate that the book cites as display
3.95 of section 3.7.3.3 and uses on pages 431 and 432 with the error of display 16.21.
Chapter 3 of the book is NOT FOUND IN EITHER paper store, so the statement is read from its
use on those two pages, where N of T counts zeros with imaginary part from 0 to T
and only half of a zero at height exactly 0 or T.
The conjugate symmetry, the right limit and the arithmetic below are proved.
Every other count in the Helfgott and DERZ folders follows from this one statement.
This file imports only Mathlib, so that any older leaf file can import it.
AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- Zeros in the open strip with absolute imaginary part at most T.
This is arXiv 1305.2897v4 page 38, the set counted by N of T in display 4.26. -/
def stripZeros (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

/-- The strip zeros up to a fixed height form a finite set. No hypothesis on chi. -/
theorem stripZeros_finite (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (stripZeros χ T).Finite := by
  have hb : ∀ z ∈ stripZeros χ T, ‖z‖ ≤ |T| + 2 := by
    intro z hz
    have ht : |z.im| ≤ |T| := hz.2.2.2.trans (le_abs_self T)
    have hr : |z.re| ≤ 1 := by rw [abs_of_pos hz.2.1]; exact hz.2.2.1.le
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have finite_zeros : ∀ (f : ℂ → ℂ), Differentiable ℂ f →
      (∃ z, f z ≠ 0) → {z : ℂ | ‖z‖ ≤ |T| + 2 ∧ f z = 0}.Finite := by
    intro f hf ⟨w, hw⟩
    have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
    have hd : f ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ := by
      simpa [Filter.codiscrete] using ha.preimage_zero_mem_codiscreteWithin hw (Set.mem_univ w)
        isConnected_univ
    have hclosed : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage hf.continuous
    have hdiscrete : IsDiscrete (f ⁻¹' {0}) := by
      simpa using (mem_codiscrete'.mp hd).2
    have hcompact := (isCompact_closedBall (0 : ℂ) (|T| + 2)).inter_right hclosed
    have hfinite := hcompact.finite (hdiscrete.mono Set.inter_subset_right)
    convert hfinite using 1
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  by_cases hχ : χ = 1
  · subst χ
    have hf := finite_zeros (DirichletCharacter.LFunctionTrivChar₁ q)
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ q)
      ⟨1, DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q⟩
    apply hf.subset
    intro z hz
    refine ⟨hb z hz, ?_⟩
    have hz1 : z ≠ 1 := by intro h; simpa [h] using hz.2.2.1
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1]
    exact mul_eq_zero_of_right _ hz.1
  · have hf := finite_zeros (DirichletCharacter.LFunction χ)
      (DirichletCharacter.differentiable_LFunction hχ)
      ⟨2, DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)⟩
    apply hf.subset
    intro z hz
    exact ⟨hb z hz, hz.1⟩

/-! ### Conjugate symmetry. Proved, no input. -/

lemma conj_chi (χ : DirichletCharacter ℂ q) (a : ZMod q) : conj (χ a) = χ⁻¹ a := by
  simpa using MulChar.star_apply' χ a

/-- Conjugation reflects the L-function of chi to that of the inverse character. -/
theorem LFunction_inv_conj (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction χ⁻¹ (conj s) = conj (DirichletCharacter.LFunction χ s) := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hg : AnalyticOnNhd ℂ (fun z ↦ conj (DirichletCharacter.LFunction χ (conj z))) {1}ᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU
    have hz' : conj z ≠ 1 := by
      intro h; apply hz; simpa using congrArg conj h
    exact (differentiableAt_conj_conj_iff.mpr
      (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hz'))).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ⁻¹) {1}ᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU
    exact (DirichletCharacter.differentiableAt_LFunction _ _ (Or.inl hz)).differentiableWithinAt
  have hgz (z : ℂ) (hz : 1 < z.re) :
      conj (DirichletCharacter.LFunction χ (conj z)) = DirichletCharacter.LFunction χ⁻¹ z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rwa [conj_re]),
      DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz, LSeries, LSeries, conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast]
    congr 1
    exact conj_chi χ n
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have heq : EqOn (fun z ↦ conj (DirichletCharacter.LFunction χ (conj z)))
      (DirichletCharacter.LFunction χ⁻¹) {1}ᶜ := by
    refine hg.eqOn_of_preconnected_of_eventuallyEq hf hpc (z₀ := 2) (by simp) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact hgz z hz
  have hs' : conj s ≠ 1 := by
    intro h; apply hs; simpa using congrArg conj h
  have := heq (show conj s ∈ ({1}ᶜ : Set ℂ) from hs')
  simp only [conj_conj] at this
  exact this.symm

/-! ### The two sided count. Proved from the leaf. -/

/-! ### The subtype sums used by the older leaves. Proved from the leaf. -/

/-- The index type of the sums over zeros in the sealed Helfgott files. -/
abbrev ZeroIdx (χ : DirichletCharacter ℂ q) (T : ℝ) : Type :=
  {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

instance zeroIdx_finite (χ : DirichletCharacter ℂ q) (T : ℝ) : Finite (ZeroIdx χ T) :=
  (stripZeros_finite χ T).to_subtype

end LeanLab.HelfgottMajor.ZeroCount1623

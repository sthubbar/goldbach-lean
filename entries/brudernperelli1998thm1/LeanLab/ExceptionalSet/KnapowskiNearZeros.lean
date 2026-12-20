module

public import LeanLab.ExceptionalSet.SPLIT_knapowski_sections3to6_1129
public import LeanLab.Linnik.ExplicitFormula.Residues
public import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
Knapowski 1962, page 171 display 2.5 and page 175 display 6.1.
The near-zero square contains finitely many zeros and the selected zero has positive order.
Source https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiNearZeros
open Complex Set Filter
open KnapowskiSec36Split1129
open LeanLab.Linnik.ExplicitFormula

/-- Knapowski 1962, page 175. The product is meromorphic and is locally nonzero. -/
private theorem product_meromorphic_order_ne_top {m : ℕ} [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (β : ℝ) (hβ : β < 1) :
    let f : ℂ → ℂ := fun s => χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β : ℝ) : ℂ))
    MeromorphicOn f Set.univ ∧ ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := by
  intro f
  have hmer : MeromorphicOn f Set.univ := by
    intro z _
    exact (meromorphicAt_LFunction χ z).mul
      ((meromorphicAt_LFunction (χ * χ₁) (z + ((1 - β : ℝ) : ℂ))).comp_analyticAt
        (g := fun s : ℂ => s + ((1 - β : ℝ) : ℂ)) (by fun_prop))
  refine ⟨hmer, fun z => hmer.meromorphicOrderAt_ne_top_of_isPreconnected
    (x := 2) isPreconnected_univ (mem_univ _) (mem_univ _) ?_⟩
  have hR : 1 < ((2 : ℂ) + ((1 - β : ℝ) : ℂ)).re := by simp; linarith
  have hn : (2 : ℂ) + ((1 - β : ℝ) : ℂ) ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith
  have hf : f 2 ≠ 0 := mul_ne_zero (LFunction_two_ne_zero χ)
    ((χ * χ₁).LFunction_ne_zero_of_one_le_re (Or.inr hn) hR.le)
  have hA : AnalyticAt ℂ f 2 :=
    (analyticAt_LFunction χ (Or.inl (by norm_num))).mul
      ((analyticAt_LFunction (χ * χ₁) (Or.inl hn)).comp
        (f := fun s : ℂ => s + ((1 - β : ℝ) : ℂ)) (by fun_prop))
  rw [hA.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hf)]
  simp

/-- LEAF. Class EASY. Knapowski 1962, page 175, near-zero sum in display 6.1.
The zeros in the square form a finite set and the selected zero has
positive analytic multiplicity. -/
private theorem product_near_finite_and_order {m : ℕ} [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (β : ℝ) (hβ : β < 1)
    (ρ : ℂ) (hlo : 1 / 2 ≤ ρ.re) (hhi : ρ.re < 1) (hne : ρ ≠ (β : ℂ)) :
    let f : ℂ → ℂ := fun s => χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β : ℝ) : ℂ))
    {z : ℂ | z ≠ (β : ℂ) ∧ -1 / 2 < z.re ∧ f z = 0 ∧
        |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1}.Finite ∧
      (f ρ = 0 → 1 ≤ analyticOrderNatAt f ρ) := by
  intro f
  obtain ⟨hmer, horder⟩ := product_meromorphic_order_ne_top χ₁ χ β hβ
  have hg : ∀ᶠ z : ℂ in codiscrete ℂ, f z ≠ 0 :=
    hmer.eventually_codiscreteWithin_apply_ne_zero (fun z _ => horder z)
  let K := Metric.closedBall (0 : ℂ) (2 + |ρ.im|)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hfin := hK.finite_sdiff_of_mem_codiscreteWithin
    (Filter.codiscreteWithin_mono (Set.subset_univ K) hg)
  refine ⟨hfin.subset ?_, ?_⟩
  · rintro z ⟨_, _, hz, him, hre₁, hre₂⟩
    have hzr : 0 ≤ z.re := by linarith
    have hzi : |z.im| ≤ |ρ.im| + (1 - ρ.re) := by
      have h := abs_add_le (z.im - ρ.im) ρ.im
      rw [sub_add_cancel] at h
      linarith
    have hn : ‖z‖ ≤ 2 + |ρ.im| := by
      have h := norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg hzr] at h
      linarith
    exact ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hn), by simpa using hz⟩
  · intro hz
    have hn₂ : ρ + ((1 - β : ℝ) : ℂ) ≠ 1 := by
      intro h
      apply hne
      push_cast at h
      linear_combination h
    have hA : AnalyticAt ℂ f ρ :=
      (analyticAt_LFunction χ (Or.inr hχ)).mul
        ((analyticAt_LFunction (χ * χ₁) (Or.inl hn₂)).comp
          (f := fun s : ℂ => s + ((1 - β : ℝ) : ℂ)) (by fun_prop))
    have hn := hA.analyticOrderAt_ne_zero.mpr hz
    have ht : analyticOrderAt f ρ ≠ ⊤ := by
      intro htop
      apply horder ρ
      rw [hA.meromorphicOrderAt_eq, htop]
      rfl
    exact ENat.toNat_pos hn ht


/-- LEAF. Class EASY. Knapowski 1962, page 175, the near-zero sum at
display 6.1. Its support is finite and the selected zero has positive order. -/
theorem knapowski_near_zeros_finite_and_order {m : ℕ} [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (β : ℝ) (hβ : β < 1)
    (ρ : ℂ) (hlo : 1 / 2 ≤ ρ.re) (hhi : ρ.re < 1) (hne : ρ ≠ (β : ℂ)) :
    (zerosKnap1129 χ₁ χ β ∩ nearQKnap1129 ρ).Finite ∧
      (fKnap1129 χ₁ χ (1 - β) ρ = 0 →
        1 ≤ analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) ρ) := by
  obtain ⟨hfinite, horder⟩ := product_near_finite_and_order χ₁ χ hχ β hβ ρ hlo hhi hne
  refine ⟨hfinite.subset ?_, horder⟩
  rintro z ⟨⟨hβz, hleft, hz⟩, ⟨him, hmin, hmax⟩⟩
  exact ⟨hβz, hleft, hz, him, hmin, hmax⟩

/-- LEAF. Class MEDIUM. Knapowski 1962, page 171 display 2.5 and page 175
display 6.1. The only input left for the near-zero leaf is the uniform
weighted count in the square. CONDITIONAL ON that count. -/
theorem knapowski_near_of_weight_bound
    (hWeight : ∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
      ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
        K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 →
          1 / 2 ≤ ρ.re → ρ.re < 1 →
          ∑ᶠ z ∈ zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ,
              (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) ≤
            c₉ * lamKnap1129 m ρ) :
    leaf_knapowski_lemma_iii_near_1129_statement := by
  obtain ⟨c₉, c₀, K, hc₉, hc₀, h⟩ := hWeight
  refine ⟨c₉, c₀, K, hc₉, hc₀, ?_⟩
  intro m hm χ₁ χ β₁ hK hβlo hβhi hχ₁ hq hz₁ hχ ρ hne hz hlo hhi
  let : NeZero m := hm
  have hnear := knapowski_near_zeros_finite_and_order χ₁ χ hχ β₁ hβhi ρ hlo hhi hne
  exact ⟨hnear.1, hnear.2 hz, h m hm χ₁ χ β₁ hK hβlo hβhi hχ₁ hq hz₁ hχ ρ hne hz hlo hhi⟩

end LeanLab.ExceptionalSet.UpJ200.KnapowskiNearZeros

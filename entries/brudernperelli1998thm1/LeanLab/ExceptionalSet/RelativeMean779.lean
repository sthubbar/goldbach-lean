module

public import LeanLab.ExceptionalSet.Lemma7CasesSmallTheta
public import LeanLab.ExceptionalSet.BPLemma3From71
public import LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3
public import LeanLab.ExceptionalSet.SPLIT_Decomp559b_leaf_near_zero_selected

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Filter
open BrudernPerelli1998 (F)
open U1539 (nu)

/-- P0015 page 366 and P0082 page 364. The exceptional mean estimate for
sufficiently small theta gives the signed relative bound in case ii d. -/
theorem relative_window_of_small_mv71 (hMean : ∀ a : ℝ, 0 < a → ∃ B c₆ θ₀ : ℝ, 0 < B ∧ 0 < c₆ ∧ 0 < θ₀ ∧ θ₀ ≤ 6 / 100 ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
        |Lemma3MVSplit.mvWtilde β (X ^ θ) X χ| ≤
          B * Real.sqrt X * (1 - β) * Real.exp (-(c₆ / θ)) * Real.log (X ^ θ)) :
    leaf_empty_product_relative_window_statement := by
  have hL : Lemma7CasesSmallTheta.BPLemma3SmallTheta := by
    intro a ha
    obtain ⟨B, c₆, θ₀, hB, hc₆, hθ₀, hcap, hW⟩ := hMean a ha
    obtain ⟨C, c₂, hC, hc₂, hL⟩ := BPLemma3From71.bpLemma3_of_mean a ha θ₀ hθ₀ hcap
      ⟨B, c₆, hB, hc₆, hW⟩
    exact ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hcap, hL⟩
  have hcase := Lemma7CasesSmallTheta.caseIIdMajorLowerHyp_of_small hL
  intro γ h1 h2 a ha
  obtain ⟨δ₀, hδ₀, hcase⟩ := hcase γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, fun δ hδ hd => ?_⟩
  obtain ⟨C, A, hC, hA, N₀, hcase⟩ := hcase δ hδ hd
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hL := Real.tendsto_log_atTop.comp
    ((tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp hF)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hL.eventually_ge_atTop 1)
  refine ⟨1, zero_lt_one, fun κ _ _ => ⟨C, A, 1, hC, hA, zero_lt_one, max N₀ N₁, ?_⟩⟩
  intro N hN X P E r hr hrP hsel j hj n hn m hev hm hg hemp _ hrz χ β hp hs hne hβ hlo hhi hz
  obtain ⟨hN₀, hN₁'⟩ := max_le_iff.mp hN
  have hfloor := (Finset.mem_filter.mp hn).2.1
  have hmlo : X / 2 < (m : ℝ) := by
    change F γ N / 2 < ((nu γ n + j : ℤ) : ℝ)
    rcases hj with rfl | rfl
    · simpa only [add_zero] using hfloor
    · push_cast
      linarith
  have hbound := hcase N hN₀ r hr hrP hsel m hev hmlo hm hg hemp hrz χ β hp hs hne hβ hlo hhi hz
  have hlog : 1 ≤ Real.log P := hN₁ N hN₁'
  have hX : 0 < X := Real.exp_pos _
  have hE : 0 < E := Real.exp_pos _
  have hmono := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (mul_nonneg hC.le (sub_nonneg.mpr hhi.le))) hX.le
  have herr : 0 ≤ 1 * X * E ^ (-(1 / 9 : ℝ)) := by positivity
  linarith only [hbound, hmono, herr]

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

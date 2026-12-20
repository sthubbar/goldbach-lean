module

public import LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelectedDecisions
public import LeanLab.Linnik.ExplicitFormula.Page

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (NoExceptionalReal)
open LeanLab.PNTPort.DirichletZF
open LeanLab.Linnik.ExplicitFormula (page_zeta_box page_log_Bt_le)

/-- LEAF. Class EASY. Gallagher 1970 page 336, display 26, and Montgomery and Vaughan
1975 page 357, Lemma 4.1. Absence of a real zero at cutoff `P` implies a zero-free
strip for those same conductors up to height `T ≥ P`, after reducing the strip constant.
AI wrote the Lean code. Goldbach is open. -/
theorem leaf_absent_zero_strip (a : ℝ) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ {P T : ℝ}, 2 ≤ P → P ≤ T → NoExceptionalReal a P →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ P → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≤ T → ρ.re < 1 - b / Real.log T := by
  obtain ⟨z, hz, hzeta⟩ := page_zeta_box
  obtain ⟨K, hK, hlog⟩ := page_log_Bt_le
  obtain ⟨c, c', hc, hc', hzf⟩ := zero_free_region_real
  let b := min a (min z (c / (2 * K)))
  have hb : 0 < b := lt_min ha (lt_min hz (by positivity))
  refine ⟨b, hb, ?_⟩
  intro P T hP hPT hnone q hq hqP χ hχ ρ hρ hheight
  have hT : 2 ≤ T := hP.trans hPT
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  by_contra! hnear
  by_cases hχone : χ = 1
  · have hq1 : q = 1 := by
      have hp := hχ
      rw [DirichletCharacter.isPrimitive_def, hχone, DirichletCharacter.conductor_one] at hp
      exact hp.symm
    subst q
    have hbz : b ≤ z := (min_le_right _ _).trans (min_le_left _ _)
    have hwidth := div_le_div_of_nonneg_right hbz hlogT.le
    rw [DirichletCharacter.LFunction_modOne_eq] at hρ
    exact hzeta hT ρ (by linarith) hheight hρ
  · rcases (hzf q χ hχone).1 ρ hρ with hregion | ⟨_, _, _, him⟩
    · have hBt : 0 < Real.log (Bt q ρ.im) := by
        linarith [one_le_log_Bt (N := q) ρ.im]
      have hcomp := hlog hT (hqP.trans hPT) hheight
      have hccomp := div_le_div_of_nonneg_left hc.le hBt hcomp
      have h2 : c / (K * Real.log T) = 2 * (c / (2 * K) / Real.log T) := by
        field_simp
      rw [h2] at hccomp
      have hbc : b ≤ c / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
      have hwidth := div_le_div_of_nonneg_right hbc hlogT.le
      have hpos : 0 < c / (2 * K) / Real.log T := by positivity
      linarith
    · have hwidth : b / Real.log T ≤ a / Real.log P := by
        refine (div_le_div_of_nonneg_right (min_le_left _ _) hlogT.le).trans ?_
        exact div_le_div_of_nonneg_left ha.le hlogP (Real.log_le_log (by linarith) hPT)
      have hr : ρ.re < 1 := by
        by_contra! hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχone) hge hρ
      have hreal : (ρ.re : ℂ) = ρ := by
        apply Complex.ext <;> simp [him]
      exact hnone q hq χ (Nat.one_le_iff_ne_zero.mpr hq.ne) hqP hχ ρ.re
        (by linarith) hr (hreal ▸ hρ)

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

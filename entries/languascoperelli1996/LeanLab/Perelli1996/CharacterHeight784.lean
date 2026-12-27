module

public import Mathlib
public import LeanLab.PNTPort.DirichletZF.U1482Jensen
public import LeanLab.PNTPort.ZetaZeros.GoodHeight

/-!
Davenport chapter 17 page 108 and Perelli and Pintz 1993 page 48 equation 22.
A common separated height for the sharp principal window formula.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Perelli1996.CharacterHeight784

open Finset Real
open LeanLab.PNTPort.DirichletZF (Z Z_pos)
open LeanLab.PNTPort.DirichletZF.U1482 (RW rw_count_zeta)
open LeanLab.PNTPort.ZetaZeros (exists_far ord_pos fe_strip)

/-- Davenport chapter 17 page 108. For all sufficiently large T a height in
its unit interval stays at least one over one hundred log of that height
from every zeta zero ordinate in the open strip. Reflected zeros can use
the same ordinate, so only the Jensen count in the right half is needed. -/
theorem good_height_eventually :
    ∃ T₀ : ℝ, 5 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ U ∈ Set.Icc T (T + 1),
      ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / (100 * Real.log U) ≤ |ρ.im - U| := by
  classical
  refine ⟨max 5 (96 * Z), le_max_left _ _, ?_⟩
  intro T hT
  have hT5 : 5 ≤ T := (le_max_left _ _).trans hT
  have hTZ : 96 * Z ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hZ0 := Z_pos
  have hlogT : 1 ≤ Real.log T := by
    apply (Real.le_log_iff_exp_le hT0).2
    linarith [Real.exp_one_lt_three]
  let τ := T + 1 / 2
  obtain ⟨hSfin, hcount⟩ := rw_count_zeta τ
  let S := hSfin.toFinset
  let G := S.image (fun ρ => 2 * ρ.im)
  have hS (ρ : ℂ) : ρ ∈ S ↔ ρ ∈ RW riemannZeta τ := Set.Finite.mem_toFinset _
  have hcard : (G.card : ℝ) ≤ ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    have himage : (G.card : ℝ) ≤ S.card := by
      exact_mod_cast (Finset.card_image_le (s := S) (f := fun ρ => 2 * ρ.im))
    refine himage.trans ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro ρ hρ
    have hz := (hS ρ).1 hρ
    have hne : ρ ≠ 1 := by
      intro he
      have hb : ρ.re < 1 := hz.2.2.1
      simp [he] at hb
    exact_mod_cast ord_pos hz.1 hne
  have hlog : Real.log (24 * Z * (|τ| + 4) ^ 2) ≤ 3 * Real.log T := by
    have hτ : |τ| = τ := abs_of_nonneg (by dsimp [τ]; linarith)
    have hτbound : |τ| + 4 ≤ 2 * T := by rw [hτ]; dsimp [τ]; linarith
    calc Real.log (24 * Z * (|τ| + 4) ^ 2) ≤ Real.log (T ^ 3) := by
          apply Real.log_le_log (by positivity [Z_pos])
          calc 24 * Z * (|τ| + 4) ^ 2 ≤ 24 * Z * (2 * T) ^ 2 := by gcongr
            _ = (96 * Z) * T ^ 2 := by ring
            _ ≤ T ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_right hTZ (sq_nonneg T)]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlog7 : (1 / 7 : ℝ) ≤ Real.log (7 / 6) := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 6) using 1; norm_num
  have hGc : (G.card : ℝ) ≤ 21 * Real.log T := by
    refine hcard.trans ((hcount S (fun ρ hρ => (hS ρ).1 hρ)).trans ?_)
    apply (div_le_iff₀ (by linarith : 0 < Real.log (7 / 6))).2
    have hL : 0 ≤ 21 * Real.log T := by linarith
    exact hlog.trans (by nlinarith only [mul_le_mul_of_nonneg_left hlog7 hL])
  obtain ⟨V, hV, hdist⟩ := exists_far G (2 * T + 1 / 2)
  let U := V / 2
  have hUlo : T + 1 / 4 ≤ U := by dsimp only [U]; linarith [hV.1]
  have hUhi : U ≤ T + 3 / 4 := by dsimp only [U]; linarith [hV.2]
  have hlogU : Real.log T ≤ Real.log U := Real.log_le_log hT0 (by linarith)
  have hlogU1 := hlogT.trans hlogU
  have hden : 4 * ((G.card : ℝ) + 1) ≤ 100 * Real.log U := by linarith
  have hnoise : 1 / (100 * Real.log U) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  refine ⟨U, ⟨by linarith, by linarith⟩, ?_⟩
  intro ρ hzero hβ hβ'
  by_cases hnear : T ≤ ρ.im ∧ ρ.im ≤ T + 1
  · have hτdist : |ρ.im - τ| ≤ 1 / 2 := by
      rw [abs_le]
      dsimp only [τ]
      constructor <;> linarith [hnear.1, hnear.2]
    have hmem : 2 * ρ.im ∈ G := by
      apply Finset.mem_image.mpr
      by_cases hr : 1 / 2 ≤ ρ.re
      · exact ⟨ρ, (hS ρ).2 ⟨hzero, hr, hβ', hτdist⟩, rfl⟩
      · let z : ℂ := 1 - (starRingEnd ℂ) ρ
        have hzre : z.re = 1 - ρ.re := by simp [z]
        have hzim : z.im = ρ.im := by simp [z]
        have hstar : riemannZeta ((starRingEnd ℂ) ρ) = 0 := by rw [riemannZeta_conj, hzero]; simp
        have hstrip : (starRingEnd ℂ) ρ ∈ LeanLab.PNTPort.ZetaZeros.strip := by
          simpa [LeanLab.PNTPort.ZetaZeros.strip] using And.intro hβ hβ'
        have hz : riemannZeta z = 0 := by
          change riemannZeta (1 - (starRingEnd ℂ) ρ) = 0
          rw [fe_strip hstrip, hstar, mul_zero]
        refine ⟨z, (hS z).2 ⟨hz, ?_, ?_, ?_⟩, by rw [hzim]⟩
        · rw [hzre]; linarith
        · rw [hzre]; linarith
        · rwa [hzim]
    have hd := hdist (2 * ρ.im) hmem
    have hdEq : |V - 2 * ρ.im| = 2 * |ρ.im - U| := by
      rw [abs_sub_comm, show 2 * ρ.im - V = 2 * (ρ.im - U) by dsimp [U]; ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hdEq] at hd
    calc 1 / (100 * Real.log U) ≤ 1 / (4 * ((G.card : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = (1 / (2 * ((G.card : ℝ) + 1))) / 2 := by rw [div_div]; congr 1; ring
      _ ≤ _ := by linarith
  · apply hnoise.trans
    rw [le_abs]
    by_cases hl : ρ.im < T
    · right
      linarith
    · left
      have hr : T + 1 < ρ.im := lt_of_not_ge (fun hm => hnear ⟨le_of_not_gt hl, hm⟩)
      linarith

example := (Classical.choose_spec good_height_eventually).2 _ le_rfl

end LeanLab.Perelli1996.CharacterHeight784

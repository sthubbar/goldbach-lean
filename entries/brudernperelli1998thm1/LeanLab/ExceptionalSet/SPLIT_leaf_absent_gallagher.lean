module

public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_prime_window
public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_zero_mass

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

open Finset
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (NoExceptionalReal)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (mv_gallagher_lemma43_statement)
open LeanLab.Linnik.ExplicitFormula (asmZ)

/-- Montgomery and Vaughan 1975 pages 357 and 358, Lemma 4.3 display 4.2,
in the exact no-exception form needed for their display 7.1. Use the per-character
window bound and sum its zero weights. AI wrote the Lean code. Goldbach is open. -/
theorem absent_gallagher_43 : mv_gallagher_lemma43_statement := by
  classical
  intro a ha
  obtain ⟨C, θ₁, hC, hθ₁, hwindow⟩ := leaf_absent_prime_window
  obtain ⟨c, D, θ₂, hc, hD, hθ₂, hmass⟩ := leaf_absent_zero_mass a ha
  refine ⟨c, (C + 1) * D, min θ₁ θ₂ / 6, hc, by positivity, by positivity, ?_⟩
  intro δ hδ hδ₀
  let θ := 6 * δ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < min θ₁ θ₂ := by dsimp [θ]; linarith
  obtain ⟨X₁, hX₁⟩ := hwindow θ hθ (hθ'.trans_le (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := hmass θ hθ (hθ'.trans_le (min_le_right _ _))
  refine ⟨max (max X₁ (N₂ : ℝ)) (max 2 (Real.exp (Real.log 2 / θ))), ?_⟩
  intro X hX hnone
  have hX₂ : (2 : ℝ) ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  let P := X ^ θ
  let N := ⌈X⌉₊
  let Q := (N : ℝ) ^ θ
  have hP : (2 : ℝ) ≤ P := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      show P = X ^ θ by rfl,
      Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    have hXexp : Real.exp (Real.log 2 / θ) ≤ X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    have hlog := (Real.le_log_iff_exp_le hX0).2 hXexp
    exact (div_le_iff₀ hθ).1 hlog
  have hXN : X ≤ N := Nat.le_ceil X
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hX₁' : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hN₂' : N₂ ≤ N := by
    exact_mod_cast ((le_max_right X₁ (N₂ : ℝ)).trans (le_max_left _ _)).trans (hX.trans hXN)
  have hw := hX₁ X hX₁' hP
  have hm := hN₂ N hN₂' P hP hPQ hnone
  let M : (r : ℕ) → DirichletCharacter ℂ r → ℝ
    | 0 => fun _ => 0
    | k + 1 => fun χ => C * (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3)
  refine ⟨M, ?_, ?_⟩
  · intro r hr hrP χ hχ x h hx hxX hh hhX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hkP : k < ⌊P⌋₊ := Nat.lt_of_succ_le (Nat.le_floor hrP)
    exact hw k hkP χ hχ x h hx hxX hh hhX
  · have hratio : c * Real.log X / Real.log P = c / θ := by
      have hlogX : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
      change c * Real.log X / Real.log (X ^ θ) = c / θ
      rw [Real.log_rpow hX0]
      field_simp
    change (∑ r ∈ Icc 1 ⌊P⌋₊,
        ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1) ≤
      (C + 1) * D * Real.exp (-(c * Real.log X / Real.log P))
    rw [hratio, ← neg_div]
    let f : ℕ → ℝ := fun r => ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1
    have hreindex : (∑ r ∈ Icc 1 ⌊P⌋₊, f r) = ∑ k ∈ range ⌊P⌋₊, f (k + 1) := by
      have hf : Icc 1 ⌊P⌋₊ = Ico (0 + 1) (⌊P⌋₊ + 1) := by
        ext n
        simp only [mem_Icc, mem_Ico, zero_add]
        omega
      rw [hf, ← sum_Ico_add', Nat.Ico_zero_eq_range]
    change (∑ r ∈ Icc 1 ⌊P⌋₊, f r) ≤ _
    rw [hreindex]
    have heq : ∑ k ∈ range ⌊P⌋₊, f (k + 1) = C * ∑ k ∈ range ⌊P⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
          (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [f, finsum_eq_sum_of_fintype, M, mul_sum]
      exact (Finset.sum_subtype _ (by simp)
        (fun χ : DirichletCharacter ℂ (k + 1) => C * (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3))).symm
    rw [heq]
    calc _ ≤ C * (D * Real.exp (-c / θ)) := mul_le_mul_of_nonneg_left hm hC
      _ ≤ (C + 1) * D * Real.exp (-c / θ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

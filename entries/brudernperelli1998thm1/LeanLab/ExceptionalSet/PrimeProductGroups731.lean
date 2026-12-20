module

public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Remainder66Split

/-!
Montgomery and Vaughan 1975, display 6.8. Source https://doi.org/10.4064/aa-27-1-353-370
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Finset DirichletCharacter
open Lemma2MVSplit (rem66_cchi rem66_group_sum)

open Classical in
/-- P0015 pages 360 and 362, Lemma 5.5 and display 6.8.
Grouping the two induced characters by their primitive conductors bounds
the absolute character kernel with two arbitrary nonnegative weights. -/
theorem weighted_character_group_bound731 (h : Lemma2MVSplit.rem66_lemma55_statement) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 1 ≤ n →
      ∀ (Wf Vf : (r : ℕ) → DirichletCharacter ℂ r → ℝ),
        (∀ r ψ, 0 ≤ Wf r ψ) → (∀ r ψ, 0 ≤ Vf r ψ) →
        (∑ q ∈ Icc 1 N, ∑ ξ : DirichletCharacter ℂ q, ∑ ξ' : DirichletCharacter ℂ q,
          (‖rem66_cchi (ξ * ξ') (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ξ'⁻¹ 1‖ /
            (q.totient : ℝ) ^ 2) * Wf ξ.conductor ξ.primitiveCharacter *
            Vf ξ'.conductor ξ'.primitiveCharacter) ≤
          C * ((n : ℝ) / (n.totient : ℝ)) *
            ((∑ r ∈ Icc 1 N, ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wf r ψ.1) *
            (∑ r ∈ Icc 1 N, ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Vf r ψ.1)) := by
  obtain ⟨C, hC, h55⟩ := h
  refine ⟨C, hC, fun N n hn Wf Vf hWf hVf => ?_⟩
  set ρ := (n : ℝ) / (n.totient : ℝ)
  set G : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℝ := fun q ξ ξ' =>
    ‖rem66_cchi (ξ * ξ') (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ξ'⁻¹ 1‖ /
      (q.totient : ℝ) ^ 2 with hG
  set E : ℕ → ℕ → ℕ → ℝ := fun q r₁ r₂ => if h : r₁ ∣ q ∧ r₂ ∣ q then
      ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) * Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1
      else 0 with hE
  have step1 : ∀ q ∈ Icc 1 N, (∑ ξ : DirichletCharacter ℂ q, ∑ ξ' : DirichletCharacter ℂ q,
      G q ξ ξ' * Wf ξ.conductor ξ.primitiveCharacter * Vf ξ'.conductor ξ'.primitiveCharacter) = ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, E q r₁ r₂ := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqN : q ≤ N := (mem_Icc.mp hq).2
    simp_rw [rem66_group_sum hq1 N hqN _ Vf]
    rw [sum_comm]
    have e2 : ∀ r₂ ∈ Icc 1 N, (∑ χ : DirichletCharacter ℂ q, if h : r₂ ∣ q then
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q χ (changeLevel h ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Vf r₂ ψ₂.1
        else 0) = ∑ r₁ ∈ Icc 1 N, E q r₁ r₂ := by
      intro r₂ _
      by_cases h2 : r₂ ∣ q
      · simp only [dif_pos h2]
        have e3 : ∀ χ : DirichletCharacter ℂ q, ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            G q χ (changeLevel h2 ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Vf r₂ ψ₂.1 =
            (∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
              G q χ (changeLevel h2 ψ₂.1) * Vf r₂ ψ₂.1) * Wf χ.conductor χ.primitiveCharacter := by
          intro χ; rw [sum_mul]; refine sum_congr rfl (fun ψ₂ _ => by ring)
        simp_rw [e3]
        rw [rem66_group_sum hq1 N hqN _ Wf]
        refine sum_congr rfl (fun r₁ _ => ?_)
        by_cases h1 : r₁ ∣ q
        · simp only [hE, dif_pos h1, dif_pos (And.intro h1 h2), sum_mul]
          refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => ?_))
          ring
        · simp only [hE, dif_neg h1]
          rw [dif_neg (fun h => h1 h.1)]
      · simp only [dif_neg h2, sum_const_zero]
        refine (sum_eq_zero (fun r₁ _ => ?_)).symm
        simp only [hE]; rw [dif_neg (fun h => h2 h.2)]
    rw [sum_congr rfl e2, sum_comm]
  rw [sum_congr rfl step1, sum_comm]
  rw [sum_congr rfl (fun r₁ _ => sum_comm)]
  -- now Σ_{r₁} Σ_{r₂} Σ_q E q r₁ r₂
  set w : ℕ → ℝ := fun r => ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wf r ψ.1
    with hw
  set v : ℕ → ℝ := fun r => ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Vf r ψ.1
    with hv
  have hbound : ∀ r₁ ∈ Icc 1 N, ∀ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂ ≤ C * ρ * (w r₁ * v r₂) := by
    intro r₁ _ r₂ _
    set K : ℕ → {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive} →
        {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive} → ℝ := fun q ψ₁ ψ₂ =>
      if h : r₁ ∣ q ∧ r₂ ∣ q then G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) else 0
      with hK
    have eq1 : ∑ q ∈ Icc 1 N, E q r₁ r₂ =
        ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
          ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            (∑ q ∈ Icc 1 N, K q ψ₁ ψ₂) * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) := by
      calc ∑ q ∈ Icc 1 N, E q r₁ r₂
          = ∑ q ∈ Icc 1 N, ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) := by
            refine sum_congr rfl (fun q _ => ?_)
            by_cases h : r₁ ∣ q ∧ r₂ ∣ q
            · simp only [hE, hK, dif_pos h]
              refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => by ring))
            · simp only [hE, hK, dif_neg h, zero_mul, sum_const_zero]
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) := sum_comm
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
                K q ψ₁ ψ₂ * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) :=
            sum_congr rfl (fun ψ₁ _ => sum_comm)
        _ = _ := by simp only [sum_mul]
    rw [eq1]
    have hw1 : w r₁ * v r₂ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1 := by
      simp only [hw, hv]; rw [sum_mul_sum]
    rw [hw1, mul_sum]
    refine sum_le_sum (fun ψ₁ _ => ?_)
    rw [mul_sum]
    refine sum_le_sum (fun ψ₂ _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hWf _ _) (hVf _ _))
    have h1 := h55 r₁ r₂ ψ₁.1 ψ₂.1 ψ₁.2 ψ₂.2 (-(n : ℤ)) (by omega) N
    have hnat : (-(n : ℤ)).natAbs = n := by simp
    rw [hnat] at h1
    exact h1
  calc ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂
      ≤ ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, C * ρ * (w r₁ * v r₂) :=
        sum_le_sum (fun r₁ h1 => sum_le_sum (fun r₂ h2 => hbound r₁ h1 r₂ h2))
    _ = C * ρ * ((∑ r ∈ Icc 1 N, w r) * (∑ r ∈ Icc 1 N, v r)) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl (fun r₁ _ => ?_)
        rw [mul_sum]

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

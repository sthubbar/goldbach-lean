module

public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_zero_strip
public import LeanLab.Linnik.ExplicitFormula.Assembly

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

open Finset
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (NoExceptionalReal)
open LeanLab.Linnik.ExplicitFormula

/-- LEAF. Class MEDIUM. Gallagher 1970 page 338, estimate after display 30.
The multiplicity-weighted zero sum and the error per character have an exponential
saving. The auxiliary height and base are from the existing explicit formula proof.
AI wrote the Lean code. Goldbach is open. -/
theorem leaf_absent_zero_mass (a : ℝ) (ha : 0 < a) :
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ → NoExceptionalReal a P →
        let Q := (N : ℝ) ^ θ
        ∑ k ∈ range ⌊P⌋₊,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
            (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3) ≤ C * Real.exp (-c / θ) := by
  classical
  obtain ⟨b, hb, hstrip⟩ := leaf_absent_zero_strip a ha
  obtain ⟨c, C, θ₁, hc, hC, hθ₁, hmass⟩ := zero_sum_density_layer b hb
  refine ⟨c, C + 2, min θ₁ (1 / 11), hc, by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  obtain ⟨N₁, hN₁⟩ := hmass θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max N₁ (max 2 ⌈Real.exp (c / θ ^ 2)⌉₊), ?_⟩
  intro N hN P hP hPQ hnone Q
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2n : 2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2n
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hθ11 : θ ≤ 1 / 11 := hθ₀.le.trans (min_le_right _ _)
  let Y := (N : ℝ) / Q ^ 8
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hQ11 : Q ^ 11 ≤ (N : ℝ) := by
    dsimp [Q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    calc (N : ℝ) ^ (θ * (11 : ℕ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          norm_num
          linarith
      _ = (N : ℝ) := Real.rpow_one _
  have hY : Q ^ 3 ≤ Y := by
    apply (le_div_iff₀ (by positivity : 0 < Q ^ 8)).2
    simpa only [← pow_add] using hQ11
  have hYi : Y⁻¹ ≤ Q⁻¹ ^ 3 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hY
  have hlog : c / θ ^ 2 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hN0).2
    have hn : ⌈Real.exp (c / θ ^ 2)⌉₊ ≤ N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hQi : Q⁻¹ ≤ Real.exp (-c / θ) := by
    dsimp [Q]
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hlog hθ.le
    have e : c / θ ^ 2 * θ = c / θ := by field_simp
    rw [e] at h
    rw [neg_div]
    linarith
  let S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ := fun k χ =>
    if k < ⌊P⌋₊ ∧ χ.IsPrimitive then (zerosTo χ (Q ^ 10)).filter (fun ρ => 0 < ρ.re) else ∅
  have hS : ∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ Q ^ 10 ∧ (|ρ.im| ≤ Q ^ 5 → ρ.re < 1 - b / Real.log (Q ^ 5)) := by
    intro k χ ρ hρ
    simp only [S] at hρ
    split_ifs at hρ with hcnd
    · obtain ⟨hρz, hρpos⟩ := mem_filter.mp hρ
      obtain ⟨⟨hzero, _, hne⟩, hheight⟩ := asm_mem_zerosTo hρz
      have hq : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hcnd.1)).trans (Nat.floor_le (by linarith))
      have hT : P ≤ Q ^ 5 := hPQ.trans (le_self_pow₀ hQ1 (by norm_num))
      refine ⟨hzero, hρpos, ?_, hheight, hstrip hP hT hnone (k + 1) hq χ hcnd.2 ρ hzero⟩
      by_contra! hge
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne) hge hzero
    · simp at hρ
  have hmass' := hN₁ N hN₁' S hS
  have hfloor : ⌊P⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_le_floor hPQ
  have hsub : range ⌊P⌋₊ ⊆ range ⌊Q⌋₊ := range_mono hfloor
  have hnonneg : ∀ k (χ : DirichletCharacter ℂ (k + 1)),
      0 ≤ ∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * Y ^ (ρ.re - 1) := by
    intro k χ
    exact sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
  have hmassP : ∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * Y ^ (ρ.re - 1) ≤ C * Real.exp (-c / θ) :=
    (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sum_nonneg (fun χ _ => hnonneg k χ)).trans hmass'
  have hstep : ∀ k ∈ range ⌊P⌋₊, ∀ χ : DirichletCharacter ℂ (k + 1), χ.IsPrimitive →
      asmZ k χ 0 0 N Q + Q⁻¹ ^ 3 ≤
        (∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * Y ^ (ρ.re - 1)) + 2 * Q⁻¹ ^ 3 := by
    intro k hk χ hχ
    have hS' : S k χ = (zerosTo χ (Q ^ 10)).filter (fun ρ => 0 < ρ.re) := by
      simp [S, mem_range.mp hk, hχ]
    rw [hS']
    have h := asm_zsum_split hχ (Q ^ 10) Y hY0 (fun ρ => (mult χ ρ : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun _ => le_rfl)
    simp only [asmZ, Nat.add_one_ne_zero, false_and, ite_false, sub_zero]
    change (∑ ρ ∈ zerosTo χ (Q ^ 10), (mult χ ρ : ℝ) * Y ^ (ρ.re - 1)) + _ ≤ _
    linarith
  have hcount : ∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        (2 * Q⁻¹ ^ 3) ≤ 2 * Real.exp (-c / θ) := by
    have hfloor' := (Nat.floor_le (by linarith : 0 ≤ P)).trans hPQ
    calc _ = ∑ k ∈ range ⌊P⌋₊,
          (((univ : Finset (DirichletCharacter ℂ (k + 1))).filter
            (fun χ => χ.IsPrimitive)).card : ℝ) * (2 * Q⁻¹ ^ 3) := by
          apply sum_congr rfl
          intro k _
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range ⌊P⌋₊, Q * (2 * Q⁻¹ ^ 3) := by
          apply sum_le_sum
          intro k hk
          have hcard := (asm_card_prim_le k).trans (Nat.succ_le_of_lt (mem_range.mp hk))
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hfloor') (by positivity)
      _ = (⌊P⌋₊ : ℝ) * (Q * (2 * Q⁻¹ ^ 3)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ Q * (Q * (2 * Q⁻¹ ^ 3)) := mul_le_mul_of_nonneg_right hfloor' (by positivity)
      _ = 2 * Q⁻¹ := by field_simp
      _ ≤ 2 * Real.exp (-c / θ) := by linarith
  refine (sum_le_sum fun k hk => sum_le_sum fun χ hχ => hstep k hk χ (mem_filter.mp hχ).2).trans ?_
  simp only [sum_add_distrib]
  linarith

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

module

public import Mathlib

/-!
P0083 Perelli 1996, page 477: the singular series `𝔖(n)` of `Statements.lean` converges as a
product for every `n ≠ 0`, and `𝔖(n) ≥ 1` for every even `n ≠ 0`. The lower bound is the
classical one: the factor at `2` is `2`, and `∏_{p ≥ 3} (1 - 1/(p-1)²) ≥ ∏_{p=3}^{M} … =
M / (2(M-1)) > 1/2` by telescoping over all integers.
AI-written Lean code, Claude, 2026-10-19. Checked only by the Lean kernel.
Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.Perelli1996.B
open Finset Real Filter Topology

attribute [local instance] Classical.propDecidable

/-- Telescoping: `∏_{p=3}^{M} (1 - 1/(p-1)²) = M / (2(M-1))` for `M ≥ 2`. -/
theorem tele (M : ℕ) (hM : 2 ≤ M) :
    ∏ p ∈ Icc 3 M, (1 - 1 / ((p : ℝ) - 1) ^ 2) = (M : ℝ) / (2 * ((M : ℝ) - 1)) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.prod_insert (by simp), ih]
    have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have h1 : (M : ℝ) - 1 ≠ 0 := by intro h; linarith
    have h2 : ((M + 1 : ℕ) : ℝ) - 1 = M := by push_cast; ring
    rw [h2]
    have h3 : (M : ℝ) ≠ 0 := by intro h; linarith
    field_simp
    push_cast
    ring

/-- Over any finite set `T` of integers `≥ 3`, `∏ (1 - 1/(p-1)²) ≥ 1/2`. -/
theorem prod_ge_half (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    (1 : ℝ) / 2 ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  set M := max 2 (T.sup id) with hMdef
  have hM : 2 ≤ M := le_max_left _ _
  have hsub : T ⊆ Icc 3 M := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨hT p hp, le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)⟩
  have hfac : ∀ p ∈ Icc 3 M, 0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧ 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1
    have h4 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h5 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one h4]; nlinarith
    exact ⟨by linarith, by linarith [one_div_pos.2 h4]⟩
  have hsplit := Finset.prod_sdiff hsub (f := fun p : ℕ => 1 - 1 / ((p : ℝ) - 1) ^ 2)
  have hle : ∏ p ∈ Icc 3 M \ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp => (hfac p (Finset.sdiff_subset hp)).1)
      (fun p hp => (hfac p (Finset.sdiff_subset hp)).2)
  have hnn : 0 ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
    Finset.prod_nonneg (fun p hp => (hfac p (hsub hp)).1)
  have htele := tele M hM
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hhalf : (1 : ℝ) / 2 ≤ (M : ℝ) / (2 * ((M : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  calc (1 : ℝ) / 2 ≤ ∏ p ∈ Icc 3 M, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by rw [htele]; exact hhalf
    _ = (∏ p ∈ Icc 3 M \ T, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
          ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := hsplit.symm
    _ ≤ 1 * ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by gcongr
    _ = _ := one_mul _

end LeanLab.Perelli1996.B


module

public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.ArcMain611
public import LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit

/-!
P0015 page 364 display 6.10 tilde. The discrete partial summation step.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroAbel728
open Finset

/-- LEAF. P0015 page 364 display 6.10 tilde. Class MEDIUM.
Discrete partial summation preserves a uniform partial sum bound under
nonnegative decreasing weights, with the first weight as factor. -/
theorem norm_weighted_sum728 (f : ℕ → ℝ) (g : ℕ → ℂ) (n : ℕ) (B : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hmono : Antitone f) (hB : 0 ≤ B)
    (hg : ∀ k, k ≤ n → ‖∑ i ∈ range k, g i‖ ≤ B) :
    ‖∑ i ∈ range n, f i • g i‖ ≤ f 0 * B := by
  cases n with
  | zero => simpa using mul_nonneg (hf 0) hB
  | succ n =>
    rw [Finset.sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    calc
      _ ≤ ‖f n • ∑ i ∈ range (n + 1), g i‖ +
          ‖∑ i ∈ range n, (f (i + 1) - f i) • ∑ j ∈ range (i + 1), g j‖ :=
        norm_sub_le _ _
      _ ≤ f n * B + ∑ i ∈ range n, (f i - f (i + 1)) * B := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf n)]
          exact mul_le_mul_of_nonneg_left (hg _ le_rfl) (hf n)
        · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hmono (by omega)))]
          have hi' : i + 1 ≤ n + 1 := by have := mem_range.mp hi; omega
          simpa only [neg_sub] using
            mul_le_mul_of_nonneg_left (hg _ hi') (sub_nonneg.mpr (hmono (by omega)))
      _ = f 0 * B := by
        rw [← Finset.sum_mul, Finset.sum_range_sub']
        ring

/-- LEAF. P0015 page 364 display 6.10 tilde. Class MEDIUM.
Partial summation gives the reciprocal distance bound for the exceptional
polynomial because its positive coefficients decrease and are at most one. -/
theorem tilde_pointwise728 (β P X η : ℝ) (hβ : β ≤ 1)
    (hη0 : 0 < |η|) (hη1 : |η| ≤ 1 / 2) :
    ‖Lemma3MVSplit.Ttilde β P X η‖ ≤ 1 / (2 * |η|) := by
  classical
  let A := ⌊P⌋₊
  let B := ⌊X⌋₊
  by_cases hAB : A ≤ B
  swap
  · have he : Ioc A B = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    change ‖-(∑ j ∈ Ioc A B, (((j : ℝ) ^ (β - 1) : ℝ) : ℂ) *
      U1539.eC (η * j))‖ ≤ _
    rw [he, sum_empty, neg_zero, norm_zero]
    positivity
  have hsum (v : ℕ → ℂ) (k : ℕ) :
      (∑ i ∈ range k, v (A + 1 + i)) = ∑ j ∈ Ioc A (A + k), v j := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  let f : ℕ → ℝ := fun i => (A + 1 + i : ℝ) ^ (β - 1)
  let g : ℕ → ℂ := fun i => LeanLab.ExceptionalSet.U1539.eC (η * (A + 1 + i))
  have hf : ∀ i, 0 ≤ f i := fun i => Real.rpow_nonneg (by positivity) _
  have hmono : Antitone f := by
    intro i j hij
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_left hij (A + 1))
    linarith
  have hf0 : f 0 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) A; linarith) (by linarith)
  have hg : ∀ k, k ≤ B - A → ‖∑ i ∈ range k, g i‖ ≤ 1 / (2 * |η|) := by
    intro k hk
    have he : (∑ i ∈ range k, g i) =
        ∑ j ∈ Ioc A (A + k), LeanLab.ExceptionalSet.U1539.eC (η * j) := by
      simpa only [g, Nat.cast_add, Nat.cast_one] using
        hsum (fun j => LeanLab.ExceptionalSet.U1539.eC (η * j)) k
    rw [he]
    exact Lemma2MV.arc611_T_bound A (A + k) (by omega) η hη0 hη1
  have hb := norm_weighted_sum728 f g (B - A) (1 / (2 * |η|)) hf hmono (by positivity) hg
  have he : (∑ i ∈ range (B - A), f i • g i) =
      ∑ j ∈ Ioc A B, (((j : ℝ) ^ (β - 1) : ℝ) : ℂ) *
        LeanLab.ExceptionalSet.U1539.eC (η * j) := by
    have hh := hsum (fun j => (((j : ℝ) ^ (β - 1) : ℝ) : ℂ) *
      LeanLab.ExceptionalSet.U1539.eC (η * j)) (B - A)
    simpa [f, g, Nat.add_sub_of_le hAB, Complex.real_smul] using hh
  rw [he] at hb
  rw [Lemma3MVSplit.Ttilde, norm_neg]
  exact hb.trans (by simpa using mul_le_mul_of_nonneg_right hf0 (by positivity : 0 ≤ 1 / (2 * |η|)))

end LeanLab.ExceptionalSet.UpJ200.NearZeroAbel728

module

public import LeanLab.ExceptionalSet.WindowParseval264
public import LeanLab.PNTPort.DirichletZF.U1482Jensen
public import LeanLab.PerelliPintz1992.ZeroPairSum97

/-!
P0070, pages 363 to 366, fine steps behind 27 to 34.
Analytic finiteness uses Mathlib and does not use a density theorem.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.PerelliPintz1992.Section6
open Real Filter Topology Set Metric MeasureTheory
/-- Page 366, the symmetric pair kernel in 32 is bounded by a single weighted sum
when its multiplicity weighted row sums are bounded by B. -/
theorem weighted_zero_pair_schur {ι : Type*} (Z : Finset ι) (m w : ι → ℝ) (t : ι → ℝ) (B : ℝ)
    (hm : ∀ i ∈ Z, 0 ≤ m i)
    (hrow : ∀ i ∈ Z, ∑ j ∈ Z, m j / max 1 |t i - t j| ≤ B) :
    (∑ i ∈ Z, ∑ j ∈ Z, m i * m j * w i * w j / max 1 |t i - t j|) ≤ B * ∑ i ∈ Z, m i * w i ^ 2 := by
  have hpt (i : ι) (hi : i ∈ Z) (j : ι) (hj : j ∈ Z) : 2 * (m i * m j * w i * w j / max 1 |t i - t j|) ≤
      (m i * m j * w i ^ 2 + m i * m j * w j ^ 2) / max 1 |t i - t j| := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg (hm i hi) (hm j hj)) (sq_nonneg (w i - w j))]) (by positivity)
  have heq : (∑ i ∈ Z, ∑ j ∈ Z, (m i * m j * w i ^ 2 + m i * m j * w j ^ 2) / max 1 |t i - t j|) =
      2 * ∑ i ∈ Z, (m i * w i ^ 2) * (∑ j ∈ Z, m j / max 1 |t i - t j|) := by
    simp_rw [add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => m i * m j * w j ^ 2 / max 1 |t i - t j|)]
    have hh : (∑ i ∈ Z, ∑ j ∈ Z, m i * m j * w i ^ 2 / max 1 |t i - t j|) =
        ∑ i ∈ Z, (m i * w i ^ 2) * (∑ j ∈ Z, m j / max 1 |t i - t j|) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hh' : (∑ j ∈ Z, ∑ i ∈ Z, m i * m j * w j ^ 2 / max 1 |t i - t j|) =
        ∑ j ∈ Z, (m j * w j ^ 2) * (∑ i ∈ Z, m i / max 1 |t j - t i|) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_sub_comm]
      ring
    rw [hh, hh']
    ring
  have hp : 2 * (∑ i ∈ Z, ∑ j ∈ Z, m i * m j * w i * w j / max 1 |t i - t j|) ≤
      2 * ∑ i ∈ Z, (m i * w i ^ 2) * (∑ j ∈ Z, m j / max 1 |t i - t j|) := by
    rw [← heq]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
  have hr : (∑ i ∈ Z, (m i * w i ^ 2) * (∑ j ∈ Z, m j / max 1 |t i - t j|)) ≤
      B * ∑ i ∈ Z, m i * w i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (hm i hi) (sq_nonneg (w i)))
  linarith

/-- Page 366, the unit height counting step before 33.
An absolute height gap bin lies in two intervals of length one. -/
theorem unit_bin_mass_bound {ι : Type*} [DecidableEq ι] (Z : Finset ι) (m t : ι → ℝ) (ξ B : ℝ) (k : ℕ)
    (hm : ∀ j ∈ Z, 0 ≤ m j)
    (hunit : ∀ τ : ℝ, ∑ j ∈ Z.filter (fun j => |t j - τ| ≤ 1 / 2), m j ≤ B) :
    (∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k), m j) ≤ 2 * B := by
  let P := Z.filter (fun j => |t j - (ξ + (k : ℝ) + 1 / 2)| ≤ 1 / 2)
  let M := Z.filter (fun j => |t j - (ξ - (k : ℝ) - 1 / 2)| ≤ 1 / 2)
  have hsub : Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k) ⊆ P ∪ M := by
    intro j hj
    obtain ⟨hjZ, hjk⟩ := Finset.mem_filter.mp hj
    have hl := Nat.floor_le (abs_nonneg (t j - ξ))
    have hu := Nat.lt_floor_add_one |t j - ξ|
    rw [hjk] at hl hu
    rcases le_total ξ (t j) with hp | hp
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_filter.mpr
      refine ⟨hjZ, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hp)] at hl hu
      rw [abs_le]
      constructor <;> linarith
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨hjZ, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hp)] at hl hu
      rw [abs_le]
      constructor <;> linarith
  have hnonneg : ∀ j ∈ P ∪ M, 0 ≤ m j := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hm j (Finset.mem_filter.mp hj).1
    · exact hm j (Finset.mem_filter.mp hj).1
  calc
    _ ≤ ∑ j ∈ P ∪ M, m j := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnonneg j hj)
    _ ≤ (∑ j ∈ P, m j) + ∑ j ∈ M, m j := by
      have hh := Finset.sum_union_inter (s₁ := P) (s₂ := M) (f := m)
      have hn : 0 ≤ ∑ j ∈ P ∩ M, m j := Finset.sum_nonneg (fun j hj =>
        hm j (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1)
      linarith
    _ ≤ 2 * B := by linarith [hunit (ξ + (k : ℝ) + 1 / 2), hunit (ξ - (k : ℝ) - 1 / 2)]

/-- Page 366, the harmonic summation step before 33 with an explicit constant four.
A bound B on every unit interval gives a row bound four B times one plus log of K plus one. -/
theorem zero_kernel_row_bound {ι : Type*} [DecidableEq ι] (Z : Finset ι) (m t : ι → ℝ) (ξ B : ℝ) (K : ℕ)
    (hm : ∀ j ∈ Z, 0 ≤ m j) (hB : 0 ≤ B)
    (hheight : ∀ j ∈ Z, |t j - ξ| ≤ K)
    (hunit : ∀ τ : ℝ, ∑ j ∈ Z.filter (fun j => |t j - τ| ≤ 1 / 2), m j ≤ B) :
    (∑ j ∈ Z, m j / max 1 |t j - ξ|) ≤ 4 * B * (1 + log (K + 1)) := by
  let J := Finset.range (K + 1)
  have hmap : ∀ j ∈ Z, ⌊|t j - ξ|⌋₊ ∈ J := by
    intro j hj
    apply Finset.mem_range.mpr
    have hf := Nat.floor_mono (hheight j hj)
    rw [Nat.floor_natCast] at hf
    omega
  have hgroup : (∑ j ∈ Z, m j / max 1 |t j - ξ|) =
      ∑ k ∈ J, ∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k),
        m j / max 1 |t j - ξ| := by
    exact (Finset.sum_fiberwise_of_maps_to hmap (fun j => m j / max 1 |t j - ξ|)).symm
  have hbin (k : ℕ) : (∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k),
      m j / max 1 |t j - ξ|) ≤ (2 * B) / max 1 (k : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k), m j / max 1 (k : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hjZ, hjk⟩ := Finset.mem_filter.mp hj
        have hl := Nat.floor_le (abs_nonneg (t j - ξ))
        rw [hjk] at hl
        exact div_le_div_of_nonneg_left (hm j hjZ) (by positivity) (max_le_max_left 1 hl)
      _ = (∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k), m j) / max 1 (k : ℝ) := by
        rw [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (unit_bin_mass_bound Z m t ξ B k hm hunit) (by positivity)
  have hrecip (k : ℕ) : 1 / max 1 (k : ℝ) ≤ 2 / (k + 1 : ℝ) := by
    have hk := Nat.cast_nonneg (α := ℝ) k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases k with _ | k
    · norm_num
    · have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      rw [max_eq_right h1]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ = ∑ k ∈ J, ∑ j ∈ Z.filter (fun j => ⌊|t j - ξ|⌋₊ = k), m j / max 1 |t j - ξ| := hgroup
    _ ≤ ∑ k ∈ J, (2 * B) / max 1 (k : ℝ) := Finset.sum_le_sum (fun k hk => hbin k)
    _ ≤ ∑ k ∈ J, (2 * B) * (2 / (k + 1 : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hrecip k) (by positivity : 0 ≤ 2 * B)
    _ = 4 * B * (harmonic (K + 1) : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add, Nat.cast_one]
      dsimp only [J]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    _ ≤ _ := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (K + 1)) (by positivity : 0 ≤ 4 * B)

end LeanLab.PerelliPintz1992.Section6

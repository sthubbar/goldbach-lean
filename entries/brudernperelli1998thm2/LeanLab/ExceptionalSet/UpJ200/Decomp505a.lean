module

public import LeanLab.ExceptionalSet.UpJ200.Decomp527a
public import LeanLab.ExceptionalSet.UpJ200.Decomp509a
public import LeanLab.ExceptionalSet.UpJ200.Decomp371a

/-!
P0082 page362 Lemma7 and page367 displays29 and30.
Source: https://doi.org/10.5802/aif.1621
The even lower bound and the two odd moments are separate OPEN inputs.
The elementary assembly remains CONDITIONAL ON these inputs.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Decomp505a

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu nuOdd calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 page362 before Lemma6. The even member of the adjacent pair. -/
noncomputable def evenIndex (γ : ℝ) (n : ℕ) : ℤ :=
  if Even (nu γ n) then nu γ n else nu γ n + 1

/-- P0082 page362 first sentence of the Lemma7 proof.
The even and odd members give the original adjacent sum. -/
theorem adjacent_sum (f : ℤ → ℂ) (γ : ℝ) (n : ℕ) :
    f (evenIndex γ n) + f (nuOdd γ n) = f (nu γ n) + f (nu γ n + 1) := by
  by_cases he : Even (nu γ n)
  · have ho : ¬ Odd (nu γ n) := Int.not_odd_iff_even.mpr he
    simp [evenIndex, nuOdd, he, ho]
  · have ho : Odd (nu γ n) := Int.not_even_iff_odd.mp he
    simp [evenIndex, nuOdd, he, ho, add_comm]

/-- P0082 page362 Lemma7 bookkeeping.
A small pair forces a small even part or a large odd norm. -/
theorem bad_pair_count {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (T : ℝ) :
    (s.filter (fun n => (f n + g n).re < T)).card ≤
      (s.filter (fun n => (f n).re < 2 * T)).card +
        (s.filter (fun n => T < ‖g n‖)).card := by
  classical
  have hsub : s.filter (fun n => (f n + g n).re < T) ⊆
      s.filter (fun n => (f n).re < 2 * T) ∪ s.filter (fun n => T < ‖g n‖) := by
    intro n hn
    simp only [mem_filter, mem_union] at hn ⊢
    by_cases hf : (f n).re < 2 * T
    · exact Or.inl ⟨hn.1, hf⟩
    · right
      refine ⟨hn.1, ?_⟩
      have hr := (abs_le.mp (Complex.abs_re_le_norm (g n))).1
      simp only [Complex.add_re] at hn
      by_contra hg
      have hff := le_of_not_gt hf
      have hgg := le_of_not_gt hg
      linarith
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- P0082 page367 after displays29 and30. The finite second moment
bounds the number of odd coefficients above any positive threshold. -/
theorem norm_bad_count {ι : Type*} (s : Finset ι) (f : ι → ℂ) (T A : ℝ)
    (hT : 0 < T) (hm : (∑ n ∈ s, ‖f n‖ ^ 2) ≤ A) :
    ((s.filter (fun n => T < ‖f n‖)).card : ℝ) * T ^ 2 ≤ A := by
  classical
  calc
    _ = ∑ _n ∈ s.filter (fun n => T < ‖f n‖), T ^ 2 := by simp
    _ ≤ ∑ n ∈ s.filter (fun n => T < ‖f n‖), ‖f n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      exact pow_le_pow_left₀ hT.le (Finset.mem_filter.mp hn).2.le 2
    _ ≤ ∑ n ∈ s, ‖f n‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ A := hm

/-- P0082 page362 Lemma7 using the page367 odd moment.
The sharper finite count constant is four because no tail approximation is used. -/
theorem odd_bad_count (s : Finset ℕ) (f : ℕ → ℂ)
    (c B X E : ℝ) (N : ℕ) (hc : 0 < c) (hB : 0 ≤ B) (hX : 0 < X) (hE : 1 ≤ E)
    (hm : (∑ n ∈ s, ‖f n‖ ^ 2) ≤ B * N * X ^ 2 * E ^ (-(1 / 3 : ℝ))) :
    ((s.filter (fun n => c / 2 * X * E ^ (-(1 / 10 : ℝ)) < ‖f n‖)).card : ℝ) ≤
      (4 * B / c ^ 2) * N * E ^ (-(1 / 12 : ℝ)) := by
  classical
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  let T := c / 2 * X * E ^ (-(1 / 10 : ℝ))
  have hT : 0 < T := by dsimp [T]; positivity
  have hh := norm_bad_count s f T
    (B * N * X ^ 2 * E ^ (-(1 / 3 : ℝ))) hT hm
  have hp : E ^ (-(1 / 3 : ℝ)) ≤
      E ^ (-(1 / 12 : ℝ)) * (E ^ (-(1 / 10 : ℝ))) ^ 2 := by
    rw [← Real.rpow_mul_natCast hE0.le, ← Real.rpow_add hE0]
    exact Real.rpow_le_rpow_of_exponent_le hE (by norm_num)
  have hf : B * (N : ℝ) * X ^ 2 * E ^ (-(1 / 3 : ℝ)) ≤
      ((4 * B / c ^ 2) * N * E ^ (-(1 / 12 : ℝ))) * T ^ 2 := by
    calc
      _ ≤ B * N * X ^ 2 * (E ^ (-(1 / 12 : ℝ)) * (E ^ (-(1 / 10 : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by
        dsimp [T]
        field_simp [hc.ne']
        ring
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hT)).mp (hh.trans hf)

/-- P0082 page367 displays29 and30, derived statement audit.
A small moment about zero does not give a small moment about X divided by two.
The two moment bounds must together pay for the full size of the index set. -/
theorem norm_centered_obstruction {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (X A B : ℝ) (hnorm : (∑ n ∈ s, ‖f n‖ ^ 2) ≤ A)
    (hcentered : (∑ n ∈ s, (X / 2 - (f n).re) ^ 2) ≤ B) :
    (s.card : ℝ) * X ^ 2 ≤ 8 * (A + B) := by
  have hp (n : ι) : X ^ 2 ≤ 8 * (‖f n‖ ^ 2 + (X / 2 - (f n).re) ^ 2) := by
    have hr : (f n).re ^ 2 ≤ ‖f n‖ ^ 2 := by
      simpa only [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg (f n).re) (Complex.abs_re_le_norm (f n)) 2
    nlinarith [sq_nonneg (X - 4 * (f n).re)]
  calc
    _ = ∑ _n ∈ s, X ^ 2 := by simp
    _ ≤ ∑ n ∈ s, 8 * (‖f n‖ ^ 2 + (X / 2 - (f n).re) ^ 2) :=
      sum_le_sum (fun n _ => hp n)
    _ = 8 * ((∑ n ∈ s, ‖f n‖ ^ 2) +
        ∑ n ∈ s, (X / 2 - (f n).re) ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 8 * (A + B) := by linarith

/-- P0082 page367 displays29 and30, concrete logical counterexample.
The zero odd coefficient has zero moment about zero and nonzero centered moment.
This audits a proposed inference and asserts no error in the paper. -/
theorem zero_moment_not_centered :
    (∑ n ∈ ({0} : Finset ℕ), ‖(fun _ : ℕ => (0 : ℂ)) n‖ ^ 2) = 0 ∧
      ¬ (∑ _n ∈ ({0} : Finset ℕ), ((1 : ℝ) / 2 - ((0 : ℂ)).re) ^ 2) ≤ 1 / 16 := by
  norm_num







end LeanLab.ExceptionalSet.UpJ200.Decomp505a

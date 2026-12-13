module

public import LeanLab.ExceptionalSet.ParityDetector3382
public import LeanLab.ExceptionalSet.Decomp1539a

/-!
Finite parity approximation for P0082 page 370 displays 40 and 41.
Uses the proved finite detector for the half interval.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.Task767

open Finset U1539

/-- LEAF. Class MEDIUM. P0082 page 370 displays 40 and 41.
If the shifted and integer phases are at most U on a finite block, the even
parity sum is bounded by C times the sum of the cutoff error and the phase costs. -/
theorem lemma9_truncated_even_phase :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (v : ℕ → ℝ) (H : ℕ),
      1 ≤ H → ∀ (t U : ℝ),
      (∀ h ∈ Icc (-(H : ℤ)) H, ‖∑ n ∈ s, eC ((t - h / 2) * v n)‖ ≤ U) →
      (∀ k ∈ Icc (1 : ℕ) H, ‖∑ n ∈ s, eC (k * v n)‖ ≤ U) →
      ‖∑ n ∈ s.filter (fun n => Even ⌊v n⌋), eC (t * v n)‖ ≤
        C * ((s.card : ℝ) / H + (3 * (H : ℝ) + 1) * U) := by
  obtain ⟨C, hC, hdet⟩ := ParityDetector3382.detector
  refine ⟨C, hC, fun s v H hH t U hshift hint => ?_⟩
  classical
  obtain ⟨a, q₀, b, ha, _, hq, hb, hv⟩ := hdet H hH
  let sh := Icc (-(H : ℤ)) H
  let qs := Icc (1 : ℕ) H
  let ind (n : ℕ) : ℂ := if Even ⌊v n⌋ then 1 else 0
  let P (n : ℕ) := ∑ h ∈ sh, a h * eC (-((h : ℝ) / 2) * v n)
  have hsplit :
      (∑ n ∈ s.filter (fun n => Even ⌊v n⌋), eC (t * v n)) =
        (∑ n ∈ s, (ind n - P n) * eC (t * v n)) +
          ∑ n ∈ s, P n * eC (t * v n) := by
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    dsimp only [ind]
    split_ifs with h <;> simp [sub_mul]
  have hmain_eq :
      (∑ n ∈ s, P n * eC (t * v n)) =
        ∑ h ∈ sh, a h * ∑ n ∈ s, eC ((t - (h : ℝ) / 2) * v n) := by
    simp only [P, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    rw [mul_assoc]
    congr 1
    simp only [eC, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp {ι : Type} (I : Finset ι) (c φ : ι → ℂ) (hc : ∀ i ∈ I, ‖c i‖ ≤ C)
      (hφ : ∀ i ∈ I, ‖φ i‖ ≤ U) :
      ‖∑ i ∈ I, c i * φ i‖ ≤ (I.card : ℝ) * (C * U) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun i hi => by
      rw [norm_mul]
      exact mul_le_mul (hc i hi) (hφ i hi) (norm_nonneg _) hC.le)
  have hmain : ‖∑ n ∈ s, P n * eC (t * v n)‖ ≤ (sh.card : ℝ) * (C * U) := by
    rw [hmain_eq]
    exact hexp sh a (fun h => ∑ n ∈ s, eC ((t - (h : ℝ) / 2) * v n))
      (fun h _ => ha h) hshift
  have herr_point (n : ℕ) :
      ‖(ind n - P n) * eC (t * v n)‖ ≤
        q₀ + (∑ k ∈ qs, b k * eC ((k : ℝ) * v n)).re := by
    rw [norm_mul, norm_eC, mul_one]
    simpa only [ind, P, sh, qs, eC] using hv (v n)
  have herr :
      ‖∑ n ∈ s, (ind n - P n) * eC (t * v n)‖ ≤
        (s.card : ℝ) * q₀ + (qs.card : ℝ) * (C * U) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => herr_point n).trans ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Complex.re_sum, sum_comm]
    refine add_le_add le_rfl ((Complex.re_le_norm _).trans ?_)
    simp only [← Finset.mul_sum]
    exact hexp qs b (fun k => ∑ n ∈ s, eC ((k : ℝ) * v n)) (fun k _ => hb k) hint
  have hsh : (sh.card : ℝ) = 2 * (H : ℝ) + 1 := by
    have : sh.card = 2 * H + 1 := by dsimp [sh]; rw [Int.card_Icc]; omega
    exact_mod_cast this
  have hqs : (qs.card : ℝ) = H := by simp [qs, Nat.card_Icc]
  have hcut : (s.card : ℝ) * q₀ ≤ C * ((s.card : ℝ) / H) := by
    calc
      _ ≤ (s.card : ℝ) * (C / H) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add herr hmain).trans ?_)
  rw [hsh, hqs]
  linarith

end LeanLab.ExceptionalSet.Task767

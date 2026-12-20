module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_absolute_convergence728

/-!
P0015 page 365 display 6.16 tilde and P0082 page 359 display 12.
The ordinary Ramanujan series restricted away from the conductor has the
corresponding restricted Euler product.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroEuler728
open Finset
open LeanLab.Perelli1996.Series320

/-- LEAF. P0015 page 365 display 6.16 tilde. Class MEDIUM.
Removing all moduli sharing a prime with r removes precisely those prime
factors from the absolutely convergent ordinary Ramanujan series. -/
theorem coprime_coefficient_euler728 (r n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => if Nat.Coprime k r then coefficient n k else 0)
      (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun k => if Nat.Coprime k r then coefficient n k else 0
  have hf0 : f 0 = 0 := by simp [f, coefficient_zero]
  have hf1 : f 1 = 1 := by simp [f, coefficient_one]
  have hfm : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hab
    dsimp only [f]
    by_cases h : Nat.Coprime (a * b) r
    · obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp h
      rw [if_pos h, if_pos ha, if_pos hb]
      exact coefficient_mul n a b hab
    · rw [if_neg h]
      by_cases ha : Nat.Coprime a r
      · have hb : ¬ Nat.Coprime b r := fun hb => h (Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)
        rw [if_pos ha, if_neg hb, mul_zero]
      · rw [if_neg ha, zero_mul]
  have hfs : Summable (fun k => ‖f k‖) :=
    (summable_norm_coefficient n (by omega)).of_nonneg_of_le (fun k => norm_nonneg _) (by
      intro k
      dsimp [f]
      split_ifs <;> simp)
  have heuler := EulerProduct.eulerProduct_tprod (f := f) hf1 hfm hfs hf0
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.1 ^ e)) =
      ((if p.1 ∣ r then 1 else DQDisplay21P0082.singFactor (n : ℤ) p.1 : ℝ) : ℂ) := by
    have hzero (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f (p.1 ^ e) = 0 := by
      have hcoef : coefficient n (p.1 ^ e) = 0 := by
        apply coefficient_nonsquarefree
        have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        simp only [not_and]
        omega
      simp [f, hcoef]
    rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hf1]
    by_cases hp : p.1 ∣ r
    · have hc : ¬ Nat.Coprime p.1 r := fun h => (p.2.coprime_iff_not_dvd.mp h) hp
      simp [f, hp, hc]
    · have hc : Nat.Coprime p.1 r := p.2.coprime_iff_not_dvd.mpr hp
      change (1 + if Nat.Coprime p.1 r then coefficient n p.1 else 0) = _
      rw [if_pos hc, if_neg hp]
      rw [coefficient_prime n p.1 p.2]
      congr 1
      simp only [LeanLab.Perelli1996.singF, DQDisplay21P0082.singFactor]
      norm_cast
  have hprod : (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) =
      ∏' p : Nat.Primes, ((if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1 : ℝ) : ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.map_tprod _ (g := Complex.ofRealHom)
  have heq : (∑' k, f k) = (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) := by
    rw [← heuler, hprod]
    exact tprod_congr hfactor
  exact heq ▸ hfs.of_norm.hasSum

end LeanLab.ExceptionalSet.UpJ200.NearZeroEuler728

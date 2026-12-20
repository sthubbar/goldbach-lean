module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_cross_support728

/-!
P0015 page 365 display 6.20. Bound a mixed coefficient by the ordinary
Ramanujan coefficient after separating the primitive conductor.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroCrossNorm728
open Real Finset
open Lemma3MV617Integral

/-- LEAF. P0015 page 365 display 6.20 and page 358 Lemma 5.4. Class MEDIUM.
At frequencies coprime to the primitive conductor, each mixed coefficient
at r k is bounded by r over phi r squared times the absolute ordinary coefficient at k. -/
theorem cross_coefficient_norm728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (n : ℕ) (hn : 1 ≤ n) (hcn : Nat.Coprime n r) (k : ℕ) :
    ‖crossWeight χ (r * k) n‖ ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 *
      ‖LeanLab.Perelli1996.Series320.coefficient n k‖ := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [crossWeight_of_tau χ n (tauInd_zero χ), LeanLab.Perelli1996.Series320.coefficient_zero]
  have hr : 1 ≤ r := NeZero.pos r
  have hk1 : 1 ≤ k := by omega
  have hrk : 1 ≤ r * k := Nat.mul_pos hr hk1
  letI : NeZero (r * k) := ⟨by omega⟩
  by_cases hμ : (ArithmeticFunction.moebius (r * k) : ℤ) = 0
  · rw [crossWeight, hμ, Int.cast_zero, zero_mul, zero_mul, zero_div, norm_zero]
    positivity
  have hsq : Squarefree (r * k) := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hkr : Nat.Coprime k r := (Nat.coprime_of_squarefree_mul hsq).symm
  have hksq : Squarefree k := hsq.squarefree_of_dvd (dvd_mul_left k r)
  have hkgmul : (k / Nat.gcd k n) * Nat.gcd k n = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hkg1 : 1 ≤ k / Nat.gcd k n := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, zero_mul] at hkgmul
    exact hk hkgmul.symm)
  have hkgSq : Squarefree (k / Nat.gcd k n) :=
    hksq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n))
  have hφr : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφg : (0 : ℝ) < (k / Nat.gcd k n).totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcoef : ‖LeanLab.Perelli1996.Series320.coefficient n k‖ =
      1 / ((k.totient : ℝ) * (k / Nat.gcd k n).totient) := by
    have hμk : ((ArithmeticFunction.moebius k : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hksq
    have hμg : ‖((ArithmeticFunction.moebius (k / Nat.gcd k n) : ℤ) : ℂ)‖ = 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hkgSq
    rw [LeanLab.Perelli1996.Series320.coefficient, hμk,
      LeanLab.Perelli1996.Ramanujan400.ramanujanSum_formula k n (by omega)]
    simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, hμg]
    field_simp [ne_of_gt hφk, ne_of_gt hφg]
  have hq1 := Lemma2MVSplit.mv_p360_q1 r k n hkr
  simp only [hcn.symm.gcd_eq_one, Nat.div_one] at hq1
  have hc : ‖ramanujanInd χ (r * k) n‖ ≤
      Real.sqrt r * ((k.totient : ℝ) / (k / Nat.gcd k n).totient) := by
    have heq : ramanujanInd χ (r * k) n =
        Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel (dvd_mul_right r k) χ) (-(n : ℤ)) := by
      rw [ramanujanInd, dif_pos (dvd_mul_right r k)]
      unfold Lemma2MVSplit.rem66_cchi
      apply Finset.sum_congr rfl
      intro a _
      congr 2
      push_cast
      ring
    rw [heq]
    have hb := Lemma2MVSplit.mv_cchi_bound Lemma2MVSplit.mv_lemma52 (r * k)
      (DirichletCharacter.changeLevel (dvd_mul_right r k) χ) hrk (-(n : ℤ))
    rw [DirichletCharacter.conductor_changeLevel, hχ] at hb
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hb
    have hb' : ‖Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel (dvd_mul_right r k) χ) (-(n : ℤ))‖ ≤
        Real.sqrt r * (((r * k).totient : ℝ) / ((r * k) / Nat.gcd (r * k) n).totient) :=
      hb.trans (by split_ifs; exact le_rfl; positivity)
    rw [hq1.1, Nat.totient_mul hq1.2, Nat.totient_mul hkr.symm] at hb'
    push_cast at hb'
    have he : ((r.totient : ℝ) * k.totient) / ((r.totient : ℝ) * (k / Nat.gcd k n).totient) =
        (k.totient : ℝ) / (k / Nat.gcd k n).totient := by field_simp [ne_of_gt hφr]
    rwa [he] at hb'
  have hτsq : ‖tauInd χ (r * k)‖ ^ 2 ≤ (r : ℝ) := by
    unfold tauInd
    rw [dif_pos (show r ∣ r * k ∧ r * k ≠ 0 from ⟨dvd_mul_right r k, by omega⟩)]
    exact Lu2010GaussBound.induced_gauss_norm_sq_le χ hχ (dvd_mul_right r k)
  have hτ : ‖tauInd χ (r * k)‖ ≤ Real.sqrt r := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r), Real.sqrt_nonneg (r : ℝ), norm_nonneg (tauInd χ (r * k))]
  have hμle : ‖((ArithmeticFunction.moebius (r * k) : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r * k)
  rw [hcoef, crossWeight, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  calc _ ≤ 1 * (Real.sqrt r * ((k.totient : ℝ) / (k / Nat.gcd k n).totient)) * Real.sqrt r /
        ((r * k).totient : ℝ) ^ 2 := by gcongr
    _ = Real.sqrt r ^ 2 * ((k.totient : ℝ) / (k / Nat.gcd k n).totient) /
        (((r.totient : ℝ) * k.totient) ^ 2) := by rw [Nat.totient_mul hkr.symm]; push_cast; ring
    _ = _ := by
      rw [Real.sq_sqrt (Nat.cast_nonneg r)]
      field_simp [ne_of_gt hφr, ne_of_gt hφk, ne_of_gt hφg]

end LeanLab.ExceptionalSet.UpJ200.NearZeroCrossNorm728

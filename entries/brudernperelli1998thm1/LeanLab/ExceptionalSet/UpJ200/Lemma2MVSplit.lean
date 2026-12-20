module

public import LeanLab.ExceptionalSet.SPLIT_coprime_MV_defs727
public import LeanLab.ExceptionalSet.Lu2010Orth
public import Mathlib
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import LeanLab.PNTPort.Gallagher.Basic
public import LeanLab.ExceptionalSet.MVArithmetic685
public import LeanLab.Perelli1996.Series320
public import LeanLab.Perelli1996.RamanujanInt400
public import LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelectedDecisions

/-!
# Split of `Lemma2NoExcBP` into the displays of Montgomery and Vaughan 1975

Burst burst-20261122, unit P1122-0119, run by a Claude cloud session.

Source P0082, Brüdern and Perelli 1998, page 358 Lemma 2, whose whole proof is
"Combine (6.17) and (7.1) of Montgomery & Vaughan". Source P0015, Montgomery and Vaughan,
The exceptional set in Goldbach's problem, Acta Arith. 27 (1975) 353-370, pages 355 to 366,
read from the page images of `papers/P0015.pdf`.

Notation of P0015 section 2: `P = X^{6δ}`, `Q = X^{1-6δ}`, so `1/(qQ) = P/(qX)`; the major arc
`𝔐(q,a) = [a/q - 1/(qQ), a/q + 1/(qQ)]` for `1 ≤ a ≤ q ≤ P`, `(a,q) = 1`. P0082 page 357 says its
`R₁(m)` "coincides exactly with the quantity R₁(m) used by Montgomery & Vaughan"; the lab's
`U1539.R1` is that integral, over `N ∩ [0,1]`, which equals the integral over MV's union by
periodicity.

Structure.
* LEAF `mv_remainder_66_68`: displays (6.1) to (6.9), the remainder of the major arc expansion.
* LEAF `mv_arc_main_611`: display (6.11) for one modulus.
* LEAF `mv_truncation_613`: display (6.13).
* LEAF `mv_singular_series_616`: display (6.16), the series equals the product.
* LEAF `mv_tail_614`: display (6.14).
* LEAF `mv_gallagher_lemma42_step`: the first display of section 7, from Lemma 4.2.
* LEAF `mv_gallagher_lemma43`: Lemma 4.3, Gallagher's Theorem 7, run with zero free constant `a`.
* PROVED from the leaves: `mv_617`, display (6.17); `mv_71`, display (7.1);
  `lemma2NoExcSmallDelta_of_leaves`, P0082 Lemma 2 for small `δ`.
* PROVED: `lemma2NoExcSmallDelta_of_BP` and `leaf_absent_selected_of_small`, which gives
  the exact type of `Decomp559b.leaf_absent_selected` from the weaker named hypothesis
  `Lemma2NoExcSmallDelta`.

Why the twin `Lemma2NoExcSmallDelta`. `Lemma2NoExcBP` asks for `c₁, K` uniform over every
`0 < δ < 1/100`. P0082 page 357 does state that range, but MV prove (6.17) with (7.1) only through
Lemma 4.3, which needs `P ≤ N^{c₄}` with a small absolute `c₄`, and MV take `δ` "eventually a small
positive absolute constant", P0015 page 354. The leaf only ever uses small `δ`, so the twin asks for
the bound below some `δ₁ > 0`. See the notes file for the QUESTION.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 eC nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (singularSeries NoExceptionalReal)

/-- Montgomery and Vaughan page 363 display 6.16, the signed coefficient in the existing natural frequency normalization. -/
theorem mainWeight_eq_coefficient685 (q n : ℕ) : mainWeight q n =
    LeanLab.Perelli1996.Series320.coefficient n q := by
  have hram (q : ℕ) : ramanujan q (-(n : ℤ)) =
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n := by
    by_cases hq : q = 0
    · subst q
      simp [ramanujan, LeanLab.Perelli1996.Ramanujan103.ramanujanSum]
    have heq (m : ℤ) : ramanujan q m =
        LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
      unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
      apply Finset.sum_congr rfl
      intro a _
      unfold eC LeanLab.Perelli1996.Kernel.e
      congr 1
      push_cast
      ring
    rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q
      (-(n : ℤ)) (Nat.pos_of_ne_zero hq)]
    simp
  unfold mainWeight LeanLab.Perelli1996.Series320.coefficient
  rw [hram]
  push_cast
  rfl

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

namespace LeanLab.ExceptionalSet.Task694

open Finset
open LeanLab.ExceptionalSet.U1539 (Sp eC)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (Schi)

end LeanLab.ExceptionalSet.Task694

-- Transplant of the proved chain behind `mv_remainder_66_68`.  The lab modules that prove
-- that leaf (`UpJ200/Lemma2MV/Remainder66Split` and its siblings) all import this file, so
-- the one import exception would cycle; the chain is therefore copied below as private
-- declarations of this file.  No statement of this file changes, and no new definition,
-- axiom or open statement is introduced.
namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC Sp majorArcs)
/-! ### Definitions, each a display of P0015 -/

/-! ### Display (6.7), proved -/

/-! ### Display (6.6), proved -/

/-! ### Displays (6.1) to (6.4) -/

/-! ### The arc decomposition, page 355 and (6.4) -/

/-! ### Display (6.8) -/

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (eC)

/-! ### Lemmas 5.1 to 5.4 of Section 5 -/

/-! ### Consequences in norm form -/

/-! ### The arithmetic of page 360, PROVED -/

/-! ### Assembly of display (5.5) termwise -/

/-! ### Assembly -/

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 eC nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (singularSeries NoExceptionalReal)

/-! ### The leaves -/

/-- LEAF: P0015 displays (6.10) and (6.11), page 363, class MEDIUM.
`T(η) ≪ ‖η‖⁻¹` gives `∫_{1/qQ}^{1/2} |T|² ≪ qQ`, so the arc integral is
`∫_0^1 T(η)² e(-nη) dη + O(qQ) = n + O(qQ)` for `n ≤ X`, with `qQ = qX/P`. -/
theorem mv_arc_main_611 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ (6 * δ) →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcIntegral (X ^ (6 * δ)) X q n - (n : ℂ)‖ ≤ C * q * (X / X ^ (6 * δ)) := by
  classical
  have coefficient_cut685 (A B n : ℕ) (hn : n ≤ B) :
      (∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) =
          (((n - A - 1 - A : ℕ) : ℕ) : ℂ) := by
    classical
    have hterm (p q : ℕ) :
        (∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) =
        if p + q = n then 1 else 0 := by
      have heq (α : ℝ) :
          LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) =
          LeanLab.ExceptionalSet.Lu2010Orth.ee ((((p : ℤ) + q - n : ℤ) : ℝ) * α) := by
        rw [← LeanLab.Perelli1996.Parseval103.e_add, ← LeanLab.Perelli1996.Parseval103.e_add]
        unfold LeanLab.Perelli1996.Kernel.e LeanLab.ExceptionalSet.Lu2010Orth.ee
        congr 1
        push_cast
        ring
      simp_rw [heq]
      have h := LeanLab.ExceptionalSet.Lu2010Orth.integral_ee ((p : ℤ) + q - n) (-1 / 2)
      norm_num only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
      rw [neg_div, h]
      have hz : ((p : ℤ) + q - n = 0) ↔ p + q = n := by omega
      rw [if_congr hz rfl rfl]
    have hexpand (α : ℝ) :
        (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) =
        ∑ p ∈ Ioc A B, ∑ q ∈ Ioc A B,
          LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hint (p q : ℕ) : IntervalIntegrable (fun α : ℝ =>
        LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α))
        MeasureTheory.volume (-1 / 2) (1 / 2) := by
      apply Continuous.intervalIntegrable
      unfold LeanLab.Perelli1996.Kernel.e
      fun_prop
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (fun p _ =>
      (Continuous.intervalIntegrable (by unfold LeanLab.Perelli1996.Kernel.e; fun_prop)) (-1 / 2) (1 / 2))]
    simp_rw [intervalIntegral.integral_finsetSum (fun q _ => hint _ q), hterm]
    have hinner (p : ℕ) (hp : p ∈ Ioc A B) :
        (∑ q ∈ Ioc A B, if p + q = n then (1 : ℂ) else 0) =
          if p + A < n then 1 else 0 := by
      simp only [mem_Ioc] at hp
      by_cases h : p + A < n
      · rw [if_pos h, Finset.sum_eq_single (n - p)]
        · simp [Nat.add_sub_of_le (show p ≤ n by omega)]
        · intro q hq hne
          rw [if_neg (by omega)]
        · intro hnot
          have hmem : n - p ∈ Ioc A B := by simp only [mem_Ioc]; omega
          exact (hnot hmem).elim
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro q hq
        simp only [mem_Ioc] at hq
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hinner]
    have hsub : Ioc A (n - A - 1) ⊆ Ioc A B := by
      intro p hp
      simp only [mem_Ioc] at hp ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · have heq : (∑ p ∈ Ioc A (n - A - 1), if p + A < n then (1 : ℂ) else 0) =
          ∑ _p ∈ Ioc A (n - A - 1), (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [mem_Ioc] at hp
        rw [if_pos (by omega)]
      rw [heq]
      simp
    · intro p hp hpnot
      simp only [mem_Ioc] at hp hpnot
      rw [if_neg (by omega)]

  have kernel_form685 (A B : ℕ) (α : ℝ) :
      (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) = LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α := by
    have hset : Ioc A B = Ico (A + 1) (B + 1) := by ext n; simp only [mem_Ioc, mem_Ico]; omega
    rw [hset, Finset.sum_Ico_eq_sum_range]
    have hlen : B + 1 - (A + 1) = B - A := by omega
    rw [hlen]
    rfl

  have arc_cut_error685 (A B n : ℕ) (hn : n ≤ B) (δ : ℝ)
      (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
      ‖(∫ α in (-δ)..δ,
        (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) - (n : ℂ)‖ ≤
          2 * A + 1 + 1 / (2 * δ) := by
    let f : ℝ → ℂ := fun α =>
      (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)
    have hcont : Continuous f := by dsimp [f]; unfold LeanLab.Perelli1996.Kernel.e; fun_prop
    have hnorm (α : ℝ) : ‖f α‖ = ‖LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α‖ ^ 2 := by
      dsimp [f]
      rw [kernel_form685, norm_mul, norm_pow]
      simp [LeanLab.Perelli1996.Kernel.e, Complex.norm_exp]
    have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable (-1 / 2) (-δ)) (hcont.intervalIntegrable (-δ) δ)
    have h23 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable (-1 / 2) δ) (hcont.intervalIntegrable δ (1 / 2))
    let K : ℕ := n - A - 1 - A
    have hs : ((∫ α in (-1 / 2 : ℝ)..(-δ), f α) + ∫ α in (-δ)..δ, f α) +
        (∫ α in δ..(1 / 2 : ℝ), f α) = (K : ℂ) := by
      rw [h12, h23]
      exact coefficient_cut685 A B n hn
    have heq : (∫ α in (-δ)..δ, f α) - (n : ℂ) =
        ((K : ℂ) - n) - ((∫ α in (-1 / 2 : ℝ)..(-δ), f α) + ∫ α in δ..(1 / 2 : ℝ), f α) := by
      linear_combination hs
    have hK : K ≤ n := by dsimp [K]; omega
    have hKn : n - K ≤ 2 * A + 1 := by dsimp [K]; omega
    have hkd : ‖(K : ℂ) - n‖ ≤ (2 * A + 1 : ℝ) := by
      rw [norm_sub_rev, ← Nat.cast_sub hK, Complex.norm_natCast]
      exact_mod_cast hKn
    have hl := intervalIntegral.norm_integral_le_integral_norm
      (f := f) (μ := MeasureTheory.volume) (by linarith : (-1 / 2 : ℝ) ≤ -δ)
    have hr := intervalIntegral.norm_integral_le_integral_norm
      (f := f) (μ := MeasureTheory.volume) hhalf
    simp_rw [hnorm] at hl hr
    have htail := LeanLab.Perelli1996.Kernel.integral_norm_T_sq_two_tails (A + 1) (B - A) hδ hhalf
    change ‖(∫ α in (-δ)..δ, f α) - (n : ℂ)‖ ≤ _
    rw [heq]
    calc
      _ ≤ ‖(K : ℂ) - n‖ + ‖(∫ α in (-1 / 2 : ℝ)..(-δ), f α) +
          ∫ α in δ..(1 / 2 : ℝ), f α‖ := norm_sub_le _ _
      _ ≤ (2 * A + 1 : ℝ) + (‖∫ α in (-1 / 2 : ℝ)..(-δ), f α‖ +
          ‖∫ α in δ..(1 / 2 : ℝ), f α‖) := by
        have hnormadd := norm_add_le (∫ α in (-1 / 2 : ℝ)..(-δ), f α)
          (∫ α in δ..(1 / 2 : ℝ), f α)
        linarith
      _ ≤ (2 * A + 1 : ℝ) + ((∫ α in (-1 / 2 : ℝ)..(-δ), ‖LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α‖ ^ 2) +
          ∫ α in δ..(1 / 2 : ℝ), ‖LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α‖ ^ 2) := by linarith
      _ ≤ _ := by linarith
  refine ⟨4, by norm_num, fun δ hδ hδ' => ⟨16, fun X hX q hq _ n _ hnX => ?_⟩⟩
  have hephase (α : ℝ) (p : ℕ) : eC (α * p) = LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) := by
    unfold eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  have hefreq (α : ℝ) : eC (-(α * n)) = LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) := by
    unfold eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  unfold arcIntegral T
  simp_rw [hephase, hefreq]
  let P : ℝ := X ^ (6 * δ)
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hPp : 0 < P := by linarith
  have hPX : P ^ 2 ≤ X := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hXp.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  have h4P : 4 * P ≤ X := by by_cases h : P ≤ 4 <;> nlinarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hd : 0 < P / ((q : ℝ) * X) := by positivity
  have hhalf : P / ((q : ℝ) * X) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hnB : n ≤ ⌊X⌋₊ := Nat.le_floor hnX
  have hb := arc_cut_error685 ⌊P⌋₊ ⌊X⌋₊ n hnB (P / ((q : ℝ) * X)) hd hhalf
  have hPi : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le hPp.le
  have hPQ : P ≤ X / P := (le_div_iff₀ hPp).mpr (by nlinarith [hPX])
  have hQ : 1 ≤ X / P := hP.trans hPQ
  have hqQ : X / P ≤ (q : ℝ) * (X / P) := by nlinarith
  have he : 1 / (2 * (P / ((q : ℝ) * X))) = (q : ℝ) * (X / P) / 2 := by field_simp
  change ‖(∫ α in (-(P / ((q : ℝ) * X)))..(P / ((q : ℝ) * X)),
      (∑ p ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 *
        LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) - (n : ℂ)‖ ≤ _
  apply hb.trans
  rw [he]
  nlinarith

/-- LEAF: P0015 display (6.13), page 363, class MEDIUM.
By (5.2), `Q Σ_{q≤P} μ(q)² φ(q)⁻² |c_q(n)| q ≪ Q n φ(n)⁻¹ d(n) log P ≪ X^{1+δ} P⁻¹`, with
`Q = X/P`; the `X^δ` absorbs `d(n) log P` and needs `X` large in terms of `δ`. -/
theorem mv_truncation_613 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      (X / X ^ (6 * δ)) * ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, ‖mainWeight q n‖ * q ≤
        C * (X ^ (1 + δ) / X ^ (6 * δ)) := by
  have weighted_identity (a : ℕ → ℝ) (L : ℕ) :
      (∑ q ∈ Icc 1 L, (q : ℝ) * a q) = ∑ r ∈ Icc 1 L, ∑ q ∈ Icc r L, a q := by
    induction L with
    | zero => simp
    | succ L ih =>
      have inner : (∑ r ∈ Icc 1 L, ∑ q ∈ Icc r (L + 1), a q) =
          (∑ r ∈ Icc 1 L, ∑ q ∈ Icc r L, a q) + (L : ℝ) * a (L + 1) := by
        calc
          _ = ∑ r ∈ Icc 1 L, ((∑ q ∈ Icc r L, a q) + a (L + 1)) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_Icc_succ_top (by have := (Finset.mem_Icc.mp hr).2; omega)]
          _ = _ := by simp [Finset.sum_add_distrib]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1), inner, ih]
      simp
      ring
  obtain ⟨K, hK, ht⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  refine ⟨2 * K, by positivity, fun δ hδ hδhi => ?_⟩
  have he : (0 : ℝ) < δ / 2 := by positivity
  obtain ⟨X₀, hweight⟩ := LeanLab.ExceptionalSet.Task685.divisor_weight_eventually (δ / 2) he
  obtain ⟨X₁, hloglim⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop he).bound (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨X₂, hpowlim⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop he).eventually_ge_atTop (2 : ℝ))
  refine ⟨max 2 (max X₀ (max X₁ X₂)), fun X hX n hn hnX => ?_⟩
  obtain ⟨hX2, hXrest⟩ := max_le_iff.mp hX
  obtain ⟨hX0, hXrest⟩ := max_le_iff.mp hXrest
  obtain ⟨hX1, hXpow⟩ := max_le_iff.mp hXrest
  have hXp : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hXone
  have hXe : 0 ≤ X ^ (δ / 2) := by positivity
  have hl : Real.log X ≤ (1 / 2 : ℝ) * X ^ (δ / 2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogX, abs_of_nonneg hXe] using hloglim X hX1
  have hp2 : 2 ≤ X ^ (δ / 2) := hpowlim X hXpow
  let P : ℝ := X ^ (6 * δ)
  have hP1 : 1 ≤ P := Real.one_le_rpow hXone (by positivity)
  have hP : 0 < P := by linarith
  have hlogP : Real.log P ≤ Real.log X := by
    dsimp [P]
    rw [Real.log_rpow hXp]
    nlinarith
  have hlogbound : 1 + Real.log P ≤ X ^ (δ / 2) := by linarith
  have hwgt := hweight X hX0 n hn hnX
  have hw0 : 0 ≤ (n : ℝ) * n.divisors.card / n.totient := by positivity
  have hpart (r : ℕ) (hr : r ∈ Icc 1 ⌊P⌋₊) :
      (∑ q ∈ Icc r ⌊P⌋₊, ‖mainWeight q n‖) ≤
        2 * K * ((n : ℝ) * n.divisors.card / n.totient) / r := by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
    have hqp (q : ℕ) (hq : q ∈ Icc r ⌊P⌋₊) : 0 < q ∧ (r : ℝ) / 2 < q := by
      have hrq : (r : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := hrp.trans_le hrq
      exact ⟨by exact_mod_cast hq0, by linarith⟩
    calc
      _ ≤ ∑ q ∈ Icc r ⌊P⌋₊, 1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [mainWeight_eq_coefficient685]
        exact LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le q n (hqp q hq).1
      _ ≤ K / ((r : ℝ) / 2) * ((n : ℝ) * n.divisors.card / n.totient) :=
        LeanLab.Perelli1996.Tail320.finite_totient_tail n (by omega) _ K (by positivity) ht _ hqp
      _ = _ := by ring
  have hh : (∑ r ∈ Icc 1 ⌊P⌋₊, 1 / (r : ℝ)) ≤ 1 + Real.log P := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_floor_le_one_add_log P hP1
  have hsum : (∑ q ∈ Icc 1 ⌊P⌋₊, ‖mainWeight q n‖ * q) ≤ 2 * K * X ^ δ := by
    calc
      _ = ∑ r ∈ Icc 1 ⌊P⌋₊, ∑ q ∈ Icc r ⌊P⌋₊, ‖mainWeight q n‖ := by
        rw [← weighted_identity]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ ≤ ∑ r ∈ Icc 1 ⌊P⌋₊, 2 * K * ((n : ℝ) * n.divisors.card / n.totient) / r :=
        Finset.sum_le_sum hpart
      _ = (2 * K * ((n : ℝ) * n.divisors.card / n.totient)) *
          (∑ r ∈ Icc 1 ⌊P⌋₊, 1 / (r : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ (2 * K * ((n : ℝ) * n.divisors.card / n.totient)) * (1 + Real.log P) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 2 * K * (((n : ℝ) * n.divisors.card / n.totient) * (1 + Real.log P)) := by ring
      _ ≤ 2 * K * (X ^ (δ / 2) * X ^ (δ / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hwgt hlogbound (by linarith [Real.log_nonneg hP1]) hXe
      _ = 2 * K * X ^ δ := by rw [← Real.rpow_add hXp]; congr 2; ring
  calc
    _ ≤ (X / P) * (2 * K * X ^ δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * K * (X ^ (1 + δ) / P) := by rw [Real.rpow_add hXp, Real.rpow_one]; ring

/-- LEAF: P0015 display (6.16), page 363, class MEDIUM.
`𝔖(n) = Σ_{q≥1} μ(q)² φ(q)⁻² c_q(-n) = ∏_{p∤n} (1 - (p-1)⁻²) ∏_{p∣n} (1 + (p-1)⁻¹)`, by (5.2);
the series converges absolutely. The `q = 0` term is zero since `μ(0) = 0`. -/
theorem mv_singular_series_616 (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖mainWeight q n‖) ∧
      HasSum (fun q : ℕ => mainWeight q n) ((singularSeries n : ℝ) : ℂ) := by
  have hs : singularSeries n = LeanLab.Perelli1996.Sing n := by
    rfl
  simp_rw [mainWeight_eq_coefficient685]
  have hnorm := LeanLab.Perelli1996.Series320.summable_norm_coefficient n (by omega)
  refine ⟨hnorm, ?_⟩
  rw [hs, ← LeanLab.Perelli1996.Series320.tsum_coefficient n (by omega)]
  exact hnorm.of_norm.hasSum

/-- LEAF: P0015 display (6.14), page 363, class MEDIUM.
Extending the main term to all `q ≥ 1` costs
`n Σ_{q>P} φ(q)⁻¹ φ(q/(q,n))⁻¹ ≪ n P⁻¹ d(n) n φ(n)⁻¹ ≪ X^{1+δ} P⁻¹` for `n ≤ X`. -/
theorem mv_tail_614 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      (n : ℝ) * ∑' q : ℕ, (if X ^ (6 * δ) < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
        C * (X ^ (1 + δ) / X ^ (6 * δ)) := by
  obtain ⟨K, hK, ht⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  refine ⟨K, hK, fun δ hδ _ => ?_⟩
  obtain ⟨X₀, hweight⟩ := LeanLab.ExceptionalSet.Task685.divisor_weight_eventually δ hδ
  refine ⟨max X₀ 1, fun X hX n hn hnX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hXp : 0 < X := by linarith
  have hP : 0 < X ^ (6 * δ) := Real.rpow_pos_of_pos hXp _
  have hwgt := hweight X ((le_max_left _ _).trans hX) n hn hnX
  have htail : (∑' q : ℕ, if X ^ (6 * δ) < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
      K / X ^ (6 * δ) * ((n : ℝ) * n.divisors.card / n.totient) := by
    apply Real.tsum_le_of_sum_le (fun q => by split_ifs <;> positivity)
    intro s
    rw [← Finset.sum_filter]
    have hqpos (q : ℕ) (hq : q ∈ s.filter (fun q : ℕ => X ^ (6 * δ) < (q : ℝ))) : 0 < q := by
      have hqR : (0 : ℝ) < q := hP.trans (Finset.mem_filter.mp hq).2
      exact_mod_cast hqR
    calc
      _ ≤ ∑ q ∈ s.filter (fun q : ℕ => X ^ (6 * δ) < (q : ℝ)),
          1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [mainWeight_eq_coefficient685]
        exact LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le q n (hqpos q hq)
      _ ≤ _ := LeanLab.Perelli1996.Tail320.finite_totient_tail n (by omega) (X ^ (6 * δ)) K hP ht _
        (fun q hq => ⟨hqpos q hq, (Finset.mem_filter.mp hq).2⟩)
  calc
    _ ≤ (n : ℝ) * (K / X ^ (6 * δ) * ((n : ℝ) * n.divisors.card / n.totient)) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n)
    _ ≤ X * (K / X ^ (6 * δ) * X ^ δ) :=
      mul_le_mul hnX (mul_le_mul_of_nonneg_left hwgt (by positivity))
        (by positivity) (by positivity)
    _ = K * (X ^ (1 + δ) / X ^ (6 * δ)) := by
      rw [Real.rpow_add hXp, Real.rpow_one]
      ring

/-- LEAF: P0015 page 366, the first display of section 7, from Lemma 4.2 (Gallagher's Lemma 1),
class MEDIUM. With `κ = 1/(rQ)`,
`W(χ) ≪ X^{1/2} max_{x≤2X} max_{0<h≤X} (h + X P⁻¹)⁻¹ |Σ^#_{x-h<p≤x} χ(p) log p|`.
Stated with any bound `M` for the double maximum; the constant is absolute. -/
theorem mv_gallagher_lemma42_step : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) →
      ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → ∀ M : ℝ,
        (∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
          ‖sharpSum (X ^ (6 * δ)) X χ x h‖ ≤ M * (h + X / X ^ (6 * δ))) →
        Wnorm (X ^ (6 * δ)) X χ ≤ C * Real.sqrt X * M := by
  classical
  have sum_form685 {r : ℕ} (P X η : ℝ) (χ : DirichletCharacter ℂ r) :
    Wchi P X χ η = ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
      ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
        if χ = 1 then 1 else 0) * eC (η * n) := by
    classical
    by_cases hχ : χ = 1
    all_goals simp [Wchi, Schi, T, hχ, Finset.sum_sub_distrib, Finset.sum_filter,
      sub_mul, ite_mul]

  have window_form685 {r : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ r) (m L : ℕ) :
    LeanLab.PNTPort.Gallagher.win (fun n => if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
      ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
        if χ = 1 then 1 else 0) else 0) (⌊X⌋₊ + 1) L m =
      sharpSum P X χ (m : ℝ) L := by
    classical
    unfold LeanLab.PNTPort.Gallagher.win sharpSum
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsub : Ioc ⌊P⌋₊ ⌊X⌋₊ ⊆ range (⌊X⌋₊ + 1) := by
      intro n hn
      simp only [mem_Ioc] at hn
      simp only [mem_range]
      omega
    calc
      _ = ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
          if n ≤ m ∧ m < n + L then
            (if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
              ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
                if χ = 1 then 1 else 0) else 0) else 0 := by
        exact (Finset.sum_subset hsub (by intro n hn hn'; simp [hn'])).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [hn, ite_true]
        congr 1
        apply propext
        constructor
        · intro h
          constructor
          · exact_mod_cast (show (m : ℤ) - L < n by omega)
          · exact_mod_cast h.1
        · intro h
          have h₁ : (n : ℝ) + L > m := by linarith [h.1]
          constructor
          · exact_mod_cast h.2
          · exact_mod_cast h₁

  have wnorm_generic685 {r : ℕ} (P X M : ℝ) (χ : DirichletCharacter ℂ r)
      (hX : 16 ≤ X) (hP : 1 ≤ P) (hPX : P ^ 2 ≤ X) (hr : 1 ≤ r)
      (hsharp : ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
        ‖sharpSum P X χ x h‖ ≤ M * (h + X / P)) :
      Wnorm P X χ ≤ 10 * Real.pi * Real.sqrt X * M := by
    classical
    have hXp : 0 < X := by linarith
    have hPp : 0 < P := by linarith
    have h4P : 4 * P ≤ X := by
      by_cases h : P ≤ 4
      · nlinarith
      · nlinarith
    let L : ℕ := ⌊X / (2 * P)⌋₊
    have hratio : 2 ≤ X / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hLp : 0 < L := Nat.floor_pos.mpr (by linarith)
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hLp
    have hLle : (L : ℝ) ≤ X / (2 * P) := Nat.floor_le (by positivity)
    have hLlt : X / (2 * P) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLlow : X / P ≤ 4 * L := by
      have : X / P = 2 * (X / (2 * P)) := by field_simp
      rw [this]
      linarith
    have hLX : (L : ℝ) ≤ X := by
      apply hLle.trans
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hM : 0 ≤ M := by
      have h := hsharp 0 1 (by norm_num) (by linarith) (by norm_num) (by linarith)
      have hd : 0 < 1 + X / P := by positivity
      nlinarith [norm_nonneg (sharpSum P X χ 0 1)]
    let a : ℕ → ℂ := fun n => if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
      ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
        if χ = 1 then 1 else 0) else 0
    let N : ℕ := ⌊X⌋₊ + 1
    have hsum (η : ℝ) : Wchi P X χ η =
        ∑ n ∈ range N, a n * LeanLab.PNTPort.LargeSieve.e (n * η) := by
      rw [sum_form685]
      have he (n : ℕ) : eC (η * n) = LeanLab.PNTPort.LargeSieve.e (n * η) := by
        unfold eC LeanLab.PNTPort.LargeSieve.e
        congr 1
        push_cast
        ring
      simp_rw [he]
      have hsub : Ioc ⌊P⌋₊ ⌊X⌋₊ ⊆ range N := by
        intro n hn
        simp only [mem_Ioc] at hn
        simp only [mem_range, N]
        omega
      calc
        _ = ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, a n * LeanLab.PNTPort.LargeSieve.e (n * η) := by
          apply Finset.sum_congr rfl
          intro n hn
          simp only [a, if_pos hn]
        _ = _ := Finset.sum_subset hsub (by intro n hn hn'; simp only [a, if_neg hn', zero_mul])
    have hcount : ((N + L : ℕ) : ℝ) ≤ 3 * X := by
      have hf := Nat.floor_le hXp.le
      dsimp [N]
      push_cast
      linarith
    have hwin (m : ℕ) (hm : m ∈ range (N + L)) : ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ≤ 5 * L * M := by
      have hmN : m ≤ ⌊X⌋₊ + L := by simp only [mem_range, N] at hm; omega
      have hmx : (m : ℝ) ≤ 2 * X := by
        have hmR : (m : ℝ) ≤ (⌊X⌋₊ : ℝ) + L := by exact_mod_cast hmN
        have hf := Nat.floor_le hXp.le
        linarith
      have hw : LeanLab.PNTPort.Gallagher.win a N L m = sharpSum P X χ m L := window_form685 P X χ m L
      rw [hw]
      calc
        _ ≤ M * ((L : ℝ) + X / P) := hsharp m L (Nat.cast_nonneg _) hmx (by exact_mod_cast hLp) hLX
        _ ≤ 5 * L * M := by nlinarith
    have hsumBound : ∑ m ∈ range (N + L), ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2 ≤
        (N + L : ℕ) * (5 * (L : ℝ) * M) ^ 2 := by
      calc
        _ ≤ ∑ _m ∈ range (N + L), (5 * (L : ℝ) * M) ^ 2 :=
          Finset.sum_le_sum (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hwin m hm) 2)
        _ = _ := by simp
    have hb : P / X ≤ 1 / (2 * L) := by
      rw [div_le_div_iff₀ hXp (by positivity)]
      have hh := (le_div_iff₀ (show 0 < 2 * P by positivity)).mp hLle
      nlinarith
    have ha : 0 ≤ P / ((r : ℝ) * X) := by positivity
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hab : P / ((r : ℝ) * X) ≤ 1 / (2 * L) := by
      apply le_trans _ hb
      apply div_le_div_of_nonneg_left hPp.le hXp
      nlinarith
    have hc : Continuous (fun η : ℝ => ‖Wchi P X χ η‖ ^ 2) := by
      simp_rw [hsum]
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    have hg := LeanLab.PNTPort.Gallagher.gallagher a N L hLp
    simp_rw [← hsum] at hg
    have hi : (∫ η in (-(P / ((r : ℝ) * X)))..(P / ((r : ℝ) * X)), ‖Wchi P X χ η‖ ^ 2) ≤
        (Real.pi / (2 * L)) ^ 2 * ((N + L : ℕ) : ℝ) * (5 * (L : ℝ) * M) ^ 2 := by
      calc
        _ ≤ ∫ η in (-(1 / (2 * L) : ℝ))..(1 / (2 * L)), ‖Wchi P X χ η‖ ^ 2 :=
          intervalIntegral.integral_mono_interval (neg_le_neg hab) (by linarith) hab
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hc.intervalIntegrable _ _)
        _ ≤ _ := hg.trans (by nlinarith [mul_le_mul_of_nonneg_left hsumBound (sq_nonneg (Real.pi / (2 * L)))])
    have hbound : (∫ η in (-(P / ((r : ℝ) * X)))..(P / ((r : ℝ) * X)), ‖Wchi P X χ η‖ ^ 2) ≤
        (10 * Real.pi * Real.sqrt X * M) ^ 2 := by
      calc
        _ ≤ _ := hi
        _ = (25 / 4 : ℝ) * Real.pi ^ 2 * ((N + L : ℕ) : ℝ) * M ^ 2 := by
          field_simp
          ring
        _ ≤ (25 / 4 : ℝ) * Real.pi ^ 2 * (3 * X) * M ^ 2 := by gcongr
        _ ≤ _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hXp.le]
          have hz : 0 ≤ Real.pi ^ 2 * X * M ^ 2 := by positivity
          nlinarith
    unfold Wnorm
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hbound⟩
  refine ⟨10 * Real.pi, by positivity, fun δ hδ hδ' => ⟨16, fun X hX r hr _ χ _ M hM => ?_⟩⟩
  have hX1 : 1 ≤ X := by linarith
  have hXp : 0 < X := by linarith
  have hP : 1 ≤ X ^ (6 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hPX : (X ^ (6 * δ)) ^ 2 ≤ X := by
    rw [← Real.rpow_mul_natCast hXp.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  exact wnorm_generic685 _ _ _ χ hX hP hPX hr hM

/-! Private transplants of the proved absent-character estimates used below. -/
section Gallagher43Helpers

open LeanLab.PNTPort.DirichletZF
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)

end Gallagher43Helpers

/-- The statement of the lab lemma `mv_gallagher_lemma43` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: P0015 Lemma 4.3, pages 357 and 358, Gallagher 1970 Theorem 7 made effective, applied
with `N = 2X`, class HARD, a citation wall. For each zero free constant `a > 0` there are
`c₃ > 0`, `B > 0` and a range `P ≤ N^{c₄}`, here `δ < δ₁`, such that when no primitive character
of modulus at most `P` has a real zero in `[1 - a/log P, 1)`,
`Σ_{q≤P} Σ*_χ max_{x≤N} max_{h≤N} (h + N/P)⁻¹ |Σ^#| ≪ exp(-c₃ log N / log P)`.
Stated with bounds `M r χ` for the maxima. The constants depend on `a`, because MV's absolute
constants come from the zero free constant `c₁` of Lemma 4.1, which here is `min a c` with `c` the
classical constant for complex zeros, Davenport chapter 14. -/
abbrev mv_gallagher_lemma43_statement : Prop :=
    ∀ a : ℝ, 0 < a → ∃ c₃ B δ₁ : ℝ, 0 < c₃ ∧ 0 < B ∧ 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      NoExceptionalReal a (X ^ (6 * δ)) →
      ∃ M : (r : ℕ) → DirichletCharacter ℂ r → ℝ,
        (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
          ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
            ‖sharpSum (X ^ (6 * δ)) X χ x h‖ ≤ M r χ * (h + X / X ^ (6 * δ))) ∧
        ∑ r ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊,
            ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 ≤
          B * Real.exp (-(c₃ * Real.log X / Real.log (X ^ (6 * δ))))

/-! ### Assembly from the leaves -/

lemma mainWeight_zero (n : ℕ) : mainWeight 0 n = 0 := by
  simp [mainWeight]

/-- The tail of an absolutely summable series beyond a finite set. PROVED. -/
lemma norm_sum_sub_tsum_le {f : ℕ → ℂ} {S : ℂ} (hs : Summable (fun q => ‖f q‖))
    (hS : HasSum f S) (s : Finset ℕ) :
    ‖(∑ q ∈ s, f q) - S‖ ≤ ∑' q : ℕ, (if q ∈ s then 0 else ‖f q‖) := by
  have hf : Summable f := hs.of_norm
  have h1 : (∑ q ∈ s, f q) - S = -∑' q : ℕ, (if q ∈ s then 0 else f q) := by
    have hsplit : ∑' q : ℕ, f q = ∑ q ∈ s, f q + ∑' q : ℕ, (if q ∈ s then 0 else f q) := by
      rw [← hf.sum_add_tsum_compl (s := s), tsum_subtype (↑s : Set ℕ)ᶜ f]
      congr 1
      refine tsum_congr (fun q => ?_)
      by_cases hq : q ∈ s <;> simp [hq, Set.indicator]
    rw [hS.tsum_eq] at hsplit
    rw [hsplit]; ring
  rw [h1, norm_neg]
  have hsum : Summable (fun q : ℕ => (if q ∈ s then 0 else ‖f q‖)) :=
    hs.of_nonneg_of_le (fun q => by split_ifs <;> simp) (fun q => by split_ifs <;> simp)
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr (fun q => ?_)))
  · refine hsum.congr (fun q => ?_)
    by_cases hq : q ∈ s <;> simp [hq]
  · by_cases hq : q ∈ s <;> simp [hq]

/-! ### The faithful twin of `Lemma2NoExcBP` and its assembly -/

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

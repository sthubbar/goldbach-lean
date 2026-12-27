module

public import Mathlib
public import LeanLab.DERZ1997.Decomp1529b2
public import LeanLab.Perelli1996.CharacterHeight784
public import LeanLab.Perelli1996.CharacterSampling784

/-!
Perelli 1996 page 485 equation 25 and Perelli and Pintz 1993 page 48 equation 22.
The principal character explicit formula for integer windows.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Perelli1996.CharacterWindow784

open Finset
open LeanLab.DERZ1997.Decomp1529a
open LeanLab.DERZ1997.Decomp574b (principal_zero_sum574)
open scoped ArithmeticFunction.vonMangoldt

/-- Perelli and Pintz 1993 page 48 equation 22, used on Perelli page 485.
For each sufficiently large truncation parameter one common height in its
unit interval gives the principal character formula for every integer window
with both endpoints above that interval. -/
theorem principal_window_formula_sharp :
    ∃ C T₀ : ℝ, 0 < C ∧ 5 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ U ∈ Set.Icc T (T + 1),
      ∀ (q : ℕ) [NeZero q] (a b M : ℕ), T + 1 ≤ (a : ℝ) → a ≤ b → b < M →
      ∀ hf : (LZeros (1 : DirichletCharacter ℂ q) U).Finite,
        ‖LeanLab.PNTPort.Gallagher.win (fun n => (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q) - 1) M (b - a) b +
          ∑ ρ ∈ hf.toFinset,
            (LMult (1 : DirichletCharacter ℂ q) ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
          C * ((b : ℝ) * Real.log ((q : ℝ) * b) ^ 2 / T + Real.log ((q : ℝ) * b) ^ 2) := by
  obtain ⟨C, hC⟩ := LeanLab.DERZ1997.Decomp1529b2.explicit_formula_good266
  obtain ⟨T₀, hT₀, hgood⟩ := CharacterHeight784.good_height_eventually
  let D := |C| + 2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨2 * D, T₀, by positivity, hT₀, ?_⟩
  intro T hT
  obtain ⟨U, hU, hsep⟩ := hgood T hT
  have hT5 : 5 ≤ T := hT₀.trans hT
  have hT0 : 0 < T := by linarith
  have hU2 : 2 ≤ U := by linarith [hU.1]
  refine ⟨U, hU, ?_⟩
  intro q _ a b M ha hab hbM hf
  let χ := (1 : DirichletCharacter ℂ q)
  let E (n : ℕ) := (n : ℝ) * Real.log ((q : ℝ) * n) ^ 2 / T + Real.log ((q : ℝ) * n) ^ 2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hbR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hA5 : (5 : ℝ) ≤ a := by linarith
  have hEA : E a ≤ E b := by
    have hlg : 0 ≤ Real.log ((q : ℝ) * a) := Real.log_nonneg (by nlinarith)
    have ha0 : (0 : ℝ) < a := by linarith
    have hlu := Real.log_le_log (show 0 < (q : ℝ) * a by positivity)
      (mul_le_mul_of_nonneg_left hbR hq0.le)
    dsimp only [E]
    gcongr
  have hbound (n : ℕ) (hn : T + 1 ≤ (n : ℝ)) :
      ‖LeanLab.PNTPort.BV.psiChi (n : ℝ) χ - (n : ℂ) +
        ∑ ρ ∈ hf.toFinset, (LMult χ ρ : ℂ) * (n : ℂ) ^ ρ / ρ‖ ≤ D * E n := by
    have hn2 : (2 : ℝ) ≤ n := by linarith
    have hn0 : (0 : ℝ) < n := by linarith
    have hln : 1 ≤ Real.log n := by
      apply (Real.le_log_iff_exp_le hn0).2
      linarith [Real.exp_one_lt_three]
    let L := Real.log ((q : ℝ) * n)
    have hL : Real.log n ≤ L := Real.log_le_log hn0 (le_mul_of_one_le_left hn0.le hq1)
    have hL1 : 1 ≤ L := hln.trans hL
    have hlogq : Real.log q ≤ L := Real.log_le_log hq0 (le_mul_of_one_le_right hq0.le (by linarith))
    have hElog : L ^ 2 ≤ E n := by
      change L ^ 2 ≤ (n : ℝ) * L ^ 2 / T + L ^ 2
      have hterm : 0 ≤ (n : ℝ) * L ^ 2 / T := by positivity
      linarith
    have herr := (LeanLab.PNTPort.BV.norm_psiChi_one_sub (q := q) (n : ℝ)).trans
      (LeanLab.PNTPort.BV.psiBad_le (by linarith : (1 : ℝ) ≤ n) (NeZero.pos q))
    have hEul : Real.log q / Real.log 2 * Real.log n ≤ 2 * L ^ 2 := by
      have hinv : 1 / Real.log 2 ≤ (2 : ℝ) :=
        (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
          (by linarith [Real.log_two_gt_d9])
      have hh := mul_le_mul hlogq hL (show 0 ≤ Real.log n by linarith) (show 0 ≤ L by linarith)
      calc Real.log q / Real.log 2 * Real.log n = (Real.log q * Real.log n) * (1 / Real.log 2) := by ring
        _ ≤ (L * L) * (1 / Real.log 2) := mul_le_mul_of_nonneg_right hh (by positivity)
        _ ≤ 2 * L ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hinv (sq_nonneg L)
          nlinarith only [hm]
    let Z := ∑ ρ ∈ (zetaZeros_finite U).toFinset, (zetaMult ρ : ℂ) * (n : ℂ) ^ ρ / ρ
    let B := (n : ℝ) * Real.log n ^ 2 / U + Real.log n
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    have hBE : B ≤ E n := by
      have hlog2 : Real.log n ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) * Real.log n ^ 2) hT0 hU.1
      have hnum := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2 hn0.le) hT0.le
      change (n : ℝ) * Real.log n ^ 2 / U + Real.log n ≤ (n : ℝ) * L ^ 2 / T + L ^ 2
      nlinarith only [hdiv, hnum, hL, mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ L - 1 by linarith)]
    have hz : ‖(Chebyshev.psi (n : ℝ) : ℂ) - (n : ℂ) + Z‖ ≤ |C| * E n := by
      have hh := hC (n : ℝ) U hn2 hU2 (hU.2.trans hn)
        (fun ρ hρ => hsep ρ hρ.1 hρ.2.1 hρ.2.2.1) (zetaZeros_finite U)
      exact hh.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hB0).trans
        (mul_le_mul_of_nonneg_left hBE (abs_nonneg C)))
    have hzeros := principal_zero_sum574 (n : ℝ) U hf (zetaZeros_finite U)
    push_cast at hzeros
    rw [hzeros]
    change ‖LeanLab.PNTPort.BV.psiChi (n : ℝ) χ - (n : ℂ) + Z‖ ≤ D * E n
    rw [show LeanLab.PNTPort.BV.psiChi (n : ℝ) χ - (n : ℂ) + Z =
      (LeanLab.PNTPort.BV.psiChi (n : ℝ) χ - (Chebyshev.psi (n : ℝ) : ℂ)) +
        ((Chebyshev.psi (n : ℝ) : ℂ) - (n : ℂ) + Z) by abel]
    refine ((norm_add_le _ _).trans (add_le_add (herr.trans hEul) hz)).trans ?_
    dsimp only [D]
    nlinarith
  have hh := CharacterSampling784.window_error_le_of_endpoint_bounds χ 1 hf.toFinset
    (fun ρ => (LMult χ ρ : ℂ)) a b M hab hbM (D * E a) (D * E b)
    (by simpa only [one_mul] using hbound a ha) (by simpa only [one_mul] using hbound b (ha.trans hbR))
  exact hh.trans (by linarith [mul_le_mul_of_nonneg_left hEA hD.le])

example := (Classical.choose_spec (Classical.choose_spec principal_window_formula_sharp)).2.2 _ le_rfl

end LeanLab.Perelli1996.CharacterWindow784

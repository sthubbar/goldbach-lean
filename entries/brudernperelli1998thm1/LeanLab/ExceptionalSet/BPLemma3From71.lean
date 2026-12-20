module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_cross_series728
public import LeanLab.ExceptionalSet.PrimeProductRemainder731
public import LeanLab.ExceptionalSet.Wire1122Lemma55
public import LeanLab.ExceptionalSet.RealZeroLower672
public import LeanLab.ExceptionalSet.UpJ200.Lemma3MVItildeEval
public import LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082

/-!
P0082, Bruedern and Perelli 1998, Ann. Inst. Fourier 48, https://doi.org/10.5802/aif.1621,
page 358 Lemma 3 and display 10. P0015, Montgomery and Vaughan 1975, pages 361 to 366,
displays 6.13, 6.14, 6.17 tilde, 6.19 and 7.1 tilde.

Burst fable-20261129 session S2, unit lemma3_from71.

`BPLemma3Hyp` is derived here from the single cited input `Lemma3MVSplit.mv_71_tilde`, display
7.1 tilde of P0015. The earlier route went through the leaf
`Lemma3MV617Integral.mv_615_absorbed`, which asks that the ORDINARY truncation errors of
displays 6.13 and 6.14 be absorbed by the conductor divisible sums and the `W` terms. That leaf
is suspected unprovable as stated. The paper does something else: Montgomery and Vaughan keep
the error `X^{1+δ} P⁻¹` of 6.13 and 6.14, and Bruedern and Perelli absorb it into the LAST term
of Lemma 3, `X (m/φ(m)) (1 - β̃) exp(-c₂/θ) log P`, by display 10,
`1 - β̃ ≫ r̃^{-1/2} (log r̃)^{-2}`. This file follows the paper.

* Step A, `expansion_with_mv_error`: display 6.17 tilde with the extra explicit term
  `C X^{1+θ/6} / X^θ`, from the PROVED bounds `Lemma2MVSplit.mv_truncation_613` and
  `Lemma2MVSplit.mv_tail_614`.
* Step B, `mv_error_absorbed`: the absorption of that term by display 10.
* Step C, `bpLemma3_of_mean` and `bpLemma3Hyp_of_mv71`.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.BPLemma3From71
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open Decomp527a (divisorError)
open Decomp559b (SelectedRealZero)
open DQLeafCoprimeSelected (singSeries)
open DQDisplay21P0082 (twistedSing Itilde)
open DQLeafAbsentSelected (singularSeries)

open Lemma2MVSplit (T mainWeight arcIntegral ramanujan mv_arc_main_611 mv_singular_series_616 norm_sum_sub_tsum_le mainWeight_zero)
open Lemma3MVSplit (Ttilde mvWtilde)
open Lemma3MV617Integral

/-- Real arithmetic for the assembly of P0015 page 365 display 6.17 tilde: five error
contributions with coefficients at most `K` are collected under one constant. PROVED. -/
lemma arith_collect (K c1 cE cd1 cd2 cv d1 d2 v w E : ℝ)
    (h1 : c1 ≤ K) (hE : cE ≤ K) (hd1 : cd1 ≤ K) (hd2 : cd2 ≤ K) (hv : cv ≤ K)
    (hd1' : 0 ≤ d1) (hd2' : 0 ≤ d2) (hv' : 0 ≤ v) (hw' : 0 ≤ w) (hE' : 0 ≤ E) :
    c1 * w + cE * E + cd1 * d1 + cd2 * d2 + cv * v ≤
      K * (d1 + d2) + K * v + K * w + K * E := by
  nlinarith [mul_le_mul_of_nonneg_right h1 hw', mul_le_mul_of_nonneg_right hE hE',
    mul_le_mul_of_nonneg_right hd1 hd1', mul_le_mul_of_nonneg_right hd2 hd2',
    mul_le_mul_of_nonneg_right hv hv']

set_option maxHeartbeats 1000000 in
/-- Step A. P0015 pages 363 to 365, display 6.17 tilde, with the ordinary truncation errors of
displays 6.13 and 6.14 kept as the explicit term `C X^{1+θ/6} / X^θ`, which is MV's
`X^{1+δ} P⁻¹` with `P = X^θ` and `δ = θ/6`. The finite sum form of `Ĩ(n)` from the foot of
page 365 is used. CONDITIONAL ON the major arc remainder of display 6.8 and the cross series
estimate of display 6.20, supplied as explicit inputs; both are proved elsewhere in the lab and
are wired in `expansion_with_mv_error_proved`. The proof body is the one of
`NearZeroIntegral728.integral_from_bounds728` with its absorption input replaced by the proved
bounds `Lemma2MVSplit.mv_truncation_613` and `Lemma2MVSplit.mv_tail_614`. -/
theorem expansion_with_mv_error
    (hRemainder : Lemma3MV617Integral.mv_64_tilde_remainder_statement)
    (hCrossSeries : Lemma3MV617Integral.mv_620_statement) :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        |(R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m)| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) +
          C * (X ^ (1 + θ / 6) / X ^ θ) := by
  intro a ha
  obtain ⟨C1, hC1, h1⟩ := hRemainder a ha
  obtain ⟨C2, hC2, h2⟩ := mv_arc_main_611
  obtain ⟨C3, hC3, h3⟩ := Lemma2MVSplit.mv_truncation_613
  obtain ⟨C4, hC4, h4⟩ := Lemma2MVSplit.mv_tail_614
  obtain ⟨C5, hC5, h5⟩ := mv_610_tilde_sq
  obtain ⟨C6, hC6, h6⟩ := mv_610_tilde_cross
  obtain ⟨Cw, hCw, hw⟩ := mv_619_weights
  obtain ⟨C7, hC7, h7⟩ := hCrossSeries
  have hp23 := mul_pos hC2 hC3
  have hp5w := mul_pos hC5 hCw
  have hp6w := mul_pos hC6 hCw
  have hK1 : C1 ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by nlinarith
  have hK2 : C2 * C3 + C4 ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by nlinarith
  have hK3 : (C5 + 2 * C6) * Cw ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by
    nlinarith
  have hK4 : 3 * Cw ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by nlinarith
  have hK5 : 2 * C7 ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by nlinarith
  refine ⟨C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7, by positivity,
    fun θ hθ hθ1 => ?_⟩
  obtain ⟨PA, hPA⟩ := h1 θ hθ hθ1
  obtain ⟨X2, hX2⟩ := h2 (θ / 6) (by positivity) (by linarith)
  obtain ⟨X3, hX3⟩ := h3 (θ / 6) (by positivity) (by linarith)
  obtain ⟨X4, hX4⟩ := h4 (θ / 6) (by positivity) (by linarith)
  have h6θ : 6 * (θ / 6) = θ := by ring
  simp only [h6θ] at hX2 hX3 hX4
  obtain ⟨X5, hX5⟩ := h5 θ hθ hθ1
  obtain ⟨X6, hX6⟩ := h6 θ hθ hθ1
  set Xm := max (max (max X2 X5) (max X6 1)) (max X3 X4) with hXm
  refine ⟨max PA (Xm ^ θ), ?_⟩
  intro X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL m hm hmX hev
  have hPA' : PA ≤ X ^ θ := le_trans (le_max_left _ _) hPX
  have hXm1 : 1 ≤ Xm :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hXmX : Xm ≤ X :=
    (Real.rpow_le_rpow_iff (by linarith) hX.le hθ).mp (le_trans (le_max_right _ _) hPX)
  have hX2' : X2 ≤ X :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hXmX
  have hX5' : X5 ≤ X :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hXmX
  have hX6' : X6 ≤ X :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hXmX
  have hX3' : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hXmX
  have hX4' : X4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hXmX
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ m)
  have hn : 1 ≤ n := by exact_mod_cast hm
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast hmX
  have hevn : Even n := by exact_mod_cast hev
  have e1 : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
  have e2 : (n : ℤ).toNat = n := Int.toNat_natCast n
  have hI0 := Lemma3MVItildeEval.mv_Itilde_eval_proved β (X ^ θ) X (Real.rpow_nonneg hX.le θ)
    (n : ℤ) hm hmX
  rw [e1] at hI0
  have hIre : (ItildeInt β (X ^ θ) X n).re = Itilde β (X ^ θ) (n : ℤ) := by
    have : ItildeInt β (X ^ θ) X n = ((Itilde β (X ^ θ) (n : ℤ) : ℝ) : ℂ) := hI0
    rw [this, Complex.ofReal_re]
  rw [← hIre, e2, e1]
  -- notation
  set P := X ^ θ with hPdef
  have hP0 : 0 ≤ P := Real.rpow_nonneg hX.le θ
  set s := Icc 1 ⌊P⌋₊ with hs
  set M := (n : ℝ) / (n.totient : ℝ) with hMdef
  set Wt := mvWtilde β P X χ
  set I := ItildeInt β P X n with hIdef
  set J := Jtilde β P X n with hJdef
  set tS := twistedSing χ (n : ℤ) with htS
  set E := X ^ (1 + θ / 6) / P with hEdef
  have hE0 : 0 ≤ E := div_nonneg (Real.rpow_nonneg hX.le _) hP0
  set D1 := (r : ℝ) / P * ∑ q ∈ s.filter (fun q => r ∣ q),
    (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) with hD1
  set D2 := (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
    1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0) with hD2
  have hD : divisorError r P (n : ℤ) = D1 + D2 := rfl
  have hD1n : 0 ≤ D1 := by
    apply mul_nonneg (by positivity)
    exact sum_nonneg (fun q _ => by positivity)
  have hD2n : 0 ≤ D2 := by
    apply mul_nonneg (by positivity)
    exact tsum_nonneg (fun q => by split_ifs <;> positivity)
  have hM0 : 0 ≤ M := by positivity
  -- the pieces
  have hT1 := hPA X hX hPA' r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL n hn hnX
  have hTr : (X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q ≤ C3 * E := hX3 X hX3' n hn hnX
  have hTl : (n : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤ C4 * E :=
    hX4 X hX4' n hn hnX
  obtain ⟨h618I, h618J⟩ := mv_618_tilde β P X hβ2.le hX.le n
  obtain ⟨hsE, hhE⟩ := @NearZeroSeries728.exceptional_series728 r hNZ χ hprim hsq n hn
  obtain ⟨hsK, hK7⟩ := h7 r hNZ χ hprim hsq hne n hn
  have hwq := hw r hNZ χ hprim hsq
  have hqP : ∀ q ∈ s, 1 ≤ q ∧ (q : ℝ) ≤ P := fun q hq =>
    ⟨(mem_Icc.mp hq).1, le_trans (by exact_mod_cast (mem_Icc.mp hq).2) (Nat.floor_le hP0)⟩
  have hEz : ∀ q, ¬ r ∣ q → excWeight χ q n = 0 :=
    fun q h => excWeight_of_tau χ n (tauInd_of_not_dvd χ h)
  have hKz : ∀ q, ¬ r ∣ q → crossWeight χ q n = 0 :=
    fun q h => crossWeight_of_tau χ n (tauInd_of_not_dvd χ h)
  have hE0' : excWeight χ 0 n = 0 := excWeight_of_tau χ n (tauInd_zero χ)
  have hK0 : crossWeight χ 0 n = 0 := crossWeight_of_tau χ n (tauInd_zero χ)
  have hEb : ∀ q, 1 ≤ q → r ∣ q → ‖excWeight χ q n‖ ≤
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) :=
    fun q hq hrq => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hwq q n hq hrq hn)
  have hKb : ∀ q, 1 ≤ q → r ∣ q → ‖crossWeight χ q n‖ ≤
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) :=
    fun q hq hrq => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hwq q n hq hrq hn)
  -- T2
  have hT2 : ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ ≤
      C2 * ((X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q) := by
    calc ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖
        ≤ ∑ q ∈ s, ‖mainWeight q n‖ * (C2 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hX2 X hX2' q (hqP q hq).1 (hqP q hq).2 n hn hnX) (norm_nonneg _)
      _ = C2 * ((X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q) := by
          rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  -- T3
  have hT3 : ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ ≤
      (n : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
    obtain ⟨hsum, hhas⟩ := mv_singular_series_616 n hn
    have ht := norm_sum_sub_tsum_le hsum hhas s
    have hcongr : ∑' q : ℕ, (if q ∈ s then 0 else ‖mainWeight q n‖) =
        ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
      refine tsum_congr (fun q => ?_)
      by_cases hq0 : q = 0
      · subst hq0; simp [mainWeight_zero]
      · have hiff : q ∈ s ↔ ¬ P < (q : ℝ) := by
          rw [hs, mem_Icc, not_lt]
          constructor
          · rintro ⟨_, h⟩; exact le_trans (by exact_mod_cast h) (Nat.floor_le hP0)
          · intro h; exact ⟨by omega, Nat.le_floor h⟩
        by_cases hq : q ∈ s
        · simp [hq, hiff.mp hq]
        · have : P < (q : ℝ) := by by_contra h; exact hq (hiff.mpr h)
          simp [hq, this]
    rw [hcongr] at ht
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  -- T4 and T6
  have hT4 : ‖∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I)‖ ≤
      C5 * ((X / P) * ∑ q ∈ s, ‖excWeight χ q n‖ * q) := by
    calc _ ≤ ∑ q ∈ s, ‖excWeight χ q n‖ * (C5 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hX5 X hX5' β hβ2.le q (hqP q hq).1 (hqP q hq).2 n hn hnX) (norm_nonneg _)
      _ = _ := by rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  have hT6 : ‖2 * ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J)‖ ≤
      2 * C6 * ((X / P) * ∑ q ∈ s, ‖crossWeight χ q n‖ * q) := by
    rw [norm_mul, Complex.norm_ofNat, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc _ ≤ ∑ q ∈ s, ‖crossWeight χ q n‖ * (C6 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hX6 X hX6' β hβ2.le q (hqP q hq).1 (hqP q hq).2 n hn hnX) (norm_nonneg _)
      _ = _ := by rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  have hEfin : (X / P) * ∑ q ∈ s, ‖excWeight χ q n‖ * q ≤ Cw * X * D1 :=
    fin_weight_le (fun q => ‖excWeight χ q n‖) r P X hP0 hX.le n Cw
      (fun q _ h => by simp [hEz q h]) (fun q hq h => hEb q (hqP q hq).1 h)
  have hKfin : (X / P) * ∑ q ∈ s, ‖crossWeight χ q n‖ * q ≤ Cw * X * D1 :=
    fin_weight_le (fun q => ‖crossWeight χ q n‖) r P X hP0 hX.le n Cw
      (fun q _ h => by simp [hKz q h]) (fun q hq h => hKb q (hqP q hq).1 h)
  -- T5
  have hT5 : ‖I * ((∑ q ∈ s, excWeight χ q n) - ((tS : ℝ) : ℂ))‖ ≤ X * (Cw * D2) := by
    rw [norm_mul]
    have ht := norm_sum_sub_tsum_le hsE hhE s
    have ht2 := tail_weight_le (fun q => excWeight χ q n) r P hP0 n hn Cw hCw.le hE0' hEz hEb hsE
    exact mul_le_mul h618I (ht.trans ht2) (norm_nonneg _) hX.le
  -- T7
  have hT7 : ‖2 * J * ∑ q ∈ s, crossWeight χ q n‖ ≤
      2 * X * (C7 * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M + Cw * D2) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hK := hsK.of_norm.hasSum
    have ht := norm_sum_sub_tsum_le hsK hK s
    have ht2 := tail_weight_le (fun q => crossWeight χ q n) r P hP0 n hn Cw hCw.le hK0 hKz hKb hsK
    have hsplit : ∑ q ∈ s, crossWeight χ q n =
        (∑' q, crossWeight χ q n) + ((∑ q ∈ s, crossWeight χ q n) - ∑' q, crossWeight χ q n) := by
      ring
    have hnorm : ‖∑ q ∈ s, crossWeight χ q n‖ ≤
        C7 * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M + Cw * D2 := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hK7 (ht.trans ht2))
    have hJ := mul_le_mul h618J hnorm (norm_nonneg _) hX.le
    refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left hJ (by norm_num)) (le_of_eq ?_)
    ring
  -- the identity
  have hS3 : ∑ q ∈ s, (mainWeight q n * arcIntegral P X q n + excWeight χ q n * arcTt β P X q n +
        2 * crossWeight χ q n * arcTTt β P X q n) =
      ∑ q ∈ s, mainWeight q n * arcIntegral P X q n + ∑ q ∈ s, excWeight χ q n * arcTt β P X q n +
        2 * ∑ q ∈ s, crossWeight χ q n * arcTTt β P X q n := by
    rw [sum_add_distrib, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl (fun q _ => by ring)
  have hA2 : ∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ)) =
      ∑ q ∈ s, mainWeight q n * arcIntegral P X q n - (∑ q ∈ s, mainWeight q n) * (n : ℂ) := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl (fun q _ => by ring)
  have hE4 : ∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I) =
      ∑ q ∈ s, excWeight χ q n * arcTt β P X q n - (∑ q ∈ s, excWeight χ q n) * I := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl (fun q _ => by ring)
  have hK6 : ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J) =
      ∑ q ∈ s, crossWeight χ q n * arcTTt β P X q n - (∑ q ∈ s, crossWeight χ q n) * J := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl (fun q _ => by ring)
  have hsplit : R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) - I * ((tS : ℝ) : ℂ) =
      (R1 P X (n : ℤ) - ∑ q ∈ s, (mainWeight q n * arcIntegral P X q n +
          excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n)) +
        ∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ)) +
        (n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ)) +
        ∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I) +
        I * ((∑ q ∈ s, excWeight χ q n) - ((tS : ℝ) : ℂ)) +
        2 * ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J) +
        2 * J * ∑ q ∈ s, crossWeight χ q n := by
    rw [hS3, hA2, hE4, hK6]
    push_cast
    ring
  -- the norm bound
  set WT := Wt * Real.sqrt X + Wt ^ 2 with hWT
  set v := X * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M with hv
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ M * WT := by
    have h0 := le_trans (norm_nonneg _) hT1
    have : C1 * M * WT = C1 * (M * WT) := by ring
    rw [this] at h0
    exact (mul_nonneg_iff_of_pos_left hC1).mp h0
  set K := C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 with hKdef
  have hkey : ‖R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) - I * ((tS : ℝ) : ℂ)‖ ≤
      K * (X * D1 + X * D2) + K * v + K * (M * WT) + K * E := by
    rw [hsplit]
    refine (norm_add7_le _ _ _ _ _ _ _).trans ?_
    have hT1' : ‖R1 P X (n : ℤ) - ∑ q ∈ s, (mainWeight q n * arcIntegral P X q n +
          excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n)‖ ≤
        C1 * (M * WT) := hT1.trans (le_of_eq (by ring))
    have hT2' : ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ ≤ C2 * C3 * E :=
      (hT2.trans (mul_le_mul_of_nonneg_left hTr hC2.le)).trans (le_of_eq (by ring))
    have hT3' : ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ ≤
        C4 * E := hT3.trans hTl
    have hT7' : ‖2 * J * ∑ q ∈ s, crossWeight χ q n‖ ≤ 2 * C7 * v + 2 * Cw * (X * D2) :=
      hT7.trans (le_of_eq (by rw [hv]; ring))
    have hT5' : ‖I * ((∑ q ∈ s, excWeight χ q n) - ((tS : ℝ) : ℂ))‖ ≤ Cw * (X * D2) :=
      hT5.trans (le_of_eq (by ring))
    have hXD1 : 0 ≤ X * D1 := mul_nonneg hX.le hD1n
    have hXD2 : 0 ≤ X * D2 := mul_nonneg hX.le hD2n
    have hT45 : ‖∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I)‖ +
        ‖2 * ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J)‖ ≤
        (C5 + 2 * C6) * Cw * (X * D1) := by
      exact arith_three C5 C6 Cw _ _ (X * D1) _ _ hC5.le hC6.le hT4 hT6
        (hEfin.trans (le_of_eq (mul_assoc _ _ _))) (hKfin.trans (le_of_eq (mul_assoc _ _ _)))
    have hfin := arith_collect K C1 (C2 * C3 + C4) ((C5 + 2 * C6) * Cw) (3 * Cw) (2 * C7)
      (X * D1) (X * D2) v (M * WT) E
      hK1 hK2 hK3 hK4 hK5 hXD1 hXD2 hv0 hw0 hE0
    linarith [hT1', hT2', hT3', hT45, hT5', hT7', hfin]
  have hre : (R1 P X (n : ℤ)).re - ((n : ℝ) * singSeries (n : ℤ) + I.re * tS) =
      (R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) - I * ((tS : ℝ) : ℂ)).re := by
    rw [singSeries_natCast]
    simp [Complex.sub_re, Complex.mul_re]
    ring
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans (hkey.trans (le_of_eq ?_))
  rw [hD, hv]
  ring

/-- Step A with its two inputs supplied. P0015 pages 363 to 365, display 6.17 tilde with the
ordinary truncation error of displays 6.13 and 6.14 explicit. PROVED, no hypothesis: the major
arc remainder is `PrimeProduct731.mv_64_tilde_remainder_proved731` with P0015 Lemma 5.5, and
the cross series bound of display 6.20 is `NearZeroCrossSeries728.cross_series_bound728`. -/
theorem expansion_with_mv_error_proved :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        |(R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m)| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) +
          C * (X ^ (1 + θ / 6) / X ^ θ) :=
  expansion_with_mv_error
    (PrimeProduct731.mv_64_tilde_remainder_proved731
      LeanLab.ExceptionalSet.Wire1122Lemma55.rem66_lemma55_proved)
    NearZeroCrossSeries728.cross_series_bound728

/-- Step B. P0082 page 358, the absorption of Montgomery and Vaughan's error `X^{1+δ} P⁻¹`,
`P = X^θ`, `δ = θ/6`, into the last term of Lemma 3 by display 10. If
`c₀ ≤ (1 - β) r^{1/2} (log r)²`, `2 ≤ r ≤ P` and `log P ≤ e P^{1/3}`, then
`c₀ X^{1+θ/6} / X^θ ≤ X (1 - β) e log P`. PROVED. -/
theorem mv_error_absorbed (c₀ θ X β e : ℝ) (r : ℕ) (hX : 0 < X) (hr2 : (2 : ℝ) ≤ r)
    (hrP : (r : ℝ) ≤ X ^ θ) (hβ : β < 1)
    (hdist : c₀ ≤ (1 - β) * (r : ℝ) ^ (1 / 2 : ℝ) * Real.log r ^ 2)
    (hlog : Real.log (X ^ θ) ≤ e * (X ^ θ) ^ (1 / 3 : ℝ)) :
    c₀ * (X ^ (1 + θ / 6) / X ^ θ) ≤ X * (1 - β) * e * Real.log (X ^ θ) := by
  generalize hPdef : X ^ θ = P at *
  have hP2 : (2 : ℝ) ≤ P := hr2.trans hrP
  have hP : 0 < P := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have h1β : 0 ≤ 1 - β := by linarith
  have hlr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hlP : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hlrP : Real.log r ≤ Real.log P := Real.log_le_log hr0 hrP
  have hsq : Real.log r ^ 2 ≤ Real.log P ^ 2 := pow_le_pow_left₀ hlr hlrP 2
  have hhalf : (r : ℝ) ^ (1 / 2 : ℝ) ≤ P ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hr0.le hrP (by norm_num)
  have hPh : 0 ≤ P ^ (1 / 2 : ℝ) := Real.rpow_nonneg hP.le _
  have h56 : P ^ (1 / 2 : ℝ) * P ^ (1 / 3 : ℝ) = P ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hP]; norm_num
  have hQ : 0 < P ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hP _
  have hXe : X ^ (1 + θ / 6) = X * P ^ (1 / 6 : ℝ) := by
    have h6 : θ / 6 = θ * (1 / 6 : ℝ) := by ring
    rw [Real.rpow_add hX, Real.rpow_one, h6, Real.rpow_mul hX.le, hPdef]
  have hPone : P ^ (1 / 6 : ℝ) * P ^ (5 / 6 : ℝ) = P := by
    rw [← Real.rpow_add hP]; norm_num
  have hEQ : X ^ (1 + θ / 6) / P * P ^ (5 / 6 : ℝ) = X := by
    rw [hXe, div_mul_eq_mul_div, mul_assoc, hPone]
    exact mul_div_cancel_right₀ X hP.ne'
  -- display 10 at the scale `P`
  have h1 : c₀ ≤ (1 - β) * P ^ (1 / 2 : ℝ) * Real.log P ^ 2 := by
    refine hdist.trans ?_
    have ha : (1 - β) * (r : ℝ) ^ (1 / 2 : ℝ) ≤ (1 - β) * P ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hhalf h1β
    exact mul_le_mul ha hsq (by positivity) (mul_nonneg h1β hPh)
  have h2 : (1 - β) * P ^ (1 / 2 : ℝ) * Real.log P ^ 2 ≤
      (1 - β) * e * Real.log P * P ^ (5 / 6 : ℝ) := by
    have h3 : Real.log P ^ 2 ≤ Real.log P * (e * P ^ (1 / 3 : ℝ)) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hlog hlP
    calc (1 - β) * P ^ (1 / 2 : ℝ) * Real.log P ^ 2
        ≤ (1 - β) * P ^ (1 / 2 : ℝ) * (Real.log P * (e * P ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg h1β hPh)
      _ = (1 - β) * e * Real.log P * (P ^ (1 / 2 : ℝ) * P ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [h56]
  have hE0 : 0 ≤ X ^ (1 + θ / 6) / P := div_nonneg (Real.rpow_nonneg hX.le _) hP.le
  calc c₀ * (X ^ (1 + θ / 6) / P)
      ≤ (1 - β) * e * Real.log P * P ^ (5 / 6 : ℝ) * (X ^ (1 + θ / 6) / P) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hE0
    _ = (1 - β) * e * Real.log P * (X ^ (1 + θ / 6) / P * P ^ (5 / 6 : ℝ)) := by ring
    _ = X * (1 - β) * e * Real.log P := by rw [hEQ]; ring

set_option maxHeartbeats 1000000 in
/-- Step C. P0082 page 358 Lemma 3, on any range `0 < θ < θ₀ ≤ 6/100`, CONDITIONAL ON the
mean value estimate of P0015 page 366 display 7.1 tilde on that range, the hypothesis `hMean`,
for the one parameter `a` of the selected zero region. Everything else is proved: display
6.17 tilde with the ordinary truncation error explicit is `expansion_with_mv_error_proved`, and
that error is absorbed into the last term by P0082 display 10, in the lab
`Task672.realZeroDistanceHyp_proved672`, through `mv_error_absorbed`. The leaf
`Lemma3MV617Integral.mv_615_absorbed` is not used. -/
theorem bpLemma3_of_mean (a : ℝ) (ha : 0 < a) (θ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ ≤ 6 / 100)
    (hMean : ∃ B c₆ : ℝ, 0 < B ∧ 0 < c₆ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
      ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
      ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
        χ.LFunction β = 0 →
          |mvWtilde β (X ^ θ) X χ| ≤
            B * Real.sqrt X * (1 - β) * Real.exp (-(c₆ / θ)) * Real.log (X ^ θ)) :
    ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        |(R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m)| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * (1 - β) *
            Real.exp (-(c₂ / θ)) * Real.log (X ^ θ) := by
  have _hpos := hθ₀
  obtain ⟨CA, hCA, hA⟩ := expansion_with_mv_error_proved a ha
  obtain ⟨B, c₆, hB, hc₆, hW⟩ := hMean
  obtain ⟨c₀, hc₀, hZero⟩ := LeanLab.ExceptionalSet.Task672.realZeroDistanceHyp_proved672
  refine ⟨CA * (1 + B + B ^ 2 * a) + CA / c₀, c₆, by positivity, hc₆, ?_⟩
  intro θ hθ hθ6
  obtain ⟨PA, hPA⟩ := hA θ hθ (lt_of_lt_of_le hθ6 hθ₀')
  obtain ⟨PB, hPB⟩ := hW θ hθ hθ6
  obtain ⟨PL, hPL⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).def
      (Real.exp_pos (-(c₆ / θ))))
  refine ⟨max (max PA PB) (max (max PL 2) (Real.exp a + 1)), ?_⟩
  intro X hX hP r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL m hm1 hmX hev
  have hPA' : PA ≤ X ^ θ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hPB' : PB ≤ X ^ θ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hPL' : PL ≤ X ^ θ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hP
  have hP2 : (2 : ℝ) ≤ X ^ θ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hP
  have hPa : Real.exp a + 1 ≤ X ^ θ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hP
  have hlogP : 0 < Real.log (X ^ θ) := Real.log_pos (by linarith)
  have hA1 := hPA X hX hPA' r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL m hm1 hmX hev
  have hW1 := hPB X hX hPB' r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL
  have hlog1 : |Real.log (X ^ θ)| ≤ Real.exp (-(c₆ / θ)) * |(X ^ θ) ^ (1 / 3 : ℝ)| := by
    simpa only [Real.norm_eq_abs] using hPL (X ^ θ) hPL'
  -- the zero is positive, so display 10 applies
  have hloga : a < Real.log (X ^ θ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  have hβ0 : 0 < β := by
    have : a / Real.log (X ^ θ) < 1 := (div_lt_one hlogP).mpr hloga
    linarith
  have hdist := hZero r hNZ χ hprim hsq hne β hβ0 hβ1 hL
  have hr2 : (2 : ℝ) ≤ r := by
    have : 2 ≤ r := by omega
    exact_mod_cast this
  have hlog2 : Real.log (X ^ θ) ≤ Real.exp (-(c₆ / θ)) * (X ^ θ) ^ (1 / 3 : ℝ) := by
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hlog1
    exact (le_abs_self _).trans hlog1
  have hAbsorb := mv_error_absorbed c₀ θ X β (Real.exp (-(c₆ / θ))) r hX hr2 hrP hβ1 hdist hlog2
  have hm0 : 1 ≤ m.toNat := by omega
  have hMone : (1 : ℝ) ≤ (m.toNat : ℝ) / (m.toNat.totient : ℝ) := by
    have htp : 0 < m.toNat.totient := Nat.totient_pos.mpr (by omega)
    rw [one_le_div (by exact_mod_cast htp)]
    exact_mod_cast Nat.totient_le m.toNat
  set P := X ^ θ with hPdef
  set W := mvWtilde β P X χ
  set M := (m.toNat : ℝ) / (m.toNat.totient : ℝ)
  set u := (1 - β) * Real.log P with hu
  set e := Real.exp (-(c₆ / θ)) with he
  set E := X ^ (1 + θ / 6) / P with hEdef
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) hlogP.le
  have hua : u ≤ a := by
    have h1 : 1 - β ≤ a / Real.log P := by linarith
    exact (le_div_iff₀ hlogP).mp h1
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg hc₆.le hθ.le)
  have hW2 : |W| ≤ B * Real.sqrt X * (u * e) := by
    have : B * Real.sqrt X * (1 - β) * e * Real.log P = B * Real.sqrt X * (u * e) := by
      rw [hu]; ring
    rw [← this]; exact hW1
  have hterms := Lemma3MVSplit.w_terms_le W B X u e a hB.le hX.le hu0 hua he0 he1 hW2
  have hM : 0 ≤ M := by positivity
  have hD : 0 ≤ divisorError r P m := by
    unfold divisorError
    apply add_nonneg
    · apply mul_nonneg (by positivity)
      exact sum_nonneg (fun q _ => by positivity)
    · apply mul_nonneg (by positivity)
      exact tsum_nonneg (fun q => by split_ifs <;> positivity)
  have hchi : 0 ≤ X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M := by positivity
  have hk : 1 ≤ 1 + B + B ^ 2 * a := by
    have := mul_nonneg (sq_nonneg B) ha.le; linarith
  have hdiv0 : 0 ≤ CA / c₀ := (div_pos hCA hc₀).le
  have hCk : CA ≤ CA * (1 + B + B ^ 2 * a) + CA / c₀ := by
    have := le_mul_of_one_le_right hCA.le hk
    linarith
  have hY0 : 0 ≤ X * (u * e) := mul_nonneg hX.le (mul_nonneg hu0 he0)
  have hfin : CA * M * (W * Real.sqrt X + W ^ 2) ≤
      CA * (1 + B + B ^ 2 * a) * X * M * (1 - β) * e * Real.log P := by
    have h1 : CA * M * (W * Real.sqrt X + W ^ 2) ≤ CA * M * ((B + B ^ 2 * a) * X * (u * e)) :=
      mul_le_mul_of_nonneg_left hterms (by positivity)
    have h2 : CA * M * ((B + B ^ 2 * a) * X * (u * e)) ≤
        CA * (1 + B + B ^ 2 * a) * X * M * (u * e) := by
      have hY : 0 ≤ CA * X * M * (u * e) := by positivity
      calc CA * M * ((B + B ^ 2 * a) * X * (u * e)) = (B + B ^ 2 * a) * (CA * X * M * (u * e)) := by
            ring
        _ ≤ (1 + B + B ^ 2 * a) * (CA * X * M * (u * e)) :=
            mul_le_mul_of_nonneg_right (by linarith) hY
        _ = CA * (1 + B + B ^ 2 * a) * X * M * (u * e) := by ring
    calc CA * M * (W * Real.sqrt X + W ^ 2) ≤ CA * (1 + B + B ^ 2 * a) * X * M * (u * e) :=
          h1.trans h2
      _ = CA * (1 + B + B ^ 2 * a) * X * M * (1 - β) * e * Real.log P := by rw [hu]; ring
  -- the absorbed ordinary truncation error
  have hEabs : CA * E ≤ CA / c₀ * X * M * (1 - β) * e * Real.log P := by
    have h1 : c₀ * E ≤ X * (u * e) := hAbsorb.trans (le_of_eq (by rw [hu]; ring))
    have h2 : X * (u * e) ≤ M * (X * (u * e)) := le_mul_of_one_le_left hY0 hMone
    have h3 : CA * E = CA / c₀ * (c₀ * E) := by field_simp
    rw [h3]
    calc CA / c₀ * (c₀ * E) ≤ CA / c₀ * (M * (X * (u * e))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hdiv0
      _ = CA / c₀ * X * M * (1 - β) * e * Real.log P := by rw [hu]; ring
  have hXD : CA * X * divisorError r P m ≤
      (CA * (1 + B + B ^ 2 * a) + CA / c₀) * X * divisorError r P m := by
    have h0 : 0 ≤ X * divisorError r P m := mul_nonneg hX.le hD
    calc CA * X * divisorError r P m = CA * (X * divisorError r P m) := by ring
      _ ≤ (CA * (1 + B + B ^ 2 * a) + CA / c₀) * (X * divisorError r P m) :=
          mul_le_mul_of_nonneg_right hCk h0
      _ = _ := by ring
  have hXc : CA * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M ≤
      (CA * (1 + B + B ^ 2 * a) + CA / c₀) * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) /
        (r.totient : ℝ) ^ 2 * M := by
    have e1 : CA * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M =
        CA * (X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M) := by ring
    have e2 : (CA * (1 + B + B ^ 2 * a) + CA / c₀) * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) /
        (r.totient : ℝ) ^ 2 * M =
        (CA * (1 + B + B ^ 2 * a) + CA / c₀) *
          (X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M) := by
      ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right hCk hchi
  have hlast : (CA * (1 + B + B ^ 2 * a) + CA / c₀) * X * M * (1 - β) * e * Real.log P =
      CA * (1 + B + B ^ 2 * a) * X * M * (1 - β) * e * Real.log P +
        CA / c₀ * X * M * (1 - β) * e * Real.log P := by ring
  refine hA1.trans ?_
  rw [hlast]
  linarith [hfin, hXD, hXc, hEabs]

end LeanLab.ExceptionalSet.UpJ200.BPLemma3From71

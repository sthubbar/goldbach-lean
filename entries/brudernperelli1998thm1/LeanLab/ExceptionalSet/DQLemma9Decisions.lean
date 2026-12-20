module

public import LeanLab.ExceptionalSet.Decomp547a
public import Mathlib
public import LeanLab.ExceptionalSet.KernelTail385
public import LeanLab.ExceptionalSet.KaracubaThm1Clean1122
public import LeanLab.ExceptionalSet.Selberg524
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Function.Floor

/-!
Cited wall decision for `U1539.lemma9`, P0082, J. Brüdern and A. Perelli,
Goldbach numbers in sparse sequences, Ann. Inst. Fourier 48 (1998) 353-378,
Lemma 9 page 368, proved in section 7 page 370. Run CLOUD-cited-lemma9, 2026-11-20.

VERDICT: FORMALIZE. Lemma 9 is not a cited result. It is the paper's own statement,
proved on half a page, whose only inputs are the paper's Theorem 2, page 354, and
Lemma 4, page 359. Both already exist as the Props `Theorem2` and `Lemma4` of
State1539Data264. Proved here with no open step of their own:

* `shift_minor_of_theorem2`: the DQ5 leaf B, `leaf_shift_minor_dq5`, from `Theorem2`;
* `large_value_shift_of_lemma4`: the DQ5 leaf A, `leaf_large_value_shift_dq5`, from
  `Lemma4` and the two LEAF statements below;
* `lemma9_of_theorem2_lemma4`: the exact type `Lemma9` from `Theorem2` and `Lemma4`;
* `leaf_inv_sq_tail_l9`, the tail bound for the sum of `1/h^2`.

The two LEAF statements of classical Fourier analysis for the explicit trapezoid
`trapL9`, display 40 page 370, are proved below: the decay of its Fourier
coefficients and the pointwise convergence of its Fourier series. `PhiDQ5` of
DQ5Decisions is written out here as its defining sum, so the leaf A and leaf B types
match DQ5 up to unfolding that definition.

QUESTION, page 370: the printed `ψ(α) = Σ_k w_e(k - 2α)` has period 1/2, so it cannot
vanish on `[1/2, 1]` as printed. The intended function is `Σ_k w_e(2k - 2α)`, which is
the trapezoid `trapL9`. The paper's closing "contrary to the
hypothesis" also needs explicit constants; the proof below takes `Δ = (9/5) ℰ^{-1/3}`
and the sharp decay `|c_h| ≤ 4/(π² Δ h²)`, with total error at most `0.94 N ℰ^{-1/3}`.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.DQLemma9

open Real Finset Filter
open scoped Topology
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539

/-! ### Small helpers -/

theorem calE_rpow_l9 (γ κ : ℝ) (N : ℕ) (r : ℝ) :
    calE γ κ N ^ r = Real.exp (κ * Real.log N ^ (3 - 2 * γ) * r) := by
  rw [calE, ← Real.exp_mul]

theorem eC_add_l9 (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_phi_le_l9 (γ : ℝ) (N : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc (N / 2) N, eC (β * F γ n)‖ ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Ioc (N / 2) N, ‖eC (β * F γ n)‖ := norm_sum_le _ _
    _ = ((N - N / 2 : ℕ) : ℝ) := by simp [norm_eC, Nat.card_Ioc]
    _ ≤ _ := by exact_mod_cast (show N - N / 2 ≤ N by omega)

theorem tendsto_L_l9 (γ : ℝ) (hγ2 : γ < 3 / 2) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (3 - 2 * γ)) atTop atTop :=
  (tendsto_rpow_atTop (by linarith : 0 < 3 - 2 * γ)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_logpow_l9 (p : ℝ) (hp : 0 < p) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-! ### Leaf B of DQ5 from Theorem 2, page 370 last paragraph -/

set_option maxHeartbeats 1000000 in
/-- DQ5 leaf B, `leaf_shift_minor_dq5`, P0082 page 370 last paragraph: Theorem 2 on the
shifted window. CONDITIONAL ON `Theorem2`, nothing else open. -/
theorem shift_minor_of_theorem2 (hT : Theorem2) :
    ∀ γ : ℝ, 1 < γ → γ < 3 / 2 → ∀ δ : ℝ, 0 < δ → δ < γ - 1 →
      ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ β : ℝ, F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ + 2 →
          ‖∑ n ∈ Ioc (N / 2) N, eC (β * F γ n)‖ ≤ N * calE γ κ N ^ (-(1 : ℝ)) := by
  intro γ hγ1 hγ2 δ hδ hδγ
  set C := (δ + (γ - 1)) / 2 with hCdef
  have hC : 0 < C := by rw [hCdef]; linarith
  have hCγ : C < γ - 1 := by rw [hCdef]; linarith
  have hδC : δ < C := by rw [hCdef]; linarith
  obtain ⟨η, A, hη, hsum⟩ := hT γ hγ1 hγ2 (1 - δ) C (by linarith) (by linarith) hC hCγ
  have hp0 : 0 < 3 - 2 * γ := by linarith
  have hp1 : 3 - 2 * γ < 1 := by linarith
  refine ⟨η / 4, by positivity, fun κ hκ hκη => ?_⟩
  -- eventual conditions
  set ε := (C - δ) / (2 * C) with hεdef
  have hε : 0 < ε := by rw [hεdef]; apply div_pos <;> linarith
  have hεC : C * (1 - ε) = (C + δ) / 2 := by rw [hεdef]; field_simp; ring
  obtain ⟨Nb, hNb⟩ := Decomp547a.upper_half_power_lower γ ε (by linarith) hε
  obtain ⟨Nc, hNc⟩ := eventually_atTop.mp ((tendsto_logpow_l9 γ (by linarith)).eventually_ge_atTop
    (Real.log 4 / ((C - δ) / 2)))
  have hLt := tendsto_L_l9 γ hγ2
  obtain ⟨Nd, hNd⟩ := eventually_atTop.mp (hLt.eventually_ge_atTop
    (Real.log (2 * |A| + 1) / (η / 4)))
  have hratio : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (1 - (3 - 2 * γ))) atTop atTop :=
    tendsto_logpow_l9 _ (by linarith)
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp (hratio.eventually_ge_atTop (η / 2))
  refine ⟨max 16 (max Nb (max Nc (max Nd Ne))), fun N hN β hβlo hβhi => ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNb' := hNb N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hNc' := hNc N ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hN)
  have hNd' := hNd N (((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hN)
  have hNe' := hNe N (((((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hN)
  set M := (N + 1) / 2 with hMdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL : 0 ≤ Real.log (N : ℝ) := hlogpos.le
  set L := Real.log (N : ℝ) ^ (3 - 2 * γ) with hLdef
  have hLnn : 0 ≤ L := Real.rpow_nonneg hL _
  obtain ⟨hmL, hlog⟩ := Decomp547a.upper_half_log N hN16
  -- frequency range
  have hXδ : 1 ≤ F γ N ^ δ := by
    rw [F, ← Real.exp_mul]
    exact Real.one_le_exp (mul_nonneg (Real.rpow_nonneg hL _) hδ.le)
  have hupper : |β| ≤ F γ M ^ C := by
    have h4 : |β| ≤ 4 * F γ N ^ δ := by linarith
    have hrw : 4 * F γ N ^ δ = Real.exp (Real.log 4 + Real.log (N : ℝ) ^ γ * δ) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), F, ← Real.exp_mul]
    have hrw2 : F γ M ^ C = Real.exp (Real.log (M : ℝ) ^ γ * C) := by
      rw [F, ← Real.exp_mul]
    rw [hrw2]
    refine h4.trans (hrw ▸ Real.exp_le_exp.mpr ?_)
    have hc1 : Real.log 4 ≤ (C - δ) / 2 * Real.log (N : ℝ) ^ γ := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < (C - δ) / 2)).mp hNc'
      linarith
    have hc2 := mul_le_mul_of_nonneg_left hNb' hC.le
    rw [← mul_assoc, hεC] at hc2
    nlinarith
  have hlower : F γ (2 * (M : ℕ)) ^ (-(1 - δ)) ≤ |β| := by
    refine le_trans ?_ hβlo.le
    have hdouble : (N : ℝ) ≤ 2 * (M : ℕ) := by
      exact_mod_cast (show N ≤ 2 * ((N + 1) / 2) by omega)
    have hpow : Real.log (N : ℝ) ^ γ ≤ Real.log (2 * (M : ℕ) : ℝ) ^ γ :=
      Real.rpow_le_rpow hL (Real.log_le_log hNpos hdouble) (by linarith)
    simp only [F, ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hraw := hsum M (by omega) β hlower hupper
  -- compare log M with log N
  have hpow : L ≤ 2 * Real.log (M : ℝ) ^ (3 - 2 * γ) := by
    calc
      L ≤ (2 * Real.log (M : ℝ)) ^ (3 - 2 * γ) := Real.rpow_le_rpow hL hlog hp0.le
      _ = (2 : ℝ) ^ (3 - 2 * γ) * Real.log (M : ℝ) ^ (3 - 2 * γ) :=
        Real.mul_rpow (by norm_num) hmL.le
      _ ≤ 2 * Real.log (M : ℝ) ^ (3 - 2 * γ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hmL.le _)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp1.le
  have hdecay : Real.exp (-η * Real.log (M : ℝ) ^ (3 - 2 * γ)) ≤
      Real.exp (-(η / 2) * L) := Real.exp_le_exp.mpr (by nlinarith)
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (show (N + 1) / 2 ≤ N by omega)
  have hexp1 : ‖expSumF γ β M‖ ≤ |A| * N * Real.exp (-(η / 2) * L) := by
    refine hraw.trans ?_
    have hA : A ≤ |A| := le_abs_self A
    have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    calc A * M * Real.exp (-η * Real.log (M : ℝ) ^ (3 - 2 * γ))
        ≤ |A| * M * Real.exp (-η * Real.log (M : ℝ) ^ (3 - 2 * γ)) := by gcongr
      _ ≤ |A| * N * Real.exp (-(η / 2) * L) := by gcongr
  have hend := Decomp547a.upper_half_sum_norm_le γ β N
  -- the two small terms
  have hd : |A| * Real.exp (-(η / 4) * L) ≤ 1 / 2 := by
    have hlogle : Real.log (2 * |A| + 1) ≤ η / 4 * L := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < η / 4)).mp hNd'
      linarith
    have he : 2 * |A| + 1 ≤ Real.exp (η / 4 * L) := by
      calc 2 * |A| + 1 = Real.exp (Real.log (2 * |A| + 1)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hlogle
    have hpos := Real.exp_pos (-(η / 4) * L)
    have hprod : Real.exp (η / 4 * L) * Real.exp (-(η / 4) * L) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [abs_nonneg A]
  have he' : 1 ≤ N * Real.exp (-(η / 4) * L) / 2 := by
    -- (η/4) L ≤ log N - log 2
    have hscale : η / 2 * L ≤ Real.log (N : ℝ) := by
      have he : (3 - 2 * γ) + (1 - (3 - 2 * γ)) = 1 := by ring
      calc η / 2 * L = L * (η / 2) := by ring
        _ ≤ L * Real.log (N : ℝ) ^ (1 - (3 - 2 * γ)) := mul_le_mul_of_nonneg_left hNe' hLnn
        _ = Real.log (N : ℝ) := by rw [hLdef, ← Real.rpow_add hlogpos, he, Real.rpow_one]
    have hlog4 : Real.log 4 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ N))
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog2 : η / 4 * L + Real.log 2 ≤ Real.log (N : ℝ) := by linarith
    have hE : Real.exp (η / 4 * L) * 2 ≤ N := by
      calc Real.exp (η / 4 * L) * 2 = Real.exp (η / 4 * L + Real.log 2) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hlog2
        _ = N := Real.exp_log hNpos
    have hprod : Real.exp (η / 4 * L) * Real.exp (-(η / 4) * L) = 1 := by
      rw [← Real.exp_add]; simp
    have hq := Real.exp_pos (-(η / 4) * L)
    have h2 : 2 ≤ N * Real.exp (-(η / 4) * L) :=
      calc (2 : ℝ) = Real.exp (η / 4 * L) * 2 * Real.exp (-(η / 4) * L) := by
            rw [mul_right_comm, hprod]; ring
        _ ≤ N * Real.exp (-(η / 4) * L) := mul_le_mul_of_nonneg_right hE hq.le
    linarith
  have hmain : ‖∑ n ∈ Ioc (N / 2) N, eC (β * F γ n)‖ ≤ N * Real.exp (-(η / 4) * L) := by
    have hq := Real.exp_pos (-(η / 4) * L)
    have hsplit : Real.exp (-(η / 2) * L) =
        Real.exp (-(η / 4) * L) * Real.exp (-(η / 4) * L) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : |A| * N * Real.exp (-(η / 2) * L) ≤ N * Real.exp (-(η / 4) * L) / 2 := by
      rw [hsplit]
      calc |A| * N * (Real.exp (-(η / 4) * L) * Real.exp (-(η / 4) * L))
          = (N * Real.exp (-(η / 4) * L)) * (|A| * Real.exp (-(η / 4) * L)) := by ring
        _ ≤ (N * Real.exp (-(η / 4) * L)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hd (mul_nonneg hNpos.le hq.le)
        _ = N * Real.exp (-(η / 4) * L) / 2 := by ring
    linarith
  refine hmain.trans ?_
  rw [calE_rpow_l9]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNpos.le
  have := mul_le_mul_of_nonneg_right hκη hLnn
  rw [← hLdef]
  linarith

/-! ### The two open leaves, page 370 -/

/-- The smoothed parity cutoff of P0082 page 370, `ψ(α) = Σ_k w_e(2k - 2α)` with `w_e` of
display 31 page 367, read with the page 370 misprint fixed, see the header QUESTION:
the 1-periodic trapezoid in `t = {α}` that rises on `[0, Δ/4]`, is 1 on `[Δ/4, 1/2 - Δ/4]`,
falls on `[1/2 - Δ/4, 1/2]` and is 0 on `[1/2, 1)`. -/
noncomputable def trapL9 (Δ β : ℝ) : ℝ :=
  max 0 (min 1 (min (4 * Int.fract β / Δ) (4 * (1 / 2 - Int.fract β) / Δ)))

/-! Proved helpers for the coefficient leaf below, AI written, run CLOUD-burst20261120b-lemma9_fourier. -/

theorem inv_sq_telescope_l9 (m : ℝ) (hm : 1 ≤ m) :
    1 / m ^ 2 ≤ 1 / (m - 1 / 2) - 1 / (m + 1 / 2) := by
  have h1 : 0 < m - 1 / 2 := by linarith
  have h2 : 0 < m + 1 / 2 := by linarith
  have h3 : 0 < m ^ 2 := by positivity
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
  nlinarith

theorem partial_inv_sq_aux_l9 (K : ℕ) :
    ∀ m : ℕ, K + 1 ≤ m →
      ∑ n ∈ Finset.range m, (if K < n then 1 / (n : ℝ) ^ 2 else 0) ≤
        1 / ((K : ℝ) + 1 / 2) - 1 / ((m : ℝ) - 1 / 2) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero (fun n hn => by
      rw [Finset.mem_range] at hn; rw [if_neg (by omega)])]
    push_cast
    have : (K : ℝ) + 1 - 1 / 2 = K + 1 / 2 := by ring
    rw [this, sub_self]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, if_pos (by omega)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have ht := inv_sq_telescope_l9 (m : ℝ) hm1
    push_cast
    have : (m : ℝ) + 1 - 1 / 2 = m + 1 / 2 := by ring
    rw [this]
    linarith

theorem partial_inv_sq_l9 (K m : ℕ) :
    ∑ n ∈ Finset.range m, (if K < n then 1 / (n : ℝ) ^ 2 else 0) ≤ 1 / ((K : ℝ) + 1 / 2) := by
  by_cases hm : K + 1 ≤ m
  · have h := partial_inv_sq_aux_l9 K m hm
    have hpos : 0 ≤ 1 / ((m : ℝ) - 1 / 2) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      apply div_nonneg zero_le_one; linarith
    linarith
  · rw [Finset.sum_eq_zero (fun n hn => by
      rw [Finset.mem_range] at hn; rw [if_neg (by omega)])]
    positivity

theorem tail_of_nat_l9 (f : ℤ → ℝ) (a : ℕ → ℝ) (B : ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (hpart : ∀ m, ∑ n ∈ Finset.range m, a n ≤ B) (h0 : a 0 = 0)
    (hf1 : ∀ n : ℕ, f n = a n) (hf2 : ∀ n : ℕ, f (-(n + 1)) = a (n + 1)) :
    Summable f ∧ ∑' h, f h ≤ 2 * B := by
  have hA : Summable a := summable_of_sum_range_le ha0 hpart
  have hAle : ∑' n, a n ≤ B := Real.tsum_le_of_sum_range_le ha0 hpart
  have hA1 : Summable (fun n : ℕ => a (n + 1)) := (summable_nat_add_iff 1).mpr hA
  have hA1le : ∑' n, a (n + 1) ≤ B := by
    refine Real.tsum_le_of_sum_range_le (fun n => ha0 _) (fun m => ?_)
    have h := hpart (m + 1)
    rw [Finset.sum_range_succ', h0, add_zero] at h
    exact h
  have e1 : (fun n : ℕ => f n) = a := funext hf1
  have e2 : (fun n : ℕ => f (-(n + 1))) = fun n => a (n + 1) := funext hf2
  have hs := HasSum.of_nat_of_neg_add_one (f := f) (e1 ▸ hA.hasSum) (e2 ▸ hA1.hasSum)
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  simp only [hf1, hf2]
  linarith

/-- P0082 page 370, the removal of the terms with `|h| > ℰ^{2/3}` "by (40)", in the
elementary form `Σ_{|h| > K} h^{-2} ≤ 2/(K + 1/2)`, from `h^{-2} ≤ 1/(h - 1/2) - 1/(h + 1/2)`.
No cited input. Proved here, it was planned as a LEAF. -/
theorem leaf_inv_sq_tail_l9 (K : ℕ) :
    Summable (fun h : ℤ => if (K : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0) ∧
      ∑' h : ℤ, (if (K : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0) ≤ 2 / ((K : ℝ) + 1 / 2) := by
  have h := tail_of_nat_l9 (fun h : ℤ => if (K : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0)
    (fun n : ℕ => if K < n then 1 / (n : ℝ) ^ 2 else 0) (1 / ((K : ℝ) + 1 / 2))
    (fun n => by split_ifs <;> positivity) (partial_inv_sq_l9 K) (by simp)
    (fun n => by
      have : |(n : ℤ)| = n := abs_of_nonneg (by positivity)
      rw [this]; simp only [Nat.cast_lt, Int.cast_natCast])
    (fun n => by
      have : |(-((n : ℤ) + 1))| = ((n + 1 : ℕ) : ℤ) := by
        rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; rfl
      rw [this]; simp only [Nat.cast_lt]
      split_ifs <;> push_cast <;> ring)
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

/-! ### Display 41 for one `N`, no asymptotics -/

theorem even_floor_iff_l9 (y : ℝ) : Even ⌊y⌋ ↔ Int.fract (1 / 2 * y) < 1 / 2 := by
  set m := ⌊1 / 2 * y⌋ with hm
  set t := Int.fract (1 / 2 * y) with ht
  have hy : y = 2 * m + 2 * t := by
    rw [hm, ht, Int.fract]; ring
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  constructor
  · intro he
    by_contra hlt
    push_neg at hlt
    have hfl : ⌊y⌋ = 2 * m + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfl] at he
    exact (Int.not_even_iff_odd.mpr ⟨m, rfl⟩) he
  · intro hlt
    have hfl : ⌊y⌋ = 2 * m := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfl]
    exact ⟨m, by ring⟩

/-- The bad set of the smoothing step: `{F(n)/2}` in a ramp of `ψ`. -/
theorem smoothing_l9 (γ : ℝ) (N : ℕ) (α Δ : ℝ) (ψ : ℝ → ℝ)
    (hψ01 : ∀ β : ℝ, 0 ≤ ψ β ∧ ψ β ≤ 1)
    (hψ0 : ∀ β : ℝ, 1 / 2 ≤ Int.fract β → ψ β = 0)
    (hψ1 : ∀ β : ℝ, Δ / 4 ≤ Int.fract β → Int.fract β ≤ 1 / 2 - Δ / 4 → ψ β = 1) :
    ‖Phie γ N α - ∑ n ∈ Ioc (N / 2) N, (ψ (1 / 2 * F γ n) : ℂ) * eC (α * F γ n)‖ ≤
      (((Ioc (N / 2) N).filter (fun n : ℕ =>
        (0 ≤ Int.fract (1 / 2 * F γ n) ∧ Int.fract (1 / 2 * F γ n) < Δ / 4) ∨
        (1 / 2 - Δ / 4 ≤ Int.fract (1 / 2 * F γ n) ∧ Int.fract (1 / 2 * F γ n) < 1 / 2))).card
        : ℝ) := by
  classical
  have hPhie : Phie γ N α = ∑ n ∈ Ioc (N / 2) N,
      ((if Even (nu γ n) then (1 : ℝ) else 0 : ℝ) : ℂ) * eC (α * F γ n) := by
    rw [Phie, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    split_ifs <;> simp
  rw [hPhie, ← Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  rw [← sub_mul, norm_mul, norm_eC, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  set t := Int.fract (1 / 2 * F γ n) with ht
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have hev : Even (nu γ n) ↔ t < 1 / 2 := even_floor_iff_l9 (F γ n)
  obtain ⟨hp0, hp1⟩ := hψ01 (1 / 2 * F γ n)
  by_cases hbad : (0 ≤ t ∧ t < Δ / 4) ∨ (1 / 2 - Δ / 4 ≤ t ∧ t < 1 / 2)
  · rw [if_pos hbad]
    push_cast
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · rw [if_neg hbad]
    push_neg at hbad
    push_cast
    by_cases hhalf : 1 / 2 ≤ t
    · have hne : ¬ Even (nu γ n) := fun h => by linarith [hev.mp h]
      rw [if_neg hne, hψ0 _ hhalf]; simp
    · push_neg at hhalf
      have hlo : Δ / 4 ≤ t := hbad.1 ht0
      have hle : t ≤ 1 / 2 - Δ / 4 := by
        by_contra h; push_neg at h; linarith [hbad.2 h.le]
      rw [if_pos (hev.mpr hhalf), hψ1 _ hlo hle]; simp

/-- Second line of display 41: the smoothed sum is `Σ_h c_h Φ(α + h/2)`. -/
theorem expansion_l9 (γ : ℝ) (N : ℕ) (α : ℝ) (ψ : ℝ → ℝ) (c : ℤ → ℂ)
    (hser : ∀ β : ℝ, HasSum (fun h : ℤ => c h * eC (h * β)) (ψ β : ℂ)) :
    HasSum (fun h : ℤ => c h * ∑ n ∈ Ioc (N / 2) N, eC ((α + h / 2) * F γ n))
      (∑ n ∈ Ioc (N / 2) N, (ψ (1 / 2 * F γ n) : ℂ) * eC (α * F γ n)) := by
  have hsum := hasSum_sum (s := Ioc (N / 2) N)
    (fun n _ => (hser (1 / 2 * F γ n)).mul_right (eC (α * F γ n)))
  convert hsum using 1
  funext h
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [mul_assoc, ← eC_add_l9]
  congr 2
  ring

/-- Display 41 truncated at `|h| ≤ K`, for one `N`, with the two leaves. -/
theorem truncated_l9 (γ : ℝ) (N : ℕ) (α Δ : ℝ) (hΔ0 : 0 < Δ) (c : ℤ → ℂ) (T : ℂ)
    (hT : HasSum (fun h : ℤ => c h * ∑ n ∈ Ioc (N / 2) N, eC ((α + h / 2) * F γ n)) T)
    (hc0 : ∀ h : ℤ, ‖c h‖ ≤ 1 / 2)
    (hc : ∀ h : ℤ, h ≠ 0 → ‖c h‖ ≤ 41 / 100 / (Δ * (h : ℝ) ^ 2))
    (K : ℕ) (Mb : ℝ)
    (hsmall : ∀ h : ℤ, |h| ≤ (K : ℤ) →
      ‖∑ n ∈ Ioc (N / 2) N, eC ((α + h / 2) * F γ n)‖ ≤ Mb) :
    ‖T‖ ≤ N * (41 / 100 / Δ) * (2 / ((K : ℝ) + 1 / 2)) + Mb * (1 / 2 + 41 / 100 / Δ * 4) := by
  classical
  set g : ℤ → ℂ := fun h => c h * ∑ n ∈ Ioc (N / 2) N, eC ((α + h / 2) * F γ n) with hg
  set S : Finset ℤ := Finset.Icc (-(K : ℤ)) K with hS
  have hmem : ∀ h : ℤ, h ∈ S ↔ |h| ≤ (K : ℤ) := by
    intro h; rw [hS, Finset.mem_Icc, abs_le]
  have hgS : HasSum (fun h => if h ∈ S then g h else 0) (∑ h ∈ S, g h) := by
    have : HasSum (fun h => if h ∈ S then g h else 0)
        (∑ b ∈ S, (if b ∈ S then g b else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun b hb => by simp [hb])
    convert this using 1
    exact Finset.sum_congr rfl (fun h hh => by simp [hh])
  obtain ⟨hsum2, htail2⟩ := leaf_inv_sq_tail_l9 K
  obtain ⟨hsum0, htail0⟩ := leaf_inv_sq_tail_l9 0
  have hΦ : ∀ h : ℤ, ‖∑ n ∈ Ioc (N / 2) N, eC ((α + h / 2) * F γ n)‖ ≤ (N : ℝ) :=
    fun h => norm_phi_le_l9 γ N _
  have hA : 0 ≤ 41 / 100 / Δ := by positivity
  -- the tail
  have htail : ‖T - ∑ h ∈ S, g h‖ ≤
      N * (41 / 100 / Δ) * ∑' h : ℤ, (if (K : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0) := by
    have hb := (hsum2.hasSum.mul_left ((N : ℝ) * (41 / 100 / Δ)))
    refine (hT.sub hgS).norm_le_of_bounded hb (fun h => ?_)
    by_cases hh : h ∈ S
    · simp only [if_pos hh, sub_self, norm_zero]
      have := (hmem h).mp hh
      rw [if_neg (not_lt.mpr this)]; simp
    · simp only [if_neg hh, sub_zero]
      have hK : (K : ℤ) < |h| := lt_of_not_ge (fun h' => hh ((hmem h).mpr h'))
      rw [if_pos hK]
      have hne : h ≠ 0 := by
        rintro rfl; simp at hK; omega
      rw [hg, norm_mul]
      have hc' := hc h hne
      have hpos : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
      calc ‖c h‖ * ‖∑ n ∈ Ioc (N / 2) N, eC ((α + h / 2) * F γ n)‖
          ≤ 41 / 100 / (Δ * (h : ℝ) ^ 2) * N :=
            mul_le_mul hc' (hΦ h) (norm_nonneg _) (by positivity)
        _ = N * (41 / 100 / Δ) * (1 / (h : ℝ) ^ 2) := by field_simp
  -- the main part
  have hMb : 0 ≤ Mb := (norm_nonneg _).trans (hsmall 0 (by simp))
  have hmain : ‖∑ h ∈ S, g h‖ ≤ Mb * (1 / 2 + 41 / 100 / Δ * 4) := by
    have h1 : ‖∑ h ∈ S, g h‖ ≤ ∑ h ∈ S, ‖c h‖ * Mb := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h hh => ?_))
      rw [hg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hsmall h ((hmem h).mp hh)) (norm_nonneg _)
    have h2 : ∑ h ∈ S, ‖c h‖ ≤ ∑ h ∈ S, ((if h = 0 then (1 / 2 : ℝ) else 0) +
        41 / 100 / Δ * (if ((0 : ℕ) : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0)) := by
      refine Finset.sum_le_sum (fun h _ => ?_)
      by_cases h0 : h = 0
      · subst h0; simpa using hc0 0
      · have hpos : ((0 : ℕ) : ℤ) < |h| := by simpa using h0
        rw [if_neg h0, if_pos hpos, zero_add]
        have hpos' : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
        calc ‖c h‖ ≤ 41 / 100 / (Δ * (h : ℝ) ^ 2) := hc h h0
          _ = 41 / 100 / Δ * (1 / (h : ℝ) ^ 2) := by field_simp
    have h3 : ∑ h ∈ S, ((if h = 0 then (1 / 2 : ℝ) else 0) +
        41 / 100 / Δ * (if ((0 : ℕ) : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0)) ≤
        1 / 2 + 41 / 100 / Δ * 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
      have h0S : (0 : ℤ) ∈ S := (hmem 0).mpr (by simp)
      rw [if_pos h0S]
      have hle : ∑ h ∈ S, (if ((0 : ℕ) : ℤ) < |h| then 1 / (h : ℝ) ^ 2 else 0) ≤ 4 := by
        refine (hsum0.sum_le_tsum S (fun h _ => ?_)).trans ?_
        · split_ifs <;> positivity
        · calc _ ≤ 2 / (((0 : ℕ) : ℝ) + 1 / 2) := htail0
            _ = 4 := by norm_num
      have := mul_le_mul_of_nonneg_left hle hA
      linarith
    calc ‖∑ h ∈ S, g h‖ ≤ ∑ h ∈ S, ‖c h‖ * Mb := h1
      _ = Mb * ∑ h ∈ S, ‖c h‖ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ ≤ Mb * (1 / 2 + 41 / 100 / Δ * 4) := mul_le_mul_of_nonneg_left (h2.trans h3) hMb
  have htail' := mul_le_mul_of_nonneg_left htail2 (by positivity : (0 : ℝ) ≤ N * (41 / 100 / Δ))
  calc ‖T‖ = ‖(T - ∑ h ∈ S, g h) + ∑ h ∈ S, g h‖ := by ring_nf
    _ ≤ ‖T - ∑ h ∈ S, g h‖ + ‖∑ h ∈ S, g h‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- The constant bookkeeping behind "contrary to the hypothesis", page 370, with
`Δ = (9/5) x`, `x = ℰ^{-1/3} ≤ 1/100`, `K = ⌊ℰ^{2/3}⌋` and the Lemma 4 error `E ≤ x/100`. -/
theorem numeric_l9 (N x K E : ℝ) (hN : 0 ≤ N) (hx0 : 0 < x) (hx : x ≤ 1 / 100)
    (hK : 1 / x ^ 2 - 1 ≤ K) (hE : E ≤ x / 100) :
    N * (9 / 5 * x) / 4 + 2 * N * E +
      (N * (41 / 100 / (9 / 5 * x)) * (2 / (K + 1 / 2)) +
        N * x ^ 3 * (1 / 2 + 41 / 100 / (9 / 5 * x) * 4)) ≤ 95 / 100 * (N * x) := by
  have hx2 : x ^ 2 ≤ 1 / 10000 := by nlinarith
  have hx2p : 0 < x ^ 2 := by positivity
  have hinv : 10000 ≤ 1 / x ^ 2 := by
    rw [le_div_iff₀ hx2p]; nlinarith
  have hKlow : 99 / 100 * (1 / x ^ 2) ≤ K + 1 / 2 := by linarith
  have hKpos : 0 < 99 / 100 * (1 / x ^ 2) := by positivity
  have hfrac : 2 / (K + 1 / 2) ≤ 200 / 99 * x ^ 2 := by
    calc 2 / (K + 1 / 2) ≤ 2 / (99 / 100 * (1 / x ^ 2)) :=
          div_le_div_of_nonneg_left (by norm_num) hKpos hKlow
      _ = 200 / 99 * x ^ 2 := by field_simp; ring
  have hc : 41 / 100 / (9 / 5 * x) = 41 / 180 * (1 / x) := by field_simp; ring
  rw [hc]
  have hcpos : 0 ≤ N * (41 / 180 * (1 / x)) := by positivity
  have h3 : N * (41 / 180 * (1 / x)) * (2 / (K + 1 / 2)) ≤ 8200 / 17820 * (N * x) := by
    calc N * (41 / 180 * (1 / x)) * (2 / (K + 1 / 2))
        ≤ N * (41 / 180 * (1 / x)) * (200 / 99 * x ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac hcpos
      _ = 8200 / 17820 * (N * x) := by field_simp; ring
  have h4 : N * x ^ 3 * (1 / 2 + 41 / 180 * (1 / x) * 4) ≤ 1 / 100 * (N * x) := by
    have he : N * x ^ 3 * (1 / 2 + 41 / 180 * (1 / x) * 4) =
        (N * x) * (x ^ 2 / 2 + 164 / 180 * x) := by field_simp; ring
    rw [he]
    have hNx : 0 ≤ N * x := by positivity
    have hq : x ^ 2 / 2 + 164 / 180 * x ≤ 1 / 100 := by nlinarith
    calc (N * x) * (x ^ 2 / 2 + 164 / 180 * x) ≤ (N * x) * (1 / 100) :=
          mul_le_mul_of_nonneg_left hq hNx
      _ = 1 / 100 * (N * x) := by ring
  have h2 : 2 * N * E ≤ 2 / 100 * (N * x) := by
    have := mul_le_mul_of_nonneg_left hE hN
    nlinarith
  have h1 : N * (9 / 5 * x) / 4 = 45 / 100 * (N * x) := by ring
  have hNx : 0 ≤ N * x := by positivity
  linarith

/-! ### Leaf A of DQ5 from Lemma 4 and the two leaves, page 370 displays 40 and 41 -/

/-! ### Lemma 9 -/

/-- Page 370: eventually `ℰ^(2/3) < 2 X^δ + 2`. Same proof as DQ5 `height_below_window_dq5`. -/
theorem height_below_window_l9 (γ : ℝ) (hγ₁ : 1 < γ) (δ κ : ℝ) (hδ : 0 < δ) :
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → calE γ κ N ^ (2 / 3 : ℝ) < 2 * F γ N ^ δ + 2 := by
  have ht : Tendsto (fun N : ℕ => δ * Real.log (N : ℝ) ^ (3 * γ - 3)) atTop atTop :=
    (tendsto_logpow_l9 _ (by linarith)).const_mul_atTop hδ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (κ * (2 / 3)))
  refine ⟨max 2 N₀, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hrate := hN₀ N ((le_max_right _ _).trans hN)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have he : (3 - 2 * γ) + (3 * γ - 3) = γ := by ring
  have hexponent : (κ * Real.log (N : ℝ) ^ (3 - 2 * γ)) * (2 / 3) ≤
      Real.log (N : ℝ) ^ γ * δ := by
    calc (κ * Real.log (N : ℝ) ^ (3 - 2 * γ)) * (2 / 3)
        = Real.log (N : ℝ) ^ (3 - 2 * γ) * (κ * (2 / 3)) := by ring
      _ ≤ Real.log (N : ℝ) ^ (3 - 2 * γ) * (δ * Real.log (N : ℝ) ^ (3 * γ - 3)) :=
        mul_le_mul_of_nonneg_left hrate (Real.rpow_nonneg hlog.le _)
      _ = Real.log (N : ℝ) ^ γ * δ := by
        rw [mul_left_comm _ δ, ← Real.rpow_add hlog, he]
        ring
  have hreverse : calE γ κ N ^ (2 / 3 : ℝ) ≤ F γ N ^ δ := by
    rw [calE, F, ← Real.exp_mul, ← Real.exp_mul]
    exact Real.exp_le_exp.mpr hexponent
  have hpos : 0 < F γ N ^ δ := Real.rpow_pos_of_pos (Real.exp_pos _) δ
  linarith

end LeanLab.ExceptionalSet.DQLemma9

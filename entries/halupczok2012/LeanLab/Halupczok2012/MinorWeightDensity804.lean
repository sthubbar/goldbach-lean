module

public import LeanLab.Halupczok2012.MinorDensity804
public import LeanLab.Halupczok2012.MinorZeroWeight804

/-!
Perelli and Pintz 1993 page 48 displays 25 and 26.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorWeightDensity

open Finset
open scoped Classical
open LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Task804MinorDensity

/-- PP1993 page 48 display 25. A dyadic height index bounds the smooth
reciprocal squared weight by the corresponding geometric weight. -/
theorem height_index_weight {T Y γ : ℝ} (hT : 0 < T)
    {J : ℕ} (hJ : Y ≤ T * (2 : ℝ) ^ J) (hγ : |γ| ≤ Y) :
    ∃ j ≤ J, |γ| ≤ min Y (T * (2 : ℝ) ^ j) ∧
      1 / (1 + (γ / T) ^ 2) ≤ 4 / (2 : ℝ) ^ (2 * j) := by
  let p := fun j : ℕ => |γ| ≤ T * (2 : ℝ) ^ j
  have hp : ∃ j : ℕ, p j := ⟨J, hγ.trans hJ⟩
  let j := Nat.find hp
  have hj := Nat.find_spec hp
  refine ⟨j, Nat.find_min' hp (hγ.trans hJ), le_min hγ hj, ?_⟩
  rcases Nat.eq_zero_or_pos j with hzero | hpos
  · rw [hzero]
    simp only [mul_zero, pow_zero, div_one]
    exact (one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_right (sq_nonneg (γ / T)))).trans (by norm_num)
  · have hprev : T * (2 : ℝ) ^ (j - 1) < |γ| :=
      lt_of_not_ge (Nat.find_min hp (Nat.sub_lt hpos one_pos))
    have hpow : (2 : ℝ) ^ (j - 1) ≤ |γ| / T :=
      (le_div_iff₀ hT).mpr (by simpa only [mul_comm] using hprev.le)
    have h2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      nth_rw 1 [show j = (j - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    -- Write the dyadic square directly to avoid a real exponent coercion.
    have hpow2 : (2 : ℝ) ^ (2 * j) ≤ 4 * (1 + (γ / T) ^ 2) := by
      rw [Nat.mul_comm, pow_mul, h2, mul_pow, ← sq_abs (γ / T), abs_div, abs_of_pos hT]
      have hh := pow_le_pow_left₀ (by positivity) hpow 2
      nlinarith
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hpow2)

set_option maxHeartbeats 2000000 in
/-- PP1993 page 48 display 26. The density count implies the uniform
good character bound for the common smooth weight. CONDITIONAL ON the
density estimate in page 47 display 18. -/
theorem good_character_zero_density (hD : DensityHyp) :
    ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ K N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Qs Y ε →
      (q : ℝ) / q.totient *
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ),
          ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
            (Y ^ (2 * ρ.re - 1) / (1 + (((q : ℝ) * Qs Y ε) * ρ.im / Y) ^ 2))) ≤
        K * Y * Real.log N ^ (-(2 * A + 10)) := by
  intro ε A hε hε' hA
  obtain ⟨C, hC, hCount⟩ := hD (ε / 4) (by positivity)
  obtain ⟨N0, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 12)).eventually_ge_atTop 64)
  let B := 16 * 2 ^ 14 * Real.exp 2 * C
  refine ⟨48 * B, max N0 (Real.exp 1), ?_⟩
  intro N Y hN hYlo hYN q inst hqQ
  have hNexp := (le_max_right N0 (Real.exp 1)).trans hN
  have hNp : 0 < N := (Real.exp_pos 1).trans_le hNexp
  have hN1 : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  let L := Real.log N
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNp).mpr hNexp
  have hLp : 0 < L := by linarith
  have hY64 : 64 ≤ Y := (hn N ((le_max_left N0 _).trans hN)).trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (show (7 / 12 : ℝ) ≤ 7 / 12 + ε by linarith)).trans hYlo)
  have hYp : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hLY := Real.log_le_log hYp hYN
  let Q := Qs Y ε
  let h := (q : ℝ) * Q
  let T := Y / h
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hQpos : 0 < Q := by dsimp [Q, Qs, Split398aMinor.Hs]; positivity
  have hQ1 : 1 ≤ Q := by
    have hs := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64) hY64 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have h4 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num [Real.rpow_natCast],
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4] at hs
    have hs' := Real.sqrt_le_sqrt (hs.trans
      (Real.rpow_le_rpow_of_exponent_le hY1 (show (1 / 3 : ℝ) ≤ 1 / 3 + ε by linarith)))
    rw [show Real.sqrt 4 = 2 by norm_num] at hs'
    dsimp [Q, Qs, Split398aMinor.Hs]
    linarith
  have hh1 : 1 ≤ h := one_le_mul_of_one_le_of_one_le hq1 hQ1
  have hhp : 0 < h := by linarith
  have hQ2 : Q ^ 2 ≤ Y / 4 := by
    dsimp [Q, Qs, Split398aMinor.Hs]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
    exact div_le_div_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hY1
      (show 1 / 3 + ε ≤ (1 : ℝ) by linarith)).trans_eq (Real.rpow_one _)) (by norm_num)
  have hhY : h ≤ Y / 4 := (mul_le_mul_of_nonneg_right hqQ hQpos.le).trans
    ((by ring : Q * Q = Q ^ 2).le.trans hQ2)
  have hT2 : 2 ≤ T := (le_div_iff₀ hhp).mpr (by linarith)
  have hTp : 0 < T := by linarith
  have hqY : (q : ℝ) ≤ Y := by
    have hp : (q : ℝ) ≤ h := by dsimp [h]; exact le_mul_of_one_le_right hq0.le hQ1
    linarith
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (Y / T) (by norm_num : (1 : ℝ) < 2)
  have hJ' : Y ≤ T * (2 : ℝ) ^ J := by
    simpa only [mul_comm] using ((div_le_iff₀ hTp).mp hJ.le)
  let d := 12 / 5 + ε / 4
  let κ := fun j : ℕ => min Y (T * (2 : ℝ) ^ j)
  let σ := fun i : ℕ => 1 / 2 + (i : ℝ) / L
  let I := (range (⌈L⌉₊ + 1)).filter (fun i => σ i ≤ 1 - rectWidth ε A N)
  let H := range (J + 1)
  let Z₀ (χ : DirichletCharacter ℂ q) : (zeroSet χ (1 / 2) Y).Finite :=
    (LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ Y).subset
      (fun ρ hρ => ⟨hρ.1, hρ.2.2⟩)
  let S (χ : DirichletCharacter ℂ q) :=
    if badChar N Y ε A χ then ∅ else (Z₀ χ).toFinset
  let F (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℝ := analyticOrderNatAt χ.LFunction ρ
  let P (i j : ℕ) (ρ : ℂ) := σ i ≤ ρ.re ∧ |ρ.im| ≤ κ j
  let U (i j : ℕ) := Real.exp 2 * Y ^ (2 * σ i - 1) * (4 / (2 : ℝ) ^ (2 * j))
  have hs (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ S χ) :
      ¬ badChar N Y ε A χ ∧ ρ ∈ zeroSet χ (1 / 2) Y := by
    by_cases hc : ¬ badChar N Y ε A χ
    · exact ⟨hc, (Z₀ χ).mem_toFinset.mp (by simpa [S, hc] using hρ)⟩
    · have hc' : badChar N Y ε A χ := not_not.mp hc
      simp [S, hc'] at hρ
  have hσ₀ (i : ℕ) : 1 / 2 ≤ σ i := by
    dsimp [σ]
    exact le_add_of_nonneg_right (by positivity)
  have hrect : 0 ≤ rectWidth ε A N := by
    unfold rectWidth Bs
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hL1)) hLp.le
  have hκ (j : ℕ) : 2 ≤ κ j := le_min (by linarith)
    (hT2.trans (le_mul_of_one_le_right hTp.le (one_le_pow₀ (by norm_num))))
  have hpoint (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ S χ) :
      F χ ρ * (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2)) ≤
        ∑ i ∈ I, ∑ j ∈ H, if P i j ρ then F χ ρ * U i j else 0 := by
    obtain ⟨hgood, hzero⟩ := hs χ ρ hρ
    obtain ⟨hz, hβ, _, hβ1, hγ⟩ := hzero
    have hβg : ρ.re < 1 - rectWidth ε A N := by
      exact lt_of_not_ge (fun hh => hgood ⟨ρ, hz, hh, hβ1, hγ⟩)
    let i := ⌊(ρ.re - 1 / 2) * L⌋₊
    have hi1 : σ i ≤ ρ.re := by
      dsimp [σ]
      have hf := Nat.floor_le (show 0 ≤ (ρ.re - 1 / 2) * L by nlinarith)
      have he := (div_le_iff₀ hLp).mpr (show (i : ℝ) ≤ (ρ.re - 1 / 2) * L from hf)
      linarith
    have hi2 : ρ.re ≤ σ i + 1 / L := by
      have hf := Nat.lt_floor_add_one ((ρ.re - 1 / 2) * L)
      have he := (le_div_iff₀ hLp).mpr (show (ρ.re - 1 / 2) * L ≤ (i : ℝ) + 1 from hf.le)
      dsimp [σ]
      rw [add_div] at he
      linarith
    have hi : i ∈ I := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hi1.trans hβg.le⟩
      have hiL : (i : ℝ) ≤ L := by
        have hf := Nat.floor_le (show 0 ≤ (ρ.re - 1 / 2) * L by nlinarith)
        have hh := mul_le_mul_of_nonneg_right (show ρ.re - 1 / 2 ≤ 1 by linarith) hLp.le
        linarith
      have hj : i ≤ ⌈L⌉₊ := by exact_mod_cast hiL.trans (Nat.le_ceil L)
      omega
    obtain ⟨j, hj, hjρ, hjw⟩ := height_index_weight hTp hJ' hγ
    have hjH : j ∈ H := mem_range.mpr (by omega)
    have hPow : Y ^ (2 * ρ.re - 1) ≤ Real.exp 2 * Y ^ (2 * σ i - 1) := by
      have he : (2 * (ρ.re - σ i)) * Real.log Y ≤ 2 := by
        calc
          _ ≤ (2 * (ρ.re - σ i)) * L :=
            mul_le_mul_of_nonneg_left hLY (by linarith)
          _ ≤ _ := by
            have hh := (le_div_iff₀ hLp).mp (show ρ.re - σ i ≤ 1 / L by linarith)
            nlinarith
      have ht : Y ^ (2 * (ρ.re - σ i)) ≤ Real.exp 2 := by
        rw [Real.rpow_def_of_pos hYp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        _ = Y ^ (2 * (ρ.re - σ i)) * Y ^ (2 * σ i - 1) := by
          rw [← Real.rpow_add hYp]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
    have hw' : 1 / (1 + (h * ρ.im / Y) ^ 2) ≤ 4 / (2 : ℝ) ^ (2 * j) := by
      have hratio : ρ.im / T = h * ρ.im / Y := by dsimp [T]; field_simp
      rwa [hratio] at hjw
    have hsingle : F χ ρ * (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2)) ≤ F χ ρ * U i j := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hPow hw' (by positivity) (by positivity)) (by dsimp [F]; positivity)
    have hPP : P i j ρ := ⟨hi1, hjρ⟩
    let f (l k : ℕ) : ℝ := if P l k ρ then F χ ρ * U l k else 0
    have hf (l k : ℕ) : 0 ≤ f l k := by
      dsimp [f]
      split_ifs
      · dsimp [F, U]
        positivity
      · exact le_rfl
    refine hsingle.trans ?_
    calc
      _ = f i j := (ite_eq_left hPP).symm
      _ ≤ (∑ k ∈ H, f i k) := single_le_sum (fun k _ => hf i k) hjH
      _ ≤ (∑ l ∈ I, ∑ k ∈ H, f l k) :=
        single_le_sum (fun l _ => sum_nonneg (fun k _ => hf l k)) hi
  let G := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)
  have hsum1 :
      (∑ χ ∈ G, ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y, F χ ρ *
        (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2))) ≤
      ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ S χ,
        ∑ i ∈ I, ∑ j ∈ H, if P i j ρ then F χ ρ * U i j else 0 := by
    dsimp only [G]
    rw [sum_filter]
    refine sum_le_sum fun χ _ => ?_
    by_cases hc : badChar N Y ε A χ
    · simp [S, hc]
    · rw [ite_eq_left hc, finsum_mem_eq_finite_toFinset_sum _ (Z₀ χ)]
      have hS : S χ = (Z₀ χ).toFinset := by dsimp [S]; rw [ite_eq_right hc]
      rw [← hS]
      exact sum_le_sum (hpoint χ)
  have hsum2 :
      (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ S χ,
        ∑ i ∈ I, ∑ j ∈ H, if P i j ρ then F χ ρ * U i j else 0) =
      ∑ i ∈ I, ∑ j ∈ H, U i j *
        ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (S χ).filter (P i j), F χ ρ := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ i ∈ I, ∑ j ∈ H,
          ∑ ρ ∈ S χ, if P i j ρ then F χ ρ * U i j else 0 := by
        apply sum_congr rfl
        intro χ _
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ = ∑ i ∈ I, ∑ j ∈ H, ∑ χ : DirichletCharacter ℂ q,
          ∑ ρ ∈ S χ, if P i j ρ then F χ ρ * U i j else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [mul_sum, sum_filter]
        refine sum_congr rfl fun χ _ => sum_congr rfl fun ρ _ => ?_
        split_ifs <;> simp [mul_comm]
  have hcolumn (i : ℕ) (hi : i ∈ I) (j : ℕ) :
      U i j * (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (S χ).filter (P i j), F χ ρ) ≤
        B * Y * L ^ (-(2 * A + 21)) * (3 / 4 : ℝ) ^ j := by
    have hi' : σ i ≤ 1 - rectWidth ε A N := (mem_filter.mp hi).2
    have hi1 : σ i ≤ 1 := by linarith
    let e := d * (1 - σ i)
    have he : 0 ≤ e := by dsimp [e, d]; positivity
    have hcap := hCount q (κ j) (σ i) (hκ j) (hσ₀ i) hi1 (fun χ => (S χ).filter (P i j)) (by
      intro χ ρ hρ
      obtain ⟨hρS, hp⟩ := mem_filter.mp hρ
      have hz := (hs χ ρ hρS).2
      exact ⟨hz.1, hp.1, hz.2.2.2.1, hp.2⟩)
    have hqκ : (q : ℝ) * κ j ≤ (Y / Q) * (2 : ℝ) ^ j := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hq0.le).trans_eq ?_
      dsimp [T, h]; field_simp
    have hlog : Real.log ((q : ℝ) * κ j) ≤ 2 * L := by
      have ht : 0 < (q : ℝ) * κ j := mul_pos hq0 (by linarith [hκ j])
      have hv : (q : ℝ) * κ j ≤ N * N :=
        mul_le_mul (hqY.trans hYN) ((min_le_left _ _).trans hYN) (by linarith [hκ j]) hNp.le
      exact (Real.log_le_log ht hv).trans_eq (by rw [Real.log_mul hNp.ne' hNp.ne']; dsimp [L]; ring)
    have hlog0 : 0 ≤ Real.log ((q : ℝ) * κ j) := Real.log_nonneg (by
      nlinarith [mul_le_mul hq1 (hκ j) (by norm_num : (0 : ℝ) ≤ 2) hq0.le])
    have hpower : ((q : ℝ) * κ j) ^ e ≤ (Y / Q) ^ e * ((2 : ℝ) ^ j) ^ e := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity [show 0 < κ j by linarith [hκ j]]) hqκ he
    have hdecay : ((2 : ℝ) ^ j) ^ e / (2 : ℝ) ^ (2 * j) ≤ (3 / 4 : ℝ) ^ j := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_sub (by norm_num)]
      push_cast
      have hEq : (j : ℝ) * e - 2 * j = (j : ℝ) * (e - 2) := by ring
      rw [hEq]
      refine (dyadic_height_decay hε hε' (hσ₀ i) hi1 j).trans ?_
      have hc : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 3 / 4 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_le_comm₀ (by positivity) (by norm_num)]
        exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      rw [show -(j : ℝ) / 2 = (-(1 / 2) : ℝ) * j by ring,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hc _
    have hcrit := critical_height_power hε hε' hA hNexp hYlo (hσ₀ i) hi'
    have hcrit' : Y ^ (2 * σ i - 1) * (Y / Q) ^ e ≤
        4 * Y * L ^ (-(2 * A + 35)) := hcrit
    have hl14 : L ^ 14 * L ^ (-(2 * A + 35)) = L ^ (-(2 * A + 21)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
      push_cast
      congr 1
      ring
    have hU0 : 0 ≤ U i j := by dsimp [U]; positivity
    calc
      _ ≤ U i j * (C * ((q : ℝ) * κ j) ^ e * Real.log ((q : ℝ) * κ j) ^ 14) :=
        mul_le_mul_of_nonneg_left hcap hU0
      _ ≤ U i j * (C * ((Y / Q) ^ e * ((2 : ℝ) ^ j) ^ e) * (2 * L) ^ 14) := by
        gcongr
      _ = 4 * Real.exp 2 * C * (2 * L) ^ 14 *
          (Y ^ (2 * σ i - 1) * (Y / Q) ^ e) * (((2 : ℝ) ^ j) ^ e / 2 ^ (2 * j)) := by
        dsimp [U]; ring
      _ ≤ 4 * Real.exp 2 * C * (2 * L) ^ 14 *
          (4 * Y * L ^ (-(2 * A + 35))) * (3 / 4 : ℝ) ^ j := by gcongr
      _ = _ := by rw [mul_pow]; dsimp [B]; rw [← hl14]; ring
  have hGeom : (∑ j ∈ H, (3 / 4 : ℝ) ^ j) ≤ 4 := by
    dsimp [H]
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hn : 0 ≤ (3 / 4 : ℝ) ^ (J + 1) := by positivity
    apply (div_le_iff_of_neg (by norm_num : (3 / 4 : ℝ) - 1 < 0)).mpr
    linarith
  have hIcard : (I.card : ℝ) ≤ 3 * L := by
    have hc := card_filter_le (range (⌈L⌉₊ + 1)) (fun i => σ i ≤ 1 - rectWidth ε A N)
    rw [card_range] at hc
    have hh : (I.card : ℝ) ≤ (⌈L⌉₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith [Nat.ceil_lt_add_one hLp.le]
  have hsBound :
      (∑ χ ∈ G, ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y, F χ ρ *
        (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2))) ≤
      B * Y * L ^ (-(2 * A + 21)) * (4 * (3 * L)) := by
    rw [hsum2] at hsum1
    refine hsum1.trans ?_
    calc
      _ ≤ ∑ i ∈ I, ∑ j ∈ H, B * Y * L ^ (-(2 * A + 21)) * (3 / 4 : ℝ) ^ j :=
        sum_le_sum fun i hi => sum_le_sum fun j _ => hcolumn i hi j
      _ = B * Y * L ^ (-(2 * A + 21)) * ((∑ j ∈ H, (3 / 4 : ℝ) ^ j) * I.card) := by
        simp only [← mul_sum, sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by gcongr
  have hratio : (q : ℝ) / q.totient ≤ 4 * L :=
    (LeanLab.Perelli1996.TotientRatio320.ratio_le_log q (NeZero.pos q)).trans
      (by linarith [Real.log_le_log hq0 (hqY.trans hYN)])
  have hLp2 : L ^ 2 * L ^ (-(2 * A + 21)) = L ^ (-(2 * A + 19)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
    push_cast
    congr 1
    ring
  calc
    _ ≤ (4 * L) * (B * Y * L ^ (-(2 * A + 21)) * (4 * (3 * L))) :=
      mul_le_mul hratio hsBound (by
        exact sum_nonneg fun χ _ => finsum_nonneg fun ρ => finsum_nonneg fun _ => by
          dsimp [F]; positivity) (by positivity)
    _ = 48 * B * Y * L ^ (-(2 * A + 19)) := by rw [← hLp2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by dsimp [B]; positivity)

end LeanLab.Halupczok2012.Task804MinorWeightDensity

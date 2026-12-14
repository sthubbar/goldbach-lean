module

public import LeanLab.Halupczok2012.Split398aMinor

/-!
Perelli and Pintz 1993 page 44 display 3.
The von Mangoldt mass bound from the lab Selberg sieve and Chebyshev estimates.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804Minor

open Finset
open LeanLab.Halupczok2012.Split398aMajor
open LeanLab.Halupczok2012.Split398aMajorLeaves
open LeanLab.PNTSieve.BrunTitchmarsh
open scoped Classical ArithmeticFunction.vonMangoldt

/-- PP1993 page 44 under display 3. For large lengths, the lab Selberg sieve gives
at most a constant times length divided by log length primes in any positive
interval. -/
theorem short_window_prime_count : ∃ Y0 : ℝ, ∀ X Y : ℝ, 0 < X → Y0 ≤ Y →
    (primesBetween X (X + Y) : ℝ) ≤ 52 * Y / Real.log Y := by
  obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp
    (log_rpow_le_eventually 4 (show (0 : ℝ) < 1 / 2 by norm_num) zero_lt_one)
  refine ⟨max Y0 (Real.exp 1), ?_⟩
  intro X Y hX hY
  have hYe : Real.exp 1 ≤ Y := (le_max_right _ _).trans hY
  have hY1 : 1 < Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hYp : 0 < Y := by linarith
  have hL : 1 ≤ Real.log Y := (Real.le_log_iff_exp_le hYp).mpr hYe
  have hLp : 0 < Real.log Y := by linarith
  have hz : 1 < Real.sqrt Y := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hY1)
  have hs : Real.log Y ^ 4 ≤ Real.sqrt Y := by
    have hh := hY0 Y ((le_max_left _ _).trans hY)
    simpa [Real.rpow_ofNat, Real.sqrt_eq_rpow] using hh
  have hlog : Real.log (Real.sqrt Y) = Real.log Y / 2 := Real.log_sqrt hYp.le
  have hE0 : 0 ≤ 1 + Real.log Y / 2 := by positivity
  have hE1 : (1 + Real.log Y / 2) ^ 3 ≤ (2 * Real.log Y) ^ 3 := by
    exact pow_le_pow_left₀ hE0 (by linarith) _
  have hE2 : Real.sqrt Y * Real.log Y ^ 3 ≤ Y / Real.log Y := by
    rw [le_div_iff₀ hLp]
    calc
      _ = Real.sqrt Y * Real.log Y ^ 4 := by ring
      _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hYp.le
  have h := primesBetween_le X Y (Real.sqrt Y) hX hYp hz
  rw [hlog] at h
  refine h.trans ?_
  have hbound := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 6 * Real.sqrt Y by positivity)
  calc
    _ ≤ 2 * Y / (Real.log Y / 2) + 6 * Real.sqrt Y * (2 * Real.log Y) ^ 3 :=
      add_le_add (le_refl _) hbound
    _ = 4 * Y / Real.log Y + 48 * (Real.sqrt Y * Real.log Y ^ 3) := by ring
    _ ≤ 4 * Y / Real.log Y + 48 * (Y / Real.log Y) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hE2 (by norm_num))
    _ = _ := by ring

/-- PP1993 page 44 display 3. The two polynomial windows have von Mangoldt mass
bounded by the same absolute constant times their length. This is the exact
statement of the open leaf B1 BT. -/
theorem minor_window_mangoldt_mass : type_of% @Split398aMinor.leaf_B1_bt := by
  obtain ⟨Y0, hBT⟩ := short_window_prime_count
  obtain ⟨Cp, hCp⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 7 / 12 by norm_num)).eventually_ge_atTop (max Y0 3))
  let c := 104 + |Cp| + (Real.log 4 + 4)
  refine ⟨c, by dsimp [c]; positivity, fun ε hε => ⟨max N0 3, ?_⟩⟩
  intro N Y hN hY hYN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hNp : 0 < N := by linarith
  have hNY : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hY
  have hsmall := (hN0 N ((le_max_left _ _).trans hN)).trans hNY
  have hY3 : 3 ≤ Y := (le_max_right _ _).trans hsmall
  have hYp : 0 < Y := by linarith
  have hc : Real.log 4 + 4 ≤ c := by dsimp [c]; linarith [abs_nonneg Cp]
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hcY : (Real.log 4 + 4) * Y ≤ c * Y := mul_le_mul_of_nonneg_right hc hYp.le
  have hwhole : (∑ j ∈ kRange 0 Y, Λ j) ≤ c * Y := by
    rw [kRange_eq_floor_Ioc (by norm_num) hYp.le, Nat.floor_zero, zero_add, ← Chebyshev.psi]
    exact (Chebyshev.psi_le_const_mul_self hYp.le).trans hcY
  refine ⟨?_, hwhole⟩
  rcases eq_or_lt_of_le hYN with rfl | hYlt
  · rwa [sub_self]
  let W := kRange (N - Y) Y
  have hW : W = Ioc ⌊N - Y⌋₊ ⌊N⌋₊ := by
    dsimp [W]
    rw [kRange_eq_floor_Ioc (sub_nonneg.mpr hYN) hYp.le, sub_add_cancel]
  have hsub : W ⊆ Ioc 0 ⌊N⌋₊ := by
    rw [hW]
    exact Ioc_subset_Ioc_left (Nat.zero_le _)
  have hcount : ((W.filter Nat.Prime).card : ℝ) ≤ 52 * Y / Real.log Y := by
    have hcard : (W.filter Nat.Prime).card ≤ primesBetween (N - Y) N := by
      unfold primesBetween
      apply card_le_card
      intro n hn
      obtain ⟨hwn, hp⟩ := mem_filter.mp hn
      have hleft := (mem_filter.mp (show n ∈ kRange (N - Y) Y from hwn)).2.1
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.ceil_le.mpr hleft.le, (mem_Ioc.mp (hW ▸ hwn)).2⟩, hp⟩
    have hh := hBT (N - Y) Y (by linarith) ((le_max_left _ _).trans hsmall)
    rw [sub_add_cancel] at hh
    exact (Nat.cast_le.mpr hcard).trans hh
  have hlog : Real.log N ≤ 2 * Real.log Y := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hNp (7 / 12 : ℝ)) hNY
    rw [Real.log_rpow hNp] at hh
    linarith [Real.log_nonneg (show 1 ≤ N by linarith)]
  have hprime : ∑ n ∈ W.filter Nat.Prime, Λ n ≤ 104 * Y := by
    calc
      _ ≤ ∑ _n ∈ W.filter Nat.Prime, Real.log N := by
        apply sum_le_sum
        intro n hn
        have hp := (mem_filter.mp hn).2
        have hnN : (n : ℝ) ≤ N :=
          Nat.floor_le hNp.le |>.trans' (Nat.cast_le.mpr (mem_Ioc.mp (hW ▸ (mem_filter.mp hn).1)).2)
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) hnN
      _ = ((W.filter Nat.Prime).card : ℝ) * Real.log N := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (52 * Y / Real.log Y) * (2 * Real.log Y) :=
        mul_le_mul hcount hlog (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by field_simp; norm_num
  have hnonprime : ∑ n ∈ W.filter (fun n => ¬ n.Prime), Λ n ≤ |Cp| * Y := by
    have ht : Real.sqrt N ≤ Y := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ N by linarith) (by norm_num)).trans hNY
    calc
      _ ≤ ∑ n ∈ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime), Λ n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Chebyshev.psi N - Chebyshev.theta N :=
        (Chebyshev.psi_sub_theta_eq_sum_not_prime N).symm
      _ ≤ Cp * Real.sqrt N := hCp N
      _ ≤ |Cp| * Y := mul_le_mul (le_abs_self Cp) ht (Real.sqrt_nonneg _) (abs_nonneg _)
  change ∑ n ∈ W, Λ n ≤ c * Y
  rw [← sum_filter_add_sum_filter_not W Nat.Prime]
  exact (add_le_add hprime hnonprime).trans (by
    dsimp [c]
    nlinarith [mul_nonneg (show 0 ≤ Real.log 4 + 4 by positivity) hYp.le])

end LeanLab.Halupczok2012.Task804Minor

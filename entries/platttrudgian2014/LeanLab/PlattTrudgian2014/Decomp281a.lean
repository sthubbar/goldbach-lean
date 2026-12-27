module

public import Mathlib
public import LeanLab.PlattTrudgian2014.Decomp380a

/-!
AI wrote this Lean code. Binary Goldbach is open.
P0026 pages 175 to 179, norm comparison and continuous cosine recurrence.
The degree 16 Taylor majorant is the certified variant from task125.
-/

@[expose] public section


namespace LeanLab.PlattTrudgian2014

open MeasureTheory Filter
open scoped Topology

/-- P0026 page 177, continuous moments with the angle rescaled to the unit interval. -/
noncomputable def halfProductMoment281 (L : ℕ) (i : Fin 16) : ℝ :=
  ∫ x : ℝ in 0..1, Real.cos (2 * Real.pi * (i : ℝ) * x) *
    ∏ j ∈ Finset.range L, halfCosPoly125 (2 * Real.pi * (2 : ℝ) ^ j * x)

/-- LEAF. P0026 page 179, continuous initial values below Lemma 6.
At length zero the zeroth moment is one and the other moments vanish. -/
theorem half_product_initial281 (i : Fin 16) :
    halfProductMoment281 0 i = if i = 0 then 1 else 0 := by
  unfold halfProductMoment281
  simp only [Finset.range_zero, Finset.prod_empty, mul_one]
  by_cases hi : i = 0
  · simp [hi]
  · have hn : (i : ℝ) ≠ 0 := by
      exact_mod_cast (show (i : ℕ) ≠ 0 from fun h => hi (Fin.ext h))
    rw [intervalIntegral.integral_comp_mul_left Real.cos
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn)]
    have hs : Real.sin (2 * Real.pi * (i : ℝ)) = 0 := by
      convert Real.sin_nat_mul_pi (2 * (i : ℕ)) using 1 <;> push_cast <;> ring
    simp [integral_cos, hs, hi]

/-- LEAF. P0026 pages 178 to 179, Lemmas 5 and 6.
The continuous cosine moments satisfy the certified finite matrix recurrence.
This is a finite integral identity and has no norm moment conclusion. -/
theorem half_product_recurrence281 (L : ℕ) (i : Fin 16) :
    halfProductMoment281 (L + 1) i =
      ∑ j : Fin 16, (halfTransfer125 i j : ℝ) * halfProductMoment281 L j := by
  let hmode : Fin 16 → Fin 17 → Fin 16 → ℚ := fun i k j =>
    ((if (k : ℤ) = 2 * (j : ℤ) - i then 1 else 0) +
      (if (k : ℤ) = 2 * (j : ℤ) + i then 1 else 0) +
      (if j = 0 then 0 else if (k : ℤ) = (i : ℤ) - 2 * j then 1 else 0)) / 2
  have hmode_routing : ∀ i : Fin 16, ∀ k : Fin 17, ∀ j : Fin 16,
      hmode i k j = if Even ((i : ℕ) + (k : ℕ)) then
        ((if (j : ℕ) = ((i : ℕ) + (k : ℕ)) / 2 then 1 else 0) +
          (if (j : ℕ) = Int.natAbs ((i : ℤ) - k) / 2 then 1 else 0)) / 2 else 0 := by
    decide +kernel
  have htransfer_mode : ∀ i j : Fin 16,
      halfTransfer125 i j = ∑ k : Fin 17, halfCoeff125 k * hmode i k j := by
    decide +kernel
  have hfreq : ∀ i : Fin 16, ∀ k : Fin 17,
      Even ((i : ℕ) + (k : ℕ)) →
        ((i : ℕ) + (k : ℕ)) / 2 < 16 ∧ Int.natAbs ((i : ℤ) - k) / 2 < 16 ∧
          2 * (((i : ℕ) + (k : ℕ)) / 2) = (i : ℕ) + (k : ℕ) ∧
            ((i : ℤ) - k = 2 * (Int.natAbs ((i : ℤ) - k) / 2 : ℕ) ∨
              (i : ℤ) - k = -(2 * (Int.natAbs ((i : ℤ) - k) / 2 : ℕ) : ℤ)) := by
    decide +kernel
  have hcos_product : ∀ (n j : ℕ) (x : ℝ),
      (Real.cos (n * x) * Real.cos (j * x) +
        Real.cos (n * (x + Real.pi)) * Real.cos (j * (x + Real.pi))) / 2 =
        (1 + (-1 : ℝ) ^ (n + j)) / 4 *
          (Real.cos ((n + j : ℕ) * x) + Real.cos (((n : ℝ) - j) * x)) := by
    intro n j x
    have hn : Real.cos (n * (x + Real.pi)) = (-1 : ℝ) ^ n * Real.cos (n * x) := by
      rw [mul_add, Real.cos_add_nat_mul_pi]
    have hj : Real.cos (j * (x + Real.pi)) = (-1 : ℝ) ^ j * Real.cos (j * x) := by
      rw [mul_add, Real.cos_add_nat_mul_pi]
    have hp : Real.cos (n * x) * Real.cos (j * x) =
        (Real.cos ((n + j : ℕ) * x) + Real.cos (((n : ℝ) - j) * x)) / 2 := by
      rw [show ((n + j : ℕ) : ℝ) * x = n * x + j * x by push_cast; ring,
        show ((n : ℝ) - j) * x = n * x - j * x by ring]
      rw [Real.cos_add, Real.cos_sub]
      ring
    calc
      _ = (1 + (-1 : ℝ) ^ (n + j)) * (Real.cos (n * x) * Real.cos (j * x)) / 2 := by
        rw [hn, hj, pow_add]
        ring
      _ = _ := by rw [hp]; ring
  have hroute : ∀ (q : ℕ) (hq : q < 16) (x : ℝ),
      (∑ j : Fin 16, (if (j : ℕ) = q then (1 : ℝ) else 0) * Real.cos (2 * (j : ℝ) * x)) =
        Real.cos (2 * (q : ℝ) * x) := by
    intro q hq x
    rw [Finset.sum_eq_single (⟨q, hq⟩ : Fin 16)]
    · simp
    · intro j _ hj
      have hne : (j : ℕ) ≠ q := fun h => hj (Fin.ext h)
      simp [hne]
    · simp
  have hmode_cos : ∀ (i : Fin 16) (k : Fin 17) (x : ℝ),
      (Real.cos ((i : ℝ) * x) * Real.cos ((k : ℝ) * x) +
        Real.cos ((i : ℝ) * (x + Real.pi)) * Real.cos ((k : ℝ) * (x + Real.pi))) / 2 =
          ∑ j : Fin 16, (hmode i k j : ℝ) * Real.cos (2 * (j : ℝ) * x) := by
    intro i k x
    rw [hcos_product, neg_one_pow_eq_ite]
    by_cases hp : Even ((i : ℕ) + (k : ℕ))
    · rw [if_pos hp]
      obtain ⟨hq, hr, hplus, hsign⟩ := hfreq i k hp
      let q := ((i : ℕ) + (k : ℕ)) / 2
      let r := Int.natAbs ((i : ℤ) - k) / 2
      have hm (j : Fin 16) : (hmode i k j : ℝ) =
          ((if (j : ℕ) = q then 1 else 0) + (if (j : ℕ) = r then 1 else 0)) / 2 := by
        rw [hmode_routing i k j, if_pos hp]
        dsimp [q, r]
        split_ifs <;> norm_num
      have hs : (∑ j : Fin 16, (hmode i k j : ℝ) * Real.cos (2 * (j : ℝ) * x)) =
          (Real.cos (2 * (q : ℝ) * x) + Real.cos (2 * (r : ℝ) * x)) / 2 := by
        simp_rw [hm]
        calc
          _ = ((∑ j : Fin 16, (if (j : ℕ) = q then (1 : ℝ) else 0) * Real.cos (2 * (j : ℝ) * x)) +
              (∑ j : Fin 16, (if (j : ℕ) = r then (1 : ℝ) else 0) * Real.cos (2 * (j : ℝ) * x))) / 2 := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = _ := by rw [hroute q hq x, hroute r hr x]
      have hcplus : Real.cos (2 * (q : ℝ) * x) = Real.cos (((i : ℕ) + (k : ℕ) : ℕ) * x) := by
        have he : 2 * (q : ℝ) = ((i : ℕ) + (k : ℕ) : ℕ) := by exact_mod_cast hplus
        rw [he]
      have hcminus : Real.cos (2 * (r : ℝ) * x) = Real.cos (((i : ℝ) - k) * x) := by
        rcases hsign with h | h
        · have he : (i : ℝ) - k = 2 * (r : ℝ) := by
            have hR := congrArg (fun z : ℤ => (z : ℝ)) h
            simpa only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
              Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, r] using hR
          rw [he]
        · have he : (i : ℝ) - k = -(2 * (r : ℝ)) := by
            have hR := congrArg (fun z : ℤ => (z : ℝ)) h
            simpa only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
              Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, r] using hR
          rw [he, neg_mul, Real.cos_neg]
      rw [hs, hcplus, hcminus]
      ring
    · simp [hmode_routing, hp]
  have hcos_transfer : ∀ (i : Fin 16) (y : ℝ),
      (Real.cos ((i : ℝ) * y) * halfCosPoly125 y +
        Real.cos ((i : ℝ) * (y + Real.pi)) * halfCosPoly125 (y + Real.pi)) / 2 =
          ∑ j : Fin 16, (halfTransfer125 i j : ℝ) * Real.cos (2 * (j : ℝ) * y) := by
    intro i y
    have he :
        (Real.cos ((i : ℝ) * y) * halfCosPoly125 y +
          Real.cos ((i : ℝ) * (y + Real.pi)) * halfCosPoly125 (y + Real.pi)) / 2 =
        ∑ k : Fin 17, (halfCoeff125 k : ℝ) *
          ((Real.cos ((i : ℝ) * y) * Real.cos ((k : ℝ) * y) +
            Real.cos ((i : ℝ) * (y + Real.pi)) * Real.cos ((k : ℝ) * (y + Real.pi))) / 2) := by
      simp only [halfCosPoly125, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [he]
    simp_rw [hmode_cos, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [htransfer_mode]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hperiod : ∀ (x : ℝ) (r : ℕ),
      halfCosPoly125 (x + r * (2 * Real.pi)) = halfCosPoly125 x := by
    intro x r
    unfold halfCosPoly125
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    convert Real.cos_add_nat_mul_two_pi ((j : ℝ) * x) ((j : ℕ) * r) using 1 <;>
      push_cast <;> ring
  have hbranch : ∀ (L r : ℕ) (x : ℝ),
      (∏ j ∈ Finset.range (L + 1), halfCosPoly125 (2 * Real.pi * (2 : ℝ) ^ j * ((x + r) / 2))) =
        halfCosPoly125 (2 * Real.pi * ((x + r) / 2)) *
          ∏ j ∈ Finset.range L, halfCosPoly125 (2 * Real.pi * (2 : ℝ) ^ j * x) := by
    intro L r x
    rw [Finset.prod_range_succ']
    simp only [pow_zero, mul_one]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [show 2 * Real.pi * (2 : ℝ) ^ (j + 1) * ((x + r) / 2) =
        2 * Real.pi * (2 : ℝ) ^ j * x + ((2 ^ j * r : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; rw [pow_succ]; ring]
    exact hperiod _ _
  have integral_branches_local : ∀ {f : ℝ → ℝ}, Continuous f → ∀ n : ℕ, 0 < n →
      (∫ x in (0 : ℝ)..1, f x) =
        1 / (n : ℝ) * ∫ β in (0 : ℝ)..1, ∑ r ∈ Finset.range n, f ((β + r) / n) := by
    intro f hf n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
      (a := fun r : ℕ => (r : ℝ) / n) (n := n)
      (fun k hk => hf.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_div, div_self hn0] at hsum
    have hbranch' (r : ℕ) : (∫ β in (0 : ℝ)..1, f ((β + r) / n)) =
        (n : ℝ) * ∫ x in (r : ℝ) / n..((r : ℝ) + 1) / n, f x := by
      simp_rw [add_div]
      rw [intervalIntegral.integral_comp_div_add f hn0]
      simp only [zero_div, zero_add, smul_eq_mul]
      congr 1
      congr 1 <;> ring
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [hbranch']
      rw [← Finset.mul_sum]
      rw [show (∑ r ∈ Finset.range n, ∫ x in (r : ℝ) / n..((r : ℝ) + 1) / n, f x) =
        ∫ x in (0 : ℝ)..1, f x by simpa only [Nat.cast_add, Nat.cast_one] using hsum]
      field_simp
    · intro r hr
      exact (hf.comp (by fun_prop)).intervalIntegrable _ _
  have hhalving : ∀ (L : ℕ) (i : Fin 16),
      halfProductMoment281 (L + 1) i =
        ∫ x : ℝ in 0..1,
          ((Real.cos (2 * Real.pi * (i : ℝ) * (x / 2)) * halfCosPoly125 (2 * Real.pi * (x / 2)) +
            Real.cos (2 * Real.pi * (i : ℝ) * ((x + 1) / 2)) *
              halfCosPoly125 (2 * Real.pi * ((x + 1) / 2))) / 2) *
            ∏ j ∈ Finset.range L, halfCosPoly125 (2 * Real.pi * (2 : ℝ) ^ j * x) := by
    intro L i
    unfold halfProductMoment281
    have hf : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (i : ℝ) * x) *
        ∏ j ∈ Finset.range (L + 1), halfCosPoly125 (2 * Real.pi * (2 : ℝ) ^ j * x)) := by
      unfold halfCosPoly125
      fun_prop
    rw [integral_branches_local hf 2 (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    have h0 := hbranch L 0 x
    have h1 := hbranch L 1 x
    simp only [Nat.cast_zero, Nat.cast_one, add_zero] at h0 h1
    rw [h0, h1]
    ring
  rw [hhalving]
  have hpoint (x : ℝ) :
      (Real.cos (2 * Real.pi * (i : ℝ) * (x / 2)) * halfCosPoly125 (2 * Real.pi * (x / 2)) +
        Real.cos (2 * Real.pi * (i : ℝ) * ((x + 1) / 2)) *
          halfCosPoly125 (2 * Real.pi * ((x + 1) / 2))) / 2 =
        ∑ j : Fin 16, (halfTransfer125 i j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) * x) := by
    convert hcos_transfer i (Real.pi * x) using 1 <;> congr 1 <;> try ring
    funext j
    congr 1
    congr 1
    ring
  simp_rw [hpoint, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    unfold halfProductMoment281
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  · intro j _
    have hcont : Continuous (fun x : ℝ =>
        ((halfTransfer125 i j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) * x)) *
          ∏ k ∈ Finset.range L, halfCosPoly125 (2 * Real.pi * (2 : ℝ) ^ k * x)) := by
      unfold halfCosPoly125
      fun_prop
    exact hcont.intervalIntegrable _ _

/-- LEAF. P0026 page 177, display 5.2, followed by Lemma 7 on page 179.
Multiplying the positive pointwise majorants bounds the real exponential moment. -/
theorem half_real_moment_majorized281
    (hmajor : ∀ x : ℝ, Real.exp ((halfParameter125 : ℝ) * Real.cos x) ≤ halfCosPoly125 x)
    (L : ℕ) :
    (∫ x : ℝ in 0..1, Real.exp ((halfParameter125 : ℝ) * (G L x).re)) ≤
      halfProductMoment281 L 0 := by
  have he (x : ℝ) :
      Real.exp ((halfParameter125 : ℝ) * (G L x).re) =
        ∏ j ∈ Finset.range L,
          Real.exp ((halfParameter125 : ℝ) * Real.cos (2 * Real.pi * (2 : ℝ) ^ j * x)) := by
    rw [G_eq_sum_phase, Complex.re_sum, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re]
    congr 3
    ring
  have hf : Continuous (fun x : ℝ => Real.exp ((halfParameter125 : ℝ) * (G L x).re)) := by
    fun_prop
  have hg : Continuous (fun x : ℝ =>
      ∏ j ∈ Finset.range L, halfCosPoly125 (2 * Real.pi * (2 : ℝ) ^ j * x)) := by
    unfold halfCosPoly125
    fun_prop
  unfold halfProductMoment281
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, one_mul]
  apply intervalIntegral.integral_mono (by norm_num)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  intro x
  dsimp only
  rw [he]
  exact Finset.prod_le_prod₀ (fun j _ => Real.exp_nonneg _)
    (fun j _ => hmajor (2 * Real.pi * (2 : ℝ) ^ j * x))

/-- LEAF. P0026 pages 175 to 177, display 4.13 and the proof of Lemma 4.
For the nonnegative coefficients of t times G, the norm moment costs only a square root.
The comparison contains no transfer matrix or pressure assertion. -/
theorem norm_real_moment_comparison281 (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ,
      (∫ x : ℝ in 0..1, Real.exp (t * ‖G L x‖)) ≤
        C * (1 + Real.sqrt (t * L)) *
          (∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)) := by
  exact _root_.LeanLab.PlattTrudgian2014.norm_real_moment_comparison_decomposed380 t ht

/-- LEAF. P0026 page 173 display 4.3, absorption of the prefactor in display 4.13.
Every positive exponential rate absorbs the square root prefactor uniformly in length. -/
theorem sqrt_prefactor_absorbed281 (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℕ,
      1 + Real.sqrt (t * L) ≤ B * Real.exp (δ * L) := by
  refine ⟨2 + t / δ, by positivity, fun L => ?_⟩
  have hx : 0 ≤ t * (L : ℝ) := mul_nonneg ht (Nat.cast_nonneg L)
  have hs : Real.sqrt (t * L) ≤ 1 + t * L := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (t * (L : ℝ))]
  have he : 1 ≤ Real.exp (δ * L) := Real.one_le_exp_iff.mpr (by positivity)
  have hd : δ * (L : ℝ) ≤ Real.exp (δ * L) := by
    linarith [Real.add_one_le_exp (δ * L)]
  have hm := mul_le_mul_of_nonneg_left hd (div_nonneg ht hδ.le)
  have hc : t / δ * (δ * (L : ℝ)) = t * L := by field_simp [hδ.ne']
  rw [hc] at hm
  nlinarith

/-- P0026 Theorem 2 and Lemmas 4 to 7, the exact sealed half norm moment target.
CONDITIONAL ON the open leaves above. The finite certificates and iteration are reused. -/
theorem half_norm_moment_transfer_decomposed281
    (hmajor : ∀ x : ℝ, Real.exp ((halfParameter125 : ℝ) * Real.cos x) ≤ halfCosPoly125 x)
    (hcoeff : ∀ j : Fin 17, 0 ≤ halfCoeff125 j)
    (hvec : ∀ j : Fin 16, 0 < halfVector125 j)
    (hcert : ∀ i : Fin 16, (∑ j : Fin 16, halfTransfer125 i j * halfVector125 j) ≤
      halfRadius125 * halfVector125 i) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℕ,
      (∫ x : ℝ in 0..1, Real.exp ((halfParameter125 : ℝ) * ‖G L x‖)) ≤
        A * Real.exp ((Real.log (halfRadius125 : ℝ) + 0.0000000000001) * L) := by
  have ht : (0 : ℝ) ≤ halfParameter125 := by exact_mod_cast half_parameter_box125.1.le
  have hr : (0 : ℝ) < halfRadius125 := by exact_mod_cast (lt_trans (by norm_num) half_radius_box125.1)
  have hU : ∀ i j : Fin 16, (0 : ℝ) ≤ halfTransfer125 i j := by
    intro i j
    have hb (k : ℤ) : 0 ≤ halfCoeffInt125 k := by
      unfold halfCoeffInt125
      split_ifs
      · exact hcoeff _
      · exact le_rfl
    have hb1 := hb (2 * (j : ℤ) - i)
    have hb2 := hb (2 * (j : ℤ) + i)
    have hb3 := hb ((i : ℤ) - 2 * j)
    have hu : 0 ≤ halfTransfer125 i j := by
      unfold halfTransfer125
      split_ifs <;> positivity
    exact_mod_cast hu
  have hw0 : (halfVector125 0 : ℝ) = 1 := by norm_num [halfVector125]
  have hbase : ∀ i : Fin 16, halfProductMoment281 0 i ≤ (halfVector125 i : ℝ) := by
    intro i
    rw [half_product_initial281]
    split_ifs with hi
    · simpa [hi, hw0]
    · exact_mod_cast (hvec i).le
  have hiter (L : ℕ) : halfProductMoment281 L 0 ≤ (halfRadius125 : ℝ) ^ L := by
    have hc (i : Fin 16) :
        (∑ j : Fin 16, (halfTransfer125 i j : ℝ) * (halfVector125 j : ℝ)) ≤
          (halfRadius125 : ℝ) * (halfVector125 i : ℝ) := by exact_mod_cast hcert i
    simpa [hw0] using transfer_iterate125
      (fun i j => (halfTransfer125 i j : ℝ)) (fun i => (halfVector125 i : ℝ))
      (halfRadius125 : ℝ) 1 halfProductMoment281 hU hr.le (by norm_num)
      (by simpa using hbase) half_product_recurrence281 hc L 0
  obtain ⟨C, hC, hcomp⟩ := norm_real_moment_comparison281 (halfParameter125 : ℝ) ht
  obtain ⟨B, hB, habs⟩ := sqrt_prefactor_absorbed281 (halfParameter125 : ℝ)
    0.0000000000001 ht (by norm_num)
  refine ⟨C * B, mul_nonneg hC hB, fun L => ?_⟩
  have hm := (half_real_moment_majorized281 hmajor L).trans (hiter L)
  calc
    _ ≤ C * (1 + Real.sqrt ((halfParameter125 : ℝ) * L)) * (halfRadius125 : ℝ) ^ L :=
      (hcomp L).trans (mul_le_mul_of_nonneg_left hm (by positivity))
    _ ≤ C * (B * Real.exp (0.0000000000001 * L)) * (halfRadius125 : ℝ) ^ L := by
      gcongr
      exact habs L
    _ = C * B * (Real.exp (0.0000000000001 * L) *
        Real.exp (Real.log (halfRadius125 : ℝ) * L)) := by
      have hp : (halfRadius125 : ℝ) ^ L =
          Real.exp (Real.log (halfRadius125 : ℝ) * L) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log hr]
      rw [hp]
      ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

set_option format.width 240


end LeanLab.PlattTrudgian2014

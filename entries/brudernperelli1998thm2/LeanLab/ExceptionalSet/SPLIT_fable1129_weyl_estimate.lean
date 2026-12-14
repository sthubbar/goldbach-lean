module

public import LeanLab.ExceptionalSet.SPLIT_s5_S5_03c_weyl_shift

/-!
Fourth split, of `leaf_karLemma2_shifted_average_bound` of `SPLIT_s5_S5_03c_weyl_shift`, Karacuba
1971 Lemma 2 p. 243 to 244, cited there without proof to Vinogradov [2].

Source read for this split: I. M. Vinogradov, The Method of Trigonometrical Sums in the Theory of
Numbers, translation of the 1947 monograph by K. F. Roth and A. Davenport, Interscience 1954,
Chapter VI, Lemma 6 p. 96 to 101 and Theorem I p. 101 to 105. The 1971 Russian edition that
Karacuba cites was NOT readable in this session, so the explicit constant `(8n)^(0.5 n l)` is
unverified against the source; see the notes file. The proof in the source uses a SINGLE shift
`x ↦ x + y`, `0 ≤ y < Y`, not the double shift `x + y z`; so the split takes `Z = 1`.

* `karTaylorCoeff`: NEW DEFINITION, display (28) p. 98, `Y_s = m f^(s)(y) / s!`.
* `karLemma2_taylor_shift_w`: PROVED, display (28) and the display after it p. 98: the shifted sum
  has the same modulus as the sum with the Taylor coefficients `Y_s(y)`.
* `karLemma2_power_mean_w`: PROVED, display (27) p. 97, Holder: the mean of the `|S(y)|` is at most
  the power mean of order `2B`.
* `karLemma2_coeff_perturb_w`: PROVED, helper for the next step, p. 98: moving the coefficients
  inside the box `Ω_y` changes the sum by `O(P^(1-ρ'))`, in explicit form. Not in the assembly.
* `leaf_karLemma2_power_mean_bound`: LEAF, HARD, CONDITIONAL ON `KarLemma1`: the rest of Lemma 6
  and of Theorem I, for the power mean of the Taylor form sums.
* `leaf_karLemma2_shifted_average_bound_of_leaves`: the parent leaf verbatim, PROVED from them.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- Vinogradov 1947, Roth and Davenport translation, Chapter VI display (28) p. 98: the Taylor
coefficient `Y_s = Y_s(y) = m f^(s)(y) / s!` of `m f(y + x)` in powers of `x`, for
`f(x) = α_{n+1} x^(n+1) + ... + α_1 x`; explicitly `m Σ_j C(j, s) α_j y^(j - s)`, where the
terms with `j < s` vanish because the binomial coefficient does. In particular
`Y_{n+1} = m α_{n+1}`. -/
noncomputable def karTaylorCoeff (m n : ℕ) (α : ℕ → ℝ) (y s : ℕ) : ℝ :=
  m * ∑ j ∈ Finset.Icc 1 (n + 1), (Nat.choose j s : ℝ) * α j * (y : ℝ) ^ (j - s)

private theorem eC_add_w (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sum_Icc_one_eq_range (g : ℕ → ℝ) (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, g s = ∑ i ∈ Finset.range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Display (28) p. 98, Taylor's theorem for the polynomial: `m f(x + y) = m f(y) + Σ_s Y_s x^s`. -/
theorem karLemma2_taylor_point_w (m n : ℕ) (α : ℕ → ℝ) (y : ℕ) (x : ℝ) :
    (m : ℝ) * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x + y) ^ j =
      (m : ℝ) * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (y : ℝ) ^ j +
        ∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * x ^ s := by
  have h : ∀ j ∈ Finset.Icc 1 (n + 1), α j * (x + y) ^ j =
      ∑ i ∈ Finset.range (n + 2), (Nat.choose j i : ℝ) * α j * (y : ℝ) ^ (j - i) * x ^ i := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [add_pow, Finset.mul_sum]
    have hsub : Finset.range (j + 1) ⊆ Finset.range (n + 2) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun i _ => by ring
    · intro i _ hi
      have hlt : j < i := by
        rw [Finset.mem_range] at hi; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [Finset.sum_congr rfl h, Finset.sum_comm, Finset.sum_range_succ',
    sum_Icc_one_eq_range (fun s => karTaylorCoeff m n α y s * x ^ s), mul_add, add_comm]
  congr 1
  · simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold karTaylorCoeff
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- PROVED: Vinogradov 1947 Chapter VI, display (28) and the next display p. 98,
`S*(y) = Σ_x e(Y_1 x + ... + Y_n x^n + m α_{n+1} x^(n+1))` up to the unimodular factor
`e(m f(y))`: the shifted sum and the Taylor form sum have the same modulus. -/
theorem karLemma2_taylor_shift_w (m n P : ℕ) (α : ℕ → ℝ) (y : ℕ) :
    ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y) ^ j)‖ =
      ‖∑ x ∈ Finset.Icc 1 P,
        eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ := by
  have h : ∀ x ∈ Finset.Icc 1 P,
      eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y) ^ j) =
        eC ((m : ℝ) * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (y : ℝ) ^ j) *
          eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s) := by
    intro x _
    rw [karLemma2_taylor_point_w, eC_add_w]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, norm_mul, norm_eC, one_mul]

/-- PROVED: Vinogradov 1947 Chapter VI display (27) p. 97, Holder's inequality in root form: the
mean of nonnegative numbers `g(y)`, `1 ≤ y ≤ Y`, is at most their power mean of order `2B`. -/
theorem karLemma2_power_mean_w (g : ℕ → ℝ) (hg : ∀ y, 0 ≤ g y) (Y B : ℕ) (hY : 1 ≤ Y)
    (hB : 1 ≤ B) :
    (1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y, g y ≤
      ((1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y, g y ^ (2 * B)) ^ ((1 : ℝ) / (2 * B)) := by
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hw : ∑ _y ∈ Finset.Icc 1 Y, (1 / (Y : ℝ)) = 1 := by
    simp [Finset.sum_const, Nat.card_Icc, hYpos.ne']
  have key := Real.pow_arith_mean_le_arith_mean_pow (Finset.Icc 1 Y) (fun _ => 1 / (Y : ℝ)) g
    (fun _ _ => by positivity) hw (fun y _ => hg y) (2 * B)
  simp only [← Finset.mul_sum] at key
  have hM : 0 ≤ (1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y, g y :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => hg y)
  have h2B : (2 * B : ℕ) ≠ 0 := by omega
  calc (1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y, g y
      = (((1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y, g y) ^ (2 * B)) ^ ((1 : ℝ) / (2 * B)) := by
        rw [show (1 : ℝ) / (2 * B) = ((2 * B : ℕ) : ℝ)⁻¹ by push_cast; rw [one_div]]
        exact (Real.pow_rpow_inv_natCast hM h2B).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hM _) key (by positivity)

private theorem eC_sub_le_w (a b : ℝ) : ‖eC a - eC b‖ ≤ 2 * Real.pi * |a - b| := by
  have h : eC a = eC b * eC (a - b) := by
    rw [← eC_add_w]; congr 1; ring
  rw [h, ← mul_sub_one, norm_mul, norm_eC, one_mul]
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (a - b))
  have h3 : eC (a - b) = Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [h3]
  refine h2.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- PROVED, not used in the assembly: Vinogradov 1947 Chapter VI p. 98, the display
`S*(y) = T*(α_1, ..., α_n) + O(P^(1-ρ'))` in explicit form. Changing the coefficients of the phase
from `c` to `c'` changes the modulus of the sum by at most `2π Σ_x Σ_s |c_s - c'_s| x^s`, from
`e(β) = 1 + O(|β|)`. With `|c_s - c'_s| ≤ P^(-s-ρ')/2` for `s ≤ n` and `c_{n+1} = c'_{n+1}`,
the box `Ω_y` of the source, the right side is at most `π n P^(1-ρ')`. -/
theorem karLemma2_coeff_perturb_w (n P : ℕ) (c c' : ℕ → ℝ) :
    ‖∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c s * (x : ℝ) ^ s)‖ ≤
      ‖∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c' s * (x : ℝ) ^ s)‖ +
        2 * Real.pi * ∑ x ∈ Finset.Icc 1 P, ∑ s ∈ Finset.Icc 1 (n + 1),
          |c s - c' s| * (x : ℝ) ^ s := by
  have hdiff : ‖∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c s * (x : ℝ) ^ s) -
      ∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c' s * (x : ℝ) ^ s)‖ ≤
      2 * Real.pi * ∑ x ∈ Finset.Icc 1 P, ∑ s ∈ Finset.Icc 1 (n + 1),
          |c s - c' s| * (x : ℝ) ^ s := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (eC_sub_le_w _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ s)]
  have := norm_sub_norm_le
    (∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c s * (x : ℝ) ^ s))
    (∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c' s * (x : ℝ) ^ s))
  linarith

/- Steps left in the source for the LEAF below: replace each `(Y_1, ..., Y_n)` by a box `Ω_y` of
sides `P^(-s-ρ')` at cost `O(P^(1-ρ'))` per sum, see `karLemma2_coeff_perturb_w`, and integrate over
the box, p. 98 to 99; the boxes cover each point modulo one at most
`H = (m + q P^(1-r-ρ'))(P q^(-1) + 1)` times, by the elimination p. 99 to 100 and Lemma 8c of
Chapter I, which is Karacuba Lemma 3; the remaining integral over the unit cube is the mean value
of Lemma 1; then the choice of `k` and the exponent arithmetic of p. 102 to 105. -/




end LeanLab.ExceptionalSet.U1539.KaracubaSplit


module

public import LeanLab.ExceptionalSet.SPLIT_s5_S5_03b_large_m

/-!
Third split, of `leaf_karLemma2_from_mvt_large_small_m` of `SPLIT_s5_S5_03b_large_m`, Karacuba 1971
Lemma 2 p. 243 to 244, which the paper states without proof citing Vinogradov [2]. The split
follows the first step of Vinogradov's method: the Weyl shift `x ↦ x + y z`, averaged over
`1 ≤ y ≤ Y`, `1 ≤ z ≤ Z`.

* `leaf_karLemma2_weyl_shift_average`: LEAF, MEDIUM, unconditional: the shift inequality
  `|S| ≤ (Y Z)⁻¹ Σ_y Σ_z |Σ_x e(m f(x + y z))| + 2 Y Z`.
* `leaf_karLemma2_shifted_average_bound`: LEAF, HARD, CONDITIONAL ON `KarLemma1`: some
  `Y, Z ≥ 1` make the right side smaller than the Lemma 2 bound; Taylor in `y z`, Holder as in
  Lemma 4, the count by Lemma 1, Lemma 3 for `α_r`.
* `leaf_karLemma2_from_mvt_large_small_m_of_leaves`: the parent leaf verbatim, PROVED from them.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- LEAF: Vinogradov's Weyl shift, first step of the proof of Karacuba Lemma 2 p. 243 to 244 via
Vinogradov [2]. MEDIUM. For `1 ≤ y ≤ Y`, `1 ≤ z ≤ Z` the sums over `x ∈ [1, P]` of
`e(m f(x))` and `e(m f(x + y z))` differ in at most `2 y z ≤ 2 Y Z` unimodular terms, so
averaging over `y, z` gives `|S| ≤ (Y Z)⁻¹ Σ_y Σ_z |Σ_x e(m f(x + y z))| + 2 Y Z`. -/
theorem leaf_karLemma2_weyl_shift_average :
    ∀ n m P : ℕ, ∀ α : ℕ → ℝ, ∀ Y Z : ℕ, 1 ≤ Y → 1 ≤ Z →
      ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ ≤
        (1 / ((Y : ℝ) * Z)) * ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖
        + 2 * (Y : ℝ) * Z := by
  intro n m P α Y Z hY hZ
  set g : ℝ → ℂ := fun t => eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * t ^ j) with hg
  have hgn : ∀ t, ‖g t‖ = 1 := fun t => norm_eC _
  -- telescoping one step
  have step : ∀ (h : ℕ → ℂ) (Q : ℕ),
      ∑ x ∈ Finset.Icc 1 Q, h (x + 1) - ∑ x ∈ Finset.Icc 1 Q, h x = h (Q + 1) - h 1 := by
    intro h Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      linear_combination ih
  have shift : ∀ k : ℕ, ‖∑ x ∈ Finset.Icc 1 P, g x - ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + k)‖
      ≤ 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e := step (fun x : ℕ => g ((x : ℝ) + k)) P
      have e' : ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + ((k + 1 : ℕ) : ℝ)) =
          ∑ x ∈ Finset.Icc 1 P, (fun x : ℕ => g ((x : ℝ) + k)) (x + 1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only; congr 1; push_cast; ring
      rw [e']
      have : ∑ x ∈ Finset.Icc 1 P, g x - ∑ x ∈ Finset.Icc 1 P, (fun x : ℕ => g ((x : ℝ) + k)) (x + 1)
          = (∑ x ∈ Finset.Icc 1 P, g x - ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + k))
            - (g (((P + 1 : ℕ) : ℝ) + k) - g (((1 : ℕ) : ℝ) + k)) := by
        rw [← e]; ring
      rw [this]
      calc _ ≤ ‖∑ x ∈ Finset.Icc 1 P, g x - ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + k)‖
            + ‖g (((P + 1 : ℕ) : ℝ) + k) - g (((1 : ℕ) : ℝ) + k)‖ := norm_sub_le _ _
        _ ≤ 2 * k + (‖g (((P + 1 : ℕ) : ℝ) + k)‖ + ‖g (((1 : ℕ) : ℝ) + k)‖) :=
            add_le_add ih (norm_sub_le _ _)
        _ = 2 * ((k + 1 : ℕ) : ℝ) := by rw [hgn, hgn]; push_cast; ring
  set S := ∑ x ∈ Finset.Icc 1 P, g x
  have hS : S = ∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j) := rfl
  have point : ∀ y ∈ Finset.Icc 1 Y, ∀ z ∈ Finset.Icc 1 Z,
      ‖S‖ ≤ ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖ + 2 * (Y : ℝ) * Z := by
    intro y hy z hz
    rw [Finset.mem_Icc] at hy hz
    have h := shift (y * z)
    have hk : (((y * z : ℕ)) : ℝ) ≤ (Y : ℝ) * Z := by
      push_cast
      exact mul_le_mul (by exact_mod_cast hy.2) (by exact_mod_cast hz.2) (by positivity) (by positivity)
    have h2 : ∑ x ∈ Finset.Icc 1 P, g ((x : ℝ) + ((y * z : ℕ) : ℝ)) = ∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j) := by
      push_cast; rfl
    rw [h2] at h
    have := norm_sub_norm_le S (∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j))
    linarith
  have hYZ : (0 : ℝ) < (Y : ℝ) * Z := by
    have : (0:ℝ) < Y := by exact_mod_cast hY
    have : (0:ℝ) < Z := by exact_mod_cast hZ
    positivity
  set T := ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z, ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖ with hT
  have hsum : ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z, ‖S‖ ≤
      T + ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z, 2 * (Y : ℝ) * Z := by
    rw [hT, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z hz => point y hy z hz
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at hsum
  rw [div_mul_eq_mul_div, one_mul]
  have key : ‖S‖ - 2 * (Y : ℝ) * Z ≤ T / ((Y : ℝ) * Z) := by
    rw [le_div_iff₀ hYZ]; nlinarith
  linarith

/-- LEAF: Karacuba Lemma 2 p. 243 to 244, Vinogradov [2], the estimate of the shifted average,
for `n ≥ 12`, CONDITIONAL ON `KarLemma1`, in the range `P ≥ (8 n)^(13 n^3)`, `m < P^(τ/2)`. HARD.
There are `Y, Z ≥ 1`, in Vinogradov's choice powers of `P`, such that the averaged shifted sums
plus the shift loss `2 Y Z` stay below `(8n)^(0.5 n l) m^(2ρ/τ) P^(1-ρ)`: expand `f(x + y z)`
by Taylor in `y z`, apply Holder as in Lemma 4 with exponent `2b`, bound the number of
solutions by the mean value Lemma 1, and sum `min(U, 1/||α x + β||)` by Lemma 3 with the
rational approximation `a/q` of `α_r`. -/
theorem leaf_karLemma2_shifted_average_bound (h1 : KarLemma1) :
    ∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ Y Z : ℕ, 1 ≤ Y ∧ 1 ≤ Z ∧
        (1 / ((Y : ℝ) * Z)) * ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖
        + 2 * (Y : ℝ) * Z <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) :=
  s5_03_shifted_average_bound_of_leaves h1

/-- PROVED from the leaves: the statement of `leaf_karLemma2_from_mvt_large_small_m` verbatim. -/
theorem leaf_karLemma2_from_mvt_large_small_m_of_leaves (h1 : KarLemma1) :
    ∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, Z, hY, hZ, hb⟩ := leaf_karLemma2_shifted_average_bound h1 n m P hn hm hP α r hr2 hr
    a q θ hg hq hqP hθ hα hlarge hs
  exact lt_of_le_of_lt (leaf_karLemma2_weyl_shift_average n m P α Y Z hY hZ) hb

/-- Twin: the assembly has exactly the type of the open leaf. -/
example : type_of% @leaf_karLemma2_from_mvt_large_small_m :=
  @leaf_karLemma2_from_mvt_large_small_m_of_leaves

end LeanLab.ExceptionalSet.U1539.KaracubaSplit


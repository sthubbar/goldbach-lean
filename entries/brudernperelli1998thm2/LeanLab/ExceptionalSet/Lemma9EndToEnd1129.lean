module

public import LeanLab.ExceptionalSet.SPLIT_fable1129_weyl_estimate2
public import LeanLab.ExceptionalSet.SmallCasePad1129

/-!
Lemma 9 end to end, CONDITIONAL ON one statement only: the triangular elimination of Vinogradov
1947 Chapter VI p. 99 to 100, the statement of `leaf_karLemma2_elimination`.

This file has no unproved step. It takes the elimination statement as a hypothesis `hElim` and
runs every assembly of the Weyl route again with hypotheses in place of the unproved parent
leaves, so the chain

  elimination, Vinogradov 1947 Chapter VI p. 99 to 100
  -> overlap count, Lemma 6 p. 99 to 101
  -> power mean bound, Lemma 6 and Theorem I p. 98 to 105
  -> shifted average bound
  -> Karacuba 1971 Lemma 2 p. 243 to 244 for `n ≥ 12`
  -> Karacuba 1971 Theorem 1 p. 244
  -> Brudern and Perelli 1998, P0082, Lemma 9 p. 368

depends only on propext, Quot.sound and Classical.choice. The mean value theorem `KarLemma1` is supplied by the
PROVED `leaf_karLemma1_mvt_split`. Each step below has, as its statement, the type of the lab
theorem or leaf it re-proves, written `type_of% @name`; that takes the type only and does not
use the unproved body. The proof bodies are those of the `*_of_leaves` assemblies in
`SPLIT_fable1129_weyl_estimate2`, `SPLIT_fable1129_weyl_estimate`, `SPLIT_s5_S5_03c_weyl_shift`,
`SPLIT_s5_S5_03b_large_m` and `SPLIT_s5_S5_03_mvt_range`, with the call to the unproved leaf
replaced by the previous step. No new definition.

* `lemma9_of_elimination`: PROVED, Lemma 9 CONDITIONAL ON the elimination statement.
* `lemma4_of_elimination`, `lemma10_of_elimination`, `theorem2_of_elimination`,
  `karacubaThm1Named_of_elimination`, `karLemma2From12_of_elimination`: the same.
* `lemma9_via_elimination_leaf`: Lemma 9 with no hypothesis, through the leaf, now PROVED.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- Copy of the private constant comparison of `SPLIT_fable1129_weyl_estimate2`:
`(4 c' + 1)(2 D) ≤ (8 n)^(n^3)` for the constants `c'` and `D` of the elimination. -/
private theorem e2e_overlap_const_prod (n r : ℕ) (hn : 12 ≤ n) :
    (4 * (((1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ)) ^ n + 1) *
      (2 * (((n + 1).factorial / (r - 1).factorial : ℕ) : ℝ)) ≤ (8 * n : ℝ) ^ (n ^ 3) := by
  have h0 : (n + 1).factorial ≤ (n + 1) ^ (n + 1) := Nat.factorial_le_pow (n + 1)
  have hD : (n + 1).factorial / (r - 1).factorial ≤ (8 * n) ^ (n + 1) :=
    (Nat.div_le_self _ _).trans (h0.trans (Nat.pow_le_pow_left (by omega) _))
  have h1 : 1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) ≤ (8 * n) ^ (n + 2) := by
    have hpos : 1 ≤ (n + 1) ^ (n + 1) * (n + 1) * 2 ^ (n + 1) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1)
        ≤ 1 + (n + 1) ^ (n + 1) * (n + 1) * 2 ^ (n + 1) := by gcongr
      _ ≤ 2 * ((n + 1) ^ (n + 1) * (n + 1) * 2 ^ (n + 1)) := by omega
      _ = (2 * (n + 1)) ^ (n + 2) := by rw [mul_pow]; ring
      _ ≤ (8 * n) ^ (n + 2) := Nat.pow_le_pow_left (by omega) _
  have hc1 : 1 ≤ (1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1)) ^ n :=
    Nat.one_le_pow _ _ (by omega)
  have h2 : (4 * (1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1)) ^ n + 1) *
      (2 * ((n + 1).factorial / (r - 1).factorial)) ≤ (8 * n) ^ (n ^ 3) := by
    calc (4 * (1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1)) ^ n + 1) *
          (2 * ((n + 1).factorial / (r - 1).factorial))
        ≤ (5 * ((8 * n) ^ (n + 2)) ^ n) * (2 * (8 * n) ^ (n + 1)) := by
          refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left 2 hD)
          have := Nat.pow_le_pow_left h1 n
          omega
      _ = 10 * ((8 * n) ^ ((n + 2) * n) * (8 * n) ^ (n + 1)) := by rw [← pow_mul]; ring
      _ ≤ (8 * n) * ((8 * n) ^ ((n + 2) * n) * (8 * n) ^ (n + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (8 * n) ^ ((n + 2) * n + (n + 1) + 1) := by
          rw [← pow_add, ← pow_succ']
      _ ≤ (8 * n) ^ (n ^ 3) := Nat.pow_le_pow_right (by omega) (by
          have a1 : 12 * n ≤ n * n := Nat.mul_le_mul_right n hn
          have a2 : 12 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hn
          have a3 : n ^ 3 = n * (n * n) := by ring
          nlinarith [a1, a2, a3])
  exact_mod_cast h2

open Classical in
/-- PROVED from the hypothesis `hElim` and `karLemma2_count_near_integers_w`: Vinogradov 1947
Chapter VI, the overlap count of Lemma 6 p. 99 to 101, the statement of `karLemma2_overlap_count_w`
verbatim, CONDITIONAL ON the elimination statement of p. 99 to 100. -/
theorem karLemma2_overlap_count_of_elimination
    (hElim : type_of% @leaf_karLemma2_elimination) : type_of% @karLemma2_overlap_count_w := by
  intro n m P Y hn hm hP hY α r hr2 hr a q θ hg hq hθ hα ρ' β
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Pp, hPp⟩ : ∃ Pp : ℝ, Pp = (P : ℝ) ^ (1 - (r : ℝ) - ρ') := ⟨_, rfl⟩
  rw [← hPp]
  have hPp0 : 0 ≤ Pp := by rw [hPp]; positivity
  rcases ((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
      (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y)).eq_empty_or_nonempty
    with hE | ⟨y₀, hy₀⟩
  · rw [hE, Finset.card_empty, Nat.cast_zero]
    positivity
  rw [Finset.mem_filter, Finset.mem_Icc] at hy₀
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = (n + 1).factorial / (r - 1).factorial := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hDdef]; exact Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _)
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ,
      c' = (((1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ)) ^ n := ⟨_, rfl⟩
  have hc'1 : 1 ≤ c' := by
    rw [hc'def]; exact one_le_pow₀ (by exact_mod_cast Nat.le_add_right 1 _)
  have hcnt := karLemma2_count_near_integers_w (D * m) (Nat.mul_pos hDpos hm) (c' * Pp)
    (mul_nonneg (by linarith) hPp0) a q θ hg (by omega) hθ (1 - y₀) Y
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.Icc 1 Y).filter fun y =>
      ∃ z : Fin n → ℤ, (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y))
    (t := (Finset.Ico (1 - (y₀ : ℤ)) (1 - (y₀ : ℤ) + Y)).filter fun t : ℤ =>
      ∃ C : ℤ, |(a * ((D * m : ℕ) : ℝ) / q + θ * ((D * m : ℕ) : ℝ) / (q : ℝ) ^ 2) * t - C| ≤
        c' * Pp)
    (fun y : ℕ => (y : ℤ) - y₀)
    (by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      dsimp only
      have hy1 := hy.1.1
      have hy2 := hy.1.2
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨C, hC⟩ := hElim n m P (by omega) hP α r hr2 hr ρ' β y y₀
        hy.1.1 (hy.1.2.trans hY) hy₀.1.1 (hy₀.1.2.trans hY) hy.2 hy₀.2
      refine ⟨C, ?_⟩
      have heq : (a * ((D * m : ℕ) : ℝ) / q + θ * ((D * m : ℕ) : ℝ) / (q : ℝ) ^ 2) *
          (((y : ℤ) - (y₀ : ℤ) : ℤ) : ℝ) = (D : ℝ) * m * α r * ((y : ℝ) - y₀) := by
        rw [hα]; push_cast; ring
      rw [heq, hDdef, hc'def, hPp]
      exact hC)
    (by
      intro y _ y' _ h
      simpa using h)
  have hcardR : (((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
      (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y)).card : ℝ) ≤
      (4 * (c' * Pp) * q + 1) * (2 * ((D * m : ℕ) : ℝ) * Y / q + 1) :=
    (Nat.cast_le.mpr hcard).trans hcnt
  refine hcardR.trans ?_
  have hconst := e2e_overlap_const_prod n r hn
  rw [← hDdef, ← hc'def] at hconst
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  have hYP : (Y : ℝ) ≤ P := by exact_mod_cast hY
  have hX0 : (0 : ℝ) ≤ q * Pp := mul_nonneg hqpos.le hPp0
  have hf1 : 4 * (c' * Pp) * q + 1 ≤ (4 * c' + 1) * (1 + q * Pp) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * c') hX0]
  have hf2 : 2 * ((D * m : ℕ) : ℝ) * Y / q + 1 ≤ (2 * D) * (m * ((P : ℝ) / q + 1)) := by
    push_cast
    have hYq : (Y : ℝ) / q ≤ P / q := div_le_div_of_nonneg_right hYP hqpos.le
    have hPq0 : (0 : ℝ) ≤ P / q := by positivity
    have hDm : (1 : ℝ) ≤ 2 * D * m := by nlinarith
    have e : 2 * ((D : ℝ) * m) * Y / q = 2 * D * m * (Y / q) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hYq (by positivity : (0 : ℝ) ≤ 2 * D * m)]
  have hf10 : (0 : ℝ) ≤ 4 * (c' * Pp) * q + 1 := by positivity
  have hrhs0 : (0 : ℝ) ≤ (2 * D) * (m * ((P : ℝ) / q + 1)) := by positivity
  calc (4 * (c' * Pp) * q + 1) * (2 * ((D * m : ℕ) : ℝ) * Y / q + 1)
      ≤ ((4 * c' + 1) * (1 + q * Pp)) * ((2 * D) * (m * ((P : ℝ) / q + 1))) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
    _ = ((4 * c' + 1) * (2 * D)) * ((m * (1 + q * Pp)) * ((P : ℝ) / q + 1)) := by ring
    _ ≤ (8 * n : ℝ) ^ (n ^ 3) * ((m * (1 + q * Pp)) * ((P : ℝ) / q + 1)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * Pp)) * ((P : ℝ) / q + 1) := by ring

open Classical in
/-- PROVED from `hElim`: the overlap count of Lemma 6 p. 99 to 101 with the choice of parameters
of Theorem I p. 102 to 105, Vinogradov 1947 Chapter VI, the statement of
`karLemma2_overlap_count_and_parameters_w` verbatim, CONDITIONAL ON the elimination statement. -/
theorem karLemma2_overlap_count_and_parameters_of_elimination
    (hElim : type_of% @leaf_karLemma2_elimination) :
    type_of% @karLemma2_overlap_count_and_parameters_w := by
  intro n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, k, B, ρ', hY, hYP, hk, hBdef, hρ', hfin⟩ :=
    karLemma2_parameters_w n m P hn hm hP r hr2 hr q hq hqP hlarge hs
  intro τ l ρ
  exact ⟨Y, k, B, ρ', _, hY, hk, hBdef, hρ',
    fun β => karLemma2_overlap_count_of_elimination hElim n m P Y hn hm hP hYP α r hr2 hr a q θ
      hg hq hθ hα ρ' β, hfin⟩

/-- PROVED from `hElim`: Vinogradov 1947 Chapter VI, the rest of Lemma 6 p. 98 to 101 and of
Theorem I p. 101 to 105, the power mean bound (the lab states it as the leaf
`leaf_karLemma2_power_mean_bound`, not part of this port; its statement is written out here),
CONDITIONAL ON the elimination statement of p. 99 to 100. -/
theorem karLemma2_power_mean_bound_of_elimination
    (hElim : type_of% @leaf_karLemma2_elimination) :
    KarLemma1 →
    ∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ Y B : ℕ, 1 ≤ Y ∧ 1 ≤ B ∧
        ((1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B))
          ^ ((1 : ℝ) / (2 * B))
        + 2 * (Y : ℝ) <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro h1 n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, k, B, ρ', H, hY, hk, hBdef, hρ', hH, hfin⟩ :=
    karLemma2_overlap_count_and_parameters_of_elimination hElim n m P hn hm hP α r hr2 hr a q θ
      hg hq hqP hθ hα hlarge hs
  intro τ l ρ
  have hB1 : 1 ≤ B := by
    have : 1 ≤ n * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hHnn : (0 : ℝ) ≤ H := le_trans (Nat.cast_nonneg _) (hH 0)
  -- box integration for each `y`
  have hA : ∀ y : ℕ,
      ‖∑ x ∈ Finset.Icc 1 P,
          eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B) ≤
        2 ^ (2 * B - 1) *
          ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
              (∫ β in karOmega n P ρ' (karTaylorCoeff m n α y),
                ‖karTStar n P (m * α (n + 1)) β‖ ^ (2 * B))
            + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B)) := by
    intro y
    have h := karLemma2_box_integration_w n P B hP ρ' (karTaylorCoeff m n α y)
    rw [karTaylorCoeff_top_w] at h
    exact h
  -- the sum of the box integrals, the top coefficient, the mean value theorem
  have hC1 := leaf_karLemma2_overlap_integral n P B Y hP ρ' hρ' (m * α (n + 1))
    (karTaylorCoeff m n α) H hH
  have hC2 := karLemma2_extra_phase n P B (m * α (n + 1))
  have hK := h1 n hn k hk B (le_of_eq hBdef.symm) P hP
  have hI := hC1.trans (mul_le_mul_of_nonneg_left (hC2.trans hK.le) hHnn)
  have hsum : ∑ y ∈ Finset.Icc 1 Y,
      ‖∑ x ∈ Finset.Icc 1 P,
          eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B) ≤
      2 ^ (2 * B - 1) *
        ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
            (H * ((20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * k) *
              (P : ℝ) ^ ((2 * B : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
                + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ k)))
          + Y * (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B)) := by
    refine (Finset.sum_le_sum fun y _ => hA y).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconst : ∑ _y ∈ Finset.Icc 1 Y, (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B) =
        Y * (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B) := by
      simp [Finset.sum_const, Nat.card_Icc]
    rw [hconst]
    have hW : (0 : ℝ) ≤ (P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') :=
      Real.rpow_nonneg (Nat.cast_nonneg P) _
    have h2 : (0 : ℝ) ≤ 2 ^ (2 * B - 1) := by positivity
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hI hW) le_rfl) h2
  refine ⟨Y, B, hY, hB1, lt_of_le_of_lt ?_ hfin⟩
  have hexp : (0 : ℝ) ≤ (1 : ℝ) / (2 * B) := by positivity
  refine add_le_add (Real.rpow_le_rpow ?_ ?_ hexp) le_rfl
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by positivity)
  · refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
    field_simp

/-- PROVED from `hElim`: the estimate of the shifted average in Karacuba 1971 Lemma 2 p. 243 to
244, the statement of `leaf_karLemma2_shifted_average_bound` verbatim, CONDITIONAL ON the
elimination statement of Vinogradov 1947 Chapter VI p. 99 to 100. -/
theorem karLemma2_shifted_average_bound_of_elimination
    (hElim : type_of% @leaf_karLemma2_elimination) :
    type_of% @leaf_karLemma2_shifted_average_bound := by
  intro h1 n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, B, hY, hB, hb⟩ := karLemma2_power_mean_bound_of_elimination hElim h1 n m P hn hm hP
    α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  intro τ l ρ
  refine ⟨Y, 1, hY, le_refl 1, ?_⟩
  refine lt_of_le_of_lt ?_ hb
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one]
  have hpm := karLemma2_power_mean_w
    (fun y => ‖∑ x ∈ Finset.Icc 1 P,
      eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖)
    (fun _ => norm_nonneg _) Y B hY hB
  have hEq : ∑ y ∈ Finset.Icc 1 Y, ‖∑ x ∈ Finset.Icc 1 P,
        eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y) ^ j)‖ =
      ∑ y ∈ Finset.Icc 1 Y, ‖∑ x ∈ Finset.Icc 1 P,
        eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ :=
    Finset.sum_congr rfl fun y _ => karLemma2_taylor_shift_w m n P α y
  rw [hEq]
  linarith

/-- PROVED from `hElim`: Karacuba 1971 Lemma 2 p. 243 to 244 for `n ≥ 12` in the range
`P ≥ (8 n)^(13 n^3)`, `m < P^(τ/2)`, the statement of `leaf_karLemma2_from_mvt_large_small_m`
verbatim, CONDITIONAL ON the elimination statement. -/
theorem karLemma2_from_mvt_large_small_m_of_elimination
    (hElim : type_of% @leaf_karLemma2_elimination) :
    type_of% @leaf_karLemma2_from_mvt_large_small_m := by
  intro h1 n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, Z, hY, hZ, hb⟩ := karLemma2_shifted_average_bound_of_elimination hElim h1 n m P hn
    hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  exact lt_of_le_of_lt (leaf_karLemma2_weyl_shift_average n m P α Y Z hY hZ) hb

/-- PROVED from `hElim`: Karacuba 1971 Lemma 2 p. 243 to 244 for `n ≥ 12` in the range
`P ≥ (8 n)^(13 n^3)`, the statement of `leaf_karLemma2_from_mvt_large` verbatim, CONDITIONAL ON
the elimination statement. -/
theorem karLemma2_from_mvt_large_of_elimination
    (hElim : type_of% @leaf_karLemma2_elimination) :
    type_of% @leaf_karLemma2_from_mvt_large := by
  intro h1 n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge
  by_cases hs : (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2)
  · exact karLemma2_from_mvt_large_small_m_of_elimination hElim h1 n m P hn hm hP α r hr2 hr
      a q θ hg hq hqP hθ hα hlarge hs
  · exact karLemma2_large_m_s5_03b n m P (by omega) hm hP α r hr2 hr a q θ hg hq hqP hθ hα
      (not_lt.1 hs)

/-- PROVED from `hElim`: Karacuba 1971 Lemma 2 p. 243 to 244 for `n ≥ 12`, the statement of
`leaf_karLemma2_from_mvt` verbatim, with the mean value theorem `KarLemma1` still a hypothesis,
CONDITIONAL ON the elimination statement of Vinogradov 1947 Chapter VI p. 99 to 100. -/
theorem karLemma2_from_mvt_of_elimination
    (hElim : type_of% @leaf_karLemma2_elimination) :
    type_of% @leaf_karLemma2_from_mvt := by
  intro h1 n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα
  by_cases hs : (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ)
  · exact karLemma2_from_mvt_large_of_elimination hElim h1 n m P hn hm hP α r hr2 hr a q θ hg hq
      hqP hθ hα hs
  · exact karLemma2_trivial_range_s5_03 n m P (by omega) hm hP α r hr2 hr a q θ hg hq hqP hθ hα
      (not_le.1 hs)

/-- The hypothesis `hElim` written out: `type_of% @leaf_karLemma2_elimination` is this statement,
Vinogradov 1947 Chapter VI p. 99 to 100. If the regions round the Taylor points of `y` and of
`y_0` both contain a point that differs from `β` by integers, then `D m α_r (y - y_0)` is within
`c' P^(1-r-ρ')` of an integer, `D = (n+1)!/(r-1)!`, `c' = (1 + (n+1)! (n+1) 2^(n+1))^n`. -/
example :
    (type_of% @leaf_karLemma2_elimination) =
    (∀ (n m P : ℕ), 1 ≤ n → 0 < P → ∀ (α : ℕ → ℝ) (r : ℕ), 2 ≤ r → r ≤ n + 1 →
      ∀ (ρ' : ℝ) (β : Fin n → ℝ) (y y₀ : ℕ), 1 ≤ y → y ≤ P → 1 ≤ y₀ → y₀ ≤ P →
      (∃ z : Fin n → ℤ, (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y)) →
      (∃ z : Fin n → ℤ, (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y₀)) →
      ∃ C : ℤ,
        |(((n + 1).factorial / (r - 1).factorial : ℕ) : ℝ) * m * α r * ((y : ℝ) - y₀) - C| ≤
          (((1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ)) ^ n *
            (P : ℝ) ^ (1 - (r : ℝ) - ρ')) := rfl

/-- Karacuba 1971 Lemma 2 p. 243 to 244 for every `n ≥ 12`, with the mean value theorem supplied
by the PROVED `leaf_karLemma1_mvt_split`, CONDITIONAL ON the elimination statement of Vinogradov
1947 Chapter VI p. 99 to 100 alone. This is the hypothesis of `lemma9_of_weyl12`. -/
theorem karLemma2From12_of_elimination (hElim : type_of% @leaf_karLemma2_elimination) :
    ∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) :=
  karLemma2_from_mvt_of_elimination hElim leaf_karLemma1_mvt_split

/-- Karacuba 1971 Theorem 1 p. 244, the named hypothesis `KaracubaThm1Named`, CONDITIONAL ON the
elimination statement of Vinogradov 1947 Chapter VI p. 99 to 100 alone. -/
theorem karacubaThm1Named_of_elimination (hElim : type_of% @leaf_karLemma2_elimination) :
    DQLemma10.KaracubaThm1Named :=
  karacubaThm1Named_of_weyl12 (karLemma2From12_of_elimination hElim)

/-- Lemma 10 of Brudern and Perelli 1998, P0082 p. 370 to 371, CONDITIONAL ON the elimination
statement of Vinogradov 1947 Chapter VI p. 99 to 100 alone. -/
theorem lemma10_of_elimination (hElim : type_of% @leaf_karLemma2_elimination) : Lemma10 :=
  lemma10_of_weyl12 (karLemma2From12_of_elimination hElim)

/-- Theorem 2 of Brudern and Perelli 1998, P0082, CONDITIONAL ON the elimination statement of
Vinogradov 1947 Chapter VI p. 99 to 100 alone. -/
theorem theorem2_of_elimination (hElim : type_of% @leaf_karLemma2_elimination) : Theorem2 :=
  theorem2_of_weyl12 (karLemma2From12_of_elimination hElim)

/-- Lemma 4 of Brudern and Perelli 1998, P0082, CONDITIONAL ON the elimination statement of
Vinogradov 1947 Chapter VI p. 99 to 100 alone. -/
theorem lemma4_of_elimination (hElim : type_of% @leaf_karLemma2_elimination) : Lemma4 :=
  lemma4_of_weyl12 (karLemma2From12_of_elimination hElim)

/-- Lemma 9 of Brudern and Perelli 1998, P0082 p. 368, CONDITIONAL ON one statement only: the
triangular elimination of Vinogradov 1947 Chapter VI p. 99 to 100, the statement of
`leaf_karLemma2_elimination`, taken here as the hypothesis `hElim`. The chain runs through
Karacuba 1971 Lemma 2 p. 243 to 244 for `n ≥ 12` and Theorem 1 p. 244. No unproved step. -/
theorem lemma9_of_elimination (hElim : type_of% @leaf_karLemma2_elimination) : Lemma9 :=
  lemma9_of_weyl12 (karLemma2From12_of_elimination hElim)

/-- Lemma 9 of Brudern and Perelli 1998, P0082 p. 368, with no hypothesis, through the LEAF `leaf_karLemma2_elimination`, Vinogradov 1947 Chapter VI
p. 99 to 100. That leaf is now PROVED in `SPLIT_fable1129_weyl_estimate2`, so this theorem
holds with no hypothesis. -/
theorem lemma9_via_elimination_leaf : Lemma9 :=
  lemma9_of_elimination leaf_karLemma2_elimination

end LeanLab.ExceptionalSet.U1539.KaracubaSplit


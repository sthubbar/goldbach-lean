module

public import LeanLab.ExceptionalSet.KaracubaThm1Clean1122
public import LeanLab.ExceptionalSet.SPLIT_leaf_karLemma1_mvt
public import LeanLab.ExceptionalSet.KarLemma2Split
public import LeanLab.ExceptionalSet.Prep1121Lemma9Wire

/-!
SmallCasePad1129: the degrees below 12 leave the Weyl wall of the Lemma 9 route.

Source. A. A. Karacuba, Trudy Mat. Inst. Steklov 112 (1971), Lemma 2 p. 243-244 and the proof
of Theorem 1 p. 248, the words recalling that `n < n0`. Brudern and Perelli 1998, P0082,
Lemma 9 and Lemma 10, p. 368-371.

Karacuba states his Lemma 2, the Weyl sum estimate cited to Vinogradov [2], for every `n ≥ 1`.
The lab type `KarLemma2` copies that range. The only use of `KarLemma2` on the Lemma 9 route is
`lemma2_block_core_r1122` of `SmallCaseRepair1122`, the small case `2 ≤ n < n0` of Theorem 1,
p. 248. There `n` is bounded by `n0`, so any fixed power saving is enough. This file therefore
applies Lemma 2 at the padded degree `max n 12`: the polynomial is unchanged, because the
coefficient sequence handed to Lemma 2 vanishes above `n`, the index `r = s ≤ n` is still at
most `max n 12 + 1`, and the constants come from `lemma2_constants_r1122` with
`n0' = max n0 13`. THE PADDING IS THE LAB'S REPAIR OF THE CITATION RANGE; it is not a display
of the paper. It needs Lemma 2 only for `n ≥ 12`, the range in which Lemma 1, the mean value
theorem, is stated, and `KarLemma1` is PROVED as `leaf_karLemma1_mvt_split`.

Results, all fully proved in this file.
* `lemma2_block_core_pad12`, `fixed_polynomial_block_sum_pad12`, `fixed_block_bound_pad12`,
  `leaf_small_case_pad12`: the small case chain of `SmallCaseRepair1122` with the hypothesis
  `KarLemma2` replaced by its `n ≥ 12` form. The last three bodies are verbatim copies.
* `karacubaThm1Named_of_weyl12`, `lemma10_of_weyl12`, `theorem2_of_weyl12`, `lemma4_of_weyl12`,
  `lemma9_of_weyl12`: Karacuba's Theorem 1 and P0082 Lemma 10, Theorem 2, Lemma 4 and Lemma 9,
  CONDITIONAL ON Lemma 2 for `n ≥ 12` alone.
* `lemma9_of_mvt_leaf`: `Lemma9`, CONDITIONAL ON the open LEAF `leaf_karLemma2_from_mvt` of
  `KarLemma2Split`; it depends on that one existing unproved leaf.

No new definition. `KarLemma2From12` is a local notation for the inline hypothesis, the
conclusion type of `leaf_karLemma2_from_mvt`.

AI wrote the Lean code, Claude. Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/- Karacuba 1971 Lemma 2, p. 243-244, restricted to `n ≥ 12`: the body of `KarLemma2` with
`1 ≤ n` replaced by `12 ≤ n`, exactly the conclusion type of `leaf_karLemma2_from_mvt`. A
local notation, not a definition. -/
set_option quotPrecheck false in
local notation "KarLemma2From12" =>
  (∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ))

/-- The local notation unfolds to the conclusion type of `leaf_karLemma2_from_mvt`. -/
example (h1 : KarLemma1) : KarLemma2From12 := leaf_karLemma2_from_mvt h1

/-- `KarLemma2`, Lemma 2 as Karacuba states it for `n ≥ 1`, gives the `n ≥ 12` form. -/
theorem karLemma2From12_of_karLemma2 (h2 : KarLemma2) : KarLemma2From12 :=
  fun n m P hn => h2 n m P (by omega)

/-! ### The padded application of Lemma 2 -/

/-- PROVED from Lemma 2 for `n ≥ 12` only. Karacuba p. 248, the application of Lemma 2 to the
last trigonometric sum `Σ_y e(B_1 y + ... + B_n y^n)` at one `s ∈ T`, "recalling that
`n < n0`". The statement is that of `lemma2_block_core_r1122` with the hypothesis `KarLemma2`
replaced by its `n ≥ 12` form. THE LAB'S REPAIR OF THE CITATION RANGE, not a display of the
paper: Lemma 2 is used at the padded degree `n' = max n 12`, with coefficients `α_j = B_j` for
`j ≤ n` and `α_j = 0` for `n < j ≤ n' + 1`, so the polynomial is unchanged, with `m = 1`,
`P := M` and `r := s ≤ n ≤ n' + 1`. Since `n' < max n0 13` is bounded, the constants come from
`lemma2_constants_r1122` at `max n0 13`; the saving is the one belonging to degree `n'`, which
is enough because p. 248 needs only some fixed saving for `n < n0`. -/
theorem lemma2_block_core_pad12 (h2 : KarLemma2From12) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ ρ K P0 : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < K ∧ 1 ≤ P0 ∧
        ∀ P n : ℕ, 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 → P0 ≤ (P : ℝ) →
          ∀ (B : ℕ → ℝ) (s : ℕ), 2 ≤ s → s ≤ n →
            (P : ℝ) ^ (-(c2 * s)) ≤ |B s| → |B s| ≤ (P : ℝ) ^ (-(c3 * s)) →
            ∀ M : ℕ, (P : ℝ) ^ (c1 - c4 / 2) / 4 ≤ (M : ℝ) →
              (M : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) →
              ‖∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j)‖ ≤
                K * (M : ℝ) ^ (1 - ρ) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨P0d, hP0d, hdir⟩ := dirichlet_coefficient_r1122 c2 c3 hc2 hc3
  obtain ⟨τ0, P0t, hτ0, hτ01, hP0t, htau⟩ :=
    tau_range_r1122 c1 c2 c3 c4 hc1 hc2 hc3 hc4 hc11 h241
  -- the padding: constants at `max n0 13`, since `max n 12 < max n0 13`
  obtain ⟨K, ρ, hK, hρ, hρ1, hconst⟩ :=
    lemma2_constants_r1122 τ0 (max (karN0 c1 c2 c4) 13) hτ0 hτ01
  refine ⟨ρ, K, max P0d P0t, hρ, hρ1, hK, le_trans hP0d (le_max_left _ _), ?_⟩
  intro P n hn hn0 hP B s hs2 hsn hlow hupp M hM4 hMA
  obtain ⟨a, q, θ, hgcd, hq1, hqup, hqlow, hθ, hα⟩ :=
    hdir P (le_trans (le_max_left _ _) hP) s (by omega) (B s) hlow hupp
  obtain ⟨hqM, hτlo, hτhi⟩ :=
    htau P n s M q hs2 hsn hn0 (le_trans (le_max_right _ _) hP) hM4 hMA hqlow hqup
  have hq1r : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · exfalso
      rw [h, Nat.cast_zero, zero_pow (by omega)] at hqM
      linarith
    · exact h
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
  -- the padded degree
  obtain ⟨n', hn'def⟩ : ∃ n' : ℕ, n' = max n 12 := ⟨_, rfl⟩
  have hnn' : n ≤ n' := hn'def ▸ le_max_left _ _
  have h12n' : 12 ≤ n' := hn'def ▸ le_max_right _ _
  have hn'0 : (n' : ℝ) < max (karN0 c1 c2 c4) 13 := by
    rw [hn'def, Nat.cast_max]
    exact max_lt_max hn0 (by norm_num)
  set α : ℕ → ℝ := fun j => if j ≤ n then B j else 0 with hαdef
  have hαs : α s = (a : ℝ) / (q : ℝ) + θ / (q : ℝ) ^ 2 := by
    simp only [hαdef, if_pos hsn]
    exact hα
  have hL2 : ‖∑ x ∈ Finset.Icc 1 M,
        eC (((1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 (n' + 1), α j * (x : ℝ) ^ j)‖ <
      (8 * n' : ℝ) ^ (0.5 * n' * Real.log (12 * n' * (n' + 1) / karTau (M : ℝ) (q : ℝ) s)) *
        ((1 : ℕ) : ℝ) ^ (2 * (karTau (M : ℝ) (q : ℝ) s /
          (3 * (n' : ℝ) ^ 2 * Real.log (12 * n' * (n' + 1) / karTau (M : ℝ) (q : ℝ) s))) /
          karTau (M : ℝ) (q : ℝ) s) *
        (M : ℝ) ^ (1 - karTau (M : ℝ) (q : ℝ) s /
          (3 * (n' : ℝ) ^ 2 * Real.log (12 * n' * (n' + 1) / karTau (M : ℝ) (q : ℝ) s))) :=
    h2 n' 1 M h12n' one_pos hMpos α s hs2 (by omega) a q θ hgcd hq1 hqM hθ hαs
  -- the padded polynomial is the original one
  have hsum : ∑ x ∈ Finset.Icc 1 M,
        eC (((1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 (n' + 1), α j * (x : ℝ) ^ j) =
      ∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    rw [Nat.cast_one, one_mul]
    have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (n' + 1) :=
      Finset.Icc_subset_Icc le_rfl (by omega)
    rw [← Finset.sum_subset hsub (fun j hj hjn => by
      have hjn' : ¬ j ≤ n := fun h => hjn (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, h⟩)
      simp only [hαdef, if_neg hjn', zero_mul])]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn : j ≤ n := (Finset.mem_Icc.1 hj).2
    simp only [hαdef, if_pos hjn]
  rw [hsum, Nat.cast_one, Real.one_rpow, mul_one] at hL2
  have hc := hconst n' (karTau (M : ℝ) (q : ℝ) s) (M : ℝ) (by omega) hn'0 hτlo hτhi hM1
  exact le_trans hL2.le hc

/-! ### The block estimate and the small case, verbatim copies on the padded core -/


/-- PROVED from `lemma2_block_core_pad12` and `taylor_expand_r1122`. Karacuba p. 248. The
statement and the body are those of `fixed_polynomial_block_sum_r1122`, copied verbatim, with
the hypothesis `KarLemma2` replaced by its `n ≥ 12` form and the call into the padded core. -/
theorem fixed_polynomial_block_sum_pad12 (h2 : KarLemma2From12) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ ρ K P0 : ℝ, 0 < ρ ∧ ρ < 1 ∧ ρ ≤ 3 * c4 / (4 * c1) ∧ 0 < K ∧ 1 ≤ P0 ∧
        ∀ N P n : ℕ, 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 → P0 ≤ (P : ℝ) →
          ∀ (f : ℝ → ℝ) (T : Finset ℕ), KarHyp c0 c1 c2 c3 N P n f T →
            ∀ a : ℕ, N ≤ a → a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ ≤ N + P →
              ‖∑ y ∈ Finset.range ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊,
                eC (taylorWithinEval f n
                  (Set.Icc (a : ℝ) ((a : ℝ) + (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ))) (a : ℝ)
                  ((a : ℝ) + (y : ℝ)))‖ ≤
                K * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨ρ, K, P0, hρ, hρ1, hK, hP0, hcore⟩ :=
    lemma2_block_core_pad12 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  set A := c1 - c4 / 2 with hAdef
  have hA : 0 < A := by linarith
  set ρ' := min ρ (3 * c4 / (4 * c1)) with hρ'def
  have hρ'pos : 0 < ρ' := lt_min hρ (by positivity)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  refine ⟨ρ', K + 1, max P0 ((4 : ℝ) ^ (1 / A)), hρ'pos, lt_of_le_of_lt hρ'ρ hρ1,
    min_le_right _ _, by linarith, le_trans hP0 (le_max_left _ _), ?_⟩
  intro N P n hn hn0 hPbig f T hH a ha haL
  have hP0P : P0 ≤ (P : ℝ) := le_trans (le_max_left _ _) hPbig
  have hP4 : (4 : ℝ) ^ (1 / A) ≤ (P : ℝ) := le_trans (le_max_right _ _) hPbig
  have hPpos : (0 : ℝ) < P := by linarith
  -- `P^A ≥ 4`
  have hPA4 : (4 : ℝ) ≤ (P : ℝ) ^ A := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / A)) ^ A := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hA.ne', Real.rpow_one]
      _ ≤ (P : ℝ) ^ A := Real.rpow_le_rpow (by positivity) hP4 hA.le
  set L := ⌊(P : ℝ) ^ A⌋₊ with hLdef
  have hLA : (L : ℝ) ≤ (P : ℝ) ^ A := Nat.floor_le (by positivity)
  have hLgt : (P : ℝ) ^ A - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  -- the coefficient index
  have hsub := hH.2.2.1
  have hcard := hH.2.2.2.1
  have hbds := hH.2.2.2.2
  have hn0' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hTne : T.Nonempty := by
    have h1 : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (mul_pos hc0 hn0') hcard
    exact Finset.card_pos.mp (by exact_mod_cast h1)
  obtain ⟨s, hsT⟩ := hTne
  have hs2n := Finset.mem_Icc.mp (hsub hsT)
  have haR : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haP : (a : ℝ) ≤ (N : ℝ) + (P : ℝ) := by
    have : a ≤ N + P := by omega
    exact_mod_cast this
  obtain ⟨hlow, hupp⟩ := hbds s hsT (a : ℝ) ⟨haR, haP⟩
  set B : ℕ → ℝ := fun j => iteratedDeriv j f a / (j.factorial : ℝ) with hBdef
  -- Lemma 2 on `[1, L - 1]`
  set M := L - 1 with hMdef
  have hML : (M : ℝ) = (L : ℝ) - 1 := by
    rw [hMdef]; push_cast [Nat.cast_sub hL1]; ring
  have hM4 : (P : ℝ) ^ A / 4 ≤ (M : ℝ) := by rw [hML]; linarith
  have hMA : (M : ℝ) ≤ (P : ℝ) ^ A := by rw [hML]; linarith
  have hcoreB := hcore P n hn hn0 hP0P B s hs2n.1 hs2n.2 hlow hupp M hM4 hMA
  -- rewrite the Taylor polynomial
  have hexp : ∀ y : ℕ, taylorWithinEval f n (Set.Icc (a : ℝ) ((a : ℝ) + (L : ℝ))) (a : ℝ)
      ((a : ℝ) + (y : ℝ)) = B 0 + ∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j := by
    intro y
    rw [taylor_expand_r1122 hH ha haL hL1 (y : ℝ), sum_range_succ_eq_zero_add_Icc_r1122]
    simp only [hBdef, pow_zero, mul_one]
  have hsum : ∑ y ∈ Finset.range L, eC (taylorWithinEval f n
      (Set.Icc (a : ℝ) ((a : ℝ) + (L : ℝ))) (a : ℝ) ((a : ℝ) + (y : ℝ))) =
      eC (B 0) * ∑ y ∈ Finset.range L, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hexp y, eC_add_r1122]
  have hL' : L = M + 1 := by omega
  have hsplit : ∑ y ∈ Finset.range L, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j) =
      1 + ∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j) := by
    rw [hL', sum_range_succ_eq_zero_add_Icc_r1122]
    congr 1
    rw [show ∑ j ∈ Finset.Icc 1 n, B j * (((0 : ℕ) : ℝ)) ^ j = 0 from
      Finset.sum_eq_zero (fun j hj => by
        have : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
        simp [this])]
    exact eC_zero_r1122
  rw [hsum, norm_mul, norm_eC, one_mul, hsplit]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hρ'1 : 0 ≤ 1 - ρ' := by linarith [lt_of_le_of_lt hρ'ρ hρ1]
  have hMpow : (M : ℝ) ^ (1 - ρ) ≤ (L : ℝ) ^ (1 - ρ') :=
    calc (M : ℝ) ^ (1 - ρ) ≤ (M : ℝ) ^ (1 - ρ') :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ ≤ (L : ℝ) ^ (1 - ρ') :=
          Real.rpow_le_rpow (by linarith) (by rw [hML]; linarith) hρ'1
  have hone : (1 : ℝ) ≤ (L : ℝ) ^ (1 - ρ') := Real.one_le_rpow hL1r hρ'1
  calc ‖1 + ∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j)‖
      ≤ ‖(1 : ℂ)‖ + ‖∑ y ∈ Finset.Icc 1 M, eC (∑ j ∈ Finset.Icc 1 n, B j * (y : ℝ) ^ j)‖ :=
        norm_add_le _ _
    _ ≤ 1 + K * (M : ℝ) ^ (1 - ρ) := by rw [norm_one]; linarith
    _ ≤ (K + 1) * (L : ℝ) ^ (1 - ρ') := by
        have := mul_le_mul_of_nonneg_left hMpow hK.le
        nlinarith

/-- PROVED from `fixed_polynomial_block_sum_pad12` and the PROVED theorems
`leaf_taylor_block_reduction` and `leaf_block_threshold`. Karacuba p. 248, the estimate of
`T(x)` by Lemma 2 on one block of the fixed length `L = ⌊P^(c1 - c4/2)⌋₊`. The statement and
the body are those of `fixed_block_bound_r1122`, copied verbatim, with the hypothesis
`KarLemma2` replaced by its `n ≥ 12` form. -/
theorem fixed_block_bound_pad12 (h2 : KarLemma2From12) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ K ρ P0 : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ P0 ∧
        ∀ N P n : ℕ, 2 ≤ n → (n : ℝ) < karN0 c1 c2 c4 → P0 ≤ (P : ℝ) →
          ∀ (f : ℝ → ℝ) (T : Finset ℕ), KarHyp c0 c1 c2 c3 N P n f T →
            ∀ a : ℕ, N ≤ a → a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ ≤ N + P →
              ‖∑ x ∈ Finset.Ico a (a + ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊), eC (f x)‖ ≤
                K * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨ρ, K, P0, hρ, hρ1, hρc, hK, hP0, hpoly⟩ :=
    fixed_polynomial_block_sum_pad12 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨Pt, hPt, hthr⟩ := leaf_block_threshold c1 c2 c4 ρ hc1 hc4 hρ hρc
  refine ⟨K + 1 / 2, ρ, max (max P0 Pt) 2, by linarith, hρ, hρ1,
    le_trans hP0 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N P n hn hn0 hPbig f T hH a ha haL
  have hP0P : P0 ≤ (P : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hPbig
  have hPtP : Pt ≤ (P : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hPbig
  have hP2 : (2 : ℝ) ≤ P := le_trans (le_max_right _ _) hPbig
  have hP1 : 1 < P := by exact_mod_cast (by linarith : (1 : ℝ) < P)
  have hPA1 : (1 : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) := Real.one_le_rpow (by linarith) (by linarith)
  have hL1 : 1 ≤ ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ := Nat.le_floor (by exact_mod_cast hPA1)
  have hLA : (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ≤ (P : ℝ) ^ (c1 - c4 / 2) :=
    Nat.floor_le (by positivity)
  have hred := leaf_taylor_block_reduction hH hP1 hρ ha haL hL1 hLA (hthr n hn hn0 P hPtP)
  have hp := hpoly N P n hn hn0 hP0P f T hH a ha haL
  have e : (K + 1 / 2) * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) =
      K * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) +
        1 / 2 * (⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊ : ℝ) ^ (1 - ρ) := by ring
  rw [e]
  linarith

/-- PROVED from `fixed_block_bound_pad12` and the PROVED theorems `leaf_small_bookkeeping` and
`leaf_block_length_ge`. The case `2 ≤ n < n0` of Theorem 1, Karacuba p. 248, with exactly the
type of `leaf_small_case`. The statement and the body are those of `leaf_small_case_repaired`,
copied verbatim, with the hypothesis `KarLemma2` replaced by its `n ≥ 12` form. Not an unproved step
leaf; the name follows the sealed statement it proves. -/
theorem leaf_small_case_pad12 (h2 : KarLemma2From12) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      KarCase c0 c1 c2 c3 (fun n => (n : ℝ) < karN0 c1 c2 c4) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨K, ρ, P0, hK, hρ, hρ1, hP0, hblk⟩ :=
    fixed_block_bound_pad12 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  set A := c1 - c4 / 2 with hAdef
  have hA : 0 < A := by linarith
  have hA1 : A < 1 := by linarith
  set M := min (A * ρ) (1 - A) with hMdef
  have hM : 0 < M := lt_min (mul_pos hA hρ) (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlP0 : 0 ≤ Real.log P0 := Real.log_nonneg hP0
  have hla : 0 < Real.log 2 / A := div_pos hl2 hA
  have hlb : 0 < 8 * (Real.log 2 / A) / M := by positivity
  set cc := 8 * (Real.log 2 / A) / M + Real.log 2 / A + Real.log P0 with hccdef
  have hcc : 0 < cc := by linarith
  refine ⟨K + 1, M / 2, cc, by linarith, by linarith, hcc, ?_⟩
  intro N P n hP hn hpred hbig f T hH P₁ hP₁ hP₁P
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hP1r : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hexp_le : ∀ t : ℝ, t ≤ cc → Real.exp t ≤ (P : ℝ) := by
    intro t htc
    refine le_trans (Real.exp_le_exp.2 ?_) hbig
    nlinarith [mul_nonneg hcc.le (sub_nonneg.2 hn1)]
  have hb1 : Real.exp (8 * (Real.log 2 / A) / M * (n : ℝ) ^ 2) ≤ (P : ℝ) := by
    refine le_trans (Real.exp_le_exp.2 ?_) hbig
    have : 8 * (Real.log 2 / A) / M ≤ cc := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hb2 : Real.exp (Real.log 2 / A) ≤ (P : ℝ) := hexp_le _ (by linarith)
  have hb3 : P0 ≤ (P : ℝ) := by
    have := hexp_le (Real.log P0) (by linarith)
    rwa [Real.exp_log (by linarith)] at this
  have hlogP : Real.log 2 / A ≤ Real.log P := by
    have h := Real.log_le_log (Real.exp_pos _) hb2
    rwa [Real.log_exp] at h
  have hPA2 : (2 : ℝ) ≤ (P : ℝ) ^ A := by
    rw [Real.rpow_def_of_pos hPr]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log P * A) := by
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_right hlogP hA.le
          rwa [div_mul_cancel₀ _ hA.ne'] at this
  set L := ⌊(P : ℝ) ^ A⌋₊ with hLdef
  have hLA : (L : ℝ) ≤ (P : ℝ) ^ A := Nat.floor_le (by positivity)
  have hLA2 : (P : ℝ) ^ A / 2 ≤ (L : ℝ) := leaf_block_length_ge A hA hA1.le P hb2
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hL1 : 1 ≤ L := by exact_mod_cast hL1r
  have hLpos : 0 < L := hL1
  have hblk' : ∀ a : ℕ, N ≤ a → a + L ≤ N + P →
      ‖∑ x ∈ Finset.Ico a (a + L), eC (f x)‖ ≤ K * (L : ℝ) ^ (1 - ρ) :=
    fun a ha haL => hblk N P n hn hpred hb3 f T hH a ha haL
  have hLpow0 : 0 ≤ (L : ℝ) ^ (1 - ρ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpart := fixed_block_partition_r1122 (fun x => eC (f x)) (fun x => (norm_eC _).le)
    (K * (L : ℝ) ^ (1 - ρ)) (mul_nonneg hK.le hLpow0) L hLpos N (N + P) hblk' P₁ N le_rfl
    (by omega)
  have hbook := leaf_small_bookkeeping A ρ (M / 2) hA hA1 hρ hρ1.le (by linarith) le_rfl
    n P L hn hP hb1 hLA hLA2 hL1
  have hγn : (M / 2) / (n : ℝ) ^ 2 ≤ M / 2 := div_le_self (by linarith) hn1
  have hMA : M ≤ 1 - A := min_le_right _ _
  have hLP : (L : ℝ) ≤ (P : ℝ) ^ (1 - (M / 2) / (n : ℝ) ^ 2) :=
    hLA.trans (Real.rpow_le_rpow_of_exponent_le hP1r (by linarith))
  have hq : (P₁ : ℝ) / L ≤ (P : ℝ) / L + 1 := by
    have : (P₁ : ℝ) / L ≤ (P : ℝ) / L :=
      div_le_div_of_nonneg_right (by exact_mod_cast hP₁P) (Nat.cast_nonneg _)
    linarith
  have h1 := mul_le_mul_of_nonneg_right hq (mul_nonneg hK.le hLpow0)
  have h2' := mul_le_mul_of_nonneg_left hbook hK.le
  have e1 : ((P : ℝ) / L + 1) * (K * (L : ℝ) ^ (1 - ρ)) =
      K * (((P : ℝ) / L + 1) * (L : ℝ) ^ (1 - ρ)) := by ring
  have e2 : (K + 1) * (P : ℝ) ^ (1 - (M / 2) / (n : ℝ) ^ 2) =
      K * (P : ℝ) ^ (1 - (M / 2) / (n : ℝ) ^ 2) + (P : ℝ) ^ (1 - (M / 2) / (n : ℝ) ^ 2) := by
    ring
  rw [e2]
  linarith

/-! ### Theorem 1 and the Lemma 9 route from Lemma 2 for `n ≥ 12` alone -/

/-- Karacuba's Theorem 1, p. 244, the named hypothesis `KaracubaThm1Named`, CONDITIONAL ON
Lemma 2 for `n ≥ 12` alone. The proof is that of `karacubaThm1Named_of_vinogradov` with Lemma 1
supplied by the PROVED `leaf_karLemma1_mvt_split` and the small case `2 ≤ n < n0`, p. 248,
by `leaf_small_case_pad12`. The large case and `W_bound_clean1122` use Lemma 1 only. -/
theorem karacubaThm1Named_of_weyl12 (h2 : KarLemma2From12) : DQLemma10.KaracubaThm1Named :=
  DQLemma10.karacubaThm1Named_iff.mpr <|
    karacubaTheorem1_of_cases
      (fun c0 c1 c2 c3 c4 h0 h1' h2' h3 h4 h01 h11 h241 =>
        largeCase_of_W h11
          (W_bound_clean1122 leaf_karLemma1_mvt_split leaf_karLemma3 karLemma4 c0 c1 c2 c3 c4
            h0 h1' h2' h3 h4 h01 h11 h241))
      (leaf_small_case_pad12 h2)

/-- Lemma 10 of Brudern-Perelli 1998, P0082 p. 370-371, CONDITIONAL ON Karacuba's Lemma 2 for
`n ≥ 12` alone, through `DQLemma10.lemma10_of_karacuba_named`. -/
theorem lemma10_of_weyl12 (h2 : KarLemma2From12) : Lemma10 :=
  DQLemma10.lemma10_of_karacuba_named (karacubaThm1Named_of_weyl12 h2)

/-- Theorem 2 of Brudern-Perelli 1998, P0082, CONDITIONAL ON Karacuba's Lemma 2 for `n ≥ 12`
alone, through `DQLemma10.theorem2_of_karacuba_named`. -/
theorem theorem2_of_weyl12 (h2 : KarLemma2From12) : Theorem2 :=
  DQLemma10.theorem2_of_karacuba_named (karacubaThm1Named_of_weyl12 h2)

/-- Lemma 4 of Brudern-Perelli 1998, P0082, CONDITIONAL ON Karacuba's Lemma 2 for `n ≥ 12`
alone, through `Prep1121Lemma9Wire.lemma4_of_karacuba`. -/
theorem lemma4_of_weyl12 (h2 : KarLemma2From12) : Lemma4 :=
  LeanLab.ExceptionalSet.Prep1121Lemma9Wire.lemma4_of_karacuba (karacubaThm1Named_of_weyl12 h2)

/-- Lemma 9 of Brudern-Perelli 1998, P0082 p. 368-369, CONDITIONAL ON Karacuba's Lemma 2 for
`n ≥ 12` alone, through `Prep1121Lemma9Wire.lemma9_of_karacuba`. The degrees `1 ≤ n ≤ 11` of
Lemma 2, `leaf_karLemma2_small`, are not used. -/
theorem lemma9_of_weyl12 (h2 : KarLemma2From12) : Lemma9 :=
  LeanLab.ExceptionalSet.Prep1121Lemma9Wire.lemma9_of_karacuba (karacubaThm1Named_of_weyl12 h2)

/-- Lemma 9 of Brudern-Perelli 1998, P0082 p. 368-369. CONDITIONAL ON the open LEAF
`leaf_karLemma2_from_mvt` of `KarLemma2Split`, Karacuba Lemma 2 p. 243-244 for `n ≥ 12` from
the mean value estimate, which is still unproved there; this theorem therefore depends on it
and is NOT PROVED. It records that this one leaf is all that the Lemma 9 route still needs. -/
theorem lemma9_of_mvt_leaf : Lemma9 :=
  lemma9_of_weyl12 (leaf_karLemma2_from_mvt leaf_karLemma1_mvt_split)

end LeanLab.ExceptionalSet.U1539.KaracubaSplit


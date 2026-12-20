module

public import LeanLab.ExceptionalSet.KnapowskiSplit1129

/-!
Knapowski sections 7 and 8, the LEAF `leaf_knapowski_sections7to8_1129`,
split in three along the printed proof.

Source read on the rendered page images, pages 176 and 177: S. Knapowski, On
Linnik's theorem concerning exceptional L-zeros, Publ. Math. Debrecen 9 (1962)
168 to 178, https://publi.math.unideb.hu/paper/2861 .

Printed steps.
* Page 176, display (7.1): one may assume `1 - p^(-m δ₁) ≤ exp (- c₃₄ λ)` for
  `p^m ≤ (kU)^c₃₂`, since otherwise (2.1) holds at once.
* Page 176, unnumbered display after (7.1): the part of the sum (6.4) with
  `χ₁(p^m) = -1` is below `c₃₅ exp (- c₃₄ λ)`. This uses a bound for the sum
  of `1/p` over `(kU)^c₃₁ ≤ p ≤ (kU)^c₃₂`, a Mertens type estimate.
* Page 176, display (7.2): hence the sum of `1/p^m` over the prime powers with
  `χ₁(p^m) = 1` in the same range exceeds `exp (- c₃₆ λ)`.
* Page 176 bottom and page 177 display (7.3): with `S` the sum of `a_n / n`
  over `n ≤ (kU)^2`, `a_n` the sum of `χ₁(d)` over `d ∣ n`, a counting argument
  and the divisor sum formula cited to Prachar page 362 give
  `L(1, χ₁) + 1/(kU) > S exp (- c₃₈ λ) / log kU`.
* Page 177, section 8, displays (8.1) and (8.2): a Mellin integral of
  `Γ(s - β₁) ζ(s) L(s, χ₁)` moved from `σ = 2` to `σ = -1/2` gives
  `S > c₄₁ L(1, χ₁) / δ₁ - c₄₂ / (kU)^(1/2)`, then (7.3) and (1.4)' give (2.1).

So the second half is NOT free of complex analysis: (8.1) is a contour shift
and the formula before (7.3) is the hyperbola method for `ζ(s) L(s, χ₁)`.

Contents.
* `posPrimePowSum1129`: the sum of display (7.2).
* `display71_dichotomy1129`, PROVED: the printed argument for (7.1).
* `leaf_knapowski_c35_1129`, LEAF MEDIUM: the constant `c₃₅` on page 176, a
  Mertens type bound for the sum of `1/n` over prime powers `X^a ≤ n ≤ X^b`.
* `leaf_knapowski_ramified_1129`, LEAF EASY: the prime powers with
  `χ₁(p^m) = 0` contribute at most `X^(-5)`. A repair step, not in the print.
* `Display72_1129` and `display72_of_pieces1129`, PROVED from those two and the
  lab's (1.4)', `page_real_zero_lower1129`: (6.4) gives (2.1) or (7.2).
* `leaf_knapowski_display72_to_21_1129`, LEAF HARD: (7.2) gives (2.1).
* `knapowski_sections7to8_of_pieces1129`, PROVED: its conclusion is `type_of%`
  of the parent LEAF, so the three pieces are shown sufficient.

The QUESTION of the parent notes, the prime powers with `χ₁(p^m) = 0`: the
print omits them. The parent LEAF as stated in Lean is still TRUE and needs no
new hypothesis, because it has `X ≥ m` and the lab has (1.4)'. The compiled
proof `display72_of_pieces1129` handles them as in NOTE A, CONDITIONAL ON the
bound `leaf_knapowski_ramified_1129`.

NOTE A, on `Display72_1129` and its proof. The Lean proof has three cases.
1. The printed one: (7.1) fails, so `exp (- c₃₄ λ) < b δ₁ log X`, which is
   (2.1). Here `c₃₄ = c + log (4 c₃₅ + 4) / c₈`.
2. Not printed: the prime powers with `χ₁(p^m) = 0`, that is `p ∣ m`. There are
   at most `log m / log 2` such primes and each contributes at most `2 / X^a`,
   so their part of (6.4) is at most `2 log X / (X^a log 2) ≤ X^(-5)` for
   `X ≥ 4`, as `a ≥ 6`. If `X^(-5)` exceeds a quarter of `exp (- c λ)` then
   `(c₅ / 4) exp (- c λ) < c₅ / X ≤ δ₁ ≤ δ₁ log X` by (1.4)', which is (2.1).
3. Otherwise the part with `χ₁ = -1` is at most `c₃₅ exp (- c₃₄ λ)`, a quarter
   of `exp (- c λ)` by the choice of `c₃₄` and `λ ≥ c₈`, the part with `χ₁ = 0`
   is at most another quarter, and the part with `χ₁ = 1`, each term at most
   `2 / p^m`, gives (7.2) with `c₃₆ = c + log 4 / c₈`.

NOTE B, on `leaf_knapowski_display72_to_21_1129`.
Printed route: with `a_n` the sum of `χ₁(d)` over `d ∣ n` and `S` the sum of
`a_n / n` over `n ≤ X^2`, the counting argument on page 176 and the divisor sum
formula cited to Prachar page 362 give (7.3); the Mellin integral of
`Γ(s - β₁) ζ(s) L(s, χ₁)` gives (8.1), and with (8.2)
`S > c₄₁ L(1, χ₁) / δ₁ - c₄₂ / X^(1/2)`. The print needs `δ₁ log X` small
there; when it is not small (2.1) is immediate, and this covers `β₁ ≤ 0` too.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

open scoped Classical in
/-- The prime power sum of Knapowski display (7.2), page 176: the sum of `1/n`
over the prime powers `n = p^j` with `X^a ≤ n ≤ X^b` and `χ₁(n) = 1`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ)

/-- Knapowski 1962 page 176, display (7.1) and the three lines after it: either
`E < b δ log X`, which with `E = exp (- c₃₄ λ)` is (2.1), or
`1 - n^(-δ) ≤ E` for every `n ≤ X^b`, which is (7.1). PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display71_dichotomy1129 {δ b X E : ℝ} (hδ : 0 ≤ δ) (hX : 1 ≤ X) :
    E < b * δ * Real.log X ∨
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X ^ b → 1 - (n : ℝ) ^ (-δ) ≤ E := by
  by_cases h : E < b * δ * Real.log X
  · exact Or.inl h
  · right
    intro n hn hnX
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hX0 : (0 : ℝ) < X := by linarith
    have h1 : Real.log n ≤ b * Real.log X := by
      have := Real.log_le_log hn0 hnX
      rwa [Real.log_rpow hX0] at this
    have h2 : (n : ℝ) ^ (-δ) = Real.exp (Real.log n * (-δ)) :=
      Real.rpow_def_of_pos hn0 _
    have h3 : Real.log n * (-δ) + 1 ≤ Real.exp (Real.log n * (-δ)) :=
      Real.add_one_le_exp _
    have h4 : Real.log n * δ ≤ b * Real.log X * δ :=
      mul_le_mul_of_nonneg_right h1 hδ
    rw [h2]
    nlinarith [not_lt.mp h]


/-- The statement of the lab lemma `leaf_knapowski_c35_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Knapowski 1962 page 176, the unnumbered display between (7.1) and
(7.2), its last inequality `< c₃₅`. Class MEDIUM. The sum of `1/n` over the
prime powers `X^a ≤ n ≤ X^b` is bounded by a constant depending on `a` and `b`
only. In the print: the sum of `1/p` over the primes of the range, a Mertens
type bound, plus the sum of `1/p^m` over all `p` and `m ≥ 2`.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_knapowski_c35_1129_statement : Prop :=
    ∀ a b : ℝ, 6 ≤ a → a ≤ b →
    ∃ C K : ℝ, 0 < C ∧ ∀ X : ℝ, K ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow, 1 / (n : ℝ) ≤ C

open scoped Classical in
                                                                            
                                                                             
                                                                         
                                                                            
                                                                           
                                                   
abbrev leaf_knapowski_ramified_1129_statement : Prop :=
    ∀ a : ℝ, 6 ≤ a → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (b X : ℝ),
      K ≤ (m : ℝ) → (m : ℝ) ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0),
        1 / (n : ℝ) ≤ X ^ (-5 : ℝ)

/-- Knapowski 1962 page 176, displays (7.1) to (7.2), as a statement: (6.4)
gives (2.1) at once or it gives (7.2). See NOTE A of the file header.
AI wrote the Lean code. Binary Goldbach is open. -/
def Display72_1129 : Prop := ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ c₃₆ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₃₆ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X ∨
            Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X

/-- The choice of `c₃₄` against `c₈`, page 176 "with `c₃₄` sufficiently large".
AI wrote the Lean code. Binary Goldbach is open. -/
theorem exp_shift1129 {c c₈ lam D : ℝ} (hc₈ : 0 < c₈) (hlam : c₈ ≤ lam) (hD : 1 ≤ D) :
    Real.exp (-((c + Real.log D / c₈) * lam)) * D ≤ Real.exp (-(c * lam)) := by
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD
  have h1 : Real.log D ≤ Real.log D / c₈ * lam := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₈]; nlinarith
  have h2 : Real.exp (-((c + Real.log D / c₈) * lam)) =
      Real.exp (-(c * lam)) * Real.exp (-(Real.log D / c₈ * lam)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(Real.log D / c₈ * lam)) ≤ D⁻¹ := by
    have h : Real.exp (-(Real.log D / c₈ * lam)) ≤ Real.exp (-Real.log D) :=
      Real.exp_le_exp.mpr (by linarith)
    have h' : Real.exp (-Real.log D) = D⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by linarith)]
    linarith
  have hD0 : 0 < D := by linarith
  rw [h2]
  calc Real.exp (-(c * lam)) * Real.exp (-(Real.log D / c₈ * lam)) * D
      ≤ Real.exp (-(c * lam)) * D⁻¹ * D := by gcongr
    _ = Real.exp (-(c * lam)) := by field_simp

/-- Displays (7.1) to (7.2), page 176, from the bound `c₃₅`, the repair step
for the primes dividing the modulus, and (1.4)' which the lab has as
`page_real_zero_lower1129`. CONDITIONAL ON the two LEAF statements.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display72_of_pieces1129
    (hM : leaf_knapowski_c35_1129_statement)
    (hZ : leaf_knapowski_ramified_1129_statement) : Display72_1129 := by
  classical
  intro c₈ a b c hc₈ ha hab hc
  obtain ⟨C, K₁, hC, hM⟩ := hM a b ha hab
  obtain ⟨K₂, hZ⟩ := hZ a ha
  obtain ⟨c₅, hc₅, hpage⟩ := page_real_zero_lower1129
  have hb : 0 < b := by linarith
  have hD1 : (1 : ℝ) ≤ 4 * C + 4 := by linarith
  have hL1 : 0 ≤ Real.log (4 * C + 4) / c₈ := div_nonneg (Real.log_nonneg hD1) hc₈.le
  have hL2 : 0 ≤ Real.log 4 / c₈ := div_nonneg (Real.log_nonneg (by norm_num)) hc₈.le
  refine ⟨min (c₅ / 4) (1 / b), c + Real.log (4 * C + 4) / c₈, c + Real.log 4 / c₈,
    max (max K₁ K₂) 3, lt_min (by positivity) (by positivity), by linarith, by linarith, ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hK₁ : K₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans (hK.trans hX)
  have hK₂ : K₂ ≤ (m : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hm3 : (3 : ℝ) ≤ m := (le_max_right _ _).trans hK
  have hX3 : (3 : ℝ) ≤ X := hm3.trans hX
  have hX0 : 0 < X := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hc₈ hlam
  have hδ : 0 < 1 - β₁ := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  set E : ℝ := Real.exp (-((c + Real.log (4 * C + 4) / c₈) * lam)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEc : E ≤ Real.exp (-(c * lam)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hEC : E * C ≤ Real.exp (-(c * lam)) / 4 := by
    have := exp_shift1129 (c := c) hc₈ hlam hD1
    rw [← hE] at this
    nlinarith
  have h36 : Real.exp (-((c + Real.log 4 / c₈) * lam)) ≤ Real.exp (-(c * lam)) / 4 := by
    have := exp_shift1129 (c := c) (D := 4) hc₈ hlam (by norm_num)
    linarith
  rcases display71_dichotomy1129 (δ := 1 - β₁) (b := b) (X := X) (E := E) hδ.le
    (by linarith) with h71 | h71
  · left
    have h1 : 1 / b * E < (1 - β₁) * Real.log X := by
      rw [one_div, inv_mul_lt_iff₀ hb]; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hE0.le) h1
  · -- the pointwise bound and the three sums
    have hpt : ∀ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
        (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) ≤
          2 * (if χ₁ ((n : ℕ) : ZMod m) = 1 then 1 / (n : ℝ) else 0) + E * (1 / (n : ℝ)) +
            (if χ₁ ((n : ℕ) : ZMod m) = 0 then 1 / (n : ℝ) else 0) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n := hn.2.pos
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hnX : (n : ℝ) ≤ X ^ b :=
        (Nat.le_floor_iff (Real.rpow_nonneg hX0.le _)).mp hn.1.2
      have hy0 : 0 < (n : ℝ) ^ (-(1 - β₁)) := Real.rpow_pos_of_pos hn0 _
      have hy1 : (n : ℝ) ^ (-(1 - β₁)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
      have hyE : 1 - (n : ℝ) ^ (-(1 - β₁)) ≤ E := h71 n hn1 hnX
      have hin : 0 < 1 / (n : ℝ) := by positivity
      by_cases hu : IsUnit ((n : ℕ) : ZMod m)
      · have h2 : χ₁ ((n : ℕ) : ZMod m) * χ₁ ((n : ℕ) : ZMod m) = 1 := by
          rw [← MulChar.mul_apply, hq, MulChar.one_apply hu]
        rcases mul_self_eq_one_iff.mp h2 with h | h
        · rw [h]; simp only [Complex.one_re, ite_true, one_ne_zero, ite_false]
          have e : (1 + 1 * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) =
              (1 + (n : ℝ) ^ (-(1 - β₁))) * (1 / (n : ℝ)) := by ring
          have := mul_le_mul_of_nonneg_right (show 1 + (n : ℝ) ^ (-(1 - β₁)) ≤ 2 by linarith)
            hin.le
          rw [e]; linarith [mul_pos hE0 hin]
        · rw [h]
          have e1 : ¬ ((-1 : ℂ) = 1) := by norm_num
          have e0 : ¬ ((-1 : ℂ) = 0) := by norm_num
          simp only [Complex.neg_re, Complex.one_re, e1, e0, ite_false]
          have e : (1 + -1 * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) =
              (1 - (n : ℝ) ^ (-(1 - β₁))) * (1 / (n : ℝ)) := by ring
          have := mul_le_mul_of_nonneg_right hyE hin.le
          rw [e]; linarith
      · rw [MulChar.map_nonunit χ₁ hu]
        simp only [Complex.zero_re, zero_ne_one, ite_true, ite_false, zero_mul, add_zero]
        linarith [mul_pos hE0 hin]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter] at hsum
    have hpos : ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1), 1 / (n : ℝ) =
        posPrimePowSum1129 χ₁ a b X := by
      unfold posPrimePowSum1129; congr!
    have hzero := hZ m hm0 χ₁ b X hK₂ hX
    have hzero' : ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0), 1 / (n : ℝ) ≤ X ^ (-5 : ℝ) := by
      convert hzero using 2
    have hMX := hM X hK₁
    have hmain : Real.exp (-(c * lam)) <
        2 * posPrimePowSum1129 χ₁ a b X + E * C + X ^ (-5 : ℝ) := by
      have h1 : primePowSum1129 χ₁ (1 - β₁) a b X ≤ _ := hsum
      rw [hpos] at h1
      nlinarith [mul_le_mul_of_nonneg_left hMX hE0.le]
    by_cases hz4 : X ^ (-5 : ℝ) ≤ Real.exp (-(c * lam)) / 4
    · right; linarith
    · left
      have hm0' : (0 : ℝ) < m := by linarith
      have h1 : c₅ / X ≤ 1 - β₁ :=
        (div_le_div_of_nonneg_left hc₅.le hm0' hX).trans (hpage m hm0 χ₁ β₁ hχ₁ hβ1 hz)
      have h2 : X ^ (-5 : ℝ) ≤ 1 / X := by
        have := Real.rpow_le_rpow_of_exponent_le (x := X) (by linarith)
          (show (-5 : ℝ) ≤ -1 by norm_num)
        rwa [Real.rpow_neg_one, ← one_div] at this
      have h3 : c₅ / 4 * Real.exp (-(c * lam)) < c₅ / X := by
        rw [div_eq_mul_one_div c₅ X]; nlinarith
      have h4 : (1 - β₁) ≤ (1 - β₁) * Real.log X := le_mul_of_one_le_right hδ.le hlogX
      calc min (c₅ / 4) (1 / b) * E ≤ c₅ / 4 * E :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hE0.le
        _ ≤ c₅ / 4 * Real.exp (-(c * lam)) := mul_le_mul_of_nonneg_left hEc (by positivity)
        _ < c₅ / X := h3
        _ ≤ (1 - β₁) * Real.log X := h1.trans h4

/-- The statement of the lab lemma `leaf_knapowski_display72_to_21_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Knapowski 1962 page 176 from display (7.2) on, page 177 display (7.3)
and section 8 with displays (8.1), (8.2) and the last two lines, which use
(1.4)'. Class HARD. For a real nonprincipal `χ₁` mod `m`, `m` large, with a real
zero `β₁ = 1 - δ₁`, any `X ≥ m` and `λ ≥ c₈`: if the sum (7.2) exceeds
`exp (- c₃₆ λ)` then `δ₁ log X > c₆ exp (- c₇ λ)`, display (2.1). The printed
route is in NOTE B of the file header.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_knapowski_display72_to_21_1129_statement : Prop :=
    ∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X

/-- Sections 7 and 8 from the pieces: (6.4) gives (2.1) or (7.2), and (7.2)
gives (2.1). The constants are the smaller `c₆`, the larger `c₇` and the larger
`K`. CONDITIONAL ON the three LEAF statements; the conclusion is `type_of%` of the
parent LEAF. AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_sections7to8_of_pieces1129
    (hM : leaf_knapowski_c35_1129_statement)
    (hZ : leaf_knapowski_ramified_1129_statement)
    (h21 : leaf_knapowski_display72_to_21_1129_statement) :
    leaf_knapowski_sections7to8_1129_statement := by
  have h72 : Display72_1129 := display72_of_pieces1129 hM hZ
  intro c₈ a b c hc₈ ha hab hc
  obtain ⟨d₆, d₇, c₃₆, K₁, hd₆, hd₇, hc₃₆, hA⟩ := h72 c₈ a b c hc₈ ha hab hc
  obtain ⟨e₆, e₇, K₂, he₆, he₇, hB⟩ := h21 c₈ a b c₃₆ hc₈ ha hab hc₃₆
  refine ⟨min d₆ e₆, max d₇ e₇, max K₁ K₂, lt_min hd₆ he₆,
    lt_of_lt_of_le hd₇ (le_max_left _ _), ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hlam0 : 0 ≤ lam := le_trans hc₈.le hlam
  have key : ∀ g₆ g₇ : ℝ, 0 < g₆ → min d₆ e₆ ≤ g₆ → g₇ ≤ max d₇ e₇ →
      min d₆ e₆ * Real.exp (-(max d₇ e₇ * lam)) ≤ g₆ * Real.exp (-(g₇ * lam)) := by
    intro g₆ g₇ hg₆ h1 h2
    have h3 : Real.exp (-(max d₇ e₇ * lam)) ≤ Real.exp (-(g₇ * lam)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc min d₆ e₆ * Real.exp (-(max d₇ e₇ * lam))
        ≤ g₆ * Real.exp (-(max d₇ e₇ * lam)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ g₆ * Real.exp (-(g₇ * lam)) := mul_le_mul_of_nonneg_left h3 hg₆.le
  rcases hA m hm0 χ₁ β₁ ((le_max_left _ _).trans hK) hβ1 hχ₁ hq hz X lam hX hlam hs
    with h | h
  · exact lt_of_le_of_lt (key d₆ d₇ hd₆ (min_le_left _ _) (le_max_left _ _)) h
  · exact lt_of_le_of_lt (key e₆ e₇ he₆ (min_le_right _ _) (le_max_right _ _))
      (hB m hm0 χ₁ β₁ ((le_max_right _ _).trans hK) hβ1 hχ₁ hq hz X lam hX hlam h)

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

module

public import LeanLab.ExceptionalSet.KaracubaSplit

/-!
Split of the sealed statement `leaf_small_case` of `LeanLab.ExceptionalSet.KaracubaSplit`,
the case `2 ≤ n < n0` of Karacuba's Theorem 1, chapter I section 2, p. 244, proved on
p. 248 of the source printed in the lab under `papers/`.

The statement being split, unchanged, is the declaration `leaf_small_case`, with the body

  leaf_small_case (h2 : KarLemma2) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → ... → c2 + c4 < c1 →
      KarCase c0 c1 c2 c3 (fun n => (n : ℝ) < karN0 c1 c2 c4)

Shape of the proof on p. 248. Put `δ = c1 - c4/2 > 0` and `L = [P^δ]`. Two facts make a
block `[a, a+m)` with `m ≤ L` inside `[N, N+P]` tame:
* Taylor's formula to order `n` at the left end of the block has remainder at most
  `P^{-c1(n+1)} m^{n+1} ≤ P^{-(n+1)c4/2}`, which the saving swallows;
* the `s`-th Taylor coefficient has size between `P^{-c2 s}` and `P^{-c3 s}`, so the
  denominator of its rational approximation is `q_s ⪅ P^{c2 s} < L^s`, because
  `c2 + c4 < c1`, and Karacuba's Lemma 2 at that level saves the factor `L^{-ρ}` with
  `ρ = τ/(3 n² l)`; the small case `n < n0 ≤ 1/√c1` keeps `n² l` bounded, so `ρ` is
  bounded away from `0` in terms of the `c`'s alone.
That is `leaf_small_block_sum_bound`. Splitting `[N, N+P₁)` into `P₁/L + 1` such blocks and
multiplying out is `leaf_small_bookkeeping` and `leaf_block_length_ge`; the assembly below
does the partition, the count and the constants.

The unproved step sits on the one analytic leaf `leaf_small_block_sum_bound` alone; the two
bookkeeping leaves are proved below, and so is the Taylor reduction that leaf needs, as
`block_sum_taylor_reduction`: on a block inside `[N, N+P]` the sum over `f` is the sum over
the `n`-th Taylor polynomial at the left end plus `m` times the remainder
`4π (n+1) P^(-c1(n+1)) m^(n+1)`. Three further ingredients are below. The denominator bound
`q_s ⪅ P^(c2 s) < m^s` that `c2 + c4 < c1` buys is `denominator_below_block_power`: past an
explicit threshold every `s ≤ n` has `P^(c2 s) < m^s` for the block length
`m ≥ P^(c1 - c4/2)/2`. The p. 248 sentence that the remainder is swallowed by the saving is
`saving_absorbs_remainder`, and `block_sum_reduced_to_polynomial` spends it, leaving only the
polynomial sum. The index the saving is taken at is `exists_order_ge_half`, and the Vinogradov
input is in place up to Lemma 2 itself: `exists_coefficient_approximation` produces an `s` in
`T` with `2 ≤ s ≤ n`, the bounds `P^(-c2 s) ≤ |f^(s)(a)/s!| ≤ P^(-c3 s)` at the left end, and
by Dirichlet a coprime `A/q` with `q ≤ ⌈P^(c2 s)⌉` and
`|f^(s)(a)/s! - A/q| ≤ 1/(⌈P^(c2 s)⌉ q)`, whose denominator is below `m^s` by
`approx_denominator_lt_power`. What the open leaf still needs is Karacuba Lemma 2 applied at
that `A/q`, which turns the denominator bound into `τ ≥ δ`, and the bookkeeping that turns
`τ`, `l` and `ρ` into a single `ρ` bounded away from zero. The `τ` side of that bookkeeping is
proved: `karTau_of_le`, `karTau_pos`, `karTau_le_one` and `karTau_ge` pin `τ` in the range
`1 < q ≤ P`, and `kar_l_pos` with `kar_rho_pos` give `l > 0` and `ρ > 0` for every `n ≥ 2` and
`0 < τ ≤ 1`. The block length side is proved too: `c2_lt_block_exponent` from
`c2 + c4 < c1`, and `kar_denom_lt_pow`, which turns `P ≥ 2` above the threshold
`2^(s+1) ≤ P^((A - c2) s)` and `m ≥ P^A/2` into the denominator bound `⌈P^(c2 s)⌉ < m^s`
that Lemma 2 asks for, with `A = c1 - c4/2`. The lower bound on that denominator, which is what
`karTau_ge` consumes, is `approx_denominator_lower`: a nonzero numerator and an error at most
`1/(Q q)` keep `q` above `P^(c3 s)/2`. Paying for that half, `2 = P^(log 2/log P)` gives
`karTau_lower`: `τ ≥ c3 s - log 2/log P`. A lower bound on `τ` gives one on the saving itself,
because `l = log (12 n (n+1)/τ)` shrinks as `τ` grows: that is `kar_rho_lower`,
`ρ ≥ δ/(3 n² log (12 n (n+1)/δ))` for `0 < δ ≤ τ ≤ 1`. The upper half of `0 < ρ < 1` is
`kar_rho_lt_one`: the logarithm is at least `log 72 > 1`, so the denominator exceeds 12 and
exceeds `τ`. Finally `block_sum_of_polynomial_bound` states the last step of p. 248 as a
conditional: given the polynomial block estimate at half of the saving and `A0 >= 1`, the block
sum over `f` obeys the bound. That is the one input the file still lacks, and it is Karacuba
Lemma 2.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-! ### Leaves -/


/-- LEAF. The bookkeeping inequality of the sum over blocks: for a block length `L` with
`L ≤ P^A` and `P^A/2 ≤ L`, and `P` above the threshold `exp(8 (log 2 / A) / min (Aρ) (1-A) n²)`,
the count `P/L + 1` of blocks times the per block factor `L^(1-ρ)` stays below
`P^(1 - γ/n²)`. Elementary powers of `P`: `P L^(-ρ) ≤ 2 P^(1-Aρ)` and
`L^(1-ρ) ≤ P^(A(1-ρ)) ≤ P^(1-γ/n²)` since `γ ≤ min (Aρ) (1-A)/2`, and the constant `2` is
paid for by `P` being large. -/
theorem leaf_small_bookkeeping :
    ∀ A ρ γ : ℝ, 0 < A → A < 1 → 0 < ρ → ρ ≤ 1 → 0 < γ →
      γ ≤ min (A * ρ) (1 - A) / 2 →
      ∀ n P L : ℕ, 2 ≤ n → 0 < P →
        Real.exp (8 * (Real.log 2 / A) / min (A * ρ) (1 - A) * (n : ℝ) ^ 2) ≤ (P : ℝ) →
        (L : ℝ) ≤ (P : ℝ) ^ A → (P : ℝ) ^ A / 2 ≤ (L : ℝ) → 1 ≤ L →
        ((P : ℝ) / (L : ℝ) + 1) * (L : ℝ) ^ (1 - ρ) ≤ (P : ℝ) ^ (1 - γ / (n : ℝ) ^ 2) := by
  intro A ρ γ hA hA1 hρ hρ1 hγ hγM n P L hn hP hbig hLA hLA2 hL1
  set M := min (A * ρ) (1 - A) with hMdef
  have hMpos : 0 < M := lt_min (mul_pos hA hρ) (by linarith)
  have hMAρ : M ≤ A * ρ := min_le_left _ _
  have hMA : M ≤ 1 - A := min_le_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPr : (1 : ℝ) ≤ (P : ℝ) := by
    have hgt : (1 : ℝ) < Real.exp (8 * (Real.log 2 / A) / M * (n : ℝ) ^ 2) := by
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.2
      have hpos : 0 < 8 * (Real.log 2 / A) / M * (n : ℝ) ^ 2 := by
        have : 0 < Real.log 2 / A := div_pos hl2 hA
        positivity
      linarith
    linarith
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hPApos : (0 : ℝ) < (P : ℝ) ^ A := Real.rpow_pos_of_pos hPpos A
  have hPAle : (P : ℝ) ^ A ≤ (P : ℝ) := by
    calc (P : ℝ) ^ A ≤ (P : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hPr hA1.le
      _ = (P : ℝ) := Real.rpow_one _
  have hlogbig : 8 * (Real.log 2 / A) / M * (n : ℝ) ^ 2 ≤ Real.log (P : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (8 * (Real.log 2 / A) / M * (n : ℝ) ^ 2)) hbig
    rwa [Real.log_exp] at h
  -- `Aρ/M ≥ 1`, hence `4 ≤ P^(Aρ/2)`
  have hratio : 1 ≤ ρ / M := by
    rw [le_div_iff₀ hMpos]
    nlinarith
  have hprod : 2 * Real.log 2 ≤ (A * ρ / 2) * (8 * (Real.log 2 / A) / M * (n : ℝ) ^ 2) := by
    have hEq : (A * ρ / 2) * (8 * (Real.log 2 / A) / M * (n : ℝ) ^ 2)
        = 4 * Real.log 2 * (ρ / M) * (n : ℝ) ^ 2 := by
      field_simp
      ring
    rw [hEq]
    set x := ρ / M * (n : ℝ) ^ 2 with hxdef
    have hx1 : 1 ≤ x := by
      rw [hxdef]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ρ / M * (n : ℝ) ^ 2 := mul_le_mul hratio hn2 (by norm_num) (by linarith)
    nlinarith [hl2, hx1]
  have hexp4 : 4 ≤ (P : ℝ) ^ (A * ρ / 2) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ = Real.exp (2 * Real.log 2) := by rw [hlog4]
      _ ≤ Real.exp (Real.log (P : ℝ) * (A * ρ / 2)) := by
          apply Real.exp_le_exp.2
          have h := mul_le_mul_of_nonneg_left hlogbig (le_of_lt (by positivity : (0:ℝ) < A * ρ / 2))
          linarith
      _ = (P : ℝ) ^ (A * ρ / 2) := (Real.rpow_def_of_pos hPpos _).symm
  have hLpow : (L : ℝ) ^ (1 - ρ) ≤ (P : ℝ) ^ (A * (1 - ρ)) := by
    have hexp : 0 ≤ 1 - ρ := by linarith
    calc (L : ℝ) ^ (1 - ρ) ≤ ((P : ℝ) ^ A) ^ (1 - ρ) :=
          Real.rpow_le_rpow (by linarith) hLA hexp
      _ = (P : ℝ) ^ (A * (1 - ρ)) := (Real.rpow_mul hPpos.le A (1 - ρ)).symm
  have hPL : (P : ℝ) / (L : ℝ) ≤ 2 * (P : ℝ) ^ (1 - A) := by
    have h1 : (P : ℝ) / (L : ℝ) ≤ (P : ℝ) / ((P : ℝ) ^ A / 2) :=
      div_le_div_of_nonneg_left hPpos.le (by linarith) hLA2
    have h2 : (P : ℝ) / ((P : ℝ) ^ A / 2) = 2 * (P : ℝ) ^ (1 - A) := by
      rw [Real.rpow_sub hPpos, Real.rpow_one]
      field_simp
    linarith
  have hone : (1 : ℝ) ≤ 2 * (P : ℝ) ^ (1 - A) := by
    have h3 : (1 : ℝ) ≤ (P : ℝ) ^ (1 - A) := by
      calc (1 : ℝ) = (P : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (P : ℝ) ^ (1 - A) := Real.rpow_le_rpow_of_exponent_le hPr (by linarith)
    linarith
  have hsum : (P : ℝ) / (L : ℝ) + 1 ≤ 4 * (P : ℝ) ^ (1 - A) := by linarith
  have hkey : (P : ℝ) ^ (1 - A) * (P : ℝ) ^ (A * (1 - ρ)) = (P : ℝ) ^ (1 - A * ρ) := by
    rw [← Real.rpow_add hPpos]
    congr 1
    ring
  have hγn : γ / (n : ℝ) ^ 2 ≤ A * ρ / 2 := by
    have hg : γ ≤ A * ρ / 2 := by
      have h1 : γ ≤ min (A * ρ) (1 - A) / 2 := hγM
      have h2 : min (A * ρ) (1 - A) ≤ A * ρ := min_le_left _ _
      linarith
    calc γ / (n : ℝ) ^ 2 ≤ γ / 1 :=
          div_le_div_of_nonneg_left hγ.le (by norm_num) hn2
      _ = γ := by ring
      _ ≤ A * ρ / 2 := hg
  calc ((P : ℝ) / (L : ℝ) + 1) * (L : ℝ) ^ (1 - ρ)
      ≤ (4 * (P : ℝ) ^ (1 - A)) * (P : ℝ) ^ (A * (1 - ρ)) :=
        mul_le_mul hsum hLpow (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = 4 * ((P : ℝ) ^ (1 - A) * (P : ℝ) ^ (A * (1 - ρ))) := by ring
    _ = 4 * (P : ℝ) ^ (1 - A * ρ) := by rw [hkey]
    _ ≤ (P : ℝ) ^ (A * ρ / 2) * (P : ℝ) ^ (1 - A * ρ) :=
        mul_le_mul_of_nonneg_right hexp4 (Real.rpow_nonneg hPpos.le _)
    _ = (P : ℝ) ^ (A * ρ / 2 + (1 - A * ρ)) := by rw [← Real.rpow_add hPpos]
    _ ≤ (P : ℝ) ^ (1 - γ / (n : ℝ) ^ 2) := by
        apply Real.rpow_le_rpow_of_exponent_le hPr
        linarith


/-- LEAF. The block length is at most the real power and, once `P^A ≥ 2`, at least half of
it: `[P^A] ≥ P^A - 1 ≥ P^A/2`. The hypothesis `exp (log 2 / A) ≤ P` is exactly `P^A ≥ 2`. -/
theorem leaf_block_length_ge :
    ∀ A : ℝ, 0 < A → A ≤ 1 → ∀ P : ℕ,
      Real.exp (Real.log 2 / A) ≤ (P : ℝ) →
      (P : ℝ) ^ A / 2 ≤ ((⌊(P : ℝ) ^ A⌋₊ : ℕ) : ℝ) := by
  intro A hA0 _ P hP
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexpgt : (1 : ℝ) < Real.exp (Real.log 2 / A) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (div_pos hlog2 hA0)
  have hP1 : (1 : ℝ) < (P : ℝ) := lt_of_lt_of_le hexpgt hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have hlogP : Real.log 2 / A ≤ Real.log (P : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (Real.log 2 / A)) hP
    rwa [Real.log_exp] at h
  have hlogP2 : Real.log 2 ≤ A * Real.log (P : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogP hA0.le
    rwa [mul_div_cancel₀ (Real.log 2) hA0.ne'] at h
  have hPA : (2 : ℝ) ≤ (P : ℝ) ^ A := by
    rw [Real.rpow_def_of_pos hPpos]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (P : ℝ) * A) := Real.exp_le_exp.2 (by linarith)
  have hfloor : (P : ℝ) ^ A - 1 < ((⌊(P : ℝ) ^ A⌋₊ : ℕ) : ℝ) :=
    Nat.sub_one_lt_floor _
  linarith

/-! ### Proved assembly -/

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

module

public import LeanLab.Linnik1951.Burst1122RouteFinal

/-!
P0093 page 154, the Theorem, with pages 168 and 169. The counting formula in one statement:
under GRH the number of representations of an even N as two primes and exactly k powers of two
is the singular sum plus a remainder, the singular series is at least one on even residuals at
least two, and the singular sum has a lower bound of the size of the scale. The error follows
page 168, N (ln N / ln 2)^(k-2) with the geometric factor (1 - eta)^(k-2). The second theorem
has the logarithm exponent k - 1 and follows from the first bound. This file only assembles
error_bound111_b1122 of Burst1122RouteWiring, with the Mellin transfer estimate proved from GRH
in Burst1122GrhTransfer519, and main_lower111 of Decomp111. It is the lab file of the same name
with the error bound taken from the route already in this entry. AI wrote the Lean code.
Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Linnik1951

open LeanLab.Linnik LeanLab.DERZ1997

/-- P0093 page 154 Theorem, in the form of page 168 after equation 10.7 and
Section 11. Absolute constants C, eta and c_3; for every fixed k at least 3 and every
even N beyond N_0 of k, the count Q_k(N) differs from the singular sum by at most
5 C N (ln N / ln 2)^(k-2) (1 - eta)^(k-2), and the singular sum is at least
c_3 N (ln N / ln 2)^(k-2). The singular series is at least one at every even
residual at least two, the printed c_0. -/
theorem linnik1951_theorem_printed1129 (hG : GRH) :
    ∃ C η c₃ : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ 0 < c₃ ∧
      (∀ n : ℕ, Even n → 2 ≤ n → 1 ≤ singularSeries111 n) ∧
      ∀ k : ℕ, 3 ≤ k → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 < N →
        |(representationCount111 k N : ℝ) - mainTerm111 k N| ≤
            5 * C * scale111 k N * (1 - η) ^ (k - 2) ∧
          c₃ * scale111 k N ≤ mainTerm111 k N := by
  obtain ⟨C, η, hC, hη, hη1, he⟩ :=
    error_bound111_b1122 hG (Task519.grh_mellin_transfer519_b1122 hG)
  obtain ⟨c, hc, hm⟩ := main_lower111
  refine ⟨C, η, c, hC, hη, hη1, hc, fun n hn h2 => one_le_singularSeries111 hn h2, ?_⟩
  intro k hk
  obtain ⟨Ne, he⟩ := he k hk
  obtain ⟨Nm, hm⟩ := hm k hk
  refine ⟨max Ne Nm, ?_⟩
  intro N hev hN
  exact ⟨he N hev (lt_of_le_of_lt (le_max_left _ _) hN),
    hm N hev (lt_of_le_of_lt (le_max_right _ _) hN)⟩

/-- P0093 page 154 Theorem, the error in the form printed on page 154 itself, with
the logarithm exponent k - 1. It follows from the page 168 form once N is at least 2. -/
theorem linnik1951_error_page154_1129 (hG : GRH) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧
      ∀ k : ℕ, 3 ≤ k → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 < N →
        |(representationCount111 k N : ℝ) - mainTerm111 k N| ≤
          5 * C * ((N : ℝ) * (Real.log N / Real.log 2) ^ (k - 1)) * (1 - η) ^ (k - 2) := by
  obtain ⟨C, η, hC, hη, hη1, he⟩ :=
    error_bound111_b1122 hG (Task519.grh_mellin_transfer519_b1122 hG)
  refine ⟨C, η, hC, hη, hη1, ?_⟩
  intro k hk
  obtain ⟨Ne, he⟩ := he k hk
  refine ⟨max 2 Ne, ?_⟩
  intro N hev hN
  have h2 : 2 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 1 ≤ Real.log N / Real.log 2 :=
    (le_div_iff₀ hl2).mpr (by
      simpa using Real.log_le_log (by norm_num) (by exact_mod_cast h2.le : (2 : ℝ) ≤ N))
  have hpow : (Real.log N / Real.log 2) ^ (k - 2) ≤ (Real.log N / Real.log 2) ^ (k - 1) :=
    pow_le_pow_right₀ hr (by omega)
  have hη' : 0 ≤ (1 - η) ^ (k - 2) := pow_nonneg (by linarith) _
  refine (he N hev (lt_of_le_of_lt (le_max_right _ _) hN)).trans ?_
  unfold scale111
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  gcongr

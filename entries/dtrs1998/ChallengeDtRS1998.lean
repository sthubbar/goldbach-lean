module

public import Mathlib

/-!
# Challenge: Theorem 2 of Deshouillers, te Riele and Saouter 1998

J.-M. Deshouillers, H. J. J. te Riele and Y. Saouter, New experimental results concerning the
Goldbach conjecture, Algorithmic Number Theory (ANTS-III, Portland 1998), Lecture Notes in
Computer Science 1423, Springer 1998, pages 204 to 215, doi:10.1007/BFb0054863.

Theorem 2, page 206: every even integer in the interval `[10^(5 i), 10^(5 i) + 10^8]` for
`i = 3, ..., 20` and in the interval `[10^(10 i), 10^(10 i) + 10^9]` for `i = 20, ..., 30` is a
sum of two primes.

The first family, `i = 3, ..., 20`, is the substantive content: the solution proves it without
using the hypothesis, and `first_family` compares it on its own. The second family,
`i = 20, ..., 30`, is not proved here; it is assumed through the explicit hypothesis
`DtRSTable2Hyp`: for each row `i = 20, ..., 30` of Table 2, page 214, there is a list of at
most `Nq` primes, `Nq` as printed, such that every even number of the row's interval is a
prime of the list plus a prime. That hypothesis already says, row by row, that the interval is
covered by sums of two primes, so the second family follows from it in a few lines. It is the
paper's computation taken on trust. Section 5.2, page 212, describes how that computation
produced and certified the lists; the lists themselves are not printed.
-/

@[expose] public section

namespace LeanLab

/-- `n` is a sum of two primes. -/
def IsGoldbachSum (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

end LeanLab

namespace LeanLab.DtRS1998.Task71.Paper

/-- Every even integer `e` with `B ≤ e ≤ B + L` is a sum of two primes. -/
def IntervalSum (B L : ℕ) : Prop :=
  ∀ e, B ≤ e → e ≤ B + L → Even e → IsGoldbachSum e

/-- Theorem 2, page 206, both interval families: `[10^(5 i), 10^(5 i) + 10^8]` for
`3 ≤ i ≤ 20` and `[10^(10 i), 10^(10 i) + 10^9]` for `20 ≤ i ≤ 30`. -/
def FullTheorem2 : Prop :=
  (∀ i : ℕ, 3 ≤ i → i ≤ 20 → IntervalSum (10 ^ (5 * i)) (10 ^ 8)) ∧
  (∀ i : ℕ, 20 ≤ i → i ≤ 30 → IntervalSum (10 ^ (10 * i)) (10 ^ 9))

end LeanLab.DtRS1998.Task71.Paper

namespace LeanLab.DtRS1998.DQ3

open LeanLab Task71.Paper

/-- One row of Table 2, page 214: a list of at most `Nq` primes such that every even number
`B + 2 j`, `0 ≤ j ≤ 10^9 / 2`, is `q` plus a prime for some `q ≤ B + 2 j` in the list. -/
def Table2RowCert (B Nq : ℕ) : Prop :=
  ∃ qs : List ℕ, qs.length ≤ Nq ∧ (∀ q ∈ qs, q.Prime) ∧
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ B + 2 * j ∧ (B + 2 * j - q).Prime))) = true

/-- The column `Nq` of Table 2, page 214, for the rows `log10 B = 10 i`, `i = 20, ..., 30`. -/
def nqTable2 : ℕ → ℕ
  | 20 => 224 | 21 => 222 | 22 => 222 | 23 => 228 | 24 => 228 | 25 => 231
  | 26 => 226 | 27 => 223 | 28 => 225 | 29 => 226 | 30 => 227 | _ => 0

/-- The named hypothesis: Section 5.2, page 212, and Table 2, page 214. For each row
`i = 20, ..., 30` a list as in `Table2RowCert` exists with `B = 10^(10 i)` and the printed `Nq`. -/
def DtRSTable2Hyp : Prop :=
  ∀ i : ℕ, 20 ≤ i → i ≤ 30 → Table2RowCert (10 ^ (10 * i)) (nqTable2 i)

/-- Theorem 2, page 206, first family, `3 ≤ i ≤ 20`, with no hypothesis. -/
theorem first_family :
    ∀ i : ℕ, 3 ≤ i → i ≤ 20 → IntervalSum (10 ^ (5 * i)) (10 ^ 8) := by
  sorry

/-- Theorem 2, page 206, from the hypothesis `DtRSTable2Hyp`. -/
theorem theorem2_of_table2_hyp (h : DtRSTable2Hyp) : FullTheorem2 := by
  sorry

end LeanLab.DtRS1998.DQ3

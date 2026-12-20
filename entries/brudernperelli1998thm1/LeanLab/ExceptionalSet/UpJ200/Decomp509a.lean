module

public import LeanLab.ExceptionalSet.UpJ200.Decomp539a

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.Decomp509a
open Real Finset Filter Topology MeasureTheory
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE R1 majorArcs)

/-- The statement of the lab lemma `full_boundary_at_rate` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: P0082 page368 display33 from page359 Lemma4.
A free boundary width is controlled on the entire half interval.
CONDITIONAL ON the cited discrepancy input U1539.lemma4. -/
abbrev full_boundary_at_rate_statement : Prop :=
    ∀ (γ a : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (ha : 0 < a),
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (((Finset.Ioc (N / 2) N).filter (fun n : ℕ =>
          Int.fract (F γ n) < calE γ κ N ^ (-a) ∨
            1 - calE γ κ N ^ (-a) < Int.fract (F γ n))).card : ℝ) ≤
          B * N * calE γ κ N ^ (-a)


/-- P0082 page368 displays33 to35, derived error margin.
The free width E to minus five twelfths and height E to two thirds
leave enough decay for the two logarithms in both error terms. -/
theorem shifted_error_budget (X E B : ℝ) (N : ℕ)
    (hE : 1 ≤ E) (hB : 0 ≤ B)
    (hlog : Real.log X ^ 2 ≤ E ^ (1 / 12 : ℝ)) :
    2 * N * (8 * (Real.log 4 * X * Real.log X) /
      (E ^ (-(5 / 12 : ℝ)) * Real.pi ^ 2 * E ^ (2 / 3 : ℝ))) ^ 2 +
      (B * N * E ^ (-(5 / 12 : ℝ))) * (Real.log 4 * X * Real.log X) ^ 2 ≤
        (128 * Real.log 4 ^ 2 / Real.pi ^ 4 + B * Real.log 4 ^ 2) *
          N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have ht : (E ^ (-(5 / 12 : ℝ)) * E ^ (2 / 3 : ℝ)) ^ 2 = E ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hE0, ← Real.rpow_mul_natCast hE0.le]
    norm_num
  have htail : (8 * (Real.log 4 * X * Real.log X) /
      (E ^ (-(5 / 12 : ℝ)) * Real.pi ^ 2 * E ^ (2 / 3 : ℝ))) ^ 2 =
      (64 * Real.log 4 ^ 2 / Real.pi ^ 4) * X ^ 2 * Real.log X ^ 2 *
        E ^ (-(1 / 2 : ℝ)) := by
    conv_rhs => rw [Real.rpow_neg hE0.le]
    rw [div_pow]
    have hd : (E ^ (-(5 / 12 : ℝ)) * Real.pi ^ 2 * E ^ (2 / 3 : ℝ)) ^ 2 =
        Real.pi ^ 4 * E ^ (1 / 2 : ℝ) := by
      calc _ = Real.pi ^ 4 * (E ^ (-(5 / 12 : ℝ)) * E ^ (2 / 3 : ℝ)) ^ 2 := by ring
           _ = _ := by rw [ht]
    rw [hd]
    ring
  have hp (a : ℝ) :
      Real.log X ^ 2 * E ^ a ≤ E ^ (a + 1 / 12) := by
    calc _ ≤ E ^ (1 / 12 : ℝ) * E ^ a :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_pos_of_pos hE0 _).le
         _ = _ := by rw [← Real.rpow_add hE0]; congr 1; ring
  have htlog : Real.log X ^ 2 * E ^ (-(1 / 2 : ℝ)) ≤ E ^ (-(1 / 3 : ℝ)) := by
    refine (hp (-(1 / 2 : ℝ))).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hE (by norm_num)
  have hblog : Real.log X ^ 2 * E ^ (-(5 / 12 : ℝ)) ≤ E ^ (-(1 / 3 : ℝ)) := by
    convert hp (-(5 / 12 : ℝ)) using 1 <;> norm_num
  rw [htail]
  calc
    _ = (128 * Real.log 4 ^ 2 / Real.pi ^ 4) * N * X ^ 2 *
          (Real.log X ^ 2 * E ^ (-(1 / 2 : ℝ))) +
        (B * Real.log 4 ^ 2) * N * X ^ 2 *
          (Real.log X ^ 2 * E ^ (-(5 / 12 : ℝ))) := by ring
    _ ≤ (128 * Real.log 4 ^ 2 / Real.pi ^ 4) * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) +
        (B * Real.log 4 ^ 2) * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left htlog (by positivity)
      · exact mul_le_mul_of_nonneg_left hblog (by positivity)
    _ = _ := by ring


/-- The statement of the lab lemma `parity_moment_from_shifted` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: P0082 page367 displays29 and30 from page368 display35.
The full interval discrepancy bound and explicit tail budget discharge all
boundary and truncation steps. CONDITIONAL ON the shifted analytic moment
and the cited discrepancy input U1539.lemma4. -/
abbrev parity_moment_from_shifted_statement : Prop :=
    ∀ (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2),
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
            (∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => Even (nu γ n + j)),
              ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n - j + 1)‖ ^ 2) ≤
              B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ))

end LeanLab.ExceptionalSet.UpJ200.Decomp509a

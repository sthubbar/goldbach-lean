module

public import LeanLab.ChenExplicit.Statements

/-!
AI-written Lean code, Claude, 2026-10-16, run 20261016T1803Z-2621.
Proved links between the explicit Chen statements. Nothing here proves Chen's theorem itself:
the analytic inputs `Yamada`, `BJS3`, `BJS4` stay hypotheses.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

noncomputable section
namespace LeanLab.ChenExplicit

/-- `1 / (n - 1)²` is summable over `ℕ`. -/
lemma summable_inv_sub_one_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) := by
  rw [← summable_nat_add_iff 2]
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun n => ?_
  push_cast; ring_nf

/-- **The twin prime constant is positive.** -/
theorem twinC_pos : 0 < twinC := by
  set f : {p : ℕ // p.Prime ∧ 2 < p} → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2 with hf
  have hge : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, (2 : ℝ) ≤ (p : ℝ) - 1 := by
    intro p
    have : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.2
    linarith
  have hpos : ∀ p, 0 < f p := by
    intro p
    have h2 := hge p
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    simp only [hf]; linarith
  have hs : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => -(1 / ((p : ℝ) - 1) ^ 2)) :=
    (summable_inv_sub_one_sq.subtype _).neg
  have hlog : Summable (fun p => Real.log (f p)) := by
    have := Real.summable_log_one_add_of_summable hs
    refine this.congr fun p => ?_
    simp only [hf]; ring_nf
  have := Real.rexp_tsum_eq_tprod hpos hlog
  unfold twinC
  rw [← this]
  exact Real.exp_pos _

/-- The product defining `twinC` converges, so `tprod` is not the junk value `1`. -/
theorem twinC_multipliable :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hs : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => -(1 / ((p : ℝ) - 1) ^ 2)) :=
    (summable_inv_sub_one_sq.subtype _).neg
  exact (Real.multipliable_one_add_of_summable hs).congr fun p => by ring

end LeanLab.ChenExplicit

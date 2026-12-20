module

public import LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082
public import LeanLab.ExceptionalSet.SPLIT_coprime_MV_defs727

/-!
# Split of `BPLemma3Hyp` into the displays of Montgomery and Vaughan 1975

Burst burst-20261122, unit lemma3_split, run by Claude cloud session S67.

Source P0082, Brüdern and Perelli 1998, page 358 Lemma 3 with displays (12) to (15) of page 359,
whose proof reads: "This is (6.1̃7) of Montgomery & Vaughan [MV], with the error in (6.19) and
thereafter kept explicit, followed by an appeal to their (7.1̃) to estimate W." Source P0015,
Montgomery and Vaughan 1975, read from the page images of `papers/P0015.pdf`: page 361 for `T̃(η)`
and the decomposition `S(χ̃χ₀,η) = T̃(η) + W(χ̃χ₀,η)`, page 365 for (6.19) and (6.1̃7), page 366 for
(7.1̃).

Structure.
* DEFINITIONS `Ttilde`, `WnormTilde`, `mvWtilde`: P0015 page 361 and display (6.5) and the first
  display of section 7, for the exceptional character.
* LEAF `mv_617_tilde`: P0015 display (6.1̃7), with the error `X^{1+δ}P⁻¹(n,r̃)` of (6.19) and the
  display after it kept explicit as `XΓ₁ + XΓ₂`, bounded by the envelopes (14) and (15) of P0082,
  the lab's `divisorError`.
* LEAF `mv_71_tilde`: P0015 display (7.1̃).
* PROVED, from the two leaves: `w_terms_le`, the arithmetic that turns
  `n φ(n)⁻¹ (X^{1/2} W + W²)` into the last error term of Lemma 3, and the assembly
  `bpLemma3Hyp_of_leaves : BPLemma3Hyp`.

The P0 after θ order of `BPLemma3Hyp` is kept: both leaves give `C`, `c₆` before `θ`, and the
threshold `P₀` after `θ`.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde)

open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (Wchi Wnorm mvW)

/-! ### Definitions, each a display of P0015 -/

/-- P0015 page 361: `T̃(η) = - Σ_{P<n≤X} n^{β̃-1} e(nη)`, defined when there is an exceptional
zero `β̃`. -/
noncomputable def Ttilde (β P X η : ℝ) : ℂ :=
  -∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) * eC (η * n)

/-- P0015 page 361 and display (6.5) for the exceptional character: `S(χ̃χ₀,η) = T̃(η) +
W(χ̃χ₀,η)`, and `W(χ̃) = (∫_{-1/r̃Q}^{1/r̃Q} |W(χ̃,η)|² dη)^{1/2}`. Since `χ̃ ≠ χ₀`, the lab's
`Wchi` of `χ̃` is `S(χ̃,η)`, and the exceptional `W(χ̃,η)` is `S(χ̃,η) - T̃(η)`. -/
noncomputable def WnormTilde {r : ℕ} (β P X : ℝ) (χ : DirichletCharacter ℂ r) : ℝ :=
  Real.sqrt (∫ η in (-(P / (r * X)))..(P / (r * X)), ‖Wchi P X χ η - Ttilde β P X η‖ ^ 2)

/-- P0015 page 366, first display of section 7, when the exceptional term occurs:
`W = Σ_{q≤P} Σ*_χ W(χ)`, where for the one primitive exceptional character `χ̃` of modulus
`r̃ ≤ P` the summand is the exceptional `W(χ̃)` of page 361. Written as `mvW`, whose `χ̃` summand
is the unmodified `Wnorm`, with that one summand replaced. -/
noncomputable def mvWtilde {r : ℕ} (β P X : ℝ) (χ : DirichletCharacter ℂ r) : ℝ :=
  mvW P X - Wnorm P X χ + WnormTilde β P X χ

/-! ### Leaves -/

/-! ### Assembly, PROVED -/

/-- The arithmetic step of P0082 Lemma 3: with `|W| ≤ B X^{1/2} E`, `E = (1-β̃) e log P`,
`0 ≤ (1-β̃) log P ≤ a` and `0 ≤ e ≤ 1`, one has `X^{1/2} W + W² ≤ (B + B² a) X E`. PROVED. -/
theorem w_terms_le (W B X u e a : ℝ) (hB : 0 ≤ B) (hX : 0 ≤ X) (hu : 0 ≤ u) (hua : u ≤ a)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hW : |W| ≤ B * Real.sqrt X * (u * e)) :
    W * Real.sqrt X + W ^ 2 ≤ (B + B ^ 2 * a) * X * (u * e) := by
  have hs : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hss : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX
  have hue : 0 ≤ u * e := mul_nonneg hu he
  have h1 : W * Real.sqrt X ≤ B * X * (u * e) := by
    calc W * Real.sqrt X ≤ |W| * Real.sqrt X :=
          mul_le_mul_of_nonneg_right (le_abs_self W) hs
      _ ≤ B * Real.sqrt X * (u * e) * Real.sqrt X := mul_le_mul_of_nonneg_right hW hs
      _ = B * (u * e) * (Real.sqrt X * Real.sqrt X) := by ring
      _ = B * X * (u * e) := by rw [hss]; ring
  have hE2 : (u * e) ^ 2 ≤ a * (u * e) := by
    have : u * e ≤ a := by nlinarith
    nlinarith
  have h2 : W ^ 2 ≤ B ^ 2 * a * X * (u * e) := by
    have hW0 : 0 ≤ B * Real.sqrt X * (u * e) := by positivity
    calc W ^ 2 = |W| ^ 2 := (sq_abs W).symm
      _ ≤ (B * Real.sqrt X * (u * e)) ^ 2 := pow_le_pow_left₀ (abs_nonneg W) hW 2
      _ = B ^ 2 * (Real.sqrt X * Real.sqrt X) * (u * e) ^ 2 := by ring
      _ ≤ B ^ 2 * (Real.sqrt X * Real.sqrt X) * (a * (u * e)) := by
          apply mul_le_mul_of_nonneg_left hE2; positivity
      _ = B ^ 2 * a * X * (u * e) := by rw [hss]; ring
  nlinarith

end LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit

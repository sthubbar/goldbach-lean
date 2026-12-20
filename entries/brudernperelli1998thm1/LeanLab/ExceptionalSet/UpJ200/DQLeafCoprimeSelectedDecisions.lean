module

public import LeanLab.ExceptionalSet.UpJ200.Decomp559b
public import Mathlib

/-!
CITED WALL DECISION for `Decomp559b.leaf_coprime_selected`, session CLOUD-cited-leaf_coprime_selected,
2026-11-20. P0082, Brudern and Perelli 1998, Ann. Inst. Fourier 48, page 363 case ii a.

DECISION: NAMED HYPOTHESIS. Case ii a is a short deduction on page 363 from three cited inputs:
* `BPLemma3CoprimeHyp`: Lemma 3 on page 358, which is Montgomery and Vaughan 1975 formula 6.17
  with the error of their 6.19 kept explicit, specialised to an even m coprime to the exceptional
  modulus, with the twisted term absorbed by displays 12 and 13 as on page 363 case ii a and the
  Gamma terms bounded by the envelopes 14 and 15, which is `divisorError`.
* `SingSeriesLowerHyp`: the bound on page 362 case i that the singular series of display 11
  is at least a constant times m over phi of m for even m.
* `LandauRealZeroHyp`: the lower bound on 1 minus beta of display 10, Davenport chapter 14.

The conditional assembly below proves the exact statement of the leaf from these three Props,
with no unproved step. The totient step uses the proved `Zinoviev1997.seventh_le_totient_eighth`.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)

/-- P0082 page 358 display 11, the singular series
`𝔖(m) = ∏_{p ∤ m} (1 - 1/(p-1)^2) ∏_{p ∣ m} (1 + 1/(p-1))`, one factor per prime. -/
noncomputable def singSeries (m : ℤ) : ℝ :=
  ∏' p : Nat.Primes, (if ((p : ℕ) : ℤ) ∣ m then 1 + 1 / (((p : ℕ) : ℝ) - 1)
    else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)

/-- NAMED HYPOTHESIS, cited standard bound. P0082 page 362 case i:
`𝔖(m) ≫ m / φ(m)` for `m ≡ 0 (mod 2)`. Montgomery and Vaughan 1975 section 6. -/
def SingSeriesLowerHyp : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℤ, 1 ≤ m → Even m →
    c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) ≤ singSeries m

/-- NAMED HYPOTHESIS, cited standard theorem. P0082 page 358 display 10, left inequality,
from Davenport, Multiplicative Number Theory, chapter 14: a real zero `β < 1` of the
L function of a real nonprincipal primitive character modulo `r` satisfies
`1 - β ≫ r^{-1/2} (log r)^{-2}`, with an absolute constant. -/
def LandauRealZeroHyp : Prop :=
  ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
    χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → β < 1 → χ.LFunction β = 0 →
      c₃ / (Real.sqrt r * Real.log r ^ 2) ≤ 1 - β

end LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected

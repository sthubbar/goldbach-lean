module

public import LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082
public import LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelectedDecisions

/-!
ROUTE for unit P1122-0125, burst-20261122 session S31. P0082, Bruedern and Perelli 1998,
Ann. Inst. Fourier 48, https://doi.org/10.5802/aif.1621, page 363 case ii b.

The wall `DQLeafPrimeProductSelected.PrimeProductSelectedP0082` is split into:
* `BPLemma3Hyp`: Lemma 3 of page 358, the CITED Montgomery and Vaughan 1975 formula 6.17 with
  the error of 6.19 kept explicit, the Gamma terms bounded by the envelopes of displays 14 and
  15, which is `divisorError`. Citation wall, stays a named hypothesis.
* `DQLeafCoprimeSelected.SingSeriesLowerHyp`: `𝔖(m) ≫ m / φ(m)` for even `m`, page 362 case
  i, the same named input the sibling case ii a uses.
* Display 21 and its consequence `|𝔖~(m)| ≤ 𝔖(m)/3`, and `|I~(m)| ≤ m`: PROVED in
  `DQDisplay21P0082`.
* The vanishing of the middle error term of display 20: `χ~(m) = 0` when `(m, r~) > 1`. PROVED
  below.

`leaf_prime_product_selected_of_hyps` proves the statement of the wall and of
`Decomp559b.leaf_prime_product_selected`, CONDITIONAL ON the two named hypotheses. The Landau bound of display 10 is not needed in case ii b.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries SingSeriesLowerHyp)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde)

/-- P0082 page 363 case ii b, first sentence: if `(m, r~) > 1` then `χ~(m) = 0`, so the
middle error term of display 20 vanishes. PROVED. -/
theorem char_vanishes {r : ℕ} (χ : DirichletCharacter ℂ r) (m : ℤ) (hm : 0 ≤ m)
    (hg : 1 < Int.gcd m r) : χ (m : ZMod r) = 0 := by
  apply MulChar.map_nonunit
  intro hu
  have hcast : (m : ZMod r) = ((m.toNat : ℕ) : ZMod r) := by
    have h := congrArg (fun z : ℤ => (z : ZMod r)) (Int.toNat_of_nonneg hm)
    simp only [Int.cast_natCast] at h
    exact h.symm
  rw [hcast, ZMod.isUnit_iff_coprime] at hu
  have hgcd : Int.gcd m r = Nat.gcd m.toNat r := by
    have : m.natAbs = m.toNat := by omega
    show Nat.gcd m.natAbs r = _
    rw [this]
  rw [hgcd, Nat.Coprime.gcd_eq_one hu] at hg
  exact lt_irrefl _ hg

end LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082

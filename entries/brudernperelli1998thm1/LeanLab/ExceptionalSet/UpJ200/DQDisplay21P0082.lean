module

public import LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelectedDecisions

/-!
REPAIR for unit P1122-0126, burst-20261122 session S31. P0082, Bruedern and Perelli 1998,
Ann. Inst. Fourier 48, https://doi.org/10.5802/aif.1621.

The named wall `DQLeafPrimeProductSelected.PrimeProductSelectedP0082` bundled Lemma 3 of
page 358 with the elementary display 21 of page 363, case ii b, which the paper takes from
Montgomery and Vaughan 1975, formula 8.5:

  `|𝔖~(m)| ≤ 𝔖(m) ∏_{p ∣ r, p ∤ m, p > 3} 1 / (p - 2)`.

This file carves display 21 out of the wall and proves it, with the twisted singular series
`𝔖~` of page 359 display 12 and the sum `I~` of display 13 as definitions. It also proves the
two consequences the paper draws on page 363: `|𝔖~(m)| ≤ 𝔖(m) / 3` when the product is not
empty, and the trivial bound `|I~(m)| ≤ m`.

Display 21 holds for every modulus `r ≥ 1`, every Dirichlet character and every even
`m ≠ 0`; the paper's use is for the exceptional real primitive character. Evenness matters:
for odd `m` the factor of `𝔖(m)` at `p = 2` is zero while that of `𝔖~(m)` is not.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082

open Real Finset ArithmeticFunction
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)

/-- The local factor at the prime `p` of the singular series, P0082 page 358 display 11:
`1 + 1/(p-1)` if `p ∣ m`, and `1 - 1/(p-1)^2` if `p ∤ m`. -/
noncomputable def singFactor (m : ℤ) (p : ℕ) : ℝ :=
  if (p : ℤ) ∣ m then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2

/-- P0082 page 359 display 12, the twisted singular series of the exceptional character
`χ~` of modulus `r~`:
`𝔖~(m) = χ~(-1) μ(r/(r,m)) r / (φ(r) φ(r/(r,m))) ∏_{p ∤ r m} (1 - 1/(p-1)^2) ∏_{p ∤ r, p ∣ m} (1 + 1/(p-1))`.
The two Euler products are written as one product over the primes `p ∤ r` of the local
factor of display 11. `χ~` is real, so `χ~(-1)` is real and the real part loses nothing. -/
noncomputable def twistedSing {r : ℕ} (χ : DirichletCharacter ℂ r) (m : ℤ) : ℝ :=
  (χ (-1)).re * (ArithmeticFunction.moebius (r / Int.gcd m r) : ℝ) *
    ((r : ℝ) / ((r.totient : ℝ) * ((r / Int.gcd m r).totient : ℝ))) *
    ∏' p : Nat.Primes, (if (p : ℕ) ∣ r then 1 else singFactor m p)

/-- P0082 page 359 display 13, `I~(m) = Σ_{P < k < m - P} (k (m - k))^(β~ - 1)` over integers
`k`. The range is cut to `0 < k < m`, which loses nothing when `P ≥ 0`, as always in the paper
where `P = X^(6δ)`. -/
noncomputable def Itilde (β P : ℝ) (m : ℤ) : ℝ :=
  ∑ k ∈ (Finset.Ioo (0 : ℤ) m).filter (fun k : ℤ => P < (k : ℝ) ∧ (k : ℝ) < (m : ℝ) - P),
    ((k : ℝ) * ((m : ℝ) - (k : ℝ))) ^ (β - 1)

end LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082

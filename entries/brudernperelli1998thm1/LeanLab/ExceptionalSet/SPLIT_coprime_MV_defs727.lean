module

public import LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-!
Existing numeric definitions of P0015 pages 354, 355 and 361 to 366.
Moved unchanged for the selected coprime proof route.
Source: https://doi.org/10.4064/aa-27-1-353-370
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (eC)

/-! ### Definitions, each a display of P0015 -/

/-- P0015 page 361: `T(η) = Σ_{P<n≤X} e(nη)`. -/
noncomputable def T (P X η : ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, eC (η * n)

/-- P0015 display (2.3): `S(χ,η) = Σ_{P<p≤X} (log p) χ(p) e(pη)`. -/
noncomputable def Schi {q : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ q) (η : ℝ) : ℂ :=
  ∑ p ∈ (Ioc ⌊P⌋₊ ⌊X⌋₊).filter Nat.Prime, (Real.log p : ℂ) * χ (p : ZMod q) * eC (η * p)

open Classical in
/-- P0015 page 361, the line before (6.2): `S(χ₀,η) = T(η) + W(χ₀,η)` and `S(χ,η) = W(χ,η)` for
`χ ≠ χ₀`. The exceptional modification `(6.2~)` is not made, so this `W` is the one of (6.2). -/
noncomputable def Wchi {q : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ q) (η : ℝ) : ℂ :=
  Schi P X χ η - if χ = 1 then T P X η else 0

/-- P0015 display (6.5), with `1/(rQ) = P/(rX)`:
`W(χ) = (∫_{-1/rQ}^{1/rQ} |W(χ,η)|² dη)^{1/2}` for `χ` of modulus `r`. -/
noncomputable def Wnorm {r : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ r) : ℝ :=
  Real.sqrt (∫ η in (-(P / (r * X)))..(P / (r * X)), ‖Wchi P X χ η‖ ^ 2)

/-- P0015 display (6.9): `W = Σ_{q≤P} Σ*_χ W(χ)`, the inner sum over primitive `χ` mod `q`. -/
noncomputable def mvW (P X : ℝ) : ℝ :=
  ∑ r ∈ Icc 1 ⌊P⌋₊, ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, Wnorm P X χ.1

/-- Ramanujan's sum `c_q(m) = Σ'_{h mod q} e(hm/q)`, P0015 page 354. -/
noncomputable def ramanujan (q : ℕ) (m : ℤ) : ℂ :=
  ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q), eC ((h : ℝ) * m / q)

/-- The coefficient `μ(q)² φ(q)⁻² c_q(-n)` of the first term of P0015 display (6.4). -/
noncomputable def mainWeight (q n : ℕ) : ℂ :=
  (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) *
    ramanujan q (-(n : ℤ))

/-- The integral `∫_{-1/qQ}^{1/qQ} T(η)² e(-nη) dη` of the first term of P0015 display (6.4). -/
noncomputable def arcIntegral (P X : ℝ) (q n : ℕ) : ℂ :=
  ∫ η in (-(P / (q * X)))..(P / (q * X)), T P X η ^ 2 * eC (-(η * n))

open Classical in
/-- The sum `Σ^#_{x-h<n≤x}` of P0015 Lemma 4.3, restricted to `P < n ≤ X` as in the first display
of section 7: `χ(p) log p` at primes, minus `1` at every integer when `χ` is principal. These are
the coefficients of `W(χ,η)`. -/
noncomputable def sharpSum {r : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ r) (x h : ℝ) : ℂ :=
  ∑ n ∈ (Ioc ⌊P⌋₊ ⌊X⌋₊).filter (fun n : ℕ => x - h < (n : ℝ) ∧ (n : ℝ) ≤ x),
    ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) - if χ = 1 then 1 else 0)


end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

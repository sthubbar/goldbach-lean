module

public import Mathlib

/-!
# Fermat's Last Theorem for regular primes

A prime `p` is regular if it does not divide the class number of the `p`-th cyclotomic field
`ℚ(ζ_p)`. Kummer proved in the nineteenth century that for an odd regular prime `p` the equation
`a ^ p + b ^ p = c ^ p` has no solutions in nonzero integers, in both the first case, where `p` does
not divide `abc`, and the second case, where it does.

The two definitions below are those of the `flt-regular` project of Best, Birkbeck, Brasca,
Rodriguez Boidi, Van de Velde and Yang. `FermatLastTheoremFor p` is the statement from Mathlib:
there are no nonzero natural numbers `a`, `b`, `c` with `a ^ p + b ^ p = c ^ p`.
-/

@[expose] public section

noncomputable section

open Nat Polynomial NumberField

open scoped NumberField

variable (n p : ℕ)

/-- A natural number `n` is regular if `n` is coprime with the cardinal of the class group of the
ring of integers of the `n`-th cyclotomic field. -/
def IsRegularNumber : Prop :=
  n.Coprime <| Fintype.card <| ClassGroup (𝓞 <| CyclotomicField n ℚ)

/-- The definition of regular primes: `p` is coprime with the class number of `ℚ(ζ_p)`. Primality
of `p` is assumed where this predicate is used. -/
def IsRegularPrime : Prop :=
  IsRegularNumber p

/-- **Fermat's Last Theorem for odd regular primes**: if `p` is an odd regular prime then there are
no nonzero natural numbers `a`, `b`, `c` with `a ^ p + b ^ p = c ^ p`. -/
theorem flt_regular {p : ℕ} [Fact p.Prime] (hreg : IsRegularPrime p) (hodd : p ≠ 2) :
    FermatLastTheoremFor p := by
  sorry

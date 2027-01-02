module

public import Mathlib
public import LeanLab.RamareSaouter2003.Decomp290a
public import LeanLab.RamareSaouter2003.MuStarLower
public import LeanLab.RamareSaouter2003.VerifyU1333Rosser

/-!
Ramaré and Saouter, Short effective intervals containing primes, J. Number Theory 98 (2003).
The compared theorems: Theorem 4 for the test functions `f_m`, the first row of Table 1, and
Theorem 3. AI wrote this Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.RamareSaouter2003.Entry

open Real LeanLab.RamareSaouter2003.Smooth LeanLab.RamareSaouter2003.Thm4Parts
  LeanLab.RamareSaouter2003.L3Zeta LeanLab.PNTPort.ExplicitPsi1

/-- `N(T)`: the number of zeros `ρ` of the Riemann zeta function with `0 < Re ρ < 1` and
`0 < Im ρ ≤ T`, counted with multiplicity: a zero of order `k` gives the pairs
`(ρ, 0), ..., (ρ, k - 1)`. -/
noncomputable def zeroCount (T : ℝ) : ℝ :=
  (Set.ncard {z : ℂ × ℕ | riemannZeta z.1 = 0 ∧ 0 < z.1.re ∧ z.1.re < 1 ∧ 0 < z.1.im ∧
    z.1.im ≤ T ∧ z.2 < analyticOrderNatAt riemannZeta z.1} : ℝ)

/-- **Rosser 1941, Theorem 19**, for the true zero count, in the form quoted by Brent, Platt and
Trudgian, J. Number Theory 238 (2022), Lemma 1, for `T ≥ 1000`. -/
def RosserCount : Prop :=
  ∀ T : ℝ, 1000 ≤ T →
    |zeroCount T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 + 0.2 / T

theorem NZr_eq_zeroCount : L1Zeta.NZr = zeroCount := by
  funext T
  unfold L1Zeta.NZr L1Zeta.NZ zeroCount
  congr 1
  rw [← Set.ncard_coe_finset]
  have hset : ((L1Zeta.A T : Finset ZI) : Set ZI) = {i : ZI | 0 < gZ i ∧ gZ i ≤ T} := by
    ext i; simp [L1Zeta.mem_A]
  rw [hset]
  refine Set.ncard_congr (fun (i : ZI) _ => ((i.1 : ℂ), (i.2 : ℕ))) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hz, h0, h1⟩ := mem_strip i.1
    exact ⟨hz, h0, h1, hi.1, hi.2, i.2.isLt⟩
  · rintro ⟨ρ, k⟩ ⟨ρ', k'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : ρ = ρ' := Subtype.ext h1
    subst h1'
    have h2' : k = k' := Fin.ext h2
    rw [h2']
  · rintro ⟨ρ, k⟩ ⟨hz, h0, h1, hi, hT, hk⟩
    have hm : ρ ∈ Zall := by rw [Zall_eq]; exact ⟨hz, h0, h1⟩
    exact ⟨⟨⟨ρ, hm⟩, ⟨k, hk⟩⟩, ⟨hi, hT⟩, rfl⟩

theorem lemma1N_of_rosser (h : RosserCount) : L1Zeta.Lemma1N := by
  intro T hT
  rw [NZr_eq_zeroCount]
  exact (h T hT).trans (VerifyU1333.rosser_err_le T hT)

/-- **Theorem 4**, pp. 17 to 20, for `f = f_m` and the true zero count, with `T0 = 3.3 * 10^9`. -/
theorem theorem4 (hMV : MVBrunTitchmarsh) (hS : SchoenfeldPT 0.998697 1.001093)
    (hRH : RHUpTo 3300000000) (hN : RosserCount) : Theorem4Fm zeroCount 3300000000 := by
  rw [← NZr_eq_zeroCount]
  exact Decomp290a.theorem4_of_lemma1 hMV hS hRH (lemma1N_of_rosser hN)

/-- **Theorem 2, first row of Table 1**: a prime in `]x (1 - 1/81353847), x]` for `x ≥ 10^20`. -/
theorem theorem2_row1 (hMV : MVBrunTitchmarsh) (hS : SchoenfeldPT 0.998697 1.001093)
    (hRH : RHUpTo 3300000000) (hN : RosserCount) :
    ∀ x : ℝ, (10 : ℝ) ^ 20 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x * (1 - 1 / 81353847) < p ∧ (p : ℝ) ≤ x := by
  refine Row1.theorem2At1e20_of (theorem4 hMV hS hRH hN) ?_ MuStarLower.muStar48Bounds
  intro T hT
  have h := lemma1N_of_rosser hN T hT
  rw [NZr_eq_zeroCount] at h
  have h' := (abs_le.mp h).2
  linarith

/-- **Theorem 3**: a prime in `]x (1 - 1/28314000), x]` for every real `x > 10726905041`. The
hypothesis `hc` is an additional assumption motivated by the computation of Sections 7 and 8 of the
paper; the paper's text does not establish it. -/
theorem theorem3 (hMV : MVBrunTitchmarsh) (hS : SchoenfeldPT 0.998697 1.001093)
    (hRH : RHUpTo 3300000000) (hN : RosserCount)
    (hc : ChainCert 10726905041 ((10 : ℝ) ^ 20) 28314000) :
    ∀ x : ℝ, 10726905041 < x →
      ∃ p : ℕ, p.Prime ∧ x * (1 - 1 / 28314000) < p ∧ (p : ℝ) ≤ x :=
  theorem3_of_chain (theorem2_row1 hMV hS hRH hN) hc

end LeanLab.RamareSaouter2003.Entry

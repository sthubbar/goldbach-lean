module

public import Mathlib

/-!
Interchange of a sum over `m ≤ n` with a sum over the divisors of `m`. Proof written by
Aristotle, Harmonic, project 730a02db-001f-4aea-8c45-57a6e5645d08, 2026-10-27, for a lemma of
O. Ramaré 1995 in the Lean Lab. This copy keeps only the declarations that the Jutila entry uses.
AI wrote the Lean code.
-/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section
namespace LeanLab.Ramare1995.AristotleTrial05

lemma sum_divisors_swap (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, f d =
      ∑ d ∈ Icc 1 n, ∑ _m ∈ (Ioc 0 n).filter (d ∣ ·), f d := by
  apply Finset.sum_comm'
  intro m d
  simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hm⟩
    have := Nat.le_of_dvd (by omega) hd
    have := Nat.pos_of_dvd_of_pos hd (by omega)
    omega
  · intro h
    obtain ⟨⟨⟨h1, h2⟩, hd⟩, h3, h4⟩ := h
    exact ⟨⟨by omega, h2⟩, hd, by omega⟩

end LeanLab.Ramare1995.AristotleTrial05

end

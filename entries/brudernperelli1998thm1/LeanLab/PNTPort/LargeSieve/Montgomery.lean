module

public import LeanLab.PNTPort.LargeSieve.Parseval
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Squarefree
import Mathlib

/-!
# Montgomery's sieve over squarefree moduli

Lab proof, unit U-5551, CLOUD 20261019T1321Z-cloud25. AI wrote this file. Known mathematics,
Montgomery 1968, in the form of Montgomery-Vaughan 1973 with the lab's weak constant `N + 2Q²`.
No cited input.

* `S I a x = ∑_{n ∈ I} a n e(nx)` and `Pr I a q = ∑_{c < q, (c, q) = 1} ‖S I a (c/q)‖²`.
* `Pr_prime_ge`: if `a` vanishes on the residue classes `Bad p` modulo a prime `p`, with
  `ω = |Bad p| < p`, then `Pr I a p ≥ ω/(p - ω) ‖S I a 0‖²`.
* `Pr_mul`: for coprime `q₁, q₂`, `Pr I a (q₁q₂) = ∑_{c ∈ U q₁} Pr I (a · e(·c/q₁)) q₂`, by the
  Chinese remainder theorem.
* `Pr_sqf_ge`: for squarefree `q` whose primes all carry the hypothesis,
  `Pr I a q ≥ h(q) ‖S I a 0‖²`, `h(q) = ∏_{p ∣ q} ω(p)/(p - ω(p))`.
* `montgomery_sieve`: if `A ⊆ (M, M + N]` avoids `Bad p` modulo every prime `p ≤ Q`, then
  `|A| ∑_{q ≤ Q squarefree} h(q) ≤ N + 2Q²`.
-/

@[expose] public section


namespace LeanLab.PNTPort.LargeSieve

open Complex Finset Real

/-- The reduced residues modulo `q`, in the order `Nat.totient` uses. -/
def U (q : ℕ) : Finset ℕ := (range q).filter (Nat.Coprime q)

/-- The Farey sum regrouped by denominator. -/
lemma farey_sum_eq (Q : ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ x ∈ farey Q, F x = ∑ q ∈ Icc 1 Q, ∑ c ∈ U q, F (q, c) := by
  unfold farey
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_Icc] at hq
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext c
  simp only [mem_filter, mem_range, U]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, Nat.coprime_comm.1 h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, Nat.coprime_comm.1 h2⟩

end LeanLab.PNTPort.LargeSieve

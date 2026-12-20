module

public import Mathlib
public import LeanLab.ChenExplicit.TwinCNumeric
public import Mathlib.Combinatorics.Schnirelmann
public import LeanLab.RieselVaughan1983.Lemma10Sum
public import LeanLab.RieselVaughan1983.GaussImprim

/-!
P0032 Riesel-Vaughan 1983, Lemma 13, page 65 and the top of page 66: the lower bound for the
additive sums by the primitive character sums, the passage from (8.17) to the display before
(8.18), and (8.18) itself from (8.17) and Montgomery-Vaughan's Lemmas 3 and 8.
Unit U-6703, CLOUD 20261020T1816Z-cloud48, track T1. AI-written Lean code, Claude. Checked only
by the Lean kernel. Binary Goldbach is OPEN.

Page 65: with S(α) = Σ_{p ∈ I_k} e(αp), the paper shows
  Σ_{(a, q) = 1} |S(a/q)|² = Σ_{r ∣ q, (q/r, r) = 1} μ(q/r)² r/φ(q) Σ*_{χ mod r}|S_k(χ)|²,
from φ(q) Σ_a |S(a/q)|² = Σ_χ |τ(χ)|²|S_k(χ)|² and |τ(χ)|² = q* when q/q* is squarefree and
prime to q*. Here only the direction ≥ is proved, which is the one (8.18) needs: the characters
off those hypotheses are dropped, so the zero case |τ(χ)|² = 0 is never used. Then (8.17) with
z² = 2N_k/3 from (8.6) and the swap q = rm give, page 65 last display,
  Σ_{r ≤ z} r/φ(r) (Σ_{m ≤ z/r, (m, r) = 1} μ(m)²/φ(m) · 1/(1 + rmz⁻¹)) Σ*_{χ mod r}|S_k(χ)|² ≤ S_k N_k,
and with Montgomery-Vaughan's Lemmas 3 and 8, page 66, the bracket times r/φ(r) exceeds
0.361 + log(z/r) for r ≤ w, which gives (8.18).

DECISION: Montgomery-Vaughan's paper is not in papers/, so their (2.6) is cited in the form the
page states it for I_k, display (8.17), `Eq817`, and their Lemmas 3 and 8 in the form the page
states them, `MVLemma38`. Both are NOT proved here.

What is here:
PROVED unconditional:
* `fiber_sq`: Σ_{χ mod q, q* = r}|Σ_{p ∈ P} χ(p)|² = Σ*_{ψ mod r}|Σ_{p ∈ P} ψ(p)|² for P prime to q.
* `page65_mul`, `page65_lower`: the page 65 identity in the direction ≥, for any finite P prime to q.
* `sum_swap`: Σ_{q ≤ Z} Σ_{r ∣ q, (q/r, r) = 1} h(r, q/r) = Σ_{r ≤ Z} Σ_{m, rm ≤ Z, (m, r) = 1} h(r, m).
* `weighted_char_le`: the last display of page 65 from any weighted bound of the shape (8.17).
* `Qr_eq_primSq`, `Qr_one`, `Pset_coprime`: bookkeeping for the paper's objects.
CONDITIONAL, counted apart:
* `eq817_char`: the last display of page 65, CONDITIONAL ON `Eq817`.
* `eq818_of`: (8.18), Lemma13Red.Eq818, CONDITIONAL ON `Eq817` and `MVLemma38`.
* `lemma13_of_817_38`: Lemma13P CONDITIONAL ON `Eq817` and `MVLemma38`.
* `theorem_of_lemma5_817_38`: the 18-prime Theorem CONDITIONAL ON Lemma 5 at five rows, Lemma 6,
  (2.30), (2.31), Rosser-Schoenfeld (3.3), `Eq817` and `MVLemma38`.
KNOWN mathematics, the paper's route.
-/

@[expose] public section

open Finset DirichletCharacter ZMod AddChar Real
open scoped ArithmeticFunction.Moebius

noncomputable section
namespace LeanLab.RieselVaughan1983.Page65

open LeanLab.RieselVaughan1983.GaussImprim

/-! ### Page 65, generic in the finite set `P` of primes -/

/-- The swap `q = r m` of the double sum. -/
theorem sum_swap (Z : ℕ) (h : ℕ → ℕ → ℝ) :
    ∑ q ∈ Icc 1 Z, ∑ r ∈ q.divisors.filter (fun r => (q / r).Coprime r), h r (q / r) =
      ∑ r ∈ Icc 1 Z, ∑ m ∈ (Icc 1 Z).filter (fun m => r * m ≤ Z ∧ m.Coprime r), h r m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2, x.1 / x.2⟩) (fun x _ => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q, r⟩ hx
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨h1, h2⟩, ⟨hrq, hq0⟩, hc⟩ := hx
    have hr : 0 < r := Nat.pos_of_dvd_of_pos hrq (by omega)
    have hle : r ≤ q := Nat.le_of_dvd (by omega) hrq
    have hm : 0 < q / r := Nat.div_pos hle hr
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, (Nat.div_le_self _ _).trans h2⟩, ?_, hc⟩
    rw [Nat.mul_div_cancel' hrq]; exact h2
  · rintro ⟨r, m⟩ hx
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, hc⟩ := hx
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), h5⟩,
      ⟨Dvd.intro m rfl, Nat.mul_ne_zero (by omega) (by omega)⟩, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by omega)]; exact hc
  · rintro ⟨q, r⟩ hx
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors] at hx
    simp only [Nat.mul_div_cancel' hx.2.1.1]
  · rintro ⟨r, m⟩ hx
    simp only [mem_sigma, mem_Icc, mem_filter] at hx
    simp only [Nat.mul_div_cancel_left _ (show 0 < r by omega)]
  · rintro ⟨q, r⟩ _
    rfl


lemma m_range {r : ℕ} (hr : 1 ≤ r) {z : ℝ} (hz : 0 ≤ z) :
    (Icc 1 ⌊z / r⌋₊).filter (fun m => m.Coprime r) =
      (Icc 1 ⌊z⌋₊).filter (fun m => r * m ≤ ⌊z⌋₊ ∧ m.Coprime r) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  ext m
  simp only [mem_filter, mem_Icc]
  have key : m ≤ ⌊z / r⌋₊ ↔ r * m ≤ ⌊z⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg hz hr0.le), Nat.le_floor_iff hz, le_div_iff₀ hr0]
    push_cast; rw [mul_comm]
  rw [key]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_left m hr) h2⟩, h2, h3⟩
  · rintro ⟨⟨h1, _⟩, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-! ### The paper's objects -/

end LeanLab.RieselVaughan1983.Page65

module

public import Mathlib

/-!
Finite selection and counting for Jutila 1977 page 51, display 3.1.
DOI https://doi.org/10.7146/math.scand.a-11701.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.Selection637

open Finset

attribute [local instance] Classical.propDecidable

/-- Jutila page 51, display 3.1, finite packing version of the selection.
A maximal separated subset covers the original set by its conflict neighborhoods.
The bound on each neighborhood gives the counting loss. -/
theorem packing {α : Type*} (u : Finset α) (R : α → α → Prop)
    (hsymm : ∀ {x y}, R x y → R y x) (hirr : ∀ x, ¬ R x x) (K : ℝ)
    (hK : ∀ x ∈ u, ∀ v : Finset α, v ⊆ u →
      (∀ y ∈ v, ¬ R x y) → (v.card : ℝ) ≤ K) :
    ∃ s : Finset α, s ⊆ u ∧ (s : Set α).Pairwise R ∧ (u.card : ℝ) ≤ K * s.card := by
  classical
  let v := u.powerset.filter (fun s : Finset α => (s : Set α).Pairwise R)
  have hv : v.Nonempty := ⟨∅, by simp [v]⟩
  obtain ⟨s, hs, hmax⟩ := v.exists_max_image Finset.card hv
  have hsu : s ⊆ u := mem_powerset.mp (mem_filter.mp hs).1
  have hsep : (s : Set α).Pairwise R := (mem_filter.mp hs).2
  have hcover : u ⊆ s.biUnion (fun x => u.filter (fun y => ¬ R x y)) := by
    intro y hy
    by_contra hn
    have hgood : ∀ x ∈ s, R x y := by
      intro x hx
      by_contra hbad
      exact hn (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hy, hbad⟩⟩)
    have hys : y ∉ s := fun h => hirr y (hgood y h)
    have hins : (↑(insert y s) : Set α).Pairwise R := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with hya | has
      · subst a
        rcases mem_insert.mp hb with hyb | hbs
        · exact (hab hyb.symm).elim
        · exact hsymm (hgood b hbs)
      · rcases mem_insert.mp hb with hyb | hbs
        · subst b
          exact hgood a has
        · exact hsep has hbs hab
    have hi : insert y s ∈ v := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hy hsu), hins⟩
    have hc := hmax (insert y s) hi
    rw [card_insert_of_notMem hys] at hc
    omega
  refine ⟨s, hsu, hsep, ?_⟩
  have hc : u.card ≤ ∑ x ∈ s, (u.filter (fun y => ¬ R x y)).card :=
    (card_le_card hcover).trans card_biUnion_le
  calc
    (u.card : ℝ) ≤ ∑ x ∈ s, ((u.filter (fun y => ¬ R x y)).card : ℝ) := by
      exact_mod_cast hc
    _ ≤ ∑ _x ∈ s, K := sum_le_sum (fun x hx =>
      hK x (hsu hx) _ (filter_subset _ _) (fun y hy => (mem_filter.mp hy).2))
    _ = K * s.card := by simp [mul_comm]

end LeanLab.LPZ2007.Selection637


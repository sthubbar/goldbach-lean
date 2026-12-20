module

public import LeanLab.ExceptionalSet.KarLemma1Conditioning

/-! Finite covers of moment configurations. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Cover a set of configurations before counting equal images. The cover may overlap. -/
theorem collision_count_cover {X Y I : Type*} [DecidableEq Y] [DecidableEq X]
    (f : X → Y) (s : Finset X) (c : Finset I) (t : I → Finset X)
    (hc : ∀ x ∈ s, ∃ i ∈ c, x ∈ t i) :
    (∑ x ∈ s, ∑ y ∈ s, if f x = f y then (1:ℝ) else 0) ≤
      (c.card : ℝ) * ∑ i ∈ c, ∑ x ∈ t i, ∑ y ∈ t i, if f x = f y then (1:ℝ) else 0 := by
  classical
  let T := c.biUnion t
  let W := T.image f
  let N (a : Finset X) (w : Y) : ℝ := ((a.filter fun x => f x = w).card : ℝ)
  have hs : s ⊆ T := fun x hx => Finset.mem_biUnion.mpr (hc x hx)
  have ht (i : I) (hi : i ∈ c) : t i ⊆ T := fun x hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
  have group (a : Finset X) (ha : a ⊆ T) :
      (∑ x ∈ a, ∑ y ∈ a, if f x = f y then (1:ℝ) else 0) = ∑ w ∈ W, N a w ^ 2 := by
    have hf : ∀ x ∈ a, f x ∈ W := fun x hx => Finset.mem_image_of_mem f (ha hx)
    rw [← Finset.sum_fiberwise_of_maps_to hf]
    apply Finset.sum_congr rfl
    intro w _
    calc
      _ = ∑ _x ∈ a.filter (fun x => f x = w), N a w := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [(Finset.mem_filter.mp hx).2]
        simp [N, @eq_comm Y w, Finset.sum_boole]
      _ = _ := by simp [N, pow_two]
  have hN (w : Y) : N s w ≤ ∑ i ∈ c, N (t i) w := by
    let u (i : I) := (t i).filter fun x => f x = w
    have sub : (s.filter fun x => f x = w) ⊆ c.biUnion u := by
      intro x hx
      obtain ⟨i,hi,hit⟩ := hc x (Finset.mem_filter.mp hx).1
      exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hit,(Finset.mem_filter.mp hx).2⟩⟩
    dsimp [N]
    simp only [u] at sub
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_biUnion_le)
  rw [group s hs, Finset.mul_sum]
  calc
    _ ≤ ∑ w ∈ W, (c.card : ℝ) * ∑ i ∈ c, N (t i) w ^ 2 := by
      apply Finset.sum_le_sum
      intro w _
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (hN w) 2).trans (sq_sum_le_card_mul_sum_sq)
    _ = ∑ i ∈ c, (c.card : ℝ) * ∑ w ∈ W, N (t i) w ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [group (t i) (ht i hi)]

/-- Permuting possible values of one side cannot increase the count of equal
pairs. In particular, this holds for translation by any shift. -/
theorem permuted_collision_le {X Y : Type*} [Fintype X] [DecidableEq Y] (f : X → Y)
    (e : Equiv.Perm Y) :
    (∑ x, ∑ y, if f x = e (f y) then (1:ℝ) else 0) ≤
      ∑ x, ∑ y, if f x = f y then (1:ℝ) else 0 := by
  classical
  let g := e ∘ f
  let s := Finset.univ.image f ∪ Finset.univ.image g
  let N (a : X → Y) (z : Y) : ℝ := (Finset.univ.filter fun x => a x = z).card
  let K (a b : X → Y) := ∑ x, ∑ y, if a x = b y then (1:ℝ) else 0
  have h (a b : X → Y) (ha : ∀ x, a x ∈ s) :
      K a b = ∑ z ∈ s, N a z * N b z := by
    calc
      _ = ∑ x, N b (a x) := by
        apply Finset.sum_congr rfl
        intro x _
        simp [N, @eq_comm Y (a x), Finset.sum_boole]
      _ = ∑ z ∈ s, ∑ _x ∈ Finset.univ.filter (fun x => a x = z), N b z :=
        (Finset.sum_fiberwise_of_maps_to' (fun x _ => ha x) _).symm
      _ = _ := by simp [N]
  have hf (x : X) : f x ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hg (x : X) : g x ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have heq : K g g = K f f := by simp [K,g]
  have hle : 2 * K f g ≤ K f f + K g g := by
    rw [h f g hf, h f f hf, h g g hg, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (N f z - N g z)]
  rw [heq] at hle
  change K f g ≤ K f f
  linarith


end LeanLab.ExceptionalSet.U1539.KaracubaSplit

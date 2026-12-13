module

public import LeanLab.ExceptionalSet.Decomp538a

/-! Residue class conditioning for Karacuba Lemma 1. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open scoped ComplexConjugate

/-- The squared Fourier sums over the characters count pairs with the same image. -/
theorem finite_character_collision_count {G X : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (s : Finset X) (f : X → G) :
    ∑ ψ : AddChar G ℂ, ‖∑ x ∈ s, ψ (f x)‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ u ∈ s, ∑ v ∈ s, if f u = f v then (1:ℝ) else 0 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hp (ψ : AddChar G ℂ) : ((‖∑ x ∈ s, ψ (f x)‖ : ℝ) : ℂ) ^ 2 =
      ∑ u ∈ s, ∑ v ∈ s, ψ (f u - f v) := by
    rw [← Complex.mul_conj']
    simp_rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    rw [map_sum, Finset.sum_mul_sum]
  simp_rw [hp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : f u = f v <;> simp [h]


/-- Collision count for one head and b entries from a finite tail set. -/
noncomputable def headTailMoment {G H X : Type*} [AddCommMonoid G] [DecidableEq G] [Fintype H]
    (A : H → G) (V : X → G) (s : Finset X) (b : ℕ) : ℝ :=
  let F (u : H × (Fin b → s)) := A u.1 + ∑ i, V (u.2 i)
  ∑ u, ∑ v, if F u = F v then 1 else 0

/-- Orthogonality for a head sum times the b-th power of a tail sum. -/
theorem headTailMoment_fourier {G H X : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    [Fintype H] (A : H → G) (V : X → G) (s : Finset X) (b : ℕ) :
    ∑ ψ : AddChar G ℂ, ‖∑ u, ψ (A u)‖ ^ 2 * ‖∑ x ∈ s, ψ (V x)‖ ^ (2*b) =
      (Fintype.card G : ℝ) * headTailMoment A V s b := by
  classical
  let F (u : H × (Fin b → s)) := A u.1 + ∑ i, V (u.2 i)
  have hsum (ψ : AddChar G ℂ) (u : Fin b → s) :
      ψ (∑ i, V (u i)) = ∏ i, ψ (V (u i)) := by
    have h (t : Finset (Fin b)) : ψ (∑ i ∈ t, V (u i)) = ∏ i ∈ t, ψ (V (u i)) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi,
          AddChar.map_add_eq_mul, ih]
    exact h _
  have hprod (ψ : AddChar G ℂ) :
      ∑ u, ψ (F u) = (∑ u, ψ (A u)) * (∑ x ∈ s, ψ (V x)) ^ b := by
    rw [Fintype.sum_prod_type]
    simp only [F, AddChar.map_add_eq_mul, hsum, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Fintype.sum_pow (fun x : s => ψ (V x)) b]
    congr 2
    exact Finset.sum_coe_sort s (fun x => ψ (V x))
  change _ = (Fintype.card G : ℝ) * ∑ u, ∑ v, if F u = F v then 1 else 0
  rw [← finite_character_collision_count Finset.univ F]
  exact Finset.sum_congr rfl fun ψ _ => by
    rw [hprod, norm_mul, mul_pow, norm_pow, ← pow_mul, Nat.mul_comm b 2]


/-- Collect all tail variables in one residue class by applying Hölder to the
tail sum. The square of the head sum supplies a nonnegative weight. -/
theorem headTailMoment_partition {G H X R : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    [Fintype H] [Fintype R] [DecidableEq R] (A : H → G) (V : X → G) (s : Finset X)
    (color : X → R) (b : ℕ) (hb : 0 < b) :
    headTailMoment A V s b ≤ (Fintype.card R : ℝ) ^ (2*b-1) *
      ∑ r, headTailMoment A V (s.filter fun x => color x = r) b := by
  classical
  let piece (r : R) := s.filter fun x => color x = r
  let C := (Fintype.card R : ℝ) ^ (2*b-1)
  let w (ψ : AddChar G ℂ) := ‖∑ u, ψ (A u)‖ ^ 2
  let K (ψ : AddChar G ℂ) (r : R) := ‖∑ x ∈ piece r, ψ (V x)‖ ^ (2*b)
  have hψ (ψ : AddChar G ℂ) : ‖∑ x ∈ s, ψ (V x)‖ ^ (2*b) ≤ C * ∑ r, K ψ r := by
    have hsplit : (∑ r : R, ∑ x ∈ piece r, ψ (V x)) = ∑ x ∈ s, ψ (V x) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [← hsplit]
    simpa only [C, K, Finset.card_univ] using LeanLab.ExceptionalSet.Decomp538a.first_holder_step Finset.univ
      (fun r => ∑ x ∈ piece r, ψ (V x)) b hb
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left (a := (Fintype.card G : ℝ)) _ hG
  calc
    _ = ∑ ψ : AddChar G ℂ, w ψ * ‖∑ x ∈ s, ψ (V x)‖ ^ (2*b) :=
      (headTailMoment_fourier A V s b).symm
    _ ≤ ∑ ψ : AddChar G ℂ, w ψ * (C * ∑ r, K ψ r) :=
      Finset.sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_left (hψ ψ) (sq_nonneg _)
    _ = C * ∑ r, ∑ ψ : AddChar G ℂ, w ψ * K ψ r := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset R))]
      simp_rw [Finset.mul_sum, mul_left_comm (w _) C]
    _ = _ := by
      change C * (∑ r, ∑ ψ : AddChar G ℂ, w ψ * K ψ r) =
        (Fintype.card G : ℝ) * (C * ∑ r, headTailMoment A V (piece r) b)
      simp only [w, K, headTailMoment_fourier, ← Finset.mul_sum]
      ring


/-- The same conditioning inequality for integer power sums with nonnegative
coordinates. Choose a finite modulus above every possible coordinate sum. -/
theorem headTailMoment_partition_nat {n : ℕ} {H X R : Type*} [Fintype H]
    [Fintype R] [DecidableEq R] (A : H → Fin n → ℕ) (V : X → Fin n → ℕ) (s : Finset X)
    (color : X → R) (b : ℕ) (hb : 0 < b) :
    headTailMoment A V s b ≤ (Fintype.card R : ℝ) ^ (2*b-1) *
      ∑ r, headTailMoment A V (s.filter fun x => color x = r) b := by
  classical
  let U := ∑ h, ∑ i, A h i
  let W := ∑ x ∈ s, ∑ i, V x i
  let Q := U + b*W + 1
  have : NeZero Q := ⟨by dsimp [Q]; omega⟩
  let A' (h : H) (i : Fin n) : ZMod Q := A h i
  let V' (x : X) (i : Fin n) : ZMod Q := V x i
  have lift_count (t : Finset X) (ht : t ⊆ s) : headTailMoment A' V' t b = headTailMoment A V t b := by
    let F (z : H × (Fin b → t)) := A z.1 + ∑ i, V (z.2 i)
    let F' (z : H × (Fin b → t)) := A' z.1 + ∑ i, V' (z.2 i)
    have hval (z : H × (Fin b → t)) (j : Fin n) : F' z j = (F z j : ZMod Q) := by
      simp [F, F', A', V', Finset.sum_apply]
    have hbound (z : H × (Fin b → t)) (j : Fin n) : F z j < Q := by
      have hU : A z.1 j ≤ U :=
        (Finset.single_le_sum (f := A z.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun h => ∑ i, A h i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z.1))
      have hW (r : Fin b) : V (z.2 r) j ≤ W :=
        (Finset.single_le_sum (f := V (z.2 r)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun x => ∑ i, V x i) (fun _ _ => Nat.zero_le _)
            (ht (z.2 r).property))
      have hs : ∑ r, V (z.2 r) j ≤ b*W := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => hW r)
      simp only [F, Pi.add_apply, Finset.sum_apply, Q]
      omega
    have hinj (z w : H × (Fin b → t)) : F' z = F' w ↔ F z = F w := by
      constructor
      · intro h
        funext j
        have hv := congrArg ZMod.val (congrFun h j)
        simpa only [hval, ZMod.val_natCast, Nat.mod_eq_of_lt (hbound z j),
          Nat.mod_eq_of_lt (hbound w j)] using hv
      · intro h
        funext j
        rw [hval, hval, h]
    change (∑ z, ∑ w, if F' z = F' w then (1:ℝ) else 0) = _
    simp_rw [hinj]
    rfl
  have hc := headTailMoment_partition A' V' s color b hb
  rw [lift_count s (by rfl)] at hc
  simpa only [lift_count _ (Finset.filter_subset _ _)] using hc

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

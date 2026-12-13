module

public import LeanLab.ExceptionalSet.KarLemma1Congruences
public import LeanLab.ExceptionalSet.KarLemma1Cover

/-! The regular term in Karacuba Lemma 1. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- The regular part with every tail coordinate in one residue class. Once the
two heads are fixed, the scaled difference of the tail moments is prescribed.
Montgomery and Vaughan, section 24.1, page 50. -/
theorem regular_conditioned_count {p n P : ℕ} [hp : Fact p.Prime] (hn : n < p)
    (hP : P ≤ p ^ n) (a : ℤ) (s : Finset (Fin n → Fin P))
    (hreg : ∀ u ∈ s, Function.Injective fun i => ((u i).val : ZMod p))
    {X : Type*} [Fintype X] (B : X → Fin n → ℤ) :
    let H (u : Fin n → Fin P) (j : Fin n) := ∑ i, (((u i).val : ℤ) - a) ^ (j.val + 1)
    (∑ u ∈ s, ∑ v ∈ s, ∑ x : X, ∑ y : X,
        if ∀ j, H u j - H v j = (p : ℤ) ^ (j.val + 1) * (B x j - B y j)
        then (1 : ℝ) else 0) ≤
      (P : ℝ) ^ n * ((n.factorial * p ^ (n * (n - 1) / 2) : ℕ) : ℝ) *
        ∑ x : X, ∑ y : X, if B x = B y then (1 : ℝ) else 0 := by
  classical
  intro H
  let J : ℝ := ∑ x : X, ∑ y : X, if B x = B y then (1 : ℝ) else 0
  let L := n.factorial * p ^ (n * (n-1)/2)
  let A (u v : Fin n → Fin P) (x y : X) :=
    ∀ j, H u j - H v j = (p : ℤ) ^ (j.val + 1) * (B x j - B y j)
  let T (u : Fin n → Fin P) := s.filter fun v => ∃ x y, A u v x y
  have htc (u : Fin n → Fin P) : (T u).card ≤ L := by
    apply regular_shifted_interval_card hn hP a _ (fun j => (H u j : ZMod (p ^ (j.val + 1))))
    · exact fun v hv => hreg v (Finset.mem_filter.mp hv).1
    · intro v hv j
      obtain ⟨_, x, y, hxy⟩ := Finset.mem_filter.mp hv
      have he := congrArg (fun z : ℤ => (z : ZMod (p ^ (j.val + 1)))) (hxy j)
      have hz : ((p : ZMod (p ^ (j.val + 1))) ^ (j.val + 1)) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hz, zero_mul,
        sub_eq_zero] at he
      rw [he]
      simp [H]
  have hpair (u v : Fin n → Fin P) (hv : v ∈ T u) :
      (∑ x : X, ∑ y : X, if A u v x y then (1 : ℝ) else 0) ≤ J := by
    obtain ⟨_, x₀, y₀, h₀⟩ := Finset.mem_filter.mp hv
    have hiff (x y : X) : A u v x y ↔ B x - B y = B x₀ - B y₀ := by
      constructor
      · intro h
        funext j
        exact mul_left_cancel₀ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero))
          ((h j).symm.trans (h₀ j))
      · intro h j
        exact (h₀ j).trans (congrArg (fun z : ℤ => (p : ℤ) ^ (j.val + 1) * z)
          (congrFun h j).symm)
    simp_rw [hiff]
    simp_rw [sub_eq_iff_eq_add]
    exact
      permuted_collision_le B (Equiv.addLeft (B x₀ - B y₀))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hrow (u : Fin n → Fin P) :
      (∑ v ∈ s, ∑ x : X, ∑ y : X, if A u v x y then (1 : ℝ) else 0) ≤ (L : ℝ) * J := by
    calc
      _ = ∑ v ∈ T u, ∑ x : X, ∑ y : X, if A u v x y then (1 : ℝ) else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : ∃ x y, A u v x y
        · simp [h]
        · have hnxy (x y : X) : ¬ A u v x y := fun hxy => h ⟨x,y,hxy⟩
          simp [hnxy]
      _ ≤ ∑ _v ∈ T u, J := Finset.sum_le_sum fun v hv => hpair u v hv
      _ = ((T u).card : ℝ) * J := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast htc u) hJ
  have hcard : (s.card : ℝ) ≤ (P : ℝ) ^ n := by
    exact_mod_cast (show s.card ≤ P ^ n by simpa using s.card_le_univ)
  calc
    _ ≤ ∑ _u ∈ s, (L : ℝ) * J := Finset.sum_le_sum fun u _ => hrow u
    _ = (s.card : ℝ) * ((L : ℝ) * J) := by simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) hJ)


/-- Translation preserves all power sum equations through degree n. -/
private theorem equal_moments_translate {R ι : Type*} [CommRing R] [Fintype ι]
    (u v : ι → R) (c : R) (n : ℕ)
    (h : ∀ t ≤ n, ∑ i, u i ^ t = ∑ i, v i ^ t) :
    ∑ i, (u i + c) ^ n = ∑ i, (v i + c) ^ n := by
  simp only [add_pow]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro t ht
  simp_rw [← Finset.sum_mul, h t (by simpa using Finset.mem_range.mp ht)]

/-- Page 50 of Montgomery and Vaughan, section 24.1. In the regular head count,
put every tail coordinate in one common progression. The remaining factor is
the unshifted moment at the length of the progression. -/
theorem regular_progression_moment {p n P : ℕ} [hp : Fact p.Prime] (hn : n < p)
    (hP : P ≤ p ^ n) (a : ℤ) (s : Finset (Fin n → Fin P))
    (hreg : ∀ u ∈ s, Function.Injective fun i => ((u i).val : ZMod p))
    (b M : ℕ) :
    let H (u : Fin n → Fin P) (j : Fin n) := ∑ i, ((u i).val : ℤ) ^ (j.val + 1)
    let T (x : Fin b → Fin M) (j : Fin n) :=
      ∑ i, (a + p * ((x i).val : ℤ)) ^ (j.val + 1)
    let B (x : Fin b → Fin M) (j : Fin n) := ∑ i, ((x i).val : ℤ) ^ (j.val + 1)
    (∑ u ∈ s, ∑ v ∈ s, ∑ x : Fin b → Fin M, ∑ y : Fin b → Fin M,
        if H u + T y = H v + T x then (1 : ℝ) else 0) ≤
      (P : ℝ) ^ n * ((n.factorial * p ^ (n * (n - 1) / 2) : ℕ) : ℝ) *
        ∑ x : Fin b → Fin M, ∑ y : Fin b → Fin M, if B x = B y then (1 : ℝ) else 0 := by
  classical
  intro H T B
  refine le_trans ?_ (regular_conditioned_count hn hP a s hreg B)
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  by_cases h : H u + T y = H v + T x
  · rw [ite_eq_left h, ite_eq_left]
    intro j
    let left : Fin n ⊕ Fin b → ℤ :=
      Sum.elim (fun i => ((u i).val : ℤ)) (fun i => a + p * ((y i).val : ℤ))
    let right : Fin n ⊕ Fin b → ℤ :=
      Sum.elim (fun i => ((v i).val : ℤ)) (fun i => a + p * ((x i).val : ℤ))
    have hm (t : ℕ) (ht : t ≤ j.val+1) : ∑ i, left i ^ t = ∑ i, right i ^ t := by
      cases t with
      | zero => simp
      | succ t =>
        have ht' : t < n := by omega
        simpa only [H, T, Pi.add_apply, left, right, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
          congrFun h (⟨t, ht'⟩ : Fin n)
    have hshift := equal_moments_translate left right (-a) _ hm
    simp only [left, right, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← sub_eq_add_neg, add_sub_cancel_left,
      mul_pow, ← Finset.mul_sum] at hshift
    dsimp only [B]
    linear_combination hshift
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

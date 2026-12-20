module

public import LeanLab.ExceptionalSet.KarLemma1Conditioning

/-! Conditioning tuples with few distinct head residues. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Simultaneously concentrate a restricted block and an unrestricted block
in one residue class. -/
theorem two_block_color_bound {R : Type*} [Fintype R] [Nonempty R]
    (T : Finset R) (z : R → ℂ) (m k : ℕ) :
    ‖∑ r ∈ T, z r‖^(2*m) * ‖∑ r, z r‖^(2*k) ≤
      (T.card : ℝ)^(2*m) * (Fintype.card R : ℝ)^(2*k) * ∑ r, ‖z r‖^(2*(m+k)) := by
  classical
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (fun a => ‖z a‖) Finset.univ_nonempty
  have h (U : Finset R) : ‖∑ a ∈ U, z a‖ ≤ (U.card : ℝ) * ‖z r‖ := by
    calc
      _ ≤ ∑ a ∈ U, ‖z a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ U, ‖z r‖ := Finset.sum_le_sum fun a _ => hr a (Finset.mem_univ a)
      _ = _ := by simp
  have hR := h Finset.univ
  rw [Finset.card_univ] at hR
  calc
    _ ≤ ((T.card : ℝ) * ‖z r‖)^(2*m) * ((Fintype.card R : ℝ) * ‖z r‖)^(2*k) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h T) _) (pow_le_pow_left₀ (norm_nonneg _) hR _)
        (by positivity) (by positivity)
    _ = (T.card : ℝ)^(2*m) * (Fintype.card R : ℝ)^(2*k) * ‖z r‖^(2*(m+k)) := by
      rw [Nat.mul_add, pow_add, mul_pow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun a => ‖z a‖^(2*(m+k))) (fun _ _ => by positivity)
        (Finset.mem_univ r)) (by positivity)

/-- If the first block lies in prescribed residue classes, the two blocks
can both be conditioned on a single class. -/
theorem restricted_classes_moment {G R X : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype R] [DecidableEq R] [Nonempty R] (s : Finset X) (c : X → R) (T : Finset R)
    (V : X → G) (m k : ℕ) :
    let t := s.filter fun x => c x ∈ T
    headTailMoment (fun u : Fin m → t => ∑ i, V (u i)) V s k ≤
      (T.card : ℝ)^(2*m) * (Fintype.card R : ℝ)^(2*k) *
        ∑ r : R, headTailMoment (fun _ : Unit => (0:G)) V (s.filter fun x => c x = r) (m+k) := by
  classical
  intro t
  let piece (r : R) := s.filter fun x => c x = r
  let Z (ψ : AddChar G ℂ) (r : R) := ∑ x ∈ piece r, ψ (V x)
  let A (u : Fin m → t) := ∑ i, V (u i)
  let C := (T.card : ℝ)^(2*m) * (Fintype.card R : ℝ)^(2*k)
  have hA (ψ : AddChar G ℂ) : (∑ u, ψ (A u)) = (∑ r ∈ T, Z ψ r)^m := by
    have hprod (u : Fin m → t) : ψ (A u) = ∏ i, ψ (V (u i)) := by
      exact map_prod ψ.toMonoidHom (fun i => Multiplicative.ofAdd (V (u i))) Finset.univ
    have hsplit : ∑ r ∈ T, Z ψ r = ∑ x ∈ t, ψ (V x) := by
      have hf : ∀ x ∈ t, c x ∈ T := fun x hx => (Finset.mem_filter.mp hx).2
      rw [← Finset.sum_fiberwise_of_maps_to hf]
      apply Finset.sum_congr rfl
      intro r hr
      have he : piece r = t.filter (fun x => c x = r) := by
        ext x
        simp [piece, t]
        aesop
      simp only [Z, he]
    simp_rw [hprod]
    rw [hsplit, ← Finset.sum_coe_sort t (fun x => ψ (V x)), Fintype.sum_pow]
  have hS (ψ : AddChar G ℂ) : (∑ r : R, Z ψ r) = ∑ x ∈ s, ψ (V x) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left (a := (Fintype.card G : ℝ)) _ hG
  calc
    _ = ∑ ψ : AddChar G ℂ, ‖∑ u, ψ (A u)‖^2 * ‖∑ x ∈ s, ψ (V x)‖^(2*k) :=
      (headTailMoment_fourier A V s k).symm
    _ ≤ ∑ ψ : AddChar G ℂ, C * ∑ r, ‖Z ψ r‖^(2*(m+k)) := by
      apply Finset.sum_le_sum
      intro ψ _
      rw [hA, norm_pow, ← pow_mul, Nat.mul_comm m 2, ← hS]
      exact two_block_color_bound T (Z ψ) m k
    _ = C * ∑ r, ∑ ψ : AddChar G ℂ, ‖Z ψ r‖^(2*(m+k)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      have h (r : R) := headTailMoment_fourier (fun _ : Unit => (0:G)) V (piece r) (m+k)
      simp only [AddChar.map_zero_eq_one, Fintype.sum_unique, norm_one, one_pow, one_mul] at h
      simp only [Z, h, ← Finset.mul_sum]
      ring

/-- The restricted block estimate for actual natural power sum vectors. -/
theorem restricted_classes_moment_nat {n : ℕ} {R : Type*} {X : Type}
    [Fintype R] [DecidableEq R] [Nonempty R] (s : Finset X) (c : X → R) (T : Finset R)
    (V : X → Fin n → ℕ) (m k : ℕ) :
    let t := s.filter fun x => c x ∈ T
    headTailMoment (fun u : Fin m → t => ∑ i, V (u i)) V s k ≤
      (T.card : ℝ)^(2*m) * (Fintype.card R : ℝ)^(2*k) *
        ∑ r : R, headTailMoment (fun _ : Unit => (0 : Fin n → ℕ)) V
          (s.filter fun x => c x = r) (m+k) := by
  classical
  intro t
  let W := ∑ x ∈ s, ∑ i, V x i
  let Q := (m+k)*W+1
  have : NeZero Q := ⟨by dsimp [Q]; omega⟩
  let red (v : Fin n → ℕ) (j : Fin n) : ZMod Q := v j
  let V' (x : X) := red (V x)
  have hW (x : X) (hx : x ∈ s) (j : Fin n) : V x j ≤ W :=
    (Finset.single_le_sum (f := V x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun x => ∑ i, V x i) (fun _ _ => Nat.zero_le _) hx)
  have lift_count {H : Type} [Fintype H] (A : H → Fin n → ℕ) (a b : ℕ)
      (h : a+b = m+k) (hA : ∀ u j, A u j ≤ a*W) (v : Finset X) (hv : v ⊆ s) :
      headTailMoment (fun u => red (A u)) V' v b = headTailMoment A V v b := by
    let F (z : H × (Fin b → v)) := A z.1 + ∑ i, V (z.2 i)
    let F' (z : H × (Fin b → v)) := red (A z.1) + ∑ i, V' (z.2 i)
    have hval (z : H × (Fin b → v)) (j : Fin n) : F' z j = (F z j : ZMod Q) := by
      simp [F, F', red, V', Finset.sum_apply]
    have hbound (z : H × (Fin b → v)) (j : Fin n) : F z j < Q := by
      have hs : ∑ i, V (z.2 i) j ≤ b*W := by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hW _ (hv (z.2 i).property) j
      have ha := hA z.1 j
      simp only [F, Pi.add_apply, Finset.sum_apply, Q, ← h, Nat.add_mul]
      omega
    have hinj (u v : H × (Fin b → v)) : F' u = F' v ↔ F u = F v := by
      constructor
      · intro e
        funext j
        have he := congrArg ZMod.val (congrFun e j)
        simpa only [hval, ZMod.val_natCast, Nat.mod_eq_of_lt (hbound u j),
          Nat.mod_eq_of_lt (hbound v j)] using he
      · intro e
        funext j
        rw [hval, hval, e]
    change (∑ u, ∑ w, if F' u = F' w then (1:ℝ) else 0) = _
    simp_rw [hinj]
    rfl
  let A (u : Fin m → t) := ∑ i, V (u i)
  have hA (u : Fin m → t) (j : Fin n) : A u j ≤ m*W := by
    simpa [A, Finset.sum_apply] using Finset.sum_le_sum (s := Finset.univ)
      fun i _ => hW _ (Finset.mem_filter.mp (u i).property).1 j
  have hred (u : Fin m → t) : (∑ i, V' (u i)) = red (A u) := by
    funext j
    simp [V', red, A, Finset.sum_apply]
  have hzero : (0 : Fin n → ZMod Q) = red 0 := by ext; simp [red]
  have h := restricted_classes_moment s c T V' m k
  change headTailMoment (fun u : Fin m → t => ∑ i, V' (u i)) V' s k ≤ _ at h
  simp_rw [hred, hzero] at h
  rw [lift_count A m k rfl hA s (by rfl)] at h
  have hsingle (r : R) := lift_count (fun _ : Unit => 0) 0 (m+k) (by omega)
    (by simp) (s.filter fun x => c x = r) (Finset.filter_subset _ _)
  simpa only [hsingle] using h

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

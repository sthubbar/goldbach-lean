module

public import LeanLab.ExceptionalSet.KarLemma1Cover

/-! The regular and restricted residue covers. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- A configuration either has an injective selection of n positions, or every
color it uses lies in a set of exactly n minus one colors. -/
theorem positions_or_few_colors {n p m : ℕ} (hn : 0 < n) (hp : n-1 ≤ p)
    (c : Fin m → Fin p) :
    (∃ f : Fin n ↪ Fin m, Function.Injective (c ∘ f)) ∨
      ∃ T : Finset (Fin p), T.card = n-1 ∧ ∀ i, c i ∈ T := by
  classical
  let S := Finset.univ.image c
  have hmem (i : Fin m) : c i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  by_cases h : n ≤ S.card
  · left
    obtain ⟨t,ht,htn⟩ := Finset.exists_subset_card_eq h
    let g := (Finset.equivFinOfCardEq htn).symm
    have hpre (i : Fin n) : ∃ j, c j = (g i).val := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (ht (g i).property)
      exact ⟨j,hj⟩
    choose f hf using hpre
    have hi : Function.Injective (c ∘ f) := by
      intro i j hij
      apply g.injective
      apply Subtype.ext
      exact (hf i).symm.trans (hij.trans (hf j))
    exact ⟨⟨f, hi.of_comp⟩,hi⟩
  · right
    obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
      (show S.card ≤ n-1 by omega) (show n-1 ≤ (Finset.univ : Finset (Fin p)).card by simpa using hp)
    exact ⟨T,hT,fun i => hST (hmem i)⟩

/-- Sum the regular position choices and the small color sets separately.
Overlaps cost one Cauchy factor in each of the two covers. -/
theorem residue_cover_estimate {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {n m p : ℕ} (hn : 0 < n) (hp : n-1 ≤ p) (s : Finset X) (A : X → Y)
    (color : X → Fin m → Fin p) (G B : ℝ) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (good : ∀ f : Fin n ↪ Fin m, ∀ t : Finset X, (∀ x ∈ t, Function.Injective (color x ∘ f)) →
      (∑ x ∈ t, ∑ y ∈ t, if A x = A y then (1:ℝ) else 0) ≤ G)
    (bad : ∀ T : Finset (Fin p), T.card = n-1 → ∀ t : Finset X,
      (∀ x ∈ t, ∀ i, color x i ∈ T) →
      (∑ x ∈ t, ∑ y ∈ t, if A x = A y then (1:ℝ) else 0) ≤ B) :
    (∑ x ∈ s, ∑ y ∈ s, if A x = A y then (1:ℝ) else 0) ≤
      2 * ((m : ℝ)^(2*n) * G + (p : ℝ)^(2*(n-1)) * B) := by
  classical
  let K (t : Finset X) := ∑ x ∈ t, ∑ y ∈ t, if A x = A y then (1:ℝ) else 0
  let g (f : Fin n ↪ Fin m) := s.filter fun x => Function.Injective (color x ∘ f)
  let bg (T : Finset (Fin p)) := s.filter fun x => ∀ i, color x i ∈ T
  let D := (Finset.univ : Finset (Fin p)).powersetCard (n-1)
  let S := Finset.univ.biUnion g
  let T := D.biUnion bg
  have htop (x : X) (hx : x ∈ s) : ∃ b ∈ (Finset.univ : Finset Bool), x ∈ cond b S T := by
    rcases positions_or_few_colors hn hp (color x) with ⟨f,hf⟩ | ⟨t,ht,hc⟩
    · exact ⟨true, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx,hf⟩⟩⟩
    · exact ⟨false, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨t,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ht⟩,Finset.mem_filter.mpr ⟨hx,hc⟩⟩⟩
  have cover {I : Type} (d : Finset I) (t : I → Finset X) (C : ℝ)
      (h : ∀ i ∈ d, K (t i) ≤ C) : K (d.biUnion t) ≤ (d.card : ℝ)^2 * C := by
    have h0 := collision_count_cover A (d.biUnion t) d t (fun x hx => Finset.mem_biUnion.mp hx)
    calc
      _ ≤ (d.card : ℝ) * ∑ i ∈ d, K (t i) := h0
      _ ≤ (d.card : ℝ) * ∑ _i ∈ d, C := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
      _ = _ := by simp [pow_two, mul_assoc]
  have goodBound (f : Fin n ↪ Fin m) : K (g f) ≤ G := by
    apply good f (g f)
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hS := cover (Finset.univ : Finset (Fin n ↪ Fin m)) g G (fun f _ => goodBound f)
  have hT := cover D bg B (fun t ht => bad t (Finset.mem_powersetCard.mp ht).2 _
    (fun x hx => (Finset.mem_filter.mp hx).2))
  have hcm : ((Finset.univ : Finset (Fin n ↪ Fin m)).card : ℝ) ≤ (m:ℝ)^n := by
    exact_mod_cast (show (Finset.univ : Finset (Fin n ↪ Fin m)).card ≤ m^n by
      simpa using Fintype.card_le_of_injective (fun f : Fin n ↪ Fin m => (f : Fin n → Fin m))
        DFunLike.coe_injective)
  have hcp : (D.card : ℝ) ≤ (p:ℝ)^(n-1) := by
    exact_mod_cast (show D.card ≤ p^(n-1) by simpa [D] using Nat.choose_le_pow p (n-1))
  have htop' := collision_count_cover A s Finset.univ (fun b : Bool => cond b S T) htop
  change _ ≤ _ * ∑ b : Bool, K (cond b S T) at htop'
  simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at htop'
  refine htop'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Nat.mul_comm 2 n, pow_mul, Nat.mul_comm 2 (n-1), pow_mul]
  exact add_le_add (hS.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcm 2) hG))
    (hT.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcp 2) hB))


end LeanLab.ExceptionalSet.U1539.KaracubaSplit

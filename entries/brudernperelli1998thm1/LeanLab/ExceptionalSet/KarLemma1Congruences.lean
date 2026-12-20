module

public import Mathlib

/-! Regular power sum congruences for the induction in Karacuba 1971, page 243.
See Montgomery and Vaughan, Multiplicative Number Theory III, pages 45 and 46,
Lemma 24.4, and Wooley, arXiv:1101.0574, Lemma 4.1.
AI wrote the Lean code. -/

@[expose] public section

-- Mathlib v4.35.0-rc3: this instance gives `ZMod p` a second negation that `ring` cannot see through.
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Newton identities recover the polynomial of the tuple over any coefficient ring
in which the first `n` positive integers are units. -/
private theorem product_eq_of_power_sums {R : Type*} [CommRing R] {n : ℕ}
    (hunit : ∀ k : ℕ, 0 < k → k ≤ n → IsUnit (k : R))
    (u v : Fin n → R)
    (h : ∀ j : Fin n, ∑ i, u i ^ (j.val + 1) = ∑ i, v i ^ (j.val + 1)) :
    ∏ i, (Polynomial.X - Polynomial.C (u i)) =
      ∏ i, (Polynomial.X - Polynomial.C (v i)) := by
  classical
  have hesymm (k : ℕ) (hk : k ≤ n) :
      MvPolynomial.aeval u (MvPolynomial.esymm (Fin n) R k) =
      MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) R k) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp
      · have hu := congrArg (MvPolynomial.aeval u) (MvPolynomial.mul_esymm_eq_sum (Fin n) R k)
        have hv := congrArg (MvPolynomial.aeval v) (MvPolynomial.mul_esymm_eq_sum (Fin n) R k)
        simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at hu hv
        apply (hunit k hpos hk).mul_left_cancel
        rw [hu, hv]
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
        rw [ih a.1 ha.2 (by omega)]
        congr 1
        have hb : a.2 - 1 < n := by omega
        have h1 := h ⟨a.2 - 1, hb⟩
        have e : a.2 - 1 + 1 = a.2 := by omega
        dsimp only at h1
        simp only [e] at h1
        simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
        exact h1
  have he : ∀ k ≤ n, (Multiset.map u Finset.univ.val).esymm k
      = (Multiset.map v Finset.univ.val).esymm k := by
    intro k hk
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) R k u,
      ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) R k v]
    exact hesymm k hk
  have hp : ((Multiset.map u Finset.univ.val).map fun t => Polynomial.X - Polynomial.C t).prod
      = ((Multiset.map v Finset.univ.val).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by have := Finset.mem_range.mp hj; omega)]
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map, Function.comp_def] using hp

/-- With distinct residues modulo a prime larger than the degree, the first power
sums at a common prime power determine a tuple up to a permutation. -/
theorem regular_power_sums_perm {p n d : ℕ} [hp : Fact p.Prime] (hn : n < p)
    (u v : Fin n → ZMod (p ^ (d + 1)))
    (hu : Function.Injective fun i => ((u i).val : ZMod p))
    (hv : Function.Injective fun i => ((v i).val : ZMod p))
    (h : ∀ j : Fin n, ∑ i, u i ^ (j.val + 1) = ∑ i, v i ^ (j.val + 1)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, u i = v (σ i) := by
  classical
  let red := ZMod.castHom (dvd_pow_self p (by omega : d + 1 ≠ 0)) (ZMod p)
  have hred (x : ZMod (p ^ (d + 1))) : red x = (x.val : ZMod p) := by
    exact (ZMod.cast_eq_val x)
  have hunit (a : ZMod (p ^ (d + 1))) (ha : red a ≠ 0) : IsUnit a := by
    have hnd : ¬ p ∣ a.val := fun hd => ha ((hred a).trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega : 0 < d+1)).mpr hnd
  have hpoly := product_eq_of_power_sums (fun k hk hk' =>
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega : 0 < d+1)).mpr
      (Nat.not_dvd_of_pos_of_lt hk (lt_of_le_of_lt hk' hn))) u v h
  have hmatch (i : Fin n) : ∃ j : Fin n, u i = v j := by
    have hroots := congrArg (Polynomial.eval (u i)) hpoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hroots
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at hroots
    have hres := congrArg red hroots.symm
    simp only [map_prod, map_sub, map_zero] at hres
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hres
    have hj' := sub_eq_zero.mp hj
    have hrest : IsUnit (∏ k ∈ Finset.univ.erase j, (u i - v k)) := by
      apply IsUnit.prod_iff.mpr
      intro k hk
      apply hunit
      rw [map_sub, sub_ne_zero, hj']
      intro eq
      apply (Finset.ne_of_mem_erase hk)
      apply hv
      simpa only [hred] using eq.symm
    refine ⟨j, sub_eq_zero.mp (hrest.mul_left_cancel ?_)⟩
    rw [mul_zero, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    exact hroots.symm
  choose f hf using hmatch
  have hinj : Function.Injective f := by
    intro i j hij
    apply hu
    dsimp only
    rw [hf i, hf j, hij]
  exact ⟨Equiv.ofBijective f hinj.bijective_of_finite, hf⟩

/-- Wooley Lemma 4.1 with all signs positive, a common shift absorbed into the
variables, and congruence moduli `p, p², ..., pⁿ`. -/
theorem regular_mixed_power_sums_card {n p : ℕ} [hp : Fact p.Prime] (hn : n < p)
    (s : Finset (Fin n → ZMod (p ^ n))) (m : Fin n → ℕ)
    (hreg : ∀ u ∈ s, Function.Injective fun i => ((u i).val : ZMod p))
    (hs : ∀ u ∈ s, ∀ j : Fin n,
      (∑ i, u i ^ (j.val + 1)).val % p ^ (j.val + 1) = m j) :
    s.card ≤ n.factorial * p ^ (n * (n - 1) / 2) := by
  classical
  cases n with
  | zero => simpa using s.card_le_univ
  | succ k =>
    let moment (u : Fin (k + 1) → ZMod (p ^ (k + 1))) (j : Fin (k + 1)) :=
      ∑ i, u i ^ (j.val + 1)
    let Codes := (j : Fin (k + 1)) → Fin (p ^ (k + 1 - (j.val + 1)))
    let code (u : Fin (k + 1) → ZMod (p ^ (k + 1))) : Codes := fun j =>
      ⟨(moment u j).val / p ^ (j.val + 1), by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show j.val + 1 + (k + 1 - (j.val + 1)) = k + 1 by omega]
        exact (moment u j).val_lt⟩
    have hfiber (c : Codes) :
        (s.filter fun u => code u = c).card ≤ (k + 1).factorial := by
      let t := s.filter fun u => code u = c
      change t.card ≤ _
      rcases t.eq_empty_or_nonempty with ht | ⟨v, hv⟩
      · simp [ht]
      have hv' := Finset.mem_filter.mp hv
      let orbit := Finset.univ.image (fun σ : Equiv.Perm (Fin (k+1)) => v ∘ σ)
      have hsub : t ⊆ orbit := by
        intro u hu
        obtain ⟨hus, huc⟩ := Finset.mem_filter.mp hu
        have heq (j : Fin (k+1)) : moment u j = moment v j := by
          apply ZMod.val_injective
          have hquot := congrArg Fin.val (congrFun (huc.trans hv'.2.symm) j)
          change (moment u j).val / p ^ (j.val + 1) =
            (moment v j).val / p ^ (j.val + 1) at hquot
          have hmod := (hs u hus j).trans (hs v hv'.1 j).symm
          change (moment u j).val % p ^ (j.val + 1) =
            (moment v j).val % p ^ (j.val + 1) at hmod
          calc
            _ = _ := (Nat.div_add_mod (moment u j).val (p ^ (j.val + 1))).symm
            _ = _ := by rw [hquot, hmod]
            _ = _ := Nat.div_add_mod _ _
        obtain ⟨σ, hσ⟩ := regular_power_sums_perm hn u v (hreg u hus) (hreg v hv'.1) heq
        exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, (funext hσ).symm⟩
      calc
        t.card ≤ orbit.card := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_image_le
        _ = _ := by simp [Fintype.card_perm]
    have hsize : Fintype.card Codes = p ^ ((k+1) * ((k+1)-1) / 2) := by
      dsimp [Codes]
      simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
      congr 1
      calc
        _ = ∑ j : Fin (k+1), (Fin.revPerm j).val := by
          apply Finset.sum_congr rfl
          intro j _
          rfl
        _ = ∑ j : Fin (k+1), j.val := Equiv.sum_comp Fin.revPerm Fin.val
        _ = _ := by simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) (k+1)).trans (Finset.sum_range_id (k+1))
    calc
      s.card ≤ (k+1).factorial * (Finset.univ : Finset Codes).card :=
        Finset.card_le_mul_card_image_of_maps_to (f := code)
          (fun _ _ => Finset.mem_univ _) _ (fun c _ => hfiber c)
      _ = _ := by rw [Finset.card_univ, hsize]

/-- The regular congruence bound on an interval of length at most `p ^ n`.
The common integral translation can be arbitrary. -/
theorem regular_shifted_interval_card {p n P : ℕ} [hp : Fact p.Prime] (hn : n < p)
    (hP : P ≤ p ^ n) (a : ℤ) (s : Finset (Fin n → Fin P))
    (m : (j : Fin n) → ZMod (p ^ (j.val + 1)))
    (hreg : ∀ u ∈ s, Function.Injective fun i => ((u i).val : ZMod p))
    (hs : ∀ u ∈ s, ∀ j : Fin n,
      ∑ i, (((u i).val : ZMod (p ^ (j.val + 1))) - a) ^ (j.val + 1) = m j) :
    s.card ≤ n.factorial * p ^ (n * (n - 1) / 2) := by
  classical
  cases n with
  | zero => simpa using s.card_le_univ
  | succ k =>
    let lift (u : Fin (k + 1) → Fin P) (i : Fin (k + 1)) : ZMod (p ^ (k + 1)) :=
      (u i).val - (a : ZMod (p ^ (k + 1)))
    have hinj : Function.Injective lift := by
      intro u v h
      funext i
      apply Fin.ext
      have he := congrFun h i
      change ((u i).val : ZMod (p ^ (k + 1))) - a = (v i).val - a at he
      have hval := congrArg ZMod.val (sub_left_inj.mp he)
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ((u i).isLt.trans_le hP),
        Nat.mod_eq_of_lt ((v i).isLt.trans_le hP)] using hval
    rw [← Finset.card_image_of_injective s hinj]
    apply regular_mixed_power_sums_card hn _ (fun j => (m j).val)
    · rintro _ hu
      obtain ⟨u, hus, rfl⟩ := Finset.mem_image.mp hu
      let red := ZMod.castHom (dvd_pow_self p (by omega : k+1 ≠ 0)) (ZMod p)
      have he (i : Fin (k+1)) : ((lift u i).val : ZMod p) = (u i).val - (a : ZMod p) := by
        calc
          _ = red (lift u i) := (ZMod.cast_eq_val _).symm
          _ = _ := by simp [lift, red, -ZMod.castHom_apply]
      intro i j hij
      apply hreg u hus
      exact sub_left_inj.mp ((he i).symm.trans (hij.trans (he j)))
    · rintro _ hu j
      obtain ⟨u, hus, rfl⟩ := Finset.mem_image.mp hu
      let red := ZMod.castHom (pow_dvd_pow p (show j.val + 1 ≤ k+1 by omega))
        (ZMod (p ^ (j.val + 1)))
      let t := ∑ i, lift u i ^ (j.val + 1)
      have he : red t = m j := by
        simpa [red, t, lift, -ZMod.castHom_apply] using hs u hus j
      have hv := congrArg ZMod.val he
      change t.val % p ^ (j.val + 1) = _
      rw [← ZMod.val_natCast]
      exact (congrArg ZMod.val (ZMod.cast_eq_val t).symm).trans hv

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

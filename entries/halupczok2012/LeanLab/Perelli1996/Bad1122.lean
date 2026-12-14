module

public import LeanLab.Perelli1996.CharacterMoment632
public import LeanLab.Perelli1996.CharacterTail632
public import LeanLab.Perelli1996.Decomp582a

/-!
P0083 Perelli 1996, pages 484 and 485, displays 19 through 24.
ROUTE BURST S79 burst-20261122 split of Char1122.leaf_bad_character_removal, display 24.
Display 20 and display 23 are new LEAFs; the step from them to 24, through the full
period Parseval bound of CharacterMoment632 and the totient factor of CharacterTail632,
is proved here.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Perelli1996.Bad1122
open Finset Real Polynomial MeasureTheory
open LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp582a
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

attribute [local instance] Classical.propDecidable

/-- Page 485 display 23, the Gauss sum bound τ(χ) ≪ q^(1/2) used there:
|τ(χ)| ≤ √q for every Dirichlet character mod q. Montgomery and Vaughan Theorem 9.10.
Proof copied from DERZ1997.Decomp1529c.gaussSum_norm_le. -/
theorem gaussSum_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ √q := by
  classical
  let e136 : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let G : ZMod q → ℂ := fun a => gaussSum χ (e136.mulShift a)
  have hortho (t : ZMod q) : ∑ a : ZMod q, e136 (t * a) = if t = 0 then (q : ℂ) else 0 := by
    by_cases ht : t = 0
    · simp [ht, e136]
    · rw [ite_eq_right ht]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ht)
  have hstar (x : ZMod q) : star (e136 x) = e136 (-x) := by
    simpa [e136, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv] using
      (Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle x))).symm
  have henergy : (∑ a : ZMod q, G a * star (G a)) =
      q * ∑ x : ZMod q, χ x * star (χ x) := by
    simp only [G, gaussSum, star_sum, star_mul, AddChar.mulShift_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    have hterm (a y : ZMod q) :
        χ x * e136 (a * x) * (star (e136 (a * y)) * star (χ y)) =
          (χ x * star (χ y)) * e136 ((x - y) * a) := by
      rw [hstar]
      calc
        _ = (χ x * star (χ y)) * (e136 (a * x) * e136 (-(a * y))) := by ring
        _ = _ := by rw [← AddChar.map_add_eq_mul]; congr 2 <;> ring
    simp_rw [hterm]
    simp_rw [← Finset.mul_sum, hortho]
    simp [sub_eq_zero, mul_ite]
    ring
  have hchars : (∑ x : ZMod q, χ x * star (χ x)) = (q.totient : ℂ) := by
    have ht (x : ZMod q) : χ x * star (χ x) = (1 : DirichletCharacter ℂ q) x := by
      by_cases hx : IsUnit x
      · change χ x * (starRingEnd ℂ) (χ x) = _
        rw [Complex.mul_conj', ← hx.unit_spec, χ.unit_norm_eq_one]
        simp [MulChar.one_apply hx]
      · simp [MulChar.map_nonunit _ hx]
    simp_rw [ht]
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  rw [hchars] at henergy
  change (∑ a : ZMod q, G a * (starRingEnd ℂ) (G a)) = _ at henergy
  simp_rw [Complex.mul_conj'] at henergy
  have hreal : (∑ a : ZMod q, ‖G a‖ ^ 2) = (q : ℝ) * q.totient := by
    exact_mod_cast henergy
  have hunit (u : (ZMod q)ˣ) : ‖G u‖ = ‖gaussSum χ e136‖ := by
    dsimp [G]
    rw [gaussSum_mulShift_eq, norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
  have htriv : (∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re) = (q.totient : ℝ) := by
    have h := MulChar.sum_one_eq_card_units (R := ZMod q) (R' := ℂ)
    rw [ZMod.card_units_eq_totient] at h
    have hh := congrArg (fun z : ℂ => Complex.reCLM z) h
    rw [map_sum] at hh
    simpa using hh
  have hlow : (q.totient : ℝ) * ‖gaussSum χ e136‖ ^ 2 ≤ ∑ a : ZMod q, ‖G a‖ ^ 2 := by
    calc
      _ = ∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re * ‖gaussSum χ e136‖ ^ 2 := by
        rw [← Finset.sum_mul, htriv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : IsUnit a
        · rw [← ha.unit_spec, MulChar.one_apply (Units.isUnit ha.unit), Complex.one_re, one_mul,
            hunit]
        · rw [MulChar.map_nonunit _ ha, Complex.zero_re, zero_mul]
          positivity
  have hpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  change ‖gaussSum χ e136‖ ^ 2 ≤ (q : ℝ)
  rw [hreal] at hlow
  nlinarith


/-- Page 484, additive characters through multiplicative ones: for a unit m mod q,
e(m/q) = φ(q)⁻¹ ∑_χ χ(m⁻¹) τ(χ). Proof copied from DERZ1997.Decomp1529c. -/
theorem stdAddChar_eq_sum_gauss {q : ℕ} [NeZero q] {m : ZMod q} (hm : IsUnit m) :
    ZMod.stdAddChar m = (1 / (q.totient : ℂ)) *
      ∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * gaussSum χ ZMod.stdAddChar := by
  unfold gaussSum
  have h_inner : ∀ χ : DirichletCharacter ℂ q,
      χ m⁻¹ * ∑ a : ZMod q, χ a * ZMod.stdAddChar a =
      ∑ a : ZMod q, χ m⁻¹ * (χ a * ZMod.stdAddChar a) := by
    intro χ
    rw [Finset.mul_sum]
  simp_rw [h_inner]
  rw [Finset.sum_comm]
  have h_sum : ∀ a : ZMod q,
      ∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * (χ a * ZMod.stdAddChar a) =
      (∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * χ a) * ZMod.stdAddChar a := by
    intro a
    have : (fun χ : DirichletCharacter ℂ q => χ m⁻¹ * (χ a * ZMod.stdAddChar a)) = (fun χ : DirichletCharacter ℂ q => (χ m⁻¹ * χ a) * ZMod.stdAddChar a) := by
      ext χ
      rw [mul_assoc]
    rw [this, Finset.sum_mul]
  simp_rw [h_sum]
  have h_char_sum : ∀ a : ZMod q, ∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * χ a = if m = a then (q.totient : ℂ) else 0 := by
    intro a
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm]
  simp_rw [h_char_sum]
  have h_eval : ∑ a : ZMod q, (if m = a then (q.totient : ℂ) else 0) * ZMod.stdAddChar a = (q.totient : ℂ) * ZMod.stdAddChar m := by
    rw [Finset.sum_eq_single m]
    · split_ifs with h_if
      · rfl
      · contradiction
    · intro b _ hb
      split_ifs with h_if
      · exact False.elim (hb h_if.symm)
      · rw [zero_mul]
    · intro h
      exfalso
      exact h (Finset.mem_univ m)
  rw [h_eval, ← mul_assoc]
  have h_div : (1 / (q.totient : ℂ)) * (q.totient : ℂ) = 1 := by
    rw [one_div, inv_mul_cancel₀]
    have h_totient_pos : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
    exact_mod_cast ne_of_gt h_totient_pos
  rw [h_div, one_mul]

/-- χ(m⁻¹) = χ⁻¹(m) at a unit m. -/
theorem char_inv_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {m : ZMod q} (hm : IsUnit m) : χ m⁻¹ = χ⁻¹ m := by
  rw [MulChar.inv_apply, ← hm.unit_spec, Ring.inverse_unit, ZMod.inv_coe_unit]

/-- Page 484, the character expansion coefficient: for units A and m mod q,
∑_χ χ(A) τ(χ̄) χ(m) = φ(q) e(Am/q). -/
theorem coeff_unit {q : ℕ} [NeZero q] {A m : ZMod q} (hA : IsUnit A) (hm : IsUnit m) :
    ∑ χ : DirichletCharacter ℂ q, χ A * gaussSum χ⁻¹ ZMod.stdAddChar * χ m =
      (q.totient : ℂ) * ZMod.stdAddChar (A * m) := by
  have hAm : IsUnit (A * m) := hA.mul hm
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ A * gaussSum χ⁻¹ ZMod.stdAddChar * χ m =
      (fun ψ : DirichletCharacter ℂ q => ψ (A * m)⁻¹ * gaussSum ψ ZMod.stdAddChar) χ⁻¹ := by
    intro χ
    simp only
    rw [char_inv_unit χ⁻¹ hAm, inv_inv, map_mul]
    ring
  simp_rw [h1]
  have hre : (∑ x : DirichletCharacter ℂ q, x⁻¹ (A * m)⁻¹ * gaussSum x⁻¹ ZMod.stdAddChar) =
      ∑ ψ : DirichletCharacter ℂ q, ψ (A * m)⁻¹ * gaussSum ψ ZMod.stdAddChar :=
    Fintype.sum_equiv (Equiv.inv _) _ _ (fun x => rfl)
  rw [hre]
  rw [stdAddChar_eq_sum_gauss hAm, ← mul_assoc]
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  field_simp

/-- e(n(a/q + η)) = e(an/q) e(nη), with e(an/q) as the standard additive character. -/
theorem e_split (q : ℕ) [NeZero q] (a : ℤ) (n : ℕ) (η : ℝ) :
    Kernel.e ((n : ℝ) * ((a : ℝ) / q + η)) =
      ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) * Kernel.e ((n : ℝ) * η) := by
  have h := ZMod.stdAddChar_coe (N := q) (a * n)
  push_cast at h
  rw [h]
  unfold Kernel.e
  rw [← Complex.exp_add]
  congr 1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  push_cast
  field_simp

/-- τ(χ₀) = c_q(1) = μ(q), from Ramanujan103.ramanujanSum_coprime. -/
theorem gaussSum_one' {q : ℕ} [NeZero q] :
    gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar = (ArithmeticFunction.moebius q : ℂ) := by
  classical
  have hsum : gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar =
      Ramanujan103.ramanujanSum q 1 := by
    unfold gaussSum Ramanujan103.ramanujanSum
    rw [Finset.sum_filter]
    apply Finset.sum_bij (fun a _ => a.val)
    · intro a _
      exact Finset.mem_range.mpr a.val_lt
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro b hb
      refine ⟨(b : ZMod q), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
    · intro a _
      have hcop : IsUnit a ↔ Nat.Coprime a.val q := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      by_cases ha : IsUnit a
      · rw [MulChar.one_apply ha, one_mul, if_pos (hcop.mp ha)]
        have he := ZMod.stdAddChar_coe (N := q) (a.val : ℤ)
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at he
        rw [he]
        unfold Kernel.e
        congr 1
        push_cast
        ring
      · rw [MulChar.map_nonunit _ ha, zero_mul, if_neg (fun h => ha (hcop.mpr h))]
  rw [hsum]
  exact Ramanujan103.ramanujanSum_coprime q 1 (NeZero.pos q) (Nat.coprime_one_right q)

/-- Page 484 before display 16, the exact character expansion of R(η,q,a): the
difference from φ(q)⁻¹ ∑_χ χ(a) τ(χ̄) W(χ,η) is the sum over n ≤ M not coprime to q. -/
theorem expansion_identity (M q : ℕ) [NeZero q] (a : ℤ) (hA : IsUnit (a : ZMod q)) (η : ℝ) :
    characterRemainder M q a η - (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * twistedRemainder M χ η =
      ∑ n ∈ range (M + 1), if IsUnit (n : ZMod q) then 0 else
        (Λ n : ℂ) * Kernel.e ((n : ℝ) * ((a : ℝ) / q + η)) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  set A : ZMod q := (a : ZMod q)
  have hc : ∀ n : ℕ, ∑ χ : DirichletCharacter ℂ q, χ A * gaussSum χ⁻¹ ZMod.stdAddChar * χ n =
      if IsUnit (n : ZMod q) then (q.totient : ℂ) * ZMod.stdAddChar (A * (n : ZMod q)) else 0 := by
    intro n
    split_ifs with hn
    · exact coeff_unit hA hn
    · apply Finset.sum_eq_zero; intro χ _; rw [MulChar.map_nonunit χ hn, mul_zero]
  have hsplit : ∀ χ : DirichletCharacter ℂ q,
      χ A * gaussSum χ⁻¹ ZMod.stdAddChar * twistedRemainder M χ η =
      (∑ n ∈ range (M + 1), (Λ n : ℂ) * Kernel.e ((n : ℝ) * η) *
        (χ A * gaussSum χ⁻¹ ZMod.stdAddChar * χ n)) -
      (if χ = 1 then χ A * gaussSum χ⁻¹ ZMod.stdAddChar * Kernel.T 0 (M + 1) η else 0) := by
    intro χ
    unfold twistedRemainder
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro n _; ring
    · split_ifs <;> simp
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hc]
  rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q), if_pos (Finset.mem_univ _),
    MulChar.one_apply hA, inv_one, gaussSum_one']
  unfold characterRemainder primeSum
  rw [mul_sub, Finset.mul_sum]
  have hterm : ∀ n ∈ range (M + 1), (Λ n : ℂ) * Kernel.e ((n : ℝ) * ((a : ℝ) / q + η)) -
      1 / (q.totient : ℂ) * ((Λ n : ℂ) * Kernel.e ((n : ℝ) * η) *
        (if IsUnit (n : ZMod q) then (q.totient : ℂ) * ZMod.stdAddChar (A * (n : ZMod q)) else 0)) =
      if IsUnit (n : ZMod q) then 0 else (Λ n : ℂ) * Kernel.e ((n : ℝ) * ((a : ℝ) / q + η)) := by
    intro n _
    rw [e_split q a n η]
    split_ifs
    · field_simp; ring
    · ring
  rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  push_cast
  ring

/-- For a prime p, ∑_{n ≤ M, p | n} Λ(n) = log p^K ≤ log(M+1) with K = ⌊log_p M⌋. -/
theorem prime_multiple_vonMangoldt_le (M p : ℕ) (hp : p.Prime) :
    (∑ n ∈ range (M + 1), if p ∣ n then Λ n else 0) ≤ Real.log (M + 1) := by
  set g : ℕ → ℝ := fun n => if p ∣ n then Λ n else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  set K := Nat.log p M
  have hsub : (range (M + 1)).filter (fun n => g n ≠ 0) ⊆ (p ^ K).divisors := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnM, hgn⟩ := hn
    have hpn : p ∣ n := by by_contra h; simp [hg, h] at hgn
    have hΛ : Λ n ≠ 0 := by simpa [hg, hpn] using hgn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ
    obtain ⟨r, k, hr, hk, hrk⟩ := hΛ
    have hr' : r.Prime := hr.nat_prime
    have hpr : p = r := by
      have : p ∣ r := hp.dvd_of_dvd_pow (hrk ▸ hpn)
      exact (Nat.prime_dvd_prime_iff_eq hp hr').mp this
    subst hpr
    have hkK : k ≤ K := Nat.le_log_of_pow_le hp.one_lt (by omega)
    rw [Nat.mem_divisors]
    exact ⟨hrk ▸ pow_dvd_pow p hkK, pow_ne_zero _ hp.ne_zero⟩
  calc (∑ n ∈ range (M + 1), g n) = ∑ n ∈ (range (M + 1)).filter (fun n => g n ≠ 0), g n :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ n ∈ (p ^ K).divisors, g n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg0 n)
    _ ≤ ∑ n ∈ (p ^ K).divisors, Λ n := by
        apply Finset.sum_le_sum; intro n _; simp only [hg]; split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ((p ^ K : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log (M + 1) := by
        have hle : p ^ K ≤ M + 1 := by
          rcases Nat.eq_zero_or_pos M with h | h
          · simp [K, h]
          · exact (Nat.pow_log_le_self p h.ne').trans (Nat.le_succ M)
        apply Real.log_le_log (by exact_mod_cast pow_pos hp.pos K)
        exact_mod_cast hle

/-- ∑_{n ≤ M, (n,q) > 1} Λ(n) ≤ ω(q) log(M+1) ≤ 2 log q log(M+1). -/
theorem nonunit_vonMangoldt_le (M q : ℕ) [NeZero q] :
    (∑ n ∈ range (M + 1), if IsUnit (n : ZMod q) then 0 else Λ n) ≤
      2 * Real.log q * Real.log (M + 1) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hpt : ∀ n ∈ range (M + 1), (if IsUnit (n : ZMod q) then 0 else Λ n) ≤
      ∑ p ∈ q.primeFactors, if p ∣ n then Λ n else 0 := by
    intro n _
    split_ifs with hu
    · apply Finset.sum_nonneg; intro p _; split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    · rw [ZMod.isUnit_iff_coprime] at hu
      obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hu
      have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq0⟩
      have := Finset.single_le_sum (f := fun p => if p ∣ n then Λ n else 0)
        (fun p _ => by
          show 0 ≤ (if p ∣ n then Λ n else 0)
          split_ifs
          · exact ArithmeticFunction.vonMangoldt_nonneg
          · exact le_rfl) hmem
      simpa [hpn] using this
  have hcardlog : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log q := by
    have h1 : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
      Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h2 : ∏ p ∈ q.primeFactors, p ≤ q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.prod_primeFactors_dvd q)
    have h3 : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ q := by exact_mod_cast h1.trans h2
    have := Real.log_le_log (by positivity) h3
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
  have hlog2 := Real.log_two_gt_d9
  have hlogM : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by have := M.cast_nonneg (α := ℝ); linarith)
  have hcard : (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
    have : (0 : ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
    nlinarith
  calc (∑ n ∈ range (M + 1), if IsUnit (n : ZMod q) then 0 else Λ n)
      ≤ ∑ n ∈ range (M + 1), ∑ p ∈ q.primeFactors, if p ∣ n then Λ n else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ range (M + 1), if p ∣ n then Λ n else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (M + 1) := by
        apply Finset.sum_le_sum; intro p hp
        exact prime_multiple_vonMangoldt_le M p (Nat.prime_of_mem_primeFactors hp)
    _ = (q.primeFactors.card : ℝ) * Real.log (M + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log q * Real.log (M + 1) := by gcongr

/-- Page 484, the prime powers p^k ≤ M with p | q contribute at most
2 log q log(M+1) to the character expansion of R(η,q,a). -/
theorem char_expansion_error (M q : ℕ) [NeZero q] (a : ℤ) (hcop : Nat.Coprime a.natAbs q) (η : ℝ) :
    ‖characterRemainder M q a η - (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * twistedRemainder M χ η‖ ≤
      2 * Real.log q * Real.log (M + 1) := by
  have hA : IsUnit (a : ZMod q) := by
    have hu : IsUnit ((a.natAbs : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    rcases Int.natAbs_eq a with h | h
    · rw [h]; simpa using hu
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact hu.neg
  rw [expansion_identity M q a hA η]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans
    (nonunit_vonMangoldt_le M q))
  split_ifs
  · simp
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    unfold Kernel.e
    rw [Complex.norm_exp]
    simp

/-- Page 485 display 23, pointwise form: the expansion, Cauchy Schwarz over the good
characters and over the bad characters with |τ(χ)|² ≤ q and at most φ(q) characters. -/
theorem pointwise_bound (M q : ℕ) [NeZero q] (a : ℤ) (hcop : Nat.Coprime a.natAbs q)
    (p : DirichletCharacter ℂ q → Prop) (η : ℝ) :
    ‖characterRemainder M q a η‖ ^ 2 ≤
      3 * ((q : ℝ) / q.totient * ∑ χ ∈ univ.filter p, ‖twistedRemainder M χ η‖ ^ 2 +
        (q : ℝ) / (q.totient : ℝ) ^ 2 * ((univ.filter (fun χ => ¬ p χ)).card : ℝ) *
          ∑ χ ∈ univ.filter (fun χ => ¬ p χ), ‖twistedRemainder M χ η‖ ^ 2 +
        (2 * Real.log q * Real.log (M + 1)) ^ 2) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  set u : DirichletCharacter ℂ q → ℂ := fun χ =>
    χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * twistedRemainder M χ η with hudef
  have hu : ∀ χ, ‖u χ‖ ≤ √(q : ℝ) * ‖twistedRemainder M χ η‖ := by
    intro χ
    simp only [hudef, norm_mul]
    have h1 : ‖χ (a : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h2 := gaussSum_norm_le χ⁻¹
    have h3 := norm_nonneg (twistedRemainder M χ η)
    calc _ ≤ 1 * √(q : ℝ) * ‖twistedRemainder M χ η‖ := by gcongr
      _ = _ := by ring
  have hcs : ∀ s : Finset (DirichletCharacter ℂ q),
      ‖∑ χ ∈ s, u χ‖ ^ 2 ≤ (s.card : ℝ) * q * ∑ χ ∈ s, ‖twistedRemainder M χ η‖ ^ 2 := by
    intro s
    calc ‖∑ χ ∈ s, u χ‖ ^ 2 ≤ (∑ χ ∈ s, √(q : ℝ) * ‖twistedRemainder M χ η‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => hu χ)
      _ ≤ (s.card : ℝ) * ∑ χ ∈ s, (√(q : ℝ) * ‖twistedRemainder M χ η‖) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ _
          rw [mul_pow, Real.sq_sqrt hq0]
          ring
  have hcard : ((univ.filter p).card : ℝ) ≤ q.totient := by
    have h1 : (univ.filter p).card ≤ (univ : Finset (DirichletCharacter ℂ q)).card :=
      card_filter_le _ _
    have h2 : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    exact_mod_cast h2 ▸ h1
  have hE := char_expansion_error M q a hcop η
  set K := 2 * Real.log q * Real.log (M + 1)
  set G := univ.filter p
  set Bd := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ p χ)
  set SG := ∑ χ ∈ G, ‖twistedRemainder M χ η‖ ^ 2
  set SB := ∑ χ ∈ Bd, ‖twistedRemainder M χ η‖ ^ 2
  have hSG : 0 ≤ SG := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨x, hxd⟩ : ∃ x : ℂ, x = (1 / (q.totient : ℂ)) * ∑ χ ∈ G, u χ := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : ℂ, y = (1 / (q.totient : ℂ)) * ∑ χ ∈ Bd, u χ := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z : ℂ,
      z = characterRemainder M q a η - (1 / (q.totient : ℂ)) * ∑ χ, u χ := ⟨_, rfl⟩
  have hR : characterRemainder M q a η = x + y + z := by
    have hs : ∑ χ, u χ = ∑ χ ∈ G, u χ + ∑ χ ∈ Bd, u χ :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hxd, hyd, hzd, hs]
    ring
  have hinv : ‖(1 / (q.totient : ℂ))‖ = 1 / (q.totient : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  have hx : ‖x‖ ^ 2 ≤ (q : ℝ) / q.totient * SG := by
    calc ‖x‖ ^ 2 = (1 / (q.totient : ℝ)) ^ 2 * ‖∑ χ ∈ G, u χ‖ ^ 2 := by
          rw [hxd, norm_mul, hinv, mul_pow]
      _ ≤ (1 / (q.totient : ℝ)) ^ 2 * ((G.card : ℝ) * q * SG) := by gcongr; exact hcs G
      _ ≤ (1 / (q.totient : ℝ)) ^ 2 * ((q.totient : ℝ) * q * SG) := by gcongr
      _ = _ := by field_simp
  have hy : ‖y‖ ^ 2 ≤ (q : ℝ) / (q.totient : ℝ) ^ 2 * (Bd.card : ℝ) * SB := by
    calc ‖y‖ ^ 2 = (1 / (q.totient : ℝ)) ^ 2 * ‖∑ χ ∈ Bd, u χ‖ ^ 2 := by
          rw [hyd, norm_mul, hinv, mul_pow]
      _ ≤ (1 / (q.totient : ℝ)) ^ 2 * ((Bd.card : ℝ) * q * SB) := by gcongr; exact hcs Bd
      _ = _ := by ring
  have hz : ‖z‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hzd ▸ hE) 2
  have htri : ‖characterRemainder M q a η‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    rw [hR]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have h0 : 0 ≤ ‖characterRemainder M q a η‖ := norm_nonneg _
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  have hz0 := norm_nonneg z
  have hsq : ‖characterRemainder M q a η‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]
  linarith

/-- A bad character integral over |η| ≤ 1/(qQ) is at most the full period integral. -/
theorem arc_le_full_period (M q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (r : ℝ)
    (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    (∫ η in (-r)..r, ‖twistedRemainder M χ η‖ ^ 2) ≤
      ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖twistedRemainder M χ η‖ ^ 2 := by
  have hcont : Continuous (fun η => ‖twistedRemainder M χ η‖ ^ 2) :=
    ((continuous_twistedRemainder M χ).norm).pow 2
  apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) hr2
  · exact Filter.Eventually.of_forall (fun η => by positivity)
  · exact hcont.intervalIntegrable _ _

end
end LeanLab.Perelli1996.Bad1122

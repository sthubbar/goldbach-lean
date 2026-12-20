module

public import LeanLab.ExceptionalSet.KnapowskiSections78_1129
public import LeanLab.Linnik1951.Mellin473

/-!
Split of the LEAF `KnapowskiSections78_1129.leaf_knapowski_display72_to_21_1129`,
Knapowski 1962 page 176 from display (7.2) on, page 177, section 8.

Source read on the rendered page images, pages 176 and 177: S. Knapowski, On
Linnik's theorem concerning exceptional L-zeros, Publ. Math. Debrecen 9 (1962)
168 to 178, https://publi.math.unideb.hu/paper/2861 . In Lean `X` is the
printed `kU`, `m` is the printed `k`, `δ₁ = 1 - β₁`, and the Mellin parameter
printed `X = (kU)^(-3/2)` is `Y = X ^ (-3/2)` here.

Printed steps and the LEAF for each.
* Page 176, the two displays after the definition of `S` and `a_n`: the
  counting argument, `S P ≤ 2 (c₃₂ + 2) / c₃₁ · T` with `P` the sum (7.2) and
  `T` the sum of `a_n / n` over `(kU)^c₃₁ ≤ n ≤ (kU)^(c₃₂ + 2)`.
  `leaf_d72_count_1129`, MEDIUM.
* Page 176 last display, cited to Prachar page 362: the hyperbola formula for
  the sum of `a_n / n`. `leaf_d72_prachar362_1129`, MEDIUM.
* Page 177, the Mellin identity for the sum of `a_n n^(-β₁) e^(-Yn)` on
  `σ = 2`. `leaf_d72_mellin_1129`, MEDIUM.
* Page 177, display (8.1), moving the line to `σ = -1/2` by the theorem of
  residues: the residues at `s = 1`, `s = β₁` which vanishes, and
  `s = β₁ - 1`. `leaf_d72_contour_shift_1129`, HARD.
* Page 177, display (8.1), the `O((kU)^(-1/2))`: the residue at `β₁ - 1` and
  the integral on `σ = -1/2` are small. `leaf_d72_shifted_bound_1129`, HARD.
* Page 177, display (8.2): the tail `n > (kU)^2` is at most `c₃₉ / kU`.
  `leaf_d72_tail82_1129`, split off as EASY and PROVED in this file.
* Page 177, the rest: the head bound by `(kU)^(2δ₁) S`, the inequality
  `S > c₄₁ L(1, χ₁) / δ₁ - c₄₂ / (kU)^(1/2)`, the combination with (7.3) and
  (1.4)'. PROVED here as `knapowski_display72_to_21_of_display81_1129`, with
  `a_n ≥ 0`, `a_1 = 1` and `Γ(δ) ≥ 3 / (4 δ)` PROVED.

DECISION 1. The shift to `σ = -1/2` is stated for `3/4 ≤ β₁` only: for
`β₁ = 1/2` the pole of `Γ(s - β₁)` at `s = -1/2` lies on the new line, and the
print tacitly has `β₁` near 1. The assembly treats `β₁ < 3/4` directly, as
there `δ₁ log X > 1/4`.
DECISION 2. The print divides by `S` using `S ≥ a_1 = 1`; the same is done
here. The print's last step, `exp (- c₄₃ λ) < δ₁ log kU + log kU / kU`, is
done here with the error `log X / X` of the Prachar formula absorbed by (1.4)'.
DECISION 3. If `L(1, χ₁)` had negative real part the bound for `S` would be
void; the assembly uses only the positive part of `L(1, χ₁)`, so no sign fact
about `L(1, χ₁)` is needed.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

/-- Knapowski 1962 page 176: `a_n = ∑_{d ∣ n} χ₁(d)`, real for a real character;
the real part is taken so that it is a real number for every character.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re

/-- Knapowski 1962 page 177: the integrand `Y^(β₁ - s) Γ(s - β₁) ζ(s) L(s, χ₁)`
of the Mellin identity before display (8.1), with the printed `X` named `Y`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ :=
  (Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s

/-! ## Elementary facts used on page 177 -/

/-- The values of a real character are `0`, `1` or `-1`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapChar_trichotomy1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1)
    (x : ZMod m) : χ₁ x = 0 ∨ χ₁ x = 1 ∨ χ₁ x = -1 := by
  by_cases hu : IsUnit x
  · have h2 : χ₁ x * χ₁ x = 1 := by
      rw [← MulChar.mul_apply, hq, MulChar.one_apply hu]
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (MulChar.map_nonunit χ₁ hu)

/-- A partial geometric sum of `r ∈ {0, 1, -1}` is nonnegative.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem geom_sum_trichotomy_nonneg1129 {r : ℝ} (hr : r = 0 ∨ r = 1 ∨ r = -1) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range n, r ^ i := by
  rcases hr with h | h | h
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · rw [h, geom_sum_eq (by norm_num)]
    rcases neg_one_pow_eq_or ℝ n with h' | h' <;> rw [h'] <;> norm_num

/-- Knapowski 1962 page 176: `a_n ≥ 0` for a real character, from the product
formula for `a_n` printed there.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_nonneg1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1)
    (n : ℕ) : 0 ≤ knapA1129 χ₁ n := by
  have htri := knapChar_trichotomy1129 χ₁ hq
  have hre : ∀ x y : ZMod m, (χ₁ x * χ₁ y).re = (χ₁ x).re * (χ₁ y).re := by
    intro x y
    rcases htri x with h | h | h <;> rcases htri y with h' | h' | h' <;> simp [h, h']
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else (χ₁ ((d : ℕ) : ZMod m)).re, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro a b _
    by_cases ha : a = 0
    · simp [f, ha]
    by_cases hb : b = 0
    · simp [f, hb]
    simp only [f, ArithmeticFunction.coe_mk, mul_eq_zero, ha, hb, or_self, ite_false,
      Nat.cast_mul, map_mul, hre]
  have hfz : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA : knapA1129 χ₁ n = (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    unfold knapA1129
    refine Finset.sum_congr rfl fun d hd => ?_
    have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [f, this]
  rw [hA]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hfz hn.ne']
  unfold Finsupp.prod
  refine Finset.prod_nonneg fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  show 0 ≤ (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p ^ n.factorization p)
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
  have hterm : ∀ i : ℕ, f (p ^ i) = (χ₁ ((p : ℕ) : ZMod m)).re ^ i := by
    intro i
    have hpi : p ^ i ≠ 0 := pow_ne_zero _ hpp.ne_zero
    simp only [f, ArithmeticFunction.coe_mk, hpi, ite_false, Nat.cast_pow, map_pow]
    have hpow : ∀ r : ℝ, ((r : ℂ) ^ i).re = r ^ i := fun r => by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rcases htri ((p : ℕ) : ZMod m) with h | h | h
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((0 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((-1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
  simp only [hterm]
  apply geom_sum_trichotomy_nonneg1129
  rcases htri ((p : ℕ) : ZMod m) with h | h | h <;> simp [h]

/-- `a_1 = 1`. AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_one1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) : knapA1129 χ₁ 1 = 1 := by
  simp [knapA1129]

/-- `a_0 = 0`, as `Nat.divisors 0` is empty.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_zero1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) : knapA1129 χ₁ 0 = 0 := by
  simp [knapA1129]

/-- Page 177, the step from (8.1) to `S > c₄₁ L(1, χ₁) / δ₁ - ...`, which uses
`Γ(δ₁) ≫ 1 / δ₁`. Here `Γ(δ) ≥ 3 / (4 δ)` for `0 < δ ≤ 1/4`, from the
reflection formula and the convexity of `Γ`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem gamma_lower1129 {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) :
    3 / (4 * δ) ≤ Real.Gamma δ := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub δ
  have hπ := Real.pi_pos
  have hsin0 : 0 < Real.sin (π * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_gt_three])
  have hsin1 : Real.sin (π * δ) ≤ π * δ := Real.sin_le (by positivity)
  have hG1 : 0 < Real.Gamma (1 - δ) := Real.Gamma_pos_of_pos (by linarith)
  -- `Γ(2 - δ) ≤ 1` by convexity between `Γ(1) = Γ(2) = 1`
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) h0.le (show 0 ≤ 1 - δ by linarith)
    (show δ + (1 - δ) = 1 by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
  have h2 : δ * 1 + (1 - δ) * 2 = (1 - δ) + 1 := by ring
  rw [h2, Real.Gamma_add_one (by linarith)] at hconv
  have hG1' : Real.Gamma (1 - δ) ≤ 4 / 3 := by nlinarith
  have hprod : 1 / δ ≤ Real.Gamma δ * Real.Gamma (1 - δ) := by
    rw [hrefl, div_le_div_iff₀ h0 hsin0]; nlinarith
  have hGδ : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos h0
  rw [div_le_iff₀ (by positivity)]
  have : 1 ≤ Real.Gamma δ * Real.Gamma (1 - δ) * δ := by
    rw [div_le_iff₀ h0] at hprod; linarith
  nlinarith

/-! ## The LEAF statements -/

/-! The count leaf. The proof is the in-tree development
`LeanLab.ExceptionalSet.Task752.leaf_d72_count_1129_proved`, transplanted here
because that module imports this one. -/
section CountLeaf752

open scoped ComplexOrder

/-- LEAF: Knapowski 1962 page 176, the counting argument, the two displays
`S e^(-c₃₆λ) < ...` after the definition of `S` and `a_n`. Class MEDIUM. With
`S` the sum of `a_n / n` over `n ≤ X^2` and `P` the sum (7.2), `S P` is at most
`2 (b + 2) / a` times the sum of `a_n / n` over `X^a ≤ n ≤ X^(b+2)`: each prime
power of (7.2) is replaced by `p^(m(p))`, `a_{n₁} ≤ a_{n₁ p^(m(p))}`, and an
`n ≤ X^(b+2)` has at most `(b + 2) / a` such representations.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_count_1129 : ∀ a b : ℝ, 6 ≤ a → a ≤ b → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m), χ₁ * χ₁ = 1 →
      ∀ X : ℝ, K ≤ X →
        (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ₁ n / n) * posPrimePowSum1129 χ₁ a b X ≤
          2 * ((b + 2) / a) *
            ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n := by
  classical
  intro a b ha hab
  refine ⟨2, ?_⟩
  intro m _ χ hχ X hX
  have hχ2 : χ ^ 2 = 1 := by rwa [pow_two]
  have coefficient_le_mul_prime_pow {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
      (hχq : χ (p ^ k : ℕ) = 1) : knapA1129 χ n ≤ knapA1129 χ (n * p ^ k) := by
    have hr (u : ℕ) : (χ.zetaMul u).re = knapA1129 χ u := by
      rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']
    have hmul {u v : ℕ} (hcop : u.Coprime v) :
        knapA1129 χ (u * v) = knapA1129 χ u * knapA1129 χ v := by
      rw [← hr, ← hr, ← hr, χ.isMultiplicative_zetaMul.map_mul_of_coprime hcop, Complex.mul_re,
        ← (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).2, zero_mul, sub_zero]
    have hval := MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 (p : ZMod m)
    let r := (χ (p : ZMod m)).re
    have hcast : (r : ℂ) = χ (p : ZMod m) := by
      rcases hval with h | h | h <;> simp [r, h]
    have hpow (i : ℕ) : (χ (p ^ i : ℕ)).re = r ^ i := by
      rw [Nat.cast_pow, map_pow, ← hcast, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hlocal (j : ℕ) :
        knapA1129 χ (p ^ j) = ∑ i ∈ Finset.range (j + 1), r ^ i := by
      rw [knapA1129, Nat.sum_divisors_prime_pow hp]
      exact Finset.sum_congr rfl (fun i _ => hpow i)
    have hk : r ^ k = 1 := by
      rw [← hpow, hχq, Complex.one_re]
    have hhead (u : ℕ) : 0 ≤ ∑ i ∈ Finset.range u, r ^ i := by
      rcases hval with h | h | h
      · simp only [r, h, Complex.zero_re]; positivity
      · simp only [r, h, Complex.one_re, one_pow]; positivity
      · simp only [r, h, Complex.neg_re, Complex.one_re, neg_one_geom_sum]
        split <;> norm_num
    let j := n.factorization p
    let u := n / p ^ j
    have hfac : p ^ j * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop (i : ℕ) : (p ^ i).Coprime u := (Nat.coprime_ordCompl hp hn).pow_left _
    have hlocal_le : knapA1129 χ (p ^ j) ≤ knapA1129 χ (p ^ (j + k)) := by
      rw [hlocal, hlocal, show j + k + 1 = k + (j + 1) by omega,
        Finset.sum_range_add (fun i : ℕ => r ^ i) k (j + 1)]
      simp only [pow_add, hk, one_mul]
      exact le_add_of_nonneg_left (hhead k)
    calc
      _ = knapA1129 χ (p ^ j) * knapA1129 χ u := by rw [← hmul (hcop j), hfac]
      _ ≤ knapA1129 χ (p ^ (j + k)) * knapA1129 χ u :=
        mul_le_mul_of_nonneg_right hlocal_le (by
          rw [← hr]
          exact (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).1)
      _ = _ := by rw [← hmul (hcop (j + k)), pow_add, mul_right_comm, hfac]
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have ha0 : 0 < a := by linarith
  -- Group prime powers by their prime base and retain the least eligible power.
  let powers := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
    (fun q : ℕ => IsPrimePow q ∧ χ (q : ZMod m) = 1)
  let primes := powers.image Nat.minFac
  let powersOf (p : ℕ) := powers.filter (fun q => q.minFac = p)
  have hnonempty (p : ℕ) (hp : p ∈ primes) : (powersOf p).Nonempty := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  let first (p : ℕ) := if hp : p ∈ primes then (powersOf p).min' (hnonempty p hp) else 1
  have hfirst (p : ℕ) (hp : p ∈ primes) : first p ∈ powersOf p := by
    simp only [first, dite_eq_left hp]
    exact Finset.min'_mem _ _
  have hprime (p : ℕ) (hp : p ∈ primes) : p.Prime := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.minFac_prime ((Finset.mem_filter.mp hq).2.1.ne_one)
  have hpower (p q : ℕ) (hq : q ∈ powersOf p) : p ^ q.factorization p = q := by
    obtain ⟨hq, hmin⟩ := Finset.mem_filter.mp hq
    rw [← hmin]
    exact (Finset.mem_filter.mp hq).2.1.minFac_pow_factorization_eq
  have hbounds {q : ℕ} (hq : q ∈ powers) : X ^ a ≤ (q : ℝ) ∧ (q : ℝ) ≤ X ^ b :=
    ⟨Nat.ceil_le.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
  have hfirstbounds (p : ℕ) (hp : p ∈ primes) : X ^ a ≤ (first p : ℝ) ∧ (first p : ℝ) ≤ X ^ b :=
    hbounds (Finset.mem_filter.mp (hfirst p hp)).1
  have hgeometric (p : ℕ) (hp : p ∈ primes) :
      (∑ q ∈ powersOf p, 1 / (q : ℝ)) ≤ 2 * (1 / (first p : ℝ)) := by
    let e := (first p).factorization p
    have hpp := hprime p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hinv : (1 / (p : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hpos : 0 < 1 / (p : ℝ) := by positivity
    have hlt : 1 / (p : ℝ) < 1 := by linarith
    have hfirstPow : p ^ e = first p := hpower p _ (hfirst p hp)
    have hweight (q : ℕ) (hq : q ∈ powersOf p) :
        (1 / (p : ℝ)) ^ q.factorization p = 1 / (q : ℝ) := by
      rw [div_pow, one_pow, ← Nat.cast_pow, hpower p q hq]
    calc
      _ ≤ ∑ k ∈ Finset.Ico e (⌊X ^ b⌋₊ + 1), (1 / (p : ℝ)) ^ k := by
        apply Finset.sum_le_sum_of_injOn (fun q => q.factorization p)
        · intro q hq r hr hEq
          exact (hpower p q hq).symm.trans
            ((congrArg (fun i : ℕ => p ^ i) hEq).trans (hpower p r hr))
        · intro k hk
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
          have hf : first p ≤ q := by
            simp only [first, dite_eq_left hp]
            exact Finset.min'_le _ _ hq
          have hlow : e ≤ q.factorization p := by
            apply (Nat.pow_le_pow_iff_right hpp.one_lt).mp
            rwa [hfirstPow, hpower p q hq]
          have hhigh : q.factorization p ≤ ⌊X ^ b⌋₊ := by
            have hbq := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
            have hle : 2 ^ q.factorization p ≤ p ^ q.factorization p :=
              Nat.pow_le_pow_left hpp.two_le _
            rw [hpower p q hq] at hle
            exact Nat.lt_two_pow_self.le.trans (hle.trans hbq)
          exact Finset.mem_Ico.mpr ⟨hlow, Nat.lt_succ_of_le hhigh⟩
        · intro q hq
          exact (hweight q hq).symm.le
        · intro k _ _
          positivity
      _ ≤ (1 / (p : ℝ)) ^ e / (1 - 1 / (p : ℝ)) :=
        geom_sum_Ico_le_of_lt_one hpos.le hlt
      _ ≤ _ := by
        rw [hweight (first p) (hfirst p hp), div_le_iff₀ (sub_pos.mpr hlt)]
        have hden : 0 ≤ 1 - 2 * (1 / (p : ℝ)) := by linarith
        nlinarith [mul_nonneg (show 0 ≤ 1 / (first p : ℝ) by positivity) hden]
  have hprimeSum : posPrimePowSum1129 χ a b X ≤ 2 * ∑ p ∈ primes, 1 / (first p : ℝ) := by
    unfold posPrimePowSum1129
    change (∑ q ∈ powers, 1 / (q : ℝ)) ≤ _
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac)
      (t := primes) (fun q hq => Finset.mem_image_of_mem _ hq) (fun q => 1 / (q : ℝ)),
      Finset.mul_sum]
    exact Finset.sum_le_sum hgeometric
  let shorts := Finset.Icc 1 ⌊X ^ 2⌋₊
  let targets := Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊
  let pairs := shorts ×ˢ primes
  let prodValue (ip : ℕ × ℕ) := ip.1 * first ip.2
  have hmaps : (pairs : Set (ℕ × ℕ)).MapsTo prodValue targets := by
    intro ip hip
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hfa, hfb⟩ := hfirstbounds _ hp
    have hi1r : (1 : ℝ) ≤ ip.1 := by exact_mod_cast hi1
    have hi2r : (ip.1 : ℝ) ≤ X ^ (2 : ℕ) := (Nat.le_floor_iff (by positivity)).mp hi2
    refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
    · dsimp [prodValue]
      push_cast
      exact hfa.trans (le_mul_of_one_le_left (by positivity) hi1r)
    · dsimp [prodValue]
      rw [Nat.cast_mul, Real.rpow_add hX0, Real.rpow_two, mul_comm]
      exact mul_le_mul hfb hi2r (by positivity) (by positivity)
  -- For a fixed product the base determines the short factor.
  have hcard (v : ℕ) (hv : v ∈ targets) :
      (((pairs.filter (fun ip => prodValue ip = v)).card : ℕ) : ℝ) ≤ (b + 2) / a := by
    let pairsAt := pairs.filter (fun ip => prodValue ip = v)
    let bases := pairsAt.image Prod.snd
    have hcardEq : bases.card = pairsAt.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      have hxv := (Finset.mem_filter.mp hx).2
      have hyv := (Finset.mem_filter.mp hy).2
      have hpx := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      have hpos : 0 < first x.2 := by
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst _ hpx)).1).2.1.pos
      apply Prod.ext
      · have heq := hxv.trans hyv.symm
        dsimp [prodValue] at heq
        rw [← he] at heq
        exact Nat.eq_of_mul_eq_mul_right hpos heq
      · exact he
    have hbase (p : ℕ) (hp : p ∈ bases) : p ∈ primes ∧ first p ∣ v := by
      obtain ⟨ip, hi, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2, ?_⟩
      exact ⟨ip.1, by rw [mul_comm]; exact (Finset.mem_filter.mp hi).2.symm⟩
    have hv0 : 0 < v := by
      have hv' := Nat.ceil_le.mp (Finset.mem_Icc.mp hv).1
      exact_mod_cast (show (0 : ℝ) < v from (Real.rpow_pos_of_pos hX0 _).trans_le hv')
    have hsub : bases ⊆ v.primeFactors := by
      intro p hp
      obtain ⟨hp', hd⟩ := hbase p hp
      have hpp := hprime p hp'
      refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, hv0.ne'⟩
      have he : (first p).factorization p ≠ 0 := by
        intro hzero
        have hq := hpower p (first p) (hfirst p hp')
        rw [hzero, pow_zero] at hq
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst p hp')).1).2.1.ne_one hq.symm
      have hq := hpower p (first p) (hfirst p hp')
      exact (dvd_pow_self p he).trans (by rwa [hq])
    have hfdiv : (∏ p ∈ bases, first p) ∣ v := by
      calc
        (∏ p ∈ bases, first p) ∣ ∏ p ∈ bases, p ^ v.factorization p := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          obtain ⟨hp', hd⟩ := hbase p hp
          have hpp := hprime p hp'
          have hq := hpower p (first p) (hfirst p hp')
          rw [← hq]
          exact Nat.pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hv0.ne').mp (by rwa [hq]))
        _ ∣ ∏ p ∈ v.primeFactors, p ^ v.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ = v := (Nat.prod_primeFactors_pow_factorization hv0.ne').symm
    -- The product of the selected prime powers divides the fixed product.
    have hsize : X ^ (a * (bases.card : ℝ)) ≤ X ^ (b + 2) := by
      calc
        _ = ∏ p ∈ bases, X ^ a := by rw [Finset.prod_const, Real.rpow_mul hX0.le, Real.rpow_natCast]
        _ ≤ ∏ p ∈ bases, (first p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p hp => (hfirstbounds p (hbase p hp).1).1)
        _ = ((∏ p ∈ bases, first p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (v : ℝ) := by exact_mod_cast Nat.le_of_dvd hv0 hfdiv
        _ ≤ _ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hv).2
    rw [← hcardEq, le_div_iff₀ ha0, mul_comm]
    exact (Real.rpow_le_rpow_left_iff hX1).mp hsize
  have hA (u : ℕ) : 0 ≤ knapA1129 χ u := knapA_nonneg1129 χ hχ u
  have hpair (ip : ℕ × ℕ) (hip : ip ∈ pairs) :
      knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) ≤
        knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) := by
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    have hu : ip.1 ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    have hq := hpower ip.2 (first ip.2) (hfirst ip.2 hp)
    have hχq := (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst ip.2 hp)).1).2.2
    have hmono : knapA1129 χ ip.1 ≤ knapA1129 χ (prodValue ip) := by
      dsimp [prodValue]
      rw [← hq]
      exact coefficient_le_mul_prime_pow hu (hprime _ hp) (by rwa [hq])
    rw [div_mul_div_comm, mul_one, show (ip.1 : ℝ) * (first ip.2 : ℝ) =
      (prodValue ip : ℝ) by simp [prodValue]]
    exact div_le_div_of_nonneg_right hmono (by positivity)
  have hfibers :
      (∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) ≤
        ((b + 2) / a) * ∑ v ∈ targets, knapA1129 χ v / (v : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun ip =>
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hsum : (∑ ip ∈ pairs.filter (fun ip => prodValue ip = v),
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) =
      ((pairs.filter (fun ip => prodValue ip = v)).card : ℝ) * (knapA1129 χ v / (v : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun ip hip => by rw [(Finset.mem_filter.mp hip).2])
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (hcard v hv) (div_nonneg (hA v) (by positivity))
  let S := ∑ u ∈ shorts, knapA1129 χ u / (u : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun u _ => div_nonneg (hA u) (by positivity))
  change S * posPrimePowSum1129 χ a b X ≤ 2 * ((b + 2) / a) *
    ∑ v ∈ targets, knapA1129 χ v / (v : ℝ)
  calc
    _ ≤ S * (2 * ∑ p ∈ primes, 1 / (first p : ℝ)) := mul_le_mul_of_nonneg_left hprimeSum hS
    _ = 2 * ∑ ip ∈ pairs, knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) := by
      rw [mul_left_comm, Finset.sum_product]
      congr 1
      dsimp only [S]
      rw [Finset.sum_mul_sum]
    _ ≤ 2 * ∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) (by norm_num)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfibers (by norm_num)
end CountLeaf752

/-- The statement of the lab lemma `leaf_d72_prachar362_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Knapowski 1962 page 176, last display, cited to Prachar,
Primzahlverteilung, page 362. Class MEDIUM. The hyperbola method formula
`∑_{n ≤ x} a_n / n = L(1, χ₁)(log x + c₃₇) + L'(1, χ₁) + O(k log x / x^(1/2))`
for a real nonprincipal `χ₁` mod `m`, uniformly in `m`.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_d72_prachar362_1129_statement : Prop :=
    ∃ C c₃₇ : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m), χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, knapA1129 χ₁ n / n -
          (χ₁.LFunction 1 * ((Real.log x + c₃₇ : ℝ) : ℂ) + deriv χ₁.LFunction 1).re| ≤
          C * m * Real.log x / Real.sqrt x

/-! ## Ingredients for the Mellin identity of page 177 -/

/-- Page 176, `a_n = ∑_{d ∣ n} χ₁(d)` as a complex number; the real part in
`knapA1129` is the same number because a real character takes the values
`0`, `1`, `-1`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_cast1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1) (n : ℕ) :
    ((knapA1129 χ₁ n : ℝ) : ℂ) = ∑ d ∈ n.divisors, χ₁ ((d : ℕ) : ZMod m) := by
  unfold knapA1129
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rcases knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;> simp [h]

/-- Vertical decay of `Γ` in the strip `1/2 ≤ Re ≤ 3/2`, for both signs of the
ordinate, from `norm_Gamma_le_PL` and `Γ(conj s) = conj (Γ s)`:
`‖Γ(σ + it)‖ ≤ √(2π) (‖σ + it‖ + 1) exp (-π |t| / 2)`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem norm_Gamma_vertical_le1129 {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 2) (t : ℝ) :
    ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * π) * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ + 1) *
        Real.exp (-(π * |t| / 2)) := by
  have hbase : ∀ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * π) * (‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1) *
        Real.exp (-(π * u / 2)) := by
    intro u
    have hPL := LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL
      (s := (σ : ℂ) + (u : ℂ) * Complex.I) (by simpa using h1) (by simpa using h2)
    have him : (((σ : ℂ) + (u : ℂ) * Complex.I)).im = u := by simp
    rw [him] at hPL
    have hle : ‖(σ : ℂ) + (u : ℂ) * Complex.I + 1‖ ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1 := by
      simpa using norm_add_le ((σ : ℂ) + (u : ℂ) * Complex.I) 1
    have h0 : 0 ≤ Real.exp (-(π * u / 2)) := (Real.exp_pos _).le
    calc ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ Real.sqrt (2 * π) * ‖(σ : ℂ) + (u : ℂ) * Complex.I + 1‖ *
            Real.exp (-(π * u / 2)) := hPL
      _ ≤ Real.sqrt (2 * π) * (‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1) *
            Real.exp (-(π * u / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  rcases le_or_gt (0 : ℝ) t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hbase t
  · have hstar : star ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = (σ : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have e1 : Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) =
        star (Complex.Gamma ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
      calc Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)
          = Complex.Gamma (star ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by rw [hstar]
        _ = star (Complex.Gamma ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) :=
            Complex.Gamma_conj _
    have hnorm : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ =
        ‖(σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖ := by
      rw [← hstar, norm_star]
    rw [e1, norm_star, abs_of_neg ht, hnorm]
    exact hbase (-t)

/-- `t ↦ exp (-(a |t|))` is integrable on `ℝ` for `a > 0`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem integrable_exp_neg_abs1129 {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(a * |t|))) := by
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(a * |t|))) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)).congr_fun ?_
      measurableSet_Ioi
    intro t ht
    show Real.exp ((-a) * t) = Real.exp (-(a * |t|))
    rw [abs_of_nonneg (le_of_lt ht)]
    congr 1
    ring
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(a * |t|))) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha (0 : ℝ)).congr_fun ?_ measurableSet_Iic
    intro t ht
    show Real.exp (a * t) = Real.exp (-(a * |t|))
    rw [abs_of_nonpos ht]
    congr 1
    ring
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

/-- `Γ` on the vertical line `Re = τ + k` with `1/2 ≤ τ ≤ 3/2`: the strip bound
carried up `k` steps by `Γ(w) = (w - 1) Γ(w - 1)`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem Gamma_vertical_shift_bound1129 (k : ℕ) {τ : ℝ} (h1 : 1 / 2 ≤ τ) (h2 : τ ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := by
  induction k with
  | zero =>
      refine ⟨Real.sqrt (2 * π), Real.sqrt_pos.mpr (by positivity), fun t => ?_⟩
      have hb : ‖(τ : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ ≤ 2 + |t| := by
        refine (norm_add_le _ _).trans ?_
        have hre : ‖(τ : ℂ)‖ = τ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h2' : ‖((t : ℝ) : ℂ) * Complex.I‖ = |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        rw [hre, h2']
        linarith
      have h0 : ‖(τ : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ + 1 ≤ 3 + |t| := by linarith
      have he : 0 ≤ Real.exp (-(π * |t| / 2)) := (Real.exp_pos _).le
      have hstep := norm_Gamma_vertical_le1129 h1 h2 t
      simp only [Nat.cast_zero, add_zero] at *
      refine hstep.trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _))
        he).trans_eq ?_
      ring
  | succ k ih =>
      obtain ⟨C, hC, hCb⟩ := ih
      refine ⟨C * ((k : ℝ) + 2), by positivity, fun t => ?_⟩
      have harg : (((τ + ((k + 1) : ℕ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) =
          (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) + 1 := by push_cast; ring
      have hne : (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        intro hh
        have := congr_arg Complex.re hh
        simp at this
        nlinarith
      rw [harg, Complex.Gamma_add_one _ hne, norm_mul]
      have hnb : ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ ≤
          ((k : ℝ) + 2) * (3 + |t|) := by
        refine (norm_add_le _ _).trans ?_
        have hre : ‖(((τ + k : ℝ)) : ℂ)‖ = τ + k := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_pos (by linarith)
        have h2' : ‖((t : ℝ) : ℂ) * Complex.I‖ = |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        rw [hre, h2']
        nlinarith [abs_nonneg t, h2, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      have hsecond : 0 ≤ C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := by
        have := hC.le
        positivity
      calc ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ *
              ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖
          ≤ ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ *
              (C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2))) :=
            mul_le_mul_of_nonneg_left (hCb t) (norm_nonneg _)
        _ ≤ (((k : ℝ) + 2) * (3 + |t|)) *
              (C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2))) :=
            mul_le_mul_of_nonneg_right hnb hsecond
        _ ≤ (C * ((k : ℝ) + 2)) * (3 + |t|) ^ (k + 1 + 1) *
              Real.exp (-(π * |t| / 2)) := by
            have e1 : (3 + |t|) ^ (k + 1 + 1) = (3 + |t|) ^ (k + 1) * (3 + |t|) := by
              rw [pow_succ]
            rw [e1]
            exact le_of_eq (by ring)

/-- `Γ` is integrable along every vertical line with `Re ≥ 1/2`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem integrable_Gamma_vertical1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    MeasureTheory.Integrable (fun t : ℝ => Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) := by
  set k : ℕ := ⌊σ - 1 / 2⌋₊ with hk
  set τ : ℝ := σ - k with hτ
  have hk1 : (k : ℝ) ≤ σ - 1 / 2 := Nat.floor_le (by linarith)
  have hk2 : σ - 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : 1 / 2 ≤ τ := by rw [hτ]; linarith
  have h2 : τ ≤ 3 / 2 := by rw [hτ]; linarith
  have hστ : (σ : ℂ) = ((τ + k : ℝ) : ℂ) := by rw [hτ]; push_cast; ring
  obtain ⟨C, hC, hb⟩ := Gamma_vertical_shift_bound1129 k h1 h2
  have hmaj : ∀ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖ ≤
      (C * ((k : ℝ) + 4) ^ (k + 1)) * Real.exp (-(|t| / 8)) := by
    intro t
    rw [hστ]
    have hy : (0 : ℝ) ≤ |t| := abs_nonneg t
    have h4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    have hz : (3 + |t|) ≤ ((k : ℝ) + 4) * (1 + |t| / ((k : ℝ) + 4)) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt h4)]
      linarith
    have hstep : (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) ≤ Real.exp |t| := by
      have h1' : 1 + |t| / ((k : ℝ) + 4) ≤ Real.exp (|t| / ((k : ℝ) + 4)) := by
        linarith [Real.add_one_le_exp (|t| / ((k : ℝ) + 4))]
      have h2' : (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) ≤
          Real.exp (|t| / ((k : ℝ) + 4)) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) h1' (k + 1)
      rw [← Real.exp_nat_mul] at h2'
      refine h2'.trans (Real.exp_le_exp.mpr ?_)
      have hlt : ((k : ℝ) + 1) * (|t| / ((k : ℝ) + 4)) ≤ |t| := by
        calc ((k : ℝ) + 1) * (|t| / ((k : ℝ) + 4))
            ≤ ((k : ℝ) + 4) * (|t| / ((k : ℝ) + 4)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
          _ = |t| := by field_simp
      push_cast
      exact hlt
    have hpow : (3 + |t|) ^ (k + 1) ≤ ((k : ℝ) + 4) ^ (k + 1) * Real.exp |t| := by
      calc (3 + |t|) ^ (k + 1)
          ≤ (((k : ℝ) + 4) * (1 + |t| / ((k : ℝ) + 4))) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) hz (k + 1)
        _ = ((k : ℝ) + 4) ^ (k + 1) * (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) := by rw [mul_pow]
        _ ≤ ((k : ℝ) + 4) ^ (k + 1) * Real.exp |t| :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
    have hexp2 : Real.exp |t| * Real.exp (-(π * |t| / 2)) ≤ Real.exp (-(|t| / 8)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hp := Real.pi_gt_three
      nlinarith
    calc ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖
        ≤ C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := hb t
      _ ≤ C * (((k : ℝ) + 4) ^ (k + 1) * Real.exp |t|) *
            Real.exp (-(π * |t| / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow hC.le
      _ = (C * ((k : ℝ) + 4) ^ (k + 1)) *
            (Real.exp |t| * Real.exp (-(π * |t| / 2))) := by ring
      _ ≤ (C * ((k : ℝ) + 4) ^ (k + 1)) * Real.exp (-(|t| / 8)) :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
  have hcont : Continuous fun t : ℝ =>
      Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd : DifferentiableAt ℂ Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
      Complex.differentiableAt_Gamma _ (by
        intro m hh
        have := congr_arg Complex.re hh
        simp at this
        nlinarith)
    have hinner : DifferentiableAt ℝ (fun t : ℝ => (σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) t := by
      have h1' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ)) t :=
        Complex.ofRealCLM.differentiableAt
      have h2' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I) t :=
        h1'.mul_const Complex.I
      exact h2'.const_add (σ : ℂ)
    exact ((hd.restrictScalars ℝ).comp t hinner).continuousAt
  have hbaseint : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(|t| / 8))) := by
    refine (integrable_exp_neg_abs1129 (by norm_num : (0 : ℝ) < 1 / 8)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    show Real.exp (-(1 / 8 * |t|)) = Real.exp (-(|t| / 8))
    congr 1
    ring
  refine MeasureTheory.Integrable.mono'
    (hbaseint.const_mul (C * ((k : ℝ) + 4) ^ (k + 1))) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hmaj t)

/-- Page 176: `a_n` is the arithmetic convolution of `χ₁` with the constant `1`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_convolution1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) :
    LSeries.convolution (fun n : ℕ => χ₁ ((n : ℕ) : ZMod m)) (fun _ : ℕ => (1 : ℂ)) =
      fun n => ((knapA1129 χ₁ n : ℝ) : ℂ) := by
  have hone : toArithmeticFunction (fun _ : ℕ => (1 : ℂ)) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    ext m'
    by_cases hm : m' = 0 <;> simp [toArithmeticFunction, ArithmeticFunction.zeta_apply, hm]
  funext n
  unfold LSeries.convolution
  rw [hone, ArithmeticFunction.coe_mul_zeta_apply, knapA_cast1129 χ₁ hq n]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  show (if d = 0 then (0 : ℂ) else χ₁ ((d : ℕ) : ZMod m)) = χ₁ ((d : ℕ) : ZMod m)
  rw [if_neg hd0]

/-- `∑ |a_n| n^{-σ}` converges for `σ > 1`: `a_n` is a convolution of bounded
sequences.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_summable1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) s := by
  have hgb : ∀ n : ℕ, n ≠ 0 → ‖χ₁ ((n : ℕ) : ZMod m)‖ ≤ 1 := by
    intro n _
    rcases knapChar_trichotomy1129 χ₁ hq ((n : ℕ) : ZMod m) with h | h | h <;> simp [h]
  have hgs : LSeriesSummable (fun n => χ₁ ((n : ℕ) : ZMod m)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re hgb hs
  have h1s : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hs
  have h := LSeriesSummable.convolution hgs h1s
  rwa [knapA_convolution1129 χ₁ hq] at h

/-- Page 176: the Dirichlet series of `a_n` is `ζ(s) · L(s, χ₁)` for `Re s > 1`,
because `a_n` is the convolution of `χ₁` with `1`. Used for the Mellin identity.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapA_LSeries1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) s = riemannZeta s * χ₁.LFunction s := by
  set g : ℕ → ℂ := fun n => χ₁ ((n : ℕ) : ZMod m) with hg
  have hgb : ∀ n : ℕ, n ≠ 0 → ‖g n‖ ≤ 1 := by
    intro n _
    rcases knapChar_trichotomy1129 χ₁ hq ((n : ℕ) : ZMod m) with h | h | h <;> simp [hg, h]
  have hgs : LSeriesSummable g s := LSeriesSummable_of_bounded_of_one_lt_re hgb hs
  have h1s : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hs
  have hcoef : LSeries.convolution g (fun _ : ℕ => (1 : ℂ)) =
      fun n => ((knapA1129 χ₁ n : ℝ) : ℂ) := by
    rw [hg]
    exact knapA_convolution1129 χ₁ hq
  have hzeta : LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s := by
    rw [LSeries_congr (f := fun _ : ℕ => (1 : ℂ))
      (g := fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) (fun {n} hn => ?_) s,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    show (1 : ℂ) = ((ArithmeticFunction.zeta n : ℕ) : ℂ)
    rw [ArithmeticFunction.zeta_apply]
    simp [hn]
  have hL : LSeries g s = χ₁.LFunction s :=
    (DirichletCharacter.LFunction_eq_LSeries χ₁ hs).symm
  have hconv := LSeries_convolution' hgs h1s
  rw [hcoef] at hconv
  rw [hconv, hL, hzeta, mul_comm]

/-- `mellin (exp (-·)) = Γ` on `Re w > 0`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem mellin_exp_eq_Gamma1129 {w : ℂ} (hw : 0 < w.re) :
    mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) w = Complex.Gamma w := by
  rw [← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hw]

/-- `exp (-·)` is Mellin convergent on `Re = σ`, `σ > 0`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem mellinConvergent_exp1129 {σ : ℝ} (hσ : 0 < σ) :
    MellinConvergent (fun y : ℝ => (Real.exp (-y) : ℂ)) (σ : ℂ) := by
  have h := Complex.GammaIntegral_convergent (s := (σ : ℂ)) (by simpa using hσ)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul]
  exact mul_comm _ _

/-- `mellin (exp (-·))` is vertically integrable on `Re = σ`, `σ ≥ 1/2`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem verticalIntegrable_exp1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin (fun y : ℝ => (Real.exp (-y) : ℂ))) σ := by
  have hfun : (fun y : ℝ => mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) (↑σ + ↑y * Complex.I))
      = fun y : ℝ => Complex.Gamma (↑σ + ↑y * Complex.I) := by
    funext y
    refine mellin_exp_eq_Gamma1129 ?_
    simp
    linarith
  unfold Complex.VerticalIntegrable
  rw [hfun]
  exact integrable_Gamma_vertical1129 hσ

/-- The Mellin inversion formula for `e^{-x}` on the line `Re = σ ≥ 1/2`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem exp_eq_integral1129 {σ x : ℝ} (hσ : 1 / 2 ≤ σ) (hx : 0 < x) :
    (Real.exp (-x) : ℂ) = 1 / (2 * (π : ℂ)) *
      ∫ y : ℝ, ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  have hσ0 : 0 < σ := by linarith
  have h := mellinInv_mellin_eq σ (fun y : ℝ => (Real.exp (-y) : ℂ)) hx
    (mellinConvergent_exp1129 hσ0) (verticalIntegrable_exp1129 hσ) (by fun_prop)
  have hfun : (fun y : ℝ => ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ => ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    funext y
    rw [mellin_exp_eq_Gamma1129 (by
      have : (((σ : ℂ) + (y : ℂ) * Complex.I)).re = σ := by simp
      linarith)]
  rw [← h, mellinInv]
  simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]
  rw [hfun]
  congr 1 <;> simp [mul_comm]

/-- The pointwise Mellin representation of `a_n n^{-β₁} e^{-Yn}`: the substitution
`w = (2 - β₁) + it` in the inversion formula for `e^{-·}`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem mellin_term1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {β₁ Y : ℝ}
    (hβ1 : β₁ < 1) (hY : 0 < Y) {n : ℕ} (hn : n ≠ 0) :
    ((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ) : ℂ) =
      1 / (2 * (π : ℂ)) * ∫ t : ℝ,
        ((Y : ℂ) ^ (-(((2 - β₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          Complex.Gamma (((2 - β₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (((n : ℕ)) : ℂ) ≠ 0 := by
    have h : ((n : ℝ)) ≠ 0 := ne_of_gt hnpos
    exact_mod_cast h
  have hσ : 1 / 2 ≤ 2 - β₁ := by linarith
  have hYn : (0 : ℝ) < Y * (n : ℝ) := mul_pos hY hnpos
  have hm := exp_eq_integral1129 (σ := 2 - β₁) (x := Y * (n : ℝ)) hσ hYn
  set W : ℝ → ℂ := fun t => (((2 - β₁ : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hW
  set c : ℂ := ((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) with hc
  have hmain : ∀ t : ℝ, c * (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t)) =
      ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        (((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
    intro t
    have hsplit : (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t))) =
        ((Y : ℂ) ^ (-(W t))) * ((((n : ℝ)) : ℂ) ^ (-(W t))) := by
      have h := Complex.mul_cpow_ofReal_nonneg (a := Y) (b := (n : ℝ)) hY.le hnpos.le (-(W t))
      simpa using h
    have hcp : ((((n : ℝ) ^ (-β₁) : ℝ)) : ℂ) = (((n : ℝ)) : ℂ) ^ (-(β₁ : ℂ)) := by
      rw [Complex.ofReal_cpow hnpos.le]
      norm_num
    have hcomb : (((n : ℝ)) : ℂ) ^ (-(β₁ : ℂ)) * ((((n : ℝ)) : ℂ) ^ (-(W t))) =
        (((n : ℕ) : ℂ)) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← Complex.cpow_add _ _ (by simpa using hnC)]
      congr 1
      simp only [hW]
      push_cast
      ring
    rw [hc, hcp, hsplit, ← hcomb]
    ring
  have hcast : ((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ) : ℂ)
      = c * (Real.exp (-(Y * n)) : ℂ) := by
    rw [hc]
    push_cast
    ring
  rw [hcast, hm]
  rw [show c * (1 / (2 * (π : ℂ)) * ∫ t : ℝ,
        (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t)))
      = 1 / (2 * (π : ℂ)) * (c * ∫ t : ℝ,
        (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t))) by ring]
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => hmain t)

/-- `t ↦ Γ(σ + it)` is continuous on the vertical line `Re = σ`, `σ ≥ 1/2`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem continuous_Gamma_vertical1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Continuous fun t : ℝ => Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hd : DifferentiableAt ℂ Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
    Complex.differentiableAt_Gamma _ (by
      intro m hh
      have := congr_arg Complex.re hh
      simp at this
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
  have hinner : DifferentiableAt ℝ (fun t : ℝ => (σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) t := by
    have h1' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.differentiableAt
    have h2' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I) t :=
      h1'.mul_const Complex.I
    exact h2'.const_add (σ : ℂ)
  exact ((hd.restrictScalars ℝ).comp t hinner).continuousAt

/-- Continuity of `Y ^ (-(c + it))` in `t` for `Y > 0`, from `x ^ y = exp (log x * y)`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem continuous_cpow_vertical1129 {Y β₁ : ℝ} (hY : 0 < Y) :
    Continuous fun t : ℝ =>
      (Y : ℂ) ^ (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) := by
  have hYc : (Y : ℂ) ≠ 0 := by simpa using hY.ne'
  have hfun : ∀ t : ℝ,
      (Y : ℂ) ^ (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (Complex.log (Y : ℂ) *
          (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
    intro t
    rw [Complex.cpow_def_of_ne_zero hYc]
  simp only [hfun]
  refine Complex.continuous_exp.comp ?_
  have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
    Complex.continuous_ofReal.mul_const Complex.I
  have h2 : Continuous fun t : ℝ =>
      (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := h1.const_add _
  exact continuous_const.mul h2.neg


set_option maxHeartbeats 1600000 in
/-- LEAF: Knapowski 1962 page 177, the identity before display (8.1). Class
MEDIUM. From `ζ(s) L(s, χ₁) = ∑ a_n n^(-s)` for `σ > 1` and the Mellin
inversion `e^(-y) = (1/2πi) ∫_(c) Γ(w) y^(-w) dw`:
`∑ a_n n^(-β₁) e^(-Yn) = (1/2πi) ∫_(2) Y^(β₁ - s) Γ(s - β₁) ζ(s) L(s, χ₁) ds`,
written with `s = 2 + it`, `ds = i dt`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_mellin_1129 : ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m)
    (β₁ Y : ℝ), χ₁ * χ₁ = 1 → β₁ < 1 → 0 < Y →
      (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) := by
  intro m hm0 χ₁ β₁ Y hq hβ1 hY
  haveI : NeZero m := hm0
  set W : ℝ → ℂ := fun t => (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I with hW
  set g : ℕ → ℝ → ℂ := fun n t =>
      ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
          (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) with hg
  -- (1) the identity term by term
  have hterm : ∀ n : ℕ, n ≠ 0 →
      (((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, g n t := by
    intro n hn
    have h := mellin_term1129 (χ₁ := χ₁) (β₁ := β₁) (Y := Y) hβ1 hY (n := n) hn
    simpa [hg, hW] using h
  have hzero : ∀ t : ℝ, g 0 t = 0 := by
    intro t; simp [hg, knapA_zero1129]
  have hterm0 : (((knapA1129 χ₁ 0 * (((0 : ℕ) : ℝ)) ^ (-β₁) * Real.exp (-(Y * ((0 : ℕ) : ℝ))) : ℝ)) : ℂ) =
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, g 0 t := by
    simp [hzero, knapA_zero1129]
  -- (2) `a_n ≥ 0` and `a_n ≤ n`
  have ha_le : ∀ n : ℕ, knapA1129 χ₁ n ≤ n := by
    intro n
    unfold knapA1129
    calc ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re ≤ ∑ d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => by
            rcases knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;> simp [h]
      _ = n.divisors.card := by simp
      _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  -- (3) the real series is summable
  obtain ⟨K, hK⟩ : ∃ K : ℕ, -β₁ ≤ (K : ℝ) := exists_nat_ge (-β₁)
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (K + 1) * Real.exp (-(Y * n))) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul (K + 1) hY
  have hreal_summ : Summable (fun n : ℕ =>
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n))) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
    · exact mul_nonneg (mul_nonneg (knapA_nonneg1129 χ₁ hq n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (Real.exp_pos _).le
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [knapA_zero1129]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hp : (n : ℝ) ^ (-β₁) ≤ (n : ℝ) ^ K := by
          rw [← Real.rpow_natCast (n : ℝ) K]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hK
        have ha0 : 0 ≤ knapA1129 χ₁ n := knapA_nonneg1129 χ₁ hq n
        have hK0 : 0 ≤ (n : ℝ) ^ K := pow_nonneg (Nat.cast_nonneg n) K
        have step1 : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ (n : ℝ) * (n : ℝ) ^ K := by
          have h1 : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ knapA1129 χ₁ n * (n : ℝ) ^ K :=
            mul_le_mul_of_nonneg_left hp ha0
          have h2 : knapA1129 χ₁ n * (n : ℝ) ^ K ≤ (n : ℝ) * (n : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right (ha_le n) hK0
          linarith
        calc knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n))
            ≤ ((n : ℝ) * (n : ℝ) ^ K) * Real.exp (-(Y * n)) :=
              mul_le_mul_of_nonneg_right step1 (Real.exp_pos _).le
          _ = (n : ℝ) ^ (K + 1) * Real.exp (-(Y * n)) := by
              rw [pow_succ]; ring
  -- (4) `∑ a_n n^(-2)` is summable, from the L-series at `s = 2`
  have hLs := knapA_summable1129 (m := m) (χ₁ := χ₁) hq (s := (2 : ℂ)) (by norm_num)
  have hterm_norm : ∀ n : ℕ,
      ‖LSeries.term (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) (2 : ℂ) n‖ =
        knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp [LSeries.term, knapA_zero1129]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (knapA_nonneg1129 χ₁ hq n)]
      have h2 : ((2 : ℂ)).re = 2 := by simp
      rw [h2, Real.rpow_neg (le_of_lt hnpos), div_eq_mul_inv]
  have hb_summable : Summable (fun n : ℕ => knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) :=
    hLs.norm.congr hterm_norm
  -- (5) continuity and integrability of the integrand
  have hWcont : Continuous W := by
    have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
      Complex.continuous_ofReal.mul_const Complex.I
    have h2 : Continuous fun t : ℝ =>
        (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := h1.const_add _
    simpa [hW] using h2
  have hGcont : Continuous fun t : ℝ => Complex.Gamma (W t) := by
    have h := continuous_Gamma_vertical1129 (σ := 2 - β₁) (by linarith)
    simpa [hW] using h
  have hYcont : Continuous fun t : ℝ => (Y : ℂ) ^ (-(W t)) := by
    have h := continuous_cpow_vertical1129 (Y := Y) (β₁ := β₁) hY
    simpa [hW] using h
  have hcontg : ∀ n : ℕ, Continuous fun t : ℝ => g n t := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have hzz : (fun t : ℝ => g 0 t) = fun _ => 0 := by
        funext t; simp [hg, knapA_zero1129]
      rw [hzz]; exact continuous_const
    · have hnc : ((n : ℕ) : ℂ) ≠ 0 := by
        simp only [ne_eq, Nat.cast_eq_zero]; exact hn.ne'
      have hN : Continuous fun t : ℝ =>
          (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
        have hfun : ∀ t : ℝ,
            (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) =
              Complex.exp (Complex.log ((n : ℕ) : ℂ) *
                (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
          intro t
          rw [Complex.cpow_def_of_ne_zero hnc]
        simp only [hfun]
        refine Complex.continuous_exp.comp ?_
        have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
          Complex.continuous_ofReal.mul_const Complex.I
        have h2 : Continuous fun t : ℝ => ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
          h1.const_add _
        exact continuous_const.mul h2.neg
      have hshape : (fun t : ℝ => g n t) = fun t =>
          ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
            ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
              (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) := by
        funext t; simp [hg]
      rw [hshape]
      exact (hYcont.mul hGcont).mul (continuous_const.mul hN)
  have hGint : MeasureTheory.Integrable (fun t : ℝ => Complex.Gamma (W t)) := by
    have h := integrable_Gamma_vertical1129 (σ := 2 - β₁) (by linarith)
    simpa [hW] using h
  have hGnorm_int : MeasureTheory.Integrable (fun t : ℝ => ‖Complex.Gamma (W t)‖) :=
    hGint.norm
  have hYnorm : ∀ t : ℝ, ‖(Y : ℂ) ^ (-(W t))‖ = Y ^ (β₁ - 2) := by
    intro t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    congr 1
    simp [hW]
  have hNnorm : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
      ‖(((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))‖ =
        (n : ℝ) ^ (-2 : ℝ) := by
    intro n hn t
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcast : (((n : ℕ) : ℂ)) = (((n : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    congr 1
    simp
  have hbound : ∀ (n : ℕ) (t : ℝ), ‖g n t‖ ≤
      (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) * ‖Complex.Gamma (W t)‖ := by
    intro n t
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp [hg, knapA_zero1129]
    · have han : 0 ≤ knapA1129 χ₁ n := knapA_nonneg1129 χ₁ hq n
      have hgv : g n t = ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
          ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
            (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) := by
        simp [hg]
      rw [hgv]
      simp only [norm_mul, hYnorm t, hNnorm n hn.ne' t, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg han]
      refine le_of_eq ?_
      ring
  have hIntg : ∀ n : ℕ, MeasureTheory.Integrable (fun t : ℝ => g n t) := by
    intro n
    have hb : MeasureTheory.Integrable (fun t : ℝ =>
        (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) * ‖Complex.Gamma (W t)‖) :=
      hGnorm_int.const_mul _
    refine MeasureTheory.Integrable.mono' hb ((hcontg n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    exact hbound n t
  have hint_le : ∀ n : ℕ, ∫ t : ℝ, ‖g n t‖ ≤
      (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
        ∫ t : ℝ, ‖Complex.Gamma (W t)‖ := by
    intro n
    calc ∫ t : ℝ, ‖g n t‖ ≤
          ∫ t : ℝ, (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
            ‖Complex.Gamma (W t)‖ :=
          MeasureTheory.integral_mono_ae (hIntg n).norm (hGnorm_int.const_mul _)
            (Filter.Eventually.of_forall fun t => hbound n t)
      _ = (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
            ∫ t : ℝ, ‖Complex.Gamma (W t)‖ := MeasureTheory.integral_const_mul _ _
  have hSumm : Summable (fun n : ℕ => ∫ t : ℝ, ‖g n t‖) := by
    have hprod : Summable (fun n : ℕ =>
        Y ^ (β₁ - 2) * (knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ))) :=
      hb_summable.mul_left (Y ^ (β₁ - 2))
    have hbJ : Summable (fun n : ℕ =>
        (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
          ∫ t : ℝ, ‖Complex.Gamma (W t)‖) := by
      refine (hprod.mul_right (∫ t : ℝ, ‖Complex.Gamma (W t)‖)).congr fun n => ?_
      ring
    exact Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg fun t => norm_nonneg _)
      hint_le hbJ
  -- (6) the pointwise identity
  have hpoint : ∀ t : ℝ, ∑' n : ℕ, g n t =
      knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) := by
    intro t
    have hs : (1 : ℝ) < (2 + ((t : ℝ) : ℂ) * Complex.I).re := by simp
    have hL := knapA_LSeries1129 (m := m) (χ₁ := χ₁) hq
      (s := (2 + ((t : ℝ) : ℂ) * Complex.I)) hs
    have hsplit : ∀ n : ℕ, g n t = ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        ((((knapA1129 χ₁ n : ℝ)) : ℂ) /
          (((n : ℕ) : ℂ) ^ ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
      intro n
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [hg, knapA_zero1129]
      · simp only [hg, Complex.cpow_neg, div_eq_mul_inv]
    have hf0 : ((fun n : ℕ => ((knapA1129 χ₁ n : ℝ) : ℂ)) 0) = 0 := by
      simp [knapA_zero1129]
    have hsum_eq : ∑' n : ℕ, (((knapA1129 χ₁ n : ℝ)) : ℂ) /
          (((n : ℕ) : ℂ) ^ ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) =
        riemannZeta (2 + ((t : ℝ) : ℂ) * Complex.I) *
          χ₁.LFunction (2 + ((t : ℝ) : ℂ) * Complex.I) := by
      rw [← hL, LSeries_def₀ hf0]
    rw [funext hsplit, tsum_mul_left, hsum_eq]
    have hA : (Y : ℂ) ^ (-(W t)) =
        (Y : ℂ) ^ ((β₁ : ℂ) - (2 + ((t : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      simp only [hW]
      push_cast
      ring
    have hB : Complex.Gamma (W t) =
        Complex.Gamma ((2 + ((t : ℝ) : ℂ) * Complex.I) - (β₁ : ℂ)) := by
      congr 1
      simp only [hW]
      push_cast
      ring
    rw [hA, hB]
    unfold knapMellin1129
    ring
  -- (7) assembly
  have hchain : (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
      1 / (2 * (π : ℂ)) * ∑' n : ℕ, ∫ t : ℝ, g n t := by
    rw [Complex.ofReal_tsum]
    rw [tsum_congr fun n => ?_]
    · rw [tsum_mul_left]
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; exact hterm0
      · exact hterm n hn.ne'
  rw [hchain, MeasureTheory.integral_tsum_of_summable_integral_norm hIntg hSumm]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)]


section Port752ContourShift1129

open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate

/-! Lifted from `LeanLab/ExceptionalSet/KnapowskiResidues752.lean`, another chat's
uncommitted working-tree material for this LEAF (unit Task752), statements unchanged.
The `Hurwitz`-based growth input of that file is replaced here by a Phragmen-Lindelof
bound, `contourGrowthAux1129`. -/


private theorem cpow_continuous (Y β : ℝ) (hY : 0 < Y) :
    Continuous (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))

/-- The residue at one in the shift giving display 8.1. -/
theorem knapowski_mellin_residue_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hχ : χ ≠ 1) (hβ : β < 1) (hY : 0 < Y) :
    Tendsto (fun z : ℂ => (z - 1) * knapMellin1129 χ β Y z) (𝓝[≠] 1)
      (𝓝 ((Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1)) := by
  have hG : ContinuousAt (fun z : ℂ => Gamma (z - β)) 1 := by
    apply (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
    intro n h
    have hr := congrArg Complex.re h
    simp only [sub_re, one_re, ofReal_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL := (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
  have hK := (cpow_continuous Y β hY).continuousAt (x := 1)
  have h := ((hK.continuousWithinAt.tendsto.mul hG.continuousWithinAt.tendsto).mul
    riemannZeta_residue_one).mul hL.continuousWithinAt.tendsto
  refine (show Tendsto (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z) *
      Gamma (z - β) * ((z - 1) * riemannZeta z) * χ.LFunction z)
    (𝓝[≠] 1) _ from by simpa only [mul_one] using h).congr' ?_
  exact Eventually.of_forall fun z => by unfold knapMellin1129; ring


private theorem tendsto_sub_punctured (p : ℂ) :
    Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [sub_ne_zero] using hz

private theorem gamma_rec_residue :
    Tendsto (fun w : ℂ => (w + 1) * Gamma w) (𝓝[≠] (-1)) (𝓝 (-1)) := by
  have htranslate : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] (-1)) (𝓝[≠] 0) := by
    simpa only [sub_neg_eq_add] using tendsto_sub_punctured (-1)
  have hshift := tendsto_self_mul_Gamma_nhds_zero.comp htranslate
  have hden : Tendsto (fun w : ℂ => w) (𝓝[≠] (-1)) (𝓝 (-1)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun w : ℂ => (w + 1) * Gamma (w + 1) / w)
      (𝓝[≠] (-1)) (𝓝 ((1 : ℂ) / -1)) := hshift.div hden (by norm_num)
  rw [show (1 : ℂ) / -1 = -1 by norm_num] at hlim
  have he : ∀ᶠ w : ℂ in 𝓝[≠] (-1), w ≠ 0 :=
    nhdsWithin_le_nhds (compl_singleton_mem_nhds (by norm_num))
  apply hlim.congr'
  filter_upwards [he] with w hw
  rw [Gamma_add_one w hw]
  field_simp

/-- The residue at beta minus one in the shift giving display 8.1. -/
theorem knapowski_mellin_residue_beta_sub_one {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    Tendsto (fun z : ℂ => (z - ((β : ℂ) - 1)) * knapMellin1129 χ β Y z)
      (𝓝[≠] ((β : ℂ) - 1))
      (𝓝 (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))) := by
  let p : ℂ := (β : ℂ) - 1
  have hp : p ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp [p] at hr
    linarith
  have htranslate : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝[≠] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝 (p - (β : ℂ))) :=
        (tendsto_id.sub_const _).mono_left nhdsWithin_le_nhds
      rw [show p - (β : ℂ) = -1 by dsimp [p]; ring] at h
      exact h
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
      intro he
      apply hz
      dsimp [p]
      linear_combination he
  have hG := gamma_rec_residue.comp htranslate
  have hZ : Tendsto riemannZeta (𝓝[≠] p) (𝓝 (riemannZeta p)) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] p) (𝓝 (χ.LFunction p)) :=
    (χ.differentiableAt_LFunction p (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := p)
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  have hpow : (Y : ℂ) ^ ((β : ℂ) - p) = (Y : ℂ) := by
    rw [show (β : ℂ) - p = 1 by dsimp [p]; ring, cpow_one]
  rw [hpow, mul_neg_one] at h
  refine h.congr' ?_
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply, knapMellin1129]; ring


private theorem knap_mellin_meromorphic {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (β Y : ℝ) (hY : 0 < Y) (p : ℂ) :
    MeromorphicAt (knapMellin1129 χ β Y) p := by
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  have hG : MeromorphicAt (fun z : ℂ => Complex.Gamma (z - β)) p :=
    (Meromorphic.Gamma (p - β)).comp_analyticAt (g := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).meromorphicAt.mul hG).mul (meromorphicAt_zeta p)).mul
    (((DirichletCharacter.differentiable_LFunction hχ).analyticAt p).meromorphicAt)

private theorem knap_mellin_analytic_off_candidates {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y)
    (p : ℂ) (hp : -1 / 2 ≤ p.re) (hp1 : p ≠ 1) (hpβ : p ≠ (β : ℂ))
    (hpβ1 : p ≠ (β : ℂ) - 1) : AnalyticAt ℂ (knapMellin1129 χ β Y) p := by
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  let U : Set ℂ := ({z : ℂ | -2 < z.re} ∩ {0}ᶜ) ∩ {-1}ᶜ
  have hopen : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    isOpen_compl_singleton).inter isOpen_compl_singleton
  have hgp : p - (β : ℂ) ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (-2 : ℝ) < (p - (β : ℂ)).re
      simp only [sub_re, ofReal_re]
      linarith
    · exact sub_ne_zero.mpr hpβ
    · intro he
      apply hpβ1
      change p - (β : ℂ) = -1 at he
      linear_combination he
  have hgOn : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n hn
    have hr : -2 < z.re := hz.1.1
    have hnr := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hnr
    have hn₂ : (n : ℝ) < 2 := by linarith
    have hN : n < 2 := by exact_mod_cast hn₂
    interval_cases n
    · exact hz.1.2 (by simpa using hn)
    · exact hz.2 (by simpa using hn)
  have hG := (hgOn.analyticOnNhd hopen (p - β) hgp).comp
    (f := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).mul hG).mul (analyticAt_zeta hp1)).mul
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt p)

private theorem order_ge_neg_one_of_residue {f : ℂ → ℂ} {p c : ℂ}
    (hm : MeromorphicAt f p) (hL : Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 c)) :
    (-1 : ℤ) ≤ meromorphicOrderAt f p := by
  have hz : MeromorphicAt (fun z : ℂ => z - p) p := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hord := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hz.mul hm)).mp ⟨c, hL⟩
  rw [meromorphicOrderAt_mul hz hm, meromorphicOrderAt_id_sub_const] at hord
  by_cases he : meromorphicOrderAt f p = ⊤
  · simp [he]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp he
    rw [← hk] at hord ⊢
    have hi : (0 : ℤ) ≤ 1 + k := by exact_mod_cast hord
    exact_mod_cast (show (-1 : ℤ) ≤ k by omega)

private theorem knapowski_mellin_residue_beta {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    Tendsto (fun z : ℂ => (z - (β : ℂ)) * knapMellin1129 χ β Y z) (𝓝[≠] (β : ℂ))
      (𝓝 (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) := by
  have hp : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.ne
  have hG := tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_sub_punctured β)
  have hZ : Tendsto riemannZeta (𝓝[≠] (β : ℂ)) (𝓝 (riemannZeta (β : ℂ))) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] (β : ℂ)) (𝓝 (χ.LFunction (β : ℂ))) :=
    (χ.differentiableAt_LFunction (β : ℂ) (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := (β : ℂ))
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  change Tendsto _ (𝓝[≠] (β : ℂ))
    (𝓝 ((Y : ℂ) ^ ((β : ℂ) - (β : ℂ)) * 1 * riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) at h
  simp only [sub_self, cpow_zero, mul_one, one_mul] at h
  refine h.congr' <| Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply, knapMellin1129]
  ring

/-- The normalized finite rectangle identity for the contour move in display 8.1. -/
theorem knapowski_mellin_finite_contour {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y T : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ₁ : β < 1) (hY : 0 < Y) (hT : 0 < T) :
    RectangleIntegral' (knapMellin1129 χ β Y) ⟨-1 / 2, -T⟩ ⟨2, T⟩ =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1 +
        (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ)) +
        (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)) := by
  classical
  let z : ℂ := ⟨-1 / 2, -T⟩
  let w : ℂ := ⟨2, T⟩
  let F := knapMellin1129 χ β Y
  let R := Rectangle z w
  let P : Finset ℂ := {1, (β : ℂ), (β : ℂ) - 1}
  have hzwRe : z.re ≤ w.re := by norm_num [z, w]
  have hzwIm : z.im ≤ w.im := by dsimp [z, w]; linarith
  have hmem (p : ℂ) : p ∈ P ↔ p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) := by
    simp [P]
  have hp_coordinates (p : ℂ) (hp : p ∈ P) : -1 / 2 < p.re ∧ p.re < 2 ∧ p.im = 0 := by
    rcases (hmem p).mp hp with rfl | rfl | rfl
    · norm_num
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
  have hPsub : (P : Set ℂ) ⊆ R := by
    intro p hp
    obtain ⟨hreL, hreR, him⟩ := hp_coordinates p hp
    change p ∈ Rectangle z w
    rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe, Set.uIcc_of_le hzwIm]
    simp only [z, w, Set.mem_Icc]
    exact ⟨⟨hreL.le, hreR.le⟩, by rw [him]; constructor <;> linarith⟩
  have hFa (p : ℂ) (hp : p ∈ R) (hnot : p ∉ P) : AnalyticAt ℂ F p := by
    have hre : -1 / 2 ≤ p.re := by
      change p ∈ Rectangle z w at hp
      rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe] at hp
      exact hp.1.1
    have hh := fun h : p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) => hnot ((hmem p).mpr h)
    exact knap_mellin_analytic_off_candidates χ hχ β Y hβ₁ hY p hre (fun e => hh (.inl e))
      (fun e => hh (.inr (.inl e))) (fun e => hh (.inr (.inr e)))
  have hFmerom : MeromorphicOn F R := fun p _ => knap_mellin_meromorphic χ hχ β Y hY p
  have hFpos (p : ℂ) (hp : p ∈ R) (hn : p ∉ P) : 0 ≤ meromorphicOrderAt F p := by
    have ha := hFa p hp hn
    exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg ha.meromorphicAt).mp
      ⟨F p, ha.continuousAt.continuousWithinAt.tendsto⟩
  have hres₁ := knapowski_mellin_residue_one χ β Y hχ hβ₁ hY
  have hresβ := knapowski_mellin_residue_beta χ β Y hβ₁ hY
  have hresβ₁ := knapowski_mellin_residue_beta_sub_one χ β Y hβ₁ hY
  have hsimple : HasSimplePolesOn F R := by
    intro p hp
    by_cases hPp : p ∈ P
    · rcases (hmem p).mp hPp with rfl | rfl | rfl
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hres₁
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hresβ
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hresβ₁
    · have h01 : ((-1 : ℤ) : WithTop ℤ) ≤ 0 := by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0)
      exact h01.trans (hFpos _ hp hPp)
  have hpoles (p : ℂ) (hp : p ∈ R) (hneg : meromorphicOrderAt F p < 0) : p ∈ P := by
    by_contra hnot
    exact (not_lt_of_ge (hFpos p hp hnot)) hneg
  have hborder : Disjoint (RectangleBorder z w) {p | meromorphicOrderAt F p < 0} := by
    rw [Set.disjoint_left]
    intro p hp hneg
    obtain ⟨hreL, hreR, him⟩ :=
      hp_coordinates p (hpoles p (rectangleBorder_subset_rectangle _ _ hp) hneg)
    rcases hp with ((hp | hp) | hp) | hp
    · have hn : p.im = -T := hp.2
      linarith
    · have hn : p.re = -1 / 2 := hp.1
      linarith
    · have hn : p.im = T := hp.2
      linarith
    · have hn : p.re = 2 := hp.1
      linarith
  have hfinite : (R ∩ {p | meromorphicOrderAt F p < 0}).Finite :=
    (P : Set ℂ).toFinite.subset (fun p hp => hpoles p hp.1 hp.2)
  have hS : R ∩ {p | meromorphicOrderAt F p < 0} =
      (P : Set ℂ) ∩ {p | meromorphicOrderAt F p < 0} := by
    ext p
    exact ⟨fun h => ⟨hpoles p h.1 h.2, h.2⟩, fun h => ⟨hPsub h.1, h.2⟩⟩
  change RectangleIntegral' F z w = _
  rw [RectangleIntegral'_eq_sumResiduesIn hzwRe hzwIm hFmerom hborder hfinite hsimple]
  rw [sumResiduesIn_inter_eq_of_set_eq hS (fun p hp hneg =>
    residue_eq_zero_of_not_pole_of_meromorphicAt (hFmerom p (hPsub hp)) (not_lt.mp hneg))]
  rw [sumResiduesIn, Finset.tsum_subtype' P (fun p => residue F p)]
  have hnβ : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  have hn1 : (1 : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hn2 : (β : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have houter : (1 : ℂ) ∉ ({(β : ℂ), (β : ℂ) - 1} : Finset ℂ) := by
    simp [hnβ.symm, hn1]
  have hinner : (β : ℂ) ∉ ({(β : ℂ) - 1} : Finset ℂ) := by simpa only [Finset.mem_singleton] using hn2
  change ∑ p ∈ ({1, (β : ℂ), (β : ℂ) - 1} : Finset ℂ), residue F p = _
  rw [Finset.sum_insert houter, Finset.sum_insert hinner, Finset.sum_singleton]
  dsimp only [F]
  rw [residue_eq_of_tendsto hres₁, residue_eq_of_tendsto hresβ, residue_eq_of_tendsto hresβ₁]
  ring


private theorem gamma_strip_high_bound (z : ℂ) (hlo : -3 / 2 ≤ z.re) (hhi : z.re ≤ 3 / 2)
    (hIm : 1 ≤ |z.im|) :
    ‖Gamma z‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |z.im|) *
      Real.exp (-((π / 2) * |z.im|)) := by
  have hbase {w : ℂ} (hleft : 1 / 2 ≤ w.re) (hright : w.re ≤ 3 / 2) :
      ‖Gamma w‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |w.im|) *
        Real.exp (-((π / 2) * |w.im|)) := by
    have h1 := LeanLab.Linnik1951.gamma_absolute_decay442 w hleft hright
    have h2 : ‖w + 1‖ ≤ 3 * (1 + |w.im|) := by
      refine (norm_le_abs_re_add_abs_im (w + 1)).trans ?_
      simp only [add_re, one_re, add_im, one_im, add_zero,
        abs_of_nonneg (by linarith : 0 ≤ w.re + 1)]
      linarith [abs_nonneg w.im]
    calc
      _ ≤ _ := h1
      _ ≤ (Real.sqrt (2 * π) * (3 * (1 + |w.im|))) * Real.exp (-(π * |w.im| / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = _ := by rw [show -(π * |w.im| / 2) = -((π / 2) * |w.im|) by ring]; ring
  have hstep {w : ℂ} (hw : w.im = z.im) : ‖Gamma w‖ ≤ ‖Gamma (w + 1)‖ := by
    have hn : 1 ≤ ‖w‖ := hIm.trans (by rw [← hw]; exact abs_im_le_norm w)
    have hne : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hn)
    rw [Gamma_add_one w hne, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hn
  by_cases h : 1 / 2 ≤ z.re
  · exact hbase h hhi
  · by_cases h' : -1 / 2 ≤ z.re
    · exact (hstep rfl).trans (by
        have H := hbase (w := z + 1) (by simp; linarith) (by simp; linarith)
        simpa using H)
    · have H := hbase (w := z + 1 + 1) (by simp; linarith) (by simp; linarith)
      exact (hstep rfl).trans ((hstep (w := z + 1) (by simp)).trans (by simpa using H))

open MeasureTheory
open scoped Real

private theorem decay_quintic_tendsto :
    Tendsto (fun T : ℝ => (1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) atTop (𝓝 0) := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (π / 2) (by positivity)
  have he₂ : Tendsto (fun T : ℝ =>
      (2 : ℝ) ^ 5 * (T ^ (5 : ℝ) * Real.exp (-((π / 2) * T)))) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_mul] using he.const_mul ((2 : ℝ) ^ 5)
  apply squeeze_zero_norm' _ he₂
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg hT0]
  calc
    _ ≤ (2 * T) ^ 5 * Real.exp (-((π / 2) * T)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

private theorem vertical_integrable_of_quintic_bound (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hC : 0 < C) (hbound : ∀ t : ℝ, 1 ≤ |t| →
      ‖f t‖ ≤ C * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hg : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))) :
    Integrable f := by
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn (f := fun t : ℝ => ‖f t‖)
    (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hf.norm.continuousOn
  let D := max C (‖f v‖ / Real.exp (-(π / 2)))
  have hD : 0 ≤ D := hC.le.trans (le_max_left _ _)
  apply (hg.const_mul D).mono' hf.aestronglyMeasurable
  filter_upwards with t
  change ‖f t‖ ≤ D * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))
  by_cases ht : 1 ≤ |t|
  · exact (hbound t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have htab : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (le_of_lt (lt_of_not_ge ht))
    have hTm : Real.exp (-(π / 2)) ≤ Real.exp (-((π / 2) * |t|)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ht))
        (show (0 : ℝ) ≤ π / 2 by positivity)
      linarith
    have htOne : 1 ≤ (1 + |t|) ^ 5 := one_le_pow₀ (by linarith [abs_nonneg t])
    have hLo := (div_le_iff₀ (Real.exp_pos (-(π / 2)))).1
      (le_max_right C (‖f v‖ / Real.exp (-(π / 2))))
    exact (hv htab).trans (hLo.trans
      (mul_le_mul_of_nonneg_left (hTm.trans (le_mul_of_one_le_left (Real.exp_pos _).le htOne)) hD))

private theorem knapowski_contour_of_growth {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1)
    (hY : 0 < Y) (hzero : χ.LFunction (β : ℂ) = 0)
    (hgInt : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hGrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|)))) :
    1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I) =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        - (Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)
        + 1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I) := by
  obtain ⟨C, hC, hG⟩ := hGrowth
  let F := knapMellin1129 χ β Y
  let V := fun (σ t : ℝ) => F ((σ : ℂ) + (t : ℂ) * I)
  let H := fun T : ℝ => ∫ x : ℝ in -(1 / 2)..2, F ((x : ℂ) + (T : ℂ) * I)
  have hv (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) : Integrable (V σ) := by
    have hlo : -1 / 2 ≤ σ := hσ.elim (by intro he; rw [he]) (by intro he; rw [he]; norm_num)
    have hhi : σ ≤ 2 := hσ.elim (by intro he; rw [he]; norm_num) (by intro he; rw [he])
    have hContinuity : Continuous (V σ) := by
      apply continuous_iff_continuousAt.2
      intro t
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      have hs : s.re = σ := by simp [s]
      have hunique (x : ℝ) (hx₀ : -1 / 2 < x) (hx₁ : x < 2) : s ≠ (x : ℂ) := by
        intro he
        have hr : σ = x := by simpa only [hs, Complex.ofReal_re] using congrArg Complex.re he
        rcases hσ with h | h <;> linarith
      have hlast : s ≠ (β : ℂ) - 1 := by
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hunique (β - 1) (by linarith) (by linarith)
      have hl : ContinuousAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) t := by fun_prop
      exact (knap_mellin_analytic_off_candidates χ hχ β Y hβ hY s (hs ▸ hlo)
        (by simpa using hunique 1 (by norm_num) (by norm_num))
        (hunique β (by linarith) (by linarith)) hlast).continuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) hl
    apply vertical_integrable_of_quintic_bound (V σ) hContinuity C hC _ hgInt
    intro t ht
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    simpa only [him] using hG ((σ : ℂ) + (t : ℂ) * I)
      (hre.symm ▸ hlo) (hre.symm ▸ hhi) (him.symm ▸ ht)
  have hH (T : ℝ) (hT : 1 ≤ |T|) :
      ‖H T‖ ≤ (5 / 2) * C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -(1 / 2 : ℝ)) (b := 2)
      (C := C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))))
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * I)) (by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hx
        simpa using hG ((x : ℂ) + (T : ℂ) * I) (by simp; simpa only [neg_div] using hx.1.le)
          (by simp; exact hx.2) (by simpa using hT))
    dsimp [H]
    convert h using 1
    norm_num
    ring
  have hM := decay_quintic_tendsto.const_mul ((5 / 2 : ℝ) * C)
  have hHT : Tendsto H atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact hH T (hT.trans (le_abs_self _))
  have hHB : Tendsto (fun T : ℝ => H (-T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simpa only [abs_neg] using hH (-T) (by rw [abs_neg]; exact hT.trans (le_abs_self _))
  have hV (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) :
      Tendsto (fun T : ℝ => ∫ t in -T..T, V σ t) atTop (𝓝 (∫ t : ℝ, V σ t)) :=
    intervalIntegral_tendsto_integral (hv σ hσ) tendsto_neg_atTop_atBot tendsto_id
  have hR :
      Tendsto (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) atTop
        (𝓝 (1 / (2 * (π : ℂ) * I) *
          (I * (∫ t : ℝ, V 2 t) - I * (∫ t : ℝ, V (-1 / 2) t)))) := by
    have hd := (((hHB.sub hHT).add ((hV 2 (.inr rfl)).const_mul I)).sub
      ((hV (-1 / 2) (.inl rfl)).const_mul I)).const_mul (1 / (2 * (π : ℂ) * I))
    simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul,
      zero_sub, neg_zero, zero_add, H, V, neg_div] using hd
  let R := (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        + (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))
  have hRconst : (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) =ᶠ[atTop] (fun _ => R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [hzero, mul_zero, add_zero, R, F] using
      knapowski_mellin_finite_contour χ β Y T hχ hβ₀ hβ hY hT
  have heq := tendsto_nhds_unique hR (tendsto_const_nhds.congr' hRconst.symm)
  have hi : I ≠ 0 := I_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let L := ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I)
  let U := ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I)
  have heq' : 1 / (2 * (π : ℂ) * I) * (I * U - I * L) = R := by
    dsimp only [R, V, F] at heq
    simpa only [U, L, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat] using heq
  change 1 / (2 * (π : ℂ)) * U = _ + 1 / (2 * (π : ℂ)) * L
  calc
    _ = (1 / (2 * (π : ℂ) * I)) * (I * U - I * L) + 1 / (2 * (π : ℂ)) * L := by
      field_simp
      ring
    _ = _ := by rw [heq']; dsimp [R]; ring

end Port752ContourShift1129

section Port752HurwitzEM1129

open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate

/-! Lifted from `LeanLab/HelfgottMajor/SPLIT_S1_LFunction_EM2.lean`,
`SPLIT_S1_hurwitzZeta_EM2_eq.lean`, `SPLIT_S1_hurwitzZeta_EM2.lean`,
`LeanLab/ExceptionalSet/KnapowskiResidues752.lean` and
`LeanLab/Linnik1951/Burst1122LineShift.lean` (other chats' working-tree material),
statements unchanged: the two-term Euler-Maclaurin identity for `ζ(s, α)` and the
resulting strip bounds, so that the growth input of the contour shift is proved
inside this file. -/

namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex

variable {q : ℕ} [NeZero q]

theorem LFunction_eq_sum_Icc_hurwitzZeta (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q,
      χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [DirichletCharacter.LFunction, ZMod.LFunction]
  congr 1
  symm
  refine Finset.sum_bij' (fun a _ => (a : ZMod q))
    (fun j _ => if j.val = 0 then q else j.val) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro j _
    have hlt := ZMod.val_lt j
    split_ifs with h
    · simp [Finset.mem_Icc]; omega
    · simp [Finset.mem_Icc]; omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    by_cases haq : a = q
    · subst haq
      simp
    · have hlt : a < q := lt_of_le_of_ne ha.2 haq
      have hv : (a : ZMod q).val = a := ZMod.val_cast_of_lt hlt
      rw [hv]
      split_ifs with h0 <;> omega
  · intro j _
    split_ifs with h
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero j).mp h).symm
    · exact ZMod.natCast_zmod_val j
  · intro a _
    rw [ZMod.toAddCircle_natCast]

open MeasureTheory

lemma em2_unit {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm : -s - 1 ≠ 0)
    (hs2 : -s - 2 ≠ 0) :
    (x : ℂ) ^ (-s) = ((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 + s * (x : ℂ) ^ (-s - 1) / 12) -
      (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in x..x + 1,
        (((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : (1 - s) ≠ 0 := by intro h; apply hs1'; linear_combination -h
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  set H : ℝ → ℂ := fun y => ((y : ℂ) ^ (1 - s) / (s - 1) + (y : ℂ) ^ (-s) / 2 +
      s * (y : ℂ) ^ (-s - 1) / 12) + ((y : ℂ) - ((x : ℂ) + 1)) * (y : ℂ) ^ (-s) +
      s * (((y : ℂ) - x) ^ 2 - ((y : ℂ) - x)) / 2 * (y : ℂ) ^ (-s - 1) with hH
  have hle : x ≤ x + 1 := by linarith
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt H
      (-s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2))) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
    have p1 := hasDerivAt_ofReal_cpow_const hu0 h1s
    have p2 := hasDerivAt_ofReal_cpow_const hu0 hns
    have p3 := hasDerivAt_ofReal_cpow_const hu0 hsm
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have := ((((p1.div_const (s - 1)).add (p2.div_const 2)).add
      ((p3.const_mul s).div_const 12)).add ((lin.sub_const ((x : ℂ) + 1)).mul p2)).add
      (((((lin.sub_const (x : ℂ)).pow 2).sub (lin.sub_const (x : ℂ))).const_mul s).div_const 2
        |>.mul p3)
    convert this using 1
    have e1 : (u : ℂ) ^ (1 - s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [show (1 - s - 1) = -s - 2 + 2 by ring, cpow_add _ _ hu0', cpow_two]
    have e2 : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [← cpow_two, ← cpow_add _ _ hu0']
      congr 1
      ring
    have e3 : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) := by
      rw [show (-s - 1) = -s - 2 + 1 by ring, cpow_add _ _ hu0', cpow_one]
    have e4 : (u : ℂ) ^ (-s - 1 - 1) = (u : ℂ) ^ (-s - 2) := by
      rw [show (-s - 1 - 1) = -s - 2 by ring]
    simp only [Pi.sub_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_ofNat, mul_one]
    rw [e1, e4, e3, e2]
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ =>
      -s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2)))
      volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (hasDerivAt_ofReal_cpow_const hu0 hs2).continuousAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hF
  simp only [hH] at hF
  push_cast at hF ⊢
  linear_combination -hF

/-- PROVED burst 20261129 S1 EM2-split-p3, planned as LEAF MEDIUM: the two term Euler Maclaurin
identity for `ζ(s, α)` in the half plane of absolute convergence `Re s > 1`, `0 < α ≤ 1`:
`ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12
- s(s+1)/2 ∫_{N+α}^∞ B₂({u-α}) u^(-s-2) du`. Edwards, Riemann's Zeta Function, Chapter 6,
and Titchmarsh Section 2.1 display 2.1.5 shifted by `α`: `em2_unit` on each `[n+α, n+α+1]`,
`n ≥ N`, where `B₂({u-α}) = P(u)` on the closed interval, summed by induction, then `k → ∞`
against `hasSum_hurwitzZeta_of_one_lt_re`, using `(N+k+α)^r → 0` for `Re r < 0`. -/
theorem hurwitzZeta_EM2_eq_of_one_lt_re {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 1 < s.re) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hsm : -s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : -s - 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set c : ℝ := (N : ℝ) + α with hcdef
  have hc : 0 < c := by positivity
  set y : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ) + α with hydef
  have hypos : ∀ k, 0 < y k := fun k => by simp only [hydef]; positivity
  have hy0 : y 0 = c := by simp [hydef, hcdef]
  have hysucc : ∀ k, y (k + 1) = y k + 1 := by
    intro k; simp only [hydef]; push_cast; ring
  set Qf : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
    s * (x : ℂ) ^ (-s - 1) / 12 with hQdef
  set Bf : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
    (u : ℂ) ^ (-s - 2) with hBfdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous fun u : ℝ =>
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBfi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable Bf volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) hu.1
    apply ContinuousAt.continuousWithinAt
    exact hBc.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0.ne' hs2).continuousAt
  have hcongr : ∀ k, (∫ u in y k..y k + 1,
      (((u : ℂ) - (y k : ℂ)) ^ 2 - ((u : ℂ) - (y k : ℂ)) + 1 / 6) * (u : ℂ) ^ (-s - 2)) =
      ∫ u in y k..y k + 1, Bf u := by
    intro k
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hfr : Int.fract (u - α) = if u < y k + 1 then u - y k else 0 := by
      have e : u - α = (u - y k) + ((k + N : ℕ) : ℝ) := by simp only [hydef]; ring
      split_ifs with h
      · rw [e, Int.fract_add_natCast, Int.fract_eq_self]
        constructor <;> linarith [hu.1]
      · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
        have e2 : u - α = ((k + N + 1 : ℕ) : ℝ) := by
          rw [hu1]; simp only [hydef]; push_cast; ring
        rw [e2, Int.fract_natCast]
    simp only [hBfdef]
    rw [hfr]
    split_ifs with h
    · push_cast; ring
    · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
      rw [hu1]; push_cast; ring
  have stepB : ∀ k : ℕ, ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s) =
      Qf c - Qf (y k) - s * (s + 1) / 2 * ∫ u in c..y k, Bf u := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hysucc]
      have hu := em2_unit (hypos k) hs0 hs1 hsm hs2
      rw [hcongr k] at hu
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hBfi c (y k) hc (hypos k)) (hBfi (y k) (y k + 1) (hypos k) (by linarith [hypos k]))]
      simp only [hQdef] at hu ⊢
      linear_combination hu
  -- the limit `k → ∞`
  have hy : Tendsto y atTop atTop := by
    have h0 : Tendsto (fun k : ℕ => (k : ℝ) + ((N : ℝ) + α)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h0.congr' (Eventually.of_forall fun k => ?_)
    simp only [hydef]; push_cast; ring
  have hcpow0 : ∀ r : ℂ, r.re < 0 → Tendsto (fun k => ((y k : ℝ) : ℂ) ^ r) atTop (𝓝 0) := by
    intro r hr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (tendsto_rpow_neg_atTop (y := -r.re) (by linarith)).comp hy
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, neg_neg]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hypos k)]
  have hQ0 : Tendsto (fun k => Qf (y k)) atTop (𝓝 0) := by
    have h1 := (hcpow0 (1 - s) (by simp; linarith)).div_const (s - 1)
    have h2 := (hcpow0 (-s) (by simp; linarith)).div_const 2
    have h3 := ((hcpow0 (-s - 1) (by simp; linarith)).const_mul s).div_const 12
    have := (h1.add h2).add h3
    simp only [zero_div, mul_zero, add_zero] at this
    exact this
  have hBint : IntegrableOn Bf (Ioi c) := by
    have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
      have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
        measurable_fract.comp (measurable_id.sub_const α)
      exact ((hf.pow_const 2).sub hf).add_const _
    refine (integrableOn_Ioi_rpow_of_lt (show -s.re - 2 < -1 by linarith) hc).mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Set.mem_Ioi] at hx
      have h0 := Int.fract_nonneg (x - α)
      have h1 := Int.fract_lt_one (x - α)
      have hB1 : |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      simp only [hBfdef]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, re_ofNat]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hB1
  have hIoi := intervalIntegral_tendsto_integral_Ioi c hBint hy
  have hlim2 : Tendsto (fun k => ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (Qf c - 0 - s * (s + 1) / 2 * ∫ u in Ioi c, Bf u)) := by
    refine ((tendsto_const_nhds.sub hQ0).sub (hIoi.const_mul _)).congr'
      (Eventually.of_forall fun k => ?_)
    exact (stepB k).symm
  have hz := hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hz' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (hurwitzZeta (α : UnitAddCircle) s) := by
    convert hz using 1
    funext n
    rw [cpow_neg, one_div]
  have hz'' := (hasSum_nat_add_iff' N).mpr hz'
  have hz3 : HasSum (fun m => ((y m : ℝ) : ℂ) ^ (-s))
      (hurwitzZeta (α : UnitAddCircle) s - ∑ i ∈ Finset.range N, ((i : ℂ) + (α : ℂ)) ^ (-s)) := by
    convert hz'' using 1
    funext m
    simp only [hydef]
    push_cast
    ring_nf
  have hval := tendsto_nhds_unique hz3.tendsto_sum_nat hlim2
  simp only [hQdef, hcdef] at hval
  push_cast at hval ⊢
  linear_combination hval

/-- PROVED burst 20261129 S1 EM2-split-p3, planned as LEAF MEDIUM: for `c > 0` the remainder
integral `s ↦ ∫_c^∞ B₂({u-α}) u^(-s-2) du` is analytic on `Re s > -1`. Titchmarsh Section 2.1,
after display 2.1.5: the integral converges absolutely and locally uniformly there since
`|B₂| ≤ 1/6`. In Lean the integral is the Mellin transform at `-s-1` of the bounded weight
`1_{u>c} B₂({u-α})`, which vanishes near `0`, so `mellin_differentiableAt_of_isBigO_rpow` gives
differentiability and `DifferentiableOn.analyticOnNhd` analyticity on the open half plane. -/
theorem EM2_shift_int_analyticOnNhd {α c : ℝ} (hc : 0 < c) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
      {s : ℂ | -1 < s.re} := by
  set B : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ)
    with hBdef
  set g : ℝ → ℂ := (Ioi c).indicator B with hgdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous B :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBb : ∀ x, ‖B x‖ ≤ 1 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> nlinarith
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    simp only [hgdef, indicator]
    split_ifs
    · exact hBb x
    · simp
  have key : ∀ s : ℂ, (∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      mellin g (-s - 1) := by
    intro s
    calc (∫ u in Ioi c,
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
        = ∫ t in Ioi 0 ∩ Ioi c, (t : ℂ) ^ (-s - 1 - 1) • B t := by
          rw [Ioi_inter_Ioi, sup_eq_right.mpr hc.le]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [smul_eq_mul, hBdef]
          rw [show -s - 1 - 1 = -s - 2 by ring]
          ring
      _ = ∫ t in Ioi 0, (Ioi c).indicator (fun t => (t : ℂ) ^ (-s - 1 - 1) • B t) t :=
          (setIntegral_indicator measurableSet_Ioi).symm
      _ = mellin g (-s - 1) := by
          unfold mellin
          congr 1
          ext t
          simp only [hgdef, indicator]
          split_ifs <;> simp
  have hfun : (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      fun s => mellin g (-s - 1) := funext key
  rw [hfun]
  have hfc : LocallyIntegrableOn g (Ioi 0) :=
    ((hBc.locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hf_top : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hgb x
  have hd : DifferentiableOn ℂ (fun s => mellin g (-s - 1)) {s : ℂ | -1 < s.re} := by
    intro z hz
    have hz' : -1 < z.re := hz
    have hf_bot : g =O[𝓝[>] 0] (· ^ (-((-z - 1).re - 1))) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      have hn : t ∉ Ioi c := by rw [Set.mem_Ioi, not_lt]; exact ht.2.le
      simp only [hgdef]
      exact (Set.indicator_of_notMem hn _).symm
    have hm : DifferentiableAt ℂ (mellin g) (-z - 1) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top
        (by simp only [sub_re, neg_re, one_re]; linarith) hf_bot (by linarith)
    exact (hm.comp z ((differentiableAt_id.neg).sub_const 1)).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)


theorem norm_EM2_shift_int_le {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -1 < s.re) :
    ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
      (u : ℂ) ^ (-s - 2)‖ ≤ c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
  have hB : ∀ x : ℝ, |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 / 6 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    rw [abs_le]; constructor <;> nlinarith
  have domBound {x : ℝ} (hu : x ∈ Ioi c) :
      |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| * ‖(x : ℂ) ^ (-s - 2)‖
        ≤ 1 / 6 * x ^ (-s.re - 2) := by
    rw [Set.mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (hB x) (Real.rpow_nonneg (by linarith) _)
  have domIntegral : Integrable (fun x : ℝ => 1 / 6 * x ^ (-s.re - 2))
      (volume.restrict (Set.Ioi c)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul _
  have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
    have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
      measurable_fract.comp (measurable_id.sub_const α)
    exact ((hf.pow_const 2).sub hf).add_const _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) hc
  have hval : ∫ x in Ioi c, 1 / 6 * x ^ (-s.re - 2) = c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
    rw [integral_const_mul, hI]
    have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]
    have hp : s.re + 1 ≠ 0 := by linarith
    have hp' : -s.re - 1 ≠ 0 := by intro h; apply hp; linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ domIntegral ?_
  · refine domIntegral.mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact domBound hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact domBound hx


end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

/-- Textbook integrability step for P0093 page 157: every power of the absolute value
times a two sided exponential decay is integrable on the real line. -/
theorem abs_pow_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) := by
  have hk : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(δ * t))) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (k : ℝ)) (p := 1) (b := δ) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by norm_num) hδ
  have hp : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ioi 0) := by
    refine hk.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos (show (0 : ℝ) < t from ht)]
  have hc : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hp
  have hn : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Iic 0) := by
    have hn := (show IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|)))
      (Set.Ici (-0)) from by simpa using hc).comp_neg_Iic
    simpa only [abs_neg] using hn
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hn.union hp

/-- Textbook integrability step for P0093 page 157: the weight one plus absolute t to the
fifth times exp of minus delta absolute t is integrable for delta positive. -/
theorem quintic_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) :
    Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))) := by
  have h0 := abs_pow_exp_integrable_b1122x δ hδ 0
  have h5 := abs_pow_exp_integrable_b1122x δ hδ 5
  refine Integrable.mono' ((h0.add h5).const_mul 32) ?_ (ae_of_all _ fun t => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ =>
      (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))).aestronglyMeasurable
  · have hx : 0 ≤ |t| := abs_nonneg t
    have hpoly : (1 + |t|) ^ 5 ≤ 32 * (|t| ^ 0 + |t| ^ 5) := by
      rcases le_total |t| 1 with h | h
      · have h32 : (1 + |t|) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        have h5 : 0 ≤ |t| ^ 5 := by positivity
        rw [pow_zero]
        linarith
      · have h32 : (1 + |t|) ^ 5 ≤ (2 * |t|) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 5
        rw [mul_pow] at h32
        rw [pow_zero]
        linarith
    have he : 0 < Real.exp (-(δ * |t|)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith

open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

private theorem hurwitz_EM2_nonreal {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1)
    {s : ℂ} (hs : -1 < s.re) (hn : s.im ≠ 0) :
    hurwitzZeta (α : UnitAddCircle) s =
      (α : ℂ) ^ (-s) + ((1 + α : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((1 + α : ℝ) : ℂ) ^ (-s) / 2 + s * ((1 + α : ℝ) : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * ∫ u in Ioi (1 + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  let c : ℝ := if 0 < s.im then 1 else -1
  have hc₀ : c * c = 1 := by by_cases h : 0 < s.im <;> simp [c, h]
  let z₀ : ℂ := (2 : ℂ) + (c : ℂ) * I
  let U : Set ℂ := {z : ℂ | -1 < z.re} ∩ {z : ℂ | 0 < c * z.im}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have hUcv : Convex ℝ U := by
    apply (convex_halfSpace_re_gt (-1 : ℝ)).inter
    exact (convex_Ioi (0 : ℝ)).linear_preimage (c • Complex.imCLM.toLinearMap)
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    change 0 < c * s.im
    by_cases hp : 0 < s.im
    · simp [c, hp]
    · have hm := lt_of_le_of_ne (le_of_not_gt hp) hn
      simpa [c, hp] using neg_pos.mpr hm
  have hz₀ : z₀ ∈ U := by
    refine ⟨by change (-1 : ℝ) < z₀.re; norm_num [z₀], ?_⟩
    change 0 < c * z₀.im
    simp [z₀, hc₀]
  have hnU (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    intro he
    have hh : 0 < c * z.im := hz.2
    rw [he, one_im, mul_zero] at hh
    exact (lt_irrefl 0) hh
  let f := fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z
  let g := fun z : ℂ =>
    (α : ℂ) ^ (-z) + ((1 + α : ℝ) : ℂ) ^ (1 - z) / (z - 1) +
      ((1 + α : ℝ) : ℂ) ^ (-z) / 2 + z * ((1 + α : ℝ) : ℂ) ^ (-z - 1) / 12 -
    z * (z + 1) / 2 * ∫ u in Ioi (1 + α),
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 2)
  have hF : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    exact (differentiableAt_hurwitzZeta _ (hnU z hz)).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    have hzR : -1 < z.re := hz.1
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hnU z hz)
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hα1 : ((1 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hI := (EM2_shift_int_analyticOnNhd (α := α) (c := 1 + α) (by positivity) z hzR).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    dsimp [g]
    fun_prop (disch := first | exact Or.inl hα0 | exact Or.inl hα1 | assumption)
  have hev : f =ᶠ[𝓝 z₀] g := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by norm_num [z₀])
    filter_upwards [hmem] with z hz
    simpa only [f, g, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, zero_add,
      Complex.ofReal_add, Complex.ofReal_one] using hurwitzZeta_EM2_eq_of_one_lt_re ha ha₁ hz 1
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hUcv.isPreconnected hz₀ hev hsU


private theorem hurwitz_strip_bound {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1) {s : ℂ}
    (hsl : -1 / 2 ≤ s.re) (hsu : s.re ≤ 2) (him : 1 ≤ |s.im|) :
    ‖hurwitzZeta (α : UnitAddCircle) s‖ ≤ (α ^ (-2 : ℝ) + 10) * (1 + |s.im|) ^ 2 := by
  have hn : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; norm_num at him
  rw [hurwitz_EM2_nonreal ha ha₁ (by linarith) hn]
  let c := 1 + α
  let u := 1 + |s.im|
  have hC : 1 ≤ c := by dsimp [c]; linarith
  have hC2 : c ≤ 2 := by dsimp [c]; linarith
  have hu : 1 ≤ u := by dsimp [u]; linarith [abs_nonneg s.im]
  have hU2 : u ≤ u ^ 2 := by nlinarith
  have hU3 : 1 ≤ u ^ 2 := hu.trans hU2
  have hS : ‖s‖ ≤ 2 * u := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    have h := abs_le.2 (show -2 ≤ s.re ∧ s.re ≤ 2 from ⟨by linarith, hsu⟩)
    dsimp [u]
    linarith [abs_nonneg s.im]
  have hS1 : ‖s + 1‖ ≤ 3 * u := by
    calc
      _ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
      _ ≤ _ := by linarith
  have hA : ‖(α : ℂ) ^ (-s)‖ ≤ α ^ (-2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, neg_re]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha₁ (by linarith)
  have hpow (v : ℂ) (hv : v.re ≤ 2) : ‖(c : ℂ) ^ v‖ ≤ 4 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hC)]
    calc
      _ ≤ c ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC hv
      _ = c ^ 2 := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2 - c by linarith) (show 0 ≤ c + 2 by linarith)]
  have hden : 1 ≤ ‖s - 1‖ := him.trans (by simpa using abs_im_le_norm (s - 1))
  have hB : ‖(c : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 4 := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hden).trans (hpow _ (by simp; linarith))
  have hC₁ : ‖(c : ℂ) ^ (-s) / 2‖ ≤ 2 := by
    rw [norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    norm_num
    exact hpow (-s) (by simp; linarith)
  have hD : ‖s * (c : ℂ) ^ (-s - 1) / 12‖ ≤ u := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    have hnorm := mul_le_mul hS (hpow (-s - 1) (by simp; linarith))
      (norm_nonneg _) (mul_nonneg (by norm_num) (by linarith))
    linarith
  let r := ∫ v in Ioi c,
    (((Int.fract (v - α)) ^ 2 - Int.fract (v - α) + 1 / 6 : ℝ) : ℂ) * (v : ℂ) ^ (-s - 2)
  have hr : ‖r‖ ≤ 1 / 3 := by
    refine (norm_EM2_shift_int_le (α := α) (zero_lt_one.trans_le hC) (by linarith : -1 < s.re)).trans ?_
    have hq : c ^ (-s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hC (by linarith)
    apply (div_le_iff₀ (by linarith : 0 < 6 * (s.re + 1))).mpr
    linarith
  have hE : ‖s * (s + 1) / 2 * r‖ ≤ u ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have h0 : 0 ≤ u := by linarith
    calc
      _ ≤ ((2 * u) * (3 * u) / 2) * (1 / 3) := by
        gcongr
      _ = _ := by ring
  change ‖(α : ℂ) ^ (-s) + (c : ℂ) ^ (1 - s) / (s - 1) +
    (c : ℂ) ^ (-s) / 2 + s * (c : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * r‖ ≤ (α ^ (-2 : ℝ) + 10) * u ^ 2
  calc
    _ ≤ α ^ (-2 : ℝ) + 4 + 2 + u + u ^ 2 := by
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC₁))
          hD)) hE)
    _ ≤ α ^ (-2 : ℝ) * u ^ 2 + 10 * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hU3 (Real.rpow_nonneg ha.le (-2 : ℝ))]
    _ = _ := by ring


private theorem LFunction_strip_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  let H := fun a : ℕ => ((a : ℝ) / (m : ℝ)) ^ (-2 : ℝ) + 10
  let W := ∑ a ∈ Finset.Icc 1 m, H a
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by dsimp [H]; positivity
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  refine ⟨(m : ℝ) * W + 1, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  rw [LFunction_eq_sum_Icc_hurwitzZeta, norm_mul]
  have hpow : ‖(m : ℂ) ^ (-s)‖ ≤ (m : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne m)), neg_re]
    calc
      _ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      _ = _ := Real.rpow_one _
  have hSum : ‖∑ a ∈ Finset.Icc 1 m, χ a *
      hurwitzZeta (((a : ℝ) / m : ℝ) : UnitAddCircle) s‖ ≤ W * (1 + |s.im|) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [show W = ∑ a ∈ Finset.Icc 1 m, H a from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have hα1 : (a : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp ha).2
    have hα0 : 0 < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (hurwitz_strip_bound (div_pos hα0 hmpos) ((div_le_one hmpos).mpr hα1) hs₀ hs₁ ht)
  calc
    _ ≤ (m : ℝ) * (W * (1 + |s.im|) ^ 2) :=
      mul_le_mul hpow hSum (norm_nonneg _) hmpos.le
    _ = ((m : ℝ) * W) * (1 + |s.im|) ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith


private theorem knapowski_mellin_quintic_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1) (hY : 0 < Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|))) := by
  obtain ⟨CL, hCL, hL⟩ := LFunction_strip_bound χ
  obtain ⟨CZ, hCZ, hZ⟩ := LFunction_strip_bound (1 : DirichletCharacter ℂ 1)
  let CY := Y ^ (-2 : ℝ) + Y ^ (2 : ℝ)
  let G := 3 * Real.sqrt (2 * π)
  have hCY : 0 < CY := by dsimp [CY]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨CY * G * CZ * CL, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  have hYpow : ‖(Y : ℂ) ^ ((β : ℂ) - s)‖ ≤ CY := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, Complex.sub_re, Complex.ofReal_re]
    by_cases h : Y ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hY h (by linarith : -2 ≤ β - s.re)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith : β - s.re ≤ 2)).trans
        (le_add_of_nonneg_left (by positivity))
  have hΓ : ‖Gamma (s - (β : ℂ))‖ ≤ G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|)) := by
    have hg := gamma_strip_high_bound (s - (β : ℂ)) (by simp; linarith) (by simp; linarith)
      (by simpa using ht)
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hg
  have hZ' : ‖riemannZeta s‖ ≤ CZ * (1 + |s.im|) ^ 2 := by simpa using hZ s hs₀ hs₁ ht
  rw [knapMellin1129, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ CY * (G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|))) *
        (CZ * (1 + |s.im|) ^ 2) * (CL * (1 + |s.im|) ^ 2) := by
      gcongr
      exact hL s hs₀ hs₁ ht
    _ = _ := by ring


end Port752HurwitzEM1129

section Port752ContourShiftWiring1129

open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate

/-- Display (8.1), the contour shift, from the residues and the growth bound. -/
private theorem contourShiftAux1129 : ∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I) := by
  intro m _ χ β Y hχ _ hβ₀ hβ hzero hY
  have hI : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))) :=
    quintic_exp_integrable_b1122x (π / 2) (by positivity)
  exact knapowski_contour_of_growth χ β Y hχ hβ₀ hβ hY hzero hI
    (knapowski_mellin_quintic_bound χ β Y hβ₀ hβ hY)

end Port752ContourShiftWiring1129

/-- LEAF: Knapowski 1962 page 177, display (8.1), "moving the line of
integration from `σ = 2` to `σ = -1/2` and using the theorem of residues".
Class HARD. In the strip the integrand has the residue
`Y^(β₁ - 1) Γ(1 - β₁) L(1, χ₁)` at `s = 1`, a removable point at `s = β₁` since
`L(β₁, χ₁) = 0`, and the residue `-Y ζ(β₁ - 1) L(β₁ - 1, χ₁)` at `s = β₁ - 1`
from the pole of `Γ` at `-1`. See DECISION 1 for `3/4 ≤ β₁`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_contour_shift_1129 : ∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I) := contourShiftAux1129

section Port752ShiftedBound1129

open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate

/-! Lifted from `LeanLab/ExceptionalSet/KnapowskiShiftBound752.lean`, another chat's
uncommitted working-tree proof of this LEAF (unit Task752). Statements unchanged. -/

private theorem norm_primitive_rootNumber {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) : ‖χ.rootNumber‖ = 1 := by
  classical
  have hτ : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
    rw [← LeanLab.PNTPort.LargeSieve.normSq_gaussSum_of_isPrimitive hp, Real.sqrt_sq (norm_nonneg _)]
  have hq : ‖((q : ℂ)) ^ ((1 / 2 : ℂ))‖ = Real.sqrt q := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), Real.sqrt_eq_rpow]
    norm_num
  have hI : ‖(Complex.I) ^ (if χ.Even then 0 else 1)‖ = 1 := by
    split_ifs <;> simp
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, hτ, hq, hI, div_one]
  exact div_self (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))).ne'

/-- The conjugate of Deligne's real Gamma factor; newer Mathlib versions have it. -/
private theorem gammaReal_conj_rc3 (s : ℂ) :
    Complex.Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Complex.Gammaℝ s) := by
  have h2 : (starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (s / 2) := by
    rw [map_div₀, Complex.conj_ofNat]
  have h3 : -(starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (-s / 2) := by
    rw [map_div₀, Complex.conj_ofNat, map_neg]
  have harg : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, h2, h3, Complex.Gamma_conj,
    Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

private theorem norm_gammaReal_left_ratio (s : ℂ) (hs : s.re = -1 / 2) (a : ℕ)
    (ha : a = 0 ∨ a = 1) :
    ‖Gammaℝ (1 - s + a) / Gammaℝ (s + a)‖ ≤ 1 + |s.im| := by
  let z := s + (a : ℂ)
  have hzre : z.re = -1 / 2 + (a : ℝ) := by simp [z, hs]
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_re] at hzre
    rcases ha with rfl | rfl <;> norm_num at hzre
  have hΓ0 : Gammaℝ z ≠ 0 := by
    intro hzero
    obtain ⟨n, hz⟩ := Gammaℝ_eq_zero_iff.mp hzero
    have hre := congrArg Complex.re hz
    simp [hzre] at hre
    rcases ha with rfl | rfl <;> push_cast at hre <;>
      linarith [Nat.cast_nonneg (α := ℝ) n, show (1 : ℝ) ≤ (n : ℝ) by
        rcases n.eq_zero_or_pos with rfl | hn
        · norm_num at hre
        · exact_mod_cast hn]
  have hrel : 1 - s + (a : ℂ) = conj z + 2 := by
    apply Complex.ext
    · simp [z, hs]
      ring
    · simp [z]
  rw [hrel, Gammaℝ_add_two ((map_ne_zero _).2 hz0), norm_div, norm_div, norm_div, norm_mul,
    gammaReal_conj_rc3, norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have hnorm : ‖z‖ ≤ 1 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rcases ha with rfl | rfl <;> norm_num [z, hs]
  change ‖Gammaℝ z‖ * ‖conj z‖ / 2 / π / ‖Gammaℝ z‖ ≤ _
  rw [norm_conj, show ‖Gammaℝ z‖ * ‖z‖ / 2 / π / ‖Gammaℝ z‖ = ‖z‖ / (2 * π) by
    field_simp [norm_ne_zero_iff.mpr hΓ0, Real.pi_ne_zero]]
  exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans hnorm

private theorem quadratic_LFunction_fe {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hds : 0 < (1 - s).re) (hs : s ≠ 0 ∨ q ≠ 1)
    (a : ℕ) (hpar : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) :
    χ.LFunction s =
      (q : ℂ) ^ (1 - s - 1 / 2) * χ.rootNumber * χ.LFunction (1 - s) *
        (Gammaℝ (1 - s + a) / Gammaℝ (s + a)) := by
  have hInv : χ⁻¹ = χ := (eq_inv_of_mul_eq_one_left hχ).symm
  have hF (w : ℂ) : χ.gammaFactor w = Gammaℝ (w + a) := by
    rcases hpar with ⟨he, rfl⟩ | ⟨ho, rfl⟩
    · simp [he.gammaFactor_def]
    · simp [ho.gammaFactor_def]
  have ha0 : 0 < (1 - s + (a : ℂ)).re := by
    rw [add_re, natCast_re]
    exact add_pos_of_pos_of_nonneg hds (Nat.cast_nonneg _)
  have hdual : χ.completedLFunction (1 - s) = χ.LFunction (1 - s) * Gammaℝ (1 - s + a) := by
    have hd0 : 1 - s ≠ 0 := by intro hz; rw [hz, zero_re] at hds; exact (lt_irrefl 0) hds
    have h := χ.LFunction_eq_completed_div_gammaFactor (1 - s) (.inl hd0)
    rw [hF, eq_div_iff (Gammaℝ_ne_zero_of_re_pos ha0)] at h
    exact h.symm
  have hfe := hp.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel, hInv, hdual] at hfe
  rw [χ.LFunction_eq_completed_div_gammaFactor s hs, hF, hfe]
  simp only [div_eq_mul_inv]
  ring

private theorem primitive_quadratic_LFunction_left_bound {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) :
    ‖χ.LFunction s‖ ≤ (q : ℝ) * Z * (1 + |s.im|) := by
  have hds : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hs0 : s ≠ 0 := by intro he; rw [he, zero_re] at hs; norm_num at hs
  have hq : ‖(q : ℂ) ^ (1 - s - 1 / 2)‖ = (q : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    simp [hs]
    norm_num
  have hdLine : 1 - s = (3 : ℂ) / 2 + I * (-(s.im) : ℝ) := by
    apply Complex.ext <;> norm_num [hs]
  have hd : ‖χ.LFunction (1 - s)‖ ≤ Z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hds]; norm_num), hdLine]
    exact norm_LSeries_le_Z (fun n => χ.norm_le_one _) (-s.im)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
    rcases χ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  rw [quadratic_LFunction_fe hp hχ s (by rw [hds]; norm_num) (.inl hs0) a hp',
    norm_mul, norm_mul, norm_mul, hq, norm_primitive_rootNumber hp, mul_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    (norm_gammaReal_left_ratio s hs a (hp'.imp And.right And.right))
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) Z_pos.le)

private theorem changeLevel_euler_bound {q m : ℕ} [NeZero q] [NeZero m]
    (hqm : q ∣ m) (ψ : DirichletCharacter ℂ q) (s : ℂ) (hs : -1 / 2 ≤ s.re) :
    ‖∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))‖ ≤ 2 * (m / q : ℕ) := by
  classical
  let P := m.primeFactors.filter (fun p => ¬ p ∣ q)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ ¬ p ∣ q :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hdiv : ∏ p ∈ P, p ∣ m / q := by
    refine (Finset.prod_dvd_prod_of_subset _ _ id (show P ⊆ (m / q).primeFactors from ?_)).trans
      (Nat.prod_primeFactors_dvd _)
    intro p hp
    have hpm := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hm : q * (m / q) = m := Nat.mul_div_cancel' hqm
    rw [← hm] at hpm
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1, ((hP p hp).1.dvd_mul.mp hpm).resolve_left
      (hP p hp).2, by
      intro hz
      rw [hz, mul_zero] at hm
      exact NeZero.ne m hm.symm⟩
  have hnorm (p : ℕ) (hp : p ∈ P) :
      ‖1 - ψ p * (p : ℂ) ^ (-s)‖ ≤ 1 + Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.one_le
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖ψ p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one, norm_mul, norm_natCast_cpow_of_pos (hP p hp).1.pos, neg_re, Real.sqrt_eq_rpow]
        exact add_le_add_right ((mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)).trans
          (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))) 1
  have heuler : (∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))) =
      ∏ p ∈ P, (1 - ψ p * (p : ℂ) ^ (-s)) := by
    rw [show P = m.primeFactors.filter (fun p => ¬ p ∣ q) from rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases h : p ∣ q
    · have hn : ¬ IsUnit (p : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime, (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd]
        exact not_not_intro h
      simp [h, MulChar.map_nonunit _ hn]
    · simp [h]
  have hfac (p : ℕ) (hp : p ∈ P) : 1 + Real.sqrt (p : ℝ) ≤ (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
    by_cases he : p = 2
    · subst p
      have : Real.sqrt 2 ≤ 3 := Real.sqrt_le_iff.2 (by norm_num)
      norm_num
      linarith
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by
        have := (hP p hp).1.two_le
        omega)
      have hr : Real.sqrt (p : ℝ) ≤ (p : ℝ) - 1 :=
        Real.sqrt_le_iff.2 ⟨by linarith, by
          nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 3 by linarith) (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]⟩
      simp [he]
      linarith
  rw [heuler, norm_prod]
  calc
    _ ≤ ∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      exact fun p hp => (hnorm p hp).trans (hfac p hp)
    _ = (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) * (∏ p ∈ P, (p : ℝ)) :=
      Finset.prod_mul_distrib
    _ ≤ 2 * (m / q : ℕ) := by
      have hconst : (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) ≤ 2 := by
        rw [← Finset.prod_filter]
        by_cases hmem : 2 ∈ P
        · have he : P.filter (fun p => p = 2) = {2} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · exact And.right
            · rintro rfl
              exact ⟨hmem, rfl⟩
          simp [he]
        · have he : P.filter (fun p => p = 2) = ∅ := Finset.filter_eq_empty_iff.mpr (by
            intro p hp h
            exact hmem (h ▸ hp))
          rw [he]
          norm_num
      have hp : (∏ p ∈ P, p) ≤ m / q := by
        apply Nat.le_of_dvd _ hdiv
        exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hqm)
          (Nat.pos_of_ne_zero (NeZero.ne q))
      gcongr
      rw [← Nat.cast_prod]
      exact_mod_cast hp


private theorem quadratic_primitiveCharacter_sq {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1) :
    χ.primitiveCharacter * χ.primitiveCharacter = 1 := by
  apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
  rw [map_mul, map_one, DirichletCharacter.changeLevel_primitiveCharacter, hχ]

private theorem quadratic_LFunction_left_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) :
    ‖χ.LFunction s‖ ≤ 2 * (m : ℝ) * Z * (1 + |s.im|) := by
  have hs1 : s ≠ 1 := by intro he; rw [he, one_re] at hs; norm_num at hs
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have he : (q : ℝ) * (m / q : ℕ) = m := by
    exact_mod_cast Nat.mul_div_cancel' hq
  have hψ := primitive_quadratic_LFunction_left_bound χ.primitiveCharacter_isPrimitive
    (quadratic_primitiveCharacter_sq χ hχ) s hs
  have hf := changeLevel_euler_bound hq ψ s (le_of_eq hs.symm)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hs1), norm_mul]
  calc
    _ ≤ ((q : ℝ) * Z * (1 + |s.im|)) * (2 * ↑(m / q)) :=
      mul_le_mul hψ hf (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Z_pos.le) (by positivity))
    _ = _ := by
      rw [show (q : ℝ) * Z * (1 + |s.im|) * (2 * ↑(m / q)) =
        2 * ((q : ℝ) * ↑(m / q)) * Z * (1 + |s.im|) by ring, he]

private theorem zeta_left_bound (s : ℂ) (hs : s.re = -1 / 2) :
    ‖riemannZeta s‖ ≤ Z * (1 + |s.im|) := by
  have hp : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    DirichletCharacter.isPrimitive_one_level_one
  have h := primitive_quadratic_LFunction_left_bound hp (one_mul _) s hs
  simpa using h

private theorem gammaReal_ratio_bounded_on_real (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  let f := fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)
  have hc : ContinuousOn (fun u => ‖f u‖) K := by
    intro u hu
    have hz : 0 < (1 - (u : ℂ) + (a : ℂ)).re := by
      have hu' : u ≤ 0 := hu.2
      simp
      linarith [Nat.cast_nonneg (α := ℝ) a]
    have hInv : Continuous (fun w : ℂ => (Gammaℝ w)⁻¹) :=
      differentiable_Gammaℝ_inv.continuous
    have hdu : ContinuousAt (fun u : ℝ => (Gammaℝ (1 - (u : ℂ) + a))⁻¹) u :=
      (hInv.comp (by fun_prop)).continuousAt
    have hn : ContinuousAt (fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a)) u := by
      have h := hdu.inv₀ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
      change ContinuousAt (fun y : ℝ => ((Gammaℝ (1 - (y : ℂ) + a))⁻¹)⁻¹) u at h
      simpa only [inv_inv] using h
    have hd : Continuous (fun u : ℝ => (Gammaℝ ((u : ℂ) + a))⁻¹) :=
      hInv.comp (by fun_prop)
    exact (hn.mul hd.continuousAt).norm.continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖f u₀‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩

private theorem zeta_real_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖riemannZeta (u : ℂ)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  have hc : ContinuousOn (fun u : ℝ => ‖riemannZeta (u : ℂ)‖) K := by
    intro u hu
    have hneq : (u : ℂ) ≠ 1 := by
      exact_mod_cast (show u ≠ 1 from ne_of_lt ((show u ≤ 0 from hu.2).trans_lt zero_lt_one))
    exact (((differentiableAt_riemannZeta hneq).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm).continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖riemannZeta (u₀ : ℂ)‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩

private theorem norm_LFunction_real_ge_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (u : ℝ) (hu : 1 ≤ u) :
    ‖χ.LFunction (u : ℂ)‖ ≤ u * (Real.log q + 1) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hu0 : 0 < u := one_pos.trans_le hu
  have hA (t : ℝ) (ht : 0 ≤ t) : ‖A χ t‖ ≤ t := by
    unfold A
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => χ.norm_le_one _
      _ ≤ t := by simpa using Nat.floor_le ht
  let f : ℝ → ℂ := fun t => A χ t * (t : ℂ) ^ (-((u : ℂ) + 1))
  have hfn (t : ℝ) (ht : 1 < t) : ‖f t‖ ≤ ‖A χ t‖ * t ^ (-2 : ℝ) := by
    rw [show f t = A χ t * (t : ℂ) ^ (-((u : ℂ) + 1)) from rfl,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    simp only [neg_re, add_re, ofReal_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
      (norm_nonneg _)
  have hfmeas : Measurable f := (measurable_A χ).mul (by fun_prop)
  have hshort (t : ℝ) (ht : t ∈ Ioc 1 (q : ℝ)) : ‖f t‖ ≤ t⁻¹ := by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have htiden : t * t ^ (-2 : ℝ) = t⁻¹ := by
      calc
        _ = t ^ (1 : ℝ) * t ^ (-2 : ℝ) := by rw [Real.rpow_one]
        _ = t⁻¹ := by rw [← Real.rpow_add ht0]; norm_num [Real.rpow_neg_one]
    exact (hfn t ht.1).trans ((mul_le_mul_of_nonneg_right (hA t ht0.le) (by positivity)).trans_eq htiden)
  have htail (t : ℝ) (ht : t ∈ Ioi (q : ℝ)) : ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (hfn t (hq1.trans_lt ht)).trans (mul_le_mul_of_nonneg_right (norm_A_le hχ _) (by
      have ht0 : 0 ≤ t := hq0.le.trans ht.le
      positivity))
  have hshortI : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 (q : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hq1).mp
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hq1] at ht
    exact (continuousAt_inv₀ (ne_of_gt (zero_lt_one.trans_le ht.1))).continuousWithinAt
  have htailI : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-2 : ℝ)) (Ioi (q : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hq0).const_mul _
  have hmS : ∀ᵐ t ∂volume.restrict (Ioc 1 (q : ℝ)), ‖f t‖ ≤ t⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono hshort
  have hmT : ∀ᵐ t ∂volume.restrict (Ioi (q : ℝ)), ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono htail
  have hs1 : IntegrableOn f (Ioc 1 (q : ℝ)) := hshortI.mono' hfmeas.aestronglyMeasurable hmS
  have ht1 : IntegrableOn f (Ioi (q : ℝ)) := htailI.mono' hfmeas.aestronglyMeasurable hmT
  have hfirst : ‖∫ t in Ioc 1 (q : ℝ), f t‖ ≤ Real.log q := by
    have h := norm_integral_le_of_norm_le hshortI hmS
    have he : (∫ t in Ioc 1 (q : ℝ), t⁻¹) = Real.log q := by
      rw [← intervalIntegral.integral_of_le hq1, integral_inv_of_pos zero_lt_one hq0, div_one]
    rwa [he] at h
  have hsecond : ‖∫ t in Ioi (q : ℝ), f t‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le htailI hmT
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hq0] at h
    norm_num [Real.rpow_neg_one, hq0.ne'] at h
    exact h
  rw [LFunction_eq_integral hχ (by simpa using hu0), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0.le]
  change u * ‖∫ t in Ioi (1 : ℝ), f t‖ ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi hq1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hs1 ht1]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) hu0.le


private theorem quadratic_LFunction_real_left_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ ≠ 1 → χ * χ = 1 → ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖χ.LFunction (u : ℂ)‖ ≤ C * m := by
  obtain ⟨B₀, hB₀, h₀⟩ := gammaReal_ratio_bounded_on_real 0
  obtain ⟨B₁, hB₁, h₁⟩ := gammaReal_ratio_bounded_on_real 1
  let B := max B₀ B₁
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  refine ⟨2 * (25 / 4 * B), by positivity, ?_⟩
  intro m _ χ hχ hχ2 u hu₀ hu₁
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have hψ : ψ ≠ 1 := by
    intro hh
    apply hχ
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, show χ.primitiveCharacter = 1 from hh, map_one]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hqne : q ≠ 1 := hψ ∘ DirichletCharacter.level_one' ψ
  have he : (q : ℝ) * (m / q : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hq
  have h2 := quadratic_primitiveCharacter_sq χ hχ2
  have him : (1 - (u : ℂ)).re = 1 - u := by simp
  have hlog : Real.log q + 1 ≤ 5 * (q : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq0 (1 / 4 : ℝ))
    rw [Real.log_rpow hq0] at hlog'
    have hpow : 1 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    linarith
  have hdual : ‖ψ.LFunction (1 - (u : ℂ))‖ ≤ (25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring]
    refine (norm_LFunction_real_ge_one hψ (1 - u) (by linarith)).trans ?_
    have hlog0 : 0 ≤ Real.log q + 1 := by linarith [Real.log_nonneg hq1]
    calc
      _ ≤ (5 / 4) * (5 * (q : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul (by linarith) hlog hlog0 (by norm_num)
      _ = _ := by ring
  have hpow : ‖(q : ℂ) ^ (1 - (u : ℂ) - 1 / 2)‖ ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (ψ.Even ∧ a = 0) ∨ (ψ.Odd ∧ a = 1) := by
    rcases ψ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  have hG : ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
    rcases hp' with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (h₀ u hu₀ hu₁).trans (le_max_left _ _)
    · exact (h₁ u hu₀ hu₁).trans (le_max_right _ _)
  have hP : ‖ψ.LFunction (u : ℂ)‖ ≤ (25 / 4 * B) * q := by
    rw [quadratic_LFunction_fe χ.primitiveCharacter_isPrimitive h2 (u : ℂ)
      (by rw [him]; linarith) (.inr hqne) a hp', norm_mul, norm_mul, norm_mul,
      norm_primitive_rootNumber χ.primitiveCharacter_isPrimitive, mul_one]
    calc
      _ ≤ (q : ℝ) ^ (3 / 4 : ℝ) * ((25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ)) * B := by
        gcongr
      _ = (25 / 4 * B) * q := by
        calc
          _ = (25 / 4 * B) * ((q : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hq0]; norm_num
  have hE := changeLevel_euler_bound hq ψ (u : ℂ) (by simpa using (show -1 / 2 ≤ u by linarith))
  have hu1 : (u : ℂ) ≠ 1 := by exact_mod_cast (show u ≠ 1 by linarith)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hu1), norm_mul]
  calc
    _ ≤ (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) :=
      mul_le_mul hP hE (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) =
        2 * (25 / 4 * B) * ((q : ℝ) * ↑(m / q)) by ring, he]

private theorem norm_gamma_shifted_negative (β t : ℝ) (hlo : 3 / 4 ≤ β) (hhi : β < 1) :
    ‖Gamma ((-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ))‖ ≤
      8 * Real.sqrt (2 * π) * (1 + |t|) * Real.exp (-(π * |t| / 2)) := by
  let z : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ)
  have hre : z.re = -1 / 2 - β := by norm_num [z]
  have him : z.im = t := by norm_num [z]
  have h1re : 0 < -(z.re) := by rw [hre]; linarith
  have h2re : 0 < -((z + 1).re) := by simp only [add_re, hre, one_re]; linarith
  have h1 : (5 / 4 : ℝ) ≤ ‖z‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h1re), hre]; linarith) (abs_re_le_norm z)
  have h2 : (1 / 4 : ℝ) ≤ ‖z + 1‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h2re), add_re, hre, one_re]; linarith) (abs_re_le_norm (z + 1))
  have h1n : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2n : z + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  let w := z + 1 + 1
  have hwre : w.re = 3 / 2 - β := by simp only [w, add_re, hre, one_re]; ring
  have hwim : w.im = t := by simp [w, him]
  have hb : ‖Gamma w‖ ≤ Real.sqrt (2 * π) * ‖w + 1‖ * Real.exp (-(π * |t| / 2)) := by
    have h := LeanLab.Linnik1951.gamma_absolute_decay442 w
      (by rw [hwre]; linarith) (by rw [hwre]; linarith)
    simpa only [hwim] using h
  have hwb : ‖w + 1‖ ≤ 2 * (1 + |t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im (w + 1)).trans ?_
    simp only [add_re, hwre, one_re, add_im, hwim, one_im, add_zero,
      abs_of_pos (by linarith : 0 < 3 / 2 - β + 1)]
    linarith [abs_nonneg t]
  have hΓeq : ‖Gamma w‖ = ‖z + 1‖ * ‖z‖ * ‖Gamma z‖ := by
    dsimp [w]
    rw [Gamma_add_one (z + 1) h2n, Gamma_add_one z h1n, norm_mul, norm_mul]
    ring
  have hmul : (1 / 4 : ℝ) ≤ ‖z + 1‖ * ‖z‖ := by
    have ht := mul_le_mul h2 h1 (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg (z + 1))
    linarith
  have hΓ : (1 / 4 : ℝ) * ‖Gamma z‖ ≤ Real.sqrt (2 * π) * (2 * (1 + |t|)) *
      Real.exp (-(π * |t| / 2)) :=
    (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans
      (hΓeq ▸ hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwb (Real.sqrt_nonneg _)) (Real.exp_pos _).le))
  change ‖Gamma z‖ ≤ _
  linarith


/-- Display (8.1), the `O((kU)^(-1/2))` error: the residue at `β₁ - 1` and the
integral on `σ = -1/2`. -/
private theorem shiftedBoundAux1129 : ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ) := by
  have hgI := LeanLab.Linnik1951.exp_decay_cubic_integrable473 (Real.pi / 2) (by positivity)
  obtain ⟨CL, hCL, hL⟩ := quadratic_LFunction_real_left_bound
  obtain ⟨CZ, hCZ, hZ⟩ := zeta_real_bounded
  let g := fun t : ℝ => Real.exp (-((Real.pi / 2) * |t|)) * (1 + |t|) ^ 3
  let G := 8 * Real.sqrt (2 * Real.pi)
  let A := 2 * G * Z ^ 2
  let J := ∫ t : ℝ, g t
  have hGpos : 0 < G := by dsimp [G]; positivity
  have hApos : 0 < A := by dsimp [A]; positivity [Z_pos]
  have hJ0 : 0 ≤ J := integral_nonneg (fun t => by dsimp [g]; positivity)
  refine ⟨CZ * CL + A * J, 1, by positivity, ?_⟩
  intro m _ χ β hm hχ hχ2 hβ0 hβ1 X hX
  have hX1 : 1 ≤ X := hm.trans hX
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  let Y := X ^ (-3 / 2 : ℝ)
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : Y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  let s := fun t : ℝ => (-1 / 2 : ℂ) + (t : ℂ) * I
  have hs (t : ℝ) : (s t).re = -1 / 2 := by norm_num [s]
  have hsIm (t : ℝ) : (s t).im = t := by norm_num [s]
  have hy (t : ℝ) : ‖(Y : ℂ) ^ ((β : ℂ) - s t)‖ ≤ X ^ (-15 / 8 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0, sub_re, ofReal_re, hs]
    calc
      _ ≤ Y ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY0 hY1 (by linarith)
      _ = _ := by dsimp [Y]; rw [← Real.rpow_mul hX0.le]; norm_num
  have hgn (t : ℝ) : ‖Gamma (s t - (β : ℂ))‖ ≤
      G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2)) :=
    norm_gamma_shifted_negative β t hβ0 hβ1
  have hintegrand (t : ℝ) : ‖knapMellin1129 χ β Y (s t)‖ ≤
      (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t := by
    have hζ := zeta_left_bound (s t) (hs t)
    have hχL := quadratic_LFunction_left_bound χ hχ2 (s t) (hs t)
    rw [hsIm] at hζ hχL
    rw [knapMellin1129, norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ X ^ (-15 / 8 : ℝ) * (G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2))) *
          (Z * (1 + |t|)) * (2 * (m : ℝ) * Z * (1 + |t|)) := by
        have hZpos := Z_pos
        gcongr <;> first | exact hy t | exact hgn t
      _ = _ := by
        dsimp [A, g]
        rw [show -(Real.pi * |t| / 2) = -((Real.pi / 2) * |t|) by ring]
        ring
  have hInt : ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := by
    have hi : Integrable (fun t : ℝ => (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t) :=
      hgI.const_mul _
    have h := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hintegrand)
    rwa [integral_const_mul] at h
  have hscale : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_gt_three]
  have hPow : (m : ℝ) * X ^ (-15 / 8 : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ X * X ^ (-15 / 8 : ℝ) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ (-7 / 8 : ℝ) := by
        calc
          _ = X ^ (1 : ℝ) * X ^ (-15 / 8 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hInt' : ‖1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      (A * J) * X ^ (-1 / 2 : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hscale
      _ ≤ A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := hInt
      _ = (A * J) * ((m : ℝ) * X ^ (-15 / 8 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  have hβx : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hR : ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)‖ ≤
      (CZ * CL) * X ^ (-1 / 2 : ℝ) := by
    rw [hβx, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
    have hZr := hZ (β - 1) (by linarith) (by linarith)
    have hLr := hL m χ hχ hχ2 (β - 1) (by linarith) (by linarith)
    have hYm : Y * (m : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hX hY0.le).trans_eq ?_
      dsimp [Y]
      calc
        _ = X ^ (-3 / 2 : ℝ) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hX0]; norm_num
    calc
      _ ≤ Y * CZ * (CL * (m : ℝ)) := by gcongr
      _ = (CZ * CL) * (Y * (m : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYm (by positivity)
  change ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1) +
      1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hR hInt').trans_eq (by ring))

end Port752ShiftedBound1129

/-- LEAF: Knapowski 1962 page 177, display (8.1), its error term
`O((kU)^(-1/2))`. Class HARD. With `Y = X^(-3/2)` and `X ≥ m`, the residue at
`s = β₁ - 1` and the integral on `σ = -1/2` are `O(X^(-1/2))`: it needs the
convexity bounds for `ζ` and `L(s, χ₁)` at `σ = -1/2` and on `[-1/4, 0]` from
the functional equation, and the exponential decay of `Γ`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_shifted_bound_1129 : ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ) := shiftedBoundAux1129

/-- Knapowski 1962 page 177, display (8.2), PROVED; it was split off as an EASY
LEAF and is proved here. The series of (8.1) converges, and by
`a_n ≤ d(n) ≤ n` its tail `n > X^2` is at most `∑_{n > X^2} n e^(-Yn) ≤ c₃₉ / X`
with `Y = X^(-3/2)`; here `c₃₉ = 14! π² / 6`, from `e^t ≥ t^14 / 14!`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_d72_tail82_1129 : ∃ c₃₉ K : ℝ, 0 < c₃₉ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      χ₁ * χ₁ = 1 → 0 ≤ β₁ → ∀ X : ℝ, K ≤ X →
        Summable (fun n : ℕ =>
          knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n))) ∧
        ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then
            knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) else 0) ≤
          c₃₉ / X := by
  refine ⟨(Nat.factorial 14 : ℝ) * (π ^ 2 / 6), 1, by positivity, ?_⟩
  intro m hm0 χ₁ β₁ hq hβ0 X hX
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hY14 : (X ^ (-3 / 2 : ℝ)) ^ 14 * X ^ 21 = 1 := by
    rw [← Real.rpow_natCast (X ^ (-3 / 2 : ℝ)) 14, ← Real.rpow_mul hX0.le,
      ← Real.rpow_natCast X 21, ← Real.rpow_add hX0]
    norm_num
  set Y : ℝ := X ^ (-3 / 2 : ℝ) with hY
  have ha_le : ∀ n : ℕ, knapA1129 χ₁ n ≤ n := by
    intro n
    unfold knapA1129
    calc ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re ≤ ∑ d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => by
            rcases knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;>
              simp [h]
      _ = n.divisors.card := by simp
      _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hterm : ∀ n : ℕ, 0 ≤ knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) ∧
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) ≤
        (n : ℝ) ^ 1 * Real.exp (-Y * n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [knapA_zero1129]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp1 : (n : ℝ) ^ (-β₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hp0 : 0 ≤ (n : ℝ) ^ (-β₁) := (Real.rpow_pos_of_pos (by linarith) _).le
    have ha0 := knapA_nonneg1129 χ₁ hq n
    have he0 := Real.exp_pos (-(Y * n))
    refine ⟨by positivity, ?_⟩
    have : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ n :=
      (mul_le_of_le_one_right ha0 hp1).trans (ha_le n)
    rw [pow_one, show -Y * n = -(Y * n) by ring]
    exact mul_le_mul_of_nonneg_right this he0.le
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-Y * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 hY0
  have hfs := Summable.of_nonneg_of_le (fun n => (hterm n).1) (fun n => (hterm n).2) hsumm
  refine ⟨hfs, ?_⟩
  have hbound : ∀ n : ℕ, (if X ^ 2 < (n : ℝ) then
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) else 0) ≤
        (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) := by
    intro n
    split_ifs with hn
    · have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
      have h1 := (hterm n).2
      rw [pow_one, show -Y * n = -(Y * n) by ring] at h1
      refine h1.trans ?_
      have hE : 0 < Real.exp (Y * n) := Real.exp_pos _
      have hexp := Real.pow_div_factorial_le_exp (Y * n) (by positivity) 14
      have hn11 : X ^ 22 ≤ (n : ℝ) ^ 11 := by
        have := pow_le_pow_left₀ (by positivity) hn.le 11
        calc X ^ 22 = (X ^ 2) ^ 11 := by ring
          _ ≤ _ := this
      have key : X * (n : ℝ) ^ 3 ≤ (Nat.factorial 14 : ℝ) * Real.exp (Y * n) := by
        have h1 : (Y * n) ^ 14 ≤ (Nat.factorial 14 : ℝ) * Real.exp (Y * n) := by
          rw [div_le_iff₀ (by positivity)] at hexp; linarith
        have h3 : X ≤ Y ^ 14 * (n : ℝ) ^ 11 := by
          calc X = Y ^ 14 * X ^ 21 * X := by rw [hY14]; ring
            _ = Y ^ 14 * X ^ 22 := by ring
            _ ≤ Y ^ 14 * (n : ℝ) ^ 11 := mul_le_mul_of_nonneg_left hn11 (by positivity)
        have h2 : X * (n : ℝ) ^ 3 ≤ (Y * n) ^ 14 := by
          have e : (Y * n) ^ 14 = Y ^ 14 * (n : ℝ) ^ 11 * (n : ℝ) ^ 3 := by ring
          rw [e]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
        linarith
      rw [Real.exp_neg]
      have e1 : (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) =
          (Nat.factorial 14 : ℝ) / (X * (n : ℝ) ^ 2) := by field_simp
      have e2 : (n : ℝ) * (Real.exp (Y * n))⁻¹ * (X * (n : ℝ) ^ 2) =
          X * (n : ℝ) ^ 3 / Real.exp (Y * n) := by field_simp
      rw [e1, le_div_iff₀ (by positivity), e2, div_le_iff₀ hE]
      exact key
    · positivity
  have hzs : HasSum (fun n : ℕ => (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2))
      ((Nat.factorial 14 : ℝ) / X * (π ^ 2 / 6)) := hasSum_zeta_two.mul_left _
  have hgs : Summable (fun n : ℕ => if X ^ 2 < (n : ℝ) then
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exacts [(hterm n).1, le_rfl])
      hbound hzs.summable
  calc _ ≤ ∑' n : ℕ, (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hbound hgs hzs.summable
    _ = (Nat.factorial 14 : ℝ) / X * (π ^ 2 / 6) := hzs.tsum_eq
    _ = _ := by ring

/-! ## Display (8.1) from the three analytic LEAFs -/

/-- Knapowski 1962 page 177, display (8.1) in real form, with the residue at
`s = 1` written as `Y^(β₁ - 1) Γ(1 - β₁) Re L(1, χ₁)`.
AI wrote the Lean code. Binary Goldbach is open. -/
def Display81_1129 : Prop := ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → ∀ X : ℝ, (m : ℝ) ≤ X →
        |∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) -
          (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) * (χ₁.LFunction 1).re| ≤
          C * X ^ (-1 / 2 : ℝ)

/-- Display (8.1) from the Mellin identity, the contour shift and the bound of
the shifted terms. CONDITIONAL ON the three LEAFs.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display81_of_leaves1129
    (hM : type_of% @leaf_d72_mellin_1129)
    (hS : type_of% @leaf_d72_contour_shift_1129)
    (hB : type_of% @leaf_d72_shifted_bound_1129) : Display81_1129 := by
  obtain ⟨C, K, hC, hB⟩ := hB
  refine ⟨C, max K 1, hC, ?_⟩
  intro m hm0 χ₁ β₁ hK hχ hq hβ hβ1 hz X hX
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one ((le_max_right K 1).trans (hK.trans hX))
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have h3 := hM m hm0 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) hq hβ1 hY0
  have h4 := hS m hm0 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) hχ hq hβ hβ1 hz hY0
  have h5 := hB m hm0 χ₁ β₁ ((le_max_left _ _).trans hK) hχ hq hβ hβ1 X hX
  set Sg : ℝ := ∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) *
    Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) with hSg
  set r : ℝ := (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) with hr
  have hR : ((r : ℝ) : ℂ) * χ₁.LFunction 1 =
      ((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) *
        χ₁.LFunction 1 := by
    rw [hr, Complex.ofReal_mul, Complex.ofReal_cpow hY0.le, ← Complex.Gamma_ofReal]
    push_cast; ring
  have hdiff : ((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1 =
      -((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
          χ₁.LFunction ((β₁ : ℂ) - 1)
        + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
            knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I) := by
    rw [h3, h4, hR]; ring
  have hre : (((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1).re =
      Sg - r * (χ₁.LFunction 1).re := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hgoal : Sg - (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) *
      (χ₁.LFunction 1).re = Sg - r * (χ₁.LFunction 1).re := by rw [hr]
  rw [hgoal, ← hre]
  calc _ ≤ ‖((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [hdiff]
    _ ≤ _ := h5

/-! ## The final comparison of page 177 -/

set_option maxHeartbeats 1600000 in
/-- Knapowski 1962 page 176 from (7.2) on and page 177: (7.2) gives (2.1),
from the counting argument, the Prachar formula, display (8.1), display (8.2)
and (1.4)', the lab theorem `page_real_zero_lower1129`. The steps are those of
the print: the head of the series is at most `(kU)^(2δ₁) S`, so
`S ≫ L(1, χ₁) / δ₁ - O((kU)^(-1/2))`; with the counting argument and the
Prachar formula this gives `S e^(-c₃₆λ) ≪ S δ₁ log kU + log kU / kU`, and
dividing by `S ≥ 1` and using (1.4)' gives (2.1) with `c₇ = c₃₆`.
CONDITIONAL ON the four LEAFs named in the hypotheses and on `Display81_1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display72_to_21_of_display81_1129
    (hC : type_of% @leaf_d72_count_1129)
    (hP : leaf_d72_prachar362_1129_statement)
    (h81 : Display81_1129)
    (hT : type_of% @leaf_d72_tail82_1129) :
    leaf_knapowski_display72_to_21_1129_statement := by
  intro c₈ a b c₃₆ hc₈ ha hab hc₃₆
  obtain ⟨K₁, hK₁⟩ := hC a b ha hab
  obtain ⟨C₂, c₃₇, hC₂, hPr⟩ := hP
  obtain ⟨C₃, K₃, hC₃, h81⟩ := h81
  obtain ⟨c₃₉, K₆, hc₃₉, hTl⟩ := hT
  obtain ⟨c₅, hc₅, hpage⟩ := page_real_zero_lower1129
  have ha0 : 0 < a := by linarith
  have hA0 : 0 ≤ 2 * ((b + 2) / a) := by
    have : 0 < b + 2 := by linarith
    positivity
  have hD0 : 0 ≤ c₃₉ + C₃ := by linarith
  have hcoef0 : 0 ≤ 4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅ := by
    have : 0 < b + 2 := by linarith
    have : 0 < Real.exp 2 := Real.exp_pos 2
    positivity
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 * ((b + 2) / a) *
      (4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; nlinarith [mul_nonneg hA0 hcoef0]
  refine ⟨min (1 / 4) (1 / M), c₃₆, max (max K₁ K₃) (max K₆ 3),
    lt_min (by norm_num) (by positivity), hc₃₆, ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hKX : max (max K₁ K₃) (max K₆ 3) ≤ X := hK.trans hX
  have hm3 : (3 : ℝ) ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  have hX3 : (3 : ℝ) ≤ X := hm3.trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  have hlam0 : 0 < lam := lt_of_lt_of_le hc₈ hlam
  have hδ : 0 < 1 - β₁ := by linarith
  have hc₆0 : 0 < min (1 / 4 : ℝ) (1 / M) := lt_min (by norm_num) (by positivity)
  have he0 : 0 < Real.exp (-(c₃₆ * lam)) := Real.exp_pos _
  have he1 : Real.exp (-(c₃₆ * lam)) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -(c₃₆ * lam) < 0 by
      have := mul_pos hc₃₆ hlam0; linarith)
    rwa [Real.exp_zero] at h
  have hc₆e : min (1 / 4) (1 / M) * Real.exp (-(c₃₆ * lam)) < 1 / 4 := by
    have h1 := min_le_left (1 / 4 : ℝ) (1 / M)
    nlinarith
  -- the case `β₁ < 3/4`, not in the print: there `δ₁ log X > 1/4`
  by_cases hβ : β₁ < 3 / 4
  · have : 1 / 4 < (1 - β₁) * Real.log X := by nlinarith
    linarith
  push Not at hβ
  -- the case `δ₁ log X ≥ 1`: (2.1) at once
  by_cases hsmall : 1 ≤ (1 - β₁) * Real.log X
  · linarith
  push Not at hsmall
  -- main case, as printed
  suffices key : Real.exp (-(c₃₆ * lam)) < M * ((1 - β₁) * Real.log X) by
    calc min (1 / 4) (1 / M) * Real.exp (-(c₃₆ * lam))
        ≤ 1 / M * Real.exp (-(c₃₆ * lam)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) he0.le
      _ < 1 / M * (M * ((1 - β₁) * Real.log X)) :=
          mul_lt_mul_of_pos_left key (by positivity)
      _ = (1 - β₁) * Real.log X := by field_simp
  have hK₁X : K₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hKX
  have hK₃m : K₃ ≤ (m : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK₆X : K₆ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hKX
  set L : ℝ := Real.log X with hL
  have hL0 : 0 ≤ L := by linarith
  set ℓ : ℝ := (χ₁.LFunction 1).re with hℓ
  -- the sum `S` and `S ≥ a_1 = 1`
  set S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ₁ n / n with hSdef
  have hS1 : 1 ≤ S := by
    have h1mem : 1 ∈ Finset.Icc 1 ⌊X ^ 2⌋₊ := by
      rw [Finset.mem_Icc]; refine ⟨le_rfl, Nat.le_floor ?_⟩; push_cast; nlinarith
    have := Finset.single_le_sum (f := fun n : ℕ => knapA1129 χ₁ n / n)
      (fun n _ => div_nonneg (knapA_nonneg1129 χ₁ hq n) (Nat.cast_nonneg n)) h1mem
    simpa [knapA_one1129] using this
  have hS0 : 0 < S := by linarith
  -- the counting argument
  set T : ℝ := ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n with hTdef
  have hcount : S * posPrimePowSum1129 χ₁ a b X ≤ 2 * ((b + 2) / a) * T :=
    hK₁ m hm0 χ₁ hq X hK₁X
  have hSe : S * Real.exp (-(c₃₆ * lam)) < 2 * ((b + 2) / a) * T :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hs hS0) hcount
  -- the Prachar formula at `x₁ = X^(b+2)` and `x₀ = ⌈X^a⌉ - 1`
  have hX5 : (243 : ℝ) ≤ X ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hX3 5
    norm_num at this; linarith
  have hX5e : Real.exp 2 ≤ X ^ 5 := by
    have h9 : Real.exp 2 ≤ 9 := by
      have h := Real.exp_one_lt_d9
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e2]; nlinarith [Real.exp_pos 1]
    linarith
  have hErr : ∀ x : ℝ, X ^ 5 ≤ x →
      C₂ * m * Real.log x / Real.sqrt x ≤ 5 * C₂ * L / X := by
    intro x hx
    have h1 : Real.log x / Real.sqrt x ≤ Real.log (X ^ 5) / Real.sqrt (X ^ 5) :=
      Real.log_div_sqrt_antitoneOn (Set.mem_Ici.mpr hX5e) (Set.mem_Ici.mpr (hX5e.trans hx)) hx
    have hsq : X ^ 2 ≤ Real.sqrt (X ^ 5) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : X ^ 4 ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by norm_num)
      have e : (X ^ 2) ^ 2 = X ^ 4 := by ring
      linarith
    have h2 : Real.log (X ^ 5) / Real.sqrt (X ^ 5) ≤ 5 * L / X ^ 2 := by
      rw [Real.log_pow]; push_cast
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) hsq
    have hlx : 0 ≤ Real.log x / Real.sqrt x :=
      div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
    have hmX : (m : ℝ) ≤ X := hX
    calc C₂ * m * Real.log x / Real.sqrt x = (C₂ * m) * (Real.log x / Real.sqrt x) := by ring
      _ ≤ (C₂ * X) * (5 * L / X ^ 2) :=
          mul_le_mul (by gcongr) (h1.trans h2) hlx (by positivity)
      _ = 5 * C₂ * L / X := by field_simp
  have hc1 : 0 < ⌈X ^ a⌉₊ := Nat.lt_ceil.mpr (by norm_num; positivity)
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, ⌈X ^ a⌉₊ = c' + 1 := ⟨⌈X ^ a⌉₊ - 1, by omega⟩
  have hc'up : (c' : ℝ) < X ^ a := by
    have := Nat.ceil_lt_add_one (show 0 ≤ X ^ a by positivity)
    rw [hc'] at this; push_cast at this; linarith
  have hX6 : X ^ (6 : ℝ) = X ^ (6 : ℕ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hXa6 : X ^ (6 : ℕ) ≤ X ^ a := by
    rw [← hX6]; exact Real.rpow_le_rpow_of_exponent_le hX1 ha
  have hX65 : X ^ 5 + 1 ≤ X ^ 6 := by
    have : X ^ 6 = X * X ^ 5 := by ring
    nlinarith
  have hc'lo : X ^ 5 ≤ (c' : ℝ) := by
    have := Nat.le_ceil (X ^ a); rw [hc'] at this; push_cast at this; linarith
  have hab2 : X ^ a ≤ X ^ (b + 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hx₁ : X ^ 5 ≤ X ^ (b + 2) := by linarith
  have hlog₁ : Real.log (X ^ (b + 2)) = (b + 2) * L := Real.log_rpow hX0 _
  have hreF : ∀ x : ℝ, (χ₁.LFunction 1 * ((Real.log x + c₃₇ : ℝ) : ℂ) +
      deriv χ₁.LFunction 1).re = ℓ * (Real.log x + c₃₇) + (deriv χ₁.LFunction 1).re := by
    intro x; rw [Complex.add_re, Complex.re_mul_ofReal]
  have hF₁ := hPr m hm0 χ₁ hχ₁ hq (X ^ (b + 2)) (by linarith)
  have hF₀ := hPr m hm0 χ₁ hχ₁ hq (c' : ℝ) (by linarith)
  rw [Nat.floor_natCast] at hF₀
  rw [hreF] at hF₁ hF₀
  have hE₁ := hErr _ hx₁
  have hE₀ := hErr _ hc'lo
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n =
      ∑ n ∈ Finset.Icc 1 c', knapA1129 χ₁ n / n + T := by
    have hN : c' ≤ ⌊X ^ (b + 2)⌋₊ := Nat.le_floor (by linarith)
    have e1 : ∀ N : ℕ, Finset.Icc 1 N = Finset.Ioc 0 N := fun N =>
      Finset.Icc_add_one_left_eq_Ioc 0 N
    rw [hTdef, hc', e1, e1, Finset.Icc_add_one_left_eq_Ioc]
    exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hN).symm
  have hΔ0 : Real.log c' ≤ Real.log (X ^ (b + 2)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlc0 : 0 ≤ Real.log c' := Real.log_nonneg (by linarith)
  have hT_le : T ≤ max ℓ 0 * ((b + 2) * L) + 10 * C₂ * L / X := by
    have h1 := (abs_le.mp hF₁).2
    have h0 := (abs_le.mp hF₀).1
    have hΔ : ℓ * (Real.log (X ^ (b + 2)) - Real.log c') ≤ max ℓ 0 * ((b + 2) * L) := by
      calc ℓ * (Real.log (X ^ (b + 2)) - Real.log c')
          ≤ max ℓ 0 * (Real.log (X ^ (b + 2)) - Real.log c') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ max ℓ 0 * ((b + 2) * L) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    have hT' : T = ∑ n ∈ Finset.Icc 1 ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n -
        ∑ n ∈ Finset.Icc 1 c', knapA1129 χ₁ n / n := by rw [hsplit]; ring
    rw [hT']
    generalize (∑ n ∈ Finset.Icc 1 ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / (n : ℝ)) = F₁ at h1 ⊢
    generalize (∑ n ∈ Finset.Icc 1 c', knapA1129 χ₁ n / (n : ℝ)) = F₀ at h0 ⊢
    generalize C₂ * (m : ℝ) * Real.log (X ^ (b + 2)) / Real.sqrt (X ^ (b + 2)) = e₁ at h1 hE₁
    generalize C₂ * (m : ℝ) * Real.log (c' : ℝ) / Real.sqrt (c' : ℝ) = e₀ at h0 hE₀
    generalize Real.log (X ^ (b + 2)) = l₁ at h1 hΔ
    generalize Real.log (c' : ℝ) = l₀ at h0 hΔ
    generalize (deriv χ₁.LFunction 1).re = R at h1 h0
    generalize max ℓ 0 * ((b + 2) * L) = W at hΔ ⊢
    have e10 : 10 * C₂ * L / X = 5 * C₂ * L / X + 5 * C₂ * L / X := by ring
    rw [e10]
    generalize 5 * C₂ * L / X = V at hE₁ hE₀ ⊢
    have hm1 : ℓ * (l₁ + c₃₇) + R - (ℓ * (l₀ + c₃₇) + R) = ℓ * (l₁ - l₀) := by ring
    linarith
  -- display (8.1) and display (8.2)
  have h81i := h81 m hm0 χ₁ β₁ hK₃m hχ₁ hq hβ hβ1 hz X hX
  obtain ⟨hsum, htail⟩ := hTl m hm0 χ₁ β₁ hq (by linarith) X hK₆X
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hY1 : X ^ (-3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  set f : ℕ → ℝ := fun n =>
    knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) with hf
  set g : ℕ → ℝ := fun n => if X ^ 2 < (n : ℝ) then f n else 0 with hg
  set h : ℕ → ℝ := fun n => if X ^ 2 < (n : ℝ) then 0 else f n with hh
  have htail' : ∑' n, g n ≤ c₃₉ / X := htail
  have hhs : HasSum h (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, f n) := by
    have hfh : ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, f n = ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, h n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hnX : (n : ℝ) ≤ X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hn.2
      simp [hh, not_lt.mpr hnX]
    rw [hfh]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with hn | hn
    · have : n = 0 := by omega
      subst this; simp [hh, hf, knapA_zero1129]
    · have : X ^ 2 < (n : ℝ) := (Nat.floor_lt (by positivity)).mp (by omega)
      simp [hh, this]
  have hgs : Summable g := (hsum.sub hhs.summable).congr (fun n => by
    simp only [hg, hh]; split_ifs <;> ring)
  have hsplit2 : ∑' n, f n = ∑' n, g n + ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, f n := by
    have := hgs.hasSum.add hhs
    have hfe : (fun n => g n + h n) = f := by
      funext n; simp only [hg, hh]; split_ifs <;> ring
    rw [hfe] at this
    exact this.tsum_eq
  have hhead : ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, f n ≤ S * Real.exp 2 := by
    rw [hSdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hn0 : (0 : ℝ) < n := by linarith
    have hnX : (n : ℝ) ≤ X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hn.2
    have ha0 := knapA_nonneg1129 χ₁ hq n
    have hexp1 : Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hpow : (n : ℝ) ^ (-β₁) = (n : ℝ) ^ (1 - β₁) * (n : ℝ)⁻¹ := by
      have e : -β₁ = (1 - β₁) + (-1) := by ring
      rw [e, Real.rpow_add hn0, Real.rpow_neg_one]
    have hpowδ : (n : ℝ) ^ (1 - β₁) ≤ Real.exp 2 := by
      calc (n : ℝ) ^ (1 - β₁) ≤ (X ^ 2) ^ (1 - β₁) := Real.rpow_le_rpow hn0.le hnX hδ.le
        _ = Real.exp (2 * ((1 - β₁) * L)) := by
            rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]; congr 1; push_cast; ring
        _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by nlinarith)
    have hp0 : 0 ≤ (n : ℝ) ^ (-β₁) := (Real.rpow_pos_of_pos hn0 _).le
    have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
    calc f n = knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) := rfl
      _ ≤ knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) := mul_le_of_le_one_right (mul_nonneg ha0 hp0) hexp1
      _ = knapA1129 χ₁ n * (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - β₁) := by rw [hpow]; ring
      _ ≤ knapA1129 χ₁ n * (n : ℝ)⁻¹ * Real.exp 2 :=
          mul_le_mul_of_nonneg_left hpowδ (mul_nonneg ha0 hinv)
      _ = knapA1129 χ₁ n / n * Real.exp 2 := by ring
  have hXh1 : X ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  have hXh0 : 0 ≤ X ^ (-1 / 2 : ℝ) := (Real.rpow_pos_of_pos hX0 _).le
  have hXinv : 1 / X ≤ X ^ (-1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hX1 (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hc39 : c₃₉ / X ≤ c₃₉ * X ^ (-1 / 2 : ℝ) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hXinv hc₃₉.le
  have hW : (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) * ℓ ≤
      S * Real.exp 2 + (c₃₉ + C₃) * X ^ (-1 / 2 : ℝ) := by
    have := (abs_le.mp h81i).1
    have hsf : ∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) *
        Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) = ∑' n, f n := rfl
    rw [hsf] at this
    linarith [hsplit2, htail', hhead, hc39]
  have hW2 : S * Real.exp 2 + (c₃₉ + C₃) * X ^ (-1 / 2 : ℝ) ≤
      (Real.exp 2 + (c₃₉ + C₃)) * S := by
    have h1 : (c₃₉ + C₃) * X ^ (-1 / 2 : ℝ) ≤ (c₃₉ + C₃) * 1 :=
      mul_le_mul_of_nonneg_left hXh1 hD0
    have h2 : (c₃₉ + C₃) * 1 ≤ (c₃₉ + C₃) * S := mul_le_mul_of_nonneg_left hS1 hD0
    nlinarith
  have hℓp : max ℓ 0 ≤ 4 / 3 * (1 - β₁) * ((Real.exp 2 + (c₃₉ + C₃)) * S) := by
    have hWpos : 0 ≤ (Real.exp 2 + (c₃₉ + C₃)) * S :=
      mul_nonneg (by linarith [Real.exp_pos 2]) hS0.le
    rcases le_or_gt ℓ 0 with hl | hl
    · rw [max_eq_right hl]; positivity
    · rw [max_eq_left hl.le]
      have hG := gamma_lower1129 hδ (by linarith)
      have hYb : 1 ≤ (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hY0 hY1 (by linarith)
      have h1 : 3 / (4 * (1 - β₁)) * ℓ ≤ (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) *
          Real.Gamma (1 - β₁) * ℓ := by
        apply mul_le_mul_of_nonneg_right _ hl.le
        calc 3 / (4 * (1 - β₁)) = 1 * (3 / (4 * (1 - β₁))) := by ring
          _ ≤ (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) :=
              mul_le_mul hYb hG (by positivity) (by linarith)
      have h2 : 3 / (4 * (1 - β₁)) * ℓ ≤ (Real.exp 2 + (c₃₉ + C₃)) * S :=
        (h1.trans hW).trans hW2
      calc ℓ = 4 / 3 * (1 - β₁) * (3 / (4 * (1 - β₁)) * ℓ) := by field_simp
        _ ≤ 4 / 3 * (1 - β₁) * ((Real.exp 2 + (c₃₉ + C₃)) * S) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
  -- (1.4)': `1 / X ≤ δ₁ / c₅`
  have hδX : 1 / X ≤ (1 - β₁) / c₅ := by
    have h1 : c₅ / (m : ℝ) ≤ 1 - β₁ := hpage m hm0 χ₁ β₁ hχ₁ hβ1 hz
    have hm0' : (0 : ℝ) < m := by linarith
    have h2 : c₅ / X ≤ c₅ / m := div_le_div_of_nonneg_left hc₅.le hm0' hX
    have h3 := h2.trans h1
    rw [div_le_iff₀ hX0] at h3
    rw [div_le_div_iff₀ hX0 hc₅]; linarith
  have hu0 : 0 ≤ (1 - β₁) * L := mul_nonneg hδ.le hL0
  have hE10 : 10 * C₂ * L / X ≤ 10 * C₂ / c₅ * S * ((1 - β₁) * L) := by
    have hk0 : 0 ≤ 10 * C₂ / c₅ := by positivity
    calc 10 * C₂ * L / X = (10 * C₂ * L) * (1 / X) := by ring
      _ ≤ (10 * C₂ * L) * ((1 - β₁) / c₅) :=
          mul_le_mul_of_nonneg_left hδX (by positivity)
      _ = 10 * C₂ / c₅ * 1 * ((1 - β₁) * L) := by field_simp
      _ ≤ 10 * C₂ / c₅ * S * ((1 - β₁) * L) := by
          apply mul_le_mul_of_nonneg_right _ hu0
          exact mul_le_mul_of_nonneg_left hS1 hk0
  have hT_le2 : T ≤ (4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) * S *
      ((1 - β₁) * L) := by
    have hbL : 0 ≤ (b + 2) * L := mul_nonneg (by linarith) hL0
    have h1 : max ℓ 0 * ((b + 2) * L) ≤
        4 / 3 * (1 - β₁) * ((Real.exp 2 + (c₃₉ + C₃)) * S) * ((b + 2) * L) :=
      mul_le_mul_of_nonneg_right hℓp hbL
    have e : 4 / 3 * (1 - β₁) * ((Real.exp 2 + (c₃₉ + C₃)) * S) * ((b + 2) * L) +
        10 * C₂ / c₅ * S * ((1 - β₁) * L) =
        (4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) * S *
          ((1 - β₁) * L) := by ring
    linarith [h1, hE10, hT_le]
  have hfin : S * Real.exp (-(c₃₆ * lam)) < S * (M * ((1 - β₁) * L)) := by
    have h1 := mul_le_mul_of_nonneg_left hT_le2 hA0
    have hSu : 0 ≤ S * ((1 - β₁) * L) := mul_nonneg hS0.le hu0
    have e : S * ((2 * ((b + 2) / a) *
        (4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) + 1) * ((1 - β₁) * L)) =
        2 * ((b + 2) / a) * ((4 / 3 * (b + 2) * (Real.exp 2 + (c₃₉ + C₃)) + 10 * C₂ / c₅) *
          S * ((1 - β₁) * L)) + S * ((1 - β₁) * L) := by ring
    rw [hMdef, e]
    linarith [hSe, h1, hSu]
  exact lt_of_mul_lt_mul_left hfin hS0.le

/-- Knapowski 1962 page 176 from (7.2) on and page 177: the LEAF
`leaf_knapowski_display72_to_21_1129` from the six LEAFs of this file.
CONDITIONAL ON `leaf_d72_count_1129`, `leaf_d72_prachar362_1129`,
`leaf_d72_mellin_1129`, `leaf_d72_contour_shift_1129`,
`leaf_d72_shifted_bound_1129` and `leaf_d72_tail82_1129`; the conclusion is
`type_of%` of the parent LEAF.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display72_to_21_of_split1129
    (hC : type_of% @leaf_d72_count_1129)
    (hP : leaf_d72_prachar362_1129_statement)
    (hM : type_of% @leaf_d72_mellin_1129)
    (hS : type_of% @leaf_d72_contour_shift_1129)
    (hB : type_of% @leaf_d72_shifted_bound_1129)
    (hT : type_of% @leaf_d72_tail82_1129) :
    leaf_knapowski_display72_to_21_1129_statement :=
  knapowski_display72_to_21_of_display81_1129 hC hP (display81_of_leaves1129 hM hS hB) hT

/-- The LEAF `leaf_knapowski_display72_to_21_1129` from the five LEAFs of this
file that remain open, display (8.2) being PROVED as `leaf_d72_tail82_1129`.
CONDITIONAL ON `leaf_d72_count_1129`, `leaf_d72_prachar362_1129`,
`leaf_d72_mellin_1129`, `leaf_d72_contour_shift_1129` and
`leaf_d72_shifted_bound_1129`; the conclusion is `type_of%` of the parent LEAF.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display72_to_21_of_five1129
    (hC : type_of% @leaf_d72_count_1129)
    (hP : leaf_d72_prachar362_1129_statement)
    (hM : type_of% @leaf_d72_mellin_1129)
    (hS : type_of% @leaf_d72_contour_shift_1129)
    (hB : type_of% @leaf_d72_shifted_bound_1129) :
    leaf_knapowski_display72_to_21_1129_statement :=
  knapowski_display72_to_21_of_split1129 hC hP hM hS hB leaf_d72_tail82_1129

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

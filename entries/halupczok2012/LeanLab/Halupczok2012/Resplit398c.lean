module

public import LeanLab.Halupczok2012.U1495PPS
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
Re-split of the Decomp398c input `PPS1984Uniform`, following the paper's own cut.
Source: Perelli, Pintz, Salerno, Bombieri's theorem in short intervals,
Ann. Sc. Norm. Sup. Pisa 11 (1984) 529 to 539, read from page images, copy papers/PPS1984.pdf.
https://www.numdam.org/item/ASNSP_1984_4_11_4_529_0/

Page 531 reduces the sum of `ppsTerm` over moduli to primitive characters, display 4,
cites Huxley Iwaniec for conductors below a power of x, display 5,
and leaves the dyadic primitive character sum, display 6, for pages 532 to 538.
The earlier split of Decomp398c cut the modulus range at x to the 1/100;
display 4 shows each large modulus still carries characters of small conductor,
so the cut here is on the conductor Q', as on page 531.

Plan: LeanLab/LeanLab/Halupczok2012/notes/burst-20261122/Halupczok2012-398c-resplit.md.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Resplit398c

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt

/-- PPS1984 page 531, the quantity `E(z, h, χ)` under the first display:
the sum of `Λ(n) χ(n)` over `z < n ≤ z + h`, minus `h` when `χ` is principal.
For `z ≥ 0` the natural numbers `n` with `z < n ≤ z + h` are those in `Ioc ⌊z⌋ ⌊z + h⌋`. -/
noncomputable def charE {q : ℕ} (z h : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ Ioc ⌊z⌋₊ ⌊z + h⌋₊, (Λ n : ℂ) * χ n) - if χ = 1 then (h : ℂ) else 0

/-- PPS1984 page 531 display 6, left side: the sum over `Q'/2 < q ≤ Q'` and over primitive
characters `χ` mod `q` of `|E(z, h, χ)|`. The two maxima over `h ≤ y` and `x/2 < z ≤ x`
are encoded by arbitrary choice functions `h`, `z` of the character, as in `PPS1984Uniform`. -/
noncomputable def primSum (Q' : ℝ) (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ) : ℝ :=
  ∑ q ∈ (Icc 1 ⌊Q'⌋₊).filter (fun q : ℕ => Q' / 2 < (q : ℝ)),
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
      ‖charE (z q χ) (h q χ) χ‖

/-- A project-formulated hypothesis for the small conductors `1 ≤ Q' ≤ x^(1/100)`, motivated by
display 5 on page 531 of PPS1984, which prints only `Q ≫ x^δ` and cites Huxley and Iwaniec 1975.
The bound below is printed in neither paper, and its derivation from the cited work is not
documented here. It is the statement of the lab leaf `huxley_iwaniec_small_conductor`, for
primitive characters and uniform in `y` over `x^(3/5+ε) ≤ y ≤ x`. -/
def PPS1984Display5 : Prop :=
  ∀ A c ε : ℝ, 0 < A → 0 < c → 0 < ε → ∃ C x0 : ℝ, ∀ x y Q' : ℝ,
    x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → 1 ≤ Q' → Q' ≤ x ^ (1 / 100 : ℝ) →
    ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
    (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
    primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c)

/-- PPS1984 page 531 display 6, the dyadic primitive character sum for conductors
`x^(1/100) ≤ Q' ≤ y x^(-1/2) L^(-B)`, as a hypothesis: the paper proves it on pages 532 to 538.
It is the statement of the lab leaf `primitive_dyadic`. -/
def PPS1984Display6 : Prop :=
  ∀ A c ε : ℝ, 0 < A → 0 < c → 0 < ε → ∃ B : ℝ, 0 < B ∧ ∃ C x0 : ℝ, ∀ x y Q' : ℝ,
    x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → x ^ (1 / 100 : ℝ) ≤ Q' →
    Q' ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) →
    ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
    (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
    primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c)

/-- The short interval difference of `psiAP` is the sum of `Λ` over `⌊z⌋ < n ≤ ⌊z+h⌋`
with `n ≡ a mod q`. Helper for PPS1984 page 531, first display. -/
private lemma psiAP_add_sub {z h : ℝ} (hh : 0 ≤ h) (q : ℕ) (a : ℤ) :
    psiAP (z + h) q a - psiAP z q a =
      ∑ n ∈ (Ioc ⌊z⌋₊ ⌊z + h⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD q]), Λ n := by
  unfold psiAP
  rw [sub_eq_iff_eq_add', sum_filter, sum_filter, sum_filter,
    Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor (by linarith))]

/-- A residue coprime to `q` is a unit in `ZMod q`. -/
private lemma isUnit_of_gcd {q : ℕ} {a : ℤ} (ha : Int.gcd a q = 1) : IsUnit (a : ZMod q) := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr ha
  refine IsUnit.of_mul_eq_one (u : ZMod q) ?_
  have := congrArg (fun t : ℤ => (t : ZMod q)) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    add_zero, Int.cast_one] at this
  rw [mul_comm]; exact this

/-- PPS1984 page 531, first display, the well known relation:
for `q ≥ 1`, `a` coprime to `q` and `h ≥ 0`,
`ψ(z+h; q, a) - ψ(z; q, a) - h/φ(q) = 1/φ(q) ∑_χ conj χ(a) E(z, h, χ)`. -/
private theorem char_expansion {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1) {z h : ℝ}
    (hh : 0 ≤ h) :
    ((psiAP (z + h) q a - psiAP z q a - h / q.totient : ℝ) : ℂ) =
      (1 / (q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * charE z h χ := by
  have : NeZero q := ⟨by omega⟩
  have hu := isUnit_of_gcd ha
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have hstar : ∀ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) = χ (a : ZMod q)⁻¹ := by
    intro χ
    rw [← RCLike.star_def, MulChar.star_apply']
    have h1 : χ (a : ZMod q) * χ (a : ZMod q)⁻¹ = 1 := by
      rw [← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]
    have h2 : χ⁻¹ (a : ZMod q) * χ (a : ZMod q) = 1 := by
      rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply hu]
    calc χ⁻¹ (a : ZMod q) = χ⁻¹ (a : ZMod q) * (χ (a : ZMod q) * χ (a : ZMod q)⁻¹) := by
          rw [h1, mul_one]
      _ = χ (a : ZMod q)⁻¹ := by rw [← mul_assoc, h2, one_mul]
  have hprin : ∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q)⁻¹ * (if χ = 1 then (h : ℂ) else 0) = h := by
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [MulChar.one_apply (ZMod.isUnit_inv hu), one_mul]
  have hmain : ∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q)⁻¹ * ∑ n ∈ Ioc ⌊z⌋₊ ⌊z + h⌋₊, (Λ n : ℂ) * χ n =
      (q.totient : ℂ) * ∑ n ∈ (Ioc ⌊z⌋₊ ⌊z + h⌋₊).filter
        (fun n : ℕ => (n : ℤ) ≡ a [ZMOD q]), (Λ n : ℂ) := by
    simp only [mul_sum]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    have : ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * ((Λ n : ℂ) * χ n) =
        (Λ n : ℂ) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ n := by
      rw [mul_sum]; exact sum_congr rfl fun χ _ => by ring
    rw [this, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    have hiff : ((a : ZMod q) = (n : ZMod q)) ↔ (n : ℤ) ≡ a [ZMOD q] := by
      rw [← Int.cast_natCast (R := ZMod q), ZMod.intCast_eq_intCast_iff]
      exact ⟨Int.ModEq.symm, Int.ModEq.symm⟩
    simp only [hiff]
    split_ifs <;> ring
  simp only [charE, hstar, mul_sub, sum_sub_distrib, hmain]
  rw [psiAP_add_sub hh]
  push_cast
  field_simp
  rw [sub_right_inj]
  convert hprin.symm

/-- PPS1984 page 531, first display, in absolute value: `ppsTerm z h q a` is the norm of
`1/φ(q) ∑_χ conj χ(a) E(z, h, χ)`. -/
private theorem ppsTerm_eq_norm_char {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1) {z h : ℝ}
    (hh : 0 ≤ h) :
    ppsTerm z h q a = ‖(1 / (q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * charE z h χ‖ := by
  rw [← char_expansion hq ha hh, Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- PPS1984 page 531, first display, with the triangle inequality:
`ppsTerm z h q a ≤ 1/φ(q) ∑_χ |E(z, h, χ)|`. -/
private theorem ppsTerm_le_sum_norm_charE {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1)
    {z h : ℝ} (hh : 0 ≤ h) :
    ppsTerm z h q a ≤ (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖charE z h χ‖ := by
  rw [ppsTerm_eq_norm_char hq ha hh, norm_mul]
  have h1 : ‖(1 / (q.totient : ℂ))‖ = 1 / (q.totient : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_))
    (by positivity)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

/-- The number of distinct prime factors of `q ≥ 1` is at most `log₂ q`. -/
private lemma card_primeFactors_le_logb {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ Real.logb 2 q := by
  have h1 : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have h3 : ((2 : ℝ) ^ (q.primeFactors.card : ℝ)) ≤ q := by
    rw [Real.rpow_natCast]; exact_mod_cast h1.trans h2
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hq)]
  exact h3

/-- The von Mangoldt mass of the `n ≤ N` sharing a factor with `q` is at most `ω(q) log N`. -/
private lemma sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : 1 ≤ q) (a N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ (Ioc a N).filter (fun n => ¬ n.Coprime q), Λ n ≤
      (q.primeFactors.card : ℝ) * Real.log N := by
  set M : ℕ := ∏ p ∈ q.primeFactors, p ^ Nat.log p N with hM
  have hM0 : M ≠ 0 := by
    rw [hM, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hsub : ((Ioc a N).filter (fun n => ¬ n.Coprime q)).filter (fun n => Λ n ≠ 0) ⊆
      M.divisors := by
    intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨⟨_, hnN⟩, hcop⟩, hΛ⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
    have hpq : p ∣ q := by
      by_contra hpq
      exact hcop (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq))
    have hpmem : p ∈ q.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hp, hpq, by omega⟩
    have hkle : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    rw [Nat.mem_divisors]
    refine ⟨?_, hM0⟩
    exact (pow_dvd_pow p hkle).trans (Finset.dvd_prod_of_mem _ hpmem)
  rw [← Finset.sum_filter_ne_zero]
  calc ∑ n ∈ ((Ioc a N).filter (fun n => ¬ n.Coprime q)).filter (fun n => Λ n ≠ 0), Λ n
      ≤ ∑ n ∈ M.divisors, Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log M := ArithmeticFunction.vonMangoldt_sum
    _ = ∑ p ∈ q.primeFactors, Real.log ((p : ℝ) ^ Nat.log p N) := by
        rw [hM, Nat.cast_prod, Real.log_prod]
        · simp only [Nat.cast_pow]
        · intro p hp
          rw [Nat.cast_pow]
          exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : 0 < ((p : ℝ) ^ Nat.log p N) := by
          have := (Nat.prime_of_mem_primeFactors hp).pos
          positivity
        apply Real.log_le_log hp0
        exact_mod_cast Nat.pow_log_le_self p (by omega)
    _ = (q.primeFactors.card : ℝ) * Real.log N := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- `χ` is principal exactly when its primitive character is. -/
private lemma primitiveCharacter_eq_one_iff {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  have : NeZero q := ⟨by omega⟩
  constructor
  · intro h
    rw [← χ.changeLevel_primitiveCharacter, h, map_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

/-- PPS1984 page 531, second display, with explicit constant:
`‖E(z, h, χ₁) - E(z, h, χ)‖ ≤ ω(q) log (z + h)`, with `χ₁` the primitive character inducing `χ`. -/
private theorem induced_bound_omega {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) {z h : ℝ}
    (hz : 1 ≤ z) (hh : 0 ≤ h) :
    ‖charE z h χ.primitiveCharacter - charE z h χ‖ ≤
      (q.primeFactors.card : ℝ) * Real.log (z + h) := by
  set N := ⌊z + h⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hdiff : charE z h χ.primitiveCharacter - charE z h χ =
      ∑ n ∈ Ioc ⌊z⌋₊ N, (Λ n : ℂ) * (χ.primitiveCharacter n - χ n) := by
    simp only [charE, primitiveCharacter_eq_one_iff hq χ, mul_sub, sum_sub_distrib]
    ring
  have hpt : ∀ n ∈ Ioc ⌊z⌋₊ N, ‖(Λ n : ℂ) * (χ.primitiveCharacter n - χ n)‖ ≤
      if n.Coprime q then 0 else Λ n := by
    intro n _
    split_ifs with hc
    · have hco : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hc
      have := χ.primitiveCharacter_apply_of_isCoprime hco
      simp only [Int.cast_natCast] at this
      rw [this, sub_self, mul_zero, norm_zero]
    · have hχ : χ n = 0 :=
        MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])
      rw [hχ, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        ArithmeticFunction.vonMangoldt_nonneg]
      calc Λ n * ‖χ.primitiveCharacter n‖ ≤ Λ n * 1 :=
            mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _)
              ArithmeticFunction.vonMangoldt_nonneg
        _ = Λ n := mul_one _
  have hlog : Real.log N ≤ Real.log (z + h) := by
    apply Real.log_le_log (by exact_mod_cast hN)
    exact Nat.floor_le (by linarith)
  calc ‖charE z h χ.primitiveCharacter - charE z h χ‖
      ≤ ∑ n ∈ Ioc ⌊z⌋₊ N, ‖(Λ n : ℂ) * (χ.primitiveCharacter n - χ n)‖ := by
        rw [hdiff]; exact norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc ⌊z⌋₊ N, (if n.Coprime q then 0 else Λ n) := Finset.sum_le_sum hpt
    _ = ∑ n ∈ (Ioc ⌊z⌋₊ N).filter (fun n => ¬ n.Coprime q), Λ n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        split_ifs <;> simp_all
    _ ≤ (q.primeFactors.card : ℝ) * Real.log N := sum_vonMangoldt_not_coprime_le hq _ N hN
    _ ≤ (q.primeFactors.card : ℝ) * Real.log (z + h) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

/-- PPS1984 page 531, second display: `‖E(z, h, χ₁) - E(z, h, χ)‖ ≤ log₂ q · log (z + h)`. -/
private theorem induced_bound {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) {z h : ℝ}
    (hz : 1 ≤ z) (hh : 0 ≤ h) :
    ‖charE z h χ.primitiveCharacter - charE z h χ‖ ≤ Real.logb 2 q * Real.log (z + h) := by
  refine (induced_bound_omega hq χ hz hh).trans ?_
  apply mul_le_mul_of_nonneg_right (card_primeFactors_le_logb hq)
  exact Real.log_nonneg (by linarith)

/-- Full reciprocal totient sum up to `N` is at most `Kc (1/4) (1 + log N)`.
Input for PPS1984 page 531, third display. -/
private theorem sum_inv_totient_le (N : ℕ) :
    ∑ q ∈ Icc 1 N, 1 / (q.totient : ℝ) ≤ Kc (1 / 4) * (1 + Real.log N) := by
  calc
    _ ≤ ∑ q ∈ Icc 1 N, Hs (1 / 4) q / (q.totient : ℝ) := by
      apply sum_le_sum
      intro q _
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold Hs
      apply one_le_prod₀
      intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 0 < (p : ℝ) - 1 := by linarith
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := sum_Hs_div_totient_le (by norm_num) (by norm_num) N

/-- Multiples of `q₁`: the sum is at most `1 / φ(q₁)` times the full sum. -/
private theorem sum_multiples_inv_totient_le (q₁ Q : ℕ) (hq₁ : 1 ≤ q₁) :
    ∑ q ∈ (Icc 1 Q).filter (q₁ ∣ ·), (1 : ℝ) / q.totient ≤
      (1 / (q₁.totient : ℝ)) * ∑ m ∈ Icc 1 Q, 1 / (m.totient : ℝ) := by
  have hφ1 : (0 : ℝ) < q₁.totient := by exact_mod_cast Nat.totient_pos.mpr hq₁
  have himg : (Icc 1 Q).filter (q₁ ∣ ·) ⊆ ((Icc 1 Q).filter (fun m => q₁ * m ≤ Q)).image
      (fun m => q₁ * m) := by
    intro q hq
    simp only [mem_filter, mem_Icc] at hq
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hq
    refine mem_image.mpr ⟨m, ?_, rfl⟩
    simp only [mem_filter, mem_Icc]
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    exact ⟨⟨hm, le_trans (Nat.le_mul_of_pos_left m hq₁) h2⟩, h2⟩
  calc
    _ ≤ ∑ q ∈ ((Icc 1 Q).filter (fun m => q₁ * m ≤ Q)).image (fun m => q₁ * m),
        (1 : ℝ) / q.totient :=
      sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    _ ≤ ∑ m ∈ (Icc 1 Q).filter (fun m => q₁ * m ≤ Q), (1 : ℝ) / (q₁ * m).totient :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ ≤ ∑ m ∈ (Icc 1 Q).filter (fun m => q₁ * m ≤ Q),
        (1 / (q₁.totient : ℝ)) * (1 / (m.totient : ℝ)) := by
      apply sum_le_sum
      intro m hm
      have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
      have hφm : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm1
      have hsup : ((q₁.totient : ℝ) * m.totient) ≤ (q₁ * m).totient := by
        exact_mod_cast Nat.totient_super_multiplicative q₁ m
      rw [div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) hsup
    _ = (1 / (q₁.totient : ℝ)) * ∑ m ∈ (Icc 1 Q).filter (fun m => q₁ * m ≤ Q),
        1 / (m.totient : ℝ) := (mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => by positivity)

/-- PPS1984 page 531 display 4, first step, one modulus: each `χ` mod `q` is replaced by its
primitive character `χ₁` at cost `log₂ q · log (z + h)`, and there are `φ(q)` characters, so
`ppsTerm z h q a ≤ 1/φ(q) ∑_χ ‖E(z, h, χ₁)‖ + log₂ q · log (z + h)`. -/
private theorem ppsTerm_le_primitive {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1)
    {z h : ℝ} (hz : 1 ≤ z) (hh : 0 ≤ h) :
    ppsTerm z h q a ≤ (1 / (q.totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, ‖charE z h χ.primitiveCharacter‖ +
      Real.logb 2 q * Real.log (z + h) := by
  have : NeZero q := ⟨by omega⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  refine (ppsTerm_le_sum_norm_charE hq ha hh).trans ?_
  have hpt : ∀ χ : DirichletCharacter ℂ q, ‖charE z h χ‖ ≤
      ‖charE z h χ.primitiveCharacter‖ + Real.logb 2 q * Real.log (z + h) := by
    intro χ
    have := induced_bound hq χ hz hh
    have h2 := norm_sub_norm_le (charE z h χ) (charE z h χ.primitiveCharacter)
    rw [norm_sub_rev] at this
    linarith
  calc (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖charE z h χ‖
      ≤ (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          (‖charE z h χ.primitiveCharacter‖ + Real.logb 2 q * Real.log (z + h)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => hpt χ) (by positivity)
    _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, mul_add]
        congr 1
        field_simp

/-- PPS1984 page 531 display 4, regrouping step: for a fixed modulus `q`, the character `χ`
is determined by its primitive character, viewed in the sigma type over conductors. -/
private theorem primitiveCharacter_sigma_injective (q : ℕ) :
    Function.Injective (fun χ : DirichletCharacter ℂ q =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ n : ℕ, DirichletCharacter ℂ n)) := by
  have key : ∀ (s t : Σ n : ℕ, DirichletCharacter ℂ n) (hs : s.1 ∣ q) (ht : t.1 ∣ q),
      s = t → DirichletCharacter.changeLevel hs s.2 = DirichletCharacter.changeLevel ht t.2 := by
    rintro s _ _ _ rfl; rfl
  intro χ ψ hχψ
  rw [← χ.changeLevel_primitiveCharacter, ← ψ.changeLevel_primitiveCharacter]
  exact key ⟨χ.conductor, χ.primitiveCharacter⟩ ⟨ψ.conductor, ψ.primitiveCharacter⟩
    χ.conductor_dvd_level ψ.conductor_dvd_level hχψ

/-- PPS1984 page 531 display 4, regrouping step: the characters `χ` mod `q ≤ N` are grouped by
their primitive characters `χ₁` mod `q₁`; since `χ₁` determines `χ` for fixed `q` and `q₁ ∣ q`,
`∑_q w q ∑_{χ mod q} f χ₁ ≤ ∑_{q₁ ≤ N} ∑_{χ₁ primitive mod q₁} f χ₁ ∑_{q ≤ N, q₁ ∣ q} w q`
for nonnegative `w` and `f`. -/
private theorem regroup_primitive (N : ℕ) (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q)
    (f : (Σ n : ℕ, DirichletCharacter ℂ n) → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∑ q ∈ Icc 1 N, w q * ∑ χ : DirichletCharacter ℂ q, f ⟨χ.conductor, χ.primitiveCharacter⟩ ≤
      ∑ s ∈ (Icc 1 N).sigma (fun n => (univ : Finset (DirichletCharacter ℂ n)).filter
          (fun χ => χ.IsPrimitive)),
        f s * ∑ q ∈ (Icc 1 N).filter (s.1 ∣ ·), w q := by
  set S := (Icc 1 N).sigma (fun n => (univ : Finset (DirichletCharacter ℂ n)).filter
          (fun χ => χ.IsPrimitive)) with hS
  have hstep : ∀ q ∈ Icc 1 N, w q * ∑ χ : DirichletCharacter ℂ q,
      f ⟨χ.conductor, χ.primitiveCharacter⟩ ≤ w q * ∑ s ∈ S.filter (fun s => s.1 ∣ q), f s := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqN : q ≤ N := (mem_Icc.mp hq).2
    apply mul_le_mul_of_nonneg_left _ (hw q)
    rw [← sum_image (f := f) (fun a _ b _ hab => primitiveCharacter_sigma_injective q hab)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun s _ _ => hf s)
    intro s hs
    obtain ⟨χ, _, rfl⟩ := mem_image.mp hs
    have hd : χ.conductor ∣ q := χ.conductor_dvd_level
    have hpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hd (by omega)
    simp only [hS, mem_filter, mem_sigma, mem_Icc, mem_univ, true_and]
    exact ⟨⟨⟨hpos, (Nat.le_of_dvd (by omega) hd).trans hqN⟩,
      DirichletCharacter.primitiveCharacter_isPrimitive χ⟩, hd⟩
  refine (sum_le_sum hstep).trans (le_of_eq ?_)
  simp only [mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

/-- A totient lower bound used in the dyadic step of PPS1984 page 531 display 4:
`n / φ(n) ≤ Kc (1/4) (1 + log n)`. Route: `n = ∑_{d ∣ n} φ(d)` and `φ(d) φ(n/d) ≤ φ(n)`,
so `n / φ(n) ≤ ∑_{e ∣ n} 1/φ(e) ≤ ∑_{e ≤ n} 1/φ(e)`. -/
private theorem self_div_totient_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / n.totient ≤ Kc (1 / 4) * (1 + Real.log n) := by
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsum : (n : ℝ) = ∑ d ∈ n.divisors, (d.totient : ℝ) := by
    exact_mod_cast (Nat.sum_totient n).symm
  refine le_trans ?_ (sum_inv_totient_le n)
  rw [hsum, sum_div]
  calc ∑ d ∈ n.divisors, (d.totient : ℝ) / n.totient
      ≤ ∑ d ∈ n.divisors, 1 / ((n / d).totient : ℝ) := by
        apply sum_le_sum
        intro d hd
        have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hnd : 0 < n / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
        have hφ2 : (0 : ℝ) < (n / d).totient := by exact_mod_cast Nat.totient_pos.mpr hnd
        have hsup : (d.totient : ℝ) * (n / d).totient ≤ n.totient := by
          have := Nat.totient_super_multiplicative d (n / d)
          rw [Nat.mul_div_cancel' hdn] at this
          exact_mod_cast this
        rw [div_le_div_iff₀ hφ hφ2]
        linarith
    _ = ∑ e ∈ n.divisors, 1 / (e.totient : ℝ) :=
        Nat.sum_div_divisors n (fun e => 1 / (e.totient : ℝ))
    _ ≤ ∑ e ∈ Icc 1 n, 1 / (e.totient : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro e he
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he, Nat.divisor_le he⟩

/-- Every `1 ≤ n ≤ ⌊Q⌋` lies in a dyadic block `Q/2^(j+1) < n ≤ Q/2^j` with
`j ≤ log₂ ⌊Q⌋`. Helper for the dyadic step of PPS1984 page 531 display 4. -/
private theorem exists_dyadic_block {Q : ℝ} (hQ : 1 ≤ Q) {n : ℕ} (hn : n ∈ Icc 1 ⌊Q⌋₊) :
    ∃ j ∈ range (Nat.log 2 ⌊Q⌋₊ + 1),
      n ∈ (Icc 1 ⌊Q / 2 ^ j⌋₊).filter (fun k : ℕ => Q / 2 ^ j / 2 < (k : ℝ)) := by
  obtain ⟨hn1, hnm⟩ := mem_Icc.mp hn
  set m := ⌊Q⌋₊ with hm
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  set j := Nat.log 2 (m / n) with hj
  have hmn : m / n ≠ 0 := (Nat.div_pos hnm (by omega)).ne'
  have h1 : 2 ^ j ≤ m / n := Nat.pow_log_le_self 2 hmn
  have h2 : m / n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : n * 2 ^ j ≤ m :=
    (Nat.mul_le_mul_left n h1).trans (Nat.mul_div_le m n)
  have h4 : m < n * 2 ^ (j + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega)] at h2; linarith
  refine ⟨j, ?_, ?_⟩
  · rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (Nat.div_le_self m n)
  have hpow : (0 : ℝ) < 2 ^ j := by positivity
  simp only [mem_filter, mem_Icc]
  refine ⟨⟨hn1, ?_⟩, ?_⟩
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hpow]
    have : ((n * 2 ^ j : ℕ) : ℝ) ≤ Q := (Nat.cast_le.mpr h3).trans (Nat.floor_le hQ0)
    exact_mod_cast this
  · have : Q < ((n * 2 ^ (j + 1) : ℕ) : ℝ) := (Nat.floor_lt hQ0).mp h4
    push_cast at this
    rw [div_div, div_lt_iff₀ (by positivity)]
    calc Q < n * 2 ^ (j + 1) := this
      _ = n * (2 ^ j * 2) := by ring

/-- PPS1984 page 531 display 4, dyadic step: for nonnegative `P`, some dyadic block
`Q'/2 < n ≤ Q'` with `1 ≤ Q' ≤ Q` carries the sum of `P n / n` over `n ≤ Q`, up to the factor
`2 (log₂ Q + 1) / Q'`. -/
private theorem dyadic_pigeonhole (P : ℕ → ℝ) (hP : ∀ n, 0 ≤ P n) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ Q' : ℝ, 1 ≤ Q' ∧ Q' ≤ Q ∧
      ∑ n ∈ Icc 1 ⌊Q⌋₊, P n / n ≤
        2 * ((Nat.log 2 ⌊Q⌋₊ : ℝ) + 1) / Q' *
          ∑ n ∈ (Icc 1 ⌊Q'⌋₊).filter (fun k : ℕ => Q' / 2 < (k : ℝ)), P n := by
  set J := Nat.log 2 ⌊Q⌋₊ with hJ
  set B : ℕ → Finset ℕ := fun j =>
    (Icc 1 ⌊Q / 2 ^ j⌋₊).filter (fun k : ℕ => Q / 2 ^ j / 2 < (k : ℝ)) with hB
  set F : ℕ → ℝ := fun j => 2 / (Q / 2 ^ j) * ∑ n ∈ B j, P n with hF
  have hQ0 : (0 : ℝ) < Q := by linarith
  -- each block level `Q / 2^j` is at least `1`
  have hlev : ∀ j ∈ range (J + 1), 1 ≤ Q / 2 ^ j := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hm1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
    have h2j : 2 ^ j ≤ ⌊Q⌋₊ :=
      (Nat.pow_le_pow_right (by norm_num) hjJ).trans (Nat.pow_log_le_self 2 (by omega))
    have : ((2 ^ j : ℕ) : ℝ) ≤ Q := (Nat.cast_le.mpr h2j).trans (Nat.floor_le hQ0.le)
    push_cast at this
    rw [le_div_iff₀ (by positivity), one_mul]; exact this
  obtain ⟨j0, hj0, hmax⟩ := exists_max_image (range (J + 1)) F ⟨0, by simp⟩
  refine ⟨Q / 2 ^ j0, hlev j0 hj0, div_le_self hQ0.le (one_le_pow₀ (by norm_num)), ?_⟩
  have hterm : ∀ n, 0 ≤ P n / n := fun n => div_nonneg (hP n) (Nat.cast_nonneg n)
  -- covering by blocks
  have hcover : ∑ n ∈ Icc 1 ⌊Q⌋₊, P n / n ≤
      ∑ j ∈ range (J + 1), ∑ n ∈ B j, P n / n := by
    calc ∑ n ∈ Icc 1 ⌊Q⌋₊, P n / n
        ≤ ∑ n ∈ Icc 1 ⌊Q⌋₊, ∑ j ∈ range (J + 1), if n ∈ B j then P n / n else 0 := by
          apply sum_le_sum
          intro n hn
          obtain ⟨j, hj, hnj⟩ := exists_dyadic_block hQ hn
          have := single_le_sum (f := fun j => if n ∈ B j then P n / n else 0)
            (fun i _ => by split_ifs; exacts [hterm n, le_rfl]) hj
          simpa only [show n ∈ B j from hnj, ↓reduceIte] using this
      _ = ∑ j ∈ range (J + 1), ∑ n ∈ (Icc 1 ⌊Q⌋₊).filter (· ∈ B j), P n / n := by
          rw [sum_comm]; simp only [sum_filter]
      _ ≤ ∑ j ∈ range (J + 1), ∑ n ∈ B j, P n / n := by
          apply sum_le_sum; intro j _
          apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hterm n)
          intro n hn; exact (mem_filter.mp hn).2
  -- on block `j`, `1/n ≤ 2 / (Q/2^j)`
  have hblock : ∀ j ∈ range (J + 1), ∑ n ∈ B j, P n / n ≤ F j := by
    intro j hj
    have hl := hlev j hj
    simp only [hF, mul_sum]
    apply sum_le_sum
    intro n hn
    have hn2 : Q / 2 ^ j / 2 < (n : ℝ) := (mem_filter.mp hn).2
    have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn2
    rw [div_eq_mul_inv, mul_comm (2 / (Q / 2 ^ j))]
    apply mul_le_mul_of_nonneg_left _ (hP n)
    rw [inv_le_comm₀ hnpos (by positivity), inv_div]
    linarith
  calc ∑ n ∈ Icc 1 ⌊Q⌋₊, P n / n ≤ ∑ j ∈ range (J + 1), F j :=
        hcover.trans (sum_le_sum hblock)
    _ ≤ ∑ j ∈ range (J + 1), F j0 := sum_le_sum fun j hj => hmax j hj
    _ = ((J : ℝ) + 1) * F j0 := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ = _ := by simp only [hF, hB]; ring

/-- `primSum` is a sum of norms. -/
lemma primSum_nonneg (Q' : ℝ) (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    0 ≤ primSum Q' h z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

end LeanLab.Halupczok2012.Resplit398c

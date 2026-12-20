module

public import LeanLab.ExceptionalSet.DeuringHeilbronnSplit1129
public import LeanLab.PNTPort.DirichletZF.Landau
public import LeanLab.PNTPort.DirichletZF.SiegelSigns
public import LeanLab.ExceptionalSet.RealZeroLower672

/-!
The single modulus Deuring Heilbronn repulsion, the LEAF
`leaf_knapowski_single_modulus1129`, split along the printed proof.

Source read in full, eleven page images: S. Knapowski, On Linnik's theorem
concerning exceptional L-zeros, Publ. Math. Debrecen 9 (1962) 168 to 178,
https://publi.math.unideb.hu/paper/2861 , open archive of the journal.

Shape of the printed proof.
* Page 169. Theorem II, domain (1.3). Tools named: Page's inequality (1.4) and
  its weak form (1.4)' `δ₁ > c₅ / k`, and Turan's power sum theorem (1.5), (1.6).
* Page 169 section 2. `f(s, χ) = L(s, χ) L(s + δ₁, χ χ₁)`. For a zero
  `ρ₀ = β₀ + i γ₀` of `f`, `β₀ ≥ 1/2`, `ρ₀ ≠ β₁`, `χ ≠ χ₀`, with `U = 1 + |γ₀|`
  and `λ = (1 - β₀) log kU`, display (2.1): `δ₁ log kU > c₆ exp (- c₇ λ)`.
* Pages 169 and 170. (2.1) gives Theorem II; zeros of `L(s, χ₀)` are reached
  through `f(s, χ₁)`, display (2.2). Small `k` by the choice of `c₂`.
* Pages 170 to 175, sections 2 to 6. Lemmas (i), (ii), (iii), the integral
  `J_r`, displays (3.6), (4.2), (5.1), Turan (6.1), then (6.2), (6.3), (6.4):
  a lower bound `> exp (- c₃₃ λ)` for a sum over prime powers
  `(kU)^c₃₁ ≤ p^m ≤ (kU)^c₃₂` of `(1 + χ₁(p^m) p^(-m δ₁)) / p^m`.
* Pages 176 and 177, sections 7 and 8. (7.1), (7.2), (7.3), (8.1), (8.2) and
  (1.4)' turn (6.4) into (2.1).

Contents of this file.
* `page_real_zero_lower1129`, PROVED from the lab: display (1.4)', page 169.
* `exceptional_character_real1129`, `principal_real_nonvanishing1129`,
  `exceptional_real_unique1129`, PROVED from the lab: the Landau Page facts the
  paper cites at lemma (ii), page 171, to Prachar Satz 6.9: the exceptional
  character is real and no other character to the modulus vanishes at `β₁`.
* `leaf_principal_zero_free1129`, LEAF MEDIUM: the classical zero free region
  for the principal `L` function mod `m`.
* `lemma_ii_of_principal1129`, PROVED from the lab's `zero_free_region_real`,
  CONDITIONAL ON that LEAF: lemma (ii) page 171, `λ ≥ c₈`.
* `leaf_knapowski_display64_1129`, LEAF HARD: display (6.4) page 175, the end
  of sections 2 to 6, where the Turan power sum bound is used.
* `leaf_knapowski_sections7to8_1129`, LEAF HARD: (6.4) implies (2.1).
* `sections2to6_of_pieces1129` and `display21_of_sections1129`, PROVED,
  CONDITIONAL ON those three: display (2.1).
* `knapowski_single_modulus_of_pieces1129`, PROVED, CONDITIONAL ON the three
  LEAF statements: the printed deduction of Theorem II from (2.1), pages 169
  and 170, moved to Gallagher's variables `m ≤ T`, `|t| ≤ T`. Its conclusion is
  `type_of%` of the parent LEAF, so the pieces are shown sufficient.

Not in the source and added here, see the notes: the parent LEAF also speaks of
zeros with real part below `1/2`, which Knapowski does not treat. They are
covered by `c₂ ≤ 1/4` and the lower bound (1.4)', which keeps the right side of
display 27 at least `3/4`.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
open LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129 (leaf_knapowski_single_modulus1129_statement)

/-- The prime power sum of Knapowski display (6.4), page 175:
the sum over prime powers `n = p^j` with `X^a ≤ n ≤ X^b` of
`(1 + χ₁(n) n^(-δ)) / n`. For `n = p^j` the factor `n^(-δ)` is the printed
`p^(-j δ₁)`. The character is real in every use, so its real part is taken.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ)

/-- Knapowski 1962 page 169 display (1.4)', the weak form of Page's inequality,
cited there to Page, Proc. London Math. Soc. 39 (1935) 116 to 141: a real zero
`β₁ = 1 - δ₁` of a nonprincipal `L` function mod `k` has `δ₁ > c₅ / k`.
Stated with `≤`. PROVED from the lab: for a real character
`realZeroGapHalf672`, which is the lab Siegel theorem at exponent `1/2`, so the
constant is not effective; for a complex character `zero_free_complex`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem page_real_zero_lower1129 : ∃ c₅ : ℝ, 0 < c₅ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ : DirichletCharacter ℂ m) (β : ℝ),
      χ ≠ 1 → β < 1 → χ.LFunction (β : ℂ) = 0 → c₅ / (m : ℝ) ≤ 1 - β := by
  obtain ⟨c, hc, hcx⟩ := zero_free_complex
  obtain ⟨K, hK, hBt⟩ := page_log_Bt_le
  obtain ⟨cr, hcr, hreal⟩ := LeanLab.ExceptionalSet.Task672.realZeroGapHalf672
  refine ⟨min cr (c / K), lt_min hcr (by positivity), ?_⟩
  intro m hm0 χ β hχ hβ1 hz
  have := hm0
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by
      have := NeZero.ne m
      omega
    subst h1
    exact hχ (level_one χ)
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm0' : (0 : ℝ) < m := by linarith
  by_cases h2 : χ ^ 2 = 1
  · have h1 := hreal m hm0 χ hχ h2 β hβ1.le hz
    have h3 : (m : ℝ) ^ (-(1 : ℝ)) ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h3
    have h4 : min cr (c / K) / (m : ℝ) ≤ cr * (m : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.2 hm0'.le)
    have h5 : cr * (m : ℝ)⁻¹ ≤ cr * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 hcr.le
    linarith
  · have h1 := hcx m χ h2 (β : ℂ) hz
    rw [Complex.ofReal_re, Complex.ofReal_im] at h1
    have hlm0 : 0 < Real.log m := Real.log_pos (by linarith)
    have hB : Real.log (Bt m 0) ≤ K * Real.log m :=
      hBt (q := m) (T := m) (t := 0) hm2' le_rfl (by rw [abs_zero]; linarith)
    have hB0 : 0 < Real.log (Bt m 0) := Real.log_pos (one_lt_Bt 0)
    have hlm : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm0').trans (by linarith)
    have hB' : Real.log (Bt m 0) ≤ K * m := hB.trans (mul_le_mul_of_nonneg_left hlm hK.le)
    have h3 : c / (K * m) ≤ c / Real.log (Bt m 0) :=
      div_le_div_of_nonneg_left hc.le hB0 hB'
    have h4 : min cr (c / K) / (m : ℝ) ≤ c / K / m :=
      div_le_div_of_nonneg_right (min_le_right _ _) hm0'.le
    have h5 : c / K / m = c / (K * m) := by field_simp
    linarith

/-- The exceptional character is real. Knapowski 1962 uses this silently in
display (2.2) page 170, where `χ₁ χ₁ = χ₀`; it is part of the Landau Page
theorem the paper cites at lemma (ii), page 171, to Prachar, Primzahlverteilung,
page 130 Satz 6.9. PROVED from the lab's `zero_free_complex`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem exceptional_character_real1129 : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ : DirichletCharacter ℂ m) (β : ℝ),
      χ ≠ 1 → 1 - c / Real.log m < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        χ * χ = 1 := by
  obtain ⟨c, hc, hcx⟩ := zero_free_complex
  obtain ⟨K, hK, hBt⟩ := page_log_Bt_le
  refine ⟨c / K, by positivity, ?_⟩
  intro m hm0 χ β hχ hβ hβ1 hz
  have := hm0
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by
      have := NeZero.ne m
      omega
    subst h1
    rw [Nat.cast_one, Real.log_one, div_zero, sub_zero] at hβ
    linarith
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hlm0 : 0 < Real.log m := Real.log_pos (by linarith)
  by_contra hne
  have hne2 : χ ^ 2 ≠ 1 := by rwa [pow_two]
  have h1 := hcx m χ hne2 (β : ℂ) hz
  rw [Complex.ofReal_re, Complex.ofReal_im] at h1
  have hB : Real.log (Bt m 0) ≤ K * Real.log m :=
    hBt (q := m) (T := m) (t := 0) hm2' le_rfl (by rw [abs_zero]; linarith)
  have hB0 : 0 < Real.log (Bt m 0) := Real.log_pos (one_lt_Bt 0)
  have h2 : c / (K * Real.log m) ≤ c / Real.log (Bt m 0) :=
    div_le_div_of_nonneg_left hc.le hB0 hB
  have h3 : c / K / Real.log m = c / (K * Real.log m) := by field_simp
  linarith

/-- The `L` function of the principal character mod `m` has no zero on the real
interval `(0, 1)`: it is `ζ(s)` times the finite product of `1 - p^(-s)` over
`p ∣ m`, and `ζ` is negative on `(0, 1)`. Not printed in Knapowski 1962; needed
because Theorem II page 169 excludes only the point `s = β₁` while the parent
LEAF excludes only the pair `(χ₁, β₁)`. PROVED from Mathlib's
`LFunctionTrivChar_eq_mul_riemannZeta` and the lab's `riemannZeta_real_neg`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem principal_real_nonvanishing1129 :
    ∀ (m : ℕ) (_ : NeZero m) (β : ℝ), 0 < β → β < 1 →
      (1 : DirichletCharacter ℂ m).LFunction (β : ℂ) ≠ 0 := by
  intro m hm0 β hβ0 hβ1
  have := hm0
  have hne : (β : ℂ) ≠ 1 := by
    intro h
    have : β = 1 := by exact_mod_cast h
    linarith
  have h := LFunctionTrivChar_eq_mul_riemannZeta (N := m) hne
  rw [LFunctionTrivChar] at h
  rw [h]
  apply mul_ne_zero
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    intro h0
    have h1 : (p : ℂ) ^ (-(β : ℂ)) = 1 := by
      have := sub_eq_zero.1 h0
      exact this.symm
    have h2 : ‖(p : ℂ) ^ (-(β : ℂ))‖ = (p : ℝ) ^ (-β) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp
    rw [h1, norm_one] at h2
    have h3 : (p : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    linarith
  · intro h0
    have := (riemannZeta_real_neg hβ0 hβ1).2
    rw [h0] at this
    simp at this

/-- The Landau Page facts for one modulus used by the deduction of Theorem II:
the exceptional character is real and no other character to the modulus,
principal or not, vanishes at `β`.
AI wrote the Lean code. Binary Goldbach is open. -/
def ExceptionalRealUnique1129 : Prop := ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ ψ : DirichletCharacter ℂ m) (β : ℝ),
      χ ≠ 1 → 1 - c / Real.log m < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        χ * χ = 1 ∧ (ψ ≠ χ → ψ.LFunction (β : ℂ) ≠ 0)

/-- The Landau Page facts, PROVED from the two theorems above and the lab's
proved Landau theorem `LeanLab.PNTPort.DirichletZF.landau`, which gives the
uniqueness among nonprincipal characters.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem exceptional_real_unique1129 : ExceptionalRealUnique1129 := by
  have hQ := exceptional_character_real1129
  have hZ := principal_real_nonvanishing1129
  obtain ⟨cL, hcL, hL⟩ := LeanLab.PNTPort.DirichletZF.landau
  obtain ⟨cQ, hcQ, hQ⟩ := hQ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min cQ (min cL (Real.log 2)), lt_min hcQ (lt_min hcL hl2), ?_⟩
  intro m hm0 χ ψ β hχ hβ hβ1 hz
  have := hm0
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by
      have := NeZero.ne m
      omega
    subst h1
    rw [Nat.cast_one, Real.log_one, div_zero, sub_zero] at hβ
    linarith
  have hlm : Real.log 2 ≤ Real.log m :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  have hlm0 : 0 < Real.log m := by linarith
  have h1 : min cQ (min cL (Real.log 2)) / Real.log m ≤ cQ / Real.log m :=
    div_le_div_of_nonneg_right (min_le_left _ _) hlm0.le
  have h2 : min cQ (min cL (Real.log 2)) / Real.log m ≤ cL / Real.log m :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hlm0.le
  have h3 : min cQ (min cL (Real.log 2)) / Real.log m ≤ 1 := by
    have : min cQ (min cL (Real.log 2)) / Real.log m ≤ Real.log 2 / Real.log m :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hlm0.le
    exact this.trans ((div_le_one hlm0).2 hlm)
  refine ⟨hQ m hm0 χ β hχ (by linarith) hβ1 hz, ?_⟩
  intro hψχ hψz
  by_cases hψ : ψ = 1
  · subst hψ
    exact hZ m hm0 β (by linarith) hβ1 hψz
  · have h := hL m hm2 m m le_rfl le_rfl χ ψ hχ hψ β β hβ1.le hβ1.le hz hψz
      (by linarith) (by linarith)
    have : NeZero (m * m) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
    exact hψχ (changeLevel_injective _ h).symm

/-- The statement of the lab lemma `leaf_principal_zero_free1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: the classical zero free region for the `L` function of the principal
character mod `m ≥ 2`, that is for `ζ(s)` times the finite product of
`1 - p^(-s)` over `p ∣ m`: every zero `ρ ≠ 1` has
`Re ρ ≤ 1 - c / log (m (1 + |Im ρ|))`. Class MEDIUM. This is the part of
Knapowski 1962 page 171 lemma (ii), cited there to Prachar, Primzahlverteilung,
page 130 Satz 6.9, that the lab's `zero_free_region_real` does not cover; the
zeros of the product lie on `Re s = 0` and the trivial zeros of `ζ` are
negative, so `c ≤ log 2` handles them.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_principal_zero_free1129_statement : Prop :=
    ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m), 2 ≤ m → ∀ ρ : ℂ, ρ ≠ 1 →
      (1 : DirichletCharacter ℂ m).LFunction ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (m * (1 + |ρ.im|))

/-- A zero free bound `σ ≤ 1 - c / LB` with `LB ≤ K LX` gives `c / K ≤ (1 - σ) LX`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem zf_to_lambda1129 {c K LB LX σ : ℝ} (hc : 0 < c) (hK : 0 < K) (hLB0 : 0 < LB)
    (hLX : 0 < LX) (hLB : LB ≤ K * LX) (h : σ ≤ 1 - c / LB) :
    c / K ≤ (1 - σ) * LX := by
  have h3 : c / (K * LX) ≤ c / LB := div_le_div_of_nonneg_left hc.le hLB0 hLB
  have h4 : c / (K * LX) * LX = c / K := by field_simp
  have h5 : c / (K * LX) * LX ≤ (1 - σ) * LX :=
    mul_le_mul_of_nonneg_right (by linarith) hLX.le
  linarith

/-- Knapowski 1962 page 171 lemma (ii), `λ ≥ c₈`, cited there to Prachar,
Primzahlverteilung, page 130 Satz 6.9. Here `χ₁` is the real exceptional
character mod `m` with the real zero `β₁` in the range (1.2), `χ` is
nonprincipal, and `ρ₀ ≠ β₁`, `Re ρ₀ ≥ 1/2`, is a zero of
`f(s, χ) = L(s, χ) L(s + δ₁, χ χ₁)`. Then `(1 - Re ρ₀) log (m (1 + |Im ρ₀|))`
is at least `c₈`: the zero free region for `f`, whose only exception `β₁` is
excluded.
AI wrote the Lean code. Binary Goldbach is open. -/
def LemmaII_1129 : Prop := ∃ c₀ c₈ : ℝ, 0 < c₀ ∧ 0 < c₈ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₈ ≤ (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))

/-- Lemma (ii), PROVED from the lab's `zero_free_region_real` and
`page_log_Bt_le` for the nonprincipal factors, CONDITIONAL ON the principal
character zero free region for the factor `L(s + δ₁, χ₀)`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem lemma_ii_of_principal1129
    (hprin : leaf_principal_zero_free1129_statement) : LemmaII_1129 := by
  obtain ⟨c, c', hc, hc', hzf⟩ := zero_free_region_real
  obtain ⟨K, hK, hBt⟩ := page_log_Bt_le
  obtain ⟨cp, hcp, hprin⟩ := hprin
  refine ⟨c / K, min (c / K) cp, by positivity, lt_min (by positivity) hcp, ?_⟩
  intro m hm0 χ₁ χ β₁ hβ hβ1 hχ₁ hquad hz hχ ρ₀ _ hne hf
  have := hm0
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by
      have := NeZero.ne m
      omega
    subst h1
    rw [Nat.cast_one, Real.log_one, div_zero, sub_zero] at hβ
    linarith
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hlm0 : 0 < Real.log m := Real.log_pos (by linarith)
  have hδ : 0 < 1 - β₁ := by linarith
  -- `X = m (1 + |γ₀|)`
  have hX : (m : ℝ) ≤ m * (1 + |ρ₀.im|) :=
    le_mul_of_one_le_right (by linarith) (by linarith [abs_nonneg ρ₀.im])
  have hX2 : (2 : ℝ) ≤ m * (1 + |ρ₀.im|) := hm2'.trans hX
  have hLX : 0 < Real.log (m * (1 + |ρ₀.im|)) := Real.log_pos (by linarith)
  have hγX : |ρ₀.im| ≤ m * (1 + |ρ₀.im|) := by
    have h1 : 1 * (1 + |ρ₀.im|) ≤ (m : ℝ) * (1 + |ρ₀.im|) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [abs_nonneg ρ₀.im])
    linarith
  have hLB : Real.log (Bt m ρ₀.im) ≤ K * Real.log (m * (1 + |ρ₀.im|)) :=
    hBt (q := m) hX2 hX hγX
  have hLB0 : 0 < Real.log (Bt m ρ₀.im) := Real.log_pos (one_lt_Bt _)
  -- `β₁` lies in the exceptional box
  have hB0 : Real.log (Bt m 0) ≤ K * Real.log m :=
    hBt (q := m) (T := m) (t := 0) hm2' le_rfl (by rw [abs_zero]; linarith)
  have hB00 : 0 < Real.log (Bt m 0) := Real.log_pos (one_lt_Bt 0)
  have hbox : 1 - c / Real.log (Bt m 0) ≤ ((β₁ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    have h2 : c / (K * Real.log m) ≤ c / Real.log (Bt m 0) :=
      div_le_div_of_nonneg_left hc.le hB00 hB0
    have h3 : c / K / Real.log m = c / (K * Real.log m) := by field_simp
    linarith
  have hboxim : |((β₁ : ℝ) : ℂ).im| ≤ c' / Real.log (Bt m 0) := by
    rw [Complex.ofReal_im, abs_zero]
    exact div_nonneg hc'.le hB00.le
  have hre' : (ρ₀ + ((1 - β₁ : ℝ) : ℂ)).re = ρ₀.re + (1 - β₁) := by
    rw [Complex.add_re, Complex.ofReal_re]
  have him' : (ρ₀ + ((1 - β₁ : ℝ) : ℂ)).im = ρ₀.im := by
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  rcases mul_eq_zero.1 hf with h1 | h2
  · rcases (hzf m χ hχ).1 ρ₀ h1 with h | ⟨hre, him, -, -⟩
    · exact (min_le_left _ _).trans (zf_to_lambda1129 hc hK hLB0 hLX hLB h)
    · exact absurd ((hzf m χ hχ).2 χ₁ hχ₁ ρ₀ β₁ h1 hz hre him hbox hboxim).2 hne
  · by_cases hp : χ * χ₁ = 1
    · rw [hp] at h2
      have hne1 : ρ₀ + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
        intro h
        apply hne
        have h' := eq_sub_of_add_eq h
        rw [h']
        push_cast
        ring
      have h := hprin m hm0 hm2 _ hne1 h2
      rw [hre', him'] at h
      have h3 : 0 < cp / Real.log (m * (1 + |ρ₀.im|)) := by positivity
      have h4 : cp / Real.log (m * (1 + |ρ₀.im|)) * Real.log (m * (1 + |ρ₀.im|)) = cp :=
        div_mul_cancel₀ _ hLX.ne'
      have h5 : cp / Real.log (m * (1 + |ρ₀.im|)) * Real.log (m * (1 + |ρ₀.im|)) ≤
          (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)) :=
        mul_le_mul_of_nonneg_right (by linarith) hLX.le
      exact (min_le_right _ _).trans (by linarith)
    · rcases (hzf m (χ * χ₁) hp).1 _ h2 with h | ⟨hre, him, -, -⟩
      · rw [hre', him'] at h
        have h' : ρ₀.re ≤ 1 - c / Real.log (Bt m ρ₀.im) := by linarith
        exact (min_le_left _ _).trans (zf_to_lambda1129 hc hK hLB0 hLX hLB h')
      · have h3 := ((hzf m (χ * χ₁) hp).2 χ₁ hχ₁ _ β₁ h2 hz hre him hbox hboxim).1
        have h4 : χ * χ₁ * χ₁ = χ₁ * χ₁ := by rw [h3]
        rw [mul_assoc, hquad, mul_one] at h4
        exact absurd h4 hχ

/-- The statement of the lab lemma `leaf_knapowski_display64_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Knapowski 1962 sections 2 to 6, pages 170 to 175, ending in display
(6.4) page 175. Class HARD. Same standing hypotheses as lemma (ii), and `m`
large. With `X = m (1 + |Im ρ₀|)` and `λ = (1 - Re ρ₀) log X` the prime power
sum over `X^a ≤ p^j ≤ X^b` exceeds `exp (- c λ)`. The printed route: lemma (i)
page 170, lemma (iii) display (2.5) page 171, the integral `J_r` with displays
(3.6) page 172, (4.2) page 173, (5.1) page 175, Turan's power sum bound (1.6)
in display (6.1), then (6.2), (6.3), (6.4).
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_knapowski_display64_1129_statement : Prop :=
    ∃ c₀ a b c K : ℝ,
    0 < c₀ ∧ 6 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          Real.exp (-(c * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|))

/-- Knapowski 1962 sections 2 to 6: lemma (ii) and display (6.4) together.
AI wrote the Lean code. Binary Goldbach is open. -/
def Sections2to6_1129 : Prop := ∃ c₀ c₈ a b c K : ℝ,
    0 < c₀ ∧ 0 < c₈ ∧ 6 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₈ ≤ (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)) ∧
          Real.exp (-(c * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|))

/-- Lemma (ii) and display (6.4) combined, with the smaller of the two constants
in the range (1.2). CONDITIONAL ON the two statements.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem sections2to6_of_pieces1129
    (hii : LemmaII_1129)
    (h64 : leaf_knapowski_display64_1129_statement) : Sections2to6_1129 := by
  obtain ⟨d₀, c₈, hd₀, hc₈, hii⟩ := hii
  obtain ⟨e₀, a, b, c, K, he₀, ha, hab, hc, h64⟩ := h64
  refine ⟨min d₀ e₀, c₈, a, b, c, K, lt_min hd₀ he₀, hc₈, ha, hab, hc, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hq hz hχ ρ₀ hre hne hf
  have hlm : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h1 : min d₀ e₀ / Real.log m ≤ d₀ / Real.log m :=
    div_le_div_of_nonneg_right (min_le_left _ _) hlm
  have h2 : min d₀ e₀ / Real.log m ≤ e₀ / Real.log m :=
    div_le_div_of_nonneg_right (min_le_right _ _) hlm
  exact ⟨hii m hm0 χ₁ χ β₁ (by linarith) hβ1 hχ₁ hq hz hχ ρ₀ hre hne hf,
    h64 m hm0 χ₁ χ β₁ hK (by linarith) hβ1 hχ₁ hq hz hχ ρ₀ hre hne hf⟩

/-- The statement of the lab lemma `leaf_knapowski_sections7to8_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Knapowski 1962 sections 7 and 8, pages 176 and 177: displays (7.1),
(7.2), (7.3), (8.1), (8.2) and the last two lines of page 177, which use
(1.4)'. Class HARD. For a real nonprincipal `χ₁` mod `m`, `m` large, with a real
zero `β₁ = 1 - δ₁`, any `X ≥ m` and any `λ ≥ c₈`: if the prime power sum of
(6.4) exceeds `exp (- c λ)` then `δ₁ log X > c₆ exp (- c₇ λ)`, display (2.1).
In the paper `X = kU` and `λ` enters these two sections only through
`exp (- c λ)` and the lower bound `λ ≥ c₈`.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_knapowski_sections7to8_1129_statement : Prop :=
    ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X

/-- Knapowski 1962 page 169 display (2.1), with its standing hypotheses.
AI wrote the Lean code. Binary Goldbach is open. -/
def Display21_1129 : Prop := ∃ c₀ c₆ c₇ K : ℝ, 0 < c₀ ∧ 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₆ * Real.exp (-(c₇ * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            (1 - β₁) * Real.log (m * (1 + |ρ₀.im|))

/-- Display (2.1) from sections 2 to 6 and sections 7 to 8.
CONDITIONAL ON the two section statements.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display21_of_sections1129
    (hA : Sections2to6_1129)
    (hB : leaf_knapowski_sections7to8_1129_statement) : Display21_1129 := by
  obtain ⟨c₀, c₈, a, b, c, K₁, hc₀, hc₈, ha, hab, hc, hA⟩ := hA
  obtain ⟨c₆, c₇, K₂, hc₆, hc₇, hB⟩ := hB c₈ a b c hc₈ ha hab hc
  refine ⟨c₀, c₆, c₇, max K₁ K₂, hc₀, hc₆, hc₇, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hq hz hχ ρ₀ hre hne hf
  obtain ⟨hl, hs⟩ := hA m hm0 χ₁ χ β₁ ((le_max_left _ _).trans hK) hβ hβ1 hχ₁ hq hz hχ
    ρ₀ hre hne hf
  have hX : (m : ℝ) ≤ m * (1 + |ρ₀.im|) :=
    le_mul_of_one_le_right (Nat.cast_nonneg m) (by linarith [abs_nonneg ρ₀.im])
  exact hB m hm0 χ₁ β₁ ((le_max_right _ _).trans hK) hβ1 hχ₁ hq hz _ _ hX hl hs

/-- The arithmetic of Knapowski pages 169 and 170: display (2.1) at a point with
real part `σ` gives the bound of display 27 in Gallagher's variables.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem core_repulsion1129 {c₆ c₇ c₁ c δ lT Lk σ : ℝ}
    (hc₇ : 0 < c₇) (hc₁ : 0 < c₁) (hδ : 0 < δ) (hlT : 0 < lT)
    (h3 : 3 * (Real.exp 1 * c₁) ≤ c₆) (hLk : Lk ≤ 3 * lT) (hδl : δ * lT < c₁)
    (h : c₆ * Real.exp (-(c₇ * ((1 - σ) * Lk))) < δ * Lk)
    (hc : c ≤ 1 / (3 * c₇)) :
    σ ≤ 1 - c / lT * Real.log (Real.exp 1 * c₁ / (δ * lT)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hc₆ : 0 < c₆ := by nlinarith
  have hLk0 : 0 < Lk := by
    have : 0 < δ * Lk := lt_trans (by positivity) h
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  have hden : 0 < δ * lT := mul_pos hδ hlT
  set A := Real.exp 1 * c₁ / (δ * lT) with hAdef
  have hA0 : 0 < A := by positivity
  have hAe : Real.exp 1 < A := by
    rw [hAdef, lt_div_iff₀ hden]
    nlinarith
  have hW : 1 < Real.log A := by
    rw [Real.lt_log_iff_exp_lt hA0]
    exact hAe
  have hAmul : A * (δ * lT) = Real.exp 1 * c₁ := div_mul_cancel₀ _ hden.ne'
  -- `A δ Lk ≤ c₆`
  have h1 : A * (δ * Lk) ≤ c₆ := by
    have : A * (δ * Lk) ≤ A * (δ * (3 * lT)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLk hδ.le) hA0.le
    nlinarith
  set x := c₇ * ((1 - σ) * Lk) with hx
  have h2 : c₆ < δ * Lk * Real.exp x := by
    have hmul := mul_lt_mul_of_pos_right h (Real.exp_pos x)
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  have h3' : A < Real.exp x := by
    have hpos : 0 < δ * Lk := mul_pos hδ hLk0
    have : A * (δ * Lk) < Real.exp x * (δ * Lk) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le
  have h4 : Real.log A < x := (Real.log_lt_iff_lt_exp hA0).2 h3'
  -- `1 - σ > 0`
  have hσ : 0 < 1 - σ := by
    by_contra hneg
    rw [not_lt] at hneg
    have : x ≤ 0 := by
      rw [hx]
      have : (1 - σ) * Lk ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hLk0.le
      nlinarith
    linarith
  have h5 : Real.log A < c₇ * ((1 - σ) * (3 * lT)) := by
    have : c₇ * ((1 - σ) * Lk) ≤ c₇ * ((1 - σ) * (3 * lT)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLk hσ.le) hc₇.le
    linarith
  have h6 : c / lT * Real.log A ≤ 1 / (3 * c₇) / lT * Real.log A := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact div_le_div_of_nonneg_right hc hlT.le
  have h7 : 1 / (3 * c₇) / lT * Real.log A < 1 - σ := by
    have hpos : 0 < 3 * c₇ * lT := by positivity
    have : 1 / (3 * c₇) / lT * Real.log A = Real.log A / (3 * c₇ * lT) := by
      field_simp
    rw [this, div_lt_iff₀ hpos]
    nlinarith
  linarith

/-- `1 + T ≤ T * T` for `T ≥ 2`, used for `m (1 + |t|) ≤ T ^ 3`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem one_add_le_sq1129 {T : ℝ} (hT : 2 ≤ T) : 1 + T ≤ T * T := by
  nlinarith

/-- Knapowski 1962 pages 169 and 170, the printed deduction of Theorem II from
display (2.1), in Gallagher's variables. Zeros of nonprincipal `L(s, ψ)` use
(2.1) directly; zeros of the principal `L` function use
`f(s, χ₁) = L(s, χ₁) L(s + δ₁, χ₀)` as in display (2.2), which costs `δ₁` and
is paid by lowering the constants; small moduli are excluded by the choice of
`c₁` and (1.4)'. Zeros with real part at most `3/4`, which the paper does not
treat, are covered by `c₂ ≤ 1/4` and (1.4)'.
CONDITIONAL ON display (2.1), (1.4)' and the Landau Page facts.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_single_modulus_of_display21_1129
    (h21 : Display21_1129)
    (hP : type_of% @page_real_zero_lower1129)
    (hS : ExceptionalRealUnique1129) :
    leaf_knapowski_single_modulus1129_statement := by
  obtain ⟨c₀, c₆, c₇, K, hc₀, hc₆, hc₇, h21⟩ := h21
  obtain ⟨c₅, hc₅, hP⟩ := hP
  obtain ⟨cS, hcS, hS⟩ := hS
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := by linarith
  -- the constant `c₁`
  obtain ⟨c₁, hc₁, h1a, h1b, h1c, h1d, h1e, h1f, h1g⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧
      c₁ ≤ cS ∧ c₁ ≤ c₆ / (3 * Real.exp 1) ∧ c₁ ≤ 1 / (6 * c₇) ∧
      c₁ ≤ c₅ * Real.log 2 / Real.exp 1 ∧ c₁ ≤ c₅ * Real.log 2 / K' ∧
      c₁ ≤ Real.log 2 / 4 := by
    refine ⟨min c₀ (min cS (min (c₆ / (3 * Real.exp 1)) (min (1 / (6 * c₇))
      (min (c₅ * Real.log 2 / Real.exp 1) (min (c₅ * Real.log 2 / K')
      (Real.log 2 / 4)))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff]
      refine ⟨hc₀, hcS, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
  have h3 : 3 * (Real.exp 1 * c₁) ≤ c₆ := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.exp 1)).1 h1c
    linarith
  have h1e' : Real.exp 1 * c₁ ≤ c₅ * Real.log 2 := by
    have := (le_div_iff₀ he).1 h1e
    linarith
  have h1f' : c₁ * K' ≤ c₅ * Real.log 2 := (le_div_iff₀ hK'0).1 h1f
  refine ⟨c₁, min (1 / (6 * c₇)) (1 / 4), hc₁, by positivity, ?_⟩
  intro T hT m hm0 χ ψ β hmT hχ hβ hβ1 hzero ρ hρ1 hρz hρT hexc
  have := hm0
  set c₂ := min (1 / (6 * c₇)) (1 / 4) with hc₂def
  have hc₂0 : 0 < c₂ := by positivity
  have hc₂a : c₂ ≤ 1 / (6 * c₇) := min_le_left _ _
  have hc₂b : c₂ ≤ 1 / 4 := min_le_right _ _
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hl2T : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  set δ := 1 - β with hδdef
  have hδ : 0 < δ := by linarith
  have hδl : δ * Real.log T < c₁ := by
    have : δ < c₁ / Real.log T := by linarith
    exact (lt_div_iff₀ hlT).1 this
  have hden : 0 < δ * Real.log T := mul_pos hδ hlT
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hm0' : (0 : ℝ) < m := by linarith
  -- (1.4)'
  have hPm : c₅ ≤ δ * m := by
    have := hP m hm0 χ β hχ hβ1 hzero
    exact (div_le_iff₀ hm0').1 this
  -- the modulus is large
  have hKm : K' < (m : ℝ) := by
    have h1 : δ * Real.log T * K' < c₅ * Real.log T :=
      (mul_lt_mul_of_pos_right hδl hK'0).trans_le
        (h1f'.trans (mul_le_mul_of_nonneg_left hl2T hc₅.le))
    have h2 : δ * K' < c₅ := by
      have : δ * K' * Real.log T < c₅ * Real.log T := by linarith
      exact lt_of_mul_lt_mul_right this hlT.le
    have h3 : δ * K' < δ * m := lt_of_lt_of_le h2 hPm
    exact lt_of_mul_lt_mul_left h3 hδ.le
  have hKm' : K ≤ (m : ℝ) := (le_max_left _ _).trans hKm.le
  have hlm : 0 < Real.log m := Real.log_pos (by linarith)
  have hlmT : Real.log m ≤ Real.log T := Real.log_le_log hm0' hmT
  set W := Real.log (Real.exp 1 * c₁ / (δ * Real.log T)) with hWdef
  have hA0 : 0 < Real.exp 1 * c₁ / (δ * Real.log T) := by positivity
  have hW1 : 1 < W := by
    rw [hWdef, Real.lt_log_iff_exp_lt hA0, lt_div_iff₀ hden]
    exact mul_lt_mul_of_pos_left hδl he
  -- the right side of display 27 is at least `3/4`
  have hWT : W ≤ Real.log T := by
    rw [hWdef]
    apply Real.log_le_log hA0
    rw [div_le_iff₀ hden]
    have h1 : c₅ * Real.log 2 ≤ c₅ * Real.log T := mul_le_mul_of_nonneg_left hl2T hc₅.le
    have h2 : c₅ ≤ δ * T := hPm.trans (mul_le_mul_of_nonneg_left hmT hδ.le)
    have h3 : c₅ * Real.log T ≤ δ * T * Real.log T :=
      mul_le_mul_of_nonneg_right h2 hlT.le
    have h4 : T * (δ * Real.log T) = δ * T * Real.log T := by ring
    linarith
  have htriv : c₂ / Real.log T * W ≤ 1 / 4 := by
    have h1 : c₂ / Real.log T * W ≤ c₂ / Real.log T * Real.log T :=
      mul_le_mul_of_nonneg_left hWT (by positivity)
    rw [div_mul_cancel₀ _ hlT.ne'] at h1
    linarith
  by_cases hlow : ρ.re ≤ 3 / 4
  · linarith
  rw [not_le] at hlow
  -- hypotheses of display (2.1)
  have hβ0 : 1 - c₀ / Real.log m < β := by
    have h1 : c₁ / Real.log T ≤ c₀ / Real.log T :=
      div_le_div_of_nonneg_right h1a hlT.le
    have h2 : c₀ / Real.log T ≤ c₀ / Real.log m :=
      div_le_div_of_nonneg_left hc₀.le hlm hlmT
    linarith
  have hβS : 1 - cS / Real.log m < β := by
    have h1 : c₁ / Real.log T ≤ cS / Real.log T :=
      div_le_div_of_nonneg_right h1b hlT.le
    have h2 : cS / Real.log T ≤ cS / Real.log m :=
      div_le_div_of_nonneg_left hcS.le hlm hlmT
    linarith
  obtain ⟨hquad, huniq⟩ := hS m hm0 χ ψ β hχ hβS hβ1 hzero
  -- `log (m (1 + |γ|)) ≤ 3 log T`
  have hLk : Real.log (m * (1 + |ρ.im|)) ≤ 3 * Real.log T := by
    have hpos : (0 : ℝ) < m * (1 + |ρ.im|) :=
      mul_pos hm0' (by linarith [abs_nonneg ρ.im])
    have hle : (m : ℝ) * (1 + |ρ.im|) ≤ T ^ 3 := by
      have h1 : (m : ℝ) * (1 + |ρ.im|) ≤ T * (1 + T) :=
        mul_le_mul hmT (by linarith) (by linarith [abs_nonneg ρ.im]) (by linarith)
      have h2 : 1 + T ≤ T * T := one_add_le_sq1129 hT
      have h3 : T * (1 + T) ≤ T * (T * T) := mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : T ^ 3 = T * (T * T) := by ring
      linarith
    have := Real.log_le_log hpos hle
    rw [Real.log_pow] at this
    simpa using this
  have hδ4 : δ < 1 / 4 := by
    have h1 : δ * Real.log T < 1 / 4 * Real.log T := by linarith
    exact lt_of_mul_lt_mul_right h1 hlT.le
  by_cases hψ : ψ = 1
  · -- principal character: the zero `ρ - δ` of `f(s, χ)`, display (2.2)
    subst hψ
    have hne : ρ - ((δ : ℝ) : ℂ) ≠ (β : ℂ) := by
      intro h
      apply hρ1
      have : ρ = (β : ℂ) + ((δ : ℝ) : ℂ) := by rw [← h]; ring
      rw [this, hδdef]
      push_cast
      ring
    have hf : χ.LFunction (ρ - ((δ : ℝ) : ℂ)) *
        (χ * χ).LFunction (ρ - ((δ : ℝ) : ℂ) + ((1 - β : ℝ) : ℂ)) = 0 := by
      rw [hquad, sub_add_cancel, hρz, mul_zero]
    have hre : (ρ - ((δ : ℝ) : ℂ)).re = ρ.re - δ := by simp
    have him : (ρ - ((δ : ℝ) : ℂ)).im = ρ.im := by simp
    have key := h21 m hm0 χ χ β hKm' hβ0 hβ1 hχ hquad hzero hχ (ρ - ((δ : ℝ) : ℂ))
      (by rw [hre]; linarith) hne hf
    rw [hre, him] at key
    have hcore := core_repulsion1129 (c := 1 / (3 * c₇)) hc₇ hc₁ hδ hlT h3 hLk hδl key
      le_rfl
    rw [← hWdef] at hcore
    -- pay for `δ`
    have hδW : δ ≤ 1 / (6 * c₇) / Real.log T * W := by
      have h1 : δ ≤ c₁ / Real.log T := by
        rw [le_div_iff₀ hlT]; exact hδl.le
      have h2 : c₁ / Real.log T ≤ 1 / (6 * c₇) / Real.log T :=
        div_le_div_of_nonneg_right h1d hlT.le
      have h3 : 1 / (6 * c₇) / Real.log T ≤ 1 / (6 * c₇) / Real.log T * W :=
        le_mul_of_one_le_right (by positivity) hW1.le
      linarith
    have hsplit : 1 / (3 * c₇) / Real.log T * W =
        1 / (6 * c₇) / Real.log T * W + 1 / (6 * c₇) / Real.log T * W := by
      field_simp
      ring
    have hc₂W : c₂ / Real.log T * W ≤ 1 / (6 * c₇) / Real.log T * W :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc₂a hlT.le) (by linarith)
    linarith
  · -- nonprincipal character: display (2.1) at `ρ` itself
    have hne : ρ ≠ (β : ℂ) := by
      intro h
      have hψχ : ψ ≠ χ := fun h' => hexc ⟨h', h⟩
      exact huniq hψχ (h ▸ hρz)
    have hf : ψ.LFunction ρ * (ψ * χ).LFunction (ρ + ((1 - β : ℝ) : ℂ)) = 0 := by
      rw [hρz, zero_mul]
    have key := h21 m hm0 χ ψ β hKm' hβ0 hβ1 hχ hquad hzero hψ ρ (by linarith) hne hf
    have hc : c₂ ≤ 1 / (3 * c₇) := by
      have : 1 / (6 * c₇) ≤ 1 / (3 * c₇) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      linarith
    have hcore := core_repulsion1129 hc₇ hc₁ hδ hlT h3 hLk hδl key hc
    rw [← hWdef] at hcore
    exact hcore

/-- The parent LEAF statement from the three open pieces of the printed proof,
taken as hypotheses: the pieces are sufficient. The other inputs, (1.4)' and the
Landau Page facts, are proved above.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_single_modulus_of_pieces1129
    (hprin : leaf_principal_zero_free1129_statement)
    (h64 : leaf_knapowski_display64_1129_statement)
    (hB : leaf_knapowski_sections7to8_1129_statement) :
    leaf_knapowski_single_modulus1129_statement :=
  knapowski_single_modulus_of_display21_1129
    (display21_of_sections1129
      (sections2to6_of_pieces1129 (lemma_ii_of_principal1129 hprin) h64) hB)
    page_real_zero_lower1129 exceptional_real_unique1129

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

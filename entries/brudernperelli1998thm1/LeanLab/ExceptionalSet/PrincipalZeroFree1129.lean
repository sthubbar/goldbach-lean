module

public import LeanLab.ExceptionalSet.KnapowskiSplit1129
public import LeanLab.Linnik.ExplicitFormula.Page

/-!
# The zero free region of the principal `L` function mod `m`

Burst fable-20261129, CLOUD S2, step principal_zero_free-p4. AI wrote the Lean
code. Binary Goldbach is OPEN; nothing here changes that, and nothing here is
new mathematics.

Source: S. Knapowski, On Linnik's theorem concerning exceptional L-zeros,
Publ. Math. Debrecen 9 (1962) 168 to 178, page 171 lemma (ii), cited there to
Prachar, Primzahlverteilung, page 130 Satz 6.9.

* `principal_zero_free1129`, PROVED: the statement of the LEAF
  `KnapowskiSplit1129.leaf_principal_zero_free1129`. For `m ≥ 2`,
  `L(s, χ₀ mod m) = ζ(s) ∏_{p ∣ m} (1 - p^(-s))` for `s ≠ 1`
  (Mathlib `LFunctionTrivChar_eq_mul_riemannZeta`); a zero of an Euler factor
  has real part `0`, and a zero of `ζ` is outside the lab box `page_zeta_box`.
* `knapowski_single_modulus_of_two1129`, PROVED: the statement of
  `DeuringHeilbronnSplit1129.leaf_knapowski_single_modulus1129`, CONDITIONAL ON
  the two HARD LEAFs `leaf_knapowski_display64_1129` and
  `leaf_knapowski_sections7to8_1129` of the parent file, taken as hypotheses.

Every statement in this file is proved; no axiom and no new definition.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129

open Real DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129 (leaf_knapowski_single_modulus1129_statement)

/-- A zero of the Euler factor `1 - p^(-s)`, `p ≥ 2`, has real part `0`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem euler_factor_zero_re1129 {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (h : (1 : ℂ) - (p : ℂ) ^ (-s) = 0) : s.re = 0 := by
  have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
  have h2 : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re :=
    Complex.norm_natCast_cpow_of_pos (by omega) _
  rw [h1, norm_one, Complex.neg_re] at h2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Real.one_lt_rpow hp1 (by linarith : 0 < -s.re)
    linarith
  · have := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith : -s.re < 0)
    linarith

/-- Knapowski 1962 page 171 lemma (ii), the principal character part, cited
there to Prachar Satz 6.9: every zero `ρ ≠ 1` of the `L` function of the
principal character mod `m ≥ 2` has `Re ρ ≤ 1 - c / log (m (1 + |Im ρ|))`.
PROVED; this is the statement of the parent LEAF
`leaf_principal_zero_free1129`. From Mathlib's
`LFunctionTrivChar_eq_mul_riemannZeta` and the lab's `page_zeta_box`, with
`c = min b (log 2)`, `b` the constant of the zeta box.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem principal_zero_free1129 : leaf_principal_zero_free1129_statement := by
  obtain ⟨b, hb, hbox⟩ := page_zeta_box
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min b (Real.log 2), lt_min hb hl2, ?_⟩
  intro m hm0 hm2 ρ hρ1 hz
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have habs : 0 ≤ |ρ.im| := abs_nonneg _
  set X : ℝ := m * (1 + |ρ.im|) with hX
  have hX2 : 2 ≤ X := by nlinarith
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlX0 : 0 < Real.log X := lt_of_lt_of_le hl2 hlX
  have h := LFunctionTrivChar_eq_mul_riemannZeta (N := m) hρ1
  rw [LFunctionTrivChar] at h
  rw [h] at hz
  rcases mul_eq_zero.1 hz with hprod | hzeta
  · -- a zero of an Euler factor: real part `0`
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.1 hprod
    have hre : ρ.re = 0 :=
      euler_factor_zero_re1129 (Nat.prime_of_mem_primeFactors hp).two_le hp0
    have : min b (Real.log 2) / Real.log X ≤ 1 :=
      (div_le_one hlX0).2 ((min_le_right _ _).trans hlX)
    rw [hre]; linarith
  · -- a zero of `ζ`: outside the box of height `T = max 2 |Im ρ|`
    set T : ℝ := max 2 |ρ.im| with hT
    have hT2 : 2 ≤ T := le_max_left _ _
    have hTX : T ≤ X := max_le hX2 (by nlinarith)
    have hlT0 : 0 < Real.log T := Real.log_pos (by linarith)
    have hlTX : Real.log T ≤ Real.log X := Real.log_le_log (by linarith) hTX
    have hlt : ρ.re < 1 - b / Real.log T := by
      by_contra hcon
      exact hbox hT2 ρ (not_lt.1 hcon) (le_max_right _ _) hzeta
    have h1 : min b (Real.log 2) / Real.log X ≤ b / Real.log X :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlX0.le
    have h2 : b / Real.log X ≤ b / Real.log T :=
      div_le_div_of_nonneg_left hb.le hlT0 hlTX
    linarith

/-- The statement of the LEAF `leaf_knapowski_single_modulus1129`, Knapowski
1962 Theorem II page 168 in Gallagher's variables, CONDITIONAL ON the two HARD
LEAFs of `KnapowskiSplit1129` only: display (6.4) page 175 and sections 7 to 8
pages 176 to 177. The third piece, the principal zero free region, is
`principal_zero_free1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_single_modulus_of_two1129
    (h64 : leaf_knapowski_display64_1129_statement)
    (hB : leaf_knapowski_sections7to8_1129_statement) :
    leaf_knapowski_single_modulus1129_statement :=
  knapowski_single_modulus_of_pieces1129 principal_zero_free1129 h64 hB

end LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129

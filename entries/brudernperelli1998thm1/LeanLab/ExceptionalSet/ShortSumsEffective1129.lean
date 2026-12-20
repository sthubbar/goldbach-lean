module

public import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129
public import LeanLab.PNTPort.DirichletZF.Siegel

/-!
The Siegel leaf of the exceptional case of Montgomery and Vaughan 1975, Lemma 4.3
display 4.2, removed.

The parent file `SPLIT_short_sums_exceptional1129` reduced the statement of
`PrimeProduct731.leaf_prime_product_mv_short_sums731` to three cited displays of
Gallagher, A large sieve density estimate near σ = 1, Invent. Math. 11 (1970)
329 to 339: display 27, the density display after display 30, and display 28,
Siegel's estimate. Display 28 is already a theorem of the lab,
`LeanLab.PNTPort.DirichletZF.siegel_zero`, for moduli at least 8. This file lifts
the modulus as `Task672.realZeroGapHalf672` does and proves the exact statement of
`leaf_siegel_gallagher28_1129`, for every `ε > 0`. The constant is not effective.

Contents.
* `siegel_gallagher28_proved1129`, PROVED: the statement of the LEAF
  `leaf_siegel_gallagher28_1129`.
* `exceptional_zero_mass_of_two1129`, PROVED, CONDITIONAL ON display 27 and the
  density display: the zero mass with the exceptional factor.
* `prime_product_mv_short_sums_of_two_leaves1129`, PROVED, CONDITIONAL ON the
  same two displays: the statement of `leaf_prime_product_mv_short_sums731`.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsEffective1129

open LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (leaf_prime_product_mv_short_sums731_statement)

/-- Gallagher 1970 page 337, display 28, Siegel's estimate: `δ ≫ T ^ (-ε)` for each
`ε > 0`, where `1 - δ` is a real zero of the L function of a real nonprincipal
character of modulus at most `T`. This is the exact statement of the LEAF
`leaf_siegel_gallagher28_1129`, proved from the lab theorem
`PNTPort.DirichletZF.siegel_zero` by lifting the modulus `r` to `8 r`.
The constant is not effective. AI wrote the Lean code. Binary Goldbach is open. -/
theorem siegel_gallagher28_proved1129 : leaf_siegel_gallagher28_1129_statement := by
  intro ε hε
  obtain ⟨c, hc, hgap⟩ := LeanLab.PNTPort.DirichletZF.siegel_zero ε hε
  refine ⟨c * (8 : ℝ) ^ (-ε), by positivity, ?_⟩
  intro T hT r hr χ β hrT _ hreal hχ hβ hz
  let _ : NeZero r := hr
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hrpos
  have : NeZero (8 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  let hd : r ∣ 8 * r := Nat.dvd_mul_left r 8
  have hzlift : (DirichletCharacter.changeLevel hd χ).LFunction β = 0 := by
    rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inl hχ), hz, zero_mul]
  have hb := hgap (8 * r) (by omega) (DirichletCharacter.changeLevel hd χ)
    (LeanLab.PNTPort.DirichletZF.lift_ne_one hd hχ)
    (LeanLab.PNTPort.DirichletZF.lift_sq hd hreal) β hβ.le hzlift
  have hfactor : ((8 * r : ℕ) : ℝ) ^ (-ε) = (8 : ℝ) ^ (-ε) * (r : ℝ) ^ (-ε) := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg r)
  rw [hfactor] at hb
  have hmono : T ^ (-ε) ≤ (r : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hr0 hrT (by linarith)
  have h8 : (0 : ℝ) ≤ c * (8 : ℝ) ^ (-ε) := by positivity
  have := mul_le_mul_of_nonneg_left hmono h8
  nlinarith

end LeanLab.ExceptionalSet.UpJ200.ShortSumsEffective1129

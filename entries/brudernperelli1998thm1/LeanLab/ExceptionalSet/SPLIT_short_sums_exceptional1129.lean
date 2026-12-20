module

public import Mathlib
public import LeanLab.ExceptionalSet.SPLIT_leaf_prime_product_mv_short731
public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_log_weight
public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_window_partition
public import LeanLab.Linnik.ExplicitFormula.Assembly

/-!
The exceptional case of Montgomery and Vaughan 1975, Lemma 4.3 display 4.2,
pages 357 and 358, split into cited leaves.
Source P0015, Acta Arith. 27 (1975) 353 to 370, quoting
Gallagher, A large sieve density estimate near σ = 1,
Invent. Math. 11 (1970) 329 to 339, Theorem 7 and displays 26, 27, 28, 30.

Contents.
* `exceptional_prime_window1129`, PROVED: the window bound per character with
  one real zero removed.
* `leaf_deuring_heilbronn_gallagher27_1129`, LEAF HARD: Gallagher display 27.
* `leaf_zero_sum_width_gallagher30_1129`, PROVED: the density display after
  display 30 with explicit width.
* `leaf_siegel_gallagher28_1129`, PROVED: Siegel's estimate, display 28.
* `exceptional_zero_mass_of1129`, PROVED, CONDITIONAL ON the three displays:
  the zero mass with the exceptional factor, Gallagher page 338 last display.
* `prime_product_mv_short_sums_of_zero_mass1129`, PROVED assembly,
  CONDITIONAL ON the zero mass statement.
* `prime_product_mv_short_sums_of_leaves1129`, PROVED, CONDITIONAL ON the three
  displays: the statement of `leaf_prime_product_mv_short_sums731`.
* `prime_product_mv_short_sums1129`, the same statement from the three LEAFs.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731 leaf_prime_product_mv_short_sums731_statement)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula

/-- Montgomery and Vaughan 1975 page 357, display 4.2 in the exceptional case, and
Gallagher 1970 page 337, the individual short interval bound before display 30,
"the sum on the right is over non-exceptional zeros". For a single primitive
character the prime sum, with the principal term subtracted and the term of one
real zero `γ` of the character of modulus `r` added, is bounded over every
interval `l < n ≤ u` by its zero weight with that zero removed, plus a remainder.
This is the analogue of `AbsentSelected732.leaf_absent_prime_window` with a zero
removed. AI wrote the Lean code. Binary Goldbach is open. -/
theorem exceptional_prime_window1129 : ∃ C θ₀ : ℝ, 0 ≤ C ∧ 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 2 ≤ X ^ θ →
      let N := ⌈X⌉₊
      let P := X ^ θ
      let Q := (N : ℝ) ^ θ
      ∀ k < ⌊P⌋₊, ∀ χ : DirichletCharacter ℂ (k + 1), χ.IsPrimitive →
        ∀ (r : ℕ) (γ : ℝ), 0 < γ → γ < 1 →
          ∀ l u : ℕ, l ≤ u → u ≤ N →
            ‖∑ n ∈ Ioc l u, corrCoef χ r γ n * (Real.log n : ℂ)‖ ≤
              C * (asmZ k χ r γ N Q + Q⁻¹ ^ 3) * ((u : ℝ) - l + X / P) := by
  classical
  obtain ⟨C, θ₁, hC, hθ₁, hwindow⟩ := window_corr_bound
  refine ⟨8 * C, min θ₁ (1 / 2), by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  have hθhalf : θ ≤ 1 / 2 := hθ₀.le.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := hwindow θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max 16 N₀, ?_⟩
  intro X hX hP N P Q k hk χ hχ r γ hγ0 hγ1 l u hlu hu
  have hγ : k + 1 = r ∧ χ.LFunction (γ : ℂ) = 0 → 0 < γ ∧ γ < 1 := fun _ => ⟨hγ0, hγ1⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hXP : 0 < P := by linarith
  have hXN : X ≤ (N : ℝ) := Nat.le_ceil _
  have hN : N₀ ≤ N := by exact_mod_cast (le_max_right (16 : ℝ) (N₀ : ℝ)).trans (hX.trans hXN)
  have hN0' : (0 : ℝ) < N := hX0.trans_le hXN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN2X : (N : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one hX0.le]
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hQ : 0 < Q := hXP.trans_le hPQ
  have hkQ : k < ⌊Q⌋₊ := hk.trans_le (Nat.floor_le_floor hPQ)
  have hQsqrt : Q ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hθhalf
  have hN16 : (16 : ℝ) ≤ N := hX16.trans hXN
  have hsqrt : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hN16
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hsq := Real.mul_self_sqrt hN0'.le
  let H : ℕ := ⌊(N : ℝ) / (2 * Q)⌋₊
  have hNH : (2 : ℝ) ≤ (N : ℝ) / (2 * Q) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Q)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (Real.sqrt_nonneg N)]
  have hH2 : 2 ≤ H := Nat.le_floor hNH
  have hH0 : 0 < H := by omega
  have hHr : (N : ℝ) / Q ≤ 4 * (H : ℝ) := by
    have hfloor := Nat.lt_floor_add_one ((N : ℝ) / (2 * Q))
    have htwo : (N : ℝ) / Q = 2 * ((N : ℝ) / (2 * Q)) := by ring
    have hH2r : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    change (N : ℝ) / (2 * Q) < (H : ℝ) + 1 at hfloor
    linarith
  have hHle : (H : ℝ) ≤ X / P := by
    refine (Nat.floor_le (by positivity)).trans ?_
    calc (N : ℝ) / (2 * Q) ≤ (2 * X) / (2 * Q) :=
          div_le_div_of_nonneg_right hN2X (by positivity)
      _ = X / Q := by ring
      _ ≤ X / P := div_le_div_of_nonneg_left hX0.le hXP hPQ
  let W := asmZ k χ r γ N Q + Q⁻¹ ^ 3
  have hW : 0 ≤ W := by
    have hY : (0 : ℝ) < (N : ℝ) / Q ^ 8 := by positivity
    have := asmZ_nonneg k χ r γ hγ hY
    exact add_nonneg this (by positivity)
  let f : ℕ → ℂ := fun n => corrCoef χ r γ n * (Real.log n : ℂ)
  have hshort : ∀ l u : ℕ, l ≤ u → u ≤ N → u - l ≤ H →
      ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * H := by
    intro l u hlu hu hlen
    let M := C * ((N : ℝ) / Q) / Real.log N * W
    have hM : ∀ v ∈ Icc l u, ‖∑ n ∈ Ioc l v, corrCoef χ r γ n‖ ≤ M := by
      intro v hv
      obtain ⟨hlv, hvu⟩ := mem_Icc.mp hv
      have hvN : v ≤ 2 * N + 2 := by omega
      have hlen' : v - l ≤ H := by omega
      have hvLen : (v : ℝ) - l ≤ (N : ℝ) / (2 * Q) := by
        have hvNat : ((v - l : ℕ) : ℝ) ≤ H := by exact_mod_cast hlen'
        rw [Nat.cast_sub hlv] at hvNat
        exact hvNat.trans (Nat.floor_le (by positivity))
      simpa only [M, W, asmZ] using
        hN₀ N hN k hkQ χ hχ r γ hγ v l hlv hvN hvLen
    have hM0 : 0 ≤ M := by
      dsimp [M]
      positivity
    have hlog : Real.log u ≤ Real.log N := by
      cases u with
      | zero => simpa using hlogN.le
      | succ u => exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    calc ‖∑ n ∈ Ioc l u, f n‖ ≤ 2 * M * Real.log u := leaf_absent_log_weight _ hlu hM
      _ ≤ 2 * M * Real.log N := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (2 * C * W) * ((N : ℝ) / Q) := by dsimp [M]; field_simp
      _ ≤ (2 * C * W) * (4 * (H : ℝ)) := mul_le_mul_of_nonneg_left hHr (by positivity)
      _ = (8 * C * W) * H := by ring
  calc ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * ((u : ℝ) - l + H) :=
        leaf_absent_window_partition f hH0 (by positivity) hshort hlu hu
    _ ≤ (8 * C * W) * ((u : ℝ) - l + X / P) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (8 * C) * W * ((u : ℝ) - l + X / P) := by ring

/-- The statement of the lab lemma `leaf_deuring_heilbronn_gallagher27_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Gallagher 1970 page 336, displays 26 and 27, the quantitative Deuring
Heilbronn repulsion, used in Montgomery and Vaughan 1975 page 357. Class HARD.
Display 26: at most one primitive L function of modulus at most `T` has a zero
with `σ > 1 - c₁ / log T`, `|t| ≤ T`, and the exceptional zero `1 - δ` is real,
simple and unique. Display 27: the zero free region widens to
`σ > 1 - (c₂ / log T) log (e c₁ / (δ log T))`, `|t| ≤ T`, with `1 - δ` still the
only exception. Here `δ = 1 - β`. Display 27 was checked on the page image.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_deuring_heilbronn_gallagher27_1129_statement : Prop :=
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ.IsPrimitive → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        mult χ (β : ℂ) = 1 ∧
        ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q), (q : ℝ) ≤ T →
          ψ.IsPrimitive → ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
            ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) →
            ρ.re ≤ 1 - c₂ / Real.log T *
              Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T))

/-- The statement of the lab lemma `leaf_zero_sum_width_gallagher30_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Gallagher 1970 page 338, the display after display 30. Class MEDIUM.
"Using Theorem 6, and assuming `T ^ c ≤ x ^ (1/2)`", the triple sum of
`x ^ (ρ.re - 1)` over zeros of primitive characters of conductor at most `Q` and
height at most `T`, all with real part at most `1 - η`, is `≪ x ^ (-η / 2)`.
Here the height is `Q ^ 10` and the base is `N / Q ^ 8` as in `asmZ`, `Q = N ^ θ`,
and small `θ` gives the condition on `T`. It is the density layer
`zero_sum_density_layer` with the width `η` explicit. Checked on the page image.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_zero_sum_width_gallagher30_1129_statement : Prop :=
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ η : ℝ, 0 < η →
      ∀ S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ,
        (∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ ((N : ℝ) ^ θ) ^ 10 ∧ ρ.re ≤ 1 - η) →
        ∑ k ∈ range ⌊(N : ℝ) ^ θ⌋₊,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
            ∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * ((N : ℝ) / ((N : ℝ) ^ θ) ^ 8) ^ (ρ.re - 1)
          ≤ C * Real.exp (-c * η * Real.log N)

/-- The statement of the lab lemma `leaf_siegel_gallagher28_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Gallagher 1970 page 337, display 28, Siegel's estimate, quoted there
from Davenport, Multiplicative number theory, section 21. Class HARD.
`δ ≫ T ^ (-ε)` for each `ε > 0`, where `1 - δ` is a real zero of the L function
of a real primitive character of modulus at most `T`. The constant is not effective.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_siegel_gallagher28_1129_statement : Prop :=
    ∀ (ε : ℝ) (hε : 0 < ε),
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 1 ≤ T →
      ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        (r : ℝ) ≤ T → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → β < 1 →
        χ.LFunction (β : ℂ) = 0 → c * T ^ (-ε) ≤ 1 - β

/-- Gallagher 1970 page 338, last display: the step from
`exp (-c₄ (log x / log Q) log (c₅ / (δ log Q)))` to `δ log Q` times
`exp (-a log x / log Q)`. Here `K` is `c₄ log x / log Q`, `Λ` is the logarithm of
display 27, `δ` is `1 - β`, `LT` is `log T` and `LP` is `log P`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem repulsion_main_term1129 {CD c₁ K Λ δ LT LP : ℝ} (hCD : 0 ≤ CD) (hc₁ : 0 < c₁)
    (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)
    (hexpΛ : Real.exp (-Λ) = δ * LT / (Real.exp 1 * c₁))
    (hδT : δ * LT ≤ 20 * (δ * LP)) :
    CD * Real.exp (-(K * Λ)) ≤ 20 * CD / c₁ * (δ * LP) * Real.exp (-K) := by
  have hE0 : 0 < Real.exp (-K) := Real.exp_pos _
  have h1 : Real.exp (-(K * Λ)) ≤ Real.exp (-Λ) * Real.exp 1 * Real.exp (-K) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hΛ)]
  have h2 : Real.exp (-Λ) * Real.exp 1 = δ * LT / c₁ := by
    rw [hexpΛ]
    have := (Real.exp_pos 1).ne'
    field_simp
  have h3 : δ * LT / c₁ ≤ 20 * (δ * LP) / c₁ := div_le_div_of_nonneg_right hδT hc₁.le
  calc CD * Real.exp (-(K * Λ))
      ≤ CD * (Real.exp (-Λ) * Real.exp 1 * Real.exp (-K)) := mul_le_mul_of_nonneg_left h1 hCD
    _ = CD * (δ * LT / c₁ * Real.exp (-K)) := by rw [h2]
    _ ≤ CD * (20 * (δ * LP) / c₁ * Real.exp (-K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hE0.le) hCD
    _ = 20 * CD / c₁ * (δ * LP) * Real.exp (-K) := by ring

/-- Gallagher 1970 page 338, last display, the remainder: `Q⁻¹` is absorbed into
`δ log Q` times `exp (-a log x / log Q)` "by (28)", Siegel's estimate, here with
exponent one half and `P ≤ Q ≤ 2 P` large. Here `δ` is `1 - β` and `κ` is
`a log x / log Q`. AI wrote the Lean code. Binary Goldbach is open. -/
theorem siegel_remainder1129 {P Q cS δ κ : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQP : Q ≤ 2 * P)
    (hcS : 0 < cS) (hs : cS * P ^ (-(1 / 2 : ℝ)) ≤ δ)
    (hKQ : 2 * Real.exp (2 * κ) / (Real.log 2) ^ 2 ≤ Q) :
    2 * Q⁻¹ ≤ 2 / cS * (δ * Real.log P) * Real.exp (-κ) := by
  have hP0 : 0 < P := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2P : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-κ) := ⟨_, rfl⟩
  rw [← hEdef]
  have hE0 : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = P ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  rw [← hsdef] at hs
  have hs0 : 0 < s := by rw [hsdef]; exact Real.rpow_pos_of_pos hP0 _
  have hss : s * s = P⁻¹ := by
    rw [hsdef, ← Real.rpow_add hP0]
    norm_num
    exact Real.rpow_neg_one P
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hs
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.log 2 * E := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; positivity
  have hEE : Real.exp (2 * κ) * (E * E) = 1 := by
    rw [hEdef, ← Real.exp_add, ← Real.exp_add]
    have : 2 * κ + (-κ + -κ) = 0 := by ring
    rw [this, Real.exp_zero]
  have hKt : 2 * Real.exp (2 * κ) / (Real.log 2) ^ 2 * (t * t) = 2 := by
    rw [htdef]
    have hl := hlog2.ne'
    have e : 2 * Real.exp (2 * κ) / (Real.log 2) ^ 2 * (Real.log 2 * E * (Real.log 2 * E)) =
        2 * (Real.exp (2 * κ) * (E * E)) := by
      field_simp
    rw [e, hEE, mul_one]
  have h2 : (2 : ℝ) ≤ Q * (t * t) := by
    rw [← hKt]
    exact mul_le_mul_of_nonneg_right hKQ (by positivity)
  have hPinv : P⁻¹ ≤ t * t := by
    rw [inv_le_iff_one_le_mul₀ hP0]
    nlinarith [mul_le_mul_of_nonneg_right hQP (by positivity : (0:ℝ) ≤ t * t)]
  have hst : s ≤ t := by
    by_contra! hlt
    nlinarith [mul_lt_mul'' hlt hlt ht0.le ht0.le]
  have hsS : s ≤ δ / cS := (le_div_iff₀ hcS).2 (by linarith)
  have hQinv : Q⁻¹ ≤ P⁻¹ := inv_anti₀ hP0 hPQ
  have h1 : s * s ≤ δ / cS * t := mul_le_mul hsS hst hs0.le (by positivity)
  have h3 : δ / cS * t ≤ δ / cS * (Real.log P * E) := by
    rw [htdef]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right hlog2P hE0.le
  calc 2 * Q⁻¹ ≤ 2 * (δ / cS * (Real.log P * E)) := by linarith
    _ = 2 / cS * (δ * Real.log P) * E := by ring

/-- Gallagher 1970 page 338, the estimate of the parentheses on the right of
display 30 when there is an exceptional zero, the last display of the proof of
Theorem 7, used in Montgomery and Vaughan 1975 page 357 Lemma 4.3 display 4.2.
The sum over the non-exceptional zeros of all primitive characters of conductor
at most `P`, plus the remainder, is at most a constant times `δ log Q` times
`exp (-a log x / log Q)`; the source has the square of `δ log Q`, and the first
power is what display 4.2 needs. Here `δ = 1 - β`, the height is `Q ^ 10` and the
base is `N / Q ^ 8` as in `asmZ`, and `P ≤ Q ≤ 2 P`.
CONDITIONAL ON display 27 `hDH`, the density display after display 30 `hdens`,
and Siegel's estimate display 28 `hsieg`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem exceptional_zero_mass_of1129
    (hDH : leaf_deuring_heilbronn_gallagher27_1129_statement)
    (hdens : leaf_zero_sum_width_gallagher30_1129_statement)
    (hsieg : leaf_siegel_gallagher28_1129_statement) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ → (N : ℝ) ^ θ ≤ 2 * P →
        ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
          (r : ℝ) ≤ P → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
          1 - b / Real.log P ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          let Q := (N : ℝ) ^ θ
          ∑ k ∈ range ⌊P⌋₊,
            ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
              (asmZ k ψ r β N Q + Q⁻¹ ^ 3) ≤
            C * ((1 - β) * Real.log P) * Real.exp (-c / θ) := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hDH⟩ := hDH
  obtain ⟨cD, CD, θD, hcD, hCD, hθD, hdens⟩ := hdens
  obtain ⟨cS, hcS, hsieg⟩ := hsieg (1 / 2) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (c₁ / 40) (Real.log 2 / 2), lt_min (by positivity) (by positivity),
    fun b hb hbb₀' => ?_⟩
  have hbb₀ : b ≤ c₁ / 40 := hbb₀'.trans (min_le_left _ _)
  have hblog : b ≤ Real.log 2 / 2 := hbb₀'.trans (min_le_right _ _)
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ, c' = cD * c₂ / 10 := ⟨_, rfl⟩
  have hc' : 0 < c' := by rw [hc'def]; positivity
  refine ⟨c', 20 * CD / c₁ + 2 / cS, min (min θD (1 / 11)) c', hc',
    by positivity, lt_min (lt_min hθD (by norm_num)) hc', ?_⟩
  intro θ hθ hθ₀
  have hθD' : θ ≤ θD := hθ₀.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ11 : θ ≤ 1 / 11 := hθ₀.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθc : θ ≤ c' := hθ₀.le.trans (min_le_right _ _)
  obtain ⟨N₁, hN₁⟩ := hdens θ hθ hθD'
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * Real.exp (2 * (c' / θ)) / (Real.log 2) ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKdef]; positivity
  refine ⟨max N₁ (max 2 ⌈K ^ (1 / θ)⌉₊), ?_⟩
  intro N hN P hP hPQ hQP r hrz χ β hrP hp hχ2 hne hβcut hβ1 hzero Q
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2n : 2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2n
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlog2P : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hKQ : K ≤ Q := by
    have hn : ⌈K ^ (1 / θ)⌉₊ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have h1 : K ^ (1 / θ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le _) h1 hθ.le
    rwa [← Real.rpow_mul hK0.le, one_div_mul_cancel hθ.ne', Real.rpow_one] at h2
  -- the height and its logarithm
  have hT : (2 : ℝ) ≤ Q ^ 10 := hQ.trans (le_self_pow₀ hQ1 (by norm_num))
  have hlogQ : Real.log Q = θ * Real.log N := Real.log_rpow hN0 θ
  have hlogT : Real.log (Q ^ 10) = 10 * Real.log Q := by
    rw [Real.log_pow]; norm_num
  have hlogQ0 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogT0 : 0 < Real.log (Q ^ 10) := by rw [hlogT]; positivity
  have hlogQP : Real.log Q ≤ 2 * Real.log P := by
    have h := Real.log_le_log hQ0 hQP
    rw [Real.log_mul (by norm_num) hP0.ne'] at h
    linarith
  have hδ0 : 0 < 1 - β := by linarith
  have hδP : (1 - β) * Real.log P ≤ b := by
    have h : 1 - β ≤ b / Real.log P := by linarith
    exact (le_div_iff₀ hlogP).1 h
  have hβ0 : 0 < β := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2P hδ0.le]
  have hδT : (1 - β) * Real.log (Q ^ 10) ≤ 20 * ((1 - β) * Real.log P) := by
    rw [hlogT]
    nlinarith [mul_le_mul_of_nonneg_left hlogQP hδ0.le]
  have hδT' : (1 - β) * Real.log (Q ^ 10) ≤ c₁ / 2 := by linarith
  have hδTpos : 0 < (1 - β) * Real.log (Q ^ 10) := by positivity
  have hrT : (r : ℝ) ≤ Q ^ 10 :=
    (hrP.trans hPQ).trans (le_self_pow₀ hQ1 (by norm_num))
  have hstrict : 1 - c₁ / Real.log (Q ^ 10) < β := by
    have h : 1 - β < c₁ / Real.log (Q ^ 10) := (lt_div_iff₀ hlogT0).2 (by linarith)
    linarith
  obtain ⟨hsimple, hrep⟩ := hDH (Q ^ 10) hT r hrz χ β hrT hp hne hstrict hβ1 hzero
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ,
      Λ = Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log (Q ^ 10))) := ⟨_, rfl⟩
  have hargpos : 0 < Real.exp 1 * c₁ / ((1 - β) * Real.log (Q ^ 10)) := by positivity
  have hΛ : 1 ≤ Λ := by
    rw [hΛdef, Real.le_log_iff_exp_le hargpos, le_div_iff₀ hδTpos]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = c₂ / Real.log (Q ^ 10) * Λ := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  -- the base
  let Y := (N : ℝ) / Q ^ 8
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hQ11 : Q ^ 11 ≤ (N : ℝ) := by
    dsimp [Q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    calc (N : ℝ) ^ (θ * (11 : ℕ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          norm_num
          linarith
      _ = (N : ℝ) := Real.rpow_one _
  have hY : Q ^ 3 ≤ Y := by
    apply (le_div_iff₀ (by positivity : 0 < Q ^ 8)).2
    simpa only [← pow_add] using hQ11
  have hYi : Y⁻¹ ≤ Q⁻¹ ^ 3 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hY
  let S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ := fun k ψ =>
    if k < ⌊P⌋₊ ∧ ψ.IsPrimitive then
      ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
        (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)))
    else ∅
  have hS : ∀ k ψ ρ, ρ ∈ S k ψ → ψ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ Q ^ 10 ∧ ρ.re ≤ 1 - η := by
    intro k ψ ρ hρ
    simp only [S] at hρ
    split_ifs at hρ with hcnd
    · obtain ⟨hρ', hnot⟩ := mem_filter.mp hρ
      obtain ⟨hρz, hρpos⟩ := mem_filter.mp hρ'
      obtain ⟨⟨hzero', _, hne'⟩, hheight⟩ := asm_mem_zerosTo hρz
      have hq : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hcnd.1)).trans (Nat.floor_le (by linarith))
      have hqT : ((k + 1 : ℕ) : ℝ) ≤ Q ^ 10 :=
        (hq.trans hPQ).trans (le_self_pow₀ hQ1 (by norm_num))
      refine ⟨hzero', hρpos, ?_, hheight, ?_⟩
      · by_contra! hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hne') hge hzero'
      · rw [hηdef, hΛdef]
        exact hrep (k + 1) inferInstance ψ hqT hcnd.2 ρ hzero' hheight hnot
    · simp at hρ
  have hmass' := hN₁ N hN₁' η hη S hS
  have hfloor : ⌊P⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_le_floor hPQ
  have hsub : range ⌊P⌋₊ ⊆ range ⌊Q⌋₊ := range_mono hfloor
  have hnonneg : ∀ k (ψ : DirichletCharacter ℂ (k + 1)),
      0 ≤ ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) := by
    intro k ψ
    exact sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
  have hmassP : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) ≤
          CD * Real.exp (-cD * η * Real.log N) :=
    (sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => sum_nonneg (fun ψ _ => hnonneg k ψ)).trans hmass'
  have hstep : ∀ k ∈ range ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      asmZ k ψ r β N Q + Q⁻¹ ^ 3 ≤
        (∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1)) + 2 * Q⁻¹ ^ 3 := by
    intro k hk ψ hψ
    have hS' : S k ψ = ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
        (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ))) := by
      simp [S, mem_range.mp hk, hψ]
    rw [hS']
    have hγ : k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0 → 0 < β ∧ β < 1 := fun _ => ⟨hβ0, hβ1⟩
    let w : ℂ → ℝ := fun ρ => (mult ψ ρ : ℝ) -
      (if k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0 ∧ ρ = (β : ℂ) then 1 else 0)
    have hw0 : ∀ ρ, 0 ≤ w ρ := asm_weight_nonneg k ψ r β hγ
    have hwle : ∀ ρ, w ρ ≤ mult ψ ρ := by
      intro ρ
      dsimp [w]
      split_ifs <;> linarith
    have h := asm_zsum_split hψ (Q ^ 10) Y hY0 w hw0 hwle
    have hle : ∑ ρ ∈ (zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re), w ρ * Y ^ (ρ.re - 1) ≤
        ∑ ρ ∈ ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
          (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ))), (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) := by
      rw [Finset.sum_filter (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)))]
      apply sum_le_sum
      intro ρ _
      have hy : 0 ≤ Y ^ (ρ.re - 1) := Real.rpow_nonneg hY0.le _
      by_cases hcond : k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)
      · split_ifs
        obtain ⟨hkr, hh, hρ⟩ := hcond
        subst hkr
        obtain rfl : ψ = χ := eq_of_heq hh
        have hw : w ρ = 0 := by
          rw [hρ]
          simp [w, hzero, hsimple]
        rw [hw, zero_mul]
      · split_ifs
        exact mul_le_mul_of_nonneg_right (hwle ρ) hy
    simp only [asmZ]
    change (∑ ρ ∈ zerosTo ψ (Q ^ 10), w ρ * Y ^ (ρ.re - 1)) + _ ≤ _
    linarith
  have hcount : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        (2 * Q⁻¹ ^ 3) ≤ 2 * Q⁻¹ := by
    have hfloor' := (Nat.floor_le (by linarith : 0 ≤ P)).trans hPQ
    calc _ = ∑ k ∈ range ⌊P⌋₊,
          (((univ : Finset (DirichletCharacter ℂ (k + 1))).filter
            (fun ψ => ψ.IsPrimitive)).card : ℝ) * (2 * Q⁻¹ ^ 3) := by
          apply sum_congr rfl
          intro k _
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range ⌊P⌋₊, Q * (2 * Q⁻¹ ^ 3) := by
          apply sum_le_sum
          intro k hk
          have hcard := (asm_card_prim_le k).trans (Nat.succ_le_of_lt (mem_range.mp hk))
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hfloor') (by positivity)
      _ = (⌊P⌋₊ : ℝ) * (Q * (2 * Q⁻¹ ^ 3)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ Q * (Q * (2 * Q⁻¹ ^ 3)) := mul_le_mul_of_nonneg_right hfloor' (by positivity)
      _ = 2 * Q⁻¹ := by field_simp
  -- the main term: the repulsion turns the density saving into the factor `1 - β`
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-c' / θ) := ⟨_, rfl⟩
  have hEdef' : E = Real.exp (-(c' / θ)) := by rw [hEdef, neg_div]
  have hKge : 1 ≤ c' / θ := (le_div_iff₀ hθ).2 (by linarith)
  have hexpo : -cD * η * Real.log N = -(c' / θ * Λ) := by
    rw [hηdef, hlogT, hlogQ, hc'def]
    field_simp
  have hexpΛ : Real.exp (-Λ) = (1 - β) * Real.log (Q ^ 10) / (Real.exp 1 * c₁) := by
    rw [Real.exp_neg, hΛdef, Real.exp_log hargpos, inv_div]
  have hmain : CD * Real.exp (-cD * η * Real.log N) ≤
      20 * CD / c₁ * ((1 - β) * Real.log P) * E := by
    rw [hexpo, hEdef']
    exact repulsion_main_term1129 hCD.le hc₁ hKge hΛ hexpΛ hδT
  -- the remainder: Siegel's estimate
  have hs := hsieg P (by linarith) r hrz χ β hrP hp hχ2 hne hβ1 hzero
  have hrem : 2 * Q⁻¹ ≤ 2 / cS * ((1 - β) * Real.log P) * E := by
    rw [hEdef']
    exact siegel_remainder1129 hP hPQ hQP hcS hs (hKdef ▸ hKQ)
  refine (sum_le_sum fun k hk => sum_le_sum fun ψ hψ =>
    hstep k hk ψ (mem_filter.mp hψ).2).trans ?_
  simp only [sum_add_distrib]
  have e : (20 * CD / c₁ + 2 / cS) * ((1 - β) * Real.log P) * E =
      20 * CD / c₁ * ((1 - β) * Real.log P) * E + 2 / cS * ((1 - β) * Real.log P) * E := by
    ring
  rw [← hEdef, e]
  linarith

/-- The statement of the lab lemma `exceptional_zero_mass1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: Gallagher 1970 page 338, the exceptional case of the estimate after display 30,
from the three LEAF statements of this file: display 27, the density display and
display 28. It is not PROVED, since it depends on them.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev exceptional_zero_mass1129_statement : Prop :=
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ → (N : ℝ) ^ θ ≤ 2 * P →
        ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
          (r : ℝ) ≤ P → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
          1 - b / Real.log P ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          let Q := (N : ℝ) ^ θ
          ∑ k ∈ range ⌊P⌋₊,
            ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
              (asmZ k ψ r β N Q + Q⁻¹ ^ 3) ≤
            C * ((1 - β) * Real.log P) * Real.exp (-c / θ)

/-- Montgomery and Vaughan 1975 pages 357 and 358, Lemma 4.3 display 4.2 in the
exceptional case, in the discrete window form of page 366. Assembly of the per
character window bound `exceptional_prime_window1129` with the zero mass.
CONDITIONAL ON the zero mass statement of Gallagher 1970 page 338, the hypothesis
`hmass`. AI wrote the Lean code. Binary Goldbach is open. -/
theorem prime_product_mv_short_sums_of_zero_mass1129
    (hmass : exceptional_zero_mass1129_statement) :
    leaf_prime_product_mv_short_sums731_statement := by
  classical
  obtain ⟨C₁, θ₁, hC₁, hθ₁, hwindow⟩ := exceptional_prime_window1129
  obtain ⟨b₀, hb₀, hmass⟩ := hmass
  refine ⟨b₀, hb₀, fun b hb hbb₀ => ?_⟩
  obtain ⟨c, C₃, θ₃, hc, hC₃, hθ₃, hmass⟩ := hmass b hb hbb₀
  refine ⟨(C₁ + 1) * C₃, c, min (min θ₁ θ₃) 1 / 6, by positivity, hc,
    by have := lt_min (lt_min hθ₁ hθ₃) one_pos; positivity, ?_⟩
  intro δ hδ hδ₀
  have hθ : 0 < 6 * δ := by positivity
  have hθ' : 6 * δ < min (min θ₁ θ₃) 1 := by linarith
  have hθ1 : 6 * δ < 1 := hθ'.trans_le (min_le_right _ _)
  obtain ⟨X₁, hX₁⟩ := hwindow (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨N₂, hN₂⟩ := hmass (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨max (max X₁ (N₂ : ℝ)) (Real.exp (Real.log 2 / (6 * δ))), ?_⟩
  intro X hX hX16 P L r hr hrne hrP hsel hrz χ β hp hχ hne hβ0 hβcut hβ1 hzero
  have hX0 : 0 < X := by linarith
  let N := ⌈X⌉₊
  let Q := (N : ℝ) ^ (6 * δ)
  have hP : (2 : ℝ) ≤ P := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      show P = X ^ (6 * δ) by rfl,
      Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    have hXexp : Real.exp (Real.log 2 / (6 * δ)) ≤ X := (le_max_right _ _).trans hX
    have hlog := (Real.le_log_iff_exp_le hX0).2 hXexp
    exact (div_le_iff₀ hθ).1 hlog
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hXN : X ≤ N := Nat.le_ceil X
  have hN2X : (N : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one hX0.le]
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hQ0 : 0 < Q := hP0.trans_le hPQ
  have hQP : Q ≤ 2 * P := by
    calc Q ≤ (2 * X) ^ (6 * δ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hN2X hθ.le
      _ = (2 : ℝ) ^ (6 * δ) * P := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * P :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le) hP0.le
      _ = 2 * P := by rw [Real.rpow_one]
  have hX₁' : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hN₂' : N₂ ≤ N := by
    exact_mod_cast ((le_max_right X₁ (N₂ : ℝ)).trans (le_max_left _ _)).trans (hX.trans hXN)
  have hw := hX₁ X hX₁' hP
  have hm := hN₂ N hN₂' P hP hPQ hQP r hrz χ β hrP hp hχ hne hβcut hβ1 hzero
  -- the selected character is the only one with a real zero in the strip
  have huniq : ∀ k : ℕ, k < ⌊P⌋₊ → ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      ((k + 1 = r ∧ HEq ψ χ) ↔ (k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0)) := by
    intro k hk ψ hψ
    rcases hsel with ⟨h1, _⟩ | ⟨hz', χ', β', hp', -, -, -, -, -, -, huq⟩
    · exact absurd h1 hrne
    · have hχeq := huq r hrz χ hr hrP hp β hβcut hβ1 hzero
      have hkP : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)).trans (Nat.floor_le hP0.le)
      constructor
      · rintro ⟨hkr, hh⟩
        refine ⟨hkr, ?_⟩
        subst hkr
        have : ψ = χ := eq_of_heq hh
        rw [this]
        exact hzero
      · rintro ⟨hkr, hz⟩
        refine ⟨hkr, ?_⟩
        have h2 := huq (k + 1) inferInstance ψ (by omega) hkP hψ β hβcut hβ1 hz
        exact h2.2.1.trans hχeq.2.1.symm
  let M : (q : ℕ) → DirichletCharacter ℂ q → ℝ
    | 0 => fun _ => 0
    | k + 1 => fun ψ => C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3)
  refine ⟨M, ?_, ?_⟩
  · intro q hq ψ hψ
    obtain ⟨hq1, hqP⟩ := mem_Icc.mp hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hkP : k < ⌊P⌋₊ := Nat.lt_of_succ_le hqP
    have hW : 0 ≤ asmZ k ψ r β N Q + Q⁻¹ ^ 3 := by
      have hY : (0 : ℝ) < (N : ℝ) / Q ^ 8 := by
        have : (0 : ℝ) < N := hX0.trans_le hXN
        positivity
      have := asmZ_nonneg k ψ r β (fun _ => ⟨hβ0, hβ1⟩) hY
      exact add_nonneg this (by positivity)
    refine ⟨mul_nonneg hC₁ hW, ?_⟩
    intro m _
    let f : ℕ → ℂ := fun n => corrCoef ψ r β n * (Real.log n : ℂ)
    let l := max ⌊P⌋₊ (m - L)
    let u := min ⌊X⌋₊ m
    have hfloor1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hψ1 : ψ = 1 ↔ k + 1 = 1 := by
      have hcond : ψ.conductor = k + 1 := hψ
      rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hcond]
    have hwin : win (selectedShortCoefficient731 P X β χ (k + 1) ψ) (⌊X⌋₊ + 1) L m =
        ∑ n ∈ Ioc l u, f n := by
      unfold win
      have hsub : Ioc l u ⊆ (range (⌊X⌋₊ + 1)).filter (fun n => n ≤ m ∧ m < n + L) := by
        intro n hn
        simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at hn
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_subset hsub]
      · apply sum_congr rfl
        intro n hn
        have hn' := hn
        simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at hn'
        have hnS : n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ := mem_Ioc.mpr ⟨hn'.1.1, hn'.2.1⟩
        have hn1 : 1 < n := by omega
        have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
        have hmul : (1 / (Real.log n : ℂ)) * (Real.log n : ℂ) = 1 :=
          one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hln.ne')
        have h3 : ((((n : ℝ) ^ (β - 1) / Real.log n : ℝ)) : ℂ) * (Real.log n : ℂ) =
            ((((n : ℝ) ^ (β - 1) : ℝ)) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          field_simp
        simp only [selectedShortCoefficient731, hnS, ↓reduceIte, f, corrCoef, hψ1, huniq k hkP ψ hψ,
          hn1, add_mul, sub_mul, ite_mul, zero_mul, hmul, h3]
        split_ifs <;> ring
      · intro n hn hnot
        simp only [mem_filter, mem_range] at hn
        have hnS : n ∉ Ioc ⌊P⌋₊ ⌊X⌋₊ := by
          intro h
          apply hnot
          simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at h ⊢
          omega
        simp only [selectedShortCoefficient731, hnS, ↓reduceIte]
    rw [hwin]
    have hLX : (0 : ℝ) ≤ (L : ℝ) + X / P := by positivity
    by_cases hlu : l ≤ u
    · have hu : u ≤ N := (min_le_left _ _).trans (Nat.floor_le_ceil X)
      have hb := hw k hkP ψ hψ r β hβ0 hβ1 l u hlu hu
      have hlen : (u : ℝ) - l ≤ L := by
        have h1 : u ≤ l + L := by
          have : u ≤ m := min_le_right _ _
          have : m - L ≤ l := le_max_right _ _
          omega
        have : (u : ℝ) ≤ (l : ℝ) + L := by exact_mod_cast h1
        linarith
      calc ‖∑ n ∈ Ioc l u, f n‖
          ≤ C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3) * ((u : ℝ) - l + X / P) := hb
        _ ≤ C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3) * ((L : ℝ) + X / P) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁ hW)
    · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hlu), sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg hC₁ hW) hLX
  · let g : ℕ → ℝ := fun q => ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1
    have hreindex : (∑ q ∈ Icc 1 ⌊P⌋₊, g q) = ∑ k ∈ range ⌊P⌋₊, g (k + 1) := by
      have hf : Icc 1 ⌊P⌋₊ = Ico (0 + 1) (⌊P⌋₊ + 1) := by
        ext n
        simp only [mem_Icc, mem_Ico, zero_add]
        omega
      rw [hf, ← sum_Ico_add', Nat.Ico_zero_eq_range]
    change (∑ q ∈ Icc 1 ⌊P⌋₊, g q) ≤ _
    rw [hreindex]
    have heq : ∑ k ∈ range ⌊P⌋₊, g (k + 1) = C₁ * ∑ k ∈ range ⌊P⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
          (asmZ k ψ r β N Q + Q⁻¹ ^ 3) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [g, finsum_eq_sum_of_fintype, M, mul_sum]
      exact (Finset.sum_subtype _ (by simp)
        (fun ψ : DirichletCharacter ℂ (k + 1) => C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3))).symm
    rw [heq]
    have hfac : 0 ≤ ((1 - β) * Real.log P) * Real.exp (-(c / (6 * δ))) :=
      mul_nonneg (mul_nonneg (by linarith) hlogP.le) (Real.exp_pos _).le
    have hm' : (∑ k ∈ range ⌊P⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
          (asmZ k ψ r β N Q + Q⁻¹ ^ 3)) ≤
        C₃ * (((1 - β) * Real.log P) * Real.exp (-(c / (6 * δ)))) := by
      rw [← neg_div, ← mul_assoc]
      exact hm
    calc _ ≤ C₁ * (C₃ * (((1 - β) * Real.log P) * Real.exp (-(c / (6 * δ))))) :=
          mul_le_mul_of_nonneg_left hm' hC₁
      _ ≤ (C₁ + 1) * C₃ * (((1 - β) * Real.log P) * Real.exp (-(c / (6 * δ)))) := by
        have h0 := mul_nonneg hC₃.le hfac
        nlinarith

/-- Montgomery and Vaughan 1975 pages 357 and 358, Lemma 4.3 display 4.2 in the
exceptional case: the statement of `PrimeProduct731.leaf_prime_product_mv_short_sums731`.
CONDITIONAL ON Gallagher 1970 display 27 `hDH`, the density display after
display 30 `hdens`, and Siegel's estimate display 28 `hsieg`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem prime_product_mv_short_sums_of_leaves1129
    (hDH : leaf_deuring_heilbronn_gallagher27_1129_statement)
    (hdens : leaf_zero_sum_width_gallagher30_1129_statement)
    (hsieg : leaf_siegel_gallagher28_1129_statement) :
    leaf_prime_product_mv_short_sums731_statement :=
  prime_product_mv_short_sums_of_zero_mass1129 (exceptional_zero_mass_of1129 hDH hdens hsieg)

end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

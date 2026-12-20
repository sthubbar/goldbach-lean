module

public import LeanLab.ExceptionalSet.UpJ200.Decomp559bBase
public import LeanLab.ExceptionalSet.SPLIT_Decomp559b_leaf_near_zero_selected
public import LeanLab.ExceptionalSet.SPLIT_Decomp559b_selected_leaves
public import Mathlib
public import LeanLab.ExceptionalSet.Lu2010GaussBound
public import LeanLab.ExceptionalSet.Lu2010Orth
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import LeanLab.ExceptionalSet.Decomp465b
public import LeanLab.ExceptionalSet.GammaRanges465
public import LeanLab.ExceptionalSet.GammaSplit465
public import LeanLab.ExceptionalSet.KaracubaThm1Clean1122
public import LeanLab.ExceptionalSet.MVArithmetic685
public import LeanLab.ExceptionalSet.NearWindow465
public import LeanLab.ExceptionalSet.Prep1121Lemma9Wire
public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_log_weight
public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_window_partition
public import LeanLab.ExceptionalSet.TailSupplyJ200
public import LeanLab.ExceptionalSet.UpJ200.Decomp509a
public import LeanLab.ExceptionalSet.UpJ200.Decomp559a
public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.ArcMain611
public import LeanLab.Linnik.ExplicitFormula.Assembly

/-!
Brüdern and Perelli 1998, Lemmas 2 and 3 on pages 358 and 359 and cases i,
ii a and ii b on pages 362 and 363. DOI 10.5802/aif.1621.

The ordinary case uses the major arc expansion and the short interval estimate.
The exceptional cases share the corrected short norm. The coprime case also
uses the mixed character series. The source markers identify the modules
whose arguments are needed below their original place in the import graph.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b
open Real Finset

open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- LEAF. Class EASY. P0082 page 358 Lemma 2 and page 362 case i.
The ordinary major arc expansion gives the signed bound in the floor
window for either shift. CONDITIONAL ON the displayed Lemma 2 estimate. -/
theorem leaf_absent_selected_of_major_formula838 (γ a : ℝ) (hγ : 0 < γ)
    (majorFormula : ∃ b K δ₁ : ℝ, 0 < b ∧ 0 < K ∧ 0 < δ₁ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
        let P := X ^ (6 * δ)
        SelectedRealZero a P 1 → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ X →
          ‖R1 P X (m : ℤ) - (((m : ℝ) * LeanLab.Perelli1996.Sing m : ℝ) : ℂ)‖ ≤
            K * ((m : ℝ) / (m.totient : ℝ)) * X * Real.exp (-(b * Real.log X / Real.log P))) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          let X := F γ N
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ X → r = 1 →
                c * X ≤ (R1 P X (nu γ n + j)).re + A * X * divisorError r P (nu γ n + j) := by
  apply leaf_selected_lower_of_upper_half γ a hγ (fun r _ => r = 1)
  obtain ⟨δ₀, hδ₀, hδs⟩ := leaf_absent_upper_half_of_major_formula a majorFormula
  refine ⟨δ₀, hδ₀, fun δ hδ hd => ?_⟩
  obtain ⟨X₀, hX₀⟩ := hδs δ hδ hd
  refine ⟨13 / 80, 1, X₀, by norm_num, one_pos, ?_⟩
  intro X hX hx P r _ _ hs m hhalf hm he hr
  subst r
  have hmpos : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  lift m to ℕ using hmpos.le
  have he' : Even m := by exact_mod_cast he
  have hhalf' : X / 2 < (m : ℝ) := by exact_mod_cast hhalf
  have hm' : (m : ℝ) ≤ X := by exact_mod_cast hm
  have hmain := hX₀ X hX hx hs m he' hhalf' hm'
  have hφ : 0 < (m.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have hM : 1 ≤ (m : ℝ) / (m.totient : ℝ) := (one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le m)
  have hD : 0 ≤ divisorError 1 P (m : ℤ) := by
    have hP : 0 ≤ P := Real.rpow_nonneg (by linarith) _
    unfold divisorError
    apply add_nonneg
    · apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun q _ => by positivity
    · apply mul_nonneg (by positivity)
      apply tsum_nonneg
      intro q
      split_ifs <;> positivity
  have hscale : (13 / 80 : ℝ) * X ≤ (13 / 80 : ℝ) * ((m : ℝ) / (m.totient : ℝ)) * X := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM
      (by norm_num : (0 : ℝ) ≤ 13 / 80)) (by linarith : 0 ≤ X)
    simpa using h
  exact (hscale.trans hmain).trans (le_add_of_nonneg_right (by positivity))


open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)


/-- LEAF. Class EASY. P0082 pages 362 and 363, cases i, ii a and ii b. The even floor index uses shift 0 in the upper half estimate. -/
theorem leaf_selected_even_index838 (γ P c A : ℝ) (N r : ℕ)
    (condition : ℤ → Prop)
    (bound : ∀ m : ℤ, F γ N / 2 < (m : ℝ) → (m : ℝ) ≤ F γ N → Even m →
      condition m → c * F γ N ≤ (R1 P (F γ N) m).re + A * F γ N * divisorError r P m)
    (n : ℕ) (hn : n ∈ window γ N) (hparity : Even (nu γ n))
    (hupper : ((nu γ n : ℤ) : ℝ) ≤ F γ N) (hcase : condition (nu γ n)) :
    c * F γ N ≤ (R1 P (F γ N) (nu γ n)).re +
      A * F γ N * divisorError r P (nu γ n) := by
  have hfloor := (Finset.mem_filter.mp hn).2.1
  exact bound _ hfloor hupper hparity hcase


/-- LEAF. Class EASY. P0082 pages 362 and 363, cases i, ii a and ii b. The odd floor index uses shift 1 in the upper half estimate. -/
theorem leaf_selected_odd_index838 (γ P c A : ℝ) (N r : ℕ)
    (condition : ℤ → Prop)
    (bound : ∀ m : ℤ, F γ N / 2 < (m : ℝ) → (m : ℝ) ≤ F γ N → Even m →
      condition m → c * F γ N ≤ (R1 P (F γ N) m).re + A * F γ N * divisorError r P m)
    (n : ℕ) (hn : n ∈ window γ N) (hparity : Odd (nu γ n))
    (hupper : ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N) (hcase : condition (nu γ n + 1)) :
    c * F γ N ≤ (R1 P (F γ N) (nu γ n + 1)).re +
      A * F γ N * divisorError r P (nu γ n + 1) := by
  have hfloor := (Finset.mem_filter.mp hn).2.1
  apply bound _ _ hupper (by simpa using hparity) hcase
  push_cast
  linarith

/-- LEAF. Class EASY. P0082 pages 362 and 363, cases ii a and ii b.
The two conductor conditions and the upper half bound give both floor
indices with the same constants and threshold. -/
theorem leaf_selected_window_by_parity838
    (γ a : ℝ) (hγ : 0 < γ) (firstCase secondCase : ℕ → ℤ → Prop)
    (upperHalfBound : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A X₀ : ℝ, 0 < c ∧ 0 < A ∧ ∀ X : ℝ, X₀ ≤ X → 1 < X →
        let P := X ^ (6 * δ)
        ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
          ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m → firstCase r m → secondCase r m →
            c * X ≤ (R1 P X m).re + A * X * divisorError r P m) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          let X := F γ N
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ X → firstCase r (nu γ n + j) → secondCase r (nu γ n + j) →
                c * X ≤ (R1 P X (nu γ n + j)).re + A * X * divisorError r P (nu γ n + j) := by
  obtain ⟨δ₀, hδ₀, hbound⟩ := upperHalfBound
  refine ⟨δ₀, hδ₀, fun δ hδ hδs => ?_⟩
  obtain ⟨c, A, X₀, hc, hA, hbound⟩ := hbound δ hδ hδs
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hγ).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hF.eventually_ge_atTop (max X₀ 2))
  refine ⟨1, one_pos, fun _ _ _ => ⟨c, A, hc, hA, N₀, ?_⟩⟩
  intro N hN X P r hr hrP hs j hj n hn heven hupper hfirst hsecond
  obtain ⟨hthreshold, htwo⟩ := max_le_iff.mp (hN₀ N hN)
  have hx : 1 < X := by change 2 ≤ X at htwo; linarith
  have hb (m : ℤ) (hl : F γ N / 2 < (m : ℝ)) (hu : (m : ℝ) ≤ F γ N)
      (he : Even m) (hc : firstCase r m ∧ secondCase r m) :
      c * F γ N ≤ (R1 P (F γ N) m).re + A * F γ N * divisorError r P m :=
    hbound X hthreshold hx r hr hrP hs m hl hu he hc.1 hc.2
  rcases hj with rfl | rfl
  · simp only [add_zero] at heven hupper hfirst hsecond ⊢
    exact leaf_selected_even_index838 γ P c A N r
      (fun m => firstCase r m ∧ secondCase r m) hb n hn heven hupper ⟨hfirst, hsecond⟩
  · exact leaf_selected_odd_index838 γ P c A N r
      (fun m => firstCase r m ∧ secondCase r m) hb n hn
      (by simpa using heven) hupper ⟨hfirst, hsecond⟩

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

-- Source LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelectedDecisions
section
namespace LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected
open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)

/-- P0082 page 358 display 11, the singular series
`𝔖(m) = ∏_{p ∤ m} (1 - 1/(p-1)^2) ∏_{p ∣ m} (1 + 1/(p-1))`, one factor per prime. -/
private noncomputable def singSeries (m : ℤ) : ℝ :=
  ∏' p : Nat.Primes, (if ((p : ℕ) : ℤ) ∣ m then 1 + 1 / (((p : ℕ) : ℝ) - 1)
    else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)

/-- NAMED HYPOTHESIS, cited standard bound. P0082 page 362 case i:
`𝔖(m) ≫ m / φ(m)` for `m ≡ 0 (mod 2)`. Montgomery and Vaughan 1975 section 6. -/
private def SingSeriesLowerHyp : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℤ, 1 ≤ m → Even m →
    c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) ≤ singSeries m

/-- Final arithmetic of page 363 case ii a, proved. -/
private theorem combine_ii_a (c₀ C X M mS R D E2 E3 : ℝ) (hc₀ : 0 < c₀) (hX : 0 ≤ X) (hM : 1 ≤ M)
    (h : |R - mS| ≤ C * X * D + E2 + E3) (hmS : c₀ * X * M / 2 ≤ mS)
    (hE2 : E2 ≤ X * M * c₀ / 8) (hE3 : E3 ≤ X * M * c₀ / 8) :
    c₀ / 4 * X ≤ R + C * X * D := by
  have h' := (abs_le.mp h).1
  have hk : 0 ≤ c₀ * X * (M - 1) := mul_nonneg (mul_nonneg hc₀.le hX) (sub_nonneg.mpr hM)
  nlinarith

end LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected

end

-- Source LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082
section
namespace LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082
open Real Finset ArithmeticFunction
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)

/-- The local factor at the prime `p` of the singular series, P0082 page 358 display 11:
`1 + 1/(p-1)` if `p ∣ m`, and `1 - 1/(p-1)^2` if `p ∤ m`. -/
private noncomputable def singFactor (m : ℤ) (p : ℕ) : ℝ :=
  if (p : ℤ) ∣ m then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2

/-- P0082 page 359 display 12, the twisted singular series of the exceptional character
`χ~` of modulus `r~`:
`𝔖~(m) = χ~(-1) μ(r/(r,m)) r / (φ(r) φ(r/(r,m))) ∏_{p ∤ r m} (1 - 1/(p-1)^2) ∏_{p ∤ r, p ∣ m} (1 + 1/(p-1))`.
The two Euler products are written as one product over the primes `p ∤ r` of the local
factor of display 11. `χ~` is real, so `χ~(-1)` is real and the real part loses nothing. -/
private noncomputable def twistedSing {r : ℕ} (χ : DirichletCharacter ℂ r) (m : ℤ) : ℝ :=
  (χ (-1)).re * (ArithmeticFunction.moebius (r / Int.gcd m r) : ℝ) *
    ((r : ℝ) / ((r.totient : ℝ) * ((r / Int.gcd m r).totient : ℝ))) *
    ∏' p : Nat.Primes, (if (p : ℕ) ∣ r then 1 else singFactor m p)

/-- P0082 page 359 display 13, `I~(m) = Σ_{P < k < m - P} (k (m - k))^(β~ - 1)` over integers
`k`. The range is cut to `0 < k < m`, which loses nothing when `P ≥ 0`, as always in the paper
where `P = X^(6δ)`. -/
private noncomputable def Itilde (β P : ℝ) (m : ℤ) : ℝ :=
  ∑ k ∈ (Finset.Ioo (0 : ℤ) m).filter (fun k : ℤ => P < (k : ℝ) ∧ (k : ℝ) < (m : ℝ) - P),
    ((k : ℝ) * ((m : ℝ) - (k : ℝ))) ^ (β - 1)

/-- The singular series is the product of the local factors. Definitional. -/
private theorem singSeries_eq (m : ℤ) : singSeries m = ∏' p : Nat.Primes, singFactor m p := rfl

/-- Every local factor of display 11 is nonnegative. -/
private theorem singFactor_nonneg (m : ℤ) {p : ℕ} (hp : p.Prime) : 0 ≤ singFactor m p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  unfold singFactor
  split_ifs
  · have : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
    linarith
  · have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hsq
    linarith

/-- The singular series is nonnegative. -/
private theorem singSeries_nonneg (m : ℤ) : 0 ≤ singSeries m := by
  rw [singSeries_eq]
  exact tprod_nonneg fun p => singFactor_nonneg m p.2

/-- The local weight of display 21 at a prime `p` of the modulus. -/
private theorem weight_nonneg (m : ℤ) {p : ℕ} (hp : p.Prime) :
    0 ≤ singFactor m p * (if ¬ (p : ℤ) ∣ m ∧ 3 < p then 1 / ((p : ℝ) - 2) else 1) := by
  apply mul_nonneg (singFactor_nonneg m hp)
  split_ifs with h
  · have : (3 : ℝ) < p := by exact_mod_cast h.2
    have : 0 < (p : ℝ) - 2 := by linarith
    positivity
  · norm_num

/-- `Int.gcd m r` is the natural gcd of `|m|` and `r`. -/
private theorem int_gcd_eq (m : ℤ) (r : ℕ) : Int.gcd m r = Nat.gcd m.natAbs r := rfl

/-- The local comparison behind display 21, Montgomery and Vaughan 1975 formula 8.5:
for an even `m ≠ 0` and every `r ≥ 1`,
`|μ(r/(r,m))| r / (φ(r) φ(r/(r,m))) ≤ ∏_{p ∣ r} w(p)`, where `w(p)` is the local factor of
display 11, times `1/(p-2)` when `p ∤ m` and `p > 3`. Proved by multiplicativity in `r` and a
computation at prime powers. -/
private theorem local_bound (m : ℤ) (he : Even m) (r : ℕ) (hr : r ≠ 0) :
    |(ArithmeticFunction.moebius (r / Nat.gcd m.natAbs r) : ℝ)| *
        ((r : ℝ) / ((r.totient : ℝ) * ((r / Nat.gcd m.natAbs r).totient : ℝ))) ≤
      ∏ p ∈ r.primeFactors,
        singFactor m p * (if ¬ (p : ℤ) ∣ m ∧ 3 < p then 1 / ((p : ℝ) - 2) else 1) := by
  set n := m.natAbs with hn
  induction r using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hr
  | one => simp
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp, Finset.prod_singleton]
    have hgd : Nat.gcd n (p ^ (j + 1)) ∣ p ^ (j + 1) := Nat.gcd_dvd_right _ _
    have hdd : p ^ (j + 1) / Nat.gcd n (p ^ (j + 1)) ∣ p ^ (j + 1) := Nat.div_dvd_of_dvd hgd
    obtain ⟨i, hi, hd⟩ := (Nat.dvd_prime_pow hp).1 hdd
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hφ : (((p ^ (j + 1)).totient : ℕ) : ℝ) = (p : ℝ) ^ j * ((p : ℝ) - 1) := by
      rw [Nat.totient_prime_pow_succ hp]
      push_cast [Nat.cast_sub hp.one_le]
      ring
    have hpj : (0 : ℝ) < (p : ℝ) ^ j := by positivity
    rw [hd]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · -- `p^(j+1)` divides `m`
        have hg : Nat.gcd n (p ^ (j + 1)) = p ^ (j + 1) := by
          have h1 : p ^ (j + 1) / Nat.gcd n (p ^ (j + 1)) = 1 := by simpa using hd
          have hpos : 0 < Nat.gcd n (p ^ (j + 1)) :=
            Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _)
          have := Nat.div_mul_cancel hgd
          rw [h1, one_mul] at this
          exact this
        have hpm : (p : ℤ) ∣ m := by
          rw [Int.natCast_dvd]
          have : p ^ (j + 1) ∣ n := hg ▸ Nat.gcd_dvd_left n (p ^ (j + 1))
          exact (dvd_pow_self p (Nat.succ_ne_zero j)).trans this
        have hnot : ¬ (¬ (p : ℤ) ∣ m ∧ 3 < p) := fun h => h.1 hpm
        simp only [pow_zero, ArithmeticFunction.moebius_apply_one, Int.cast_one, abs_one,
          one_mul, Nat.totient_one, Nat.cast_one, mul_one, singFactor, hpm, not_true_eq_false, false_and, ↓reduceIte]
        rw [hφ]
        push_cast
        field_simp
        apply le_of_eq
        rw [Nat.succ_eq_add_one, pow_succ]; ring
      · -- `r/(r,m) = p`
        simp only [pow_one, ArithmeticFunction.moebius_apply_prime hp, Int.reduceNeg,
          Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul, Nat.totient_prime hp]
        rw [hφ]
        push_cast [Nat.cast_sub hp.one_le]
        have hQ : (p : ℝ) ^ (j + 1) / ((p : ℝ) ^ j * ((p : ℝ) - 1) * ((p : ℝ) - 1)) =
            (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
          field_simp
          ring
        rw [hQ]
        by_cases hpm : (p : ℤ) ∣ m
        · have hnot : ¬ (¬ (p : ℤ) ∣ m ∧ 3 < p) := fun h => h.1 hpm
          simp only [singFactor, hpm, not_true_eq_false, false_and, ↓reduceIte, mul_one]
          have he1 : 1 + 1 / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
            field_simp; ring
          rw [he1, div_le_div_iff_of_pos_left (by positivity) (by positivity) hp1]
          nlinarith
        · have hp2' : p ≠ 2 := by
            rintro rfl
            exact hpm (by exact_mod_cast even_iff_two_dvd.mp he)
          have hp3 : 3 ≤ p := by
            have := hp.two_le; omega
          simp only [singFactor, hpm, ite_false]
          by_cases h3 : 3 < p
          · simp only [not_false_eq_true, h3, and_self, ite_true]
            have h3' : (3 : ℝ) < p := by exact_mod_cast h3
            have hp2r : (0 : ℝ) < (p : ℝ) - 2 := by linarith
            apply le_of_eq
            field_simp
            ring
          · have : p = 3 := by omega
            subst this
            norm_num
    · have hμ : ArithmeticFunction.moebius (p ^ i) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
        simp; omega
      rw [hμ]
      simp only [Int.cast_zero, abs_zero, zero_mul]
      exact weight_nonneg m hp
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hg : Nat.gcd n (a * b) = Nat.gcd n a * Nat.gcd n b := Nat.Coprime.gcd_mul n hab
    have hga : Nat.gcd n a ∣ a := Nat.gcd_dvd_right _ _
    have hgb : Nat.gcd n b ∣ b := Nat.gcd_dvd_right _ _
    have hdiv : a * b / Nat.gcd n (a * b) = (a / Nat.gcd n a) * (b / Nat.gcd n b) := by
      rw [hg, Nat.div_mul_div_comm hga hgb]
    have hcop : Nat.Coprime (a / Nat.gcd n a) (b / Nat.gcd n b) :=
      Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgb)
        (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hga) hab)
    rw [hdiv, Nat.Coprime.primeFactors_mul hab,
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab),
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      Nat.totient_mul hcop, Nat.totient_mul hab]
    have hA := iha ha0
    have hB := ihb hb0
    have hA0 : 0 ≤ |(ArithmeticFunction.moebius (a / Nat.gcd n a) : ℝ)| *
        ((a : ℝ) / ((a.totient : ℝ) * ((a / Nat.gcd n a).totient : ℝ))) := by positivity
    have hB0 : 0 ≤ ∏ p ∈ b.primeFactors,
        singFactor m p * (if ¬ (p : ℤ) ∣ m ∧ 3 < p then 1 / ((p : ℝ) - 2) else 1) :=
      Finset.prod_nonneg fun p hp => weight_nonneg m (Nat.prime_of_mem_primeFactors hp)
    have hQ0 : 0 ≤ |(ArithmeticFunction.moebius (b / Nat.gcd n b) : ℝ)| *
        ((b : ℝ) / ((b.totient : ℝ) * ((b / Nat.gcd n b).totient : ℝ))) := by positivity
    calc |((ArithmeticFunction.moebius (a / Nat.gcd n a) * ArithmeticFunction.moebius (b / Nat.gcd n b) : ℤ) : ℝ)| *
          (((a * b : ℕ) : ℝ) / ((((a.totient * b.totient : ℕ)) : ℝ) *
            (((a / Nat.gcd n a).totient * (b / Nat.gcd n b).totient : ℕ) : ℝ)))
        = (|(ArithmeticFunction.moebius (a / Nat.gcd n a) : ℝ)| *
            ((a : ℝ) / ((a.totient : ℝ) * ((a / Nat.gcd n a).totient : ℝ)))) *
          (|(ArithmeticFunction.moebius (b / Nat.gcd n b) : ℝ)| *
            ((b : ℝ) / ((b.totient : ℝ) * ((b / Nat.gcd n b).totient : ℝ)))) := by
          push_cast
          rw [abs_mul]
          ring
      _ ≤ _ := mul_le_mul hA hB hQ0 (hA0.trans hA)

/-- The local factors split along the primes dividing `r`:
`𝔖(m) = ∏_{p ∣ r} (local factor) × ∏_{p ∤ r} (local factor)`, for `m ≠ 0`, `r ≥ 1`.
The product over `p ∤ r` converges since `Σ 1/(p-1)^2` does. -/
private theorem singSeries_split (m : ℤ) (hm : m ≠ 0) (r : ℕ) (hr : r ≠ 0) :
    singSeries m = (∏ p ∈ r.primeFactors, singFactor m p) *
      ∏' p : Nat.Primes, (if (p : ℕ) ∣ r then 1 else singFactor m p) := by
  classical
  set s : Finset Nat.Primes := r.primeFactors.subtype Nat.Prime with hs
  have hout : ∀ p : Nat.Primes, p ∉ s → ¬ (p : ℕ) ∣ r := by
    intro p hp hdvd
    apply hp
    exact (Finset.mem_subtype (p := Nat.Prime) (a := (p : {x // Nat.Prime x}))).mpr
      (Nat.mem_primeFactors.mpr ⟨p.2, hdvd, hr⟩)
  have hh : Multipliable fun p : Nat.Primes => if (p : ℕ) ∣ r then singFactor m p else 1 :=
    multipliable_of_ne_finset_one (s := s) fun p hp => by simp [hout p hp]
  have hprod : (∏' p : Nat.Primes, if (p : ℕ) ∣ r then singFactor m p else 1) =
      ∏ p ∈ r.primeFactors, singFactor m p := by
    rw [tprod_eq_prod (s := s) fun p hp => by simp [hout p hp]]
    refine (Finset.prod_subtype_eq_prod_filter (s := r.primeFactors) (p := Nat.Prime)
      (fun p => if p ∣ r then singFactor m p else 1)).trans ?_
    rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    exact Finset.prod_congr rfl fun p hp => by simp [Nat.dvd_of_mem_primeFactors hp]
  -- the product over `p ∤ r` converges
  set u : Nat.Primes → ℝ := fun p => if (p : ℕ) ∣ r then 0 else
    (if ((p : ℕ) : ℤ) ∣ m then 1 / (((p : ℕ) : ℝ) - 1) else -(1 / (((p : ℕ) : ℝ) - 1) ^ 2))
    with hu
  have hsq : Summable fun p : Nat.Primes => 1 / (((p : ℕ) : ℝ)) ^ 2 :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Subtype.val_injective
  set t : Finset Nat.Primes := m.natAbs.primeFactors.subtype Nat.Prime with ht
  have hind : Summable fun p : Nat.Primes => if ((p : ℕ) : ℤ) ∣ m then (1 : ℝ) else 0 := by
    apply summable_of_ne_finset_zero (s := t)
    intro p hp
    have : ¬ ((p : ℕ) : ℤ) ∣ m := by
      intro hdvd
      apply hp
      exact (Finset.mem_subtype (p := Nat.Prime) (a := (p : {x // Nat.Prime x}))).mpr
        (Nat.mem_primeFactors.mpr ⟨p.2, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hm⟩)
    simp [this]
  have hus : Summable u := by
    refine (hind.add (hsq.mul_left 4)).of_norm_bounded fun p => ?_
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) - 1 := by linarith
    have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hb1 : 1 / (((p : ℕ) : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
    have hb2 : 1 / (((p : ℕ) : ℝ) - 1) ^ 2 ≤ 4 * (1 / ((p : ℕ) : ℝ) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hq : 0 ≤ 4 * (1 / ((p : ℕ) : ℝ) ^ 2) := by positivity
    simp only [hu, Real.norm_eq_abs]
    split_ifs with h1 h2 h2
    · simp only [abs_zero]; positivity
    · simp only [abs_zero]; linarith
    · rw [abs_of_nonneg (by positivity)]; linarith
    · rw [abs_neg, abs_of_nonneg (by positivity)]; simp only [zero_add]; exact hb2
  have hg : Multipliable fun p : Nat.Primes => if (p : ℕ) ∣ r then 1 else singFactor m p := by
    have := Real.multipliable_one_add_of_summable hus
    refine this.congr fun p => ?_
    simp only [hu, singFactor]
    split_ifs <;> ring
  rw [singSeries_eq, ← hprod, ← hh.tprod_mul hg]
  congr 1
  funext p
  split_ifs <;> simp

/-- P0082 page 363 display 21, from Montgomery and Vaughan 1975 formula 8.5: for an even
`m ≠ 0` and any Dirichlet character `χ` of modulus `r ≥ 1`,
`|𝔖~(m)| ≤ 𝔖(m) ∏_{p ∣ r, p ∤ m, p > 3} 1 / (p - 2)`. PROVED. -/
private theorem display21 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (m : ℤ) (hm : m ≠ 0)
    (he : Even m) :
    |twistedSing χ m| ≤ singSeries m *
      ∏ p ∈ r.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ m ∧ 3 < p), 1 / ((p : ℝ) - 2) := by
  have hr : r ≠ 0 := NeZero.ne r
  set T := ∏' p : Nat.Primes, (if (p : ℕ) ∣ r then 1 else singFactor m p) with hT
  have hT0 : 0 ≤ T := tprod_nonneg fun p => by
    split_ifs
    · norm_num
    · exact singFactor_nonneg m p.2
  have hχ : |(χ (-1)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hloc := local_bound m he r hr
  rw [← int_gcd_eq] at hloc
  have hA0 : 0 ≤ (r : ℝ) / ((r.totient : ℝ) * ((r / Int.gcd m r).totient : ℝ)) := by
    positivity
  have hW : (∏ p ∈ r.primeFactors,
        singFactor m p * (if ¬ (p : ℤ) ∣ m ∧ 3 < p then 1 / ((p : ℝ) - 2) else 1)) =
      (∏ p ∈ r.primeFactors, singFactor m p) *
        ∏ p ∈ r.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ m ∧ 3 < p), 1 / ((p : ℝ) - 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_filter]
  rw [singSeries_split m hm r hr, ← hT]
  unfold twistedSing
  rw [← hT, abs_mul, abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hT0]
  calc |(χ (-1)).re| * |(ArithmeticFunction.moebius (r / Int.gcd m r) : ℝ)| *
        ((r : ℝ) / ((r.totient : ℝ) * ((r / Int.gcd m r).totient : ℝ))) * T
      ≤ 1 * (|(ArithmeticFunction.moebius (r / Int.gcd m r) : ℝ)| *
        ((r : ℝ) / ((r.totient : ℝ) * ((r / Int.gcd m r).totient : ℝ)))) * T := by
        rw [← mul_assoc]
        gcongr
    _ ≤ (∏ p ∈ r.primeFactors,
        singFactor m p * (if ¬ (p : ℤ) ∣ m ∧ 3 < p then 1 / ((p : ℝ) - 2) else 1)) * T := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hloc hT0
    _ = _ := by rw [hW]; ring

/-- P0082 page 363 case ii b, the sentence after display 21: if the product in display 21 is
not empty, that is some prime `p > 3` divides `r` but not `m`, then
`|𝔖~(m)| ≤ 𝔖(m) / 3`. PROVED. -/
private theorem display21_third {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (m : ℤ) (hm : m ≠ 0)
    (he : Even m) (hex : ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) :
    |twistedSing χ m| ≤ singSeries m / 3 := by
  obtain ⟨p, hp, hpr, hp3, hpm⟩ := hex
  set s := r.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ m ∧ 3 < p) with hs
  have hps : p ∈ s := by
    rw [hs, Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, hpr, NeZero.ne r⟩, hpm, hp3⟩
  have hfac : ∀ q ∈ s, 0 ≤ 1 / ((q : ℝ) - 2) ∧ 1 / ((q : ℝ) - 2) ≤ 1 / 3 := by
    intro q hq
    rw [hs, Finset.mem_filter] at hq
    have : (3 : ℝ) < q := by exact_mod_cast hq.2.2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
    have h4 : (5 : ℝ) ≤ q := by
      have h5 : 5 ≤ q := by
        have h3 : 3 < q := hq.2.2
        rcases Nat.lt_or_ge q 5 with h | h
        · interval_cases q
          exact absurd hqp (by decide)
        · exact h
      exact_mod_cast h5
    refine ⟨by apply div_nonneg <;> linarith, ?_⟩
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hprod : ∏ q ∈ s, 1 / ((q : ℝ) - 2) ≤ 1 / 3 := by
    rw [← Finset.mul_prod_erase s _ hps]
    have hrest : ∏ q ∈ s.erase p, 1 / ((q : ℝ) - 2) ≤ 1 :=
      Finset.prod_le_one₀ (fun q hq => (hfac q (Finset.mem_of_mem_erase hq)).1)
        (fun q hq => (hfac q (Finset.mem_of_mem_erase hq)).2.trans (by norm_num))
    have hrest0 : 0 ≤ ∏ q ∈ s.erase p, 1 / ((q : ℝ) - 2) :=
      Finset.prod_nonneg fun q hq => (hfac q (Finset.mem_of_mem_erase hq)).1
    calc 1 / ((p : ℝ) - 2) * ∏ q ∈ s.erase p, 1 / ((q : ℝ) - 2) ≤ 1 / 3 * 1 :=
          mul_le_mul (hfac p hps).2 hrest hrest0 (by norm_num)
      _ = 1 / 3 := by ring
  calc |twistedSing χ m| ≤ singSeries m * ∏ q ∈ s, 1 / ((q : ℝ) - 2) := display21 χ m hm he
    _ ≤ singSeries m * (1 / 3) := mul_le_mul_of_nonneg_left hprod (singSeries_nonneg m)
    _ = singSeries m / 3 := by ring

/-- P0082 page 363 case ii b, the trivial bound `|I~(m)| ≤ m` for display 13: each term
`(k (m - k))^(β - 1)` is at most one since `k (m - k) ≥ 1` and `β ≤ 1`, and there are fewer
than `m` terms. PROVED. -/
private theorem Itilde_abs_le (β P : ℝ) (hβ : β ≤ 1) (m : ℤ) (hm : 0 ≤ m) :
    |Itilde β P m| ≤ m := by
  unfold Itilde
  set s := (Finset.Ioo (0 : ℤ) m).filter
    (fun k : ℤ => P < (k : ℝ) ∧ (k : ℝ) < (m : ℝ) - P) with hs
  have hterm : ∀ k ∈ s, 0 ≤ ((k : ℝ) * ((m : ℝ) - (k : ℝ))) ^ (β - 1) ∧
      ((k : ℝ) * ((m : ℝ) - (k : ℝ))) ^ (β - 1) ≤ 1 := by
    intro k hk
    rw [hs, Finset.mem_filter, Finset.mem_Ioo] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1.1
    have hk2 : (1 : ℝ) ≤ (m : ℝ) - k := by
      have : k + 1 ≤ m := hk.1.2
      have : ((k + 1 : ℤ) : ℝ) ≤ m := by exact_mod_cast this
      push_cast at this; linarith
    have hb : (1 : ℝ) ≤ (k : ℝ) * ((m : ℝ) - k) := by nlinarith
    exact ⟨Real.rpow_nonneg (by linarith) _,
      Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)⟩
  have h0 : 0 ≤ ∑ k ∈ s, ((k : ℝ) * ((m : ℝ) - (k : ℝ))) ^ (β - 1) :=
    Finset.sum_nonneg fun k hk => (hterm k hk).1
  rw [abs_of_nonneg h0]
  have hle : ∑ k ∈ s, ((k : ℝ) * ((m : ℝ) - (k : ℝ))) ^ (β - 1) ≤ (s.card : ℝ) := by
    have := Finset.sum_le_card_nsmul s _ 1 fun k hk => (hterm k hk).2
    simpa using this
  have hcard : (s.card : ℤ) ≤ m := by
    have h1 : s.card ≤ (Finset.Ioo (0 : ℤ) m).card := Finset.card_filter_le _ _
    rw [Int.card_Ioo] at h1
    omega
  have hcardR : (s.card : ℝ) ≤ m := by exact_mod_cast hcard
  linarith

end LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082

end

-- Source LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelectedDecisions
section
namespace LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected
open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)

/-- The singular series of P0082 page 358 display 11,
`𝔖(m) = ∏_{p ∤ m} (1 - (p-1)⁻²) ∏_{p ∣ m} (1 + (p-1)⁻¹)`, as one product over all primes.
For odd `m` the factor at `p = 2` is zero. -/
private noncomputable def singularSeries (m : ℕ) : ℝ :=
  ∏' p : Nat.Primes,
    (if (p : ℕ) ∣ m then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- P0082 page 358 display 9 in the absent case: no primitive character of modulus at most
`P` has a real zero `σ` with `1 - a / log P ≤ σ < 1`. This is the first alternative of
`Decomp559b.SelectedRealZero` with its conductor `r = 1` dropped. -/
private def NoExceptionalReal (a P : ℝ) : Prop :=
  ∀ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
    1 ≤ q → (q : ℝ) ≤ P → χ.IsPrimitive →
      ∀ σ : ℝ, 1 - a / Real.log P ≤ σ → σ < 1 → χ.LFunction σ ≠ 0

/-- NAMED HYPOTHESIS. P0082 page 362, Lemma 7 case i: `𝔖(m) ≫ m / φ(m)` for
`m ≡ 0 mod 2`. Elementary; the paper states it without proof. -/
private def SingularSeriesEvenLowerBP : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → Even m →
    C * ((m : ℝ) / (m.totient : ℝ)) ≤ singularSeries m

/-- `exp(-x) ≤ 1/x` for `x > 0`. PROVED. -/
private theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le hx
  linarith [Real.add_one_le_exp x]

end LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected

end

-- Source LeanLab.ExceptionalSet.Prep1121SingSeries
section
namespace LeanLab.ExceptionalSet.UpJ200.Prep1121SingSeries
open Real
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (singularSeries SingularSeriesEvenLowerBP)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries SingSeriesLowerHyp)

/-- P0082 page 358 display 11 and page 362 case i, PROVED, the identity
`∏_{p ∣ m} p / (p - 1) = m / φ(m)` for `m ≥ 1`, written as a product over all primes with
factor one at `p ∤ m`. A Mathlib lookup around `Nat.totient_mul_prod_primeFactors`. -/
private theorem leaf_prod_primeFactors_ratio (m : ℕ) (hm : 1 ≤ m) :
    Multipliable (fun p : Nat.Primes =>
        if (p : ℕ) ∣ m then (p : ℝ) / ((p : ℝ) - 1) else 1) ∧
      ∏' p : Nat.Primes, (if (p : ℕ) ∣ m then (p : ℝ) / ((p : ℝ) - 1) else 1) =
        (m : ℝ) / (m.totient : ℝ) := by
  classical
  set s : Finset Nat.Primes := m.primeFactors.subtype Nat.Prime with hsdef
  have hsupp : ∀ p ∉ s, (if (p : ℕ) ∣ m then (p : ℝ) / ((p : ℝ) - 1) else 1) = 1 := by
    intro p hp
    have hnd : ¬ (p : ℕ) ∣ m := by
      intro hd
      apply hp
      rw [hsdef]
      exact (Finset.mem_subtype (p := Nat.Prime) (s := m.primeFactors)
        (a := (p : Subtype Nat.Prime))).mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, by omega⟩)
    simp [hnd]
  refine ⟨multipliable_of_ne_finset_one hsupp, ?_⟩
  rw [tprod_eq_prod hsupp, hsdef]
  refine Eq.trans (Finset.prod_subtype_eq_prod_filter (s := m.primeFactors) (p := Nat.Prime)
    (fun q : ℕ => if q ∣ m then (q : ℝ) / ((q : ℝ) - 1) else 1)) ?_
  rw [Finset.filter_true_of_mem (fun q hq => Nat.prime_of_mem_primeFactors hq)]
  rw [Finset.prod_congr rfl (fun q hq => ite_eq_left_of_eq_true _ _ (eq_true (Nat.dvd_of_mem_primeFactors hq)))]
  rw [Finset.prod_div_distrib]
  have hkey := Nat.totient_mul_prod_primeFactors m
  have hcast : ((m.totient : ℝ)) * ∏ q ∈ m.primeFactors, (q : ℝ) =
      (m : ℝ) * ∏ q ∈ m.primeFactors, ((q : ℝ) - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hkey
    simp only [Nat.cast_mul, Nat.cast_prod] at h
    rw [h]
    congr 1
    refine Finset.prod_congr rfl (fun q hq => ?_)
    have := (Nat.prime_of_mem_primeFactors hq).one_le
    rw [Nat.cast_sub this, Nat.cast_one]
  have hφ : (m.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have hden : ∏ q ∈ m.primeFactors, ((q : ℝ) - 1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
    linarith
  rw [div_eq_div_iff hden hφ]
  linarith [hcast]

/-- P0082 page 362 Lemma 7 case i: `𝔖(m) ≫ m / φ(m)` for even `m`, with the explicit
constant `exp(-2 Σ_{p > 2} (p - 1)⁻²)`. The named Prop `SingularSeriesEvenLowerBP`.
PROVED, with no named hypothesis. -/
private theorem singularSeriesEvenLowerBP_split : SingularSeriesEvenLowerBP := by
  refine ⟨13 / 20, by norm_num, ?_⟩
  intro m hm he
  change (13 / 20 : ℝ) * ((m : ℝ) / (m.totient : ℝ)) ≤ LeanLab.Perelli1996.Sing m
  rw [LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_absent_singular_even_euler m (by omega) he]
  exact LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_absent_singular_lower m (by omega) he

/-- The integer form `SingSeriesLowerHyp` of `DQLeafCoprimeSelectedDecisions`, the same
bound on page 362 case i, from the natural form. PROVED. -/
private theorem singSeriesLowerHyp_split : SingSeriesLowerHyp := by
  obtain ⟨C, hC, h⟩ := singularSeriesEvenLowerBP_split
  refine ⟨C, hC, ?_⟩
  intro m hm hev
  have hnn : 0 ≤ m := by omega
  have hk : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hnn
  have hk1 : 1 ≤ m.toNat := by omega
  have hkev : Even m.toNat := by
    rw [← hk] at hev; exact (Int.even_coe_nat _).mp hev
  have heq : singSeries m = singularSeries m.toNat := by
    unfold singSeries singularSeries
    refine tprod_congr (fun p => ?_)
    have hd : (((p : ℕ) : ℤ) ∣ m) ↔ (p : ℕ) ∣ m.toNat := by
      conv_lhs => rw [← hk]
      exact Int.natCast_dvd_natCast
    simp only [hd]
  rw [heq]
  exact h m.toNat hk1 hkev

end LeanLab.ExceptionalSet.UpJ200.Prep1121SingSeries

end

-- Source LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082
section
namespace LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082
open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries SingSeriesLowerHyp)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde)

/-- Final arithmetic of page 363 case ii b. With `|R - (m𝔖 + I~𝔖~)| ≤ C X D + E`,
`|I~ 𝔖~| ≤ m𝔖/3`, `m𝔖 ≥ c₀ X M / 2`, `E ≤ c₀ X M / 8` and `M ≥ 1`:
`R + C X D ≥ (c₀/8) X`. PROVED. -/
private theorem combine_ii_b (c₀ C X M mS IS R D E : ℝ) (hc₀ : 0 < c₀) (hX : 0 ≤ X) (hM : 1 ≤ M)
    (h : |R - (mS + IS)| ≤ C * X * D + E) (hIS : |IS| ≤ mS / 3)
    (hmS : c₀ * X * M / 2 ≤ mS) (hE : E ≤ X * M * c₀ / 8) :
    c₀ / 8 * X ≤ R + C * X * D := by
  have h' := (abs_le.mp h).1
  have hI := (abs_le.mp hIS).1
  have hk : 0 ≤ c₀ * X * (M - 1) := mul_nonneg (mul_nonneg hc₀.le hX) (sub_nonneg.mpr hM)
  nlinarith

end LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082

end

-- Source LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
section
namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 eC nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (singularSeries NoExceptionalReal SingularSeriesEvenLowerBP exp_neg_le_inv)

/-- P0015 page 361: `T(η) = Σ_{P<n≤X} e(nη)`. -/
private noncomputable def T (P X η : ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, eC (η * n)

/-- P0015 display (2.3): `S(χ,η) = Σ_{P<p≤X} (log p) χ(p) e(pη)`. -/
private noncomputable def Schi {q : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ q) (η : ℝ) : ℂ :=
  ∑ p ∈ (Ioc ⌊P⌋₊ ⌊X⌋₊).filter Nat.Prime, (Real.log p : ℂ) * χ (p : ZMod q) * eC (η * p)

open Classical in

/-- P0015 page 361, the line before (6.2): `S(χ₀,η) = T(η) + W(χ₀,η)` and `S(χ,η) = W(χ,η)` for
`χ ≠ χ₀`. The exceptional modification `(6.2~)` is not made, so this `W` is the one of (6.2). -/
private noncomputable def Wchi {q : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ q) (η : ℝ) : ℂ :=
  Schi P X χ η - if χ = 1 then T P X η else 0

/-- P0015 display (6.5), with `1/(rQ) = P/(rX)`:
`W(χ) = (∫_{-1/rQ}^{1/rQ} |W(χ,η)|² dη)^{1/2}` for `χ` of modulus `r`. -/
private noncomputable def Wnorm {r : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ r) : ℝ :=
  Real.sqrt (∫ η in (-(P / (r * X)))..(P / (r * X)), ‖Wchi P X χ η‖ ^ 2)

/-- P0015 display (6.9): `W = Σ_{q≤P} Σ*_χ W(χ)`, the inner sum over primitive `χ` mod `q`. -/
private noncomputable def mvW (P X : ℝ) : ℝ :=
  ∑ r ∈ Icc 1 ⌊P⌋₊, ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, Wnorm P X χ.1

/-- Ramanujan's sum `c_q(m) = Σ'_{h mod q} e(hm/q)`, P0015 page 354. -/
private noncomputable def ramanujan (q : ℕ) (m : ℤ) : ℂ :=
  ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q), eC ((h : ℝ) * m / q)

/-- The coefficient `μ(q)² φ(q)⁻² c_q(-n)` of the first term of P0015 display (6.4). -/
private noncomputable def mainWeight (q n : ℕ) : ℂ :=
  (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) *
    ramanujan q (-(n : ℤ))

/-- The integral `∫_{-1/qQ}^{1/qQ} T(η)² e(-nη) dη` of the first term of P0015 display (6.4). -/
private noncomputable def arcIntegral (P X : ℝ) (q n : ℕ) : ℂ :=
  ∫ η in (-(P / (q * X)))..(P / (q * X)), T P X η ^ 2 * eC (-(η * n))

open Classical in

/-- The sum `Σ^#_{x-h<n≤x}` of P0015 Lemma 4.3, restricted to `P < n ≤ X` as in the first display
of section 7: `χ(p) log p` at primes, minus `1` at every integer when `χ` is principal. These are
the coefficients of `W(χ,η)`. -/
private noncomputable def sharpSum {r : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ r) (x h : ℝ) : ℂ :=
  ∑ n ∈ (Ioc ⌊P⌋₊ ⌊X⌋₊).filter (fun n : ℕ => x - h < (n : ℝ) ∧ (n : ℝ) ≤ x),
    ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) - if χ = 1 then 1 else 0)

/-- Montgomery and Vaughan page 363 display 6.16, the signed coefficient in the existing natural frequency normalization. -/
private theorem mainWeight_eq_coefficient685 (q n : ℕ) : mainWeight q n =
    LeanLab.Perelli1996.Series320.coefficient n q := by
  have hram (q : ℕ) : ramanujan q (-(n : ℤ)) =
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n := by
    by_cases hq : q = 0
    · subst q
      simp [ramanujan, LeanLab.Perelli1996.Ramanujan103.ramanujanSum]
    have heq (m : ℤ) : ramanujan q m =
        LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
      unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
      apply Finset.sum_congr rfl
      intro a _
      unfold eC LeanLab.Perelli1996.Kernel.e
      congr 1
      push_cast
      ring
    rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q
      (-(n : ℤ)) (Nat.pos_of_ne_zero hq)]
    simp
  unfold mainWeight LeanLab.Perelli1996.Series320.coefficient
  rw [hram]
  push_cast
  rfl

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
namespace LeanLab.ExceptionalSet.Task694
open Finset
open LeanLab.ExceptionalSet.U1539 (Sp eC)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (Schi)

end LeanLab.ExceptionalSet.Task694
namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC Sp majorArcs)

/-- `conj e(x) = e(-x)`, used for `|T(η)|²` in P0015 display (6.7), page 362. -/
private lemma rem66_eC_conj (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

/-- `e(x+y) = e(x) e(y)`, used in P0015 displays (6.1) and (6.7), pages 361 and 362. -/
private lemma rem66_eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- `e` is continuous, for the integrals of P0015 display (6.7), page 362. -/
private lemma rem66_continuous_eC : Continuous eC := by
  unfold eC; fun_prop

/-- `e(m) = 1` for an integer `m`, the periodicity behind P0015 display (6.7), page 362. -/
private lemma rem66_eC_int (m : ℤ) : eC m = 1 := by
  unfold eC
  have : 2 * (π : ℂ) * Complex.I * ((m : ℝ) : ℂ) = m * (2 * π * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- `∫_0^1 e(kη) dη = [k = 0]`, the orthogonality behind P0015 display (6.7), page 362. -/
private lemma rem66_integral_eC_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, eC (k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hc : (2 * (π : ℂ) * Complex.I * k) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
    have h1 : (fun α : ℝ => eC (k * α)) =
        fun α : ℝ => Complex.exp ((2 * (π : ℂ) * Complex.I * k) * α) := by
      funext α; unfold eC; congr 1; push_cast; ring
    rw [h1, integral_exp_mul_complex hc]
    have h2 : Complex.exp (2 * (π : ℂ) * Complex.I * k) = 1 := by
      have := rem66_eC_int k; unfold eC at this; rw [← this]; congr 1
    simp [h2]

/-- `|T(η)|²` has period `1`, P0015 display (6.7), page 362. -/
private lemma rem66_T_periodic (P X : ℝ) : Function.Periodic (fun η => ‖T P X η‖ ^ 2) 1 := by
  intro η
  simp only [T]
  congr 2
  refine sum_congr rfl (fun m _ => ?_)
  rw [add_mul, one_mul, rem66_eC_add]
  rw [show eC (m : ℝ) = 1 from by exact_mod_cast rem66_eC_int (m : ℤ), mul_one]

/-- `T` is continuous, P0015 page 361. -/
private lemma rem66_T_cont (P X : ℝ) : Continuous (fun η => T P X η) := by
  unfold T
  have := rem66_continuous_eC
  fun_prop

/-- Parseval for `T`, P0015 display (6.7), page 362: `∫_0^1 |T(η)|² dη = Σ_{P<n≤X} 1`. -/
private lemma rem66_T_parseval (P X : ℝ) :
    ∫ η in (0 : ℝ)..1, ‖T P X η‖ ^ 2 = ((Ioc ⌊P⌋₊ ⌊X⌋₊).card : ℝ) := by
  set I := Ioc ⌊P⌋₊ ⌊X⌋₊
  have hpt : ∀ η : ℝ, ((‖T P X η‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ I, ∑ k ∈ I, eC ((((m : ℤ) - k : ℤ) : ℝ) * η) := by
    intro η
    push_cast
    rw [← Complex.mul_conj', T, map_sum, sum_mul_sum]
    refine sum_congr rfl (fun m _ => sum_congr rfl (fun k _ => ?_))
    rw [rem66_eC_conj, ← rem66_eC_add]; congr 1; ring
  have hc : ((∫ η in (0 : ℝ)..1, ‖T P X η‖ ^ 2 : ℝ) : ℂ) = (I.card : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    have hint : ∀ m k : ℕ, IntervalIntegrable
        (fun η : ℝ => eC ((((m : ℤ) - k : ℤ) : ℝ) * η)) MeasureTheory.volume 0 1 := by
      intro m k
      have := rem66_continuous_eC
      exact (by fun_prop : Continuous (fun η : ℝ => eC ((((m : ℤ) - k : ℤ) : ℝ) * η))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum (fun m _ => by
      have := rem66_continuous_eC
      exact (by fun_prop : Continuous (fun η : ℝ => ∑ k ∈ I, eC ((((m : ℤ) - k : ℤ) : ℝ) * η))).intervalIntegrable 0 1)]
    simp_rw [intervalIntegral.integral_finsetSum (fun k _ => hint _ k), rem66_integral_eC_int]
    simp [sub_eq_zero]
  exact_mod_cast hc

/-- P0015 display (6.7), page 362, PROVED.
`∫_{-1/qQ}^{1/qQ} |T(η)|² dη ≤ ∫_0^1 |T(η)|² dη = Σ_{P<n≤X} 1 ≤ X`, for `2/(qQ) ≤ 1`. -/
private theorem rem66_T_L2 (P X : ℝ) (q : ℕ) (hq : 1 ≤ q) (hP : 0 ≤ P) (hX : 0 < X) (hPX : 2 * P ≤ X) :
    ∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2 ≤ X := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ha0 : 0 ≤ P / (q * X) := by positivity
  have ha : P / (q * X) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hcont : Continuous (fun η => ‖T P X η‖ ^ 2) := by
    have := rem66_T_cont P X; fun_prop
  calc ∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2
      ≤ ∫ η in (-(1 / 2 : ℝ))..(1 / 2), ‖T P X η‖ ^ 2 := by
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) ha ?_
          (hcont.intervalIntegrable _ _)
        exact Filter.Eventually.of_forall (fun η => by positivity)
    _ = ∫ η in (0 : ℝ)..1, ‖T P X η‖ ^ 2 := by
        have := (rem66_T_periodic P X).intervalIntegral_add_eq (-(1 / 2)) 0
        norm_num at this ⊢
        exact this
    _ = ((Ioc ⌊P⌋₊ ⌊X⌋₊).card : ℝ) := rem66_T_parseval P X
    _ ≤ X := by
        rw [Nat.card_Ioc]
        calc ((⌊X⌋₊ - ⌊P⌋₊ : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
          _ ≤ X := Nat.floor_le hX.le

/-- `|e(x)| = 1`, used in the Cauchy Schwarz step of P0015 display (6.6), page 362. -/
private lemma rem66_norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show 2 * (π : ℂ) * Complex.I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- P0015 page 361, the harmless condition `p > P`: for `q ≤ P` every prime `p > P` is prime to
`q`, so `W(χ,η) = W(χ*,η)` with `χ*` the primitive character inducing `χ`. PROVED. -/
private lemma rem66_wchi_primitive (P X : ℝ) {q : ℕ} (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P)
    (χ : DirichletCharacter ℂ q) (η : ℝ) :
    Wchi P X χ η = Wchi P X χ.primitiveCharacter η := by
  have : NeZero q := ⟨by omega⟩
  have hone : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
    have : NeZero q := ⟨by omega⟩
    exact DirichletCharacter.changeLevel_eq_one_iff _
  have hS : Schi P X χ η = Schi P X χ.primitiveCharacter η := by
    unfold Schi
    refine sum_congr rfl (fun p hp => ?_)
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hPp : ⌊P⌋₊ < p := (mem_Ioc.mp hpI).1
    have hqf : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    have hcop : Nat.Coprime p q := by
      rw [Nat.Prime.coprime_iff_not_dvd hpp]
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hic : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have := χ.primitiveCharacter_apply_of_isCoprime hic
    push_cast at this
    rw [this]
  unfold Wchi
  rw [hS]
  by_cases h : χ = 1
  · simp only [h, hone.mp h, ite_true]
  · have h' : ¬ χ.primitiveCharacter = 1 := fun h' => h (hone.mpr h')
    simp only [h, h', ite_false]

/-- `W(χ,η)` is continuous in `η`, P0015 page 361. -/
private lemma rem66_wchi_cont (P X : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Continuous (fun η => Wchi P X χ η) := by
  unfold Wchi Schi
  have := rem66_continuous_eC
  have := rem66_T_cont P X
  split_ifs <;> fun_prop

/-- The Cauchy Schwarz inequality on an interval, used in P0015 display (6.6), page 362. -/
private lemma rem66_cs_real (a b : ℝ) (hab : a ≤ b) (u v : ℝ → ℝ) (hu : Continuous u)
    (hv : Continuous v) :
    ∫ x in a..b, u x * v x ≤
      Real.sqrt (∫ x in a..b, u x ^ 2) * Real.sqrt (∫ x in a..b, v x ^ 2) := by
  set A := ∫ x in a..b, u x ^ 2
  set B := ∫ x in a..b, v x ^ 2
  set C := ∫ x in a..b, u x * v x
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have h0 : 0 ≤ ∫ x in a..b, (t * u x - v x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hexp : ∫ x in a..b, (t * u x - v x) ^ 2 = t ^ 2 * A - 2 * t * C + B := by
      have e : (fun x => (t * u x - v x) ^ 2) =
          fun x => (t ^ 2 * u x ^ 2 - 2 * t * (u x * v x)) + v x ^ 2 := by
        funext x; ring
      rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _
    linarith [hexp ▸ h0]
  have hC2 : C ^ 2 ≤ A * B := by
    rcases hA.lt_or_eq with hA' | hA'
    · have := hquad (C / A)
      have e : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp; ring
      rw [e, sub_nonneg, div_le_iff₀ hA'] at this
      linarith
    · by_contra hcon
      have hC0 : C ≠ 0 := by
        intro h; rw [h, ← hA'] at hcon; simp at hcon
      have := hquad ((B + 1) / C)
      rw [← hA'] at this
      have e : ((B + 1) / C) ^ 2 * 0 - 2 * ((B + 1) / C) * C + B = -B - 2 := by
        field_simp; ring
      rw [e] at this
      linarith
  calc C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC2
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-- Cauchy Schwarz for `∫ f g e(-nη) dη`, the form used in P0015 display (6.6), page 362. -/
private lemma rem66_cs_complex (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℂ) (hf : Continuous f)
    (hg : Continuous g) (n : ℕ) :
    ‖∫ η in a..b, f η * g η * eC (-(η * n))‖ ≤
      Real.sqrt (∫ η in a..b, ‖f η‖ ^ 2) * Real.sqrt (∫ η in a..b, ‖g η‖ ^ 2) := by
  calc ‖∫ η in a..b, f η * g η * eC (-(η * n))‖
      ≤ ∫ η in a..b, ‖f η * g η * eC (-(η * n))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ η in a..b, ‖f η‖ * ‖g η‖ := by
        refine intervalIntegral.integral_congr (fun η _ => ?_)
        simp only [norm_mul, rem66_norm_eC, mul_one]
    _ ≤ _ := rem66_cs_real a b hab _ _ (by fun_prop) (by fun_prop)

/-- P0015 display (6.5) and page 362: for the conductor `r ∣ q`, `1/(qQ) ≤ 1/(rQ)`, so
`(∫_{-1/qQ}^{1/qQ} |W(χ,η)|² dη)^{1/2} ≤ W(χ*)`, using `W(χ,η) = W(χ*,η)`. -/
private lemma rem66_wnorm_mono (P X : ℝ) {q : ℕ} (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (hX : 0 < X)
    (χ : DirichletCharacter ℂ q) :
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)), ‖Wchi P X χ η‖ ^ 2) ≤
      Wnorm P X χ.primitiveCharacter := by
  have : NeZero q := ⟨by omega⟩
  unfold Wnorm
  apply Real.sqrt_le_sqrt
  have hr : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hrq : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hP : 0 < P := lt_of_lt_of_le (by exact_mod_cast hq) hqP
  have hr1 : (1 : ℝ) ≤ χ.conductor := by exact_mod_cast hr
  have hrq' : (χ.conductor : ℝ) ≤ q := by exact_mod_cast hrq
  have ha0 : 0 ≤ P / (q * X) := by positivity
  have hle : P / (q * X) ≤ P / (χ.conductor * X) := by
    apply div_le_div_of_nonneg_left hP.le (by positivity)
    exact mul_le_mul_of_nonneg_right hrq' hX.le
  have hcont : Continuous (fun η => ‖Wchi P X χ.primitiveCharacter η‖ ^ 2) := by
    have := rem66_wchi_cont P X χ.primitiveCharacter; fun_prop
  have heq : (fun η => ‖Wchi P X χ η‖ ^ 2) =
      fun η => ‖Wchi P X χ.primitiveCharacter η‖ ^ 2 := by
    funext η; rw [rem66_wchi_primitive P X hq hqP χ η]
  rw [heq]
  refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) hle ?_
    (hcont.intervalIntegrable _ _)
  exact Filter.Eventually.of_forall (fun η => by positivity)

/-- P0015 display (6.6), page 362, the first sum, PROVED. Cauchy Schwarz on
`∫ T(η) W(χ,η) e(-nη) dη`, together with `W(χ,η) = W(χ*,η)` for primes `p > P ≥ q`,
`1/(qQ) ≤ 1/(rQ)` for the conductor `r ∣ q`, and `|μ(q)| = μ(q)²`. -/
private theorem rem66_cs_second (P X : ℝ) (q n : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (hX : 0 < X) :
    ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n))))‖ ≤
      2 * Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2) *
        ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) := by
  classical
  have : NeZero q := ⟨by omega⟩
  letI := Fintype.ofFinite (DirichletCharacter ℂ q)
  have hP : 0 < P := lt_of_lt_of_le (by exact_mod_cast hq) hqP
  have ha : -(P / (q * X)) ≤ P / (q * X) := by
    have : 0 ≤ P / (q * X) := by positivity
    linarith
  set T2 := Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2)
  have hT2 : 0 ≤ T2 := Real.sqrt_nonneg _
  have hI : ∀ χ : DirichletCharacter ℂ q,
      ‖∫ η in (-(P / (q * X)))..(P / (q * X)), T P X η * Wchi P X χ η * eC (-(η * n))‖ ≤
        T2 * Wnorm P X χ.primitiveCharacter := fun χ =>
    (rem66_cs_complex _ _ ha _ _ (rem66_T_cont P X) (rem66_wchi_cont P X χ) n).trans
      (mul_le_mul_of_nonneg_left (rem66_wnorm_mono P X hq hqP hX χ) hT2)
  have habs : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 := by
    rw [← Int.cast_abs, ← Int.cast_pow, ArithmeticFunction.abs_moebius,
      ArithmeticFunction.moebius_sq]
  have hmu : ‖(2 * ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℂ) ^ 2))‖ =
      2 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast, habs]
    norm_num
    ring

  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, norm_mul, hmu]
  calc 2 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
        ‖∑ χ : DirichletCharacter ℂ q, (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) *
          ∫ η in (-(P / (q * X)))..(P / (q * X)), T P X η * Wchi P X χ η * eC (-(η * n))‖
      ≤ 2 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
        ∑ χ : DirichletCharacter ℂ q, ‖(∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ *
          (T2 * Wnorm P X χ.primitiveCharacter) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum (fun χ _ => ?_))
        rw [norm_mul ((∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))))]
        exact mul_le_mul_of_nonneg_left (hI χ) (norm_nonneg _)
    _ = _ := by
        simp only [mul_sum]
        refine sum_congr rfl (fun χ _ => by ring)

/-- P0015 display (6.6), page 362, the second sum, PROVED. Cauchy Schwarz on
`∫ W(χ,η) W(χ',η) e(-nη) dη`, with `W(χ,η) = W(χ*,η)` and `1/(qQ) ≤ 1/(rQ)`. -/
private theorem rem66_cs_third (P X : ℝ) (q n : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (hX : 0 < X) :
    ‖(1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖ ≤ (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) := by
  classical
  have : NeZero q := ⟨by omega⟩
  letI := Fintype.ofFinite (DirichletCharacter ℂ q)
  have hP : 0 < P := lt_of_lt_of_le (by exact_mod_cast hq) hqP
  have ha : -(P / (q * X)) ≤ P / (q * X) := by
    have : 0 ≤ P / (q * X) := by positivity
    linarith
  have hI : ∀ χ χ' : DirichletCharacter ℂ q,
      ‖∫ η in (-(P / (q * X)))..(P / (q * X)), Wchi P X χ η * Wchi P X χ' η * eC (-(η * n))‖ ≤
        Wnorm P X χ.primitiveCharacter * Wnorm P X χ'.primitiveCharacter := fun χ χ' =>
    (rem66_cs_complex _ _ ha _ _ (rem66_wchi_cont P X χ) (rem66_wchi_cont P X χ') n).trans
      (mul_le_mul (rem66_wnorm_mono P X hq hqP hX χ) (rem66_wnorm_mono P X hq hqP hX χ')
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hphi : ‖(1 / ((q.totient : ℂ) ^ 2))‖ = 1 / (q.totient : ℝ) ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_natCast, norm_one]

  simp only [finsum_eq_sum_of_fintype]
  rw [norm_mul, hphi]
  gcongr
  refine (norm_sum_le _ _).trans (sum_le_sum (fun χ _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun χ' _ => ?_))
  rw [norm_mul ((∑ hr66 ∈ Finset.range (q), ((χ * χ')) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ'⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))))]
  exact (mul_le_mul_of_nonneg_left (hI χ χ') (norm_nonneg ((∑ hr66 ∈ Finset.range (q), ((χ * χ')) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) *
    (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ'⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))))).trans (le_of_eq (by ring))

/-- Orthogonality of the characters mod `q`, used for P0015 page 361 before (6.1):
`Σ_χ χ̄(h) χ(b) = φ(q)` if `h = b` and `0` otherwise, for a unit `b`. -/
private lemma rem66_char_orth {q : ℕ} [NeZero q] (h : ZMod q) {b : ZMod q} (hb : IsUnit b) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ h * χ b = if h = b then (q.totient : ℂ) else 0 := by
  by_cases hh : IsUnit h
  · have hinv : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ h = χ h⁻¹ := by
      intro χ
      rw [MulChar.inv_apply_eq_inv']
      have h1 : χ h * χ h⁻¹ = 1 := by
        rw [← map_mul, ZMod.mul_inv_of_unit h hh, map_one]
      exact inv_eq_of_mul_eq_one_right h1
    simp_rw [hinv]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hh b
  · have h0 : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ h = 0 := by
      intro χ; rw [MulChar.inv_apply_eq_inv', χ.map_nonunit hh, inv_zero]
    simp only [h0, zero_mul, sum_const_zero]
    rw [ite_eq_right_iff.mpr]; rintro rfl; exact absurd hb hh

/-- P0015 page 361, the display before (6.1), PROVED: for `b` prime to `q`,
`e(b/q) = φ(q)⁻¹ Σ_χ χ(b) τ(χ̄)`, used with `b = pa`. -/
private theorem rem66_expand_61 (q : ℕ) (hq : 1 ≤ q) (b : ℕ) (hb : Nat.Coprime b q) :
    eC ((b : ℝ) / q) =
      1 / (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, χ (b : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) := by
  have : NeZero q := ⟨by omega⟩
  have hφ : (q.totient : ℂ) ≠ 0 := by
    have := Nat.totient_pos.mpr (show 0 < q by omega); exact_mod_cast this.ne'
  have hbu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb

  have hin : ∀ h ∈ range q, ∑ χ : DirichletCharacter ℂ q,
      χ (b : ZMod q) * (χ⁻¹ (h : ZMod q) * eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q)) =
      (if h = b % q then (q.totient : ℂ) else 0) * eC ((h : ℝ) / q) := by
    intro h hh
    have hlt : h < q := mem_range.mp hh
    rw [show (fun χ : DirichletCharacter ℂ q =>
        χ (b : ZMod q) * (χ⁻¹ (h : ZMod q) * eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q))) =
        fun χ => (χ⁻¹ (h : ZMod q) * χ (b : ZMod q)) * eC ((h : ℝ) / q) by
      funext χ; push_cast; ring_nf]
    rw [← sum_mul, rem66_char_orth _ hbu]
    congr 1
    have : ((h : ZMod q) = (b : ZMod q)) ↔ h = b % q := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt]
    simp only [this]
  have hsum : ∑ χ : DirichletCharacter ℂ q, χ (b : ZMod q) *
      ∑ h ∈ range q, χ⁻¹ (h : ZMod q) * eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q) =
      ∑ h ∈ range q, ∑ χ : DirichletCharacter ℂ q,
        χ (b : ZMod q) * (χ⁻¹ (h : ZMod q) * eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q)) := by
    simp_rw [mul_sum]; exact sum_comm
  rw [hsum, sum_congr rfl hin]
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq' (range q) (b % q)]
  simp only [mem_range, Nat.mod_lt b (show 0 < q by omega), ite_true]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hφ, one_mul]
  have hdiv : (b : ℝ) / q = ((b / q : ℕ) : ℝ) + ((b % q : ℕ) : ℝ) / q := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hb' : (b : ℝ) = ((b / q : ℕ) : ℝ) * q + ((b % q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod' b q).symm
    rw [hb']
    field_simp
  rw [hdiv, rem66_eC_add]
  rw [show eC ((b / q : ℕ) : ℝ) = 1 from by exact_mod_cast rem66_eC_int ((b / q : ℕ) : ℤ), one_mul]

/-- `Σ_{k<m} e(k/m) = [m = 1]`, used for Lemma 5.2 of P0015, page 358. -/
private lemma rem66_geom (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range m, eC ((k : ℝ) / m) = if m = 1 then 1 else 0 := by
  split_ifs with h1
  · subst h1; simp [eC]
  · have hm0 : m ≠ 0 := by omega
    have hz := Complex.isPrimitiveRoot_exp m hm0
    have hk : ∀ k : ℕ, eC ((k : ℝ) / m) = (Complex.exp (2 * π * Complex.I / m)) ^ k := by
      intro k
      rw [← Complex.exp_nat_mul]; unfold eC; congr 1; push_cast; ring
    simp_rw [hk]
    exact hz.geom_sum_eq_zero (by omega)

/-- `Σ_{d ∣ g} μ(d) = [g = 1]`, used for Lemma 5.2 of P0015, page 358. -/
private lemma rem66_sum_moebius (g : ℕ) :
    ∑ d ∈ g.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h2 : ((∑ d ∈ g.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) =
      ((if g = 1 then 1 else 0 : ℤ) : ℂ) := by rw [h]
  push_cast at h2
  exact h2

/-- `Σ_{h<q, d ∣ h} e(h/q) = [d = q]` for `d ∣ q`, used for Lemma 5.2 of P0015, page 358. -/
private lemma rem66_dvd_sum (q d : ℕ) (hq : 1 ≤ q) (hd : d ∣ q) :
    ∑ h ∈ (range q).filter (fun h => d ∣ h), eC ((h : ℝ) / q) = if d = q then 1 else 0 := by
  obtain ⟨m, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have hm0 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have e1 : ∑ h ∈ (range (d * m)).filter (fun h => d ∣ h), eC ((h : ℝ) / (d * m : ℕ)) =
      ∑ k ∈ range m, eC ((k : ℝ) / m) := by
    symm
    refine Finset.sum_nbij (fun k => d * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_filter, mem_range]
      rw [mem_range] at hk
      exact ⟨Nat.mul_lt_mul_of_pos_left hk hd0, dvd_mul_right d k⟩
    · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hd0 hab
    · intro h hh
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hh
      obtain ⟨hlt, k, rfl⟩ := hh
      refine ⟨k, ?_, rfl⟩
      simp only [mem_coe, mem_range]
      exact Nat.lt_of_mul_lt_mul_left hlt
    · intro k _
      congr 1
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      push_cast; field_simp
  rw [e1, rem66_geom m hm0]
  congr 1
  apply propext
  constructor
  · rintro rfl; simp
  · intro h; exact (Nat.mul_eq_left hd0.ne').mp h.symm |> fun h' => by omega

/-- P0015 Lemma 5.2, page 358, for the principal character, PROVED.
`τ(χ̄₀) = c_q(1) = μ(q)`, the case `r = 1` of Lemma 5.2, equally (5.2) with `m = 1`; by
`Σ_{d ∣ (h,q)} μ(d) = [(h,q) = 1]` and `Σ_{k<m} e(k/m) = [m = 1]`. -/
private theorem rem66_tau_principal (q : ℕ) (hq : 1 ≤ q) :
    (∑ hr66 ∈ Finset.range (q), ((1 : DirichletCharacter ℂ q)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  rw [inv_one]

  have h1 : ∀ h ∈ range q, (1 : DirichletCharacter ℂ q) (h : ZMod q) *
      eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q) =
      ∑ d ∈ (Nat.gcd h q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * eC ((h : ℝ) / q) := by
    intro h _
    rw [← sum_mul, rem66_sum_moebius]
    have e : eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q) = eC ((h : ℝ) / q) := by push_cast; rw [mul_one]
    rw [e]
    by_cases hc : Nat.Coprime h q
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime h q).mpr hc)]
      have hc' : Nat.gcd h q = 1 := hc
      simp [hc']
    · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
      have hc' : Nat.gcd h q ≠ 1 := hc
      simp [hc']
  rw [sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := q.divisors) (s' := fun d => (range q).filter (fun h => d ∣ h))]
  · simp_rw [← mul_sum]
    rw [sum_congr rfl (fun d hd => by rw [rem66_dvd_sum q d hq (Nat.dvd_of_mem_divisors hd)])]
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' q.divisors q]
    simp only [Nat.mem_divisors, dvd_refl, ne_eq, true_and]
    rw [if_pos (by omega)]
  · intro h d
    simp only [mem_range, Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    have hg : Nat.gcd h q ≠ 0 := (Nat.gcd_pos_of_pos_right h (by omega)).ne'
    constructor
    · rintro ⟨hh, ⟨hdh, hdq⟩, _⟩; exact ⟨⟨hh, hdh⟩, hdq, by omega⟩
    · rintro ⟨⟨hh, hdh⟩, hdq, _⟩; exact ⟨hh, ⟨hdh, hdq⟩, hg⟩

/-- P0015 displays (6.1) and (6.2), page 361, PROVED from the expansion of `e(pa/q)` and
Lemma 5.2. Since every prime `p > P ≥ q` is prime to `q`,
`S(a/q + η) = φ(q)⁻¹ Σ_χ χ(a) τ(χ̄) S(χ,η)`, (6.1); then `S(χ₀,η) = T(η) + W(χ₀,η)` and
`τ(χ̄₀) = μ(q)` give (6.2). No exceptional term is split off, as `W(χ,η)` here keeps it. -/
private theorem rem66_expand_62 (P X : ℝ) (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (a : ℕ)
    (ha : Nat.Coprime a q) (η : ℝ) :
    Sp P X ((a : ℝ) / q + η) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * T P X η +
        1 / (q.totient : ℂ) *
          ∑ᶠ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * Wchi P X χ η := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hqf : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
  rw [finsum_eq_sum_of_fintype]
  have hstep : Sp P X ((a : ℝ) / q + η) = 1 / (q.totient : ℂ) *
      ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * Schi P X χ η := by
    unfold Sp Schi
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun p hp => ?_)
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hPp : ⌊P⌋₊ < p := (mem_Ioc.mp hpI).1
    have hcop : Nat.Coprime p q := by
      rw [Nat.Prime.coprime_iff_not_dvd hpp]
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have he : eC (((a : ℝ) / q + η) * p) = eC (((p * a : ℕ) : ℝ) / q) * eC (η * p) := by
      rw [← rem66_eC_add]; congr 1; push_cast; ring
    rw [he, rem66_expand_61 q hq (p * a) (Nat.coprime_mul_iff_left.mpr ⟨hcop, ha⟩), mul_sum, sum_mul, mul_sum]
    refine sum_congr rfl (fun χ _ => ?_)
    push_cast
    rw [map_mul]
    rw [← Finset.mul_sum]
    ring
  rw [hstep]
  have hS : ∀ χ : DirichletCharacter ℂ q,
      Schi P X χ η = Wchi P X χ η + if χ = 1 then T P X η else 0 := by
    intro χ; unfold Wchi; ring
  simp_rw [hS, mul_add, sum_add_distrib]
  have hone : ∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (if χ = 1 then T P X η else 0) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) * T P X η := by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' univ (1 : DirichletCharacter ℂ q)]
    simp only [mem_univ, ite_true]
    have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
    rw [MulChar.one_apply hu, rem66_tau_principal q hq, one_mul]
  rw [hone]
  ring

/-- `S(α)` of P0015 display (2.2) is continuous. -/
private lemma rem66_Sp_cont (P X : ℝ) : Continuous (fun α => Sp P X α) := by
  unfold Sp
  have := rem66_continuous_eC
  fun_prop

/-- `e(-(a/q + η)n) = e(-an/q) e(-ηn)`, P0015 display (6.4), page 362. -/
private lemma rem66_eC_split (a q : ℕ) (n : ℕ) (η : ℝ) :
    eC (-(((a : ℝ) / q + η) * n)) = eC ((a : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / q) * eC (-(η * n)) := by
  rw [← rem66_eC_add]; congr 1; push_cast; ring

/-- `Σ'_a χ(a) e(am/q) = c_χ(m)`, the sum over `a` in P0015 display (6.4), page 362, since
`χ(a) = 0` off the reduced residues. -/
private lemma rem66_coprime_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        χ (a : ZMod q) * eC ((a : ℝ) * m / q) = (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) := by

  refine Finset.sum_filter_of_ne (fun a _ h => ?_)
  by_contra hc
  apply h
  have : ¬ IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]; exact hc
  rw [χ.map_nonunit this, zero_mul]

/-- P0015 displays (6.3) and (6.4), page 362, PROVED from (6.2): square (6.2), multiply by
`e(-nα) = e(-na/q) e(-nη)`, integrate over `|η| ≤ 1/(qQ)` and sum over reduced `a`. -/
private theorem rem66_expand_64 (P X : ℝ) (q n : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) :
    (∑ a ∈ (range (q)).filter (fun a => Nat.Coprime a (q)),
    ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))),
      Sp (P) (X) ((a : ℝ) / (q) + η) ^ 2 * eC (-(((a : ℝ) / (q) + η) * (n)))) =
      mainWeight q n * arcIntegral P X q n + (2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n)))) := by
  classical
  have : NeZero q := ⟨by omega⟩
  set c := P / (q * X)
  set A := (range q).filter (fun a => Nat.Coprime a q)
  set μq : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ)
  set φq : ℂ := (q.totient : ℂ)
  set E : ℕ → ℂ := fun a => eC ((a : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / q)
  set τ : DirichletCharacter ℂ q → ℂ := fun χ => (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))
  have hTc := rem66_T_cont P X
  have hWc := fun χ : DirichletCharacter ℂ q => rem66_wchi_cont P X χ
  have hec := rem66_continuous_eC
  have key : ∀ a ∈ A, ∫ η in (-c)..c, Sp P X ((a : ℝ) / q + η) ^ 2 * eC (-(((a : ℝ) / q + η) * n)) =
      μq ^ 2 / φq ^ 2 * E a * (∫ η in (-c)..c, T P X η ^ 2 * eC (-(η * n))) +
      2 * μq / φq ^ 2 * ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q) * E a) * τ χ *
        (∫ η in (-c)..c, T P X η * Wchi P X χ η * eC (-(η * n))) +
      1 / φq ^ 2 * ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
        ((χ * χ') (a : ZMod q) * E a) * τ χ * τ χ' *
          (∫ η in (-c)..c, Wchi P X χ η * Wchi P X χ' η * eC (-(η * n))) := by
    intro a ha
    have hcop : Nat.Coprime a q := (mem_filter.mp ha).2
    have hpt : ∀ η : ℝ, Sp P X ((a : ℝ) / q + η) ^ 2 * eC (-(((a : ℝ) / q + η) * n)) =
        μq ^ 2 / φq ^ 2 * E a * (T P X η ^ 2 * eC (-(η * n))) +
        2 * μq / φq ^ 2 * ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q) * E a) * τ χ *
          (T P X η * Wchi P X χ η * eC (-(η * n))) +
        1 / φq ^ 2 * ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
          ((χ * χ') (a : ZMod q) * E a) * τ χ * τ χ' *
            (Wchi P X χ η * Wchi P X χ' η * eC (-(η * n))) := by
      intro η
      rw [rem66_expand_62 P X q hq hqP a hcop η, finsum_eq_sum_of_fintype, rem66_eC_split]
      set B := ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * Wchi P X χ η
      set e := eC (-(η * n))
      have h1 : (μq / φq * T P X η + 1 / φq * B) ^ 2 * (E a * e) =
          μq ^ 2 / φq ^ 2 * E a * (T P X η ^ 2 * e) + 2 * μq / φq ^ 2 * (B * (T P X η * E a * e)) +
            1 / φq ^ 2 * (B * B * (E a * e)) := by ring
      have h2 : B * (T P X η * E a * e) = ∑ χ : DirichletCharacter ℂ q,
          (χ (a : ZMod q) * E a) * τ χ * (T P X η * Wchi P X χ η * e) := by
        rw [sum_mul]; refine sum_congr rfl (fun χ _ => by simp only [τ]; ring)
      have h3 : B * B * (E a * e) = ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
          ((χ * χ') (a : ZMod q) * E a) * τ χ * τ χ' * (Wchi P X χ η * Wchi P X χ' η * e) := by
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl (fun χ _ => ?_)
        rw [sum_mul]
        refine sum_congr rfl (fun χ' _ => ?_)
        simp only [τ, MulChar.mul_apply]; ring
      rw [h1, h2, h3]
    have hi : ∀ f : ℝ → ℂ, Continuous f → IntervalIntegrable f MeasureTheory.volume (-c) c :=
      fun f hf => hf.intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun η _ => hpt η)]
    rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun χ _ => hi _ (by fun_prop)),
      intervalIntegral.integral_finsetSum (fun χ _ => hi _ (by fun_prop))]
    simp only [intervalIntegral.integral_const_mul]
    congr 2
    refine sum_congr rfl (fun χ _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun χ' _ => hi _ (by fun_prop))]
    simp only [intervalIntegral.integral_const_mul]
  unfold mainWeight arcIntegral ramanujan
  simp only [finsum_eq_sum_of_fintype]
  rw [sum_congr rfl key, sum_add_distrib, sum_add_distrib]
  congr 1
  congr 1
  · rw [← sum_mul, ← mul_sum]
    congr 2
    simp only [μq, φq]
    push_cast
    ring
  · rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl (fun χ _ => ?_)
    rw [← sum_mul, ← sum_mul, rem66_coprime_sum]
  · rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl (fun χ _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun χ' _ => ?_)
    rw [← sum_mul, ← sum_mul, ← sum_mul, rem66_coprime_sum]

/-- The major arcs are even mod 1, P0015 page 355: `α ∈ 𝔐` iff `α + 1 ∈ 𝔐`. -/
private lemma rem66_majorArcs_add_one (P X α : ℝ) : α ∈ majorArcs P X ↔ α + 1 ∈ majorArcs P X := by
  constructor
  · rintro ⟨q, a, h1, h2, h3, h4⟩
    refine ⟨q, a + q, h1, h2, ?_, ?_⟩
    · rw [Int.gcd_comm] at h3 ⊢
      simpa [Int.gcd_comm] using h3
    · convert h4 using 2; push_cast; ring
  · rintro ⟨q, a, h1, h2, h3, h4⟩
    refine ⟨q, a - q, h1, h2, ?_, ?_⟩
    · simpa [Int.gcd_comm] using h3
    · convert h4 using 2; push_cast; ring

/-- The union `𝔐` of P0015 page 355 is measurable. -/
private lemma rem66_majorArcs_meas (P X : ℝ) : MeasurableSet (majorArcs P X) := by
  have : majorArcs P X = ⋃ q : ℕ, ⋃ a : ℤ,
      {α : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Int.gcd a q = 1 ∧ |q * α - a| ≤ P / X} := by
    ext α; simp [majorArcs]
  rw [this]
  refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a => ?_))
  by_cases h : 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Int.gcd a q = 1
  · have e : {α : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Int.gcd a q = 1 ∧ |q * α - a| ≤ P / X} =
        {α : ℝ | |q * α - a| ≤ P / X} := by
      ext α; simp [h.1, h.2.1, h.2.2]
    rw [e]
    exact measurableSet_le (by fun_prop) measurable_const
  · have e : {α : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Int.gcd a q = 1 ∧ |q * α - a| ≤ P / X} = ∅ := by
      ext α; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h'; exact h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    rw [e]; exact MeasurableSet.empty

/-- `α ∈ 𝔐(q,a)` iff `|qα - a| ≤ P/X`, P0015 page 355. -/
private lemma rem66_arc_iff (P X : ℝ) (q a : ℕ) (hq : 1 ≤ q) (α : ℝ) :
    α ∈ (Set.Icc (((a) : ℝ) / (q) - (P) / ((q) * (X))) (((a) : ℝ) / (q) + (P) / ((q) * (X)))) ↔ |(q : ℝ) * α - a| ≤ P / X := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (a : ℝ) / q - P / (q * X) = ((a : ℝ) - P / X) / q := by
    rw [sub_div, div_div, mul_comm X]
  have e2 : (a : ℝ) / q + P / (q * X) = ((a : ℝ) + P / X) / q := by
    rw [add_div, div_div, mul_comm X]

  rw [Set.mem_Icc, e1, e2, div_le_iff₀ hq0, le_div_iff₀ hq0, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- P0015 page 355, PROVED: the major arcs are non overlapping, since for distinct reduced
fractions `|a/q - a'/q'| ≥ 1/(qq') > 1/(qQ) + 1/(q'Q)` once `8P² ≤ X`. -/
private lemma rem66_arc_disjoint (P X : ℝ) (hP : 1 ≤ P) (hX : 8 * P ^ 2 ≤ X) :
    Set.Pairwise (↑(((Icc 1 ⌊(P)⌋₊).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q)))))
      (Function.onFun Disjoint (fun i : (Σ _ : ℕ, ℕ) => (Set.Icc (((i.2) : ℝ) / (i.1) - (P) / ((i.1) * (X))) (((i.2) : ℝ) / (i.1) + (P) / ((i.1) * (X)))))) := by
  have hX0 : 0 < X := by nlinarith
  rintro ⟨q, a⟩ hi ⟨q', a'⟩ hj hij
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, mem_filter,
    mem_range] at hi hj
  obtain ⟨⟨hq1, hqN⟩, ha, hca⟩ := hi
  obtain ⟨⟨hq1', hqN'⟩, ha', hca'⟩ := hj
  rw [Function.onFun, Set.disjoint_left]
  intro α h1 h2
  rw [rem66_arc_iff P X q a hq1] at h1
  rw [rem66_arc_iff P X q' a' hq1'] at h2
  have hqP : (q : ℝ) ≤ P := le_trans (by exact_mod_cast hqN) (Nat.floor_le (by linarith))
  have hqP' : (q' : ℝ) ≤ P := le_trans (by exact_mod_cast hqN') (Nat.floor_le (by linarith))
  set u := P / X with hu
  have hu0 : 0 < u := by positivity
  have hPu : P * u ≤ 1 / 8 := by
    rw [hu, mul_div_assoc', div_le_iff₀ hX0]; nlinarith
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hq0' : (0 : ℝ) ≤ q' := by positivity
  rw [abs_le] at h1 h2
  have hlt : |((a * q' : ℕ) : ℝ) - ((a' * q : ℕ) : ℝ)| < 1 := by
    push_cast
    have e : (a : ℝ) * q' - a' * q = q * (q' * α - a') - q' * (q * α - a) := by ring
    rw [e, abs_lt]
    have b1 : (q : ℝ) * (q' * α - a') ≤ q * u := mul_le_mul_of_nonneg_left h2.2 hq0
    have b2 : -(q * u) ≤ (q : ℝ) * (q' * α - a') := by nlinarith [h2.1]
    have b3 : (q' : ℝ) * (q * α - a) ≤ q' * u := mul_le_mul_of_nonneg_left h1.2 hq0'
    have b4 : -(q' * u) ≤ (q' : ℝ) * (q * α - a) := by nlinarith [h1.1]
    have b5 : (q : ℝ) * u ≤ P * u := mul_le_mul_of_nonneg_right hqP hu0.le
    have b6 : (q' : ℝ) * u ≤ P * u := mul_le_mul_of_nonneg_right hqP' hu0.le
    constructor <;> linarith
  have heq : a * q' = a' * q := by
    have hz : ((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ) = 0 := by
      have : |(((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ) : ℤ)| < 1 := by
        have := hlt
        exact_mod_cast this
      exact Int.abs_lt_one_iff.mp this
    omega
  have hd1 : q ∣ q' := by
    have : q ∣ q' * a := ⟨a', by rw [mul_comm q' a, heq, mul_comm]⟩
    exact (Nat.Coprime.symm hca).dvd_of_dvd_mul_right this
  have hd2 : q' ∣ q := by
    have : q' ∣ q * a' := ⟨a, by rw [mul_comm q a', ← heq, mul_comm]⟩
    exact (Nat.Coprime.symm hca').dvd_of_dvd_mul_right this
  have hqq : q = q' := Nat.dvd_antisymm hd1 hd2
  subst hqq
  have haa : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) heq
  subst haa
  exact hij rfl

/-- P0015 page 355: on the shifted unit interval `(-2P/X, 1 - 2P/X]` the set `𝔐` is exactly
the union of the arcs `𝔐(q,a)` with `0 ≤ a < q`, once `8P² ≤ X`. PROVED. -/
private lemma rem66_arcs_union (P X : ℝ) (hP : 1 ≤ P) (hX : 8 * P ^ 2 ≤ X) :
    majorArcs P X ∩ Set.Ioc (-(2 * P / X)) (-(2 * P / X) + 1) =
      ⋃ i ∈ ((Icc 1 ⌊(P)⌋₊).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q))), (Set.Icc (((i.2) : ℝ) / (i.1) - (P) / ((i.1) * (X))) (((i.2) : ℝ) / (i.1) + (P) / ((i.1) * (X)))) := by
  have hX0 : 0 < X := by nlinarith
  set u := P / X with hu
  have hu0 : 0 < u := by positivity
  have hPu : P * u ≤ 1 / 8 := by
    rw [hu, mul_div_assoc', div_le_iff₀ hX0]; nlinarith
  have h2u : 2 * P / X = 2 * u := by rw [hu]; ring
  rw [h2u]
  ext α
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_iUnion, mem_sigma, mem_Icc,
    mem_filter, mem_range, exists_prop]
  constructor
  · rintro ⟨⟨q, a, hq1, hqP, hg, hb⟩, hlo, hhi⟩
    rw [abs_le, ← hu] at hb
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqu : (q : ℝ) * u ≤ P * u := mul_le_mul_of_nonneg_right hqP hu0.le
    have huP : u ≤ P * u := by nlinarith
    have hm1 : (q : ℝ) * (-(2 * u)) < q * α := mul_lt_mul_of_pos_left hlo hq0
    have hm2 : (q : ℝ) * α ≤ q * (-(2 * u) + 1) := mul_le_mul_of_nonneg_left hhi hq0.le
    have hqu1 : u ≤ (q : ℝ) * u := by nlinarith
    have ha0 : (-1 : ℝ) < a := by nlinarith
    have haq : (a : ℝ) < q := by nlinarith
    have ha0' : 0 ≤ a := by
      have : (-1 : ℤ) < a := by exact_mod_cast ha0
      omega
    have haq' : a < q := by exact_mod_cast haq
    refine ⟨⟨q, a.toNat⟩, ⟨⟨hq1, Nat.le_floor hqP⟩, show a.toNat < q by omega, ?_⟩, ?_⟩
    · have : Int.gcd (a.toNat : ℤ) (q : ℤ) = 1 := by rwa [Int.toNat_of_nonneg ha0']
      rwa [Int.gcd_natCast_natCast] at this
    · rw [rem66_arc_iff P X q a.toNat hq1, abs_le]
      have : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
        rw [show ((a.toNat : ℕ) : ℝ) = ((a.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg ha0']
      rw [this, ← hu]; exact hb
  · rintro ⟨⟨q, a⟩, ⟨⟨hq1, hqN⟩, ha, hca⟩, hα⟩
    simp only at hq1 hqN ha hca hα
    rw [rem66_arc_iff P X q a hq1] at hα
    have hqP : (q : ℝ) ≤ P := le_trans (by exact_mod_cast hqN) (Nat.floor_le (by linarith))
    have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqu : (q : ℝ) * u ≤ P * u := mul_le_mul_of_nonneg_right hqP hu0.le
    have ha1 : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha
    have ha0 : (0 : ℝ) ≤ a := by positivity
    rw [abs_le, ← hu] at hα
    have hq0' : (0 : ℝ) < q := by linarith
    refine ⟨⟨q, a, hq1, hqP, ?_, ?_⟩, ?_, ?_⟩
    · rw [Int.gcd_natCast_natCast]; exact hca
    · rw [abs_le, ← hu]; exact_mod_cast hα
    · by_contra hc
      push_neg at hc
      have : (q : ℝ) * α ≤ q * (-(2 * u)) := mul_le_mul_of_nonneg_left hc hq0'.le
      nlinarith
    · by_contra hc
      push_neg at hc
      have : (q : ℝ) * (-(2 * u) + 1) < q * α := mul_lt_mul_of_pos_left hc hq0'
      nlinarith

/-- For `δ < 1/100` and `X ≥ 64`, `1 ≤ P` and `8P² ≤ X`, with `P = X^{6δ}` of P0015 (2.4). -/
private lemma rem66_P_bounds (δ X : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 100) (hX : 64 ≤ X) :
    1 ≤ X ^ (6 * δ) ∧ 8 * (X ^ (6 * δ)) ^ 2 ≤ X := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  refine ⟨Real.one_le_rpow hX1 (by positivity), ?_⟩
  have h1 : X ^ (6 * δ) ≤ X ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h2 : (X ^ (6 * δ)) ^ 2 ≤ (X ^ ((1 : ℝ) / 4)) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) h1 2
  have h3 : (X ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt X := by
    rw [← Real.rpow_mul_natCast (by linarith), Real.sqrt_eq_rpow]; norm_num
  have h4 : 8 ≤ Real.sqrt X := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX
  have h5 : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
  nlinarith

/-- `S(α)² e(-nα)` has period `1`, P0015 page 355: the sets are even mod 1. -/
private lemma rem66_Sp_periodic (P X : ℝ) (n : ℕ) :
    Function.Periodic (fun α => Sp P X α ^ 2 * eC (-(α * n))) 1 := by
  intro α
  have hS : Sp P X (α + 1) = Sp P X α := by
    unfold Sp
    refine sum_congr rfl (fun p _ => ?_)
    rw [add_mul, one_mul, rem66_eC_add,
      show eC (p : ℝ) = 1 from by exact_mod_cast rem66_eC_int (p : ℤ), mul_one]
  have he : eC (-((α + 1) * n)) = eC (-(α * n)) := by
    rw [show -((α + 1) * n) = -(α * n) + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, rem66_eC_add,
      rem66_eC_int, mul_one]
  simp only [hS, he]

/-- P0015 page 355 and the left side of display (6.4), page 362, PROVED. For `X ≥ 64`,
`R₁(n)` is the sum over `q ≤ P` of the arc sums: by periodicity the integral over
`𝔐 ∩ [0,1]` equals that over `𝔐 ∩ (-2P/X, 1 - 2P/X]`, which is the disjoint union of the
arcs; the arc at `0/1` cut by `[0,1]` is thereby glued. -/
private theorem rem66_arc_decomp : ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ,
      R1 (X ^ (6 * δ)) X (n : ℤ) =
        ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, (∑ a ∈ (range (q)).filter (fun a => Nat.Coprime a (q)),
    ∫ η in (-((((X) ^ (6 * δ))) / ((q) * (X))))..((((X) ^ (6 * δ))) / ((q) * (X))),
      Sp (((X) ^ (6 * δ))) (X) ((a : ℝ) / (q) + η) ^ 2 * eC (-(((a : ℝ) / (q) + η) * (n)))) := by
  intro δ hδ hδ1
  refine ⟨64, fun X hX n => ?_⟩
  obtain ⟨hP1, h8⟩ := rem66_P_bounds δ X hδ hδ1 hX
  set P := X ^ (6 * δ) with hP
  have hX0 : 0 < X := by linarith
  set f : ℝ → ℂ := fun α => Sp P X α ^ 2 * eC (-(α * n)) with hf
  have hfc : Continuous f := by
    have := rem66_Sp_cont P X
    have := rem66_continuous_eC
    simp only [hf]; fun_prop
  have hM := rem66_majorArcs_meas P X
  have hper : Function.Periodic ((majorArcs P X).indicator f) 1 := by
    intro α
    by_cases h : α ∈ majorArcs P X
    · have h' := (rem66_majorArcs_add_one P X α).mp h
      simp only [Set.indicator_of_mem h, Set.indicator_of_mem h']
      exact rem66_Sp_periodic P X n α
    · have h' : α + 1 ∉ majorArcs P X := fun h' => h ((rem66_majorArcs_add_one P X α).mpr h')
      simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  set c := -(2 * P / X) with hc
  have hc0 : c ≤ c + 1 := by linarith
  unfold R1
  have hR : (∫ α in majorArcs P X ∩ Set.Icc 0 1, Sp P X α ^ 2 * eC (-(α * ((n : ℤ) : ℝ)))) =
      ∫ α in majorArcs P X ∩ Set.Icc 0 1, f α := by
    simp only [hf]; push_cast; rfl
  rw [hR, Set.inter_comm, ← MeasureTheory.setIntegral_indicator hM, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hsh := hper.intervalIntegral_add_eq 0 c
  rw [zero_add] at hsh
  rw [hsh, intervalIntegral.integral_of_le hc0, MeasureTheory.setIntegral_indicator hM, Set.inter_comm,
    hc, rem66_arcs_union P X hP1 h8,
    MeasureTheory.integral_biUnion_finset (s := fun i : (Σ _ : ℕ, ℕ) => (Set.Icc (((i.2) : ℝ) / (i.1) - (P) / ((i.1) * (X))) (((i.2) : ℝ) / (i.1) + (P) / ((i.1) * (X))))) _
      (fun i _ => by exact measurableSet_Icc)
      (rem66_arc_disjoint P X hP1 h8) (fun i _ => by exact hfc.integrableOn_Icc)]
  rw [sum_sigma]
  refine sum_congr rfl (fun q hq => ?_)

  refine sum_congr rfl (fun a _ => ?_)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
  have hε : 0 ≤ P / (q * X) := by positivity
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp := intervalIntegral.integral_comp_add_left f ((a : ℝ) / q)
    (a := -(P / (q * X))) (b := P / (q * X))
  simp only [hf] at hcomp ⊢
  rw [hcomp, ← sub_eq_add_neg]

open DirichletCharacter in

/-- P0015 page 362, before (6.8), grouping the characters mod `q` by the primitive character
inducing them, PROVED. Each `χ` mod `q` is induced by exactly one primitive `χ*` mod `r` with
`r ∣ q`, namely `r` its conductor and `χ*` its primitive character, and every primitive `ψ` mod
`r ∣ q` induces one `χ`. -/
private theorem rem66_group_by_primitive {q : ℕ} (hq : 1 ≤ q) (F : DirichletCharacter ℂ q → ℝ)
    (H : (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    ∑ᶠ χ : DirichletCharacter ℂ q, F χ * H χ.conductor χ.primitiveCharacter =
      ∑ r ∈ Icc 1 q, if h : r ∣ q then
        ∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, F (changeLevel h ψ.1) * H r ψ.1
      else 0 := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := Icc 1 q)
    (g := fun χ : DirichletCharacter ℂ q => χ.conductor)]
  swap
  · intro χ _
    rw [mem_Icc]
    exact ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero,
      Nat.le_of_dvd (by omega) χ.conductor_dvd_level⟩
  refine sum_congr rfl (fun r _ => ?_)
  by_cases h : r ∣ q
  · rw [dif_pos h, finsum_eq_sum_of_fintype]
    symm
    refine Finset.sum_bij (fun ψ _ => changeLevel h ψ.1) ?_ ?_ ?_ ?_
    · intro ψ _
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [conductor_changeLevel]
      exact ψ.2
    · intro ψ₁ _ ψ₂ _ he
      exact Subtype.ext (changeLevel_injective h he)
    · intro χ hχ
      have hc : χ.conductor = r := (mem_filter.mp hχ).2
      have key : ∀ (c : ℕ) (φ : DirichletCharacter ℂ c) (hcq : c ∣ q), c = r → φ.IsPrimitive →
          changeLevel hcq φ = χ →
          ∃ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, changeLevel h ψ.1 = χ := by
        rintro c φ hcq rfl hp he
        exact ⟨⟨φ, hp⟩, he⟩
      obtain ⟨ψ, hψ⟩ := key χ.conductor χ.primitiveCharacter χ.conductor_dvd_level hc
        χ.primitiveCharacter_isPrimitive χ.changeLevel_primitiveCharacter
      exact ⟨ψ, mem_univ _, hψ⟩
    · intro ψ _
      congr 1
      have key : ∀ (c : ℕ) (φ : DirichletCharacter ℂ c) (hcq : c ∣ q), c = r →
          changeLevel hcq φ = changeLevel h ψ.1 →
          (⟨c, φ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨r, ψ.1⟩ := by
        rintro c φ hcq rfl he
        rw [changeLevel_injective h he]
      have hs := key (changeLevel h ψ.1).conductor (changeLevel h ψ.1).primitiveCharacter
        (changeLevel h ψ.1).conductor_dvd_level
        (by rw [conductor_changeLevel]; exact ψ.2)
        (changeLevel h ψ.1).changeLevel_primitiveCharacter
      exact (congrArg (fun s : Σ r : ℕ, DirichletCharacter ℂ r => H s.1 s.2) hs).symm
  · rw [dif_neg h]
    refine sum_eq_zero (fun χ hχ => ?_)
    exfalso
    have hc : χ.conductor = r := (mem_filter.mp hχ).2
    exact h (hc ▸ χ.conductor_dvd_level)

/-- Euler's product formula gives `∏_{p ∣ k} (p - 1) ≤ φ(k)` for `k ≥ 1`. -/
private theorem prod_primeFactors_sub_one_le_totient (k : ℕ) (hk : 1 ≤ k) :
    (∏ p ∈ k.primeFactors, ((p : ℝ) - 1)) ≤ (k.totient : ℝ) := by
  have hprod_dvd : (∏ p ∈ k.primeFactors, p) ∣ k := Nat.prod_primeFactors_dvd k
  have hprod_pos : 0 < ∏ p ∈ k.primeFactors, p := prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  have hle : (∏ p ∈ k.primeFactors, p) ≤ k := Nat.le_of_dvd (by omega) hprod_dvd
  have hdiv : (1 : ℕ) ≤ k / ∏ p ∈ k.primeFactors, p :=
    (Nat.le_div_iff_mul_le hprod_pos).mpr (by simpa [mul_comm] using hle)
  have h := Nat.totient_eq_div_primeFactors_mul k
  have hcast : ((k.totient : ℕ) : ℝ) =
      ((k / ∏ p ∈ k.primeFactors, p : ℕ) : ℝ) * ((∏ p ∈ k.primeFactors, (p - 1) : ℕ) : ℝ) := by
    rw [h]; push_cast; ring
  rw [hcast]
  have hsub : ((∏ p ∈ k.primeFactors, (p - 1) : ℕ) : ℝ) =
      ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp)]
    norm_num
  rw [hsub]
  have : (1 : ℝ) ≤ ((k / ∏ p ∈ k.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast hdiv
  have hnn : (0 : ℝ) ≤ ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) :=
    prod_nonneg fun p hp => by
      have := Nat.pos_of_mem_primeFactors hp
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
  nlinarith [this, hnn]

/-- The primes of `k` that do not divide `M` contribute `∏ (p - 1) ≤ φ(k / (k, M))`. -/
private theorem prod_filter_le_totient_div_gcd (k M : ℕ) (hk : 1 ≤ k) :
    (∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1))
      ≤ ((k / Nat.gcd k M).totient : ℝ) := by
  classical
  set g := Nat.gcd k M with hg
  set n := k / g with hn
  have hkey : g * n = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k M)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, Nat.mul_zero] at hkey; omega
    · exact hpos
  have hsub : k.primeFactors.filter (fun p => ¬ p ∣ M) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpm, hnot⟩ := Finset.mem_filter.mp hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hpm
    have hpn : p ∣ n := by
      have h1 : p ∣ g * n := by rw [hkey]; exact hpk
      rcases hpprime.dvd_mul.mp h1 with h | h
      · exfalso
        exact hnot (dvd_trans h (Nat.gcd_dvd_right k M))
      · exact h
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpn, by omega⟩
  set sf := k.primeFactors.filter (fun p => ¬ p ∣ M) with hsf
  set t : Finset ℕ := n.primeFactors \ sf with ht
  have hone_nat : 1 ≤ ∏ p ∈ t, (p - 1) := by
    refine Finset.one_le_prod fun p hp => ?_
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (ht ▸ hp)).1
    have := hpprime.two_le
    omega
  have hcast : ((∏ p ∈ t, (p - 1) : ℕ) : ℝ) = ∏ p ∈ t, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (ht ▸ hp)).1
    rw [Nat.cast_sub (by have := hpprime.two_le; omega)]
    norm_num
  have hone : (1 : ℝ) ≤ ∏ p ∈ t, ((p : ℝ) - 1) := by
    rw [← hcast]
    exact_mod_cast hone_nat
  have h0 : (0 : ℝ) ≤ ∏ p ∈ sf, ((p : ℝ) - 1) :=
    prod_nonneg fun p hp => by
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      linarith
  have hsplit : ∏ p ∈ n.primeFactors, ((p : ℝ) - 1)
      = (∏ p ∈ t, ((p : ℝ) - 1)) * (∏ p ∈ sf, ((p : ℝ) - 1)) := by
    rw [ht]
    exact (Finset.prod_sdiff hsub).symm
  calc ∏ p ∈ sf, ((p : ℝ) - 1)
      ≤ (∏ p ∈ t, ((p : ℝ) - 1)) * (∏ p ∈ sf, ((p : ℝ) - 1)) := by
        nlinarith [hone, h0]
    _ = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := hsplit.symm
    _ ≤ (n.totient : ℝ) := prod_primeFactors_sub_one_le_totient n hn1

/-- The leaf's term is at most the weight product. -/
private theorem term_le_prod_weight (k M : ℕ) (hk : 1 ≤ k) :
    1 / ((k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ))
      ≤ ∏ p ∈ k.primeFactors,
          (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹)) := by
  classical
  set A := ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) with hAeq
  set B := ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1) with hBeq
  have hApos : 0 < A := prod_pos fun p hp => by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hBpos : 0 < B := prod_pos fun p hp => by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    linarith
  have hAle := prod_primeFactors_sub_one_le_totient k hk
  have hBle := prod_filter_le_totient_div_gcd k M hk
  have hphi : (0 : ℝ) < (k.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphin : (0 : ℝ) < ((k / Nat.gcd k M).totient : ℝ) := by
    have hpos : 0 < k / Nat.gcd k M := by
      rcases Nat.eq_zero_or_pos (k / Nat.gcd k M) with h0 | hpos
      · have hk' : k = Nat.gcd k M * (k / Nat.gcd k M) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k M)).symm
        rw [h0, Nat.mul_zero] at hk'; omega
      · exact hpos
    exact_mod_cast Nat.totient_pos.mpr hpos
  have hsplitprod :
      ∏ p ∈ k.primeFactors, (if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
        = ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1)⁻¹ := by
    have h1 : ∏ p ∈ k.primeFactors.filter (fun p => p ∣ M),
        (if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
        = ∏ p ∈ k.primeFactors.filter (fun p => p ∣ M), (1 : ℝ) :=
      Finset.prod_congr rfl fun p hp => by rw [if_pos (Finset.mem_filter.mp hp).2]
    have h2 : ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M),
        (if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
        = ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1)⁻¹ :=
      Finset.prod_congr rfl fun p hp => by rw [if_neg (Finset.mem_filter.mp hp).2]
    have h3 := Finset.prod_filter_mul_prod_filter_not k.primeFactors (fun p => p ∣ M)
      (fun p => if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
    rw [h1, h2, Finset.prod_const_one, one_mul] at h3
    exact h3.symm
  have hkey : ∏ p ∈ k.primeFactors,
      (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹)) = A⁻¹ * B⁻¹ := by
    rw [Finset.prod_mul_distrib, hsplitprod, hAeq, hBeq, Finset.prod_inv_distrib,
      Finset.prod_inv_distrib]
  rw [hkey]
  have hAB : A * B ≤ (k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ) :=
    mul_le_mul hAle hBle hBpos.le (le_of_lt hphi)
  have hpos : (0 : ℝ) < A * B := mul_pos hApos hBpos
  calc 1 / ((k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ))
      ≤ 1 / (A * B) := one_div_le_one_div_of_le hpos hAB
    _ = A⁻¹ * B⁻¹ := by rw [one_div, mul_inv]

/-- The subset expansion: a sum over squarefree `k` of a multiplicative weight is at most
the Euler product over the primes at most `N` that do not divide `r₄`. -/
private theorem sum_prod_le_prod (N r₄ : ℕ) (c : ℕ → ℝ)
    (hc : ∀ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), 0 ≤ c p) :
    (∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.Coprime k r₄ ∧ Squarefree k),
        ∏ p ∈ k.primeFactors, c p)
      ≤ ∏ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), (1 + c p) := by
  classical
  set s := (Finset.Icc 1 N).filter (fun k => Nat.Coprime k r₄ ∧ Squarefree k) with hs
  set P : Finset ℕ := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄) with hP
  have hsub : ∀ k ∈ s, k.primeFactors ⊆ P := by
    intro k hk p hp
    rw [hs, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, hcop, -⟩ := hk
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hpk_le : p ≤ k := Nat.le_of_dvd (by omega) hpk
    have hnot : ¬ p ∣ r₄ := by
      intro hpr
      have hgcd : p ∣ Nat.gcd k r₄ := Nat.dvd_gcd hpk hpr
      rw [hcop] at hgcd
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hgcd
      have := hpprime.two_le
      omega
    rw [hP, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpprime.two_le, le_trans hpk_le hkN⟩, hpprime, hnot⟩
  have hinj : ∀ k ∈ s, ∀ l ∈ s, k.primeFactors = l.primeFactors → k = l := by
    intro k hk l hl heq
    rw [hs, Finset.mem_filter] at hk hl
    rw [← Nat.prod_primeFactors_of_squarefree hk.2.2,
      ← Nat.prod_primeFactors_of_squarefree hl.2.2, heq]
  calc ∑ k ∈ s, ∏ p ∈ k.primeFactors, c p
      = ∑ T ∈ s.image (fun k => k.primeFactors), ∏ p ∈ T, c p := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ T ∈ P.powerset, ∏ p ∈ T, c p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro T hT
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hT
          exact Finset.mem_powerset.mpr (hsub k hk)
        · intro T hT _
          exact Finset.prod_nonneg fun p hp =>
            hc p (by rw [hP]; exact Finset.mem_powerset.mp hT hp)
    _ = ∏ p ∈ P, (1 + c p) := by rw [Finset.prod_one_add]

/-- `1 ≤ ∏ f` over a finset on which every value is at least `1`. -/
private theorem one_le_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (1 : ℝ) ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : (1 : ℝ) ≤ ∏ i ∈ s, f i := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    nlinarith [h1, h2]

/-- On the primes dividing `M`, the weight is exactly the target's Euler factor. -/
private theorem one_add_inv_eq (p : ℕ) (hp : p.Prime) :
    (1 : ℝ) + ((p : ℝ) - 1)⁻¹ = (1 - 1 / (p : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact ne_of_gt this
  field_simp
  ring

/-- Every target Euler factor is at least `1`. -/
private theorem one_le_euler_factor (p : ℕ) (hp : p.Prime) :
    (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hle : 1 - 1 / (p : ℝ) ≤ 1 := by
    have h : (0 : ℝ) < 1 / (p : ℝ) := by positivity
    linarith
  calc (1 : ℝ) = (1 : ℝ)⁻¹ := (inv_one).symm
    _ ≤ (1 - 1 / (p : ℝ))⁻¹ := (inv_le_inv₀ one_pos hpos).mpr hle

/-- The product over the primes at most `N` is at most a constant times the target's
Euler product. -/
private theorem prod_weight_le (N r₄ M : ℕ) (hM : M ≠ 0) :
    (∏ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄),
        (1 + (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹))))
      ≤ Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  set P : Finset ℕ := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄) with hP
  set g : ℕ → ℝ := fun p => 1 + (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹))
    with hg
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hnot : ∀ p ∈ P, ¬ p ∣ r₄ := fun p hp => (Finset.mem_filter.mp hp).2.2
  have hleN : ∀ p ∈ P, p ≤ N := by
    intro p hp
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  set P1 : Finset ℕ := P.filter (fun p => p ∣ M) with hP1def
  set P2 : Finset ℕ := P.filter (fun p => ¬ p ∣ M) with hP2def
  have hsplit : ∏ p ∈ P, g p = (∏ p ∈ P1, g p) * (∏ p ∈ P2, g p) :=
    (Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ M) g).symm
  have hP1 : ∏ p ∈ P1, g p = ∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hdvd : p ∣ M := (Finset.mem_filter.mp hp).2
    simp only [hg]
    rw [if_pos hdvd, mul_one]
    exact one_add_inv_eq p (hprime p hpP)
  have hP2eq : ∏ p ∈ P2, g p = ∏ p ∈ P2, (1 + ((p : ℝ) - 1)⁻¹ ^ 2) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hnd : ¬ p ∣ M := (Finset.mem_filter.mp hp).2
    simp only [hg]
    rw [if_neg hnd]
    ring
  have hsum42 : ∀ p ∈ P2, ((p : ℝ) - 1)⁻¹ ^ 2 ≤ 4 / (p : ℝ) ^ 2 := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hpP).two_le
    have h1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h1' : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ h1 h1']
    nlinarith
  have hsub2 : P2 ⊆ Finset.range (N + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have := hleN p (Finset.mem_filter.mp hp).1
    omega
  have hsum12 : ∑ p ∈ P2, ((p : ℝ) - 1)⁻¹ ^ 2 ≤ 12 := by
    have key : ∀ Mi : ℕ, 1 ≤ Mi →
        ∑ m ∈ Finset.range Mi, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 - 2 / (Mi : ℝ) := by
      intro Mi hMi
      induction Mi with
      | zero => omega
      | succ Mi ih =>
        rcases Nat.eq_zero_or_pos Mi with h0 | h1
        · subst h0; norm_num
        · have ih' : ∑ m ∈ Finset.range Mi, (1 : ℝ) / (m : ℝ) ^ 2
              ≤ 3 - 2 / (Mi : ℝ) := ih (by omega)
          rw [Finset.sum_range_succ]
          have hstep2 : (1 : ℝ) / (Mi : ℝ) ^ 2 ≤ 2 / (Mi : ℝ) - 2 / ((Mi : ℝ) + 1) := by
            have h1' : (0 : ℝ) < (Mi : ℝ) := by positivity
            have h2' : (0 : ℝ) < (Mi : ℝ) + 1 := by positivity
            rw [div_sub_div _ _ h1'.ne' h2'.ne',
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hMi1 : (1 : ℝ) ≤ (Mi : ℝ) := by exact_mod_cast h1
            nlinarith
          have hcast : ((Mi + 1 : ℕ) : ℝ) = (Mi : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
    have hbound : ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 := by
      refine le_trans (key (N + 1) (by omega)) ?_
      have : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
      push_cast
      linarith
    have h4 : ∑ m ∈ Finset.range (N + 1), (4 : ℝ) / (m : ℝ) ^ 2
        = 4 * ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    calc ∑ p ∈ P2, ((p : ℝ) - 1)⁻¹ ^ 2
        ≤ ∑ p ∈ P2, (4 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum hsum42
      _ ≤ ∑ m ∈ Finset.range (N + 1), (4 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun x _ _ => by positivity)
      _ = 4 * ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 := h4
      _ ≤ 4 * 3 := by
          exact mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ ≤ 12 := by norm_num
  have hP2 : ∏ p ∈ P2, g p ≤ Real.exp 12 := by
    rw [hP2eq]
    refine le_trans (Real.prod_one_add_le_exp_sum P2 fun i => by positivity) ?_
    refine Real.exp_le_exp.mpr ?_
    exact hsum12
  have hsubP1 : P1 ⊆ M.primeFactors.filter (fun p => ¬ p ∣ r₄) := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hdvd : p ∣ M := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hprime p hpP, hdvd, hM⟩, hnot p hpP⟩
  have hsubprod : ∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
    have hone2' : (1 : ℝ) ≤
        ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄) \ P1, (1 - 1 / (p : ℝ))⁻¹ := by
      refine one_le_prod_of_one_le _ fun p hp => ?_
      exact one_le_euler_factor p
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)
    have hsp := Finset.prod_sdiff (s₁ := P1)
      (s₂ := M.primeFactors.filter (fun p => ¬ p ∣ r₄)) hsubP1
      (f := fun p => (1 - 1 / (p : ℝ))⁻¹)
    have h0 : (0 : ℝ) ≤ ∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹ :=
      prod_nonneg fun p hp => by
        exact le_trans zero_le_one (one_le_euler_factor p (hprime p (Finset.mem_filter.mp hp).1))
    nlinarith [hsp, hone2', h0]
  have hnonnegP2 : (0 : ℝ) ≤ ∏ p ∈ P2, g p := by
    rw [hP2eq]
    exact prod_nonneg fun p _ => by positivity
  have hnonnegR : (0 : ℝ) ≤ ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄),
      (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => le_trans zero_le_one
      (one_le_euler_factor p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  rw [hsplit, hP1]
  calc (∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹) * (∏ p ∈ P2, g p)
      ≤ (∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹) * Real.exp 12 :=
        mul_le_mul hsubprod hP2 hnonnegP2 hnonnegR
    _ = Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
        ring

/-- P0015 display (5.5): the `k`-sum is at most a constant times the Euler product over
the primes dividing `m` but not `r₄`. -/
private theorem ksum_master (r₄ : ℕ) (hr₄ : 1 ≤ r₄) (m : ℤ) (hm : m ≠ 0) (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
        else 0) else 0)) ≤
      Real.exp 12 * ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  set M := m.natAbs with hMdef
  have hM : M ≠ 0 := by
    rw [hMdef]
    exact Int.natAbs_ne_zero.mpr hm
  set w : ℕ → ℝ := fun p => ((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹) with hw
  have hw0 : ∀ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), 0 ≤ w p := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have h1 : (0 : ℝ) ≤ ((p : ℝ) - 1)⁻¹ := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    have h2' : (0 : ℝ) ≤ (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹) := by
      by_cases hd : p ∣ M
      · rw [if_pos hd]; norm_num
      · rw [if_neg hd]; positivity
    exact mul_nonneg h1 h2'
  set f : ℕ → ℝ := fun k =>
    1 / ((k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ)) with hf
  set h : ℕ → ℝ := fun k => if Nat.Coprime k r₄ ∧ Squarefree k then f k else 0 with hh
  set s1 : Finset ℕ := (Finset.Icc 1 N).filter (fun q => r₄ ∣ q) with hs1
  set s : Finset ℕ := (Finset.Icc 1 N).filter (fun k => Nat.Coprime k r₄ ∧ Squarefree k) with hs
  have hLHS : (∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) M).totient : ℝ))
        else 0) else 0))
      = ∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then h (q / r₄) else 0) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hd : r₄ ∣ q
    · simp [hh, hf, hd]
    · simp [hd]
  have hLHS2 : (∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then h (q / r₄) else 0))
      = ∑ q ∈ s1, h (q / r₄) := by
    rw [hs1, Finset.sum_filter]
  have hinj : ∀ q ∈ s1, ∀ q' ∈ s1, q / r₄ = q' / r₄ → q = q' := by
    intro q hq q' hq' he
    have hd : r₄ ∣ q := (Finset.mem_filter.mp hq).2
    have hd' : r₄ ∣ q' := (Finset.mem_filter.mp hq').2
    calc q = q / r₄ * r₄ := (Nat.div_mul_cancel hd).symm
      _ = q' / r₄ * r₄ := by rw [he]
      _ = q' := Nat.div_mul_cancel hd'
  have himage : ∀ k ∈ s1.image (fun q => q / r₄), k ∈ Finset.Icc 1 N := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hqI, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hqI
    have hqd : r₄ * (q / r₄) = q := Nat.mul_div_cancel' hd
    rw [Finset.mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos (q / r₄) with h0 | hpos
      · rw [h0, Nat.mul_zero] at hqd; omega
      · exact hpos
    · have hmul : r₄ * (q / r₄) ≤ r₄ * N := by
        rw [hqd]
        calc q ≤ N := hqN
          _ = 1 * N := (one_mul N).symm
          _ ≤ r₄ * N := Nat.mul_le_mul_right N hr₄
      exact Nat.le_of_mul_le_mul_left hmul (lt_of_lt_of_le Nat.zero_lt_one hr₄)
  have hzero : ∀ k ∈ Finset.Icc 1 N, k ∉ s → h k = 0 := by
    intro k hk hks
    rw [hh]
    by_cases hc : Nat.Coprime k r₄ ∧ Squarefree k
    · exact absurd (by rw [hs]; exact Finset.mem_filter.mpr ⟨hk, hc⟩) hks
    · simp [hc]
  have hsubst : s ⊆ Finset.Icc 1 N := fun k hk => (Finset.mem_filter.mp hk).1
  have hEq : ∑ k ∈ Finset.Icc 1 N, h k = ∑ k ∈ s, h k :=
    (Finset.sum_subset hsubst hzero).symm
  have hfs : ∀ k ∈ s, h k = f k := by
    intro k hk
    have hc := (Finset.mem_filter.mp hk).2
    simp only [hh]
    rw [if_pos hc]
  have hterm : ∀ k ∈ s, f k ≤ ∏ p ∈ k.primeFactors, w p := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    exact term_le_prod_weight k M hk1
  have hmain : ∑ k ∈ s, f k ≤ Real.exp 12 *
      ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
    calc ∑ k ∈ s, f k
        ≤ ∑ k ∈ s, ∏ p ∈ k.primeFactors, w p := Finset.sum_le_sum hterm
      _ ≤ ∏ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), (1 + w p) :=
          sum_prod_le_prod N r₄ w hw0
      _ ≤ Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ :=
          prod_weight_le N r₄ M hM
  rw [hLHS, hLHS2]
  calc ∑ q ∈ s1, h (q / r₄)
      = ∑ k ∈ s1.image (fun q => q / r₄), h k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 N, h k :=
        Finset.sum_le_sum_of_subset_of_nonneg himage (fun k _ _ => by
          simp only [hh]
          by_cases hc : Nat.Coprime k r₄ ∧ Squarefree k
          · rw [if_pos hc]; positivity
          · rw [if_neg hc])
    _ = ∑ k ∈ s, h k := hEq
    _ = ∑ k ∈ s, f k := Finset.sum_congr rfl hfs
    _ ≤ Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := hmain

/-- PROVED: P0015 Lemma 5.5 proof, the Euler product bound after display (5.5), page 360, class
MEDIUM. The sum over `k = q/r₄` with `(k, r₄) = 1` of `μ(k)² φ(k)⁻¹ φ(k/(k,m))⁻¹` equals
`∏_{p ∤ r₄m} (1 + (p-1)⁻²) ∏_{p | m, p ∤ r₄} (1 + (p-1)⁻¹) ≪ ∏_{p | m, p ∤ r₄} (1 - 1/p)⁻¹`;
here truncated to `q ≤ N` and written over `q = r₄ k`. -/
private theorem lem55_ksum : ∃ C : ℝ, 0 < C ∧ ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 → ∀ N : ℕ,
    ∑ q ∈ Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
        else 0) else 0) ≤
      C * ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  refine ⟨Real.exp 12, Real.exp_pos 12, ?_⟩
  intro r₄ hr₄ m hm N
  exact ksum_master r₄ hr₄ m hm N

/-- LEAF: P0015 Lemma 5.5 proof, the bound `Π₁ Π₂` of the other factor of display (5.5),
pages 360 and 361, class MEDIUM. With `r₄ = [r₁, r₂]` and `r₅ = (r₄, |m|)`,
`(r₁r₂r₄/r₅)^{1/2} φ(r₄)⁻¹ φ(r₄/r₅)⁻¹ = Π₁ Π₂` with `Π₁ ≪ 1` and
`Π₂ ≤ ∏_{p | r₅} (1 - 1/p)⁻¹`. -/
private theorem lem55_pi12 : ∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ), 1 ≤ r₁ → 1 ≤ r₂ → ∀ m : ℤ, m ≠ 0 →
    Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
        (((Nat.lcm r₁ r₂).totient : ℝ) *
          ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ)) ≤
      C * ∏ p ∈ (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
  have lem55_prod_combine : ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 →
      (∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹) *
          (∏ p ∈ (Nat.gcd r₄ m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
        (m.natAbs : ℝ) / (m.natAbs.totient : ℝ) := by
    classical
    intro r₄ hr₄ m hm
    set n := m.natAbs with hn'
    have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
    have hr : r₄ ≠ 0 := by omega
    have hset : (Nat.gcd r₄ n).primeFactors = n.primeFactors.filter (fun p => p ∣ r₄) := by
      rw [Nat.primeFactors_gcd hr hn]
      ext p
      simp only [mem_inter, mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
        exact ⟨⟨h4, h5, h6⟩, h2⟩
      · rintro ⟨⟨h4, h5, h6⟩, h2⟩
        exact ⟨⟨h4, h2, hr⟩, h4, h5, h6⟩
    rw [hset, mul_comm, prod_filter_mul_prod_filter_not]
    have hq := Nat.totient_eq_mul_prod_factors n
    have hR : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have := congrArg (Rat.cast : ℚ → ℝ) hq
      push_cast at this
      exact this
    have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
      refine prod_ne_zero_iff.mpr (fun p hp => ?_)
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact ne_of_gt (by linarith)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [hR]
    simp only [one_div]
    rw [prod_inv_distrib]
    field_simp

  have pi12_coprime6 : ∀ n : ℕ, Nat.Coprime n 6 → n ^ 3 ≤ n.totient ^ 4 := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      intro hc
      have hp' : p.Prime := hp
      have h2 : ¬ p ∣ 6 := by
        intro hd
        have : p ∣ Nat.gcd (p ^ k) 6 := Nat.dvd_gcd (dvd_pow_self p hk.ne') hd
        rw [hc] at this
        exact hp'.one_lt.ne' (Nat.dvd_one.mp this)
      have h5 : 5 ≤ p := by
        have := hp'.two_le
        by_contra hlt
        interval_cases p <;> first | (simp_all; done) | exact absurd hp' (by decide)
      rw [Nat.totient_prime_pow hp' hk]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 4 := ⟨p - 4, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hb : (q + 4) ^ 3 ≤ (q + 3) ^ 4 := by nlinarith [sq_nonneg (q : ℕ), sq_nonneg (q * q)]
      have hj : (q + 4) ^ (3 * j) ≤ (q + 4) ^ (4 * j) := Nat.pow_le_pow_right (by omega) (by omega)
      calc ((q + 4) ^ (j + 1)) ^ 3 = (q + 4) ^ 3 * (q + 4) ^ (3 * j) := by ring
        _ ≤ (q + 3) ^ 4 * (q + 4) ^ (4 * j) := Nat.mul_le_mul hb hj
        _ = ((q + 4) ^ j * (q + 4 - 1)) ^ 4 := by
          rw [show q + 4 - 1 = q + 3 by omega]; ring
    | zero => intro _; simp
    | one => intro _; simp
    | coprime a b _ _ hab ha hb =>
      intro hc
      have hca : Nat.Coprime a 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hc
      have hcb : Nat.Coprime b 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) hc
      rw [Nat.totient_mul hab, mul_pow, mul_pow]
      exact Nat.mul_le_mul (ha hca) (hb hcb)

  have pi12_two_pow (a : ℕ) : (2 ^ a) ^ 3 ≤ 8 * (2 ^ a).totient ^ 4 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    rw [Nat.totient_prime_pow Nat.prime_two ha]
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : 2 ^ (3 * j) ≤ 2 ^ (4 * j) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ (j + 1)) ^ 3 = 8 * 2 ^ (3 * j) := by ring
      _ ≤ 8 * 2 ^ (4 * j) := Nat.mul_le_mul_left _ this
      _ = 8 * (2 ^ j * (2 - 1)) ^ 4 := by norm_num; ring

  have pi12_three_pow (b : ℕ) : 16 * (3 ^ b) ^ 3 ≤ 27 * (3 ^ b).totient ^ 4 := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    rw [Nat.totient_prime_pow Nat.prime_three hb]
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : 3 ^ (3 * j) ≤ 3 ^ (4 * j) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 16 * (3 ^ (j + 1)) ^ 3 = 16 * 27 * 3 ^ (3 * j) := by ring
      _ ≤ 16 * 27 * 3 ^ (4 * j) := Nat.mul_le_mul_left _ this
      _ = 27 * (3 ^ j * (3 - 1)) ^ 4 := by norm_num; ring

  have pi12_combine (x y z u v w : ℕ)
      (h : x ^ 3 * (16 * y ^ 3) * z ^ 3 ≤ 8 * u ^ 4 * (27 * v ^ 4) * w ^ 4) :
      2 * (x * (y * z)) ^ 3 ≤ 27 * (u * (v * w)) ^ 4 := by
    have e1 : 2 * (x * (y * z)) ^ 3 * 8 = x ^ 3 * (16 * y ^ 3) * z ^ 3 := by ring
    have e2 : 27 * (u * (v * w)) ^ 4 * 8 = 8 * u ^ 4 * (27 * v ^ 4) * w ^ 4 := by ring
    refine Nat.le_of_mul_le_mul_right (c := 8) ?_ (by norm_num)
    rw [e1, e2]; exact h

  have pi12_totient_pow4 (n : ℕ) : 2 * n ^ 3 ≤ 27 * n.totient ^ 4 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨a, k, hk2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk2
    obtain ⟨b, m, hm3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 3 (by norm_num)
    have hm2 : ¬ 2 ∣ m := fun h => hk2 (dvd_mul_of_dvd_right h _)
    have hm6 : Nat.Coprime m 6 := by
      have e6 : (6 : ℕ) = 2 * 3 := by norm_num
      rw [e6, Nat.coprime_mul_iff_right]
      exact ⟨(Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2)),
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3))⟩
    have hc1 : Nat.Coprime (2 ^ a) (3 ^ b * m) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk2)
    have hc2 : Nat.Coprime (3 ^ b) m :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3)
    rw [Nat.totient_mul hc1, Nat.totient_mul hc2]
    have h1 := pi12_two_pow a
    have h2 := pi12_three_pow b
    have h3 := pi12_coprime6 m hm6
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact pi12_combine _ _ _ _ _ _ this

  have pi12_euler (r : ℕ) (hr : 1 ≤ r) :
      (r : ℝ) / (r.totient : ℝ) = ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    have h := lem55_prod_combine r hr (r : ℤ) (by exact_mod_cast (by omega : r ≠ 0))
    simp only [Int.natAbs_natCast, Nat.gcd_self] at h
    have he : r.primeFactors.filter (fun p => ¬ p ∣ r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun p hp hnd => hnd (Nat.dvd_of_mem_primeFactors hp))
    rw [he, prod_empty, one_mul] at h
    exact h.symm

  refine ⟨4, by norm_num, ?_⟩
  intro r₁ r₂ hr₁ hr₂ m hm
  set r₄ := Nat.lcm r₁ r₂ with hr₄def
  set r₅ := Nat.gcd r₄ m.natAbs with hr₅def
  set s := r₄ / r₅ with hsdef
  have hr₄ : 1 ≤ r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hr₅ : 1 ≤ r₅ := Nat.gcd_pos_of_pos_left _ hr₄
  have hdiv : r₅ ∣ r₄ := Nat.gcd_dvd_left _ _
  have hr₄eq : r₄ = r₅ * s := (Nat.mul_div_cancel' hdiv).symm
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at hr₄eq; omega
    · exact h
  have hgl : Nat.gcd r₁ r₂ ≤ r₄ :=
    Nat.le_of_dvd hr₄ (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _))
  have hprodN : r₁ * r₂ ≤ r₄ * r₄ := by
    rw [← Nat.gcd_mul_lcm r₁ r₂]; exact Nat.mul_le_mul_right _ hgl
  have hsup : r₅.totient * s.totient ≤ r₄.totient := by
    rw [hr₄eq]; exact Nat.totient_super_multiplicative _ _
  have hφ5 : 0 < r₅.totient := Nat.totient_pos.mpr hr₅
  have hφs : 0 < s.totient := Nat.totient_pos.mpr hs
  have hkey := pi12_totient_pow4 s
  -- real casts
  have R4 : (r₄ : ℝ) = r₅ * s := by exact_mod_cast hr₄eq
  have R5 : (0 : ℝ) < r₅ := by exact_mod_cast hr₅
  have RS : (0 : ℝ) < s := by exact_mod_cast hs
  have F5 : (0 : ℝ) < r₅.totient := by exact_mod_cast hφ5
  have FS : (0 : ℝ) < s.totient := by exact_mod_cast hφs
  have F4 : (r₅.totient : ℝ) * s.totient ≤ r₄.totient := by exact_mod_cast hsup
  have P12 : (r₁ : ℝ) * r₂ ≤ r₄ * r₄ := by exact_mod_cast hprodN
  have KEY : (2 : ℝ) * s ^ 3 ≤ 27 * (s.totient : ℝ) ^ 4 := by exact_mod_cast hkey
  rw [← pi12_euler r₅ hr₅]
  -- the numerator
  have hnum : Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / r₅) ≤ r₄ * Real.sqrt s := by
    rw [show (r₄ : ℝ) * Real.sqrt s = Real.sqrt ((r₄ : ℝ) ^ 2 * s) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ R5]
    calc (r₁ : ℝ) * r₂ * r₄ ≤ r₄ * r₄ * r₄ := by
          exact mul_le_mul_of_nonneg_right P12 (by positivity)
      _ = (r₄ : ℝ) ^ 2 * s * r₅ := by rw [R4]; ring
  -- the factor s^{3/2}/φ(s)² ≤ 4
  have hsq : Real.sqrt s * s ≤ 4 * (s.totient : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt s * s := by positivity
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (s.totient : ℝ) ^ 2)]
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt RS.le]
    nlinarith [KEY, pow_pos FS 4]
  have hden : (r₅.totient : ℝ) * s.totient * s.totient ≤ r₄.totient * s.totient :=
    mul_le_mul_of_nonneg_right F4 FS.le
  have hdpos : (0 : ℝ) < r₅.totient * s.totient * s.totient := by positivity
  calc Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / r₅) / ((r₄.totient : ℝ) * s.totient)
      ≤ (r₄ * Real.sqrt s) / ((r₅.totient : ℝ) * s.totient * s.totient) :=
        div_le_div₀ (by positivity) hnum hdpos hden
    _ = (r₅ : ℝ) / r₅.totient * ((Real.sqrt s * s) / (s.totient : ℝ) ^ 2) := by
        rw [R4]; field_simp
    _ ≤ (r₅ : ℝ) / r₅.totient * 4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ (by positivity)]; exact hsq
    _ = 4 * ((r₅ : ℝ) / r₅.totient) := by ring

/-- P0015 Lemma 5.5 proof, page 361, "we combine these three estimates", PROVED.
With `r₅ = (r₄, |m|)`, `∏_{p | m, p ∤ r₄} (1 - 1/p)⁻¹ ∏_{p | r₅} (1 - 1/p)⁻¹ = |m|/φ(|m|)`. -/
private theorem lem55_prod_combine : ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 →
    (∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹) *
        (∏ p ∈ (Nat.gcd r₄ m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
      (m.natAbs : ℝ) / (m.natAbs.totient : ℝ) := by
  classical
  intro r₄ hr₄ m hm
  set n := m.natAbs with hn'
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hr : r₄ ≠ 0 := by omega
  have hset : (Nat.gcd r₄ n).primeFactors = n.primeFactors.filter (fun p => p ∣ r₄) := by
    rw [Nat.primeFactors_gcd hr hn]
    ext p
    simp only [mem_inter, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨⟨h4, h5, h6⟩, h2⟩
    · rintro ⟨⟨h4, h5, h6⟩, h2⟩
      exact ⟨⟨h4, h2, hr⟩, h4, h5, h6⟩
  rw [hset, mul_comm, prod_filter_mul_prod_filter_not]
  have hq := Nat.totient_eq_mul_prod_factors n
  have hR : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) hq
    push_cast at this
    exact this
  have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
    refine prod_ne_zero_iff.mpr (fun p hp => ?_)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ne_of_gt (by linarith)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hR]
  simp only [one_div]
  rw [prod_inv_distrib]
  field_simp

private lemma lem55_euler_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ := by
  refine prod_nonneg (fun p hp => inv_nonneg.mpr ?_)
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
  rw [sub_nonneg, div_le_one (by linarith)]
  exact h1

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (eC)

/-- P0015 display (2.1): the lab's `c_χ(m) = rem66_cchi χ m` is Mathlib's Gauss sum
`gaussSum χ (ZMod.stdAddChar.mulShift m)`, PROVED. -/
private theorem rem66_cchi_eq_gaussSum_mulShift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m : ℤ) : (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) = gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) := by
  unfold gaussSum
  symm
  refine Finset.sum_nbij' (fun a : ZMod q => a.val) (fun h => (h : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro h _; exact Finset.mem_univ _
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro h hh; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hh)
  · intro a _
    have e : (ZMod.stdAddChar.mulShift (m : ZMod q)) a =
        Complex.exp (2 * π * Complex.I * (((m * a.val : ℤ)) : ℂ) / q) := by
      rw [AddChar.mulShift_apply, ← ZMod.stdAddChar_coe]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [e, ZMod.natCast_zmod_val]
    congr 1
    unfold eC
    congr 1
    push_cast
    ring

/-- P0015 display (2.1) at `m = 1`: `τ(χ) = c_χ(1)` is Mathlib's
`gaussSum χ ZMod.stdAddChar`, PROVED. -/
private theorem rem66_cchi_one_eq_gaussSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) = gaussSum χ ZMod.stdAddChar := by
  rw [rem66_cchi_eq_gaussSum_mulShift, Int.cast_one, AddChar.mulShift_one]

/-- P0015 Lemma 5.1, first sentence, page 358, the upper half, PROVED: `|τ(χ)| ≤ q^{1/2}` for
every character `χ` mod `q`; for primitive `χ` Lemma 5.1 gives equality, and only this upper
bound is used on page 360. The proof is the energy identity `Σ_a |τ(χ, e_a)|² = q φ(q)`,
copied from the lab's `DERZ1997.Decomp1529c.gaussSum_norm_le`, a Mathlib only proof. -/
private theorem mv_lemma51_norm_le : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r →
    ‖(∑ hr66 ∈ Finset.range (r), (ψ) (hr66 : ZMod (r)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((r : ℕ) : ℝ)))‖ ≤ Real.sqrt r := by
  classical
  intro q χ hq1
  have : NeZero q := ⟨by omega⟩
  rw [rem66_cchi_one_eq_gaussSum]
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

/-- Splitting `j < r s` as `j = r i + j₀`, used for Lemma 5.2 of P0015, page 358, PROVED. -/
private theorem mv52_block (r : ℕ) (F : ℕ → ℂ) : ∀ s : ℕ,
    ∑ j ∈ range (r * s), F j = ∑ i ∈ range s, ∑ j ∈ range r, F (r * i + j) := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- For `ψ` mod `r` and `s > 1`, `Σ_{j < rs} ψ(j) e(j/(rs)) = 0`, since `Σ_{i<s} e(i/s) = 0`;
used for Lemma 5.2 of P0015, page 358, PROVED. -/
private theorem mv52_vanish {r : ℕ} (ψ : DirichletCharacter ℂ r) (s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hs1 : s ≠ 1) :
    ∑ j ∈ range (r * s), ψ (j : ZMod r) * eC ((j : ℝ) / (r * s : ℕ)) = 0 := by
  rw [mv52_block r _ s]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have e : ∀ i j : ℕ, ψ ((r * i + j : ℕ) : ZMod r) * eC (((r * i + j : ℕ) : ℝ) / (r * s : ℕ)) =
      (ψ (j : ZMod r) * eC ((j : ℝ) / (r * s : ℕ))) * eC ((i : ℝ) / s) := by
    intro i j
    have h1 : ((r * i + j : ℕ) : ZMod r) = (j : ZMod r) := by
      push_cast; rw [ZMod.natCast_self, zero_mul, zero_add]
    have h2 : ((r * i + j : ℕ) : ℝ) / (r * s : ℕ) = (j : ℝ) / (r * s : ℕ) + (i : ℝ) / s := by
      push_cast; field_simp; ring
    rw [h1, h2, rem66_eC_add]; ring
  simp_rw [e]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [rem66_geom s hs, ite_eq_right_of_eq_false _ _ (eq_false hs1)]
  simp

/-- P0015 Lemma 5.2, page 358, cited there from Davenport p. 148, PROVED. Let `χ` be
a character mod `k` induced by the primitive character `χ*` mod `r`, so `r | k`; then
`τ(χ) = μ(k/r) χ*(k/r) τ(χ*)`. Here `χ = changeLevel h χ*`. -/
private theorem mv_lemma52 : ∀ (r k : ℕ) (ψ : DirichletCharacter ℂ r) (h : r ∣ k), 1 ≤ k →
    ψ.IsPrimitive →
    (∑ hr66 ∈ Finset.range (k), ((changeLevel h ψ)) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((k : ℕ) : ℝ))) =
      ((ArithmeticFunction.moebius (k / r) : ℤ) : ℂ) * ψ ((k / r : ℕ) : ZMod r) *
        (∑ hr66 ∈ Finset.range (r), (ψ) (hr66 : ZMod (r)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((r : ℕ) : ℝ))) := by
  intro r k ψ h hk _
  have : NeZero k := ⟨by omega⟩
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)

  -- step 1: insert Σ_{d | (h,k)} μ(d)
  have h1 : ∀ x ∈ range k, (changeLevel h ψ) (x : ZMod k) * eC ((x : ℝ) * ((1 : ℤ) : ℝ) / k) =
      ∑ d ∈ (Nat.gcd x k).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (ψ (x : ZMod r) * eC ((x : ℝ) / k)) := by
    intro x _
    rw [← sum_mul, rem66_sum_moebius]
    have e : eC ((x : ℝ) * ((1 : ℤ) : ℝ) / k) = eC ((x : ℝ) / k) := by push_cast; rw [mul_one]
    rw [e]
    by_cases hc : Nat.Coprime x k
    · have hc' : Nat.gcd x k = 1 := hc
      have hic : IsCoprime (x : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
      have := changeLevel_eq_cast_of_dvd' ψ h hic
      push_cast at this
      rw [this]
      simp [hc']
    · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
      have hc' : Nat.gcd x k ≠ 1 := hc
      simp [hc']
  rw [sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := k.divisors) (s' := fun d => (range k).filter (fun x => d ∣ x))]
  swap
  · intro x d
    simp only [mem_range, Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    have hg : Nat.gcd x k ≠ 0 := (Nat.gcd_pos_of_pos_right x (by omega)).ne'
    constructor
    · rintro ⟨hh, ⟨hdh, hdq⟩, _⟩; exact ⟨⟨hh, hdh⟩, hdq, by omega⟩
    · rintro ⟨⟨hh, hdh⟩, hdq, _⟩; exact ⟨hh, ⟨hdh, hdq⟩, hg⟩
  simp_rw [← mul_sum]
  -- step 3: the inner sums
  have h3 : ∀ d ∈ k.divisors, ∑ x ∈ (range k).filter (fun x => d ∣ x),
      ψ (x : ZMod r) * eC ((x : ℝ) / k) =
      ψ (d : ZMod r) * ∑ j ∈ range (k / d), ψ (j : ZMod r) * eC ((j : ℝ) / (k / d : ℕ)) := by
    intro d hd
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    obtain ⟨n, hn⟩ := hdk
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn; omega)
    have hkd : k / d = n := by rw [hn]; exact Nat.mul_div_cancel_left n hd0
    rw [hkd, mul_sum]
    symm
    refine Finset.sum_nbij (fun j => d * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_filter, mem_range]
      rw [mem_range] at hj
      exact ⟨hn ▸ Nat.mul_lt_mul_of_pos_left hj hd0, dvd_mul_right d j⟩
    · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hd0 hab
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
      obtain ⟨hlt, j, rfl⟩ := hx
      refine ⟨j, ?_, rfl⟩
      simp only [mem_coe, mem_range]
      rw [hn] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    · intro j _
      rw [Nat.cast_mul, map_mul, mul_assoc]
      congr 2
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      rw [hn]
      push_cast; field_simp
  rw [sum_congr rfl (fun d hd => by rw [h3 d hd])]
  -- step 4: only d = k/r survives
  have hkr : k / r ∈ k.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h, by omega⟩
  have h4 : ∀ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (ψ (d : ZMod r) * ∑ j ∈ range (k / d), ψ (j : ZMod r) * eC ((j : ℝ) / (k / d : ℕ))) =
      if d = k / r then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ (d : ZMod r) *
        ∑ j ∈ range r, ψ (j : ZMod r) * eC ((j : ℝ) * ((1 : ℤ) : ℝ) / r) else 0 := by
    intro d hd
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases hc : Nat.Coprime d r
    · have hrkd : r ∣ k / d := by
        have hk' : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
        exact hc.symm.dvd_of_dvd_mul_left (hk' ▸ h)
      obtain ⟨s, hs⟩ := hrkd
      have hspos : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · rw [h0, mul_zero] at hs
          have := Nat.div_pos (Nat.le_of_dvd (by omega) hdk) hd0
          omega
        · exact h0
      by_cases hs1 : s = 1
      · have hdr : d = k / r := by
          subst hs1
          rw [mul_one] at hs
          rw [← hs, Nat.div_div_self hdk (by omega)]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hdr), hs, hs1, mul_one]
        push_cast
        simp_rw [mul_one]
        ring
      · have hdr : d ≠ k / r := by
          intro hdr
          apply hs1
          have : k / d = r := by rw [hdr, Nat.div_div_self h (by omega)]
          rw [this] at hs
          have := (Nat.mul_eq_left (by omega : r ≠ 0)).mp hs.symm
          exact this
        rw [ite_eq_right_of_eq_false _ _ (eq_false hdr), hs, mv52_vanish ψ s hr hspos hs1]
        simp
    · have hz : ψ (d : ZMod r) = 0 :=
        MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])
      rw [hz]; simp
  rw [sum_congr rfl h4, sum_ite_eq' k.divisors (k / r), ite_eq_left_of_eq_true _ _ (eq_true hkr)]

/-- P0015 Lemma 5.3 proof, page 358, PROVED: "Clearly `χ*(m) c_χ(m) = χ(m) c_χ(m) =
c_χ(1)`", the substitution `h ↦ hm` in display (2.1) for `(m, k) = 1`; here for any character
`χ` mod `k`, the second equality. -/
private theorem mv_lemma53_shift : ∀ (k : ℕ) (χ : DirichletCharacter ℂ k), 1 ≤ k → ∀ m : ℤ,
    IsCoprime m k → χ (m : ZMod k) * (∑ hr66 ∈ Finset.range (k), (χ) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((k : ℕ) : ℝ))) = (∑ hr66 ∈ Finset.range (k), (χ) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((k : ℕ) : ℝ))) := by
  intro k χ hk m hm
  have : NeZero k := ⟨by omega⟩
  rw [rem66_cchi_eq_gaussSum_mulShift, rem66_cchi_one_eq_gaussSum,
    ← ZMod.coe_unitOfIsCoprime m hm, gaussSum_mulShift_eq, ← mul_assoc,
    MulChar.inv_apply_eq_inv']
  have h0 : χ ((ZMod.unitOfIsCoprime m hm : (ZMod k)ˣ) : ZMod k) ≠ 0 := by
    intro h0
    have := DirichletCharacter.unit_norm_eq_one χ (ZMod.unitOfIsCoprime m hm)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rw [mul_inv_cancel₀ h0, one_mul]

/-- P0015 Lemma 5.3, page 358, PROVED from its one line proof `mv_lemma53_shift` and Lemma 5.2:
for `χ` mod `k` induced by the primitive `χ*` mod `r` and `(m, k) = 1`,
`c_χ(m) = χ̄*(m) μ(k/r) χ*(k/r) τ(χ*)`. -/
private theorem mv_lemma53 (H52 : type_of% @mv_lemma52)
    (r k : ℕ) (ψ : DirichletCharacter ℂ r) (h : r ∣ k) (hk : 1 ≤ k) (hp : ψ.IsPrimitive)
    (m : ℤ) (hm : IsCoprime m k) :
    (∑ hr66 ∈ Finset.range (k), ((changeLevel h ψ)) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((k : ℕ) : ℝ))) =
      ψ⁻¹ (m : ZMod r) * ((ArithmeticFunction.moebius (k / r) : ℤ) : ℂ) *
        ψ ((k / r : ℕ) : ZMod r) * (∑ hr66 ∈ Finset.range (r), (ψ) (hr66 : ZMod (r)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((r : ℕ) : ℝ))) := by
  have s := mv_lemma53_shift k (changeLevel h ψ) hk m hm
  rw [changeLevel_eq_cast_of_dvd' ψ h hm, H52 r k ψ h hk hp] at s
  have hmr : IsCoprime m (r : ℤ) := hm.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr h)
  have hu : IsUnit ((m : ℤ) : ZMod r) := by
    rw [← ZMod.coe_unitOfIsCoprime m hmr]; exact Units.isUnit _
  have hinv : ψ⁻¹ (m : ZMod r) * ψ (m : ZMod r) = 1 := by
    rw [MulChar.inv_apply_eq_inv']
    have : ψ (m : ZMod r) ≠ 0 := by
      intro h0
      have := DirichletCharacter.unit_norm_eq_one ψ hu.unit
      rw [IsUnit.unit_spec, h0, norm_zero] at this
      exact zero_ne_one this
    exact inv_mul_cancel₀ this
  calc (∑ hr66 ∈ Finset.range (k), ((changeLevel h ψ)) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((k : ℕ) : ℝ)))
      = ψ⁻¹ (m : ZMod r) * (ψ (m : ZMod r) * (∑ hr66 ∈ Finset.range (k), ((changeLevel h ψ)) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((k : ℕ) : ℝ)))) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [s]; ring

/-- P0015 Lemma 5.4 proof, Case 1, page 359, PROVED through Mathlib's
`factorsThrough_of_gaussSum_ne_zero`, the argument of the paper. With `q₁ = q/(q,|m|)` and `χ`
mod `q` induced by the primitive `χ*` mod `r`, here `r = χ.conductor`: if `r ∤ q₁` then
`S(b) = 0` for every `(b, q₁) = 1` in (5.3), so `c_χ(m) = 0`. -/
private theorem mv_lemma54_case1 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → ∀ m : ℤ,
    ¬ χ.conductor ∣ q / Nat.gcd q m.natAbs → (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) = 0 := by
  intro q χ hq m hnd
  have : NeZero q := ⟨by omega⟩
  rw [rem66_cchi_eq_gaussSum_mulShift]
  by_contra hne
  apply hnd
  set g := Nat.gcd q m.natAbs with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hq1dvd : q / g ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have he : (ZMod.stdAddChar.mulShift (m : ZMod q)).mulShift ((q / g : ℕ) : ZMod q) = 1 := by
    rw [AddChar.mulShift_mulShift]
    have hz : (m : ZMod q) * ((q / g : ℕ) : ZMod q) = 0 := by
      obtain ⟨t, ht⟩ : (g : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hgq : g * (q / g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgq' : (g : ℤ) * ((q / g : ℕ) : ℤ) = q := by exact_mod_cast hgq
      rw [← Int.cast_natCast (R := ZMod q) (q / g), ← Int.cast_mul,
        ZMod.intCast_zmod_eq_zero_iff_dvd, ht]
      exact ⟨t, by linear_combination t * hgq'⟩
    rw [hz, AddChar.mulShift_zero]
  have hf := factorsThrough_of_gaussSum_ne_zero _ hq1dvd he hne
  exact conductor_dvd_of_mem_conductorSet χ ((mem_conductorSet_iff χ).mpr hf)

/-- P0015 Lemma 5.4 proof, Case 2, page 359, the count behind `S(b) = χ*(b) φ(q)/φ(q₁)`,
PROVED: summing over the reduced residues mod `q` a function of the residue mod `q₁ | q`
gives the number of reduced residues mod `q` above `1` times the sum over reduced residues
mod `q₁`, since the reduction map on units is onto and its fibres are cosets. -/
private theorem mv_case2_fiber_sum {q q₁ : ℕ} [NeZero q] [NeZero q₁] (hdvd : q₁ ∣ q) (H : ZMod q₁ → ℂ) :
    ∑ a : ZMod q, (if IsUnit a then H (ZMod.castHom hdvd (ZMod q₁) a) else 0) =
      ((univ.filter (fun a : ZMod q => IsUnit a ∧ ZMod.castHom hdvd (ZMod q₁) a = 1)).card : ℂ) *
        ∑ b : ZMod q₁, (if IsUnit b then H b else 0) := by
  classical
  set pr := ZMod.castHom hdvd (ZMod q₁) with hpr
  rw [← Finset.sum_fiberwise univ pr, mul_sum]
  refine sum_congr rfl (fun b _ => ?_)
  have hin : ∑ a ∈ univ.filter (fun a => pr a = b), (if IsUnit a then H (pr a) else 0) =
      ∑ a ∈ univ.filter (fun a => pr a = b), (if IsUnit a then H b else 0) := by
    refine sum_congr rfl (fun a ha => ?_)
    rw [(mem_filter.mp ha).2]
  rw [hin, ← sum_filter, filter_filter]
  by_cases hb : IsUnit b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), sum_const, nsmul_eq_mul]
    congr 2
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hdvd hb.unit
    have hu' : pr (u : ZMod q) = b := by
      have := congrArg (fun v : (ZMod q₁)ˣ => (v : ZMod q₁)) hu
      simpa [ZMod.unitsMap_def, hpr] using this
    refine Finset.card_nbij' (fun a => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * a) (fun a => (u : ZMod q) * a)
      ?_ ?_ ?_ ?_
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha ⊢
      refine ⟨(Units.isUnit _).mul ha.2, ?_⟩
      rw [map_mul, ha.1]
      have : pr ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * pr (u : ZMod q) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [hu'] at this; exact this
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha ⊢
      refine ⟨by rw [map_mul, ha.2, hu', mul_one], (Units.isUnit _).mul ha.1⟩
    · intro a _
      simp only [← mul_assoc, Units.mul_inv, one_mul]
    · intro a _
      simp only [← mul_assoc, Units.inv_mul, one_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    rw [show (univ.filter (fun a : ZMod q => pr a = b ∧ IsUnit a)) = ∅ from ?_]
    · simp
    · ext a
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hab ha
      exact hb (hab ▸ ha.map pr)

/-- P0015 Lemma 5.4 proof, Case 2, pages 359 and 360, PROVED. With
`q₁ = q/(q,|m|)`, `m/q = m₁/q₁`, and `χ` mod `q` induced by the primitive `χ*` mod `r`: if
`r | q₁` then `S(b) = χ*(b) φ(q)/φ(q₁)` and `c_χ(m) = φ(q)/φ(q₁) c_{χ₁}(m₁)`, where `χ₁` is the
character mod `q₁` induced by `χ*`, here `changeLevel hd χ.primitiveCharacter`. -/
private theorem mv_lemma54_case2 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → ∀ m : ℤ,
    ∀ hd : χ.conductor ∣ q / Nat.gcd q m.natAbs,
    (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) =
      ((q.totient : ℂ) / ((q / Nat.gcd q m.natAbs).totient : ℂ)) *
        (∑ hr66 ∈ Finset.range ((q / Nat.gcd q m.natAbs)), ((changeLevel hd χ.primitiveCharacter)) (hr66 : ZMod ((q / Nat.gcd q m.natAbs))) * eC ((hr66 : ℝ) * (((m / (Nat.gcd q m.natAbs : ℤ))) : ℤ) / (((q / Nat.gcd q m.natAbs) : ℕ) : ℝ))) := by
  classical
  intro q χ hq m hd
  set g := Nat.gcd q m.natAbs with hg
  set q₁ := q / g with hq₁def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgq : g * q₁ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hq₁pos : 0 < q₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hgpos
  have : NeZero q := ⟨by omega⟩
  have : NeZero q₁ := ⟨by omega⟩
  have hq₁q : q₁ ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hmt : m / (g : ℤ) = t := by
    rw [ht]; exact Int.mul_ediv_cancel_left t (by exact_mod_cast hgpos.ne')
  rw [hmt]
  set ψ := χ.primitiveCharacter
  set χ₁ := changeLevel hd ψ with hχ₁
  have hχ : χ = changeLevel hq₁q χ₁ := by
    rw [hχ₁, ← changeLevel_trans]; exact (changeLevel_primitiveCharacter χ).symm
  set pr := ZMod.castHom hq₁q (ZMod q₁) with hpr
  set G : ZMod q₁ → ℂ := fun b => χ₁ b * (ZMod.stdAddChar.mulShift (t : ZMod q₁)) b with hG
  have hterm : ∀ a : ZMod q, χ a * (ZMod.stdAddChar.mulShift (m : ZMod q)) a =
      if IsUnit a then G (pr a) else 0 := by
    intro a
    by_cases ha : IsUnit a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), hG]
      simp only
      congr 1
      · rw [hχ, ← ha.unit_spec, changeLevel_eq_cast_of_dvd, hpr, ZMod.castHom_apply]
      · rw [AddChar.mulShift_apply, AddChar.mulShift_apply, hpr, ZMod.castHom_apply,
          ZMod.cast_eq_val]
        have e1 : (m : ZMod q) * a = ((m * a.val : ℤ) : ZMod q) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have e2 : (t : ZMod q₁) * ((a.val : ℕ) : ZMod q₁) = ((t * a.val : ℤ) : ZMod q₁) := by
          push_cast; rfl
        rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
        congr 1
        have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hgpos.ne'
        have hq0 : (q₁ : ℂ) ≠ 0 := by exact_mod_cast hq₁pos.ne'
        have hqC : (q : ℂ) = (g : ℂ) * q₁ := by exact_mod_cast hgq.symm
        rw [ht, hqC]
        push_cast
        field_simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), MulChar.map_nonunit _ ha, zero_mul]
  have hN := mv_case2_fiber_sum hq₁q G
  have hφ := mv_case2_fiber_sum hq₁q (fun _ => (1 : ℂ))
  have hcount : ∀ n : ℕ, [NeZero n] →
      ∑ a : ZMod n, (if IsUnit a then (1 : ℂ) else 0) = (n.totient : ℂ) := by
    intro n _
    have h := MulChar.sum_one_eq_card_units (R := ZMod n) (R' := ℂ)
    rw [ZMod.card_units_eq_totient] at h
    rw [← h]
    refine sum_congr rfl (fun a _ => ?_)
    by_cases ha : IsUnit a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), MulChar.one_apply ha]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), MulChar.map_nonunit _ ha]
  rw [hcount q, hcount q₁] at hφ
  set N := ((univ.filter (fun a : ZMod q => IsUnit a ∧ pr a = 1)).card : ℂ)
  have hφ1 : (q₁.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq₁pos).ne'
  have hNval : N = (q.totient : ℂ) / (q₁.totient : ℂ) := by
    rw [hφ]; field_simp
  have hG0 : ∑ b : ZMod q₁, (if IsUnit b then G b else 0) = ∑ b : ZMod q₁, G b := by
    refine sum_congr rfl (fun b _ => ?_)
    by_cases hb : IsUnit b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), hG]; simp only; rw [MulChar.map_nonunit _ hb, zero_mul]
  rw [rem66_cchi_eq_gaussSum_mulShift, rem66_cchi_eq_gaussSum_mulShift]
  unfold gaussSum
  rw [sum_congr rfl (fun a _ => hterm a), hN, hG0, hNval]

/-- P0015 Lemma 5.4, display (5.1), pages 358 to 360, PROVED from Case 1, Case 2 and
Lemma 5.3, "But `(m₁, q₁) = 1`, so (5.1) now follows from Lemma 5.3". Let `χ` be a character
mod `q` induced by the primitive character `χ*` mod `r`, here `χ*` is `χ.primitiveCharacter`
and `r` is `χ.conductor`. For an arbitrary integer `m` put `q₁ = q/(q, |m|)`. If `r ∤ q₁` then
`c_χ(m) = 0`. If `r | q₁` then `c_χ(m) = χ̄*(m/(q,|m|)) φ(q)/φ(q₁) μ(q₁/r) χ*(q₁/r) τ(χ*)`. -/
private theorem mv_lemma54_of (H52 : type_of% @mv_lemma52)
    :
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → ∀ m : ℤ,
    (¬ χ.conductor ∣ q / Nat.gcd q m.natAbs → (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) = 0) ∧
    (χ.conductor ∣ q / Nat.gcd q m.natAbs →
      (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) =
        χ.primitiveCharacter⁻¹ (((m / (Nat.gcd q m.natAbs : ℤ) : ℤ)) : ZMod χ.conductor) *
          ((q.totient : ℂ) / ((q / Nat.gcd q m.natAbs).totient : ℂ)) *
          ((ArithmeticFunction.moebius (q / Nat.gcd q m.natAbs / χ.conductor) : ℤ) : ℂ) *
          χ.primitiveCharacter ((q / Nat.gcd q m.natAbs / χ.conductor : ℕ) : ZMod χ.conductor) *
          (∑ hr66 ∈ Finset.range (χ.conductor), (χ.primitiveCharacter) (hr66 : ZMod (χ.conductor)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((χ.conductor : ℕ) : ℝ)))) := by
  intro q χ hq m
  refine ⟨mv_lemma54_case1 q χ hq m, fun hd => ?_⟩
  set g := Nat.gcd q m.natAbs with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hq₁ : 1 ≤ q / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hgpos
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hmt : m / (g : ℤ) = t := by
    rw [ht]; exact Int.mul_ediv_cancel_left t (by exact_mod_cast hgpos.ne')
  have hcop : IsCoprime (m / (g : ℤ)) ((q / g : ℕ) : ℤ) := by
    rw [hmt, Int.isCoprime_iff_gcd_eq_one]
    have hna : m.natAbs = g * t.natAbs := by rw [ht, Int.natAbs_mul]; rfl
    have ht' : t.natAbs = m.natAbs / g := by
      rw [hna]; exact (Nat.mul_div_cancel_left _ hgpos).symm
    change Nat.gcd t.natAbs (q / g) = 1
    rw [ht', Nat.gcd_comm]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  rw [mv_lemma54_case2 q χ hq m hd, mv_lemma53 H52 χ.conductor (q / g) χ.primitiveCharacter hd hq₁
    (primitiveCharacter_isPrimitive χ) _ hcop]
  ring

/-- From Lemmas 5.1 and 5.2, PROVED: `|τ(χ̄χ₀)| ≤ r^{1/2}`, and `τ(χ̄χ₀) = 0` unless
`(q/r, r) = 1` and `μ(q/r)² = 1`, as used on page 360. -/
private theorem mv_tau_bound (H52 : type_of% @mv_lemma52)
    (r q : ℕ) (ψ : DirichletCharacter ℂ r) (h : r ∣ q) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hp : ψ.IsPrimitive) :
    ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h ψ)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ ≤
      (if Nat.Coprime (q / r) r ∧ Squarefree (q / r) then Real.sqrt r else 0) := by
  have hinv : (changeLevel h ψ)⁻¹ = changeLevel h ψ⁻¹ := (map_inv _ _).symm
  have hpi : ψ⁻¹.IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]; exact hp
  rw [hinv, H52 r q ψ⁻¹ h hq hpi, norm_mul, norm_mul]
  have h51 := mv_lemma51_norm_le r ψ⁻¹ hr
  split_ifs with hc
  · have h1 : ‖((ArithmeticFunction.moebius (q / r) : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2 : ‖ψ⁻¹ ((q / r : ℕ) : ZMod r)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    calc _ ≤ 1 * 1 * Real.sqrt r := by gcongr
      _ = _ := by ring
  · rw [not_and_or] at hc
    rcases hc with hc | hc
    · have : ψ⁻¹ ((q / r : ℕ) : ZMod r) = 0 :=
        MulChar.map_nonunit _ (fun hu => hc ((ZMod.isUnit_iff_coprime _ _).mp hu))
      simp [this]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc]

/-- From Lemmas 5.1 and 5.4, PROVED: with `q₁ = q/(q,|m|)` and `r₃` the conductor of `χ`,
`|c_χ(m)| ≤ r₃^{1/2} φ(q)/φ(q₁)` if `r₃ | q₁`, and `c_χ(m) = 0` otherwise. -/
private theorem mv_cchi_bound (H52 : type_of% @mv_lemma52)

    (q : ℕ) (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (m : ℤ) :
    ‖(∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ)))‖ ≤
      (if χ.conductor ∣ q / Nat.gcd q m.natAbs then
        Real.sqrt χ.conductor * ((q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ))
      else 0) := by
  obtain ⟨h0, h1⟩ := mv_lemma54_of H52 q χ hq m
  split_ifs with hc
  · rw [h1 hc]
    have hc1 : 1 ≤ χ.conductor := by
      rcases Nat.eq_zero_or_pos χ.conductor with h | h
      · exact absurd (conductor_eq_zero_iff_level_eq_zero.mp h) (by omega)
      · exact h
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h51 := mv_lemma51_norm_le _ χ.primitiveCharacter hc1
    have e1 : ‖χ.primitiveCharacter⁻¹ (((m / (Nat.gcd q m.natAbs : ℤ) : ℤ)) :
        ZMod χ.conductor)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have e2 : ‖((ArithmeticFunction.moebius (q / Nat.gcd q m.natAbs / χ.conductor) : ℤ) :
        ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have e3 : ‖χ.primitiveCharacter ((q / Nat.gcd q m.natAbs / χ.conductor : ℕ) :
        ZMod χ.conductor)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have e4 : ‖((q.totient : ℂ) / ((q / Nat.gcd q m.natAbs).totient : ℂ))‖ =
        (q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ) := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    rw [e4]
    have h5 : 0 ≤ (q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ) := by positivity
    calc _ ≤ 1 * ((q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ)) * 1 * 1 *
          Real.sqrt χ.conductor := by gcongr
      _ = _ := by ring
  · rw [h0 hc, norm_zero]

/-- P0015 page 360, PROVED: "If `q` gives rise to a non-zero term in the sum then
`(q/rᵢ, rᵢ) = 1` and `μ(q/rᵢ)² = 1`, `i = 1, 2`, from which we deduce that `(k, r₄) = 1` and
`μ(k)² = 1`", with `q = r₄ k`, `r₄ = [r₁, r₂]`. -/
private theorem mv_p360_k_coprime (r₁ r₂ q : ℕ) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : r₁ ∣ q) (h₂ : r₂ ∣ q)
    (c₁ : Nat.Coprime (q / r₁) r₁ ∧ Squarefree (q / r₁))
    (c₂ : Nat.Coprime (q / r₂) r₂ ∧ Squarefree (q / r₂)) :
    Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) := by
  set r₄ := Nat.lcm r₁ r₂
  have h4 : r₄ ∣ q := Nat.lcm_dvd h₁ h₂
  obtain ⟨k, hk⟩ := h4
  have hr₄ : 0 < r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hqk : q / r₄ = k := by rw [hk]; exact Nat.mul_div_cancel_left k hr₄
  obtain ⟨t₁, ht₁⟩ := Nat.dvd_lcm_left r₁ r₂
  obtain ⟨t₂, ht₂⟩ := Nat.dvd_lcm_right r₁ r₂
  have hq₁ : q / r₁ = t₁ * k := by
    rw [hk, show r₄ = r₁ * t₁ from ht₁, mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
  have hq₂ : q / r₂ = t₂ * k := by
    rw [hk, show r₄ = r₂ * t₂ from ht₂, mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
  rw [hqk]
  have hd₁ : k ∣ q / r₁ := hq₁ ▸ dvd_mul_left k t₁
  have hd₂ : k ∣ q / r₂ := hq₂ ▸ dvd_mul_left k t₂
  refine ⟨?_, c₁.2.squarefree_of_dvd hd₁⟩
  have k1 : Nat.Coprime k r₁ := Nat.Coprime.coprime_dvd_left hd₁ c₁.1
  have k2 : Nat.Coprime k r₂ := Nat.Coprime.coprime_dvd_left hd₂ c₂.1
  exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul r₁ r₂) (Nat.Coprime.mul_right k1 k2)

/-- P0015 page 360, PROVED: for `q = r₄ k` with `(k, r₄) = 1`,
`q/(q,m) = (r₄/r₅)(k/(k,m))` with `r₅ = (r₄, m)`, and the two factors are coprime; so
`φ(q/(q,m)) = φ(k/(k,m)) φ(r₄/r₅)`. -/
private theorem mv_p360_q1 (r₄ k n : ℕ) (hc : Nat.Coprime k r₄) :
    (r₄ * k) / Nat.gcd (r₄ * k) n = (r₄ / Nat.gcd r₄ n) * (k / Nat.gcd k n) ∧
      Nat.Coprime (r₄ / Nat.gcd r₄ n) (k / Nat.gcd k n) := by
  have hg : Nat.gcd (r₄ * k) n = Nat.gcd r₄ n * Nat.gcd k n := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul n hc.symm, Nat.gcd_comm n r₄, Nat.gcd_comm n k]
  refine ⟨?_, ?_⟩
  · rw [hg, Nat.div_mul_div_comm (Nat.gcd_dvd_left r₄ n) (Nat.gcd_dvd_left k n)]
  · exact Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left r₄ n))
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n)) hc.symm)

/-- P0015 page 360, PROVED: "Clearly `r₃ | r₄`": the conductor of `χ₁χ₂χ₀` divides `[r₁, r₂]`. -/
private theorem mv_p360_r3_dvd (r₁ r₂ q : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂) (hq : 1 ≤ q) (h : r₁ ∣ q ∧ r₂ ∣ q) :
    (changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂).conductor ∣ Nat.lcm r₁ r₂ := by
  have : NeZero q := ⟨by omega⟩
  have h4 : Nat.lcm r₁ r₂ ∣ q := Nat.lcm_dvd h.1 h.2
  have e : changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂ = changeLevel h4
      (changeLevel (Nat.dvd_lcm_left r₁ r₂) ψ₁ * changeLevel (Nat.dvd_lcm_right r₁ r₂) ψ₂) := by
    rw [map_mul, ← changeLevel_trans, ← changeLevel_trans]
  rw [e]
  exact conductor_dvd_of_mem_conductorSet _ ((mem_conductorSet_iff _).mpr
    (changeLevel_factorsThrough _ _))

/-- P0015 Lemma 5.5 proof, display (5.5) termwise, page 360, PROVED from
Lemmas 5.1, 5.3 and 5.4, proved here, and Lemma 5.2 as a hypothesis: the exact statement of
`lem55_termwise`, with the absolute constant `C = 1`. -/
private theorem lem55_termwise_of_leaves (H52 : type_of% @mv_lemma52)
    :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), 1 ≤ r₁ → 1 ≤ r₂ → ψ₁.IsPrimitive → ψ₂.IsPrimitive →
    ∀ m : ℤ, m ≠ 0 → ∀ q : ℕ, 1 ≤ q → ∀ h : r₁ ∣ q ∧ r₂ ∣ q,
      ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2 ≤
        C * (Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
            (((Nat.lcm r₁ r₂).totient : ℝ) *
              ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))) *
          (if Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) then
            1 / (((q / Nat.lcm r₁ r₂).totient : ℝ) *
              (((q / Nat.lcm r₁ r₂) / Nat.gcd (q / Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))
          else 0)
    ) := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro r₁ r₂ ψ₁ ψ₂ hr₁ hr₂ hp₁ hp₂ m hm q hq h
  set r₄ := Nat.lcm r₁ r₂ with hr₄def
  set n := m.natAbs with hn
  set χ := changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂ with hχ
  have hr₄ : 0 < r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hb₁ := mv_tau_bound H52 r₁ q ψ₁ h.1 hr₁ hq hp₁
  have hb₂ := mv_tau_bound H52 r₂ q ψ₂ h.2 hr₂ hq hp₂
  have hcb := mv_cchi_bound H52 q χ hq m
  rw [← hn] at hcb
  rw [norm_mul, norm_mul]
  set X := ‖(∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ)))‖
  set Y := ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖
  set Z := ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖
  have hX0 : 0 ≤ X := norm_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hZ0 : 0 ≤ Z := norm_nonneg _
  set k := q / r₄ with hkdef
  have hqk : q = r₄ * k := (Nat.mul_div_cancel' (Nat.lcm_dvd h.1 h.2)).symm
  have hRHS : 0 ≤ (1 : ℝ) * (Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / (Nat.gcd r₄ n)) /
      ((r₄.totient : ℝ) * ((r₄ / Nat.gcd r₄ n).totient : ℝ))) *
      (if Nat.Coprime k r₄ ∧ Squarefree k then
        1 / ((k.totient : ℝ) * ((k / Nat.gcd k n).totient : ℝ)) else 0) := by
    have : 0 ≤ (if Nat.Coprime k r₄ ∧ Squarefree k then
        1 / ((k.totient : ℝ) * ((k / Nat.gcd k n).totient : ℝ)) else (0 : ℝ)) := by
      split_ifs <;> positivity
    positivity
  by_cases c₁ : Nat.Coprime (q / r₁) r₁ ∧ Squarefree (q / r₁)
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c₁)] at hb₁
    rw [show X * Y * Z = 0 by rw [le_antisymm hb₁ hY0]; ring, zero_div]; exact hRHS
  by_cases c₂ : Nat.Coprime (q / r₂) r₂ ∧ Squarefree (q / r₂)
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c₂)] at hb₂
    rw [show X * Y * Z = 0 by rw [le_antisymm hb₂ hZ0]; ring, zero_div]; exact hRHS
  rw [ite_eq_left_of_eq_true _ _ (eq_true c₁)] at hb₁
  rw [ite_eq_left_of_eq_true _ _ (eq_true c₂)] at hb₂
  have hk := mv_p360_k_coprime r₁ r₂ q hr₁ hr₂ h.1 h.2 c₁ c₂
  rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hRHS ⊢
  by_cases c₃ : χ.conductor ∣ q / Nat.gcd q n
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c₃)] at hcb
    rw [show X * Y * Z = 0 by rw [le_antisymm hcb hX0]; ring, zero_div]; exact hRHS
  rw [ite_eq_left_of_eq_true _ _ (eq_true c₃)] at hcb
  -- the arithmetic of page 360
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hqk; omega
    · exact h0
  obtain ⟨hq1, hcop⟩ := mv_p360_q1 r₄ k n hk.1
  set A := r₄ / Nat.gcd r₄ n with hA
  set B := k / Nat.gcd k n with hB
  have hApos : 0 < A := Nat.div_pos (Nat.le_of_dvd hr₄ (Nat.gcd_dvd_left r₄ n))
    (Nat.gcd_pos_of_pos_left _ hr₄)
  have hBpos : 0 < B := Nat.div_pos (Nat.le_of_dvd hkpos (Nat.gcd_dvd_left k n))
    (Nat.gcd_pos_of_pos_left _ hkpos)
  have hq1' : q / Nat.gcd q n = A * B := by rw [hqk]; exact hq1
  have hφq : q.totient = r₄.totient * k.totient := by
    rw [hqk]; exact Nat.totient_mul hk.1.symm
  have hφq1 : (q / Nat.gcd q n).totient = A.totient * B.totient := by
    rw [hq1']; exact Nat.totient_mul hcop
  have hr3 : χ.conductor ∣ r₄ := mv_p360_r3_dvd r₁ r₂ q ψ₁ ψ₂ hq h
  have hr3B : Nat.Coprime χ.conductor B :=
    Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n))
      (Nat.Coprime.coprime_dvd_left hr3 hk.1.symm)
  have hr3A : χ.conductor ∣ A := by
    rw [hq1'] at c₃; exact hr3B.dvd_of_dvd_mul_right c₃
  have hr3le : (χ.conductor : ℝ) ≤ A := by exact_mod_cast Nat.le_of_dvd hApos hr3A
  have hAR : ((r₁ : ℝ) * r₂ * r₄ / (Nat.gcd r₄ n)) = (r₁ : ℝ) * r₂ * A := by
    have hg0 : ((Nat.gcd r₄ n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left _ hr₄).ne'
    rw [hA, Nat.cast_div (Nat.gcd_dvd_left r₄ n) hg0, mul_div_assoc]
  rw [hAR]
  rw [hφq1] at hcb
  rw [hφq] at hcb ⊢
  have ha : 0 < (r₄.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₄
  have hb : 0 < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hkpos
  have hc : 0 < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hApos
  have hd : 0 < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hBpos
  push_cast at hcb ⊢
  set a := (r₄.totient : ℝ)
  set b := (k.totient : ℝ)
  set c := (A.totient : ℝ)
  set d := (B.totient : ℝ)
  have hS : Real.sqrt χ.conductor * Real.sqrt r₁ * Real.sqrt r₂ ≤
      Real.sqrt ((r₁ : ℝ) * r₂ * A) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [show (0 : ℝ) ≤ (r₁ : ℝ) * r₂ by positivity]
  have hS0 : 0 ≤ Real.sqrt χ.conductor := Real.sqrt_nonneg _
  calc X * Y * Z / (a * b) ^ 2
      ≤ Real.sqrt χ.conductor * (a * b / (c * d)) * Real.sqrt r₁ * Real.sqrt r₂ /
          (a * b) ^ 2 := by gcongr
    _ = (Real.sqrt χ.conductor * Real.sqrt r₁ * Real.sqrt r₂) / (a * c * (b * d)) := by
          field_simp
    _ ≤ Real.sqrt ((r₁ : ℝ) * r₂ * A) / (a * c * (b * d)) := by gcongr
    _ = _ := by field_simp

/-- The exact statement of `lem55_termwise`, PROVED, from Lemma 5.2 `mv_lemma52`,
proved above. -/
private theorem lem55_termwise_split :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), 1 ≤ r₁ → 1 ≤ r₂ → ψ₁.IsPrimitive → ψ₂.IsPrimitive →
    ∀ m : ℤ, m ≠ 0 → ∀ q : ℕ, 1 ≤ q → ∀ h : r₁ ∣ q ∧ r₂ ∣ q,
      ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2 ≤
        C * (Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
            (((Nat.lcm r₁ r₂).totient : ℝ) *
              ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))) *
          (if Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) then
            1 / (((q / Nat.lcm r₁ r₂).totient : ℝ) *
              (((q / Nat.lcm r₁ r₂) / Nat.gcd (q / Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))
          else 0)
    ) :=
  lem55_termwise_of_leaves mv_lemma52

open DirichletCharacter in

private theorem lem55_termwise :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), 1 ≤ r₁ → 1 ≤ r₂ → ψ₁.IsPrimitive → ψ₂.IsPrimitive →
    ∀ m : ℤ, m ≠ 0 → ∀ q : ℕ, 1 ≤ q → ∀ h : r₁ ∣ q ∧ r₂ ∣ q,
      ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2 ≤
        C * (Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
            (((Nat.lcm r₁ r₂).totient : ℝ) *
              ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))) *
          (if Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) then
            1 / (((q / Nat.lcm r₁ r₂).totient : ℝ) *
              (((q / Nat.lcm r₁ r₂) / Nat.gcd (q / Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))
          else 0)
    ) := lem55_termwise_split

open DirichletCharacter in

/-- P0015 Lemma 5.5, display (5.4), page 360: the exact statement of `rem66_lemma55`, PROVED
from the four leaves of its proof on pages 360 and 361. -/
private theorem lemma55_of_leaves (H1 : type_of% @lem55_termwise) (H2 : type_of% @lem55_ksum)
    (H3 : type_of% @lem55_pi12) (H4 : type_of% @lem55_prod_combine) :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), ψ₁.IsPrimitive → ψ₂.IsPrimitive → ∀ m : ℤ, m ≠ 0 →
    ∀ N : ℕ, ∑ q ∈ Icc 1 N, (if h : r₁ ∣ q ∧ r₂ ∣ q then
        ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2
      else 0) ≤ C * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ))
    ) := by
  classical
  obtain ⟨C1, hC1, h1⟩ := H1
  obtain ⟨C2, hC2, h2⟩ := H2
  obtain ⟨C3, hC3, h3⟩ := H3
  refine ⟨C1 * C2 * C3, by positivity, ?_⟩
  intro r₁ r₂ ψ₁ ψ₂ hp₁ hp₂ m hm N
  have hρ : 0 ≤ C1 * C2 * C3 * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos r₁ with hr₁ | hr₁
  · refine le_trans (le_of_eq (sum_eq_zero fun q hq => dif_neg ?_)) hρ
    rintro ⟨h, -⟩
    have := (mem_Icc.mp hq).1
    rw [hr₁, zero_dvd_iff] at h
    omega
  rcases Nat.eq_zero_or_pos r₂ with hr₂ | hr₂
  · refine le_trans (le_of_eq (sum_eq_zero fun q hq => dif_neg ?_)) hρ
    rintro ⟨-, h⟩
    have := (mem_Icc.mp hq).1
    rw [hr₂, zero_dvd_iff] at h
    omega
  set r₄ := Nat.lcm r₁ r₂ with hr₄
  have hr₄1 : 1 ≤ r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  set A := Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / (Nat.gcd r₄ m.natAbs)) /
    ((r₄.totient : ℝ) * ((r₄ / Nat.gcd r₄ m.natAbs).totient : ℝ)) with hA
  have hA0 : 0 ≤ A := by positivity
  set g : ℕ → ℝ := fun q => if r₄ ∣ q then
      (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
        1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
      else 0) else 0 with hg
  set P1 := ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹
  set P2 := ∏ p ∈ (Nat.gcd r₄ m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹
  have hP1 : 0 ≤ P1 := lem55_euler_nonneg _ (fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  have hP2 : 0 ≤ P2 := lem55_euler_nonneg _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  calc ∑ q ∈ Icc 1 N, (if h : r₁ ∣ q ∧ r₂ ∣ q then
        ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2
      else 0)
        ≤ ∑ q ∈ Icc 1 N, C1 * A * g q := by
          refine sum_le_sum (fun q hq => ?_)
          have hq1 := (mem_Icc.mp hq).1
          by_cases h : r₁ ∣ q ∧ r₂ ∣ q
          · rw [dif_pos h]
            have hd : r₄ ∣ q := Nat.lcm_dvd h.1 h.2
            have := h1 r₁ r₂ ψ₁ ψ₂ hr₁ hr₂ hp₁ hp₂ m hm q hq1 h
            simp only [hg, if_pos hd]
            exact this
          · rw [dif_neg h]
            have : 0 ≤ g q := by
              simp only [hg]
              split_ifs <;> positivity
            positivity
    _ = C1 * A * ∑ q ∈ Icc 1 N, g q := by rw [mul_sum]
    _ ≤ C1 * A * (C2 * P1) := mul_le_mul_of_nonneg_left (h2 r₄ hr₄1 m hm N) (by positivity)
    _ ≤ C1 * (C3 * P2) * (C2 * P1) := by
          gcongr
          exact h3 r₁ r₂ hr₁ hr₂ m hm
    _ = C1 * C2 * C3 * (P1 * P2) := by ring
    _ = C1 * C2 * C3 * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ)) := by
          rw [H4 r₄ hr₄1 m hm]

open DirichletCharacter in

private theorem rem66_lemma55 :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), ψ₁.IsPrimitive → ψ₂.IsPrimitive → ∀ m : ℤ, m ≠ 0 →
    ∀ N : ℕ, ∑ q ∈ Icc 1 N, (if h : r₁ ∣ q ∧ r₂ ∣ q then
        ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2
      else 0) ≤ C * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ))
    ) :=
  lemma55_of_leaves lem55_termwise lem55_ksum lem55_pi12 lem55_prod_combine

open DirichletCharacter in

/-- P0015 display (6.8), page 362, the first sum, PROVED from the grouping lemma, Lemma 5.5 with
`χ₂` the character mod `1`, and Lemma 5.2 `τ(χ̄₀) = μ(q)`:
`Σ_{q≤P} μ(q)²φ(q)⁻² Σ_χ |c_χ(-n) τ(χ̄)| W(χ*) ≪ n φ(n)⁻¹ W`. -/
private theorem rem66_group_second_of (hL : type_of% @rem66_lemma55) : ∃ C : ℝ, 0 < C ∧ ∀ P X : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∑ q ∈ Icc 1 ⌊P⌋₊, ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) ≤ C * ((n : ℝ) / (n.totient : ℝ)) * mvW P X := by
  classical
  obtain ⟨C, hC, h55⟩ := hL
  refine ⟨C, hC, fun P X n hn => ?_⟩
  set N := ⌊P⌋₊
  set ρ := (n : ℝ) / (n.totient : ℝ)
  set F : (q : ℕ) → DirichletCharacter ℂ q → ℝ := fun q χ =>
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 *
      ‖(∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ with hF
  set D : ℕ → ℕ → ℝ := fun q r => if h : r ∣ q then
      ∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
        F q (changeLevel h ψ.1) * Wnorm P X ψ.1 else 0 with hD
  have step1 : ∀ q ∈ Icc 1 N, ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) = ∑ r ∈ Icc 1 N, D q r := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqN : q ≤ N := (mem_Icc.mp hq).2
    have e1 : ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) = ∑ᶠ χ : DirichletCharacter ℂ q,
        F q χ * (fun r (ψ : DirichletCharacter ℂ r) => Wnorm P X ψ) χ.conductor
          χ.primitiveCharacter := by

      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_sum]
      refine sum_congr rfl (fun χ _ => ?_)
      simp only [hF]; ring
    rw [e1, rem66_group_by_primitive hq1 (F q) (fun r ψ => Wnorm P X ψ)]
    refine sum_subset (Icc_subset_Icc le_rfl hqN) (fun r hrN hrq => ?_)
    have : ¬ r ∣ q := by
      intro h; apply hrq; rw [mem_Icc] at hrN ⊢
      exact ⟨hrN.1, Nat.le_of_dvd (by omega) h⟩
    simp only [dif_neg this]
  rw [sum_congr rfl step1, sum_comm]
  unfold mvW
  rw [mul_sum]
  refine sum_le_sum (fun r hr => ?_)
  have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
  have hW : ∀ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, 0 ≤ Wnorm P X ψ.1 :=
    fun ψ => Real.sqrt_nonneg _
  have e2 : ∑ q ∈ Icc 1 N, D q r = ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
      (∑ q ∈ Icc 1 N, if h : r ∣ q then F q (changeLevel h ψ.1) else 0) * Wnorm P X ψ.1 := by
    simp only [hD, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun q _ => ?_)
    by_cases h : r ∣ q
    · simp only [dif_pos h, finsum_eq_sum_of_fintype]
    · simp only [dif_neg h, zero_mul, sum_const_zero]
  rw [e2, finsum_eq_sum_of_fintype, mul_sum]
  refine sum_le_sum (fun ψ _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (hW ψ)
  have h1 := h55 r 1 ψ.1 1 ψ.2 isPrimitive_one_level_one (-(n : ℤ)) (by omega) N
  have hnat : (-(n : ℤ)).natAbs = n := by simp
  rw [hnat] at h1
  refine le_trans (le_of_eq (sum_congr rfl (fun q hq => ?_))) h1
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  by_cases h : r ∣ q
  · rw [dif_pos h, dif_pos ⟨h, one_dvd q⟩]
    have ht : (∑ hr66 ∈ Finset.range (q), ((1 : DirichletCharacter ℂ q)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) =
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
      have := rem66_tau_principal q hq1; rwa [inv_one] at this
    simp only [hF, changeLevel_one, mul_one, inv_one, ht]
    rw [norm_mul _ (((ArithmeticFunction.moebius q : ℤ) : ℂ)), Complex.norm_intCast]
    have habs : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| =
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 := by
      rw [← Int.cast_abs, ← Int.cast_pow, ArithmeticFunction.abs_moebius,
        ArithmeticFunction.moebius_sq]
    rw [habs]; ring
  · rw [dif_neg h, dif_neg (fun h' => h h'.1)]

open Classical DirichletCharacter in

/-- The grouping of P0015 page 362 before (6.8) with finite sums and the range of `r` widened
to `1 ≤ r ≤ N` for `q ≤ N`. -/
private lemma rem66_group_sum {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (hqN : q ≤ N)
    (F : DirichletCharacter ℂ q → ℝ) (H : (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    ∑ χ : DirichletCharacter ℂ q, F χ * H χ.conductor χ.primitiveCharacter =
      ∑ r ∈ Icc 1 N, if h : r ∣ q then
        ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, F (changeLevel h ψ.1) * H r ψ.1
      else 0 := by
  classical
  rw [← finsum_eq_sum_of_fintype, rem66_group_by_primitive hq F H]
  refine sum_subset (Icc_subset_Icc le_rfl hqN) (fun r hrN hrq => ?_) |>.trans ?_
  · have : ¬ r ∣ q := by
      intro h; apply hrq; rw [mem_Icc] at hrN ⊢
      exact ⟨hrN.1, Nat.le_of_dvd (by omega) h⟩
    simp only [dif_neg this]
  · refine sum_congr rfl (fun r _ => ?_)
    by_cases h : r ∣ q
    · simp only [dif_pos h, finsum_eq_sum_of_fintype]
    · simp only [dif_neg h]

open DirichletCharacter in

/-- P0015 display (6.8), page 362, the second sum, PROVED from the grouping lemma twice and
Lemma 5.5: `Σ_{q≤P} φ(q)⁻² Σ_{χ,χ'} |c_{χχ'}(-n) τ(χ̄) τ(χ̄')| W(χ*) W(χ'*) ≪ n φ(n)⁻¹ W²`. -/
private theorem rem66_group_third_of (hL : type_of% @rem66_lemma55) : ∃ C : ℝ, 0 < C ∧ ∀ P X : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∑ q ∈ Icc 1 ⌊P⌋₊, (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) ≤ C * ((n : ℝ) / (n.totient : ℝ)) * mvW P X ^ 2 := by
  classical
  obtain ⟨C, hC, h55⟩ := hL
  refine ⟨C, hC, fun P X n hn => ?_⟩
  set N := ⌊P⌋₊
  set ρ := (n : ℝ) / (n.totient : ℝ)
  set G : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℝ := fun q χ χ' =>
    ‖(∑ hr66 ∈ Finset.range (q), ((χ * χ')) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ'⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
      (q.totient : ℝ) ^ 2 with hG
  set Wf : (r : ℕ) → DirichletCharacter ℂ r → ℝ := fun r ψ => Wnorm P X ψ with hWf
  set E : ℕ → ℕ → ℕ → ℝ := fun q r₁ r₂ => if h : r₁ ∣ q ∧ r₂ ∣ q then
      ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) * Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1
      else 0 with hE
  have step1 : ∀ q ∈ Icc 1 N, (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) = ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, E q r₁ r₂ := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqN : q ≤ N := (mem_Icc.mp hq).2
    have e1 : (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) = ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
        (G q χ χ' * Wf χ.conductor χ.primitiveCharacter) *
          Wf χ'.conductor χ'.primitiveCharacter := by

      simp only [finsum_eq_sum_of_fintype]
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun χ _ => ?_)
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun χ' _ => ?_)
      simp only [hG, hWf]; ring
    rw [e1]
    simp_rw [rem66_group_sum hq1 N hqN _ Wf]
    rw [sum_comm]
    have e2 : ∀ r₂ ∈ Icc 1 N, (∑ χ : DirichletCharacter ℂ q, if h : r₂ ∣ q then
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q χ (changeLevel h ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Wf r₂ ψ₂.1
        else 0) = ∑ r₁ ∈ Icc 1 N, E q r₁ r₂ := by
      intro r₂ _
      by_cases h2 : r₂ ∣ q
      · simp only [dif_pos h2]
        have e3 : ∀ χ : DirichletCharacter ℂ q, ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            G q χ (changeLevel h2 ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Wf r₂ ψ₂.1 =
            (∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
              G q χ (changeLevel h2 ψ₂.1) * Wf r₂ ψ₂.1) * Wf χ.conductor χ.primitiveCharacter := by
          intro χ; rw [sum_mul]; refine sum_congr rfl (fun ψ₂ _ => by ring)
        simp_rw [e3]
        rw [rem66_group_sum hq1 N hqN _ Wf]
        refine sum_congr rfl (fun r₁ _ => ?_)
        by_cases h1 : r₁ ∣ q
        · simp only [hE, dif_pos h1, dif_pos (And.intro h1 h2), sum_mul]
          refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => ?_))
          simp only [hWf]; ring
        · simp only [hE, dif_neg h1]
          rw [dif_neg (fun h => h1 h.1)]
      · simp only [dif_neg h2, sum_const_zero]
        refine (sum_eq_zero (fun r₁ _ => ?_)).symm
        simp only [hE]; rw [dif_neg (fun h => h2 h.2)]
    rw [sum_congr rfl e2, sum_comm]
  rw [sum_congr rfl step1, sum_comm]
  rw [sum_congr rfl (fun r₁ _ => sum_comm)]
  -- now Σ_{r₁} Σ_{r₂} Σ_q E q r₁ r₂
  set w : ℕ → ℝ := fun r => ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wnorm P X ψ.1
    with hw
  have hmv : mvW P X = ∑ r ∈ Icc 1 N, w r := by
    unfold mvW; refine sum_congr rfl (fun r _ => ?_); rw [finsum_eq_sum_of_fintype]
  have hbound : ∀ r₁ ∈ Icc 1 N, ∀ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂ ≤ C * ρ * (w r₁ * w r₂) := by
    intro r₁ _ r₂ _
    set K : ℕ → {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive} →
        {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive} → ℝ := fun q ψ₁ ψ₂ =>
      if h : r₁ ∣ q ∧ r₂ ∣ q then G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) else 0
      with hK
    have eq1 : ∑ q ∈ Icc 1 N, E q r₁ r₂ =
        ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
          ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            (∑ q ∈ Icc 1 N, K q ψ₁ ψ₂) * (Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1) := by
      calc ∑ q ∈ Icc 1 N, E q r₁ r₂
          = ∑ q ∈ Icc 1 N, ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1) := by
            refine sum_congr rfl (fun q _ => ?_)
            by_cases h : r₁ ∣ q ∧ r₂ ∣ q
            · simp only [hE, hK, dif_pos h]
              refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => by ring))
            · simp only [hE, hK, dif_neg h, zero_mul, sum_const_zero]
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1) := sum_comm
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
                K q ψ₁ ψ₂ * (Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1) :=
            sum_congr rfl (fun ψ₁ _ => sum_comm)
        _ = _ := by simp only [sum_mul]
    rw [eq1]
    have hw1 : w r₁ * w r₂ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1 := by
      simp only [hw]; rw [sum_mul_sum]
    rw [hw1, mul_sum]
    refine sum_le_sum (fun ψ₁ _ => ?_)
    rw [mul_sum]
    refine sum_le_sum (fun ψ₂ _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h1 := h55 r₁ r₂ ψ₁.1 ψ₂.1 ψ₁.2 ψ₂.2 (-(n : ℤ)) (by omega) N
    have hnat : (-(n : ℤ)).natAbs = n := by simp
    rw [hnat] at h1
    exact h1
  have hw0 : ∀ r, 0 ≤ w r := fun r => sum_nonneg (fun ψ _ => Real.sqrt_nonneg _)
  calc ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂
      ≤ ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, C * ρ * (w r₁ * w r₂) :=
        sum_le_sum (fun r₁ h1 => sum_le_sum (fun r₂ h2 => hbound r₁ h1 r₂ h2))
    _ = C * ρ * mvW P X ^ 2 := by
        rw [hmv, sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl (fun r₁ _ => ?_)
        rw [mul_sum]

/-- `A₂ ≥ 0`, the first sum of P0015 display (6.6) has nonnegative terms. -/
private lemma rem66_A2_nonneg (P X : ℝ) (q n : ℕ) : 0 ≤ ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) := by

  refine mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (finsum_nonneg (fun χ => ?_))
  exact mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- For `δ < 1/100` and `X ≥ 4`, `2P ≤ X` with `P = X^{6δ}`, the range where P0015 display (6.7)
applies. -/
private lemma rem66_two_P_le (δ X : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 100) (hX : 4 ≤ X) :
    2 * X ^ (6 * δ) ≤ X := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have h1 : X ^ (6 * δ) ≤ X ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h2 : X ^ ((1 : ℝ) / 2) = Real.sqrt X := (Real.sqrt_eq_rpow X).symm
  have h3 : 2 ≤ Real.sqrt X := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX
  have h4 : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
  rw [h2] at h1
  nlinarith

/-- P0015 displays (6.1) to (6.9), pages 361 to 363, the statement of `mv_remainder_66_68`,
PROVED CONDITIONAL ON Lemma 5.5 of page 360, passed as the hypothesis `hL`. -/
private theorem rem66_of_lemma55 (hL : type_of% @rem66_lemma55) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      ‖R1 (X ^ (6 * δ)) X (n : ℤ) -
          ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, mainWeight q n * arcIntegral (X ^ (6 * δ)) X q n‖ ≤
        C * ((n : ℝ) / (n.totient : ℝ)) *
          (mvW (X ^ (6 * δ)) X * Real.sqrt X + mvW (X ^ (6 * δ)) X ^ 2) := by
  obtain ⟨C2, hC2, h2⟩ := rem66_group_second_of hL
  obtain ⟨C3, hC3, h3⟩ := rem66_group_third_of hL
  refine ⟨2 * C2 + C3, by positivity, ?_⟩
  intro δ hδ hδ1
  obtain ⟨X₁, hX₁⟩ := rem66_arc_decomp δ hδ hδ1
  refine ⟨max X₁ 4, ?_⟩
  intro X hX n hn hnX
  have hXa : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX4 : (4 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  set P := X ^ (6 * δ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg hX0.le _
  have hPX : 2 * P ≤ X := rem66_two_P_le δ X hδ hδ1 hX4
  set s := Icc 1 ⌊P⌋₊ with hs
  have hqs : ∀ q ∈ s, 1 ≤ q ∧ (q : ℝ) ≤ P := fun q hq =>
    ⟨(mem_Icc.mp hq).1, le_trans (by exact_mod_cast (mem_Icc.mp hq).2) (Nat.floor_le hP0)⟩
  have hdiff : R1 P X (n : ℤ) - ∑ q ∈ s, mainWeight q n * arcIntegral P X q n =
      ∑ q ∈ s, ((2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))) := by
    rw [hX₁ X hXa n, ← sum_sub_distrib]
    refine sum_congr rfl (fun q hq => ?_)
    rw [rem66_expand_64 P X q n (hqs q hq).1 (hqs q hq).2]
    ring
  rw [hdiff]
  set W := mvW P X
  set ρ := (n : ℝ) / (n.totient : ℝ)
  have hρ0 : 0 ≤ ρ := by positivity
  have hW0 : 0 ≤ W := sum_nonneg (fun r _ => finsum_nonneg (fun χ => Real.sqrt_nonneg _))
  have hsq0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hterm : ∀ q ∈ s, ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖ ≤
      2 * Real.sqrt X * ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) := by
    intro q hq
    obtain ⟨hq1, hqP⟩ := hqs q hq
    have hT := rem66_T_L2 P X q hq1 hP0 hX0 hPX
    have hsT := Real.sqrt_le_sqrt hT
    have hA := rem66_A2_nonneg P X q n
    calc ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖
        ≤ ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n))))‖ + ‖(1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖ := norm_add_le _ _
      _ ≤ 2 * Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2) *
            ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) :=
          add_le_add (rem66_cs_second P X q n hq1 hqP hX0) (rem66_cs_third P X q n hq1 hqP hX0)
      _ ≤ 2 * Real.sqrt X * ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) := by
          gcongr
  calc ‖∑ q ∈ s, ((2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n)))))‖
      ≤ ∑ q ∈ s, ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ s, (2 * Real.sqrt X * ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter)) := sum_le_sum hterm
    _ = 2 * Real.sqrt X * ∑ q ∈ s, ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + ∑ q ∈ s, (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ 2 * Real.sqrt X * (C2 * ρ * W) + C3 * ρ * W ^ 2 := by
        gcongr
        · exact h2 P X n hn
        · exact h3 P X n hn
    _ ≤ (2 * C2 + C3) * ρ * (W * Real.sqrt X + W ^ 2) := by
        have h1 : 0 ≤ C3 * ρ * (W * Real.sqrt X) := by positivity
        have h2' : 0 ≤ 2 * C2 * ρ * W ^ 2 := by positivity
        nlinarith

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 eC nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (singularSeries NoExceptionalReal SingularSeriesEvenLowerBP exp_neg_le_inv)

/-- LEAF: P0015 displays (6.1) to (6.9), pages 361 to 363, class HARD.
For `α ∈ 𝔐(q,a)` expand `S(α)` by characters, (6.1) and (6.2); square, (6.3); integrate over the
arcs of modulus `q`, (6.4); bound the second and third terms by Cauchy Schwarz with (6.7)
`∫|T|² ≤ X`, giving (6.6); group by primitive characters and apply Lemma 5.5, giving (6.8):
the remainder is `≪ n φ(n)⁻¹ (W X^{1/2} + W²)` with `W` of (6.9). Constants absolute, P0015 page
354. No zero free hypothesis is used, since `W(χ,η)` is defined without the exceptional term. -/
private theorem mv_remainder_66_68 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      ‖R1 (X ^ (6 * δ)) X (n : ℤ) -
          ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, mainWeight q n * arcIntegral (X ^ (6 * δ)) X q n‖ ≤
        C * ((n : ℝ) / (n.totient : ℝ)) *
          (mvW (X ^ (6 * δ)) X * Real.sqrt X + mvW (X ^ (6 * δ)) X ^ 2) := by
  exact rem66_of_lemma55 rem66_lemma55

/-- LEAF: P0015 displays (6.10) and (6.11), page 363, class MEDIUM.
`T(η) ≪ ‖η‖⁻¹` gives `∫_{1/qQ}^{1/2} |T|² ≪ qQ`, so the arc integral is
`∫_0^1 T(η)² e(-nη) dη + O(qQ) = n + O(qQ)` for `n ≤ X`, with `qQ = qX/P`. -/
private theorem mv_arc_main_611 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ (6 * δ) →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcIntegral (X ^ (6 * δ)) X q n - (n : ℂ)‖ ≤ C * q * (X / X ^ (6 * δ)) := by
  classical
  have coefficient_cut685 (A B n : ℕ) (hn : n ≤ B) :
      (∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) =
          (((n - A - 1 - A : ℕ) : ℕ) : ℂ) := by
    classical
    have hterm (p q : ℕ) :
        (∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) =
        if p + q = n then 1 else 0 := by
      have heq (α : ℝ) :
          LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) =
          LeanLab.ExceptionalSet.Lu2010Orth.ee ((((p : ℤ) + q - n : ℤ) : ℝ) * α) := by
        rw [← LeanLab.Perelli1996.Parseval103.e_add, ← LeanLab.Perelli1996.Parseval103.e_add]
        unfold LeanLab.Perelli1996.Kernel.e LeanLab.ExceptionalSet.Lu2010Orth.ee
        congr 1
        push_cast
        ring
      simp_rw [heq]
      have h := LeanLab.ExceptionalSet.Lu2010Orth.integral_ee ((p : ℤ) + q - n) (-1 / 2)
      norm_num only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
      rw [neg_div, h]
      have hz : ((p : ℤ) + q - n = 0) ↔ p + q = n := by omega
      rw [if_congr hz rfl rfl]
    have hexpand (α : ℝ) :
        (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) =
        ∑ p ∈ Ioc A B, ∑ q ∈ Ioc A B,
          LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hint (p q : ℕ) : IntervalIntegrable (fun α : ℝ =>
        LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α))
        MeasureTheory.volume (-1 / 2) (1 / 2) := by
      apply Continuous.intervalIntegrable
      unfold LeanLab.Perelli1996.Kernel.e
      fun_prop
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (fun p _ =>
      (Continuous.intervalIntegrable (by unfold LeanLab.Perelli1996.Kernel.e; fun_prop)) (-1 / 2) (1 / 2))]
    simp_rw [intervalIntegral.integral_finsetSum (fun q _ => hint _ q), hterm]
    have hinner (p : ℕ) (hp : p ∈ Ioc A B) :
        (∑ q ∈ Ioc A B, if p + q = n then (1 : ℂ) else 0) =
          if p + A < n then 1 else 0 := by
      simp only [mem_Ioc] at hp
      by_cases h : p + A < n
      · rw [if_pos h, Finset.sum_eq_single (n - p)]
        · simp [Nat.add_sub_of_le (show p ≤ n by omega)]
        · intro q hq hne
          rw [if_neg (by omega)]
        · intro hnot
          have hmem : n - p ∈ Ioc A B := by simp only [mem_Ioc]; omega
          exact (hnot hmem).elim
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro q hq
        simp only [mem_Ioc] at hq
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hinner]
    have hsub : Ioc A (n - A - 1) ⊆ Ioc A B := by
      intro p hp
      simp only [mem_Ioc] at hp ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · have heq : (∑ p ∈ Ioc A (n - A - 1), if p + A < n then (1 : ℂ) else 0) =
          ∑ _p ∈ Ioc A (n - A - 1), (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [mem_Ioc] at hp
        rw [if_pos (by omega)]
      rw [heq]
      simp
    · intro p hp hpnot
      simp only [mem_Ioc] at hp hpnot
      rw [if_neg (by omega)]

  have kernel_form685 (A B : ℕ) (α : ℝ) :
      (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) = LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α := by
    have hset : Ioc A B = Ico (A + 1) (B + 1) := by ext n; simp only [mem_Ioc, mem_Ico]; omega
    rw [hset, Finset.sum_Ico_eq_sum_range]
    have hlen : B + 1 - (A + 1) = B - A := by omega
    rw [hlen]
    rfl

  have arc_cut_error685 (A B n : ℕ) (hn : n ≤ B) (δ : ℝ)
      (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
      ‖(∫ α in (-δ)..δ,
        (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) - (n : ℂ)‖ ≤
          2 * A + 1 + 1 / (2 * δ) := by
    let f : ℝ → ℂ := fun α =>
      (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)
    have hcont : Continuous f := by dsimp [f]; unfold LeanLab.Perelli1996.Kernel.e; fun_prop
    have hnorm (α : ℝ) : ‖f α‖ = ‖LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α‖ ^ 2 := by
      dsimp [f]
      rw [kernel_form685, norm_mul, norm_pow]
      simp [LeanLab.Perelli1996.Kernel.e, Complex.norm_exp]
    have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable (-1 / 2) (-δ)) (hcont.intervalIntegrable (-δ) δ)
    have h23 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable (-1 / 2) δ) (hcont.intervalIntegrable δ (1 / 2))
    let K : ℕ := n - A - 1 - A
    have hs : ((∫ α in (-1 / 2 : ℝ)..(-δ), f α) + ∫ α in (-δ)..δ, f α) +
        (∫ α in δ..(1 / 2 : ℝ), f α) = (K : ℂ) := by
      rw [h12, h23]
      exact coefficient_cut685 A B n hn
    have heq : (∫ α in (-δ)..δ, f α) - (n : ℂ) =
        ((K : ℂ) - n) - ((∫ α in (-1 / 2 : ℝ)..(-δ), f α) + ∫ α in δ..(1 / 2 : ℝ), f α) := by
      linear_combination hs
    have hK : K ≤ n := by dsimp [K]; omega
    have hKn : n - K ≤ 2 * A + 1 := by dsimp [K]; omega
    have hkd : ‖(K : ℂ) - n‖ ≤ (2 * A + 1 : ℝ) := by
      rw [norm_sub_rev, ← Nat.cast_sub hK, Complex.norm_natCast]
      exact_mod_cast hKn
    have hl := intervalIntegral.norm_integral_le_integral_norm
      (f := f) (μ := MeasureTheory.volume) (by linarith : (-1 / 2 : ℝ) ≤ -δ)
    have hr := intervalIntegral.norm_integral_le_integral_norm
      (f := f) (μ := MeasureTheory.volume) hhalf
    simp_rw [hnorm] at hl hr
    have htail := LeanLab.Perelli1996.Kernel.integral_norm_T_sq_two_tails (A + 1) (B - A) hδ hhalf
    change ‖(∫ α in (-δ)..δ, f α) - (n : ℂ)‖ ≤ _
    rw [heq]
    calc
      _ ≤ ‖(K : ℂ) - n‖ + ‖(∫ α in (-1 / 2 : ℝ)..(-δ), f α) +
          ∫ α in δ..(1 / 2 : ℝ), f α‖ := norm_sub_le _ _
      _ ≤ (2 * A + 1 : ℝ) + (‖∫ α in (-1 / 2 : ℝ)..(-δ), f α‖ +
          ‖∫ α in δ..(1 / 2 : ℝ), f α‖) := by
        have hnormadd := norm_add_le (∫ α in (-1 / 2 : ℝ)..(-δ), f α)
          (∫ α in δ..(1 / 2 : ℝ), f α)
        linarith
      _ ≤ (2 * A + 1 : ℝ) + ((∫ α in (-1 / 2 : ℝ)..(-δ), ‖LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α‖ ^ 2) +
          ∫ α in δ..(1 / 2 : ℝ), ‖LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α‖ ^ 2) := by linarith
      _ ≤ _ := by linarith
  refine ⟨4, by norm_num, fun δ hδ hδ' => ⟨16, fun X hX q hq _ n _ hnX => ?_⟩⟩
  have hephase (α : ℝ) (p : ℕ) : eC (α * p) = LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) := by
    unfold eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  have hefreq (α : ℝ) : eC (-(α * n)) = LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) := by
    unfold eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  unfold arcIntegral T
  simp_rw [hephase, hefreq]
  let P : ℝ := X ^ (6 * δ)
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hPp : 0 < P := by linarith
  have hPX : P ^ 2 ≤ X := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hXp.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  have h4P : 4 * P ≤ X := by by_cases h : P ≤ 4 <;> nlinarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hd : 0 < P / ((q : ℝ) * X) := by positivity
  have hhalf : P / ((q : ℝ) * X) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hnB : n ≤ ⌊X⌋₊ := Nat.le_floor hnX
  have hb := arc_cut_error685 ⌊P⌋₊ ⌊X⌋₊ n hnB (P / ((q : ℝ) * X)) hd hhalf
  have hPi : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le hPp.le
  have hPQ : P ≤ X / P := (le_div_iff₀ hPp).mpr (by nlinarith [hPX])
  have hQ : 1 ≤ X / P := hP.trans hPQ
  have hqQ : X / P ≤ (q : ℝ) * (X / P) := by nlinarith
  have he : 1 / (2 * (P / ((q : ℝ) * X))) = (q : ℝ) * (X / P) / 2 := by field_simp
  change ‖(∫ α in (-(P / ((q : ℝ) * X)))..(P / ((q : ℝ) * X)),
      (∑ p ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 *
        LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) - (n : ℂ)‖ ≤ _
  apply hb.trans
  rw [he]
  nlinarith

/-- LEAF: P0015 display (6.13), page 363, class MEDIUM.
By (5.2), `Q Σ_{q≤P} μ(q)² φ(q)⁻² |c_q(n)| q ≪ Q n φ(n)⁻¹ d(n) log P ≪ X^{1+δ} P⁻¹`, with
`Q = X/P`; the `X^δ` absorbs `d(n) log P` and needs `X` large in terms of `δ`. -/
private theorem mv_truncation_613 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      (X / X ^ (6 * δ)) * ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, ‖mainWeight q n‖ * q ≤
        C * (X ^ (1 + δ) / X ^ (6 * δ)) := by
  have weighted_identity (a : ℕ → ℝ) (L : ℕ) :
      (∑ q ∈ Icc 1 L, (q : ℝ) * a q) = ∑ r ∈ Icc 1 L, ∑ q ∈ Icc r L, a q := by
    induction L with
    | zero => simp
    | succ L ih =>
      have inner : (∑ r ∈ Icc 1 L, ∑ q ∈ Icc r (L + 1), a q) =
          (∑ r ∈ Icc 1 L, ∑ q ∈ Icc r L, a q) + (L : ℝ) * a (L + 1) := by
        calc
          _ = ∑ r ∈ Icc 1 L, ((∑ q ∈ Icc r L, a q) + a (L + 1)) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_Icc_succ_top (by have := (Finset.mem_Icc.mp hr).2; omega)]
          _ = _ := by simp [Finset.sum_add_distrib]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1), inner, ih]
      simp
      ring
  obtain ⟨K, hK, ht⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  refine ⟨2 * K, by positivity, fun δ hδ hδhi => ?_⟩
  have he : (0 : ℝ) < δ / 2 := by positivity
  obtain ⟨X₀, hweight⟩ := LeanLab.ExceptionalSet.Task685.divisor_weight_eventually (δ / 2) he
  obtain ⟨X₁, hloglim⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop he).bound (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨X₂, hpowlim⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop he).eventually_ge_atTop (2 : ℝ))
  refine ⟨max 2 (max X₀ (max X₁ X₂)), fun X hX n hn hnX => ?_⟩
  obtain ⟨hX2, hXrest⟩ := max_le_iff.mp hX
  obtain ⟨hX0, hXrest⟩ := max_le_iff.mp hXrest
  obtain ⟨hX1, hXpow⟩ := max_le_iff.mp hXrest
  have hXp : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hXone
  have hXe : 0 ≤ X ^ (δ / 2) := by positivity
  have hl : Real.log X ≤ (1 / 2 : ℝ) * X ^ (δ / 2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogX, abs_of_nonneg hXe] using hloglim X hX1
  have hp2 : 2 ≤ X ^ (δ / 2) := hpowlim X hXpow
  let P : ℝ := X ^ (6 * δ)
  have hP1 : 1 ≤ P := Real.one_le_rpow hXone (by positivity)
  have hP : 0 < P := by linarith
  have hlogP : Real.log P ≤ Real.log X := by
    dsimp [P]
    rw [Real.log_rpow hXp]
    nlinarith
  have hlogbound : 1 + Real.log P ≤ X ^ (δ / 2) := by linarith
  have hwgt := hweight X hX0 n hn hnX
  have hw0 : 0 ≤ (n : ℝ) * n.divisors.card / n.totient := by positivity
  have hpart (r : ℕ) (hr : r ∈ Icc 1 ⌊P⌋₊) :
      (∑ q ∈ Icc r ⌊P⌋₊, ‖mainWeight q n‖) ≤
        2 * K * ((n : ℝ) * n.divisors.card / n.totient) / r := by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
    have hqp (q : ℕ) (hq : q ∈ Icc r ⌊P⌋₊) : 0 < q ∧ (r : ℝ) / 2 < q := by
      have hrq : (r : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := hrp.trans_le hrq
      exact ⟨by exact_mod_cast hq0, by linarith⟩
    calc
      _ ≤ ∑ q ∈ Icc r ⌊P⌋₊, 1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [mainWeight_eq_coefficient685]
        exact LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le q n (hqp q hq).1
      _ ≤ K / ((r : ℝ) / 2) * ((n : ℝ) * n.divisors.card / n.totient) :=
        LeanLab.Perelli1996.Tail320.finite_totient_tail n (by omega) _ K (by positivity) ht _ hqp
      _ = _ := by ring
  have hh : (∑ r ∈ Icc 1 ⌊P⌋₊, 1 / (r : ℝ)) ≤ 1 + Real.log P := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_floor_le_one_add_log P hP1
  have hsum : (∑ q ∈ Icc 1 ⌊P⌋₊, ‖mainWeight q n‖ * q) ≤ 2 * K * X ^ δ := by
    calc
      _ = ∑ r ∈ Icc 1 ⌊P⌋₊, ∑ q ∈ Icc r ⌊P⌋₊, ‖mainWeight q n‖ := by
        rw [← weighted_identity]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ ≤ ∑ r ∈ Icc 1 ⌊P⌋₊, 2 * K * ((n : ℝ) * n.divisors.card / n.totient) / r :=
        Finset.sum_le_sum hpart
      _ = (2 * K * ((n : ℝ) * n.divisors.card / n.totient)) *
          (∑ r ∈ Icc 1 ⌊P⌋₊, 1 / (r : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ (2 * K * ((n : ℝ) * n.divisors.card / n.totient)) * (1 + Real.log P) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 2 * K * (((n : ℝ) * n.divisors.card / n.totient) * (1 + Real.log P)) := by ring
      _ ≤ 2 * K * (X ^ (δ / 2) * X ^ (δ / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hwgt hlogbound (by linarith [Real.log_nonneg hP1]) hXe
      _ = 2 * K * X ^ δ := by rw [← Real.rpow_add hXp]; congr 2; ring
  calc
    _ ≤ (X / P) * (2 * K * X ^ δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * K * (X ^ (1 + δ) / P) := by rw [Real.rpow_add hXp, Real.rpow_one]; ring

/-- LEAF: P0015 display (6.16), page 363, class MEDIUM.
`𝔖(n) = Σ_{q≥1} μ(q)² φ(q)⁻² c_q(-n) = ∏_{p∤n} (1 - (p-1)⁻²) ∏_{p∣n} (1 + (p-1)⁻¹)`, by (5.2);
the series converges absolutely. The `q = 0` term is zero since `μ(0) = 0`. -/
private theorem mv_singular_series_616 (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖mainWeight q n‖) ∧
      HasSum (fun q : ℕ => mainWeight q n) ((singularSeries n : ℝ) : ℂ) := by
  have hs : singularSeries n = LeanLab.Perelli1996.Sing n := by
    rfl
  simp_rw [mainWeight_eq_coefficient685]
  have hnorm := LeanLab.Perelli1996.Series320.summable_norm_coefficient n (by omega)
  refine ⟨hnorm, ?_⟩
  rw [hs, ← LeanLab.Perelli1996.Series320.tsum_coefficient n (by omega)]
  exact hnorm.of_norm.hasSum

/-- LEAF: P0015 display (6.14), page 363, class MEDIUM.
Extending the main term to all `q ≥ 1` costs
`n Σ_{q>P} φ(q)⁻¹ φ(q/(q,n))⁻¹ ≪ n P⁻¹ d(n) n φ(n)⁻¹ ≪ X^{1+δ} P⁻¹` for `n ≤ X`. -/
private theorem mv_tail_614 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      (n : ℝ) * ∑' q : ℕ, (if X ^ (6 * δ) < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
        C * (X ^ (1 + δ) / X ^ (6 * δ)) := by
  obtain ⟨K, hK, ht⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  refine ⟨K, hK, fun δ hδ _ => ?_⟩
  obtain ⟨X₀, hweight⟩ := LeanLab.ExceptionalSet.Task685.divisor_weight_eventually δ hδ
  refine ⟨max X₀ 1, fun X hX n hn hnX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hXp : 0 < X := by linarith
  have hP : 0 < X ^ (6 * δ) := Real.rpow_pos_of_pos hXp _
  have hwgt := hweight X ((le_max_left _ _).trans hX) n hn hnX
  have htail : (∑' q : ℕ, if X ^ (6 * δ) < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
      K / X ^ (6 * δ) * ((n : ℝ) * n.divisors.card / n.totient) := by
    apply Real.tsum_le_of_sum_le (fun q => by split_ifs <;> positivity)
    intro s
    rw [← Finset.sum_filter]
    have hqpos (q : ℕ) (hq : q ∈ s.filter (fun q : ℕ => X ^ (6 * δ) < (q : ℝ))) : 0 < q := by
      have hqR : (0 : ℝ) < q := hP.trans (Finset.mem_filter.mp hq).2
      exact_mod_cast hqR
    calc
      _ ≤ ∑ q ∈ s.filter (fun q : ℕ => X ^ (6 * δ) < (q : ℝ)),
          1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [mainWeight_eq_coefficient685]
        exact LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le q n (hqpos q hq)
      _ ≤ _ := LeanLab.Perelli1996.Tail320.finite_totient_tail n (by omega) (X ^ (6 * δ)) K hP ht _
        (fun q hq => ⟨hqpos q hq, (Finset.mem_filter.mp hq).2⟩)
  calc
    _ ≤ (n : ℝ) * (K / X ^ (6 * δ) * ((n : ℝ) * n.divisors.card / n.totient)) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n)
    _ ≤ X * (K / X ^ (6 * δ) * X ^ δ) :=
      mul_le_mul hnX (mul_le_mul_of_nonneg_left hwgt (by positivity))
        (by positivity) (by positivity)
    _ = K * (X ^ (1 + δ) / X ^ (6 * δ)) := by
      rw [Real.rpow_add hXp, Real.rpow_one]
      ring

/-- LEAF: P0015 page 366, the first display of section 7, from Lemma 4.2 (Gallagher's Lemma 1),
class MEDIUM. With `κ = 1/(rQ)`,
`W(χ) ≪ X^{1/2} max_{x≤2X} max_{0<h≤X} (h + X P⁻¹)⁻¹ |Σ^#_{x-h<p≤x} χ(p) log p|`.
Stated with any bound `M` for the double maximum; the constant is absolute. -/
private theorem mv_gallagher_lemma42_step : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) →
      ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → ∀ M : ℝ,
        (∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
          ‖sharpSum (X ^ (6 * δ)) X χ x h‖ ≤ M * (h + X / X ^ (6 * δ))) →
        Wnorm (X ^ (6 * δ)) X χ ≤ C * Real.sqrt X * M := by
  classical
  have sum_form685 {r : ℕ} (P X η : ℝ) (χ : DirichletCharacter ℂ r) :
    Wchi P X χ η = ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
      ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
        if χ = 1 then 1 else 0) * eC (η * n) := by
    classical
    by_cases hχ : χ = 1
    all_goals simp [Wchi, Schi, T, hχ, Finset.sum_sub_distrib, Finset.sum_filter,
      sub_mul, ite_mul]

  have window_form685 {r : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ r) (m L : ℕ) :
    LeanLab.PNTPort.Gallagher.win (fun n => if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
      ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
        if χ = 1 then 1 else 0) else 0) (⌊X⌋₊ + 1) L m =
      sharpSum P X χ (m : ℝ) L := by
    classical
    unfold LeanLab.PNTPort.Gallagher.win sharpSum
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsub : Ioc ⌊P⌋₊ ⌊X⌋₊ ⊆ range (⌊X⌋₊ + 1) := by
      intro n hn
      simp only [mem_Ioc] at hn
      simp only [mem_range]
      omega
    calc
      _ = ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
          if n ≤ m ∧ m < n + L then
            (if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
              ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
                if χ = 1 then 1 else 0) else 0) else 0 := by
        exact (Finset.sum_subset hsub (by intro n hn hn'; simp [hn'])).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [hn, ite_true]
        congr 1
        apply propext
        constructor
        · intro h
          constructor
          · exact_mod_cast (show (m : ℤ) - L < n by omega)
          · exact_mod_cast h.1
        · intro h
          have h₁ : (n : ℝ) + L > m := by linarith [h.1]
          constructor
          · exact_mod_cast h.2
          · exact_mod_cast h₁

  have wnorm_generic685 {r : ℕ} (P X M : ℝ) (χ : DirichletCharacter ℂ r)
      (hX : 16 ≤ X) (hP : 1 ≤ P) (hPX : P ^ 2 ≤ X) (hr : 1 ≤ r)
      (hsharp : ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
        ‖sharpSum P X χ x h‖ ≤ M * (h + X / P)) :
      Wnorm P X χ ≤ 10 * Real.pi * Real.sqrt X * M := by
    classical
    have hXp : 0 < X := by linarith
    have hPp : 0 < P := by linarith
    have h4P : 4 * P ≤ X := by
      by_cases h : P ≤ 4
      · nlinarith
      · nlinarith
    let L : ℕ := ⌊X / (2 * P)⌋₊
    have hratio : 2 ≤ X / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hLp : 0 < L := Nat.floor_pos.mpr (by linarith)
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hLp
    have hLle : (L : ℝ) ≤ X / (2 * P) := Nat.floor_le (by positivity)
    have hLlt : X / (2 * P) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLlow : X / P ≤ 4 * L := by
      have : X / P = 2 * (X / (2 * P)) := by field_simp
      rw [this]
      linarith
    have hLX : (L : ℝ) ≤ X := by
      apply hLle.trans
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hM : 0 ≤ M := by
      have h := hsharp 0 1 (by norm_num) (by linarith) (by norm_num) (by linarith)
      have hd : 0 < 1 + X / P := by positivity
      nlinarith [norm_nonneg (sharpSum P X χ 0 1)]
    let a : ℕ → ℂ := fun n => if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
      ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
        if χ = 1 then 1 else 0) else 0
    let N : ℕ := ⌊X⌋₊ + 1
    have hsum (η : ℝ) : Wchi P X χ η =
        ∑ n ∈ range N, a n * LeanLab.PNTPort.LargeSieve.e (n * η) := by
      rw [sum_form685]
      have he (n : ℕ) : eC (η * n) = LeanLab.PNTPort.LargeSieve.e (n * η) := by
        unfold eC LeanLab.PNTPort.LargeSieve.e
        congr 1
        push_cast
        ring
      simp_rw [he]
      have hsub : Ioc ⌊P⌋₊ ⌊X⌋₊ ⊆ range N := by
        intro n hn
        simp only [mem_Ioc] at hn
        simp only [mem_range, N]
        omega
      calc
        _ = ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, a n * LeanLab.PNTPort.LargeSieve.e (n * η) := by
          apply Finset.sum_congr rfl
          intro n hn
          simp only [a, if_pos hn]
        _ = _ := Finset.sum_subset hsub (by intro n hn hn'; simp only [a, if_neg hn', zero_mul])
    have hcount : ((N + L : ℕ) : ℝ) ≤ 3 * X := by
      have hf := Nat.floor_le hXp.le
      dsimp [N]
      push_cast
      linarith
    have hwin (m : ℕ) (hm : m ∈ range (N + L)) : ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ≤ 5 * L * M := by
      have hmN : m ≤ ⌊X⌋₊ + L := by simp only [mem_range, N] at hm; omega
      have hmx : (m : ℝ) ≤ 2 * X := by
        have hmR : (m : ℝ) ≤ (⌊X⌋₊ : ℝ) + L := by exact_mod_cast hmN
        have hf := Nat.floor_le hXp.le
        linarith
      have hw : LeanLab.PNTPort.Gallagher.win a N L m = sharpSum P X χ m L := window_form685 P X χ m L
      rw [hw]
      calc
        _ ≤ M * ((L : ℝ) + X / P) := hsharp m L (Nat.cast_nonneg _) hmx (by exact_mod_cast hLp) hLX
        _ ≤ 5 * L * M := by nlinarith
    have hsumBound : ∑ m ∈ range (N + L), ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2 ≤
        (N + L : ℕ) * (5 * (L : ℝ) * M) ^ 2 := by
      calc
        _ ≤ ∑ _m ∈ range (N + L), (5 * (L : ℝ) * M) ^ 2 :=
          Finset.sum_le_sum (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hwin m hm) 2)
        _ = _ := by simp
    have hb : P / X ≤ 1 / (2 * L) := by
      rw [div_le_div_iff₀ hXp (by positivity)]
      have hh := (le_div_iff₀ (show 0 < 2 * P by positivity)).mp hLle
      nlinarith
    have ha : 0 ≤ P / ((r : ℝ) * X) := by positivity
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hab : P / ((r : ℝ) * X) ≤ 1 / (2 * L) := by
      apply le_trans _ hb
      apply div_le_div_of_nonneg_left hPp.le hXp
      nlinarith
    have hc : Continuous (fun η : ℝ => ‖Wchi P X χ η‖ ^ 2) := by
      simp_rw [hsum]
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    have hg := LeanLab.PNTPort.Gallagher.gallagher a N L hLp
    simp_rw [← hsum] at hg
    have hi : (∫ η in (-(P / ((r : ℝ) * X)))..(P / ((r : ℝ) * X)), ‖Wchi P X χ η‖ ^ 2) ≤
        (Real.pi / (2 * L)) ^ 2 * ((N + L : ℕ) : ℝ) * (5 * (L : ℝ) * M) ^ 2 := by
      calc
        _ ≤ ∫ η in (-(1 / (2 * L) : ℝ))..(1 / (2 * L)), ‖Wchi P X χ η‖ ^ 2 :=
          intervalIntegral.integral_mono_interval (neg_le_neg hab) (by linarith) hab
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hc.intervalIntegrable _ _)
        _ ≤ _ := hg.trans (by nlinarith [mul_le_mul_of_nonneg_left hsumBound (sq_nonneg (Real.pi / (2 * L)))])
    have hbound : (∫ η in (-(P / ((r : ℝ) * X)))..(P / ((r : ℝ) * X)), ‖Wchi P X χ η‖ ^ 2) ≤
        (10 * Real.pi * Real.sqrt X * M) ^ 2 := by
      calc
        _ ≤ _ := hi
        _ = (25 / 4 : ℝ) * Real.pi ^ 2 * ((N + L : ℕ) : ℝ) * M ^ 2 := by
          field_simp
          ring
        _ ≤ (25 / 4 : ℝ) * Real.pi ^ 2 * (3 * X) * M ^ 2 := by gcongr
        _ ≤ _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hXp.le]
          have hz : 0 ≤ Real.pi ^ 2 * X * M ^ 2 := by positivity
          nlinarith
    unfold Wnorm
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hbound⟩
  refine ⟨10 * Real.pi, by positivity, fun δ hδ hδ' => ⟨16, fun X hX r hr _ χ _ M hM => ?_⟩⟩
  have hX1 : 1 ≤ X := by linarith
  have hXp : 0 < X := by linarith
  have hP : 1 ≤ X ^ (6 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hPX : (X ^ (6 * δ)) ^ 2 ≤ X := by
    rw [← Real.rpow_mul_natCast hXp.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  exact wnorm_generic685 _ _ _ χ hX hP hPX hr hM

private abbrev mv_gallagher_lemma43_input838 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c₃ B δ₁ : ℝ, 0 < c₃ ∧ 0 < B ∧ 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      NoExceptionalReal a (X ^ (6 * δ)) →
      ∃ M : (r : ℕ) → DirichletCharacter ℂ r → ℝ,
        (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
          ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
            ‖sharpSum (X ^ (6 * δ)) X χ x h‖ ≤ M r χ * (h + X / X ^ (6 * δ))) ∧
        ∑ r ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊,
            ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 ≤
          B * Real.exp (-(c₃ * Real.log X / Real.log (X ^ (6 * δ))))


private lemma mainWeight_zero (n : ℕ) : mainWeight 0 n = 0 := by
  simp [mainWeight]

/-- The tail of an absolutely summable series beyond a finite set. PROVED. -/
private lemma norm_sum_sub_tsum_le {f : ℕ → ℂ} {S : ℂ} (hs : Summable (fun q => ‖f q‖))
    (hS : HasSum f S) (s : Finset ℕ) :
    ‖(∑ q ∈ s, f q) - S‖ ≤ ∑' q : ℕ, (if q ∈ s then 0 else ‖f q‖) := by
  have hf : Summable f := hs.of_norm
  have h1 : (∑ q ∈ s, f q) - S = -∑' q : ℕ, (if q ∈ s then 0 else f q) := by
    have hsplit : ∑' q : ℕ, f q = ∑ q ∈ s, f q + ∑' q : ℕ, (if q ∈ s then 0 else f q) := by
      rw [← hf.sum_add_tsum_compl (s := s), tsum_subtype (↑s : Set ℕ)ᶜ f]
      congr 1
      refine tsum_congr (fun q => ?_)
      by_cases hq : q ∈ s <;> simp [hq, Set.indicator]
    rw [hS.tsum_eq] at hsplit
    rw [hsplit]; ring
  rw [h1, norm_neg]
  have hsum : Summable (fun q : ℕ => (if q ∈ s then 0 else ‖f q‖)) :=
    hs.of_nonneg_of_le (fun q => by split_ifs <;> simp) (fun q => by split_ifs <;> simp)
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr (fun q => ?_)))
  · refine hsum.congr (fun q => ?_)
    by_cases hq : q ∈ s <;> simp [hq]
  · by_cases hq : q ∈ s <;> simp [hq]

/-- P0015 display (6.17): `R₁(n) = 𝔖(n) n + O(X^{1+δ} P⁻¹) + O(n φ(n)⁻¹ (W X^{1/2} + W²))` for
`1 ≤ n ≤ X`. PROVED from the five leaves of section 6. -/
private theorem mv_617 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      ‖R1 (X ^ (6 * δ)) X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)‖ ≤
        C * (X ^ (1 + δ) / X ^ (6 * δ)) + C * ((n : ℝ) / (n.totient : ℝ)) *
          (mvW (X ^ (6 * δ)) X * Real.sqrt X + mvW (X ^ (6 * δ)) X ^ 2) := by
  obtain ⟨C1, hC1, h1⟩ := mv_remainder_66_68
  obtain ⟨C2, hC2, h2⟩ := mv_arc_main_611
  obtain ⟨C3, hC3, h3⟩ := mv_truncation_613
  obtain ⟨C4, hC4, h4⟩ := mv_tail_614
  refine ⟨C1 + C2 * C3 + C4, by positivity, ?_⟩
  intro δ hδ hδ1
  obtain ⟨X1, hX1⟩ := h1 δ hδ hδ1
  obtain ⟨X2, hX2⟩ := h2 δ hδ hδ1
  obtain ⟨X3, hX3⟩ := h3 δ hδ hδ1
  obtain ⟨X4, hX4⟩ := h4 δ hδ hδ1
  refine ⟨max (max X1 X2) (max X3 (max X4 1)), ?_⟩
  intro X hX n hn hnX
  have hXa : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXb : X2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXc : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXd : X4 ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hX
  have hX1' : (1 : ℝ) ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hX
  set P := X ^ (6 * δ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  set s := Icc 1 ⌊P⌋₊ with hs
  set W := mvW P X
  set ρ := (n : ℝ) / (n.totient : ℝ)
  have hφ : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hρ1 : 1 ≤ ρ := by
    rw [le_div_iff₀ hφ, one_mul]; exact_mod_cast Nat.totient_le n
  have hW0 : 0 ≤ W := by
    refine sum_nonneg (fun r _ => finsum_nonneg (fun χ => Real.sqrt_nonneg _))
  set E := X ^ (1 + δ) / P
  have hE0 : 0 ≤ E := div_nonneg (Real.rpow_nonneg (by linarith) _) hP0
  -- the three pieces
  have hA := hX1 X hXa n hn hnX
  have hB : ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ ≤ C2 * C3 * E := by
    calc ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖
        ≤ ∑ q ∈ s, ‖mainWeight q n‖ * (C2 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
          have hqP : (q : ℝ) ≤ P := by
            have := (mem_Icc.mp hq).2
            exact le_trans (by exact_mod_cast this) (Nat.floor_le hP0)
          exact mul_le_mul_of_nonneg_left (hX2 X hXb q hq1 hqP n hn hnX) (norm_nonneg _)
      _ = C2 * ((X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q) := by
          rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
      _ ≤ C2 * (C3 * E) := mul_le_mul_of_nonneg_left (hX3 X hXc n hn hnX) hC2.le
      _ = C2 * C3 * E := by ring
  have hC : ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ ≤ C4 * E := by
    obtain ⟨hsum, hhas⟩ := mv_singular_series_616 n hn
    have ht := norm_sum_sub_tsum_le hsum hhas s
    have hcongr : ∑' q : ℕ, (if q ∈ s then 0 else ‖mainWeight q n‖) =
        ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
      refine tsum_congr (fun q => ?_)
      by_cases hq0 : q = 0
      · subst hq0; simp [mainWeight_zero]
      · have hiff : q ∈ s ↔ ¬ P < (q : ℝ) := by
          rw [hs, mem_Icc, not_lt]
          constructor
          · rintro ⟨_, h⟩; exact le_trans (by exact_mod_cast h) (Nat.floor_le hP0)
          · intro h; exact ⟨by omega, Nat.le_floor h⟩
        by_cases hq : q ∈ s
        · simp [hq, hiff.mp hq]
        · have : P < (q : ℝ) := by by_contra h; exact hq (hiff.mpr h)
          simp [hq, this]
    rw [hcongr] at ht
    rw [norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ‖(∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ)‖
        ≤ (n : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ C4 * E := hX4 X hXd n hn hnX
  -- assemble
  have hsplit : R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) =
      (R1 P X (n : ℤ) - ∑ q ∈ s, mainWeight q n * arcIntegral P X q n) +
        ∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ)) +
        (n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ)) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    push_cast
    have : ∑ q ∈ s, mainWeight q n * (n : ℂ) = ∑ q ∈ s, (n : ℂ) * mainWeight q n :=
      sum_congr rfl (fun q _ => mul_comm _ _)
    rw [this]; ring
  rw [hsplit]
  have hrem : 0 ≤ ρ * (W * Real.sqrt X + W ^ 2) := by positivity
  calc _ ≤ ‖R1 P X (n : ℤ) - ∑ q ∈ s, mainWeight q n * arcIntegral P X q n‖ +
          ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ +
          ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ :=
        norm_add₃_le
    _ ≤ C1 * ρ * (W * Real.sqrt X + W ^ 2) + C2 * C3 * E + C4 * E := by
        gcongr
    _ ≤ (C1 + C2 * C3 + C4) * E + (C1 + C2 * C3 + C4) * ρ * (W * Real.sqrt X + W ^ 2) := by
        have h23 : 0 ≤ C2 * C3 := by positivity
        nlinarith [mul_nonneg h23 hrem, mul_nonneg hC4.le hrem, mul_nonneg hC1.le hE0]

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

end

-- Source LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit
section
namespace LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (Wchi Wnorm mvW)

/-- P0015 page 361: `T̃(η) = - Σ_{P<n≤X} n^{β̃-1} e(nη)`, defined when there is an exceptional
zero `β̃`. -/
private noncomputable def Ttilde (β P X η : ℝ) : ℂ :=
  -∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) * eC (η * n)

/-- P0015 page 361 and display (6.5) for the exceptional character: `S(χ̃χ₀,η) = T̃(η) +
W(χ̃χ₀,η)`, and `W(χ̃) = (∫_{-1/r̃Q}^{1/r̃Q} |W(χ̃,η)|² dη)^{1/2}`. Since `χ̃ ≠ χ₀`, the lab's
`Wchi` of `χ̃` is `S(χ̃,η)`, and the exceptional `W(χ̃,η)` is `S(χ̃,η) - T̃(η)`. -/
private noncomputable def WnormTilde {r : ℕ} (β P X : ℝ) (χ : DirichletCharacter ℂ r) : ℝ :=
  Real.sqrt (∫ η in (-(P / (r * X)))..(P / (r * X)), ‖Wchi P X χ η - Ttilde β P X η‖ ^ 2)

/-- P0015 page 366, first display of section 7, when the exceptional term occurs:
`W = Σ_{q≤P} Σ*_χ W(χ)`, where for the one primitive exceptional character `χ̃` of modulus
`r̃ ≤ P` the summand is the exceptional `W(χ̃)` of page 361. Written as `mvW`, whose `χ̃` summand
is the unmodified `Wnorm`, with that one summand replaced. -/
private noncomputable def mvWtilde {r : ℕ} (β P X : ℝ) (χ : DirichletCharacter ℂ r) : ℝ :=
  mvW P X - Wnorm P X χ + WnormTilde β P X χ

/-- The arithmetic step of P0082 Lemma 3: with `|W| ≤ B X^{1/2} E`, `E = (1-β̃) e log P`,
`0 ≤ (1-β̃) log P ≤ a` and `0 ≤ e ≤ 1`, one has `X^{1/2} W + W² ≤ (B + B² a) X E`. PROVED. -/
private theorem w_terms_le (W B X u e a : ℝ) (hB : 0 ≤ B) (hX : 0 ≤ X) (hu : 0 ≤ u) (hua : u ≤ a)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hW : |W| ≤ B * Real.sqrt X * (u * e)) :
    W * Real.sqrt X + W ^ 2 ≤ (B + B ^ 2 * a) * X * (u * e) := by
  have hs : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hss : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX
  have hue : 0 ≤ u * e := mul_nonneg hu he
  have h1 : W * Real.sqrt X ≤ B * X * (u * e) := by
    calc W * Real.sqrt X ≤ |W| * Real.sqrt X :=
          mul_le_mul_of_nonneg_right (le_abs_self W) hs
      _ ≤ B * Real.sqrt X * (u * e) * Real.sqrt X := mul_le_mul_of_nonneg_right hW hs
      _ = B * (u * e) * (Real.sqrt X * Real.sqrt X) := by ring
      _ = B * X * (u * e) := by rw [hss]; ring
  have hE2 : (u * e) ^ 2 ≤ a * (u * e) := by
    have : u * e ≤ a := by nlinarith
    nlinarith
  have h2 : W ^ 2 ≤ B ^ 2 * a * X * (u * e) := by
    have hW0 : 0 ≤ B * Real.sqrt X * (u * e) := by positivity
    calc W ^ 2 = |W| ^ 2 := (sq_abs W).symm
      _ ≤ (B * Real.sqrt X * (u * e)) ^ 2 := pow_le_pow_left₀ (abs_nonneg W) hW 2
      _ = B ^ 2 * (Real.sqrt X * Real.sqrt X) * (u * e) ^ 2 := by ring
      _ ≤ B ^ 2 * (Real.sqrt X * Real.sqrt X) * (a * (u * e)) := by
          apply mul_le_mul_of_nonneg_left hE2; positivity
      _ = B ^ 2 * a * X * (u * e) := by rw [hss]; ring
  nlinarith

end LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_abel_bound728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroAbel728
open Finset

/-- LEAF. P0015 page 364 display 6.10 tilde. Class MEDIUM.
Discrete partial summation preserves a uniform partial sum bound under
nonnegative decreasing weights, with the first weight as factor. -/
private theorem norm_weighted_sum728 (f : ℕ → ℝ) (g : ℕ → ℂ) (n : ℕ) (B : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hmono : Antitone f) (hB : 0 ≤ B)
    (hg : ∀ k, k ≤ n → ‖∑ i ∈ range k, g i‖ ≤ B) :
    ‖∑ i ∈ range n, f i • g i‖ ≤ f 0 * B := by
  cases n with
  | zero => simpa using mul_nonneg (hf 0) hB
  | succ n =>
    rw [Finset.sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    calc
      _ ≤ ‖f n • ∑ i ∈ range (n + 1), g i‖ +
          ‖∑ i ∈ range n, (f (i + 1) - f i) • ∑ j ∈ range (i + 1), g j‖ :=
        norm_sub_le _ _
      _ ≤ f n * B + ∑ i ∈ range n, (f i - f (i + 1)) * B := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf n)]
          exact mul_le_mul_of_nonneg_left (hg _ le_rfl) (hf n)
        · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hmono (by omega)))]
          have hi' : i + 1 ≤ n + 1 := by have := mem_range.mp hi; omega
          simpa only [neg_sub] using
            mul_le_mul_of_nonneg_left (hg _ hi') (sub_nonneg.mpr (hmono (by omega)))
      _ = f 0 * B := by
        rw [← Finset.sum_mul, Finset.sum_range_sub']
        ring

/-- LEAF. P0015 page 364 display 6.10 tilde. Class MEDIUM.
Partial summation gives the reciprocal distance bound for the exceptional
polynomial because its positive coefficients decrease and are at most one. -/
private theorem tilde_pointwise728 (β P X η : ℝ) (hβ : β ≤ 1)
    (hη0 : 0 < |η|) (hη1 : |η| ≤ 1 / 2) :
    ‖Lemma3MVSplit.Ttilde β P X η‖ ≤ 1 / (2 * |η|) := by
  classical
  let A := ⌊P⌋₊
  let B := ⌊X⌋₊
  by_cases hAB : A ≤ B
  swap
  · have he : Ioc A B = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    change ‖-(∑ j ∈ Ioc A B, (((j : ℝ) ^ (β - 1) : ℝ) : ℂ) *
      U1539.eC (η * j))‖ ≤ _
    rw [he, sum_empty, neg_zero, norm_zero]
    positivity
  have hsum (v : ℕ → ℂ) (k : ℕ) :
      (∑ i ∈ range k, v (A + 1 + i)) = ∑ j ∈ Ioc A (A + k), v j := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  let f : ℕ → ℝ := fun i => (A + 1 + i : ℝ) ^ (β - 1)
  let g : ℕ → ℂ := fun i => LeanLab.ExceptionalSet.U1539.eC (η * (A + 1 + i))
  have hf : ∀ i, 0 ≤ f i := fun i => Real.rpow_nonneg (by positivity) _
  have hmono : Antitone f := by
    intro i j hij
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_left hij (A + 1))
    linarith
  have hf0 : f 0 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) A; linarith) (by linarith)
  have hg : ∀ k, k ≤ B - A → ‖∑ i ∈ range k, g i‖ ≤ 1 / (2 * |η|) := by
    intro k hk
    have he : (∑ i ∈ range k, g i) =
        ∑ j ∈ Ioc A (A + k), LeanLab.ExceptionalSet.U1539.eC (η * j) := by
      simpa only [g, Nat.cast_add, Nat.cast_one] using
        hsum (fun j => LeanLab.ExceptionalSet.U1539.eC (η * j)) k
    rw [he]
    exact Lemma2MV.arc611_T_bound A (A + k) (by omega) η hη0 hη1
  have hb := norm_weighted_sum728 f g (B - A) (1 / (2 * |η|)) hf hmono (by positivity) hg
  have he : (∑ i ∈ range (B - A), f i • g i) =
      ∑ j ∈ Ioc A B, (((j : ℝ) ^ (β - 1) : ℝ) : ℂ) *
        LeanLab.ExceptionalSet.U1539.eC (η * j) := by
    have hh := hsum (fun j => (((j : ℝ) ^ (β - 1) : ℝ) : ℂ) *
      LeanLab.ExceptionalSet.U1539.eC (η * j)) (B - A)
    simpa [f, g, Nat.add_sub_of_le hAB, Complex.real_smul] using hh
  rw [he] at hb
  rw [Lemma3MVSplit.Ttilde, norm_neg]
  exact hb.trans (by simpa using mul_le_mul_of_nonneg_right hf0 (by positivity : 0 ≤ 1 / (2 * |η|)))

end LeanLab.ExceptionalSet.UpJ200.NearZeroAbel728

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_tail_integral728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroTail728
open Real Finset

/-- LEAF. P0015 page 364 display 6.10 tilde. Class MEDIUM.
For a continuous function of period one with norm at most one quarter times
the reciprocal square away from zero, removing both tails costs at most
one half times the reciprocal arc half width. -/
private theorem arc_difference728 (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f 1)
    (hb : ∀ η : ℝ, 0 < |η| → |η| ≤ 1 / 2 → ‖f η‖ ≤ 1 / 4 * η ^ (-2 : ℤ))
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ‖(∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η‖ ≤ 1 / 2 * r⁻¹ := by
  have hii : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have ht (a b : ℝ) (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Set.uIcc a b)
      (hη : ∀ η ∈ Set.Ioc a b, 0 < |η| ∧ |η| ≤ 1 / 2) :
      ‖∫ η in a..b, f η‖ ≤ 1 / 4 * (a⁻¹ - b⁻¹) := by
    have hg : IntervalIntegrable (fun η : ℝ => 1 / 4 * η ^ (-2 : ℤ)) MeasureTheory.volume a b :=
      (intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun η hm => hb η (hη η hm).1 (hη η hm).2) hg).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
    norm_num
    ring
  have hsplit : (∫ η in (-(1 / 2) : ℝ)..(1 / 2), f η) =
      (∫ η in (-(1 / 2) : ℝ)..(-r), f η) + (∫ η in (-r)..r, f η) + ∫ η in r..(1 / 2), f η := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have hfull : (∫ η in (-(1 / 2) : ℝ)..(1 / 2), f η) = ∫ η in (0 : ℝ)..1, f η := by
    convert hp.intervalIntegral_add_eq (-(1 / 2)) 0 using 1 <;> norm_num
  have hL := ht (-(1 / 2)) (-r) (by linarith)
    (by rw [Set.uIcc_of_le (by linarith)]; intro h; simp only [Set.mem_Icc] at h; linarith)
    (by intro η hm; obtain ⟨h1, h2⟩ := hm; rw [abs_of_neg (by linarith)]; constructor <;> linarith)
  have hR := ht r (1 / 2) hr1
    (by rw [Set.uIcc_of_le hr1]; intro h; simp only [Set.mem_Icc] at h; linarith)
    (by intro η hm; obtain ⟨h1, h2⟩ := hm; rw [abs_of_pos (by linarith)]; constructor <;> linarith)
  have he : (∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η =
      -(∫ η in (-(1 / 2) : ℝ)..(-r), f η) - ∫ η in r..(1 / 2), f η := by
    rw [← hfull, hsplit]
    ring
  rw [he]
  calc _ ≤ ‖∫ η in (-(1 / 2) : ℝ)..(-r), f η‖ + ‖∫ η in r..(1 / 2), f η‖ := by
        simpa only [norm_neg] using norm_sub_le (-(∫ η in (-(1 / 2) : ℝ)..(-r), f η)) _
    _ ≤ 1 / 4 * ((-(1 / 2))⁻¹ - (-r)⁻¹) + 1 / 4 * (r⁻¹ - (1 / 2)⁻¹) := add_le_add hL hR
    _ ≤ _ := by rw [inv_neg, inv_neg]; norm_num; linarith

end LeanLab.ExceptionalSet.UpJ200.NearZeroTail728

end

-- Source LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Remainder66Split
section
namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC Sp majorArcs)

/-- P0015 display (2.1), page 355: `c_χ(m) = Σ_{h=1}^{q} χ(h) e(hm/q)`, here with `h` running
over `0 ≤ h < q`, the same residues; the Gauss sum is `τ(χ) = c_χ(1)`. -/
private noncomputable def rem66_cchi {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) : ℂ :=
  ∑ h ∈ range q, χ (h : ZMod q) * eC ((h : ℝ) * m / q)

/-- The left side of P0015 display (6.4), page 362: `Σ'_a ∫_{𝔐(q,a)} S(α)² e(-nα) dα`, written
with `α = a/q + η`, `|η| ≤ 1/(qQ) = P/(qX)`, and `a` over the reduced residues `0 ≤ a < q`. -/
private noncomputable def rem66_arcSum (P X : ℝ) (q n : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ η in (-(P / (q * X)))..(P / (q * X)),
      Sp P X ((a : ℝ) / q + η) ^ 2 * eC (-(((a : ℝ) / q + η) * n))

/-- P0015 Lemma 5.2, page 358, for the principal character, PROVED.
`τ(χ̄₀) = c_q(1) = μ(q)`, the case `r = 1` of Lemma 5.2, equally (5.2) with `m = 1`; by
`Σ_{d ∣ (h,q)} μ(d) = [(h,q) = 1]` and `Σ_{k<m} e(k/m) = [m = 1]`. -/
private theorem rem66_tau_principal_character_sum838 (q : ℕ) (hq : 1 ≤ q) :
    rem66_cchi (1 : DirichletCharacter ℂ q)⁻¹ 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  exact LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.rem66_tau_principal q hq


/-- P0015 displays (6.1) and (6.2), page 361, PROVED from the expansion of `e(pa/q)` and
Lemma 5.2. Since every prime `p > P ≥ q` is prime to `q`,
`S(a/q + η) = φ(q)⁻¹ Σ_χ χ(a) τ(χ̄) S(χ,η)`, (6.1); then `S(χ₀,η) = T(η) + W(χ₀,η)` and
`τ(χ̄₀) = μ(q)` give (6.2). No exceptional term is split off, as `W(χ,η)` here keeps it. -/
private theorem rem66_expand_62_character_sum838 (P X : ℝ) (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (a : ℕ)
    (ha : Nat.Coprime a q) (η : ℝ) :
    Sp P X ((a : ℝ) / q + η) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * T P X η +
        1 / (q.totient : ℂ) *
          ∑ᶠ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * rem66_cchi χ⁻¹ 1 * Wchi P X χ η := by
  exact LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.rem66_expand_62 P X q hq hqP a ha η


/-- `Σ'_a χ(a) e(am/q) = c_χ(m)`, the sum over `a` in P0015 display (6.4), page 362, since
`χ(a) = 0` off the reduced residues. -/
private lemma rem66_coprime_sum_character_sum838 {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        χ (a : ZMod q) * eC ((a : ℝ) * m / q) = rem66_cchi χ m := by
  exact LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.rem66_coprime_sum χ m


end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

end

-- Source LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Split
section
namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
open Real Finset

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

end

-- Source LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Termwise
section
namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (eC)

/-- P0015 Lemma 5.4 proof, Case 1, page 359, PROVED through Mathlib's
`factorsThrough_of_gaussSum_ne_zero`, the argument of the paper. With `q₁ = q/(q,|m|)` and `χ`
mod `q` induced by the primitive `χ*` mod `r`, here `r = χ.conductor`: if `r ∤ q₁` then
`S(b) = 0` for every `(b, q₁) = 1` in (5.3), so `c_χ(m) = 0`. -/
private theorem mv_lemma54_case1_character_sum838 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → ∀ m : ℤ,
    ¬ χ.conductor ∣ q / Nat.gcd q m.natAbs → rem66_cchi χ m = 0 := by
  exact LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.mv_lemma54_case1


end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

end

-- Source LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral
section
namespace LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (singularSeries)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (T mainWeight arcIntegral ramanujan mv_arc_main_611 mv_singular_series_616 norm_sum_sub_tsum_le mainWeight_zero)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (Ttilde mvWtilde)

/-- P0015 page 361 and display (6.2̃): the Gauss sum `τ(χ̃χ₀) = Σ_{a mod q} χ̃χ₀(a) e(a/q)` of the
character mod `q` induced by `χ̃` mod `r̃`, defined when `r̃ ∣ q`; zero otherwise, so that the
exceptional terms of (6.2̃) and (6.4̃) are absent when `r̃ ∤ q`. -/
private noncomputable def tauInd {r : ℕ} (χ : DirichletCharacter ℂ r) (q : ℕ) : ℂ :=
  if h : r ∣ q ∧ q ≠ 0 then
    haveI : NeZero q := ⟨h.2⟩
    gaussSum (DirichletCharacter.changeLevel h.1 χ) ZMod.stdAddChar
  else 0

/-- P0015 display (6.4̃), second term: `c_{χ̃χ₀}(-n) = Σ_{a mod q} χ̃χ₀(a) e(-an/q)`, defined when
`r̃ ∣ q`. -/
private noncomputable def ramanujanInd {r : ℕ} (χ : DirichletCharacter ℂ r) (q n : ℕ) : ℂ :=
  if h : r ∣ q then
    ∑ a ∈ range q, DirichletCharacter.changeLevel h χ (a : ZMod q) * eC (-((a : ℝ) * n / q))
  else 0

/-- P0015 display (6.4̃), first term coefficient: `τ(χ̃χ₀)² φ(q)⁻² c_q(-n)`. -/
private noncomputable def excWeight {r : ℕ} (χ : DirichletCharacter ℂ r) (q n : ℕ) : ℂ :=
  tauInd χ q ^ 2 / (q.totient : ℂ) ^ 2 * ramanujan q (-(n : ℤ))

/-- P0015 display (6.4̃), second term coefficient without the factor 2:
`μ(q) c_{χ̃χ₀}(-n) τ(χ̃χ₀) φ(q)⁻²`. -/
private noncomputable def crossWeight {r : ℕ} (χ : DirichletCharacter ℂ r) (q n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) * ramanujanInd χ q n * tauInd χ q /
    (q.totient : ℂ) ^ 2

/-- P0015 display (6.4̃), first integral: `∫_{-1/qQ}^{1/qQ} T̃(η)² e(-nη) dη`, `1/qQ = P/(qX)`. -/
private noncomputable def arcTt (β P X : ℝ) (q n : ℕ) : ℂ :=
  ∫ η in (-(P / (q * X)))..(P / (q * X)), Ttilde β P X η ^ 2 * eC (-(η * n))

/-- P0015 display (6.4̃), second integral: `∫_{-1/qQ}^{1/qQ} T(η) T̃(η) e(-nη) dη`. -/
private noncomputable def arcTTt (β P X : ℝ) (q n : ℕ) : ℂ :=
  ∫ η in (-(P / (q * X)))..(P / (q * X)), T P X η * Ttilde β P X η * eC (-(η * n))

/-- P0015 page 364: `Ĩ(n) = ∫_0^1 T̃(η)² e(-nη) dη`. -/
private noncomputable def ItildeInt (β P X : ℝ) (n : ℕ) : ℂ :=
  ∫ η in (0 : ℝ)..1, Ttilde β P X η ^ 2 * eC (-(η * n))

/-- P0015 page 364: `J̃(n) = ∫_0^1 T(η) T̃(η) e(-nη) dη`. -/
private noncomputable def Jtilde (β P X : ℝ) (n : ℕ) : ℂ :=
  ∫ η in (0 : ℝ)..1, T P X η * Ttilde β P X η * eC (-(η * n))

private lemma tauInd_of_not_dvd {r : ℕ} (χ : DirichletCharacter ℂ r) {q : ℕ} (h : ¬ r ∣ q) :
    tauInd χ q = 0 := dif_neg (fun h' => h h'.1)

private lemma tauInd_zero {r : ℕ} (χ : DirichletCharacter ℂ r) : tauInd χ 0 = 0 :=
  dif_neg (fun h' => h'.2 rfl)

private lemma excWeight_of_tau {r : ℕ} (χ : DirichletCharacter ℂ r) {q : ℕ} (n : ℕ)
    (h : tauInd χ q = 0) : excWeight χ q n = 0 := by
  simp [excWeight, h]

private lemma crossWeight_of_tau {r : ℕ} (χ : DirichletCharacter ℂ r) {q : ℕ} (n : ℕ)
    (h : tauInd χ q = 0) : crossWeight χ q n = 0 := by
  simp [crossWeight, h]

private lemma singSeries_natCast (n : ℕ) : singSeries (n : ℤ) = singularSeries n := by
  unfold singSeries singularSeries
  congr 1
  funext p
  simp only [Int.natCast_dvd_natCast]

/-- P0015 page 364: `e` is additive. PROVED. -/
private theorem eC_add (a b : ℝ) : eC a * eC b = eC (a + b) := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Continuity of `η ↦ e(ηc)`. PROVED. -/
private theorem cont_eC (c : ℝ) : Continuous fun η : ℝ => eC (η * c) := by
  unfold eC; fun_prop

/-- Orthogonality of `e(kη)` on `[0,1]`. PROVED. -/
private theorem int01_eC (k : ℤ) :
    ∫ η in (0 : ℝ)..1, eC (η * k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [Complex.I_ne_zero, hpi, this]
    have hfun : (fun η : ℝ => eC (η * k)) =
        fun η : ℝ => Complex.exp ((2 * π * Complex.I * k) * η) := by
      funext η; unfold eC; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * k * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

/-- P0015 page 364, as in (6.7): orthogonality for a product of two weighted sums. PROVED. -/
private theorem int01_prod (S S' : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ) :
    ∫ η in (0 : ℝ)..1, (∑ k ∈ S, a k * eC (η * k)) * (∑ l ∈ S', b l * eC (η * l)) *
        eC (-(η * n)) =
      ∑ k ∈ S, ∑ l ∈ S', a k * b l * (if k + l = n then 1 else 0) := by
  have hexp : ∀ η : ℝ, (∑ k ∈ S, a k * eC (η * k)) * (∑ l ∈ S', b l * eC (η * l)) *
      eC (-(η * n)) = ∑ k ∈ S, ∑ l ∈ S', a k * b l * eC (η * (((k : ℤ) + l - n : ℤ) : ℝ)) := by
    intro η
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : eC (η * k) * eC (η * l) * eC (-(η * n)) = eC (η * (((k : ℤ) + l - n : ℤ) : ℝ)) := by
      rw [eC_add, eC_add]; congr 1; push_cast; ring
    rw [← this]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro i _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (cont_eC _)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro j _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (cont_eC _)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_const_mul, int01_eC]
  congr 2; apply propext; omega

/-- With coefficients of size at most one, the integral is at most `#S`. PROVED. -/
private theorem norm_int01_prod_le (S S' : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ)
    (ha : ∀ k ∈ S, ‖a k‖ ≤ 1) (hb : ∀ l ∈ S', ‖b l‖ ≤ 1) :
    ‖∫ η in (0 : ℝ)..1, (∑ k ∈ S, a k * eC (η * k)) * (∑ l ∈ S', b l * eC (η * l)) *
        eC (-(η * n))‖ ≤ S.card := by
  rw [int01_prod]
  refine (norm_sum_le _ _).trans ?_
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun k hk => ?_
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ l ∈ S', ‖a k * b l * (if k + l = n then (1 : ℂ) else 0)‖ ≤
      if l = n - k ∧ k ≤ n then 1 else 0 := by
    intro l hl
    by_cases h : k + l = n
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩, mul_one, norm_mul]
      calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 :=
            mul_le_mul (ha k hk) (hb l hl) (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    · rw [if_neg h, mul_zero, norm_zero]; split_ifs <;> norm_num
  refine (sum_le_sum h1).trans ?_
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  push_cast
  have : (S'.filter (fun l => l = n - k ∧ k ≤ n)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [mem_filter] at hx hy
    omega
  exact_mod_cast this

/-- `T̃` as a weighted sum, page 361. PROVED. -/
private theorem Ttilde_eq (β P X η : ℝ) : Ttilde β P X η =
    ∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (-(((k : ℝ) ^ (β - 1) : ℝ) : ℂ)) * eC (η * k) := by
  simp [Ttilde, neg_mul, sum_neg_distrib]

/-- `T` as a weighted sum, page 361. PROVED. -/
private theorem T_eq (P X η : ℝ) : T P X η = ∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (1 : ℂ) * eC (η * k) := by
  simp [T]

/-- The coefficients `n^{β̃-1}` lie in `[0,1]` for `β̃ ≤ 1`. PROVED. -/
private theorem coef_le (β P X : ℝ) (hβ : β ≤ 1) :
    ∀ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, ‖(-(((k : ℝ) ^ (β - 1) : ℝ) : ℂ))‖ ≤ 1 := by
  intro k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := (mem_Ioc.mp hk).1; omega)
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)

/-- `#(P, X] ≤ X`. PROVED. -/
private theorem card_le (P X : ℝ) (hX : 0 ≤ X) : ((Ioc ⌊P⌋₊ ⌊X⌋₊).card : ℝ) ≤ X := by
  rw [Nat.card_Ioc]
  exact le_trans (by exact_mod_cast Nat.sub_le _ _) (Nat.floor_le hX)

private abbrev mv_64_tilde_remainder_input838 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖R1 (X ^ θ) X (n : ℤ) - ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊,
            (mainWeight q n * arcIntegral (X ^ θ) X q n +
              excWeight χ q n * arcTt β (X ^ θ) X q n +
              2 * crossWeight χ q n * arcTTt β (X ^ θ) X q n)‖ ≤
          C * ((n : ℝ) / (n.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2)


/-- LEAF: P0015 display (6.1̃0), page 364, first integral, class MEDIUM. By partial summation
`T̃(η) ≪ ‖η‖⁻¹`, since the coefficients `n^{β̃-1}` lie in `(0,1]` and decrease for `β̃ ≤ 1`; so
`∫_{1/qQ}^{1/2} |T̃|² ≪ qQ` and the arc integral of `T̃² e(-nη)` is `Ĩ(n) + O(qQ)`, `qQ = qX/P`. -/
private theorem mv_610_tilde_sq : ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ < 6 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ β : ℝ, β ≤ 1 →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ θ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcTt β (X ^ θ) X q n - ItildeInt β (X ^ θ) X n‖ ≤ C * q * (X / X ^ θ) := by
  classical
  refine ⟨1, by norm_num, fun θ hθ hθ6 => ⟨4, fun X hX β hβ q hq hqP n hn hnX => ?_⟩⟩
  let P := X ^ θ
  let r := P / (q * X)
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hθ.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hP2 : P ^ 2 ≤ X := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hX0.le]
    calc _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  have hPX : 2 * P ≤ X := by nlinarith [sq_nonneg (X - 2 * P)]
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he (k : ℤ) (η : ℝ) : eC ((η + 1) * k) = eC (η * k) := by
    rw [add_mul, one_mul, ← Lemma2MV.arc611_eC_add]
    have hk : eC (k : ℝ) = 1 := by
      unfold eC
      convert Complex.exp_int_mul_two_pi_mul_I k using 1
      congr 1
      push_cast
      ring
    rw [hk, mul_one]
  have hpt : Function.Periodic (Ttilde β P X) 1 := by
    intro η
    unfold Ttilde
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have he' : eC ((η + 1) * (k : ℝ)) = eC (η * k) := by
      exact_mod_cast he (k : ℤ) η
    rw [he']
  let f : ℝ → ℂ := fun η => Ttilde β P X η ^ 2 * eC (-(η * n))
  have hfc : Continuous f := by
    dsimp [f, Ttilde, eC]
    fun_prop
  have hfp : Function.Periodic f 1 := by
    intro η
    dsimp [f]
    rw [hpt η]
    have he' : eC (-((η + 1) * n)) = eC (-(η * n)) := by
      simpa only [Int.cast_neg, Int.cast_natCast, mul_neg] using he (-(n : ℤ)) η
    rw [he']
  have hbound (η : ℝ) (h0 : 0 < |η|) (h1 : |η| ≤ 1 / 2) :
      ‖f η‖ ≤ 1 / 4 * η ^ (-2 : ℤ) := by
    have hT := NearZeroAbel728.tilde_pointwise728 β P X η hβ h0 h1
    have heN : ‖eC (-(η * n))‖ = 1 := by
      unfold eC
      rw [show (2 * π * Complex.I * ((-(η * n) : ℝ) : ℂ)) =
        ((2 * π * -(η * n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp [f]
    rw [norm_mul, norm_pow, heN, mul_one]
    have hh : 1 / 4 * η ^ (-2 : ℤ) = (1 / (2 * |η|)) ^ 2 := by
      rw [zpow_neg, zpow_two, div_pow, mul_pow, sq_abs]
      field_simp
      norm_num
    rw [hh]
    exact pow_le_pow_left₀ (norm_nonneg _) hT 2
  have hb := NearZeroTail728.arc_difference728 f hfc hfp hbound r hr0 hr1
  change ‖(∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η‖ ≤ _
  refine hb.trans ?_
  have hri : r⁻¹ = q * (X / P) := by dsimp [r]; rw [inv_div]; ring
  rw [hri]
  dsimp [P]
  have : 0 ≤ (q : ℝ) * (X / X ^ θ) := by positivity
  nlinarith

/-- LEAF: P0015 display (6.1̃0), page 364, second integral, class MEDIUM. With `T(η) ≪ ‖η‖⁻¹` and
`T̃(η) ≪ ‖η‖⁻¹`, `∫_{1/qQ}^{1/2} |T T̃| ≪ qQ`, so the arc integral of `T T̃ e(-nη)` is
`J̃(n) + O(qQ)`. -/
private theorem mv_610_tilde_cross : ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ < 6 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ β : ℝ, β ≤ 1 →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ θ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcTTt β (X ^ θ) X q n - Jtilde β (X ^ θ) X n‖ ≤ C * q * (X / X ^ θ) := by
  classical
  refine ⟨1, by norm_num, fun θ hθ hθ6 => ⟨4, fun X hX β hβ q hq hqP n hn hnX => ?_⟩⟩
  let P := X ^ θ
  let r := P / (q * X)
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hθ.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hP2 : P ^ 2 ≤ X := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hX0.le]
    calc _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  have hPX : 2 * P ≤ X := by nlinarith [sq_nonneg (X - 2 * P)]
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he (k : ℤ) (η : ℝ) : eC ((η + 1) * k) = eC (η * k) := by
    rw [add_mul, one_mul, ← Lemma2MV.arc611_eC_add]
    have hk : eC (k : ℝ) = 1 := by
      unfold eC
      convert Complex.exp_int_mul_two_pi_mul_I k using 1
      congr 1
      push_cast
      ring
    rw [hk, mul_one]
  have hpt : Function.Periodic (Ttilde β P X) 1 := by
    intro η
    unfold Ttilde
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have he' : eC ((η + 1) * (k : ℝ)) = eC (η * k) := by
      exact_mod_cast he (k : ℤ) η
    rw [he']
  have hpT : Function.Periodic (T P X) 1 := by
    intro η
    unfold T
    apply Finset.sum_congr rfl
    intro k hk
    exact_mod_cast he (k : ℤ) η
  let f : ℝ → ℂ := fun η => T P X η * Ttilde β P X η * eC (-(η * n))
  have hfc : Continuous f := by
    dsimp [f, T, Ttilde, eC]
    fun_prop
  have hfp : Function.Periodic f 1 := by
    intro η
    dsimp [f]
    rw [hpT η, hpt η]
    have he' : eC (-((η + 1) * n)) = eC (-(η * n)) := by
      simpa only [Int.cast_neg, Int.cast_natCast, mul_neg] using he (-(n : ℤ)) η
    rw [he']
  have hbound (η : ℝ) (h0 : 0 < |η|) (h1 : |η| ≤ 1 / 2) :
      ‖f η‖ ≤ 1 / 4 * η ^ (-2 : ℤ) := by
    have hTt := NearZeroAbel728.tilde_pointwise728 β P X η hβ h0 h1
    have hAB : ⌊P⌋₊ ≤ ⌊X⌋₊ := Nat.floor_le_floor (by linarith)
    have hT : ‖T P X η‖ ≤ 1 / (2 * |η|) :=
      Lemma2MV.arc611_T_bound ⌊P⌋₊ ⌊X⌋₊ hAB η h0 h1
    have heN : ‖eC (-(η * n))‖ = 1 := by
      unfold eC
      rw [show (2 * π * Complex.I * ((-(η * n) : ℝ) : ℂ)) =
        ((2 * π * -(η * n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp [f]
    rw [norm_mul, norm_mul, heN, mul_one]
    have hh : 1 / 4 * η ^ (-2 : ℤ) = (1 / (2 * |η|)) ^ 2 := by
      rw [zpow_neg, zpow_two, div_pow, mul_pow, sq_abs]
      field_simp
      norm_num
    rw [hh, pow_two]
    exact mul_le_mul hT hTt (norm_nonneg _) (by positivity)
  have hb := NearZeroTail728.arc_difference728 f hfc hfp hbound r hr0 hr1
  change ‖(∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η‖ ≤ _
  refine hb.trans ?_
  have hri : r⁻¹ = q * (X / P) := by dsimp [r]; rw [inv_div]; ring
  rw [hri]
  dsimp [P]
  have : 0 ≤ (q : ℝ) * (X / X ^ θ) := by positivity
  nlinarith

/-- PROVED, formerly a LEAF of class EASY: P0015 display (6.18), page 364. "As in (6.7)": by
orthogonality `∫_0^1 T̃² e(-nη) = Σ_{k+l=n} k^{β̃-1} l^{β̃-1}` and
`∫_0^1 T T̃ e(-nη) = -Σ_{k+l=n} l^{β̃-1}`, sums over `P < k, l ≤ X`, with at most `X` terms of
size at most one, for `β̃ ≤ 1`. -/
private theorem mv_618_tilde : ∀ β P X : ℝ, β ≤ 1 → 0 ≤ X → ∀ n : ℕ,
    ‖ItildeInt β P X n‖ ≤ X ∧ ‖Jtilde β P X n‖ ≤ X := by
  intro β P X hβ hX n
  constructor
  · unfold ItildeInt
    simp_rw [sq, Ttilde_eq]
    exact (norm_int01_prod_le _ _ _ _ n (coef_le β P X hβ) (coef_le β P X hβ)).trans
      (card_le P X hX)
  · unfold Jtilde
    simp_rw [Ttilde_eq, T_eq]
    exact (norm_int01_prod_le _ _ _ _ n (fun k _ => by simp) (coef_le β P X hβ)).trans
      (card_le P X hX)

/-- LEAF: the termwise bound used in P0015 display (6.19) and in the display after it, page 365,
class MEDIUM. For `r̃ ∣ q`: `|τ(χ̃χ₀)|² ≤ r̃` by Lemma 5.2, `|c_q(-n)| ≤ φ(q) φ(q/(q,n))⁻¹` by
(5.2), and for squarefree `q` the same bound times `r̃^{1/2}` for `c_{χ̃χ₀}(-n)`; MV "treat these
as in (6.13)". -/
private theorem mv_619_weights : ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ q n : ℕ, 1 ≤ q → r ∣ q → 1 ≤ n →
        ‖excWeight χ q n‖ + ‖crossWeight χ q n‖ ≤
          C * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro r hr χ hχ hχ2 q n hq hrq hn
  letI : NeZero q := ⟨by omega⟩
  have hq0 : 0 < q := by omega
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
  have htau : ‖tauInd χ q‖ ^ 2 ≤ (r : ℝ) := by
    unfold tauInd
    rw [dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hrq, by omega⟩)]
    exact
      Lu2010GaussBound.induced_gauss_norm_sq_le χ hχ hrq
  have hram : ‖ramanujan q (-(n : ℤ))‖ ≤
      (q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient := by
    have heq (m : ℤ) : ramanujan q m =
        LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
      unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
      apply Finset.sum_congr rfl
      intro a _
      unfold eC LeanLab.Perelli1996.Kernel.e
      congr 1
      push_cast
      ring
    rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q _ hq0]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast, Int.gcd_natCast_natCast,
      Nat.gcd_comm] using LeanLab.Perelli1996.Ramanujan400.norm_ramanujanSum_le q n hq0
  have hc : ‖ramanujanInd χ q n‖ ≤
      Real.sqrt r * ((q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient) := by
    have heq : ramanujanInd χ q n =
        Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel hrq χ) (-(n : ℤ)) := by
      rw [ramanujanInd, dif_pos hrq]
      unfold Lemma2MVSplit.rem66_cchi
      apply Finset.sum_congr rfl
      intro a _
      congr 2
      push_cast
      ring
    rw [heq]
    have hb := Lemma2MVSplit.mv_cchi_bound Lemma2MVSplit.mv_lemma52 q (DirichletCharacter.changeLevel hrq χ) hq (-(n : ℤ))
    rw [DirichletCharacter.conductor_changeLevel, hχ] at hb
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hb
    have hg : Nat.gcd q n = Int.gcd (n : ℤ) q := by
      simp [Int.gcd_natCast_natCast, Nat.gcd_comm]
    rw [hg] at hb
    exact hb.trans (by split_ifs; exact le_rfl; positivity)
  have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hroot : ‖tauInd χ q‖ ≤ Real.sqrt r := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r), Real.sqrt_nonneg (r : ℝ),
      norm_nonneg (tauInd χ q)]
  have hE : ‖excWeight χ q n‖ ≤
      (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) := by
    rw [excWeight, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    calc _ ≤ (r : ℝ) / (q.totient : ℝ) ^ 2 *
        ((q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient) := by gcongr
      _ = _ := by field_simp
  have hK : ‖crossWeight χ q n‖ ≤
      (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) := by
    rw [crossWeight, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ 1 * (Real.sqrt r *
        ((q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient)) * Real.sqrt r /
          (q.totient : ℝ) ^ 2 := by gcongr
      _ = _ := by
        rw [one_mul]
        have hs := Real.sq_sqrt (Nat.cast_nonneg r)
        field_simp
        simp_all only [Real.sq_sqrt]
  calc _ ≤ (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) +
        (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) := add_le_add hE hK
    _ = _ := by ring

private abbrev mv_616_tilde_input838 : Prop :=
  ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
    χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → ∀ n : ℕ, 1 ≤ n →
      Summable (fun q : ℕ => ‖excWeight χ q n‖) ∧
        HasSum (fun q : ℕ => excWeight χ q n) ((twistedSing χ (n : ℤ) : ℝ) : ℂ)


private abbrev mv_620_input838 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
    χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → ∀ n : ℕ, 1 ≤ n →
      Summable (fun q : ℕ => ‖crossWeight χ q n‖) ∧
        ‖∑' q : ℕ, crossWeight χ q n‖ ≤
          C * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((n : ℝ) / (n.totient : ℝ))


/-- The infinite tail of a weight bounded as in `mv_619_weights` is bounded by the second
envelope of `divisorError`, P0015 page 365 the display after (6.19). PROVED. -/
private lemma tail_weight_le (f : ℕ → ℂ) (r : ℕ) (P : ℝ) (hP : 0 ≤ P) (n : ℕ) (hn : 1 ≤ n)
    (Cw : ℝ) (hCw : 0 ≤ Cw) (hf0 : f 0 = 0) (hfz : ∀ q, ¬ r ∣ q → f q = 0)
    (hfb : ∀ q, 1 ≤ q → r ∣ q →
      ‖f q‖ ≤ Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))))
    (hs : Summable (fun q => ‖f q‖)) :
    ∑' q : ℕ, (if q ∈ Icc 1 ⌊P⌋₊ then 0 else ‖f q‖) ≤
      Cw * ((r : ℝ) * ∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0) := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hg := LeanLab.ExceptionalSet.Supply465.gammaTwo_summable r P (n : ℤ) hn0
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun q => ?_) ?_ ((hg.mul_left (r : ℝ)).mul_left Cw)
  · have hg0 : 0 ≤ (if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0) := by
      split_ifs <;> positivity
    have hR0 : 0 ≤ Cw * ((r : ℝ) * (if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0)) := by
      positivity
    by_cases hq0 : q = 0
    · subst hq0; simp [hf0]
    by_cases hqs : q ∈ Icc 1 ⌊P⌋₊
    · rw [if_pos hqs]; exact hR0
    rw [if_neg hqs]
    have hPq : P < (q : ℝ) := by
      by_contra h
      push_neg at h
      exact hqs (mem_Icc.mpr ⟨by omega, Nat.le_floor h⟩)
    by_cases hrq : r ∣ q
    · rw [if_pos ⟨hPq, hrq⟩]; exact hfb q (by omega) hrq
    · rw [hfz q hrq, norm_zero]; exact hR0
  · exact hs.of_nonneg_of_le (fun q => by split_ifs <;> simp)
      (fun q => by split_ifs <;> simp)

/-- The finite sum over the arcs of a weight bounded as in `mv_619_weights` is bounded by the
first envelope of `divisorError`, P0015 display (6.19). PROVED. -/
private lemma fin_weight_le (f : ℕ → ℝ) (r : ℕ) (P X : ℝ) (hP : 0 ≤ P) (hX : 0 ≤ X) (n : ℕ)
    (Cw : ℝ) (hfz : ∀ q ∈ Icc 1 ⌊P⌋₊, ¬ r ∣ q → f q = 0)
    (hfb : ∀ q ∈ Icc 1 ⌊P⌋₊, r ∣ q →
      f q ≤ Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ))))) :
    (X / P) * ∑ q ∈ Icc 1 ⌊P⌋₊, f q * q ≤
      Cw * X * ((r : ℝ) / P * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ))) := by
  have h1 : ∑ q ∈ Icc 1 ⌊P⌋₊, f q * q ≤ ∑ q ∈ Icc 1 ⌊P⌋₊, (if r ∣ q then
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) * q
      else 0) := by
    refine sum_le_sum (fun q hq => ?_)
    by_cases hrq : r ∣ q
    · rw [if_pos hrq]
      exact mul_le_mul_of_nonneg_right (hfb q hq hrq) (Nat.cast_nonneg _)
    · rw [if_neg hrq, hfz q hq hrq, zero_mul]
  rw [← sum_filter] at h1
  have h2 : ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) * q =
      Cw * (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) := by
    rw [mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  rw [h2] at h1
  calc (X / P) * ∑ q ∈ Icc 1 ⌊P⌋₊, f q * q ≤ (X / P) * (Cw * (r : ℝ) *
        ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
          (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hX hP)
    _ = _ := by ring

private lemma norm_add7_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e f g : E) :
    ‖a + b + c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  exact norm_add_le _ _

/-- Real arithmetic for the assembly: the arc errors (6.1̃0) summed by (6.19). PROVED. -/
private lemma arith_three (C5 C6 Cw A B U x y : ℝ) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6)
    (hx : x ≤ C5 * A) (hy : y ≤ 2 * C6 * B) (hA : A ≤ Cw * U) (hB : B ≤ Cw * U) :
    x + y ≤ (C5 + 2 * C6) * Cw * U := by
  nlinarith [mul_le_mul_of_nonneg_left hA hC5, mul_le_mul_of_nonneg_left hB hC6]

end LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_absolute_convergence728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroConvergence728
open Real Finset
open Lemma3MV617Integral

/-- LEAF. P0015 page 365 displays 6.16 tilde and 6.20. Class MEDIUM.
Both exceptional coefficient series are absolutely convergent at every
positive integer frequency. This does not identify their Euler products. -/
private theorem exceptional_coefficients_summable728 (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hχ2 : χ ^ 2 = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖excWeight χ q n‖) ∧
      Summable (fun q : ℕ => ‖crossWeight χ q n‖) := by
  classical
  let w : ℕ → ℝ := fun q => 1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient)
  obtain ⟨K, hK, htail⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  have hw : Summable w := by
    apply summable_of_sum_le (fun q => by dsimp [w]; positivity)
      (c := K / (1 / 2) * ((n : ℝ) * n.divisors.card / n.totient))
    intro s
    have he : (∑ q ∈ s, w q) = ∑ q ∈ s.filter (fun q => 0 < q), w q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hnot
      have hq0 : q = 0 := by simp only [mem_filter, hq, true_and] at hnot; omega
      simp [hq0, w]
    rw [he]
    exact LeanLab.Perelli1996.Tail320.finite_totient_tail n (by omega) (1 / 2) K
      (by norm_num) htail _ (by
        intro q hq
        have hp := (mem_filter.mp hq).2
        refine ⟨hp, ?_⟩
        have : (1 : ℝ) ≤ q := by exact_mod_cast hp
        linarith)
  obtain ⟨C, hC, hweight⟩ := mv_619_weights
  have hb (q : ℕ) : ‖excWeight χ q n‖ + ‖crossWeight χ q n‖ ≤ C * r * w q := by
    by_cases hq : q = 0
    · subst q
      simp [excWeight_of_tau χ n (tauInd_zero χ), crossWeight_of_tau χ n (tauInd_zero χ), w]
    by_cases hrq : r ∣ q
    · have h := hweight r inferInstance χ hχ hχ2 q n (by omega) hrq hn
      simpa [w, Int.gcd_natCast_natCast, Nat.gcd_comm, mul_assoc] using h
    · rw [excWeight_of_tau χ n (tauInd_of_not_dvd χ hrq),
        crossWeight_of_tau χ n (tauInd_of_not_dvd χ hrq), norm_zero, zero_add]
      dsimp [w]
      positivity
  have hmajor := hw.mul_left (C * (r : ℝ))
  constructor
  · exact hmajor.of_nonneg_of_le (fun q => norm_nonneg _) (fun q =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hb q))
  · exact hmajor.of_nonneg_of_le (fun q => norm_nonneg _) (fun q =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hb q))

end LeanLab.ExceptionalSet.UpJ200.NearZeroConvergence728

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_gauss_square728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroGauss728
open Lemma3MV617Integral
open DirichletCharacter

/-- LEAF. P0015 page 358 Lemma 5.1. Class EASY.
The Gauss square of a primitive quadratic character is chi of minus one
 times its conductor. -/
private theorem primitive_gauss_square728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (r : ℂ) := by
  have hi : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hsq)
  simpa only [hi, pow_two] using
    LeanLab.RieselVaughan1983.GaussImprim.gauss_mul_inv_gauss hχ

/-- LEAF. P0015 page 358 Lemma 5.2 and page 365 display 6.16 tilde. Class EASY.
Squaring the induced Gauss formula separates the quotient Mobius factor,
the quotient character value and the primitive quadratic Gauss square. -/
private theorem induced_gauss_square728 (r q : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (hrq : r ∣ q) (hq : 1 ≤ q) :
    tauInd χ q ^ 2 = ((ArithmeticFunction.moebius (q / r) : ℤ) : ℂ) ^ 2 *
      χ ((q / r : ℕ) : ZMod r) ^ 2 * (χ (-1) * (r : ℂ)) := by
  letI : NeZero q := ⟨by omega⟩
  have h := Lemma2MVSplit.mv_lemma52 r q χ hrq hq hχ
  rw [Lemma2MVSplit.rem66_cchi_one_eq_gaussSum,
    Lemma2MVSplit.rem66_cchi_one_eq_gaussSum] at h
  unfold tauInd
  rw [dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hrq, by omega⟩), h,
    mul_pow, mul_pow, primitive_gauss_square728 r χ hχ hsq]

end LeanLab.ExceptionalSet.UpJ200.NearZeroGauss728

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_coprime_euler728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroEuler728
open Finset
open LeanLab.Perelli1996.Series320

/-- LEAF. P0015 page 365 display 6.16 tilde. Class MEDIUM.
Removing all moduli sharing a prime with r removes precisely those prime
factors from the absolutely convergent ordinary Ramanujan series. -/
private theorem coprime_coefficient_euler728 (r n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => if Nat.Coprime k r then coefficient n k else 0)
      (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun k => if Nat.Coprime k r then coefficient n k else 0
  have hf0 : f 0 = 0 := by simp [f, coefficient_zero]
  have hf1 : f 1 = 1 := by simp [f, coefficient_one]
  have hfm : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hab
    dsimp only [f]
    by_cases h : Nat.Coprime (a * b) r
    · obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp h
      rw [if_pos h, if_pos ha, if_pos hb]
      exact coefficient_mul n a b hab
    · rw [if_neg h]
      by_cases ha : Nat.Coprime a r
      · have hb : ¬ Nat.Coprime b r := fun hb => h (Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)
        rw [if_pos ha, if_neg hb, mul_zero]
      · rw [if_neg ha, zero_mul]
  have hfs : Summable (fun k => ‖f k‖) :=
    (summable_norm_coefficient n (by omega)).of_nonneg_of_le (fun k => norm_nonneg _) (by
      intro k
      dsimp [f]
      split_ifs <;> simp)
  have heuler := EulerProduct.eulerProduct_tprod (f := f) hf1 hfm hfs hf0
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.1 ^ e)) =
      ((if p.1 ∣ r then 1 else DQDisplay21P0082.singFactor (n : ℤ) p.1 : ℝ) : ℂ) := by
    have hzero (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f (p.1 ^ e) = 0 := by
      have hcoef : coefficient n (p.1 ^ e) = 0 := by
        apply coefficient_nonsquarefree
        have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        simp only [not_and]
        omega
      simp [f, hcoef]
    rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hf1]
    by_cases hp : p.1 ∣ r
    · have hc : ¬ Nat.Coprime p.1 r := fun h => (p.2.coprime_iff_not_dvd.mp h) hp
      simp [f, hp, hc]
    · have hc : Nat.Coprime p.1 r := p.2.coprime_iff_not_dvd.mpr hp
      change (1 + if Nat.Coprime p.1 r then coefficient n p.1 else 0) = _
      rw [if_pos hc, if_neg hp]
      rw [coefficient_prime n p.1 p.2]
      congr 1
      simp only [LeanLab.Perelli1996.singF, DQDisplay21P0082.singFactor]
      norm_cast
  have hprod : (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) =
      ∏' p : Nat.Primes, ((if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1 : ℝ) : ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.map_tprod _ (g := Complex.ofRealHom)
  have heq : (∑' k, f k) = (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) := by
    rw [← heuler, hprod]
    exact tprod_congr hfactor
  exact heq ▸ hfs.of_norm.hasSum

end LeanLab.ExceptionalSet.UpJ200.NearZeroEuler728

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_induced_coefficient728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroCoefficient728
open Real Finset DirichletCharacter
open Lemma3MV617Integral NearZeroGauss728
open Lemma2MVSplit (ramanujan)

/-- LEAF. P0015 page 358 Lemmas 5.1 and 5.2. Class EASY.
For a quadratic character the quotient character square is exactly the
coprimality indicator. -/
private theorem induced_gauss_square_coprime728 (r q : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (hrq : r ∣ q) (hq : 1 ≤ q) :
    tauInd χ q ^ 2 = if Nat.Coprime (q / r) r then
      ((ArithmeticFunction.moebius (q / r) : ℤ) : ℂ) ^ 2 * (χ (-1) * (r : ℂ)) else 0 := by
  rw [induced_gauss_square728 r q χ hχ hsq hrq hq]
  by_cases hc : Nat.Coprime (q / r) r
  · rw [if_pos hc]
    have hu : IsUnit ((q / r : ℕ) : ZMod r) := (ZMod.isUnit_iff_coprime _ _).mpr hc
    have hs : χ ((q / r : ℕ) : ZMod r) ^ 2 = 1 := by
      rw [← χ.pow_apply' two_ne_zero, hsq, MulChar.one_apply hu]
    rw [hs, mul_one]
  · rw [if_neg hc]
    have hz : χ ((q / r : ℕ) : ZMod r) = 0 :=
      MulChar.map_nonunit χ (fun hu => hc ((ZMod.isUnit_iff_coprime _ _).mp hu))
    simp [hz]

/-- LEAF. P0015 page 358 display 5.2 and page 365 display 6.16 tilde. Class EASY.
The signed ordinary Ramanujan sum has the existing natural frequency value. -/
private theorem ramanujan_neg_nat728 (q n : ℕ) (hq : 1 ≤ q) :
    ramanujan q (-(n : ℤ)) = LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n := by
  have heq (m : ℤ) : ramanujan q m =
      LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
    unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
    apply Finset.sum_congr rfl
    intro a _
    unfold U1539.eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q _ (by omega)]
  simp

/-- LEAF. P0015 page 365 display 6.16 tilde. Class MEDIUM.
At a multiple r k the exceptional coefficient is its conductor coefficient
times the ordinary coefficient at k when k is coprime to r, and zero otherwise. -/
private theorem exceptional_coefficient_multiple728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (n k : ℕ) :
    excWeight χ (r * k) n =
      (χ (-1) * (r : ℂ) * ramanujan r (-(n : ℤ)) / (r.totient : ℂ) ^ 2) *
        (if Nat.Coprime k r then LeanLab.Perelli1996.Series320.coefficient n k else 0) := by
  classical
  have hr : 1 ≤ r := NeZero.pos r
  by_cases hk : k = 0
  · subst k
    simp [excWeight_of_tau χ n (tauInd_zero χ), LeanLab.Perelli1996.Series320.coefficient_zero]
  have hk1 : 1 ≤ k := by omega
  have hrk : 1 ≤ r * k := Nat.mul_pos hr hk1
  have hdiv : r ∣ r * k := dvd_mul_right r k
  have ht := induced_gauss_square_coprime728 r (r * k) χ hχ hsq hdiv hrk
  rw [Nat.mul_div_cancel_left _ (NeZero.pos r)] at ht
  by_cases hc : Nat.Coprime k r
  · rw [if_pos hc] at ht ⊢
    rw [excWeight, ht, Nat.totient_mul hc.symm,
      ramanujan_neg_nat728 (r * k) n hrk,
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum_mul r k n (by omega) (by omega) hc.symm,
      ramanujan_neg_nat728 r n hr]
    unfold LeanLab.Perelli1996.Series320.coefficient
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
    ring
  · rw [if_neg hc] at ht ⊢
    simp [excWeight, ht]

end LeanLab.ExceptionalSet.UpJ200.NearZeroCoefficient728

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_exceptional_series728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroSeries728
open Real Finset
open Lemma3MV617Integral NearZeroCoefficient728
open DQDisplay21P0082 (twistedSing)
open Lemma2MVSplit (ramanujan)

/-- LEAF. P0015 page 365 display 6.16 tilde and P0082 page 359 display 12.
Class MEDIUM. The conductor factor and the coprime ordinary Euler product
give the full absolutely convergent exceptional singular series. -/
private theorem exceptional_series728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖excWeight χ q n‖) ∧
      HasSum (fun q : ℕ => excWeight χ q n) ((twistedSing χ (n : ℤ) : ℝ) : ℂ) := by
  classical
  refine ⟨(NearZeroConvergence728.exceptional_coefficients_summable728 r χ hχ hsq n hn).1, ?_⟩
  let c : ℂ := χ (-1) * (r : ℂ) * ramanujan r (-(n : ℤ)) / (r.totient : ℂ) ^ 2
  have hOrd := NearZeroEuler728.coprime_coefficient_euler728 r n hn
  have hS : HasSum ((fun q : ℕ => excWeight χ q n) ∘ fun k : ℕ => r * k)
      (c * (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ)) := by
    convert hOrd.mul_left c using 1
    funext k
    exact exceptional_coefficient_multiple728 r χ hχ hsq n k
  have hinj : Function.Injective (fun k : ℕ => r * k) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos r) hab
  have hsupp : ∀ q ∉ Set.range (fun k : ℕ => r * k), excWeight χ q n = 0 := by
    intro q hq
    apply excWeight_of_tau χ n
    apply tauInd_of_not_dvd χ
    rintro ⟨k, hk⟩
    exact hq ⟨k, hk.symm⟩
  rw [hinj.hasSum_iff hsupp] at hS
  have hreal : (((χ (-1)).re : ℝ) : ℂ) = χ (-1) := by
    have hQ := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
    rcases hQ (-1) with h | h | h <;> simp [h]
  have hphi : (r.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  have hg : Nat.gcd r n = Int.gcd (n : ℤ) r := by
    simp [Int.gcd_natCast_natCast, Nat.gcd_comm]
  have hc : c = (((χ (-1)).re * (ArithmeticFunction.moebius (r / Int.gcd (n : ℤ) r) : ℝ) *
      ((r : ℝ) / ((r.totient : ℝ) * (r / Int.gcd (n : ℤ) r).totient)) : ℝ) : ℂ) := by
    dsimp [c]
    rw [ramanujan_neg_nat728 r n (NeZero.pos r),
      LeanLab.Perelli1996.Ramanujan400.ramanujanSum_formula r n (NeZero.pos r), hg]
    push_cast
    rw [hreal]
    field_simp [hphi]
  have hvalue : c * (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
      DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) =
      ((twistedSing χ (n : ℤ) : ℝ) : ℂ) := by
    rw [hc]
    unfold twistedSing
    push_cast
    rfl
  exact hvalue ▸ hS

end LeanLab.ExceptionalSet.UpJ200.NearZeroSeries728

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_cross_support728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroCross728
open Real Finset
open Lemma3MV617Integral

/-- LEAF. P0015 page 365 display 6.20, from Lemma 5.4 on pages 358 and 359.
Class MEDIUM. At a frequency not coprime to the primitive conductor,
every mixed coefficient vanishes. -/
private theorem cross_coefficient_zero728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (n : ℕ) (hn : 1 ≤ n) (hcn : ¬ Nat.Coprime n r) (q : ℕ) :
    crossWeight χ q n = 0 := by
  classical
  by_cases hq : q = 0
  · subst q
    exact crossWeight_of_tau χ n (tauInd_zero χ)
  by_cases hrq : r ∣ q
  swap
  · exact crossWeight_of_tau χ n (tauInd_of_not_dvd χ hrq)
  by_cases hμ : (ArithmeticFunction.moebius q : ℤ) = 0
  · simp [crossWeight, hμ]
  have hsq : Squarefree q := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hcop : Nat.Coprime (q / Nat.gcd q n) n :=
    Nat.coprime_div_gcd_of_squarefree hsq (by omega)
  have hnd : ¬ r ∣ q / Nat.gcd q n := by
    intro hdiv
    exact hcn (Nat.Coprime.coprime_dvd_left hdiv hcop).symm
  letI : NeZero q := ⟨hq⟩
  have hcond : (DirichletCharacter.changeLevel hrq χ).conductor = r := by
    rw [DirichletCharacter.conductor_changeLevel, hχ]
  have hz := Lemma2MVSplit.mv_lemma54_case1_character_sum838 q (DirichletCharacter.changeLevel hrq χ)
    (by omega) (-(n : ℤ)) (by simpa only [hcond, Int.natAbs_neg, Int.natAbs_natCast] using hnd)
  have heq : ramanujanInd χ q n =
      Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel hrq χ) (-(n : ℤ)) := by
    rw [ramanujanInd, dif_pos hrq]
    unfold Lemma2MVSplit.rem66_cchi
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    push_cast
    ring
  rw [← heq] at hz
  simp [crossWeight, hz]

end LeanLab.ExceptionalSet.UpJ200.NearZeroCross728

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_absolute_ramanujan728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroAbsolute728
open Real Finset Filter
open LeanLab.Perelli1996.Series320

/-- LEAF. P0015 page 360 Lemma 5.5 and page 365 display 6.20. Class MEDIUM.
The sum of the absolute ordinary Ramanujan coefficients is at most an
absolute constant times n divided by phi n, uniformly for positive n. -/
private theorem absolute_ramanujan_bound728 : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (∑' q : ℕ, ‖coefficient n q‖) ≤ C * ((n : ℝ) / n.totient) := by
  classical
  let a : Nat.Primes → ℝ := fun p => 1 / ((p.1 : ℝ) - 1) ^ 2
  have ha : Summable a := by
    have hs : Summable (fun p : Nat.Primes => 1 / (p.1 : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Subtype.val_injective
    refine (hs.mul_left 4).of_nonneg_of_le (fun p => by dsimp [a]; positivity) (fun p => ?_)
    have hp : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1 : ℝ) - 1 := by linarith
    dsimp [a]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hA : Multipliable (fun p => 1 + a p) := Real.multipliable_one_add_of_summable ha
  let A : ℝ := ∏' p : Nat.Primes, (1 + a p)
  refine ⟨|A| + 1, by positivity, fun n hn => ?_⟩
  let f : ℕ → ℝ := fun q => ‖coefficient n q‖
  have hf0 : f 0 = 0 := by simp [f, coefficient_zero]
  have hf1 : f 1 = 1 := by simp [f, coefficient_one]
  have hfm : ∀ {q k : ℕ}, Nat.Coprime q k → f (q * k) = f q * f k := by
    intro q k hqk
    simp only [f, coefficient_mul n q k hqk, norm_mul]
  have hfs : Summable (fun q => ‖f q‖) := by
    simpa only [f, norm_norm] using summable_norm_coefficient n (by omega)
  have heuler := EulerProduct.eulerProduct_hasProd (f := f) hf1 hfm hfs hf0
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.1 ^ e)) = 1 + f p.1 := by
    have hz (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f (p.1 ^ e) = 0 := by
      have hc : coefficient n (p.1 ^ e) = 0 := by
        apply coefficient_nonsquarefree
        have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        simp only [not_and]
        omega
      simp [f, hc]
    rw [tsum_eq_sum hz, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hf1]
  have hF : HasProd (fun p : Nat.Primes => 1 + f p.1) (∑' q, f q) := by
    convert heuler using 1
    funext p
    exact (hfactor p).symm
  let b : Nat.Primes → ℝ := fun p => if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1
  let s : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime
  have hout (p : Nat.Primes) (hp : p ∉ s) : ¬ p.1 ∣ n := by
    intro hd
    apply hp
    exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, by omega⟩)
  have hB : Multipliable b := multipliable_of_ne_finset_one (s := s) (fun p hp => by simp [b, hout p hp])
  have hbp : (∏' p : Nat.Primes, b p) = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [tprod_eq_prod (s := s) (fun p hp => by simp [b, hout p hp])]
    refine (Finset.prod_subtype_eq_prod_filter (s := n.primeFactors) (p := Nat.Prime)
      (fun p => if p ∣ n then 1 + 1 / ((p : ℝ) - 1) else 1)).trans ?_
    rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    exact Finset.prod_congr rfl fun p hp => by simp [Nat.dvd_of_mem_primeFactors hp]
  have hphiProd : (∏' p : Nat.Primes, b p) = (n : ℝ) / n.totient := by
    rw [hbp]
    have hbase := Lemma2MVSplit.lem55_prod_combine 1 (by norm_num) (n : ℤ) (by omega)
    have hfilter : n.primeFactors.filter (fun p => ¬ p ∣ 1) = n.primeFactors :=
      Finset.filter_true_of_mem (fun p hp => by simp [Nat.dvd_one, (Nat.prime_of_mem_primeFactors hp).ne_one])
    have hb' : (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹) = (n : ℝ) / n.totient := by
      simpa only [Int.natAbs_natCast, Nat.gcd_one_left, Nat.primeFactors_one,
        Finset.prod_empty, mul_one, hfilter] using hbase
    rw [← hb']
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1] <;> ring
  have hpoint (p : Nat.Primes) : 1 + f p.1 ≤ (1 + a p) * b p := by
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1 : ℝ) - 1 := by linarith
    have hbound := LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le p.1 n p.2.pos
    change ‖coefficient n p.1‖ ≤ _ at hbound
    by_cases hd : p.1 ∣ n
    · have hg : Nat.gcd p.1 n = p.1 := Nat.gcd_eq_left_iff_dvd.mpr hd
      rw [hg, Nat.div_self p.2.pos, Nat.totient_one, Nat.totient_prime p.2] at hbound
      push_cast [Nat.cast_sub p.2.one_le] at hbound
      dsimp [f, a, b]
      rw [if_pos hd]
      have hu : 0 ≤ 1 / ((p.1 : ℝ) - 1) := by positivity
      have ha0 : 0 ≤ 1 / ((p.1 : ℝ) - 1) ^ 2 := by positivity
      calc _ ≤ 1 + 1 / ((p.1 : ℝ) - 1) := by simpa only [mul_one, add_comm] using add_le_add_left hbound 1
        _ = 1 * (1 + 1 / ((p.1 : ℝ) - 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hg : Nat.gcd p.1 n = 1 := (p.2.coprime_iff_not_dvd.mpr hd).gcd_eq_one
      rw [hg, Nat.div_one, Nat.totient_prime p.2] at hbound
      push_cast [Nat.cast_sub p.2.one_le] at hbound
      dsimp [f, a, b]
      rw [if_neg hd, mul_one]
      have he : (p.1 : ℝ) - 1 ≠ 0 := by linarith
      simpa only [pow_two, add_comm] using add_le_add_left hbound 1
  have hbound : (∑' q, f q) ≤ A * (∏' p : Nat.Primes, b p) := by
    apply le_of_tendsto_of_tendsto' hF (hA.hasProd.mul hB.hasProd)
    intro t
    exact Finset.prod_le_prod₀ (fun p hp => by positivity) (fun p hp => hpoint p)
  rw [hphiProd] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (by have := le_abs_self A; linarith) (by positivity))

end LeanLab.ExceptionalSet.UpJ200.NearZeroAbsolute728

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_cross_norm728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroCrossNorm728
open Real Finset
open Lemma3MV617Integral

/-- LEAF. P0015 page 365 display 6.20 and page 358 Lemma 5.4. Class MEDIUM.
At frequencies coprime to the primitive conductor, each mixed coefficient
at r k is bounded by r over phi r squared times the absolute ordinary coefficient at k. -/
private theorem cross_coefficient_norm728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (n : ℕ) (hn : 1 ≤ n) (hcn : Nat.Coprime n r) (k : ℕ) :
    ‖crossWeight χ (r * k) n‖ ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 *
      ‖LeanLab.Perelli1996.Series320.coefficient n k‖ := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [crossWeight_of_tau χ n (tauInd_zero χ), LeanLab.Perelli1996.Series320.coefficient_zero]
  have hr : 1 ≤ r := NeZero.pos r
  have hk1 : 1 ≤ k := by omega
  have hrk : 1 ≤ r * k := Nat.mul_pos hr hk1
  letI : NeZero (r * k) := ⟨by omega⟩
  by_cases hμ : (ArithmeticFunction.moebius (r * k) : ℤ) = 0
  · rw [crossWeight, hμ, Int.cast_zero, zero_mul, zero_mul, zero_div, norm_zero]
    positivity
  have hsq : Squarefree (r * k) := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hkr : Nat.Coprime k r := (Nat.coprime_of_squarefree_mul hsq).symm
  have hksq : Squarefree k := hsq.squarefree_of_dvd (dvd_mul_left k r)
  have hkgmul : (k / Nat.gcd k n) * Nat.gcd k n = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hkg1 : 1 ≤ k / Nat.gcd k n := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, zero_mul] at hkgmul
    exact hk hkgmul.symm)
  have hkgSq : Squarefree (k / Nat.gcd k n) :=
    hksq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n))
  have hφr : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφg : (0 : ℝ) < (k / Nat.gcd k n).totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcoef : ‖LeanLab.Perelli1996.Series320.coefficient n k‖ =
      1 / ((k.totient : ℝ) * (k / Nat.gcd k n).totient) := by
    have hμk : ((ArithmeticFunction.moebius k : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hksq
    have hμg : ‖((ArithmeticFunction.moebius (k / Nat.gcd k n) : ℤ) : ℂ)‖ = 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hkgSq
    rw [LeanLab.Perelli1996.Series320.coefficient, hμk,
      LeanLab.Perelli1996.Ramanujan400.ramanujanSum_formula k n (by omega)]
    simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, hμg]
    field_simp [ne_of_gt hφk, ne_of_gt hφg]
  have hq1 := Lemma2MVSplit.mv_p360_q1 r k n hkr
  simp only [hcn.symm.gcd_eq_one, Nat.div_one] at hq1
  have hc : ‖ramanujanInd χ (r * k) n‖ ≤
      Real.sqrt r * ((k.totient : ℝ) / (k / Nat.gcd k n).totient) := by
    have heq : ramanujanInd χ (r * k) n =
        Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel (dvd_mul_right r k) χ) (-(n : ℤ)) := by
      rw [ramanujanInd, dif_pos (dvd_mul_right r k)]
      unfold Lemma2MVSplit.rem66_cchi
      apply Finset.sum_congr rfl
      intro a _
      congr 2
      push_cast
      ring
    rw [heq]
    have hb := Lemma2MVSplit.mv_cchi_bound Lemma2MVSplit.mv_lemma52 (r * k)
      (DirichletCharacter.changeLevel (dvd_mul_right r k) χ) hrk (-(n : ℤ))
    rw [DirichletCharacter.conductor_changeLevel, hχ] at hb
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hb
    have hb' : ‖Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel (dvd_mul_right r k) χ) (-(n : ℤ))‖ ≤
        Real.sqrt r * (((r * k).totient : ℝ) / ((r * k) / Nat.gcd (r * k) n).totient) :=
      hb.trans (by split_ifs; exact le_rfl; positivity)
    rw [hq1.1, Nat.totient_mul hq1.2, Nat.totient_mul hkr.symm] at hb'
    push_cast at hb'
    have he : ((r.totient : ℝ) * k.totient) / ((r.totient : ℝ) * (k / Nat.gcd k n).totient) =
        (k.totient : ℝ) / (k / Nat.gcd k n).totient := by field_simp [ne_of_gt hφr]
    rwa [he] at hb'
  have hτsq : ‖tauInd χ (r * k)‖ ^ 2 ≤ (r : ℝ) := by
    unfold tauInd
    rw [dif_pos (show r ∣ r * k ∧ r * k ≠ 0 from ⟨dvd_mul_right r k, by omega⟩)]
    exact Lu2010GaussBound.induced_gauss_norm_sq_le χ hχ (dvd_mul_right r k)
  have hτ : ‖tauInd χ (r * k)‖ ≤ Real.sqrt r := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r), Real.sqrt_nonneg (r : ℝ), norm_nonneg (tauInd χ (r * k))]
  have hμle : ‖((ArithmeticFunction.moebius (r * k) : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r * k)
  rw [hcoef, crossWeight, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  calc _ ≤ 1 * (Real.sqrt r * ((k.totient : ℝ) / (k / Nat.gcd k n).totient)) * Real.sqrt r /
        ((r * k).totient : ℝ) ^ 2 := by gcongr
    _ = Real.sqrt r ^ 2 * ((k.totient : ℝ) / (k / Nat.gcd k n).totient) /
        (((r.totient : ℝ) * k.totient) ^ 2) := by rw [Nat.totient_mul hkr.symm]; push_cast; ring
    _ = _ := by
      rw [Real.sq_sqrt (Nat.cast_nonneg r)]
      field_simp [ne_of_gt hφr, ne_of_gt hφk, ne_of_gt hφg]

end LeanLab.ExceptionalSet.UpJ200.NearZeroCrossNorm728

end

-- Source LeanLab.ExceptionalSet.SPLIT_near_zero_cross_series728
section
namespace LeanLab.ExceptionalSet.UpJ200.NearZeroCrossSeries728
open Real Finset
open Lemma3MV617Integral

/-- LEAF. P0015 page 365 display 6.20. Class MEDIUM.
The mixed series is absolutely convergent and has norm at most an absolute
constant times chi n norm squared times r over phi r squared times n over phi n. -/
private theorem cross_series_bound728 : Lemma3MV617Integral.mv_620_input838 := by
  classical
  obtain ⟨C, hC, hB⟩ := NearZeroAbsolute728.absolute_ramanujan_bound728
  refine ⟨C, hC, ?_⟩
  intro r hr χ hχ hsq hne n hn
  letI : NeZero r := hr
  have hconv := (NearZeroConvergence728.exceptional_coefficients_summable728 r χ hχ hsq n hn).2
  refine ⟨hconv, ?_⟩
  by_cases hcn : Nat.Coprime n r
  swap
  · have hz : ∀ q : ℕ, crossWeight χ q n = 0 :=
      NearZeroCross728.cross_coefficient_zero728 r χ hχ n hn hcn
    simp_rw [hz]
    simp only [tsum_zero, norm_zero]
    positivity
  have hu : IsUnit (n : ZMod r) := (ZMod.isUnit_iff_coprime _ _).mpr hcn
  have hχn : ‖χ (n : ZMod r)‖ = 1 := by
    simpa only [hu.unit_spec] using χ.unit_norm_eq_one hu.unit
  have hinj : Function.Injective (fun k : ℕ => r * k) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos r) hab
  have hcomp := hconv.comp_injective hinj
  have hsupp : ∀ q ∉ Set.range (fun k : ℕ => r * k), ‖crossWeight χ q n‖ = 0 := by
    intro q hq
    rw [crossWeight_of_tau χ n (tauInd_of_not_dvd χ (by
      rintro ⟨k, hk⟩
      exact hq ⟨k, hk.symm⟩)), norm_zero]
  have hs : HasSum ((fun q : ℕ => ‖crossWeight χ q n‖) ∘ fun k : ℕ => r * k)
      (∑' k : ℕ, ‖crossWeight χ (r * k) n‖) := hcomp.hasSum
  rw [hinj.hasSum_iff hsupp] at hs
  have hord := LeanLab.Perelli1996.Series320.summable_norm_coefficient n (by omega)
  have hmajor := hord.mul_left ((r : ℝ) / (r.totient : ℝ) ^ 2)
  have hle (k : ℕ) : ‖crossWeight χ (r * k) n‖ ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 *
      ‖LeanLab.Perelli1996.Series320.coefficient n k‖ :=
    NearZeroCrossNorm728.cross_coefficient_norm728 r χ hχ n hn hcn k
  simp only [Int.cast_natCast]
  rw [hχn, one_pow, mul_one]
  calc _ ≤ ∑' q : ℕ, ‖crossWeight χ q n‖ := norm_tsum_le_tsum_norm hconv
    _ = ∑' k : ℕ, ‖crossWeight χ (r * k) n‖ := hs.tsum_eq
    _ ≤ ∑' k : ℕ, (r : ℝ) / (r.totient : ℝ) ^ 2 *
        ‖LeanLab.Perelli1996.Series320.coefficient n k‖ := Summable.tsum_le_tsum hle hcomp hmajor
    _ = (r : ℝ) / (r.totient : ℝ) ^ 2 *
        ∑' k : ℕ, ‖LeanLab.Perelli1996.Series320.coefficient n k‖ := by rw [tsum_mul_left]
    _ ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 * (C * ((n : ℝ) / n.totient)) :=
      mul_le_mul_of_nonneg_left (hB n hn) (by positivity)
    _ = _ := by ring

end LeanLab.ExceptionalSet.UpJ200.NearZeroCrossSeries728

end

-- Source LeanLab.ExceptionalSet.PrimeProductBilinear731
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open Finset MeasureTheory DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (Sp eC)
open Lemma2MVSplit (rem66_cchi rem66_continuous_eC rem66_eC_split rem66_coprime_sum_character_sum838 rem66_cs_complex)
open Classical in

/-- P0015 page 361 display 6.2. The Gauss transform from character
polynomials to an arc at a reduced residue. -/
private noncomputable def characterArc731 (q a : ℕ) (f : DirichletCharacter ℂ q → ℝ → ℂ) (η : ℝ) : ℂ :=
  (1 / (q.totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ q,
    ξ (a : ZMod q) * rem66_cchi ξ⁻¹ 1 * f ξ η

open Classical in

/-- P0015 page 362 display 6.4. Integrating the product of two Gauss
transforms and summing reduced residues gives the bilinear character kernel. -/
private theorem character_arc_integral731 (q n : ℕ) (t : ℝ)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) (hg : ∀ ξ, Continuous (g ξ)) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-t)..t,
      characterArc731 q a f η * characterArc731 q a g η *
        eC (-(((a : ℝ) / q + η) * n))) =
      ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        (rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1 /
          (q.totient : ℂ) ^ 2) * (∫ η in (-t)..t, f ξ η * g ψ η * eC (-(η * n))) := by
  let A := (range q).filter (fun a => a.Coprime q)
  let E (a : ℕ) := eC ((a : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / q)
  let G (a : ℕ) (ξ ψ : DirichletCharacter ℂ q) :=
    ((ξ * ψ) (a : ZMod q) * E a) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1 /
      (q.totient : ℂ) ^ 2
  have hpt (a : ℕ) (η : ℝ) :
      characterArc731 q a f η * characterArc731 q a g η * eC (-(((a : ℝ) / q + η) * n)) =
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
          G a ξ ψ * (f ξ η * g ψ η * eC (-(η * n))) := by
    rw [characterArc731, characterArc731, rem66_eC_split]
    have h (u v : ℂ) : ((1 / (q.totient : ℂ)) * u) * ((1 / (q.totient : ℂ)) * v) =
        (1 / (q.totient : ℂ)) ^ 2 * (u * v) := by ring
    rw [h, sum_mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl (fun ξ _ => ?_)
    rw [mul_sum, sum_mul]
    refine sum_congr rfl (fun ψ _ => ?_)
    simp only [G, E, MulChar.mul_apply]
    ring
  have he := rem66_continuous_eC
  have hint (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable u volume (-t) t :=
    hu.intervalIntegrable _ _
  have hI (a : ℕ) : (∫ η in (-t)..t, characterArc731 q a f η * characterArc731 q a g η *
        eC (-(((a : ℝ) / q + η) * n))) =
      ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        G a ξ ψ * (∫ η in (-t)..t, f ξ η * g ψ η * eC (-(η * n))) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun ξ _ => hint _ (by fun_prop))]
    refine sum_congr rfl (fun ξ _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun ψ _ => hint _ (by fun_prop))]
    simp_rw [intervalIntegral.integral_const_mul]
  change (∑ a ∈ A, _) = _
  simp_rw [hI]
  rw [sum_comm]
  refine sum_congr rfl (fun ξ _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun ψ _ => ?_)
  rw [← sum_mul]
  congr 1
  simp only [G, div_eq_mul_inv, ← sum_mul]
  rw [show (∑ a ∈ A, (ξ * ψ) (a : ZMod q) * E a) = rem66_cchi (ξ * ψ) (-(n : ℤ)) from
    rem66_coprime_sum_character_sum838 (ξ * ψ) (-(n : ℤ))]

open Classical in

/-- P0015 page 362 display 6.6. Apply Cauchy Schwarz to each entry of
the bilinear character integral. -/
private theorem norm_character_arc_integral731 (q n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) (hg : ∀ ξ, Continuous (g ξ))
    (F G : DirichletCharacter ℂ q → ℝ)
    (hF : ∀ ξ, Real.sqrt (∫ η in (-t)..t, ‖f ξ η‖ ^ 2) ≤ F ξ)
    (hG : ∀ ξ, Real.sqrt (∫ η in (-t)..t, ‖g ξ η‖ ^ 2) ≤ G ξ) :
    ‖∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-t)..t,
      characterArc731 q a f η * characterArc731 q a g η * eC (-(((a : ℝ) / q + η) * n))‖ ≤
      ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        (‖rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1‖ /
            (q.totient : ℝ) ^ 2) * F ξ * G ψ := by
  rw [character_arc_integral731 q n t f g hf hg]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun ξ _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun ψ _ => ?_))
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have h := rem66_cs_complex (-t) t (by linarith) (f ξ) (g ψ) (hf ξ) (hg ψ) n
  have hK : 0 ≤ ‖rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1‖ /
      (q.totient : ℝ) ^ 2 := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.trans (mul_le_mul (hF ξ) (hG ψ)
    (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hF ξ)))) hK

open Lemma2MVSplit (rem66_eC_add rem66_eC_conj rem66_eC_int)
open Lemma3MVSplit (Ttilde)

/-- P0015 page 363 display 6.7 tilde. Orthogonality bounds the
exceptional model energy on an arc of radius at most one half by X. -/
private theorem norm_Ttilde_L2_arc731 (β P X : ℝ) (hβ : β ≤ 1) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∫ η in (-t)..t, ‖Ttilde β P X η‖ ^ 2) ≤ X := by
  let S := Ioc ⌊P⌋₊ ⌊X⌋₊
  let a (k : ℕ) : ℂ := -(((k : ℝ) ^ (β - 1) : ℝ) : ℂ)
  let f (η : ℝ) := ∑ k ∈ S, a k * eC (η * k)
  have hf (η : ℝ) : Ttilde β P X η = f η := Lemma3MV617Integral.Ttilde_eq β P X η
  have hcont : Continuous f := by
    have he := rem66_continuous_eC
    dsimp [f]
    fun_prop
  have hper : Function.Periodic (fun η => ‖f η‖ ^ 2) 1 := by
    intro η
    have h (k : ℕ) : eC ((η + 1) * k) = eC (η * k) := by
      rw [add_mul, one_mul, rem66_eC_add]
      rw [show eC (k : ℝ) = 1 from by exact_mod_cast rem66_eC_int (k : ℤ), mul_one]
    simp only [f, h]
  have heq (η : ℝ) : ((‖f η‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ S, ∑ k ∈ S, a j * starRingEnd ℂ (a k) * eC (η * (((j : ℤ) - k : ℤ) : ℝ)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [f, map_sum, sum_mul_sum]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_))
    rw [map_mul, rem66_eC_conj]
    have he : eC (η * j) * eC (-(η * k)) = eC (η * (((j : ℤ) - k : ℤ) : ℝ)) := by
      rw [← rem66_eC_add]
      congr 1
      push_cast
      ring
    rw [← he]
    ring
  have hfull : (∫ η in (0 : ℝ)..1, ‖f η‖ ^ 2) = ∑ k ∈ S, ‖a k‖ ^ 2 := by
    have hcast : ((∫ η in (0 : ℝ)..1, ‖f η‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, ((‖a k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [heq]
      have he := rem66_continuous_eC
      have hi (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable u volume 0 1 :=
        hu.intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum (fun j _ => hi _ (by fun_prop))]
      refine sum_congr rfl (fun j hj => ?_)
      rw [intervalIntegral.integral_finsetSum (fun k _ => hi _ (by fun_prop))]
      simp_rw [intervalIntegral.integral_const_mul, Lemma3MV617Integral.int01_eC]
      have hdiag (k : ℕ) : ((j : ℤ) - k : ℤ) = 0 ↔ j = k := by omega
      simp only [hdiag, mul_ite, mul_zero, mul_one]
      rw [sum_ite_eq S j]
      simp only [hj, ite_true, Complex.mul_conj', Complex.ofReal_pow]
    exact_mod_cast hcast
  simp_rw [hf]
  calc
    _ ≤ ∫ η in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖f η‖ ^ 2 := by
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) ht'
        (Filter.Eventually.of_forall (fun _ => by positivity)) ((hcont.norm.pow _).intervalIntegrable _ _)
    _ = ∫ η in (0 : ℝ)..1, ‖f η‖ ^ 2 := by
      simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] using
        hper.intervalIntegral_add_eq (-1 / 2) 0
    _ = ∑ k ∈ S, ‖a k‖ ^ 2 := hfull
    _ ≤ (S.card : ℝ) := by
      calc
        _ ≤ ∑ _k ∈ S, (1 : ℝ) := sum_le_sum fun k hk => by
          simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (Lemma3MV617Integral.coef_le β P X hβ k hk) 2
        _ = _ := by simp
    _ ≤ X := Lemma3MV617Integral.card_le P X hX

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

end

-- Source LeanLab.ExceptionalSet.PrimeProductGroups731
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open Finset DirichletCharacter
open Lemma2MVSplit (rem66_cchi rem66_group_sum)
open Classical in

/-- P0015 pages 360 and 362, Lemma 5.5 and display 6.8.
Grouping the two induced characters by their primitive conductors bounds
the absolute character kernel with two arbitrary nonnegative weights. -/
private theorem weighted_character_group_bound731 (h : type_of% @Lemma2MVSplit.rem66_lemma55) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 1 ≤ n →
      ∀ (Wf Vf : (r : ℕ) → DirichletCharacter ℂ r → ℝ),
        (∀ r ψ, 0 ≤ Wf r ψ) → (∀ r ψ, 0 ≤ Vf r ψ) →
        (∑ q ∈ Icc 1 N, ∑ ξ : DirichletCharacter ℂ q, ∑ ξ' : DirichletCharacter ℂ q,
          (‖rem66_cchi (ξ * ξ') (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ξ'⁻¹ 1‖ /
            (q.totient : ℝ) ^ 2) * Wf ξ.conductor ξ.primitiveCharacter *
            Vf ξ'.conductor ξ'.primitiveCharacter) ≤
          C * ((n : ℝ) / (n.totient : ℝ)) *
            ((∑ r ∈ Icc 1 N, ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wf r ψ.1) *
            (∑ r ∈ Icc 1 N, ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Vf r ψ.1)) := by
  obtain ⟨C, hC, h55⟩ := h
  refine ⟨C, hC, fun N n hn Wf Vf hWf hVf => ?_⟩
  set ρ := (n : ℝ) / (n.totient : ℝ)
  set G : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℝ := fun q ξ ξ' =>
    ‖rem66_cchi (ξ * ξ') (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ξ'⁻¹ 1‖ /
      (q.totient : ℝ) ^ 2 with hG
  set E : ℕ → ℕ → ℕ → ℝ := fun q r₁ r₂ => if h : r₁ ∣ q ∧ r₂ ∣ q then
      ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) * Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1
      else 0 with hE
  have step1 : ∀ q ∈ Icc 1 N, (∑ ξ : DirichletCharacter ℂ q, ∑ ξ' : DirichletCharacter ℂ q,
      G q ξ ξ' * Wf ξ.conductor ξ.primitiveCharacter * Vf ξ'.conductor ξ'.primitiveCharacter) = ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, E q r₁ r₂ := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqN : q ≤ N := (mem_Icc.mp hq).2
    simp_rw [rem66_group_sum hq1 N hqN _ Vf]
    rw [sum_comm]
    have e2 : ∀ r₂ ∈ Icc 1 N, (∑ χ : DirichletCharacter ℂ q, if h : r₂ ∣ q then
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q χ (changeLevel h ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Vf r₂ ψ₂.1
        else 0) = ∑ r₁ ∈ Icc 1 N, E q r₁ r₂ := by
      intro r₂ _
      by_cases h2 : r₂ ∣ q
      · simp only [dif_pos h2]
        have e3 : ∀ χ : DirichletCharacter ℂ q, ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            G q χ (changeLevel h2 ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Vf r₂ ψ₂.1 =
            (∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
              G q χ (changeLevel h2 ψ₂.1) * Vf r₂ ψ₂.1) * Wf χ.conductor χ.primitiveCharacter := by
          intro χ; rw [sum_mul]; refine sum_congr rfl (fun ψ₂ _ => by ring)
        simp_rw [e3]
        rw [rem66_group_sum hq1 N hqN _ Wf]
        refine sum_congr rfl (fun r₁ _ => ?_)
        by_cases h1 : r₁ ∣ q
        · simp only [hE, dif_pos h1, dif_pos (And.intro h1 h2), sum_mul]
          refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => ?_))
          ring
        · simp only [hE, dif_neg h1]
          rw [dif_neg (fun h => h1 h.1)]
      · simp only [dif_neg h2, sum_const_zero]
        refine (sum_eq_zero (fun r₁ _ => ?_)).symm
        simp only [hE]; rw [dif_neg (fun h => h2 h.2)]
    rw [sum_congr rfl e2, sum_comm]
  rw [sum_congr rfl step1, sum_comm]
  rw [sum_congr rfl (fun r₁ _ => sum_comm)]
  -- now Σ_{r₁} Σ_{r₂} Σ_q E q r₁ r₂
  set w : ℕ → ℝ := fun r => ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wf r ψ.1
    with hw
  set v : ℕ → ℝ := fun r => ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Vf r ψ.1
    with hv
  have hbound : ∀ r₁ ∈ Icc 1 N, ∀ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂ ≤ C * ρ * (w r₁ * v r₂) := by
    intro r₁ _ r₂ _
    set K : ℕ → {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive} →
        {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive} → ℝ := fun q ψ₁ ψ₂ =>
      if h : r₁ ∣ q ∧ r₂ ∣ q then G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) else 0
      with hK
    have eq1 : ∑ q ∈ Icc 1 N, E q r₁ r₂ =
        ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
          ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            (∑ q ∈ Icc 1 N, K q ψ₁ ψ₂) * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) := by
      calc ∑ q ∈ Icc 1 N, E q r₁ r₂
          = ∑ q ∈ Icc 1 N, ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) := by
            refine sum_congr rfl (fun q _ => ?_)
            by_cases h : r₁ ∣ q ∧ r₂ ∣ q
            · simp only [hE, hK, dif_pos h]
              refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => by ring))
            · simp only [hE, hK, dif_neg h, zero_mul, sum_const_zero]
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) := sum_comm
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
                K q ψ₁ ψ₂ * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) :=
            sum_congr rfl (fun ψ₁ _ => sum_comm)
        _ = _ := by simp only [sum_mul]
    rw [eq1]
    have hw1 : w r₁ * v r₂ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1 := by
      simp only [hw, hv]; rw [sum_mul_sum]
    rw [hw1, mul_sum]
    refine sum_le_sum (fun ψ₁ _ => ?_)
    rw [mul_sum]
    refine sum_le_sum (fun ψ₂ _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hWf _ _) (hVf _ _))
    have h1 := h55 r₁ r₂ ψ₁.1 ψ₂.1 ψ₁.2 ψ₂.2 (-(n : ℤ)) (by omega) N
    have hnat : (-(n : ℤ)).natAbs = n := by simp
    rw [hnat] at h1
    exact h1
  calc ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂
      ≤ ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, C * ρ * (w r₁ * v r₂) :=
        sum_le_sum (fun r₁ h1 => sum_le_sum (fun r₂ h2 => hbound r₁ h1 r₂ h2))
    _ = C * ρ * ((∑ r ∈ Icc 1 N, w r) * (∑ r ∈ Icc 1 N, v r)) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl (fun r₁ _ => ?_)
        rw [mul_sum]

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

end

-- Source LeanLab.ExceptionalSet.PrimeProductGallagher731
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open Real Finset MeasureTheory
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma2MVSplit (Wchi Wnorm mvW Schi T)
open Lemma3MVSplit (WnormTilde mvWtilde Ttilde)

/-- P0015 page 357 Lemma 4.2 and page 366 first display of section 7.
A uniform bound on short sums controls the norm of the Fourier sum
on each arc. The coefficients are arbitrary complex numbers. -/
private theorem gallagher_short_window731 {P X : ℝ} (hX : 16 ≤ X)
    (hP : 1 ≤ P) (hPX : P ^ 2 ≤ X) (r : ℕ) (hr : 1 ≤ r)
    (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ m ∈ range (⌊X⌋₊ + 1 + ⌊X / (2 * P)⌋₊),
      ‖win a (⌊X⌋₊ + 1) ⌊X / (2 * P)⌋₊ m‖ ≤ M * ((⌊X / (2 * P)⌋₊ : ℝ) + X / P)) :
    Real.sqrt (∫ η in (-(P / (r * X)))..(P / (r * X)),
      ‖∑ n ∈ range (⌊X⌋₊ + 1), a n * eC (η * n)‖ ^ 2) ≤
      10 * Real.pi * Real.sqrt X * M := by
  have hXp : 0 < X := by linarith
  have hPp : 0 < P := by linarith
  have h4P : 4 * P ≤ X := by
    by_cases h : P ≤ 4 <;> nlinarith
  set L : ℕ := ⌊X / (2 * P)⌋₊
  set N : ℕ := ⌊X⌋₊ + 1
  have hratio : 2 ≤ X / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hL : 0 < L := Nat.floor_pos.mpr (by linarith)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLle : (L : ℝ) ≤ X / (2 * P) := Nat.floor_le (by positivity)
  have hLlt : X / (2 * P) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hXL : X / P ≤ 4 * L := by
    rw [show X / P = 2 * (X / (2 * P)) by field_simp]
    linarith
  have hLX : (L : ℝ) ≤ X := by
    apply hLle.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcount : ((N + L : ℕ) : ℝ) ≤ 3 * X := by
    have hf := Nat.floor_le hXp.le
    dsimp [N]
    push_cast
    linarith
  have hnorm (m : ℕ) (hm : m ∈ range (N + L)) : ‖win a N L m‖ ≤ 5 * L * M :=
    (hw m hm).trans (by nlinarith [mul_le_mul_of_nonneg_left hXL hM])
  have hsum : ∑ m ∈ range (N + L), ‖win a N L m‖ ^ 2 ≤
      ((N + L : ℕ) : ℝ) * (5 * (L : ℝ) * M) ^ 2 := by
    calc
      _ ≤ ∑ _m ∈ range (N + L), (5 * (L : ℝ) * M) ^ 2 :=
        sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hnorm m hm) 2
      _ = _ := by simp
  have hradius : P / ((r : ℝ) * X) ≤ 1 / (2 * L) := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    calc
      _ ≤ P / X := div_le_div_of_nonneg_left hPp.le hXp (by nlinarith)
      _ ≤ _ := by
        rw [div_le_div_iff₀ hXp (by positivity)]
        have h := (le_div_iff₀ (show 0 < 2 * P by positivity)).mp hLle
        nlinarith
  have hsign : 0 ≤ P / ((r : ℝ) * X) := by positivity
  let f : ℝ → ℝ := fun η => ‖∑ n ∈ range N, a n * eC (η * n)‖ ^ 2
  have hf : Continuous f := by dsimp [f]; unfold eC; fun_prop
  have hf₀ (η : ℝ) : 0 ≤ f η := sq_nonneg _
  have he (n : ℕ) (η : ℝ) : LeanLab.PNTPort.LargeSieve.e (n * η) = eC (η * n) := by
    unfold LeanLab.PNTPort.LargeSieve.e eC
    congr 1
    push_cast
    ring
  have hg := LeanLab.PNTPort.Gallagher.gallagher a N L hL
  simp_rw [he] at hg
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∫ η in (-(1 / (2 * L) : ℝ))..(1 / (2 * L)), f η :=
      intervalIntegral.integral_mono_interval (neg_le_neg hradius) (by linarith) hradius
        (Filter.Eventually.of_forall hf₀) (hf.intervalIntegrable _ _)
    _ ≤ (Real.pi / (2 * L)) ^ 2 * (((N + L : ℕ) : ℝ) * (5 * (L : ℝ) * M) ^ 2) :=
      hg.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = (25 / 4 : ℝ) * Real.pi ^ 2 * ((N + L : ℕ) : ℝ) * M ^ 2 := by
      field_simp
      ring
    _ ≤ (25 / 4 : ℝ) * Real.pi ^ 2 * (3 * X) * M ^ 2 := by gcongr
    _ ≤ _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hXp.le]
      nlinarith [show 0 ≤ Real.pi ^ 2 * X * M ^ 2 by positivity]

open Classical in

/-- P0015 pages 357 and 361, displays 4.2 and 6.2 tilde. The short
sum coefficient is the prime weight, with the principal model
subtracted and the selected exceptional model added. The cutoff is
the one used in the first display on page 366. -/
private noncomputable def selectedShortCoefficient731 (P X β : ℝ) {r : ℕ}
    (χ : DirichletCharacter ℂ r) (q : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
    (if Nat.Prime n then (Real.log n : ℂ) * ψ (n : ZMod q) else 0) -
    (if ψ = 1 then 1 else 0) +
    (if q = r ∧ HEq ψ χ then (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) else 0)
  else 0

open Classical in

/-- P0015 page 361. Summing the coefficients of display 4.2 against the
Fourier phase gives the ordinary remainder plus the exceptional
correction at the selected character only. -/
private theorem selected_short_fourier731 (P X β η : ℝ) {r : ℕ}
    (χ : DirichletCharacter ℂ r) (q : ℕ) (ψ : DirichletCharacter ℂ q) :
    (∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ n * eC (η * n)) =
      Wchi P X ψ η - if q = r ∧ HEq ψ χ then Ttilde β P X η else 0 := by
  classical
  let S := Ioc ⌊P⌋₊ ⌊X⌋₊
  have hsub : S ⊆ range (⌊X⌋₊ + 1) :=
    fun n hn => mem_range.mpr (by have := (mem_Ioc.mp hn).2; omega)
  have hset := sum_subset hsub
    (f := fun n => selectedShortCoefficient731 P X β χ q ψ n * eC (η * n))
    (fun n _ h => by
      rw [selectedShortCoefficient731, if_neg (show n ∉ Ioc ⌊P⌋₊ ⌊X⌋₊ from h), zero_mul])
  rw [← hset]
  have hcut : (∑ n ∈ S, selectedShortCoefficient731 P X β χ q ψ n * eC (η * n)) =
      ∑ n ∈ S, ((if Nat.Prime n then (Real.log n : ℂ) * ψ (n : ZMod q) else 0) -
        (if ψ = 1 then 1 else 0) +
        (if q = r ∧ HEq ψ χ then (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) else 0)) * eC (η * n) := by
    apply sum_congr rfl
    intro n hn
    simp only [selectedShortCoefficient731, if_pos (show n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ from hn)]
  rw [hcut]
  by_cases h : q = r ∧ HEq ψ χ
  · simp only [if_pos h]
    by_cases hψ : ψ = 1 <;>
      simp [Wchi, Schi, T, Ttilde, S, hψ, sum_filter, sum_add_distrib, sum_sub_distrib,
        sub_mul, add_mul, ite_mul]
  · simp only [if_neg h]
    by_cases hψ : ψ = 1 <;>
      simp [Wchi, Schi, T, S, hψ, sum_filter, sum_add_distrib, sum_sub_distrib,
        sub_mul, ite_mul]

/-- P0015 page 366. Summing the Fourier norms of the adjusted coefficients
replaces one primitive character summand by its exceptional norm. -/
private theorem selected_remainder_sum731 {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive) {P X β : ℝ} (hP : 0 ≤ P)
    (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) :
    (∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
      Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
        ‖∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ.1 n * eC (η * n)‖ ^ 2)) =
      mvWtilde β P X χ := by
  classical
  have hrow (q : ℕ) (hq : q ∈ Icc 1 ⌊P⌋₊) :
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
        Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
          ‖∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ.1 n * eC (η * n)‖ ^ 2)) =
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, Wnorm P X ψ.1) +
        if q = r then WnormTilde β P X χ - Wnorm P X χ else 0 := by
    have hq1 := (mem_Icc.mp hq).1
    haveI : NeZero q := ⟨by omega⟩
    simp_rw [selected_short_fourier731]
    by_cases h : q = r
    · subst q
      have hu : (∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
          if ψ = ⟨χ, hp⟩ then WnormTilde β P X χ - Wnorm P X χ else 0) =
          WnormTilde β P X χ - Wnorm P X χ := by
        rw [finsum_eq_single _ ⟨χ, hp⟩ (fun ψ hs => by simp [hs])]
        simp
      rw [if_pos rfl, ← hu, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
      apply finsum_congr
      intro ψ
      by_cases hψ : ψ = ⟨χ, hp⟩
      · rcases hψ with rfl
        simp only [true_and, heq_iff_eq, eq_self, ite_true]
        change WnormTilde β P X χ = Wnorm P X χ + (WnormTilde β P X χ - Wnorm P X χ)
        abel
      · have hne : ψ.1 ≠ χ := fun h => hψ (Subtype.ext h)
        simp [hne, hψ, Wnorm]
    · simp [h, Wnorm]
  rw [sum_congr rfl hrow, sum_add_distrib, sum_ite_eq']
  have hrmem : r ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨hr, Nat.le_floor hrP⟩
  simp only [hrmem, if_true, mvWtilde, mvW]
  abel

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

end

-- Source LeanLab.ExceptionalSet.PrimeProductWeights731
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open Finset DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma2MVSplit (ramanujan rem66_cchi mv_lemma54_case1_character_sum838)
open Lemma3MV617Integral (excWeight crossWeight ramanujanInd tauInd crossWeight_of_tau tauInd_of_not_dvd)

private theorem ramanujanInd_eq_cchi {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (hrq : r ∣ q) (m : ℕ) :
    ramanujanInd χ q m = rem66_cchi (changeLevel hrq χ) (-(m : ℤ)) := by
  rw [ramanujanInd, dif_pos hrq, rem66_cchi]
  apply sum_congr rfl
  intro k _
  congr 2
  push_cast
  ring

/-- P0015 page 355 display 2.1 and page 358 display 5.2. The signed
Ramanujan sum at a natural frequency agrees with the existing one. -/
private theorem ramanujan_neg_nat731 (q m : ℕ) (hq : 0 < q) :
    ramanujan q (-(m : ℤ)) = LeanLab.Perelli1996.Ramanujan103.ramanujanSum q m := by
  have h (n : ℤ) : ramanujan q n = LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q n := by
    unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
    apply sum_congr rfl
    intro a _
    unfold eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  rw [h, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q _ hq]
  simp

/-- P0015 page 365 display 6.19. The squared exceptional Gauss
factor and the Ramanujan bound give the majorant for one coefficient. -/
private theorem excWeight_norm_le731 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) {q : ℕ} (hq : 0 < q) (hrq : r ∣ q) (m : ℕ) :
    ‖excWeight χ q m‖ ≤
      (r : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (m : ℤ) q).totient : ℝ)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have htau : ‖tauInd χ q‖ ^ 2 ≤ (r : ℝ) := by
    simpa only [tauInd, dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hrq, hq.ne'⟩)] using
      LeanLab.ExceptionalSet.Lu2010GaussBound.induced_gauss_norm_sq_le χ hχ hrq
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hg : Int.gcd (m : ℤ) q = Nat.gcd q m := by simp [Int.gcd, Nat.gcd_comm]
  rw [excWeight, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, ramanujan_neg_nat731 q m hq, hg]
  calc
    _ ≤ (r : ℝ) / (q.totient : ℝ) ^ 2 *
          ((q.totient : ℝ) / ((q / Nat.gcd q m).totient : ℝ)) := by
        gcongr
        exact LeanLab.Perelli1996.Ramanujan400.norm_ramanujanSum_le q m hq
    _ = _ := by
      have hqg : 0 < q / Nat.gcd q m := Nat.div_pos
        (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hq)
      have hφ' : 0 < ((q / Nat.gcd q m).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqg
      field_simp

/-- P0015 page 359 Lemma 5.4 and page 365 display 6.20. An individual mixed
coefficient vanishes when the frequency and primitive conductor share a
prime factor. For a squarefree modulus the prime is missing from the
quotient in Lemma 5.4. The Möbius factor handles the other moduli. -/
private theorem crossWeight_eq_zero731 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (m : ℕ) (hg : 1 < Int.gcd (m : ℤ) r) (q : ℕ) :
    crossWeight χ q m = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact crossWeight_of_tau χ m (Lemma3MV617Integral.tauInd_zero χ)
  by_cases hrq : r ∣ q
  · by_cases hsq : Squarefree q
    · letI : NeZero q := ⟨hq.ne'⟩
      have hgr : 1 < Nat.gcd m r := by simpa [Int.gcd] using hg
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgr.ne'
      have hpm := hpg.trans (Nat.gcd_dvd_left m r)
      have hpr := hpg.trans (Nat.gcd_dvd_right m r)
      have hpgq : p ∣ Nat.gcd q m := Nat.dvd_gcd (hpr.trans hrq) hpm
      have hnd : ¬ r ∣ q / Nat.gcd q m := by
        intro h
        have hpair := Nat.mul_dvd_mul hpgq (hpr.trans h)
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left q m)] at hpair
        exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp hpair
      have hcond : (changeLevel hrq χ).conductor = r := by
        rw [conductor_changeLevel]
        exact hχ
      have hz := mv_lemma54_case1_character_sum838 q (changeLevel hrq χ) hq (-(m : ℤ))
        (by simpa only [hcond, Int.natAbs_neg, Int.natAbs_natCast] using hnd)
      simp [crossWeight, ramanujanInd_eq_cchi χ hrq m, hz]
    · simp [crossWeight, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  · exact crossWeight_of_tau χ m (tauInd_of_not_dvd χ hrq)

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

end

-- Source LeanLab.ExceptionalSet.PrimeProductRemainder731
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open Finset MeasureTheory DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (Sp eC R1)
open Lemma2MVSplit (T Wchi Wnorm rem66_T_L2 rem66_cchi rem66_expand_62_character_sum838 rem66_tau_principal_character_sum838 rem66_wchi_primitive rem66_wchi_cont rem66_T_cont rem66_arc_decomp ramanujan mainWeight arcIntegral rem66_arcSum rem66_two_P_le rem66_wnorm_mono)
open Lemma3MVSplit (Ttilde WnormTilde mvWtilde)
open Lemma3MV617Integral (excWeight crossWeight ramanujanInd tauInd arcTt arcTTt)

private theorem induced_eq_iff_sigma {r q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (ξ : DirichletCharacter ℂ q) :
    (∃ hd : r ∣ q, ξ = changeLevel hd χ) ↔
      (⟨ξ.conductor, ξ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ := by
  constructor
  · rintro ⟨hd, rfl⟩
    have key (s : ℕ) (ψ : DirichletCharacter ℂ s) (hs : s ∣ q) : s = r →
        changeLevel hs ψ = changeLevel hd χ →
          (⟨s, ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ := by
      rintro rfl he
      rw [changeLevel_injective hd he]
    exact key _ _ _ (by rw [conductor_changeLevel]; exact hp)
      (changeLevel hd χ).changeLevel_primitiveCharacter
  · intro h
    have hs := congrArg Sigma.fst h
    change ξ.conductor = r at hs
    have hd : r ∣ q := hs ▸ ξ.conductor_dvd_level
    refine ⟨hd, ?_⟩
    have key (s : ℕ) (ψ : DirichletCharacter ℂ s) (hs : s ∣ q) :
        (⟨s, ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ →
          changeLevel hs ψ = changeLevel hd χ := by
      simp only [Sigma.mk.inj_iff]
      rintro ⟨rfl, hψ⟩
      rw [eq_of_heq hψ]
    exact ξ.changeLevel_primitiveCharacter.symm.trans (key _ _ _ h)

open Classical in

private noncomputable def exceptional_model {r : ℕ} (χ : DirichletCharacter ℂ r)
    (β P X : ℝ) (s : ℕ) (ψ : DirichletCharacter ℂ s) (η : ℝ) : ℂ :=
  if (⟨s, ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ then Ttilde β P X η else 0

open Classical in

private noncomputable def principal_model (P X : ℝ) (s : ℕ) (η : ℝ) : ℂ :=
  if s = 1 then T P X η else 0

private theorem continuous_Ttilde_model (β P X : ℝ) : Continuous (Ttilde β P X) := by
  unfold Ttilde eC
  fun_prop

private theorem exceptional_model_quotient {r q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (β P X : ℝ) (ξ : DirichletCharacter ℂ q) (η : ℝ) :
    exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η =
      if h : r ∣ q then if ξ = changeLevel h χ then Ttilde β P X η else 0 else 0 := by
  classical
  by_cases h : r ∣ q
  · by_cases hξ : ξ = changeLevel h χ
    · have hsel := (induced_eq_iff_sigma χ hp ξ).mp ⟨h, hξ⟩
      simp [exceptional_model, h, hξ, hsel]
    · have hsel : ¬ (⟨ξ.conductor, ξ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ :=
        fun he => let ⟨_, h'⟩ := (induced_eq_iff_sigma χ hp ξ).mpr he; hξ h'
      simp [exceptional_model, h, hξ, hsel]
  · have hsel : ¬ (⟨ξ.conductor, ξ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ :=
      fun he => let ⟨hrq, _⟩ := (induced_eq_iff_sigma χ hp ξ).mpr he; h hrq
    simp [exceptional_model, h, hsel]

private theorem principal_model_quotient {q : ℕ} [NeZero q] (P X : ℝ)
    (ξ : DirichletCharacter ℂ q) (η : ℝ) :
    principal_model P X ξ.conductor η = if ξ = 1 then T P X η else 0 := by
  classical
  by_cases h : ξ = 1
  · simp [principal_model, h, conductor_one]
  · have hc : ξ.conductor ≠ 1 := fun hc => h (ξ.eq_one_iff_conductor_eq_one.mpr hc)
    simp [principal_model, h, hc]

private theorem rem66_eC_ramanujan_one {q : ℕ} (n : ℤ) :
    rem66_cchi (1 : DirichletCharacter ℂ q) n = ramanujan q n := by
  rw [← Lemma2MVSplit.rem66_coprime_sum_character_sum838]
  unfold ramanujan
  apply sum_congr rfl
  intro a ha
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2), one_mul]

private theorem quadratic_inv {q : ℕ} (ξ : DirichletCharacter ℂ q) (h : ξ ^ 2 = 1) : ξ⁻¹ = ξ := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_two] using h

private theorem char_model_integral {r : ℕ} (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (hχ : χ ^ 2 = 1) (hr : r ≠ 1) (β P X : ℝ) (q n : ℕ) (hq : 0 < q) :
    let f := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-(P / (q * X)))..(P / (q * X)),
      characterArc731 q a f η * characterArc731 q a f η *
        eC (-(((a : ℝ) / q + η) * n))) =
      mainWeight q n * arcIntegral P X q n + excWeight χ q n * arcTt β P X q n +
        2 * crossWeight χ q n * arcTTt β P X q n := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  dsimp only
  set t := P / (q * X)
  have hT := rem66_T_cont P X
  have hE := continuous_Ttilde_model β P X
  have hf (ξ : DirichletCharacter ℂ q) : Continuous (fun η =>
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η) := by
    simp_rw [principal_model_quotient, exceptional_model_quotient χ hp]
    apply Continuous.add
    · split_ifs <;> fun_prop
    · split_ifs <;> fun_prop
  rw [character_arc_integral731 q n t _ _ hf hf]
  simp_rw [principal_model_quotient, exceptional_model_quotient χ hp]
  by_cases hd : r ∣ q
  · let ψ := changeLevel hd χ
    have hψ : ψ ^ 2 = 1 := by dsimp [ψ]; rw [← map_pow, hχ, map_one]
    have hψinv := quadratic_inv ψ hψ
    have hτ : tauInd χ q = rem66_cchi ψ 1 := by
      rw [tauInd, dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hd, hq.ne'⟩)]
      exact (Lemma2MVSplit.rem66_cchi_one_eq_gaussSum ψ).symm
    have hc : ramanujanInd χ q n = rem66_cchi ψ (-(n : ℤ)) := by
      rw [ramanujanInd, dif_pos hd, rem66_cchi]
      refine sum_congr rfl (fun a _ => ?_)
      congr 2
      push_cast
      ring
    have hne : ψ ≠ 1 := by
      intro he
      have hh : ψ.conductor = r := (conductor_changeLevel χ hd).trans hp
      rw [he, conductor_one] at hh
      exact hr hh.symm
    have J (ξ ω : DirichletCharacter ℂ q) :
        (∫ η in (-t)..t,
          ((if ξ = 1 then T P X η else 0) + (if ξ = ψ then Ttilde β P X η else 0)) *
          ((if ω = 1 then T P X η else 0) + (if ω = ψ then Ttilde β P X η else 0)) * eC (-(η * n))) =
          (if ξ = 1 then (if ω = 1 then arcIntegral P X q n else 0) +
            (if ω = ψ then arcTTt β P X q n else 0) else 0) +
          (if ξ = ψ then (if ω = 1 then arcTTt β P X q n else 0) +
            (if ω = ψ then arcTt β P X q n else 0) else 0) := by
      by_cases hξ : ξ = 1
      · subst ξ
        by_cases hω : ω = 1
        · subst ω
          simp [hne, Ne.symm hne, arcIntegral, t, pow_two]
        · by_cases hw : ω = ψ <;> simp [hω, hw, hne, Ne.symm hne, arcTTt, t]
      · by_cases hξ' : ξ = ψ
        · by_cases hω : ω = 1
          · subst ω
            simp [hξ, hξ', hne, Ne.symm hne, arcTTt, t, mul_comm (Ttilde β P X _)]
          · by_cases hw : ω = ψ <;> simp [hω, hw, hξ, hξ', hne, arcTt, t, pow_two]
        · simp [hξ, hξ']
    simp only [dif_pos hd, show changeLevel hd χ = ψ from rfl]
    simp_rw [J]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [hψinv, one_mul, mul_one, ← pow_two ψ, hψ, rem66_eC_ramanujan_one,
      rem66_tau_principal_character_sum838 q hq, mainWeight, excWeight, crossWeight, hτ, hc]
    push_cast
    ring
  · simp only [dif_neg hd, add_zero]
    rw [Lemma3MV617Integral.excWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ hd),
      Lemma3MV617Integral.crossWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ hd)]
    simp only [mul_zero, zero_mul, add_zero]
    have J (ξ ω : DirichletCharacter ℂ q) :
        (∫ η in (-t)..t, (if ξ = 1 then T P X η else 0) *
          (if ω = 1 then T P X η else 0) * eC (-(η * n))) =
          if ξ = 1 then if ω = 1 then arcIntegral P X q n else 0 else 0 := by
      by_cases hξ : ξ = 1 <;> by_cases hω : ω = 1 <;> simp [hξ, hω, arcIntegral, t, pow_two]
    simp_rw [J]
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [mul_one, rem66_eC_ramanujan_one, rem66_tau_principal_character_sum838 q hq, mainWeight]
    push_cast
    ring

private theorem continuous_exceptional_model {r : ℕ} (χ : DirichletCharacter ℂ r)
    (β P X : ℝ) (s : ℕ) (ψ : DirichletCharacter ℂ s) :
    Continuous (exceptional_model χ β P X s ψ) := by
  classical
  unfold exceptional_model
  have := continuous_Ttilde_model β P X
  split_ifs <;> fun_prop

private theorem continuous_principal_model (P X : ℝ) (s : ℕ) :
    Continuous (principal_model P X s) := by
  unfold principal_model
  have := rem66_T_cont P X
  split_ifs <;> fun_prop

open Classical in

private noncomputable def model_norm_weight {r : ℕ} (χ : DirichletCharacter ℂ r)
    (X : ℝ) (s : ℕ) (ψ : DirichletCharacter ℂ s) : ℝ :=
  (if s = 1 then Real.sqrt X else 0) +
    (if (⟨s, ψ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩ then Real.sqrt X else 0)

private noncomputable def remainder_norm_weight {r : ℕ} (χ : DirichletCharacter ℂ r)
    (β P X : ℝ) (s : ℕ) (ψ : DirichletCharacter ℂ s) : ℝ :=
  Real.sqrt (∫ η in (-(P / (s * X)))..(P / (s * X)),
    ‖Wchi P X ψ η - exceptional_model χ β P X s ψ η‖ ^ 2)

private theorem model_norm_le {r : ℕ} (χ : DirichletCharacter ℂ r)
    (hr : r ≠ 1) {β P X : ℝ} (hβ : β ≤ 1) (hP : 0 ≤ P) (hX : 0 < X)
    (hPX : 2 * P ≤ X) (q : ℕ) (hq : 1 ≤ q) (s : ℕ) (ψ : DirichletCharacter ℂ s) :
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖principal_model P X s η + exceptional_model χ β P X s ψ η‖ ^ 2) ≤
        model_norm_weight χ X s ψ := by
  classical
  let t := P / (q * X)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 2 := by
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hq' hX.le]
  by_cases hsel : (⟨s, ψ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩
  · have hs : s ≠ 1 := fun h => hr ((congrArg Sigma.fst hsel).symm.trans h)
    simpa only [model_norm_weight, exceptional_model, principal_model, if_pos hsel, if_neg hs, zero_add]
      using Real.sqrt_le_sqrt (norm_Ttilde_L2_arc731 β P X hβ hX.le ht ht')
  · by_cases hs : s = 1
    · simpa only [model_norm_weight, exceptional_model, principal_model, if_neg hsel, if_pos hs, add_zero]
        using Real.sqrt_le_sqrt (rem66_T_L2 P X q hq hP hX hPX)
    · simp [model_norm_weight, exceptional_model, principal_model, hsel, hs]

private theorem remainder_norm_le {r q : ℕ} (χ : DirichletCharacter ℂ r)
    {β P X : ℝ} (hP : 0 ≤ P) (hX : 0 < X) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P)
    (ξ : DirichletCharacter ℂ q) :
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η‖ ^ 2) ≤
        remainder_norm_weight χ β P X ξ.conductor ξ.primitiveCharacter := by
  letI : NeZero q := ⟨by omega⟩
  have hξ0 : 0 < ξ.conductor := Nat.pos_of_ne_zero ξ.conductor_ne_zero
  have hξq : ξ.conductor ≤ q := Nat.le_of_dvd (by omega) ξ.conductor_dvd_level
  have hξq' : (ξ.conductor : ℝ) ≤ q := by exact_mod_cast hξq
  have hden : 0 < (ξ.conductor : ℝ) * X := by positivity
  have hradius : P / (q * X) ≤ P / (ξ.conductor * X) :=
    div_le_div_of_nonneg_left hP hden (mul_le_mul_of_nonneg_right hξq' hX.le)
  have hrad₀ : 0 ≤ P / (q * X) := by positivity
  have hcont : Continuous (fun η =>
      ‖Wchi P X ξ.primitiveCharacter η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η‖ ^ 2) :=
    ((rem66_wchi_cont P X _).sub (continuous_exceptional_model _ _ _ _ _ _)).norm.pow _
  apply Real.sqrt_le_sqrt
  simp_rw [rem66_wchi_primitive P X hq hqP ξ]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hradius
    (Filter.Eventually.of_forall (fun _ => by positivity)) (hcont.intervalIntegrable _ _)

open Classical in

private theorem model_norm_sum {r : ℕ} (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive)
    {P X : ℝ} (hP : 1 ≤ P) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) :
    (∑ s ∈ Icc 1 ⌊P⌋₊, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      model_norm_weight χ X s ψ.1) = 2 * Real.sqrt X := by
  simp only [model_norm_weight, sum_add_distrib]
  have hone : 1 ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hP)⟩
  have hrmem : r ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨hr, Nat.le_floor hrP⟩
  have hp' (s : ℕ) : (∑ _ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      if s = 1 then Real.sqrt X else 0) = if s = 1 then Real.sqrt X else 0 := by
    by_cases hs : s = 1
    · subst s
      let I := {ψ : DirichletCharacter ℂ 1 // ψ.IsPrimitive}
      letI : Inhabited I := ⟨⟨1, isPrimitive_one_level_one⟩⟩
      letI : Unique I := Unique.mk' I
      have hc : Fintype.card I = 1 := Fintype.card_unique
      simp [show Fintype.card {ψ : DirichletCharacter ℂ 1 // ψ.IsPrimitive} = 1 from hc]
    · simp [hs]
  have he' (s : ℕ) : (∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      if (⟨s, ψ.1⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩ then Real.sqrt X else 0) =
        if s = r then Real.sqrt X else 0 := by
    by_cases hs : s = r
    · subst s
      have hσ (ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}) :
          (⟨r, ψ.1⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩ ↔ ψ = ⟨χ, hp⟩ := by
        constructor
        · intro he
          exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
        · rintro rfl
          rfl
      simp_rw [hσ, ite_true]
      simpa only [mem_univ, ite_true] using
        (sum_ite_eq' (b := fun _ => Real.sqrt X) univ (⟨χ, hp⟩ : {ψ // ψ.IsPrimitive}))
    · simp [Sigma.mk.inj_iff, hs]
  rw [sum_congr rfl (fun s _ => hp' s), sum_congr rfl (fun s _ => he' s), sum_ite_eq', sum_ite_eq']
  simp [hone, hrmem, two_mul]

open Classical in

private theorem remainder_norm_sum {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive)
    {β P X : ℝ} (hP : 0 ≤ P) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) :
    (∑ s ∈ Icc 1 ⌊P⌋₊, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      remainder_norm_weight χ β P X s ψ.1) = mvWtilde β P X χ := by
  rw [← selected_remainder_sum731 χ hp (β := β) (X := X) hP hr hrP]
  simp_rw [finsum_eq_sum_of_fintype, selected_short_fourier731, remainder_norm_weight,
    exceptional_model, Sigma.mk.inj_iff]

open Classical in

private noncomputable def character_arc_pair (q n : ℕ) (t : ℝ)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-t)..t,
    characterArc731 q a f η * characterArc731 q a g η * eC (-(((a : ℝ) / q + η) * n))

private theorem character_arc_add (q a : ℕ) (f g : DirichletCharacter ℂ q → ℝ → ℂ) (η : ℝ) :
    characterArc731 q a (f + g) η = characterArc731 q a f η + characterArc731 q a g η := by
  classical
  simp only [characterArc731, Pi.add_apply, mul_add, sum_add_distrib]

private theorem character_arc_cont (q a : ℕ) (f : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) : Continuous (characterArc731 q a f) := by
  classical
  unfold characterArc731
  fun_prop

private theorem character_arc_pair_sub (q n : ℕ) (t : ℝ)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) (hg : ∀ ξ, Continuous (g ξ)) :
    character_arc_pair q n t (f + g) (f + g) - character_arc_pair q n t f f =
      character_arc_pair q n t f g + character_arc_pair q n t g f + character_arc_pair q n t g g := by
  unfold character_arc_pair
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  let E (η : ℝ) := eC (-(((a : ℝ) / q + η) * n))
  let F := characterArc731 q a f
  let G := characterArc731 q a g
  have hF : Continuous F := character_arc_cont q a f hf
  have hG : Continuous G := character_arc_cont q a g hg
  have hE : Continuous E := by dsimp [E]; unfold eC; fun_prop
  simp_rw [character_arc_add]
  change (∫ η in (-t)..t, (F η + G η) * (F η + G η) * E η) -
      (∫ η in (-t)..t, F η * F η * E η) = _
  rw [intervalIntegral.integral_congr (fun η _ => show _ =
    (F η * F η * E η + F η * G η * E η + G η * F η * E η) + G η * G η * E η by ring)]
  have hi (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable u volume (-t) t :=
    hu.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
  dsimp [E, F, G]
  abel

private theorem character_arc_prime_model {r q : ℕ} (χ : DirichletCharacter ℂ r) (β P X : ℝ)
    (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (a : ℕ) (ha : a.Coprime q) (η : ℝ) :
    let f := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    let g := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    characterArc731 q a (f + g) η = Sp P X ((a : ℝ) / q + η) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  dsimp only
  have hf (ξ : DirichletCharacter ℂ q) :
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η +
        (Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η) =
          (if ξ = 1 then T P X η else 0) + Wchi P X ξ η := by
    rw [← principal_model_quotient]
    abel
  rw [rem66_expand_62_character_sum838 P X q hq hqP a ha η, finsum_eq_sum_of_fintype]
  simp_rw [characterArc731, Pi.add_apply, hf, mul_add, sum_add_distrib]
  have h0 : (∑ ξ : DirichletCharacter ℂ q,
      ξ (a : ZMod q) * rem66_cchi ξ⁻¹ 1 * (if ξ = 1 then T P X η else 0)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) * T P X η := by
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr ha), one_mul, rem66_tau_principal_character_sum838 q hq]
  rw [h0]
  ring

open Classical in

private theorem remainder_arc_pointwise {r q : ℕ} (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive)
    (hχ : χ ^ 2 = 1) (hr : r ≠ 1) (β P X : ℝ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (n : ℕ) :
    let f := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    let g := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    let t := P / (q * X)
    rem66_arcSum P X q n - (mainWeight q n * arcIntegral P X q n +
      excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n) =
      character_arc_pair q n t f g + character_arc_pair q n t g f + character_arc_pair q n t g g := by
  intro f g t
  have hcF (ξ : DirichletCharacter ℂ q) : Continuous (f ξ) :=
    (continuous_principal_model P X _).add (continuous_exceptional_model χ β P X _ _)
  have hcG (ξ : DirichletCharacter ℂ q) : Continuous (g ξ) :=
    (rem66_wchi_cont P X ξ).sub (continuous_exceptional_model χ β P X _ _)
  have hmodel : character_arc_pair q n t f f = _ :=
    char_model_integral χ hp hχ hr β P X q n hq
  have hsum : character_arc_pair q n t (f + g) (f + g) = rem66_arcSum P X q n := by
    unfold character_arc_pair rem66_arcSum
    refine sum_congr rfl (fun a ha => ?_)
    refine intervalIntegral.integral_congr (fun η _ => ?_)
    rw [show characterArc731 q a (f + g) η = Sp P X ((a : ℝ) / q + η) from
      character_arc_prime_model χ β P X hq hqP a (mem_filter.mp ha).2 η, pow_two]
  rw [← hsum, ← hmodel]
  exact character_arc_pair_sub q n t f g hcF hcG

set_option maxHeartbeats 700000 in

/-- P0015 pages 361 to 364, display 6.8 with the exceptional polynomial.
Separate the two model polynomials, apply Cauchy Schwarz on each arc
and group the two remainder characters using Lemma 5.5. -/
private theorem mv_64_tilde_remainder_proved731 (h55 : type_of% @Lemma2MVSplit.rem66_lemma55) :
    Lemma3MV617Integral.mv_64_tilde_remainder_input838 := by
  classical
  obtain ⟨C, hC, hgroup⟩ := weighted_character_group_bound731 h55
  refine fun _ _ => ⟨4 * C, by positivity, ?_⟩
  intro θ hθ hθ₁
  let δ := θ / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ < 1 / 100 := by dsimp [δ]; linarith
  have hθδ : 6 * δ = θ := by dsimp [δ]; ring
  obtain ⟨XA, hA⟩ := rem66_arc_decomp δ hδ hδ₁
  rw [hθδ] at hA
  refine ⟨(max XA 4) ^ θ, ?_⟩
  intro X hX hPX₀ r hr hrne hrP _ hrz χ β hp hχ _ _ hβ _ n hn _
  letI : NeZero r := hrz
  have hXB : max XA 4 ≤ X := by
    by_contra! h
    exact not_lt.mpr hPX₀ (Real.rpow_lt_rpow hX.le h hθ)
  have hXA := (le_max_left XA 4).trans hXB
  have hX4 := (le_max_right XA 4).trans hXB
  set P := X ^ θ
  have hP₁ : 1 ≤ P := Real.one_le_rpow (by linarith) hθ.le
  have hP : 0 ≤ P := zero_le_one.trans hP₁
  have hPX : 2 * P ≤ X := by
    have h := rem66_two_P_le δ X hδ hδ₁ hX4
    rwa [hθδ] at h
  set S := Icc 1 ⌊P⌋₊
  set W := mvWtilde β P X χ
  let ρ := (n : ℝ) / (n.totient : ℝ)
  let M := model_norm_weight χ X
  let H := remainder_norm_weight χ β P X
  have hM (s : ℕ) (ψ : DirichletCharacter ℂ s) : 0 ≤ M s ψ := by
    dsimp [M, model_norm_weight]
    split_ifs <;> positivity
  have hH (s : ℕ) (ψ : DirichletCharacter ℂ s) : 0 ≤ H s ψ := Real.sqrt_nonneg _
  have hMsum : (∑ s ∈ S, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive}, M s ψ.1) =
      2 * Real.sqrt X := model_norm_sum χ hp hP₁ hr hrP
  have hHsum : (∑ s ∈ S, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive}, H s ψ.1) = W :=
    remainder_norm_sum χ hp hP hr hrP
  let K (q : ℕ) (F G : (s : ℕ) → DirichletCharacter ℂ s → ℝ) :=
    ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
      (‖rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1‖ /
      (q.totient : ℝ) ^ 2) * F ξ.conductor ξ.primitiveCharacter * G ψ.conductor ψ.primitiveCharacter
  let A (q : ℕ) := mainWeight q n * arcIntegral P X q n +
    excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n
  have hterm (q : ℕ) (hq : q ∈ S) : ‖rem66_arcSum P X q n - A q‖ ≤ K q M H + K q H M + K q H H := by
    have hq1 := (mem_Icc.mp hq).1
    have hqP := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hP)
    set t := P / (q * X)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    let f (ξ : DirichletCharacter ℂ q) (η : ℝ) :=
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    let g (ξ : DirichletCharacter ℂ q) (η : ℝ) :=
      Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    have hf (ξ : DirichletCharacter ℂ q) : Continuous (f ξ) :=
      (continuous_principal_model P X _).add (continuous_exceptional_model χ β P X _ _)
    have hg (ξ : DirichletCharacter ℂ q) : Continuous (g ξ) :=
      (rem66_wchi_cont P X ξ).sub (continuous_exceptional_model χ β P X _ _)
    have hF (ξ : DirichletCharacter ℂ q) := model_norm_le χ hrne hβ.le hP hX hPX q hq1
      ξ.conductor ξ.primitiveCharacter
    have hG (ξ : DirichletCharacter ℂ q) := remainder_norm_le χ (β := β) hP hX hq1 hqP ξ
    have heq : rem66_arcSum P X q n - A q =
        character_arc_pair q n t f g + character_arc_pair q n t g f + character_arc_pair q n t g g :=
      remainder_arc_pointwise χ hp hχ hrne β P X hq1 hqP n
    rw [heq]
    exact norm_add₃_le.trans (add_le_add (add_le_add
      (norm_character_arc_integral731 q n ht f g hf hg _ _ hF hG)
      (norm_character_arc_integral731 q n ht g f hg hf _ _ hG hF))
      (norm_character_arc_integral731 q n ht g g hg hg _ _ hG hG))
  have h1 := hgroup ⌊P⌋₊ n hn M H hM hH
  have h2 := hgroup ⌊P⌋₊ n hn H M hH hM
  have h3 := hgroup ⌊P⌋₊ n hn H H hH hH
  rw [hMsum, hHsum] at h1 h2
  rw [hHsum] at h3
  change ‖R1 P X (n : ℤ) - ∑ q ∈ S, A q‖ ≤ 4 * C * ρ * (W * Real.sqrt X + W ^ 2)
  rw [hA X hXA n, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, sum_add_distrib]
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have h := mul_nonneg (mul_nonneg hC.le hρ) (sq_nonneg W)
  nlinarith only [h]

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

end

-- Source LeanLab.ExceptionalSet.UpJ200.Decomp527a
section
namespace LeanLab.ExceptionalSet
export BrudernPerelli1998 (F)
end LeanLab.ExceptionalSet
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset
open LeanLab.ExceptionalSet.Supply465
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a

open LeanLab.PNTPort.DirichletZF

open LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-- P0082 page 363 case ii a. The coprime conductor ratio is uniformly
small for selected nonprincipal conductors at sufficiently large cutoffs. -/
private theorem selected_totient_small652 (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∃ P₀ : ℝ, 2 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ r : ℕ,
      SelectedRealZero a P r → r = 1 ∨ (r : ℝ) / (Nat.totient r : ℝ) ^ 2 ≤ η := by
  exact LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_coprime_totient_small_of_cutoff a η ha hη

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset
open LeanLab.ExceptionalSet.Supply465
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset
open LeanLab.ExceptionalSet.Supply465
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Filter Topology
open LeanLab.ExceptionalSet.U1539 (calE)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a

end

-- Source LeanLab.ExceptionalSet.UpJ200.SplitBPLemma3Coprime
section
namespace LeanLab.ExceptionalSet.UpJ200.SplitBPLemma3Coprime
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)

/-- Partial products of the factor of `𝔖~` are at most `m / φ(m)`. -/
private theorem partial_le (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (s : Finset Nat.Primes) :
    0 ≤ ∏ p ∈ s, (if (p : ℕ) ∣ r then (1 : ℝ)
      else if (((p : ℕ) : ℤ) ∣ (m : ℤ)) then 1 + 1 / (((p : ℕ) : ℝ) - 1)
      else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) ∧
    ∏ p ∈ s, (if (p : ℕ) ∣ r then (1 : ℝ)
      else if (((p : ℕ) : ℤ) ∣ (m : ℤ)) then 1 + 1 / (((p : ℕ) : ℝ) - 1)
      else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) ≤ (m : ℝ) / (m.totient : ℝ) := by
  classical
  set g : Nat.Primes → ℝ := fun p => if (p : ℕ) ∣ r then (1 : ℝ)
      else if (((p : ℕ) : ℤ) ∣ (m : ℤ)) then 1 + 1 / (((p : ℕ) : ℝ) - 1)
      else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 with hg
  set f : Nat.Primes → ℝ := fun p => if (p : ℕ) ∣ m then (p : ℝ) / ((p : ℝ) - 1) else 1
    with hf
  have hfac : ∀ p : Nat.Primes, 0 ≤ g p ∧ g p ≤ f p ∧ 1 ≤ f p := by
    intro p
    have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hinv : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one hpos]; exact hp1
    have hinv0 : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
    have hsq : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hsq0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    have hpq : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
      field_simp; ring
    have hdvd : (((p : ℕ) : ℤ) ∣ (m : ℤ)) ↔ (p : ℕ) ∣ m := Int.natCast_dvd_natCast
    simp only [hg, hf, hdvd]
    split_ifs <;> constructor <;> (try constructor) <;> (try rw [hpq]) <;> linarith
  refine ⟨Finset.prod_nonneg (fun p _ => (hfac p).1), ?_⟩
  set S0 : Finset Nat.Primes := m.primeFactors.subtype Nat.Prime with hS0
  have hS0f : ∀ p : Nat.Primes, p ∉ S0 → f p = 1 := by
    intro p hp
    have : ¬ (p : ℕ) ∣ m := by
      intro hd; apply hp
      rw [hS0]
      exact (Finset.mem_subtype (p := Nat.Prime) (s := m.primeFactors)
        (a := (p : Subtype Nat.Prime))).mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, by omega⟩)
    simp [hf, this]
  have htf : ∏' p : Nat.Primes, f p = (m : ℝ) / (m.totient : ℝ) :=
    (LeanLab.ExceptionalSet.UpJ200.Prep1121SingSeries.leaf_prod_primeFactors_ratio m hm).2
  have htS : ∏' p : Nat.Primes, f p = ∏ p ∈ S0, f p := tprod_eq_prod hS0f
  calc ∏ p ∈ s, g p ≤ ∏ p ∈ s, f p :=
        Finset.prod_le_prod₀ (fun p _ => (hfac p).1) (fun p _ => (hfac p).2.1)
    _ ≤ ∏ p ∈ s ∪ S0, f p :=
        Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
          (fun p _ => by linarith [(hfac p).2.2]) (fun p _ _ => (hfac p).2.2)
    _ = ∏ p ∈ S0, f p :=
        (Finset.prod_subset Finset.subset_union_right (fun p _ hp => hS0f p hp)).symm
    _ = (m : ℝ) / (m.totient : ℝ) := by rw [← htS, htf]

end LeanLab.ExceptionalSet.UpJ200.SplitBPLemma3Coprime

end

-- Source LeanLab.ExceptionalSet.UpJ200.CaseIIaFromLemma3
section
namespace LeanLab.ExceptionalSet.UpJ200.CaseIIaFromLemma3
open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries SingSeriesLowerHyp combine_ii_a)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde singFactor Itilde_abs_le)

/-- P0082 page 359 display 12 and page 363 case ii a: for `(m, r~) = 1`,
`|𝔖~(m)| ≤ (r~ / φ(r~)²) (m / φ(m))`, for the real form `twistedSing` of display 12.
PROVED, from `SplitBPLemma3Coprime.partial_le`. -/
private theorem twistedSing_abs_le_coprime {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (m : ℤ)
    (hm : 1 ≤ m) (hg : Int.gcd m r = 1) :
    |twistedSing χ m| ≤
      ((r : ℝ) / (r.totient : ℝ) ^ 2) * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) := by
  classical
  have hmn : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hm1 : 1 ≤ m.toNat := by omega
  set G : Nat.Primes → ℝ := fun p => if (p : ℕ) ∣ r then (1 : ℝ) else singFactor m p with hG
  have hGm : G = fun p : Nat.Primes => if (p : ℕ) ∣ r then (1 : ℝ)
      else if (((p : ℕ) : ℤ) ∣ ((m.toNat : ℕ) : ℤ)) then 1 + 1 / (((p : ℕ) : ℝ) - 1)
      else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by
    rw [hmn, hG]
    funext p
    simp only [singFactor]
  have hT : 0 ≤ ∏' p, G p ∧ ∏' p, G p ≤ (m.toNat : ℝ) / (m.toNat.totient : ℝ) := by
    by_cases hmul : Multipliable G
    · have hlim := hmul.hasProd
      have hpl := fun s => SplitBPLemma3Coprime.partial_le m.toNat hm1 r s
      rw [← hGm] at hpl
      exact ⟨ge_of_tendsto' hlim (fun s => (hpl s).1), le_of_tendsto' hlim (fun s => (hpl s).2)⟩
    · rw [tprod_eq_one_of_not_multipliable hmul]
      refine ⟨zero_le_one, ?_⟩
      have hφ : 0 < (m.toNat.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [one_le_div hφ]; exact_mod_cast Nat.totient_le _
  have hφr : 0 < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hχ1 : |(χ (-1)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hμ : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := r)
    exact_mod_cast this
  have hA : 0 ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 := by positivity
  unfold twistedSing
  rw [← hG, hg, Nat.div_one]
  have hq : (r : ℝ) / ((r.totient : ℝ) * (r.totient : ℝ)) = (r : ℝ) / (r.totient : ℝ) ^ 2 := by
    ring
  rw [hq, abs_mul, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hT.1]
  calc |(χ (-1)).re| * |(ArithmeticFunction.moebius r : ℝ)| * ((r : ℝ) / (r.totient : ℝ) ^ 2) *
        ∏' p, G p ≤ 1 * 1 * ((r : ℝ) / (r.totient : ℝ) ^ 2) * ∏' p, G p := by
        have h1 := mul_le_mul hχ1 hμ (abs_nonneg _) zero_le_one
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hA) hT.1
    _ ≤ 1 * 1 * ((r : ℝ) / (r.totient : ℝ) ^ 2) *
        ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left hT.2 (by positivity)
    _ = _ := by ring

end LeanLab.ExceptionalSet.UpJ200.CaseIIaFromLemma3

end

-- Source LeanLab.ExceptionalSet.Wire1122Lemma55
section
namespace LeanLab.ExceptionalSet.Wire1122Lemma55
open LeanLab.ExceptionalSet.BrudernPerelli1998 (Theorem1)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (rem66_lemma55 lemma55_of_leaves lem55_termwise_split lem55_prod_combine)

/-- P0015 Lemma 5.5, display 5.4 page 360, the exact type of the leaf `rem66_lemma55`, PROVED
from the four proved steps of its proof on pages 360 and 361. -/
private theorem rem66_lemma55_proved : type_of% @rem66_lemma55 := by
  exact LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.rem66_lemma55

end LeanLab.ExceptionalSet.Wire1122Lemma55

end

-- Source LeanLab.ExceptionalSet.UpJ200.Lemma3MVItildeEval
section
namespace LeanLab.ExceptionalSet.UpJ200.Lemma3MVItildeEval
open Real Finset
open LeanLab.ExceptionalSet.U1539 (eC)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (Itilde)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (Ttilde)

/-- `∫_0^1 e(kx) dx = [k = 0]` for integers `k`. -/
private theorem integral_eC_int' (k : ℤ) :
    ∫ x in (0 : ℝ)..1, eC (k * x) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, Complex.I_ne_zero, hk']
    have e : ∀ x : ℝ, eC (k * x) = Complex.exp ((2 * π * Complex.I * k) * x) := by
      intro x; unfold eC; push_cast; ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * π * Complex.I * k) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * π * Complex.I * k) * ((1 : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

private theorem eC_continuous' : Continuous eC := by unfold eC; fun_prop

/-- The coefficient `k^{β̃-1}` of `T̃`. -/
private noncomputable abbrev cf (β : ℝ) (n : ℕ) : ℂ := (((n : ℝ) ^ (β - 1) : ℝ) : ℂ)

/-- Pointwise expansion of `T̃(η)² e(-mη)` as a double sum. -/
private theorem Ttilde_sq_expand (β P X η : ℝ) (m : ℤ) :
    Ttilde β P X η ^ 2 * eC (-(η * m)) =
      ∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, ∑ l ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
        cf β k * cf β l * eC ((((k : ℤ) + l - m : ℤ) : ℝ) * η) := by
  unfold Ttilde
  rw [neg_sq, sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_mul]
  refine sum_congr rfl (fun l _ => ?_)
  unfold eC
  rw [show cf β k * Complex.exp (2 * ↑π * Complex.I * ↑(η * (k : ℝ))) *
      (cf β l * Complex.exp (2 * ↑π * Complex.I * ↑(η * (l : ℝ)))) *
      Complex.exp (2 * ↑π * Complex.I * ↑(-(η * (m : ℝ)))) =
      cf β k * cf β l * (Complex.exp (2 * ↑π * Complex.I * ↑(η * (k : ℝ))) *
      Complex.exp (2 * ↑π * Complex.I * ↑(η * (l : ℝ))) *
      Complex.exp (2 * ↑π * Complex.I * ↑(-(η * (m : ℝ))))) by ring]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- The integral of the double sum keeps the pairs `k + l = m`. -/
private theorem integral_Ttilde_sq (β P X : ℝ) (m : ℤ) :
    (∫ η in (0 : ℝ)..1, Ttilde β P X η ^ 2 * eC (-(η * m))) =
      ∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, ∑ l ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
        cf β k * cf β l * (if ((k : ℤ) + l - m : ℤ) = 0 then 1 else 0) := by
  simp_rw [Ttilde_sq_expand]
  have ht : ∀ (c : ℂ) (j : ℤ),
      IntervalIntegrable (fun x : ℝ => c * eC (j * x)) MeasureTheory.volume 0 1 := fun c j =>
    (continuous_const.mul (eC_continuous'.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi : ∀ k : ℕ, IntervalIntegrable (fun x : ℝ => ∑ l ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
      cf β k * cf β l * eC ((((k : ℤ) + l - m : ℤ) : ℝ) * x)) MeasureTheory.volume 0 1 := by
    intro k
    exact (continuous_finsetSum _ fun l _ => continuous_const.mul (eC_continuous'.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun k _ => hi k)]
  refine sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun l _ => ht _ _)]
  refine sum_congr rfl (fun l _ => ?_)
  rw [intervalIntegral.integral_const_mul, integral_eC_int']

/-- PROVED: P0015 page 365, `Ĩ(n) = Σ_{P<k<n-P} (k(n-k))^{β̃-1}`, the integral form of page 364
evaluated by orthogonality. Exactly the type of `Lemma3MV617Split.mv_Itilde_eval`. -/
private theorem mv_Itilde_eval_proved : ∀ β P X : ℝ, 0 ≤ P → ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X →
    (∫ η in (0 : ℝ)..1, Ttilde β P X η ^ 2 * eC (-(η * m))) = ((Itilde β P m : ℝ) : ℂ) := by
  intro β P X hP m hm hmX
  rw [integral_Ttilde_sq]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_product' (f := fun (k l : ℕ) => if ((k : ℤ) + l - m : ℤ) = 0 then cf β k * cf β l
    else 0), ← Finset.sum_filter]
  unfold Itilde
  push_cast
  have hX0 : (0 : ℝ) ≤ X := le_trans (by exact_mod_cast (show (0 : ℤ) ≤ m by omega)) hmX
  have memS : ∀ n : ℕ, n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ ↔ P < n ∧ (n : ℝ) ≤ X := by
    intro n
    rw [Finset.mem_Ioc, Nat.floor_lt hP, Nat.le_floor_iff hX0]
  refine Finset.sum_nbij' (fun p => (p.1 : ℤ)) (fun k => (k.toNat, (m - k).toNat)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, memS] at hp
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
    have e : (p.2 : ℤ) = m - p.1 := by omega
    have e' : ((p.2 : ℕ) : ℝ) = (m : ℝ) - (p.1 : ℝ) := by exact_mod_cast e
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : (0 : ℝ) < p.1 := lt_of_le_of_lt hP h1
      exact_mod_cast this
    · have : (0 : ℝ) < p.2 := lt_of_le_of_lt hP h3
      have : (0 : ℝ) < (m : ℝ) - (p.1 : ℝ) := e' ▸ this
      have : ((p.1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · push_cast; exact h1
    · push_cast; linarith
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hk
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
    simp only [Finset.mem_filter, Finset.mem_product, memS]
    have ek : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have el : (((m - k).toNat : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
      have : (((m - k).toNat : ℕ) : ℤ) = m - k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hk1 : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2.le
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1.le
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [ek]; exact h3
    · rw [ek]; linarith
    · rw [el]; linarith
    · rw [el]; linarith
    · omega
  · intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨_, h5⟩ := hp
    have e : (p.2 : ℤ) = m - p.1 := by omega
    ext
    · simp
    · simp only [Int.toNat_natCast]
      omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hk
    exact Int.toNat_of_nonneg (by omega)
  · intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hpS, h5⟩ := hp
    have e : (p.2 : ℤ) = m - p.1 := by omega
    have e' : ((p.2 : ℕ) : ℝ) = (m : ℝ) - (p.1 : ℝ) := by exact_mod_cast e
    unfold cf
    have hm0 : (0 : ℝ) ≤ (m : ℝ) - (p.1 : ℝ) := by rw [← e']; exact Nat.cast_nonneg _
    rw [e', Int.cast_natCast, ← Complex.ofReal_mul, ← Real.mul_rpow (Nat.cast_nonneg _) hm0]

end LeanLab.ExceptionalSet.UpJ200.Lemma3MVItildeEval

end

-- Source LeanLab.ExceptionalSet.BPLemma3From71
section
namespace LeanLab.ExceptionalSet.UpJ200.BPLemma3From71
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open Decomp527a (divisorError)
open Decomp559b (SelectedRealZero)
open DQLeafCoprimeSelected (singSeries)
open DQDisplay21P0082 (twistedSing Itilde)
open DQLeafAbsentSelected (singularSeries)
open Lemma2MVSplit (T mainWeight arcIntegral ramanujan mv_arc_main_611 mv_singular_series_616 norm_sum_sub_tsum_le mainWeight_zero)
open Lemma3MVSplit (Ttilde mvWtilde)
open Lemma3MV617Integral

/-- Real arithmetic for the assembly of P0015 page 365 display 6.17 tilde: five error
contributions with coefficients at most `K` are collected under one constant. PROVED. -/
private lemma arith_collect (K c1 cE cd1 cd2 cv d1 d2 v w E : ℝ)
    (h1 : c1 ≤ K) (hE : cE ≤ K) (hd1 : cd1 ≤ K) (hd2 : cd2 ≤ K) (hv : cv ≤ K)
    (hd1' : 0 ≤ d1) (hd2' : 0 ≤ d2) (hv' : 0 ≤ v) (hw' : 0 ≤ w) (hE' : 0 ≤ E) :
    c1 * w + cE * E + cd1 * d1 + cd2 * d2 + cv * v ≤
      K * (d1 + d2) + K * v + K * w + K * E := by
  nlinarith [mul_le_mul_of_nonneg_right h1 hw', mul_le_mul_of_nonneg_right hE hE',
    mul_le_mul_of_nonneg_right hd1 hd1', mul_le_mul_of_nonneg_right hd2 hd2',
    mul_le_mul_of_nonneg_right hv hv']

set_option maxHeartbeats 1000000 in

/-- Step A. P0015 pages 363 to 365, display 6.17 tilde, with the ordinary truncation errors of
displays 6.13 and 6.14 kept as the explicit term `C X^{1+θ/6} / X^θ`, which is MV's
`X^{1+δ} P⁻¹` with `P = X^θ` and `δ = θ/6`. The finite sum form of `Ĩ(n)` from the foot of
page 365 is used. CONDITIONAL ON the major arc remainder of display 6.8 and the cross series
estimate of display 6.20, supplied as explicit inputs; both are proved elsewhere in the lab and
are wired in `expansion_with_mv_error_proved`. The proof body is the one of
`NearZeroIntegral728.integral_from_bounds728` with its absorption input replaced by the proved
bounds `Lemma2MVSplit.mv_truncation_613` and `Lemma2MVSplit.mv_tail_614`. -/
private theorem expansion_with_mv_error
    (hRemainder : Lemma3MV617Integral.mv_64_tilde_remainder_input838)
    (hCrossSeries : Lemma3MV617Integral.mv_620_input838) :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        |(R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m)| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) +
          C * (X ^ (1 + θ / 6) / X ^ θ) := by
  intro a ha
  obtain ⟨C1, hC1, h1⟩ := hRemainder a ha
  obtain ⟨C2, hC2, h2⟩ := mv_arc_main_611
  obtain ⟨C3, hC3, h3⟩ := Lemma2MVSplit.mv_truncation_613
  obtain ⟨C4, hC4, h4⟩ := Lemma2MVSplit.mv_tail_614
  obtain ⟨C5, hC5, h5⟩ := mv_610_tilde_sq
  obtain ⟨C6, hC6, h6⟩ := mv_610_tilde_cross
  obtain ⟨Cw, hCw, hw⟩ := mv_619_weights
  obtain ⟨C7, hC7, h7⟩ := hCrossSeries
  have hp23 := mul_pos hC2 hC3
  have hp5w := mul_pos hC5 hCw
  have hp6w := mul_pos hC6 hCw
  have hK1 : C1 ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by nlinarith
  have hK2 : C2 * C3 + C4 ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by nlinarith
  have hK3 : (C5 + 2 * C6) * Cw ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by
    nlinarith
  have hK4 : 3 * Cw ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by nlinarith
  have hK5 : 2 * C7 ≤ C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 := by nlinarith
  refine ⟨C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7, by positivity,
    fun θ hθ hθ1 => ?_⟩
  obtain ⟨PA, hPA⟩ := h1 θ hθ hθ1
  obtain ⟨X2, hX2⟩ := h2 (θ / 6) (by positivity) (by linarith)
  obtain ⟨X3, hX3⟩ := h3 (θ / 6) (by positivity) (by linarith)
  obtain ⟨X4, hX4⟩ := h4 (θ / 6) (by positivity) (by linarith)
  have h6θ : 6 * (θ / 6) = θ := by ring
  simp only [h6θ] at hX2 hX3 hX4
  obtain ⟨X5, hX5⟩ := h5 θ hθ hθ1
  obtain ⟨X6, hX6⟩ := h6 θ hθ hθ1
  set Xm := max (max (max X2 X5) (max X6 1)) (max X3 X4) with hXm
  refine ⟨max PA (Xm ^ θ), ?_⟩
  intro X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL m hm hmX hev
  have hPA' : PA ≤ X ^ θ := le_trans (le_max_left _ _) hPX
  have hXm1 : 1 ≤ Xm :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hXmX : Xm ≤ X :=
    (Real.rpow_le_rpow_iff (by linarith) hX.le hθ).mp (le_trans (le_max_right _ _) hPX)
  have hX2' : X2 ≤ X :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hXmX
  have hX5' : X5 ≤ X :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hXmX
  have hX6' : X6 ≤ X :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hXmX
  have hX3' : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hXmX
  have hX4' : X4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hXmX
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ m)
  have hn : 1 ≤ n := by exact_mod_cast hm
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast hmX
  have hevn : Even n := by exact_mod_cast hev
  have e1 : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
  have e2 : (n : ℤ).toNat = n := Int.toNat_natCast n
  have hI0 := Lemma3MVItildeEval.mv_Itilde_eval_proved β (X ^ θ) X (Real.rpow_nonneg hX.le θ)
    (n : ℤ) hm hmX
  rw [e1] at hI0
  have hIre : (ItildeInt β (X ^ θ) X n).re = Itilde β (X ^ θ) (n : ℤ) := by
    have : ItildeInt β (X ^ θ) X n = ((Itilde β (X ^ θ) (n : ℤ) : ℝ) : ℂ) := hI0
    rw [this, Complex.ofReal_re]
  rw [← hIre, e2, e1]
  -- notation
  set P := X ^ θ with hPdef
  have hP0 : 0 ≤ P := Real.rpow_nonneg hX.le θ
  set s := Icc 1 ⌊P⌋₊ with hs
  set M := (n : ℝ) / (n.totient : ℝ) with hMdef
  set Wt := mvWtilde β P X χ
  set I := ItildeInt β P X n with hIdef
  set J := Jtilde β P X n with hJdef
  set tS := twistedSing χ (n : ℤ) with htS
  set E := X ^ (1 + θ / 6) / P with hEdef
  have hE0 : 0 ≤ E := div_nonneg (Real.rpow_nonneg hX.le _) hP0
  set D1 := (r : ℝ) / P * ∑ q ∈ s.filter (fun q => r ∣ q),
    (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) with hD1
  set D2 := (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
    1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0) with hD2
  have hD : divisorError r P (n : ℤ) = D1 + D2 := rfl
  have hD1n : 0 ≤ D1 := by
    apply mul_nonneg (by positivity)
    exact sum_nonneg (fun q _ => by positivity)
  have hD2n : 0 ≤ D2 := by
    apply mul_nonneg (by positivity)
    exact tsum_nonneg (fun q => by split_ifs <;> positivity)
  have hM0 : 0 ≤ M := by positivity
  -- the pieces
  have hT1 := hPA X hX hPA' r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL n hn hnX
  have hTr : (X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q ≤ C3 * E := hX3 X hX3' n hn hnX
  have hTl : (n : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤ C4 * E :=
    hX4 X hX4' n hn hnX
  obtain ⟨h618I, h618J⟩ := mv_618_tilde β P X hβ2.le hX.le n
  obtain ⟨hsE, hhE⟩ := @NearZeroSeries728.exceptional_series728 r hNZ χ hprim hsq n hn
  obtain ⟨hsK, hK7⟩ := h7 r hNZ χ hprim hsq hne n hn
  have hwq := hw r hNZ χ hprim hsq
  have hqP : ∀ q ∈ s, 1 ≤ q ∧ (q : ℝ) ≤ P := fun q hq =>
    ⟨(mem_Icc.mp hq).1, le_trans (by exact_mod_cast (mem_Icc.mp hq).2) (Nat.floor_le hP0)⟩
  have hEz : ∀ q, ¬ r ∣ q → excWeight χ q n = 0 :=
    fun q h => excWeight_of_tau χ n (tauInd_of_not_dvd χ h)
  have hKz : ∀ q, ¬ r ∣ q → crossWeight χ q n = 0 :=
    fun q h => crossWeight_of_tau χ n (tauInd_of_not_dvd χ h)
  have hE0' : excWeight χ 0 n = 0 := excWeight_of_tau χ n (tauInd_zero χ)
  have hK0 : crossWeight χ 0 n = 0 := crossWeight_of_tau χ n (tauInd_zero χ)
  have hEb : ∀ q, 1 ≤ q → r ∣ q → ‖excWeight χ q n‖ ≤
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) :=
    fun q hq hrq => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hwq q n hq hrq hn)
  have hKb : ∀ q, 1 ≤ q → r ∣ q → ‖crossWeight χ q n‖ ≤
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) :=
    fun q hq hrq => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hwq q n hq hrq hn)
  -- T2
  have hT2 : ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ ≤
      C2 * ((X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q) := by
    calc ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖
        ≤ ∑ q ∈ s, ‖mainWeight q n‖ * (C2 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hX2 X hX2' q (hqP q hq).1 (hqP q hq).2 n hn hnX) (norm_nonneg _)
      _ = C2 * ((X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q) := by
          rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  -- T3
  have hT3 : ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ ≤
      (n : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
    obtain ⟨hsum, hhas⟩ := mv_singular_series_616 n hn
    have ht := norm_sum_sub_tsum_le hsum hhas s
    have hcongr : ∑' q : ℕ, (if q ∈ s then 0 else ‖mainWeight q n‖) =
        ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
      refine tsum_congr (fun q => ?_)
      by_cases hq0 : q = 0
      · subst hq0; simp [mainWeight_zero]
      · have hiff : q ∈ s ↔ ¬ P < (q : ℝ) := by
          rw [hs, mem_Icc, not_lt]
          constructor
          · rintro ⟨_, h⟩; exact le_trans (by exact_mod_cast h) (Nat.floor_le hP0)
          · intro h; exact ⟨by omega, Nat.le_floor h⟩
        by_cases hq : q ∈ s
        · simp [hq, hiff.mp hq]
        · have : P < (q : ℝ) := by by_contra h; exact hq (hiff.mpr h)
          simp [hq, this]
    rw [hcongr] at ht
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  -- T4 and T6
  have hT4 : ‖∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I)‖ ≤
      C5 * ((X / P) * ∑ q ∈ s, ‖excWeight χ q n‖ * q) := by
    calc _ ≤ ∑ q ∈ s, ‖excWeight χ q n‖ * (C5 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hX5 X hX5' β hβ2.le q (hqP q hq).1 (hqP q hq).2 n hn hnX) (norm_nonneg _)
      _ = _ := by rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  have hT6 : ‖2 * ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J)‖ ≤
      2 * C6 * ((X / P) * ∑ q ∈ s, ‖crossWeight χ q n‖ * q) := by
    rw [norm_mul, Complex.norm_ofNat, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc _ ≤ ∑ q ∈ s, ‖crossWeight χ q n‖ * (C6 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hX6 X hX6' β hβ2.le q (hqP q hq).1 (hqP q hq).2 n hn hnX) (norm_nonneg _)
      _ = _ := by rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  have hEfin : (X / P) * ∑ q ∈ s, ‖excWeight χ q n‖ * q ≤ Cw * X * D1 :=
    fin_weight_le (fun q => ‖excWeight χ q n‖) r P X hP0 hX.le n Cw
      (fun q _ h => by simp [hEz q h]) (fun q hq h => hEb q (hqP q hq).1 h)
  have hKfin : (X / P) * ∑ q ∈ s, ‖crossWeight χ q n‖ * q ≤ Cw * X * D1 :=
    fin_weight_le (fun q => ‖crossWeight χ q n‖) r P X hP0 hX.le n Cw
      (fun q _ h => by simp [hKz q h]) (fun q hq h => hKb q (hqP q hq).1 h)
  -- T5
  have hT5 : ‖I * ((∑ q ∈ s, excWeight χ q n) - ((tS : ℝ) : ℂ))‖ ≤ X * (Cw * D2) := by
    rw [norm_mul]
    have ht := norm_sum_sub_tsum_le hsE hhE s
    have ht2 := tail_weight_le (fun q => excWeight χ q n) r P hP0 n hn Cw hCw.le hE0' hEz hEb hsE
    exact mul_le_mul h618I (ht.trans ht2) (norm_nonneg _) hX.le
  -- T7
  have hT7 : ‖2 * J * ∑ q ∈ s, crossWeight χ q n‖ ≤
      2 * X * (C7 * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M + Cw * D2) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hK := hsK.of_norm.hasSum
    have ht := norm_sum_sub_tsum_le hsK hK s
    have ht2 := tail_weight_le (fun q => crossWeight χ q n) r P hP0 n hn Cw hCw.le hK0 hKz hKb hsK
    have hsplit : ∑ q ∈ s, crossWeight χ q n =
        (∑' q, crossWeight χ q n) + ((∑ q ∈ s, crossWeight χ q n) - ∑' q, crossWeight χ q n) := by
      ring
    have hnorm : ‖∑ q ∈ s, crossWeight χ q n‖ ≤
        C7 * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M + Cw * D2 := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hK7 (ht.trans ht2))
    have hJ := mul_le_mul h618J hnorm (norm_nonneg _) hX.le
    refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left hJ (by norm_num)) (le_of_eq ?_)
    ring
  -- the identity
  have hS3 : ∑ q ∈ s, (mainWeight q n * arcIntegral P X q n + excWeight χ q n * arcTt β P X q n +
        2 * crossWeight χ q n * arcTTt β P X q n) =
      ∑ q ∈ s, mainWeight q n * arcIntegral P X q n + ∑ q ∈ s, excWeight χ q n * arcTt β P X q n +
        2 * ∑ q ∈ s, crossWeight χ q n * arcTTt β P X q n := by
    rw [sum_add_distrib, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl (fun q _ => by ring)
  have hA2 : ∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ)) =
      ∑ q ∈ s, mainWeight q n * arcIntegral P X q n - (∑ q ∈ s, mainWeight q n) * (n : ℂ) := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl (fun q _ => by ring)
  have hE4 : ∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I) =
      ∑ q ∈ s, excWeight χ q n * arcTt β P X q n - (∑ q ∈ s, excWeight χ q n) * I := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl (fun q _ => by ring)
  have hK6 : ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J) =
      ∑ q ∈ s, crossWeight χ q n * arcTTt β P X q n - (∑ q ∈ s, crossWeight χ q n) * J := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl (fun q _ => by ring)
  have hsplit : R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) - I * ((tS : ℝ) : ℂ) =
      (R1 P X (n : ℤ) - ∑ q ∈ s, (mainWeight q n * arcIntegral P X q n +
          excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n)) +
        ∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ)) +
        (n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ)) +
        ∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I) +
        I * ((∑ q ∈ s, excWeight χ q n) - ((tS : ℝ) : ℂ)) +
        2 * ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J) +
        2 * J * ∑ q ∈ s, crossWeight χ q n := by
    rw [hS3, hA2, hE4, hK6]
    push_cast
    ring
  -- the norm bound
  set WT := Wt * Real.sqrt X + Wt ^ 2 with hWT
  set v := X * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M with hv
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ M * WT := by
    have h0 := le_trans (norm_nonneg _) hT1
    have : C1 * M * WT = C1 * (M * WT) := by ring
    rw [this] at h0
    exact (mul_nonneg_iff_of_pos_left hC1).mp h0
  set K := C1 + C2 * C3 + C4 + (C5 + 2 * C6 + 3) * Cw + 2 * C7 with hKdef
  have hkey : ‖R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) - I * ((tS : ℝ) : ℂ)‖ ≤
      K * (X * D1 + X * D2) + K * v + K * (M * WT) + K * E := by
    rw [hsplit]
    refine (norm_add7_le _ _ _ _ _ _ _).trans ?_
    have hT1' : ‖R1 P X (n : ℤ) - ∑ q ∈ s, (mainWeight q n * arcIntegral P X q n +
          excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n)‖ ≤
        C1 * (M * WT) := hT1.trans (le_of_eq (by ring))
    have hT2' : ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ ≤ C2 * C3 * E :=
      (hT2.trans (mul_le_mul_of_nonneg_left hTr hC2.le)).trans (le_of_eq (by ring))
    have hT3' : ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ ≤
        C4 * E := hT3.trans hTl
    have hT7' : ‖2 * J * ∑ q ∈ s, crossWeight χ q n‖ ≤ 2 * C7 * v + 2 * Cw * (X * D2) :=
      hT7.trans (le_of_eq (by rw [hv]; ring))
    have hT5' : ‖I * ((∑ q ∈ s, excWeight χ q n) - ((tS : ℝ) : ℂ))‖ ≤ Cw * (X * D2) :=
      hT5.trans (le_of_eq (by ring))
    have hXD1 : 0 ≤ X * D1 := mul_nonneg hX.le hD1n
    have hXD2 : 0 ≤ X * D2 := mul_nonneg hX.le hD2n
    have hT45 : ‖∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I)‖ +
        ‖2 * ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J)‖ ≤
        (C5 + 2 * C6) * Cw * (X * D1) := by
      exact arith_three C5 C6 Cw _ _ (X * D1) _ _ hC5.le hC6.le hT4 hT6
        (hEfin.trans (le_of_eq (mul_assoc _ _ _))) (hKfin.trans (le_of_eq (mul_assoc _ _ _)))
    have hfin := arith_collect K C1 (C2 * C3 + C4) ((C5 + 2 * C6) * Cw) (3 * Cw) (2 * C7)
      (X * D1) (X * D2) v (M * WT) E
      hK1 hK2 hK3 hK4 hK5 hXD1 hXD2 hv0 hw0 hE0
    linarith [hT1', hT2', hT3', hT45, hT5', hT7', hfin]
  have hre : (R1 P X (n : ℤ)).re - ((n : ℝ) * singSeries (n : ℤ) + I.re * tS) =
      (R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) - I * ((tS : ℝ) : ℂ)).re := by
    rw [singSeries_natCast]
    simp [Complex.sub_re, Complex.mul_re]
    ring
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans (hkey.trans (le_of_eq ?_))
  rw [hD, hv]
  ring

/-- Step A with its two inputs supplied. P0015 pages 363 to 365, display 6.17 tilde with the
ordinary truncation error of displays 6.13 and 6.14 explicit. PROVED, no hypothesis: the major
arc remainder is `PrimeProduct731.mv_64_tilde_remainder_proved731` with P0015 Lemma 5.5, and
the cross series bound of display 6.20 is `NearZeroCrossSeries728.cross_series_bound728`. -/
private theorem expansion_with_mv_error_proved :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        |(R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m)| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) +
          C * (X ^ (1 + θ / 6) / X ^ θ) :=
  expansion_with_mv_error
    (PrimeProduct731.mv_64_tilde_remainder_proved731
      LeanLab.ExceptionalSet.Wire1122Lemma55.rem66_lemma55_proved)
    NearZeroCrossSeries728.cross_series_bound728

end LeanLab.ExceptionalSet.UpJ200.BPLemma3From71

end

-- Source LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129
section
namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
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
private theorem exceptional_prime_window1129 : ∃ C θ₀ : ℝ, 0 ≤ C ∧ 0 < θ₀ ∧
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

end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

end

-- Source LeanLab.ExceptionalSet.MVSealedTwins1129
section
namespace LeanLab.ExceptionalSet.MVSealedTwins1129
open LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (rem66_lemma55 lemma55_of_leaves lem55_termwise_split lem55_prod_combine rem66_of_lemma55)

/-- P0015 Lemma 5.5, display (5.4) page 360, the exact type of the leaf `rem66_lemma55`, from
the four proved steps of pages 360 and 361. Same composition as
`Wire1122Lemma55.rem66_lemma55_proved`, restated here so that this file does not import the
Theorem 1 wiring. PROVED. -/
private theorem rem66_lemma55_twin : type_of% @rem66_lemma55 := by
  exact LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.rem66_lemma55

/-- P0015 pages 361 to 364, displays (6.4̃), (6.6̃), (6.7̃) and (6.8): the major arc expansion with
the exceptional polynomial, error `≪ n φ(n)⁻¹ (W X^{1/2} + W²)`. The exact type of the sealed leaf
`Lemma3MV617Integral.mv_64_tilde_remainder`. PROVED. -/
private theorem mv_64_tilde_remainder_twin :
    Lemma3MV617Integral.mv_64_tilde_remainder_input838 :=
  PrimeProduct731.mv_64_tilde_remainder_proved731 rem66_lemma55_twin

end LeanLab.ExceptionalSet.MVSealedTwins1129

end

-- Source LeanLab.ExceptionalSet.PrimeProductArcTail731
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open Finset MeasureTheory
open LeanLab.Perelli1996.Kernel (norm_T_le_inv)
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma3MVSplit (Ttilde)
open Lemma3MV617Integral (eC_add cont_eC)

/-- P0015 page 364 display 6.10 tilde. Partial summation preserves the
reciprocal bound of the finite exponential kernel under decreasing
nonnegative real weights bounded by one. -/
private theorem norm_weighted_kernel731 (a M : ℕ) (w : ℕ → ℝ)
    (hw : Antitone w) (hw0 : ∀ k < M, 0 ≤ w k) (hw1 : w 0 ≤ 1)
    {η : ℝ} (hη : η ≠ 0) (hhalf : |η| ≤ 1 / 2) :
    ‖∑ k ∈ range M, w k • LeanLab.Perelli1996.Kernel.e (((a + k : ℕ) : ℝ) * η)‖ ≤ 1 / (2 * |η|) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [range_zero, sum_empty, norm_zero]
    positivity
  let b : ℕ → ℂ := fun k => LeanLab.Perelli1996.Kernel.e (((a + k : ℕ) : ℝ) * η)
  let K : ℝ := 1 / (2 * |η|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlast : 0 ≤ w (M - 1) := hw0 _ (by omega)
  have hpartial (j : ℕ) : ‖∑ k ∈ range j, b k‖ ≤ K := norm_T_le_inv a j hη hhalf
  have hdiff (j : ℕ) : 0 ≤ w j - w (j + 1) := sub_nonneg.mpr (hw (Nat.le_succ _))
  change ‖∑ k ∈ range M, w k • b k‖ ≤ K
  rw [sum_range_by_parts]
  calc
    _ ≤ ‖w (M - 1) • ∑ k ∈ range M, b k‖ +
          ‖∑ j ∈ range (M - 1), (w (j + 1) - w j) • ∑ k ∈ range (j + 1), b k‖ :=
      norm_sub_le _ _
    _ ≤ w (M - 1) * K + ∑ j ∈ range (M - 1), (w j - w (j + 1)) * K := by
      apply add_le_add
      · simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlast] using
          mul_le_mul_of_nonneg_left (hpartial M) hlast
      · refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (hdiff j)]
        exact mul_le_mul_of_nonneg_left (hpartial (j + 1)) (hdiff j)
    _ = w 0 * K := by
      have ht : (∑ j ∈ range (M - 1), (w j - w (j + 1))) = w 0 - w (M - 1) := by
        exact sum_range_sub' w (M - 1)
      rw [← sum_mul, ht]
      ring
    _ ≤ K := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 hK

/-- P0015 page 364 display 6.10 tilde. The exceptional model polynomial
has the same reciprocal bound as the ordinary exponential kernel. -/
private theorem norm_Ttilde_le_inv731 (β P X : ℝ) (hβ : β ≤ 1) {η : ℝ}
    (hη : η ≠ 0) (hhalf : |η| ≤ 1 / 2) :
    ‖Ttilde β P X η‖ ≤ 1 / (2 * |η|) := by
  let A := ⌊P⌋₊
  let B := ⌊X⌋₊
  have hset : Ioc A B = Ico (A + 1) (B + 1) := by
    ext k
    simp only [mem_Ioc, mem_Ico]
    omega
  have he (k : ℕ) : eC (η * k) = LeanLab.Perelli1996.Kernel.e ((k : ℝ) * η) := by
    unfold eC LeanLab.Perelli1996.Kernel.e
    push_cast
    congr 1
    ring
  unfold Ttilde
  rw [norm_neg, show Ioc ⌊P⌋₊ ⌊X⌋₊ = Ioc A B from rfl, hset, sum_Ico_eq_sum_range]
  have hlen : B + 1 - (A + 1) = B - A := by omega
  rw [hlen]
  simp only [he, ← Complex.real_smul]
  have hw : Antitone (fun k : ℕ => (((A + 1 + k : ℕ) : ℝ) ^ (β - 1))) := by
    intro i j hij
    apply Real.rpow_le_rpow_of_nonpos
    · exact_mod_cast (show (1 : ℕ) ≤ A + 1 + i by omega)
    · exact_mod_cast (Nat.add_le_add_left hij (A + 1))
    · linarith
  have hA : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos A)
  exact norm_weighted_kernel731 (A + 1) (B - A)
    (fun k => (((A + 1 + k : ℕ) : ℝ) ^ (β - 1))) hw (fun k _ => by positivity)
    (by simpa only [Nat.add_zero] using Real.rpow_le_one_of_one_le_of_nonpos hA (sub_nonpos.mpr hβ))
    hη hhalf

/-- P0015 page 364 display 6.10 tilde. An inverse square bound on a
periodic integrand bounds the cost of completing the central arc to a
full period. -/
private theorem norm_arc_sub_period731 {f : ℝ → ℂ} (hc : Continuous f)
    (hp : Function.Periodic f 1) {t : ℝ} (ht : 0 < t) (ht₂ : t ≤ 1 / 2)
    (hbound : ∀ x : ℝ, x ≠ 0 → |x| ≤ 1 / 2 → ‖f x‖ ≤ (1 / 4 : ℝ) * (x ^ 2)⁻¹) :
    ‖(∫ x in (-t)..t, f x) - ∫ x in (0 : ℝ)..1, f x‖ ≤ 1 / (2 * t) := by
  have htail {g : ℝ → ℂ} (hg : Continuous g)
      (hgB : ∀ x ∈ Set.Icc t (1 / 2 : ℝ), ‖g x‖ ≤ (1 / 4 : ℝ) * (x ^ 2)⁻¹) :
      ‖∫ x in t..(1 / 2 : ℝ), g x‖ ≤ 1 / (4 * t) := by
    have hno : (0 : ℝ) ∉ Set.uIcc t (1 / 2) := by
      rw [Set.uIcc_of_le ht₂]
      exact fun h => (not_le_of_gt ht) h.1
    have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume t (1 / 2) := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx
      exact pow_ne_zero _ (fun hx0 => hno (hx0 ▸ hx))
    refine (intervalIntegral.norm_integral_le_integral_norm ht₂).trans ?_
    refine (intervalIntegral.integral_mono_on ht₂ (hg.norm.intervalIntegrable _ _)
      (hint.const_mul _) hgB).trans ?_
    have hz := integral_zpow (a := t) (b := (1 / 2 : ℝ)) (n := (-2 : ℤ))
      (Or.inr ⟨by norm_num, hno⟩)
    norm_num [zpow_neg, zpow_ofNat] at hz
    rw [intervalIntegral.integral_const_mul, hz]
    rw [show 1 / (4 * t) = (1 / 4 : ℝ) * t⁻¹ by field_simp]
    linarith
  have hright := htail hc (fun x hx =>
    hbound x (ne_of_gt (ht.trans_le hx.1)) (by rw [abs_of_pos (ht.trans_le hx.1)]; exact hx.2))
  have hleft := htail (hc.comp continuous_neg) (fun x hx => by
    simpa only [Function.comp_apply, neg_sq] using hbound (-x) (neg_ne_zero.mpr (ne_of_gt (ht.trans_le hx.1)))
      (by rw [abs_neg, abs_of_pos (ht.trans_le hx.1)]; exact hx.2))
  simp only [Function.comp_apply] at hleft
  rw [intervalIntegral.integral_comp_neg] at hleft
  rw [← neg_div] at hleft
  have hper : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x) = ∫ x in (0 : ℝ)..1, f x := by
    simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] using
      hp.intervalIntegral_add_eq (-1 / 2) 0
  rw [← hper]
  have hpieces : ((∫ x in (-1 / 2 : ℝ)..(-t), f x) + ∫ x in (-t)..t, f x) +
      (∫ x in t..(1 / 2 : ℝ), f x) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [← hpieces, show
    (∫ x in (-t)..t, f x) - (((∫ x in (-1 / 2 : ℝ)..(-t), f x) + ∫ x in (-t)..t, f x) +
      (∫ x in t..(1 / 2 : ℝ), f x)) =
      -((∫ x in (-1 / 2 : ℝ)..(-t), f x) + ∫ x in t..(1 / 2 : ℝ), f x) by abel, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add hleft hright).trans_eq ?_)
  field_simp
  ring

/-- P0015 page 364 display 6.10 tilde. Completing the product of two
model polynomials to a full period costs at most half the reciprocal
arc radius. The two printed cases set both exponents equal or set one
equal to one. -/
private theorem model_product_arc_error731 (β β' P X : ℝ) (hβ : β ≤ 1) (hβ' : β' ≤ 1)
    (m : ℕ) {t : ℝ} (ht : 0 < t) (ht₂ : t ≤ 1 / 2) :
    ‖(∫ x in (-t)..t, Ttilde β P X x * Ttilde β' P X x * eC (-(x * m))) -
      ∫ x in (0 : ℝ)..1, Ttilde β P X x * Ttilde β' P X x * eC (-(x * m))‖ ≤ 1 / (2 * t) := by
  have h1 (k : ℕ) : Function.Periodic (fun x : ℝ => eC (x * (k : ℝ))) 1 := by
    intro x
    change eC ((x + 1) * k) = eC (x * k)
    rw [add_mul, one_mul, ← eC_add]
    have he : eC (k : ℝ) = 1 := by
      unfold eC
      push_cast
      rw [show 2 * ↑Real.pi * Complex.I * (k : ℂ) =
        (k : ℤ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [he, mul_one]
  have hT (b : ℝ) : Function.Periodic (Ttilde b P X) 1 := by
    intro x
    unfold Ttilde
    congr 1
    exact sum_congr rfl (fun k _ => congrArg (fun z : ℂ => _ * z) (h1 k x))
  have hE : Function.Periodic (fun x : ℝ => eC (-(x * m))) 1 := by
    intro x
    change eC (-((x + 1) * m)) = eC (-(x * m))
    have ha : -((x + 1) * m) = (-x - 1) * m := by ring
    rw [ha]
    simpa only [neg_mul] using (h1 m).sub_eq (-x)
  refine norm_arc_sub_period731 ?_ ?_ ht ht₂ ?_
  · unfold Ttilde eC
    fun_prop
  · exact ((hT β).mul (hT β')).mul hE
  · intro x hx hx₂
    rw [norm_mul, norm_mul, show ‖eC (-(x * m))‖ = 1 by simp [eC, Complex.norm_exp], mul_one]
    refine (mul_le_mul (norm_Ttilde_le_inv731 β P X hβ hx hx₂)
      (norm_Ttilde_le_inv731 β' P X hβ' hx hx₂) (norm_nonneg _) (by positivity)).trans_eq ?_
    have hx0 : |x| ≠ 0 := abs_ne_zero.mpr hx
    field_simp
    rw [sq_abs]
    ring

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

end

-- Source LeanLab.ExceptionalSet.Decomp465a
section
namespace LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
noncomputable section

/-- The sum of the explicit positive envelopes for Gamma1 and Gamma2.
P0082 page 359 displays 14 and 15. The implicit constants belong in the
pointwise estimate. The integer m is allowed to have either parity. -/
private def divisorError (r : ℕ) (P : ℝ) (m : ℤ) : ℝ :=
  (r : ℝ) / P *
    ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
      (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) +
  (r : ℝ) * ∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then
    1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0

end
end LeanLab.ExceptionalSet.Supply465
namespace LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)

/-- P0082 page 359 displays 14 and 15 are nonnegative error envelopes. -/
private theorem divisorError_nonneg (r : ℕ) (P : ℝ) (m : ℤ) (hP : 0 ≤ P) :
    0 ≤ divisorError r P m := by
  unfold divisorError
  apply add_nonneg
  · apply mul_nonneg (by positivity)
    exact sum_nonneg (fun q _ => by positivity)
  · apply mul_nonneg (by positivity)
    exact tsum_nonneg (fun q => by split_ifs <;> positivity)

end LeanLab.ExceptionalSet.Supply465
namespace LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)

end LeanLab.ExceptionalSet.Supply465
namespace LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)

end LeanLab.ExceptionalSet.Supply465

end

-- Source LeanLab.ExceptionalSet.PrimeProductExpansion731
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open Decomp559b (SelectedRealZero)
open Decomp527a (divisorError)
open DQLeafAbsentSelected (singularSeries)
open DQLeafCoprimeSelected (singSeries)
open DQDisplay21P0082 (twistedSing Itilde)
open Lemma3MVSplit (mvWtilde Ttilde)
open Lemma2MVSplit (mainWeight arcIntegral norm_sum_sub_tsum_le)
open Lemma3MV617Integral (excWeight arcTt ItildeInt)

/-- P0015 pages 363 and 365, displays 6.12 and 6.12 tilde. Replacing each
arc integral by its full-period value and extending the coefficient
series costs the sum of the replacement and truncation errors. -/
private theorem norm_weighted_arc_error731 (s : Finset ℕ) (w a : ℕ → ℂ) (I S : ℂ)
    (habs : Summable (fun q => ‖w q‖)) (hs : HasSum w S) :
    ‖(∑ q ∈ s, w q * a q) - S * I‖ ≤
      (∑ q ∈ s, ‖w q‖ * ‖a q - I‖) + ‖I‖ * (∑' q : ℕ, if q ∈ s then 0 else ‖w q‖) := by
  have hsplit : (∑ q ∈ s, w q * a q) - S * I =
      (∑ q ∈ s, w q * (a q - I)) + ((∑ q ∈ s, w q) - S) * I := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, sum_mul]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_mul] using (norm_sum_le s (fun q => w q * (a q - I)))
  · rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_sum_sub_tsum_le habs hs s) (norm_nonneg _)

set_option maxHeartbeats 500000 in

/-- P0015 page 365 display 6.17 tilde for a shared conductor factor.
The ordinary truncation from page 363 stays explicit. The two
exceptional truncations use P0082 page 359 displays 14 and 15.
CONDITIONAL ON the finite arc remainder of display 6.8 and the
exceptional Euler identity of display 6.16 tilde. -/
private theorem prime_product_mv_remainder_of_steps731
    (hR : Lemma3MV617Integral.mv_64_tilde_remainder_input838)
    (hE : Lemma3MV617Integral.mv_616_tilde_input838) :
    ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 100 → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 < X →
        ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ (6 * δ) →
          SelectedRealZero b (X ^ (6 * δ)) r →
          ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
            χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
            1 - b / Real.log (X ^ (6 * δ)) ≤ β → β < 1 → χ.LFunction β = 0 →
            ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m → 1 < Int.gcd m r →
              |(R1 (X ^ (6 * δ)) X m).re -
                (m * singSeries m + Itilde β (X ^ (6 * δ)) m * twistedSing χ m)| ≤
                C * X * divisorError r (X ^ (6 * δ)) m +
                C * (X ^ (1 + δ) / X ^ (6 * δ)) +
                C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
                  (mvWtilde β (X ^ (6 * δ)) X χ * Real.sqrt X +
                    mvWtilde β (X ^ (6 * δ)) X χ ^ 2) := by
  intro b hb
  obtain ⟨C₁, hC₁, hR⟩ := hR b hb
  obtain ⟨C₂, hC₂, hArc⟩ := Lemma2MVSplit.mv_arc_main_611
  obtain ⟨C₃, hC₃, hTrunc⟩ := Lemma2MVSplit.mv_truncation_613
  obtain ⟨C₄, hC₄, hTail⟩ := Lemma2MVSplit.mv_tail_614
  let C := 1 + C₁ + C₂ * C₃ + C₄
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun δ hδ hδ₁ => ?_⟩
  obtain ⟨P₀, hR⟩ := hR (6 * δ) (by positivity) (by linarith)
  obtain ⟨XR, hXR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < 6 * δ by positivity)).eventually_ge_atTop P₀)
  obtain ⟨XA, hArc⟩ := hArc δ hδ hδ₁
  obtain ⟨XF, hTrunc⟩ := hTrunc δ hδ hδ₁
  obtain ⟨XT, hTail⟩ := hTail δ hδ hδ₁
  refine ⟨max (max XR XA) (max (max XF XT) 16), ?_⟩
  intro X hXB hX₁ r hr hrne hrP hs hrz χ β hp hχ hne _ hbcut hβ hz m hm hmX _ hg
  letI : NeZero r := hrz
  simp only [max_le_iff] at hXB
  obtain ⟨⟨hXR', hXA⟩, ⟨⟨hXF, hXT⟩, hX16⟩⟩ := hXB
  have hX : 0 < X := by linarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have hn : 1 ≤ n := by exact_mod_cast hm
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast hmX
  simp only [Int.cast_natCast, Int.toNat_natCast]
  set P := X ^ (6 * δ)
  have hP : 0 < P := Real.rpow_pos_of_pos hX _
  have hPX : P ^ 2 ≤ X := by
    change (X ^ (6 * δ)) ^ (2 : ℕ) ≤ X
    rw [← Real.rpow_mul_natCast hX.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX₁.le (by norm_num; linarith)
      _ = _ := Real.rpow_one X
  have h2P : 2 * P ≤ X := by nlinarith
  set S := Icc 1 ⌊P⌋₊
  set I := ItildeInt β P X n
  set E := X ^ (1 + δ) / P
  set D := divisorError r P (n : ℤ)
  set M := (n : ℝ) / (n.totient : ℝ)
  set W := mvWtilde β P X χ
  set V := M * (W * Real.sqrt X + W ^ 2)
  have hq (q : ℕ) (hq : q ∈ S) : 0 < q ∧ (q : ℝ) ≤ P :=
    ⟨(mem_Icc.mp hq).1, (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hP.le)⟩
  have hR := hR X hX (hXR X hXR') r hr hrne hrP hs hrz χ β hp hχ hne hbcut hβ hz n hn hnX
  simp only [crossWeight_eq_zero731 χ hp n hg, mul_zero, zero_mul, add_zero, sum_add_distrib] at hR
  have hR' : ‖R1 P X (n : ℤ) - ((∑ q ∈ S, mainWeight q n * arcIntegral P X q n) +
      (∑ q ∈ S, excWeight χ q n * arcTt β P X q n))‖ ≤ C₁ * V := by
    simpa only [V, mul_assoc] using hR
  have hV : 0 ≤ V := (mul_nonneg_iff_of_pos_left hC₁).mp ((norm_nonneg _).trans hR')
  have hE₀ : 0 ≤ E := by positivity
  have hD₀ : 0 ≤ D := Supply465.divisorError_nonneg r P (n : ℤ) hP.le
  obtain ⟨hOrdAbs, hOrdSum⟩ := Lemma2MVSplit.mv_singular_series_616 n hn
  have hOrd := norm_weighted_arc_error731 S (fun q => mainWeight q n) (fun q => arcIntegral P X q n)
    (n : ℂ) (singularSeries n : ℂ) hOrdAbs hOrdSum
  have hOrdFin : (∑ q ∈ S, ‖mainWeight q n‖ * ‖arcIntegral P X q n - (n : ℂ)‖) ≤ C₂ * (C₃ * E) := by
    calc
      _ ≤ ∑ q ∈ S, ‖mainWeight q n‖ * (C₂ * q * (X / P)) := by
        exact sum_le_sum fun q hs => mul_le_mul_of_nonneg_left
          (hArc X hXA q (hq q hs).1 (hq q hs).2 n hn hnX) (norm_nonneg _)
      _ = C₂ * ((X / P) * ∑ q ∈ S, ‖mainWeight q n‖ * q) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl (fun q _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hTrunc X hXF n hn hnX) hC₂.le
  have hOrdTail : ‖(n : ℂ)‖ * ∑' q : ℕ, (if q ∈ S then 0 else ‖mainWeight q n‖) ≤ C₄ * E := by
    rw [Complex.norm_natCast]
    have hEq : ∑' q : ℕ, (if q ∈ S then 0 else ‖mainWeight q n‖) =
        ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
      apply tsum_congr
      intro q
      rcases Nat.eq_zero_or_pos q with rfl | hq₀
      · simp [Lemma2MVSplit.mainWeight_zero]
      · have hmem : q ∈ S ↔ (q : ℝ) ≤ P :=
          ⟨fun h => (hq q h).2, fun h => mem_Icc.mpr ⟨hq₀, Nat.le_floor h⟩⟩
        by_cases hh : (q : ℝ) ≤ P
        · simp [hmem, hh]
        · simp [hmem, hh, lt_of_not_ge hh]
    rw [hEq]
    exact hTail X hXT n hn hnX
  obtain ⟨hExcAbs, hExcSum⟩ := hE r hrz χ hp hχ hne n hn
  have hExc := norm_weighted_arc_error731 S (fun q => excWeight χ q n)
    (fun q => arcTt β P X q n) I (twistedSing χ (n : ℤ) : ℂ) hExcAbs hExcSum
  have hArcExc (q : ℕ) (hs : q ∈ S) : ‖arcTt β P X q n - I‖ ≤ q * (X / P) := by
    have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (hq q hs).1
    have ht : 0 < P / (q * X) := by positivity
    have ht₂ : P / (q * X) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (hq q hs).1
      have h := mul_le_mul_of_nonneg_right hq₁ hX.le
      nlinarith
    have heq : 1 / (2 * (P / (q * X))) = (q : ℝ) * (X / P) / 2 := by
      field_simp
    exact (by
      simpa only [arcTt, I, ItildeInt, pow_two] using
        model_product_arc_error731 β β P X hβ.le hβ.le n ht ht₂ :
      ‖arcTt β P X q n - I‖ ≤ 1 / (2 * (P / (q * X)))).trans
      (by rw [heq]; linarith [show 0 ≤ (q : ℝ) * (X / P) by positivity])
  let z := fun q => excWeight χ q n
  have hzoff (q : ℕ) (h : ¬ r ∣ q) : z q = 0 :=
    Lemma3MV617Integral.excWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ h)
  have hzb (q : ℕ) (h : 1 ≤ q) (hd : r ∣ q) :
      ‖z q‖ ≤ 1 * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) := by
    simpa only [one_mul, mul_one_div] using excWeight_norm_le731 χ hp h hd n
  have hExcFin := Lemma3MV617Integral.fin_weight_le (fun q => ‖z q‖) r P X hP.le hX.le n 1
    (fun q _ h => by simp [hzoff q h]) (fun q hs hd => hzb q (hq q hs).1 hd)
  have hExcTail := Lemma3MV617Integral.tail_weight_le z r P hP.le n hn 1 zero_le_one
    (Lemma3MV617Integral.excWeight_of_tau χ n (Lemma3MV617Integral.tauInd_zero χ)) hzoff hzb hExcAbs
  have hExcBD : ‖(∑ q ∈ S, z q * arcTt β P X q n) - (twistedSing χ (n : ℤ) : ℂ) * I‖ ≤ X * D := by
    have h1 : (∑ q ∈ S, ‖z q‖ * ‖arcTt β P X q n - I‖) ≤
        (X / P) * ∑ q ∈ S, ‖z q‖ * q := by
      rw [mul_sum]
      refine sum_le_sum fun q hs => ?_
      exact (mul_le_mul_of_nonneg_left (hArcExc q hs) (norm_nonneg _)).trans_eq (by ring)
    have hI := (Lemma3MV617Integral.mv_618_tilde β P X hβ.le hX.le n).1
    have h2 := mul_le_mul hI hExcTail (tsum_nonneg (fun q => by split_ifs <;> positivity)) hX.le
    refine hExc.trans ((add_le_add (h1.trans hExcFin) h2).trans_eq ?_)
    simp only [D, divisorError, S, one_mul, mul_add]
  have hI := Lemma3MVItildeEval.mv_Itilde_eval_proved β P X hP.le (n : ℤ)
    (by exact_mod_cast hn) (by exact_mod_cast hnX)
  change I = (Itilde β P (n : ℤ) : ℂ) at hI
  rw [hI] at hExcBD
  have hEq : R1 P X (n : ℤ) -
      (((n : ℝ) * singSeries (n : ℤ) + Itilde β P (n : ℤ) * twistedSing χ (n : ℤ) : ℝ) : ℂ) =
      (R1 P X (n : ℤ) - ((∑ q ∈ S, mainWeight q n * arcIntegral P X q n) +
        (∑ q ∈ S, z q * arcTt β P X q n))) +
      ((∑ q ∈ S, mainWeight q n * arcIntegral P X q n) - (singularSeries n : ℂ) * n) +
      ((∑ q ∈ S, z q * arcTt β P X q n) - (twistedSing χ (n : ℤ) : ℂ) * (Itilde β P (n : ℤ) : ℂ)) := by
    rw [Lemma3MV617Integral.singSeries_natCast]
    push_cast
    ring
  have hbound : ‖R1 P X (n : ℤ) -
      (((n : ℝ) * singSeries (n : ℤ) + Itilde β P (n : ℤ) * twistedSing χ (n : ℤ) : ℝ) : ℂ)‖ ≤
        C * X * D + C * E + C * V := by
    rw [hEq]
    refine norm_add₃_le.trans ((add_le_add (add_le_add hR'
      (hOrd.trans (add_le_add hOrdFin hOrdTail))) hExcBD).trans ?_)
    have hXD : 0 ≤ X * D := mul_nonneg hX.le hD₀
    have hdist : X * D ≤ C * X * D := by
      simpa only [mul_assoc, one_mul] using
        (mul_le_mul_of_nonneg_right (show 1 ≤ C by dsimp [C]; nlinarith [mul_pos hC₂ hC₃]) hXD)
    have hOrdC : C₂ * (C₃ * E) + C₄ * E ≤ C * E := by
      rw [← mul_assoc C₂, ← add_mul]
      exact mul_le_mul_of_nonneg_right (show C₂ * C₃ + C₄ ≤ C by dsimp [C]; linarith) hE₀
    have hVC : C₁ * V ≤ C * V :=
      mul_le_mul_of_nonneg_right (show C₁ ≤ C by dsimp [C]; nlinarith) hV
    exact (add_le_add (add_le_add hVC hOrdC) hdist).trans_eq (by ring)
  have hre := Complex.abs_re_le_norm (R1 P X (n : ℤ) -
    (((n : ℝ) * singSeries (n : ℤ) + Itilde β P (n : ℤ) * twistedSing χ (n : ℤ) : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  exact hre.trans (by simpa only [V, mul_assoc] using hbound)

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

end

-- Source LeanLab.ExceptionalSet.PrimeProductEuler731
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open Finset DirichletCharacter
open LeanLab.Perelli1996.Series320
open LeanLab.Perelli1996 (singF)
open LeanLab.Perelli1996.Ramanujan103 (ramanujanSum ramanujanSum_mul)
open DQDisplay21P0082 (twistedSing singFactor)
open Lemma3MV617Integral (tauInd excWeight)
open Lemma2MVSplit (mv_lemma52 rem66_cchi_one_eq_gaussSum)

/-- P0015 page 365 display 6.16 tilde. The ordinary coefficient series
restricted to moduli coprime to r omits the Euler factors at primes of r. -/
private theorem coprime_euler_product731 (r n : ℕ) (hn : 0 < n) :
    (∑' k : ℕ, if k.Coprime r then coefficient n k else 0) =
      ((∏' p : Nat.Primes, if (p : ℕ) ∣ r then 1 else singFactor (n : ℤ) p : ℝ) : ℂ) := by
  let f : ℕ → ℂ := fun k => if k.Coprime r then coefficient n k else 0
  have hsum : Summable (fun k => ‖f k‖) :=
    (summable_norm_coefficient n hn).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by dsimp [f]; split_ifs <;> simp)
  have hmul {a b : ℕ} (h : a.Coprime b) : f (a * b) = f a * f b := by
    simp only [f, Nat.coprime_mul_iff_left, coefficient_mul n a b h]
    split_ifs <;> simp_all
  have he := EulerProduct.eulerProduct_tprod (f := f) (by simp [f, coefficient_one])
    (fun {_ _} h => hmul h) hsum (by simp [f, coefficient_zero])
  let g : Nat.Primes → ℝ := fun p => if (p : ℕ) ∣ r then 1 else singFactor (n : ℤ) p
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.1 ^ e)) = (g p : ℂ) := by
    have hzero (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f (p.1 ^ e) = 0 := by
      have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
      have hns : ¬ Squarefree (p.1 ^ e) := by
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        omega
      simp [f, coefficient_nonsquarefree n _ hns]
    rw [tsum_eq_sum hzero, sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one]
    have hf1 : f 1 = 1 := by
      change (if Nat.Coprime 1 r then coefficient n 1 else 0) = 1
      rw [ite_eq_left (Nat.coprime_one_left r), coefficient_one]
    rw [hf1]
    have hp : (p : ℕ).Coprime r ↔ ¬ (p : ℕ) ∣ r := p.2.coprime_iff_not_dvd
    by_cases hpr : (p : ℕ) ∣ r
    · simp [f, g, hp, hpr]
    · have hfg : singF n ⟨p.1, p.2⟩ = singFactor (n : ℤ) p := by
        simp only [singF, singFactor, Int.natCast_dvd_natCast]
      rw [show f p.1 = coefficient n p.1 from if_pos (hp.mpr hpr),
        show g p = _ from if_neg hpr, coefficient_prime n p.1 p.2, hfg]
  have hg : Multipliable g := by
    have hcoef : Summable (fun p : Nat.Primes => ‖coefficient n p.1‖) :=
      (summable_norm_coefficient n hn).subtype _
    have hdiff : Summable (fun p : Nat.Primes => g p - 1) := by
      apply Summable.of_norm_bounded hcoef
      intro p
      by_cases hpr : (p : ℕ) ∣ r
      · simp [g, hpr]
      · have hfg : singF n ⟨p.1, p.2⟩ = singFactor (n : ℤ) p := by
          simp only [singF, singFactor, Int.natCast_dvd_natCast]
        have hp := coefficient_prime n p.1 p.2
        rw [hfg] at hp
        have hcast : ((g p - 1 : ℝ) : ℂ) = coefficient n p.1 := by
          simp only [g, hpr, ite_false, Complex.ofReal_sub, Complex.ofReal_one]
          linear_combination -hp
        rw [← hcast, Complex.norm_real]
    have hh := Real.multipliable_one_add_of_summable hdiff
    exact hh.congr (fun p => by ring)
  change (∑' k, f k) = ((∏' p, g p : ℝ) : ℂ)
  calc
    _ = ∏' p : Nat.Primes, ∑' e : ℕ, f (p.1 ^ e) := he.symm
    _ = ∏' p : Nat.Primes, (g p : ℂ) := tprod_congr hfactor
    _ = _ := (hg.map_tprod Complex.ofRealHom Complex.continuous_ofReal).symm

/-- P0015 pages 358 and 365, Lemma 5.2 and display 6.16 tilde. At a
multiple r times k, the exceptional square coefficient is its value
at r times the ordinary coefficient at k when k is coprime to r.
It vanishes when the two moduli share a prime factor. -/
private theorem excWeight_mul_level731 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (k n : ℕ) :
    excWeight χ (r * k) n =
      (gaussSum χ ZMod.stdAddChar ^ 2 / (r.totient : ℂ) ^ 2 *
        ramanujanSum r n) * (if k.Coprime r then coefficient n k else 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coefficient_zero, Lemma3MV617Integral.excWeight_of_tau χ n
      (Lemma3MV617Integral.tauInd_zero χ)]
  have hr : 0 < r := NeZero.pos r
  have hq := Nat.mul_pos hr hk
  letI : NeZero (r * k) := ⟨hq.ne'⟩
  have hd : r ∣ r * k := dvd_mul_right _ _
  have ht := mv_lemma52 r (r * k) χ hd hq hp
  rw [rem66_cchi_one_eq_gaussSum, rem66_cchi_one_eq_gaussSum,
    Nat.mul_div_cancel_left _ hr] at ht
  rw [excWeight, tauInd, dif_pos (show r ∣ r * k ∧ r * k ≠ 0 from ⟨hd, hq.ne'⟩), ht,
    ramanujan_neg_nat731 _ _ hq]
  by_cases hc : k.Coprime r
  · have hu : IsUnit (k : ZMod r) := (ZMod.isUnit_iff_coprime k r).2 hc
    have hχ : χ (k : ZMod r) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0), hsq, MulChar.one_apply hu]
    rw [if_pos hc, mul_pow, mul_pow, hχ, mul_one, Nat.totient_mul hc.symm,
      ramanujanSum_mul r k n hr hk hc.symm, coefficient]
    push_cast
    ring
  · have hz : χ (k : ZMod r) = 0 :=
      MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime k r).1 h))
    simp [hz, hc]

/-- P0015 page 365 display 6.16 tilde and P0082 page 359 display 12.
The exceptional coefficient series converges absolutely and sums
to the real Euler expression for the quadratic character. -/
private theorem excWeight_hasSum731 :
    Lemma3MV617Integral.mv_616_tilde_input838 := by
  intro r hrz χ hp hsq _ n hn
  letI : NeZero r := hrz
  have hr : 0 < r := NeZero.pos r
  let C := gaussSum χ ZMod.stdAddChar ^ 2 / (r.totient : ℂ) ^ 2 * ramanujanSum r n
  let f : ℕ → ℂ := fun k => if k.Coprime r then coefficient n k else 0
  have hf : Summable (fun k => ‖f k‖) :=
    (summable_norm_coefficient n hn).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by dsimp [f]; split_ifs <;> simp)
  have hroll (k : ℕ) : excWeight χ (r * k) n = C * f k := excWeight_mul_level731 χ hp hsq k n
  have hinj : Function.Injective (fun k : ℕ => r * k) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h
  have hzero (q : ℕ) (h : ¬ r ∣ q) : excWeight χ q n = 0 :=
    Lemma3MV617Integral.excWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ h)
  have hzero' (q : ℕ) (hq : q ∉ Set.range (fun k : ℕ => r * k)) : excWeight χ q n = 0 :=
    hzero q (fun ⟨k, hk⟩ => hq ⟨k, hk.symm⟩)
  have hmon : Summable (fun q => ‖excWeight χ q n‖) := by
    apply (hinj.summable_iff (f := fun q => ‖excWeight χ q n‖)
      (fun q hq => by rw [hzero' q hq, norm_zero])).mp
    simp_rw [Function.comp_def, hroll, norm_mul]
    exact hf.mul_left _
  refine ⟨hmon, ?_⟩
  have hquad := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
  have hre : ((χ (-1 : ZMod r)).re : ℂ) = χ (-1 : ZMod r) := by
    rcases hquad (-1) with h | h | h <;> simp [h]
  have hGauss := LeanLab.RieselVaughan1983.GaussImprim.gauss_mul_inv_gauss hp
  rw [hquad.inv, ← pow_two] at hGauss
  have hC : C = (((χ (-1 : ZMod r)).re * (ArithmeticFunction.moebius (r / Int.gcd (n : ℤ) r) : ℝ) *
      ((r : ℝ) / ((r.totient : ℝ) * ((r / Int.gcd (n : ℤ) r).totient : ℝ))) : ℝ) : ℂ) := by
    dsimp [C]
    have heq : Int.gcd (n : ℤ) r = Nat.gcd r n := by simp [Int.gcd, Nat.gcd_comm]
    have hφ : (r.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hr).ne'
    rw [hGauss, LeanLab.Perelli1996.Ramanujan400.ramanujanSum_formula r n hr, heq]
    push_cast
    rw [hre]
    field_simp
  have htot : (∑' q : ℕ, excWeight χ q n) = (twistedSing χ (n : ℤ) : ℂ) := by
    calc
      _ = ∑' k : ℕ, excWeight χ (r * k) n :=
        (hinj.tsum_eq (fun q hq => by
          by_contra hn'
          exact hq (hzero' q hn'))).symm
      _ = C * ∑' k, f k := by simp_rw [hroll]; rw [tsum_mul_left]
      _ = _ := by
        rw [hC, show (∑' k, f k) = _ from coprime_euler_product731 r n hn, twistedSing]
        push_cast
        ring
  rw [← htot]
  exact hmon.of_norm.hasSum

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

end

-- Source LeanLab.ExceptionalSet.PrimeProductWindow731
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open Real Filter Topology
open Decomp559b (SelectedRealZero)
open DQLeafAbsentSelected (NoExceptionalReal)

/-- P0082 page 363 display 20. After fixing a positive delta the ordinary
truncation term of P0015 pages 363 and 365 has power saving X to minus
five delta relative to X. It fits any positive fraction of X eventually. -/
private theorem ordinary_truncation_small731 {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 0 < X →
      C * (X ^ (1 + δ) / X ^ (6 * δ)) ≤ ε * X := by
  have hlim : Tendsto (fun X : ℝ => X ^ (-(5 * δ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hlim.eventually_lt_const (div_pos hε hC))
  refine ⟨X₀, fun X hX₀X hX => ?_⟩
  have heq : X ^ (1 + δ) / X ^ (6 * δ) = X * X ^ (-(5 * δ)) := by
    rw [← Real.rpow_sub hX, show 1 + δ - 6 * δ = 1 + -(5 * δ) by ring,
      Real.rpow_add hX, Real.rpow_one]
  have hsmall := (lt_div_iff₀ hC).mp (hX₀ X hX₀X)
  rw [heq]
  calc
    _ = (X ^ (-(5 * δ)) * C) * X := by ring
    _ ≤ ε * X := mul_le_mul_of_nonneg_right hsmall.le hX.le

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

end

-- Source LeanLab.ExceptionalSet.PrimeProductSelected750
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct750
open Real Finset Filter Topology
open LeanLab.Linnik.ExplicitFormula
open LeanLab.Linnik.Decomp1532b (excSet page_real)
open Decomp559b (SelectedRealZero)

/-- Gallagher 1970 page 338, the estimate after display 30. Combine the
ordinary Page strip with the density layer to bound the absolute zero mass
with one occurrence of the selected real zero removed. -/
private theorem selected_zero_mass_task750 (a : ℝ) (ha : 0 < a) :
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ →
        ∀ (r : ℕ) (_ : NeZero r), (r : ℝ) ≤ P → SelectedRealZero a P r →
          ∀ (χ : DirichletCharacter ℂ r) (β : ℝ), χ.IsPrimitive →
            1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
            let Q := (N : ℝ) ^ θ
            ∑ k ∈ range ⌊P⌋₊,
              ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
                (asmZ k ψ r β N Q + Q⁻¹ ^ 3) ≤ C * Real.exp (-c / θ) := by
  classical
  obtain ⟨br, hbr, hreal⟩ := page_real
  obtain ⟨bm, hbm, hmult⟩ := page_one_zero
  let b := min a (min br bm)
  have hb : 0 < b := lt_min ha (lt_min hbr hbm)
  obtain ⟨c, C, θ₁, hc, hC, hθ₁, hmass⟩ := zero_sum_density_layer b hb
  refine ⟨c, C + 2, min θ₁ (1 / 11), hc, by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  obtain ⟨N₁, hN₁⟩ := hmass θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max N₁ (max 2 ⌈Real.exp (c / θ ^ 2)⌉₊), ?_⟩
  intro N hN P hP hPQ r hr hrP hsel χ β hχ hβa hβ₁ hβz Q
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2n : 2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2n
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hθ11 : θ ≤ 1 / 11 := hθ₀.le.trans (min_le_right _ _)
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
  have hlog : c / θ ^ 2 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hN0).2
    have hn : ⌈Real.exp (c / θ ^ 2)⌉₊ ≤ N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hQi : Q⁻¹ ≤ Real.exp (-c / θ) := by
    dsimp [Q]
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hlog hθ.le
    have e : c / θ ^ 2 * θ = c / θ := by field_simp
    rw [e] at h
    rw [neg_div]
    linarith
  let T := Q ^ 5
  have hPT : P ≤ T := hPQ.trans (le_self_pow₀ hQ1 (by norm_num))
  have hT : 2 ≤ T := hP.trans hPT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hab : b / Real.log T ≤ a / Real.log P :=
    (div_le_div_of_nonneg_right (min_le_left _ _) hlogT.le).trans
      (div_le_div_of_nonneg_left ha.le hlogP (Real.log_le_log (by linarith) hPT))
  have hbr' : b / Real.log T ≤ br / Real.log T :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hlogT.le
  have hbm' : b / Real.log T ≤ bm / Real.log T :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hlogT.le
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr.ne
  have hselected : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ P →
      ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive → ∀ σ : ℝ,
        1 - a / Real.log P ≤ σ → σ < 1 → ψ.LFunction σ = 0 → k + 1 = r ∧ σ = β := by
    intro k hk ψ hp σ hσ hσ1 hz
    rcases hsel with ⟨_, hnone⟩ | ⟨_, ξ, γ, _, _, _, _, _, _, _, huniq⟩
    · exact (hnone r hr χ hr1 hrP hχ β hβa hβ₁ hβz).elim
    · obtain ⟨_, _, hβγ⟩ := huniq r hr χ hr1 hrP hχ β hβa hβ₁ hβz
      obtain ⟨hkr, _, hσγ⟩ := huniq (k + 1) inferInstance ψ (by omega) hk hp σ hσ hσ1 hz
      exact ⟨hkr, hσγ.trans hβγ.symm⟩
  let w (k : ℕ) (ψ : DirichletCharacter ℂ (k + 1)) (ρ : ℂ) : ℝ :=
    (mult ψ ρ : ℝ) - (if k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0 ∧ ρ = (β : ℂ) then 1 else 0)
  have hwm (k : ℕ) (ψ : DirichletCharacter ℂ (k + 1)) (ρ : ℂ) : w k ψ ρ ≤ mult ψ ρ := by
    dsimp only [w]
    split_ifs <;> linarith
  -- A zero in the narrow Page strip is real and is removed with multiplicity one.
  have hnear (k : ℕ) (hk : ((k + 1 : ℕ) : ℝ) ≤ P) (ψ : DirichletCharacter ℂ (k + 1))
      (hp : ψ.IsPrimitive) (ρ : ℂ) (hz : ψ.LFunction ρ = 0) (hne : ρ ≠ 1)
      (hheight : |ρ.im| ≤ T) (hstrip : 1 - b / Real.log T ≤ ρ.re) : w k ψ ρ ≤ 0 := by
    have hkT := hk.trans hPT
    have hstripR : 1 - br / Real.log T ≤ ρ.re := by linarith
    have hmem : (⟨k, ψ⟩ : Σ j : ℕ, DirichletCharacter ℂ (j + 1)) ∈ excSet br T := by
      refine ⟨?_, hp, ρ, hz, hstripR, hheight⟩
      simpa using hkT
    have him := (hreal T hT ⟨k, ψ⟩ hmem).2 ρ hz hstripR hheight
    have hρreal : (ρ.re : ℂ) = ρ := by apply Complex.ext <;> simp [him]
    have hlt : ρ.re < 1 := lt_of_not_ge fun hge =>
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hne) hge hz
    obtain ⟨hkr, hρβ⟩ := hselected k hk ψ hp ρ.re (by linarith) hlt (by rwa [hρreal])
    have heq : ρ = (β : ℂ) := by rw [← hρreal, hρβ]
    have hm := hmult T hT (k + 1) ψ hp hkT {ρ} (by
      intro σ hσ
      rw [mem_singleton] at hσ
      subst σ
      exact ⟨hz, by linarith, hheight, hne⟩)
    rw [sum_singleton] at hm
    have hm' : (mult ψ ρ : ℝ) ≤ 1 := by exact_mod_cast hm
    have hzβ : ψ.LFunction (β : ℂ) = 0 := by rwa [← heq]
    dsimp only [w]
    rw [ite_eq_left ⟨hkr, hzβ, heq⟩]
    exact sub_nonpos.mpr hm'
  -- Only conductors through P have the selection hypothesis.
  let S (k : ℕ) (ψ : DirichletCharacter ℂ (k + 1)) : Finset ℂ :=
    if k < ⌊P⌋₊ ∧ ψ.IsPrimitive then
      (zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re ∧ 0 < w k ψ ρ)
    else ∅
  have hS : ∀ k ψ ρ, ρ ∈ S k ψ → ψ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ Q ^ 10 ∧ (|ρ.im| ≤ Q ^ 5 → ρ.re < 1 - b / Real.log (Q ^ 5)) := by
    intro k ψ ρ hρ
    simp only [S] at hρ
    split_ifs at hρ with hcnd
    · obtain ⟨hρz, hρpos, hwpos⟩ := mem_filter.mp hρ
      obtain ⟨⟨hzero, _, hne⟩, hheight⟩ := asm_mem_zerosTo hρz
      have hq : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hcnd.1)).trans (Nat.floor_le (by linarith))
      have hρ1 : ρ.re < 1 := lt_of_not_ge fun hge =>
        DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hne) hge hzero
      exact ⟨hzero, hρpos, hρ1, hheight, fun ht => lt_of_not_ge fun hs =>
        (not_lt_of_ge (hnear k hq ψ hcnd.2 ρ hzero hne ht hs)) hwpos⟩
    · simp at hρ
  have hmass' := hN₁ N hN₁' S hS
  have hsub : range ⌊P⌋₊ ⊆ range ⌊Q⌋₊ := range_mono (Nat.floor_le_floor hPQ)
  have hmassP : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) ≤ C * Real.exp (-c / θ) :=
    (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sum_nonneg fun ψ _ =>
      sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)).trans hmass'
  have hstep : ∀ k ∈ range ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      asmZ k ψ r β N Q + Q⁻¹ ^ 3 ≤
        (∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1)) + 2 * Q⁻¹ ^ 3 := by
    intro k hk ψ hp
    have hS' : S k ψ = ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
        (fun ρ => 0 < w k ψ ρ) := by
      ext ρ
      simp [S, mem_range.mp hk, hp, and_assoc]
    let v (ρ : ℂ) := max (w k ψ ρ) 0
    have hv (ρ : ℂ) : v ρ ≤ mult ψ ρ := max_le (hwm k ψ ρ) (Nat.cast_nonneg _)
    have hleft := asm_zsum_split hp (Q ^ 10) Y hY0 v (fun _ => le_max_right _ _) hv
    have hstart : asmZ k ψ r β N Q ≤ ∑ ρ ∈ zerosTo ψ (Q ^ 10), v ρ * Y ^ (ρ.re - 1) :=
      sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hY0.le _)
    have hright : ∑ ρ ∈ (zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re), v ρ * Y ^ (ρ.re - 1) ≤
        ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) := by
      rw [hS', sum_filter (fun ρ => 0 < w k ψ ρ)]
      refine sum_le_sum fun ρ _ => ?_
      split_ifs with hρ
      · exact mul_le_mul_of_nonneg_right (hv ρ) (Real.rpow_nonneg hY0.le _)
      · simp [v, max_eq_right (le_of_not_gt hρ)]
    linarith only [hstart, hleft, hright, hYi]
  have hcount : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        (2 * Q⁻¹ ^ 3) ≤ 2 * Real.exp (-c / θ) := by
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
      _ ≤ 2 * Real.exp (-c / θ) := by linarith
  refine (sum_le_sum fun k hk => sum_le_sum fun ψ hp => hstep k hk ψ (mem_filter.mp hp).2).trans ?_
  simp only [sum_add_distrib]
  linarith only [hmassP, hcount]

open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma3MVSplit (mvWtilde)
open PrimeProduct731 (selectedShortCoefficient731 selected_remainder_sum731 gallagher_short_window731)
open ShortSumsExceptional1129 (exceptional_prime_window1129)

/-- Montgomery and Vaughan 1975 page 366 display 7.1 tilde. For case ii b,
Gallagher's short interval inequality and the absolute zero mass saving suffice.
The correction is at the selected zero and the prime cutoff is unchanged. -/
private theorem selected_mvW_decay_task750 (a : ℝ) (ha : 0 < a) :
    ∃ B cW δ₀ : ℝ, 0 < B ∧ 0 < cW ∧ 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 < X →
        let P := X ^ (6 * δ)
        ∀ (r : ℕ) (_ : NeZero r), (r : ℝ) ≤ P → SelectedRealZero a P r →
          ∀ (χ : DirichletCharacter ℂ r) (β : ℝ), χ.IsPrimitive → 0 < β →
            1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
            |mvWtilde β P X χ| ≤ B * Real.sqrt X * Real.exp (-cW / (6 * δ)) := by
  classical
  obtain ⟨C₁, θ₁, hC₁, hθ₁, hwindow⟩ := exceptional_prime_window1129
  obtain ⟨c, C₃, θ₃, hc, hC₃, hθ₃, hmass⟩ := selected_zero_mass_task750 a ha
  let B := (C₁ + 1) * C₃
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨10 * Real.pi * B, c, min (min θ₁ θ₃) (1 / 2) / 6, by positivity, hc,
    div_pos (lt_min (lt_min hθ₁ hθ₃) (by norm_num)) (by norm_num), ?_⟩
  intro δ hδ hδ₀
  have hθ : 0 < 6 * δ := by positivity
  have hθ' : 6 * δ < min (min θ₁ θ₃) (1 / 2) := by linarith
  have hθhalf : 6 * δ ≤ 1 / 2 := hθ'.le.trans (min_le_right _ _)
  obtain ⟨X₁, hX₁⟩ := hwindow (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨N₂, hN₂⟩ := hmass (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨max (max X₁ (N₂ : ℝ)) (max 16 (Real.exp (Real.log 2 / (6 * δ)))), ?_⟩
  intro X hX hX1 P r hrz hrP hsel χ β hp hβ0 hβcut hβ1 hzero
  let _ : NeZero r := hrz
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hrz.ne
  have hX16 : 16 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  let L : ℕ := ⌊X / (2 * P)⌋₊
  let N := ⌈X⌉₊
  let Q := (N : ℝ) ^ (6 * δ)
  have hP : (2 : ℝ) ≤ P := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      show P = X ^ (6 * δ) by rfl, Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    have hXexp : Real.exp (Real.log 2 / (6 * δ)) ≤ X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    exact (div_le_iff₀ hθ).mp ((Real.le_log_iff_exp_le hX0).mpr hXexp)
  have hP0 : 0 < P := by linarith
  have hXN : X ≤ N := Nat.le_ceil X
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hQ0 : 0 < Q := hP0.trans_le hPQ
  have hX₁' : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hN₂' : N₂ ≤ N := by
    exact_mod_cast ((le_max_right X₁ (N₂ : ℝ)).trans (le_max_left _ _)).trans (hX.trans hXN)
  have hw := hX₁ X hX₁' hP
  have hm := hN₂ N hN₂' P hP hPQ r hrz hrP hsel χ β hp hβcut hβ1 hzero
  -- the selected character is the only one with a real zero in the strip
  have huniq : ∀ k : ℕ, k < ⌊P⌋₊ → ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      ((k + 1 = r ∧ HEq ψ χ) ↔ (k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0)) := by
    intro k hk ψ hψ
    rcases hsel with ⟨_, hnone⟩ | ⟨hz', χ', β', hp', -, -, -, -, -, -, huq⟩
    · exact (hnone r hrz χ hr hrP hp β hβcut hβ1 hzero).elim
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
  -- The finite short window and its correction match the explicit formula coefficients.
  let M : (q : ℕ) → DirichletCharacter ℂ q → ℝ
    | 0 => fun _ => 0
    | k + 1 => fun ψ => C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3)
  have hM : ∀ q ∈ Icc 1 ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
      0 ≤ M q ψ ∧ ∀ m ∈ range (⌊X⌋₊ + 1 + L),
        ‖win (selectedShortCoefficient731 P X β χ q ψ) (⌊X⌋₊ + 1) L m‖ ≤
          M q ψ * ((L : ℝ) + X / P) := by
    intro q hq ψ hψ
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
  have hsum : (∑ q ∈ Icc 1 ⌊P⌋₊,
      ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1) ≤
        B * Real.exp (-c / (6 * δ)) := by
    let g : ℕ → ℝ := fun q => ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1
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
    calc _ ≤ C₁ * (C₃ * Real.exp (-c / (6 * δ))) := mul_le_mul_of_nonneg_left hm hC₁
      _ ≤ B * Real.exp (-c / (6 * δ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C₁ + 1) hC₃.le)
          (Real.exp_pos _).le
  have hPX : P ^ 2 ≤ X := by
    change (X ^ (6 * δ)) ^ (2 : ℕ) ≤ X
    rw [← Real.rpow_mul_natCast hX0.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num; linarith)
      _ = X := Real.rpow_one X
  let A (q : ℕ) (ψ : DirichletCharacter ℂ q) :=
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ n * eC (η * n)‖ ^ 2)
  have hW := selected_remainder_sum731 χ hp (X := X) (β := β) hP0.le hr hrP
  change (∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, A q ψ.1) =
    mvWtilde β P X χ at hW
  have hW₀ : 0 ≤ mvWtilde β P X χ := by
    rw [← hW]
    exact sum_nonneg fun q _ => finsum_nonneg fun ψ => Real.sqrt_nonneg _
  rw [abs_of_nonneg hW₀, ← hW]
  let K := 10 * Real.pi * Real.sqrt X
  have hrows (q : ℕ) (hq : q ∈ Icc 1 ⌊P⌋₊) :
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, A q ψ.1) ≤
        K * ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1 := by
    rw [mul_finsum]
    refine finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun ψ => ?_
    obtain ⟨hM₀, hMwin⟩ := hM q hq ψ.1 ψ.2
    exact gallagher_short_window731 hX16 (by linarith) hPX q (mem_Icc.mp hq).1 _ _ hM₀ hMwin
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊P⌋₊, K * ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1 :=
      sum_le_sum hrows
    _ = K * ∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1 :=
      (mul_sum _ _ _).symm
    _ ≤ K * (B * Real.exp (-c / (6 * δ))) := mul_le_mul_of_nonneg_left hsum (by dsimp [K]; positivity)
    _ = _ := by dsimp [K]; ring

open LeanLab.ExceptionalSet.U1539 (R1)
open Decomp527a (divisorError)
open DQLeafAbsentSelected (exp_neg_le_inv)
open DQLeafCoprimeSelected (singSeries)
open DQDisplay21P0082 (Itilde twistedSing)
open PrimeProduct731 (ordinary_truncation_small731 prime_product_mv_remainder_of_steps731 excWeight_hasSum731)

/-- Brüdern and Perelli 1998 page 363 case ii b, displays 20 and 21.
An even frequency from the upper half of the scale has a positive major arc
lower bound with the two explicit divisor errors retained. -/
private theorem caseIIb_major_lower_task750 (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A X₀ : ℝ, 0 < c ∧ 0 < A ∧
        ∀ X : ℝ, X₀ ≤ X → 1 < X →
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m → 1 < Int.gcd m r →
              (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) →
              c * X ≤ (R1 P X m).re + A * X * divisorError r P m := by
  obtain ⟨B, cW, δw, hB, hcW, hδw, hW⟩ := selected_mvW_decay_task750 a ha
  obtain ⟨C, hC, hA⟩ := prime_product_mv_remainder_of_steps731
    LeanLab.ExceptionalSet.MVSealedTwins1129.mv_64_tilde_remainder_twin excWeight_hasSum731 a ha
  obtain ⟨s, hs, hS⟩ := Prep1121SingSeries.singSeriesLowerHyp_split
  let H := C * (B + B ^ 2)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨min (min (1 / 100) δw) (s * cW / (96 * H)),
    lt_min (lt_min (by norm_num) hδw) (by positivity), ?_⟩
  intro δ hδ hd
  obtain ⟨⟨hd100, hdw⟩, hdwerr⟩ := by simpa only [lt_min_iff] using hd
  obtain ⟨XA, hA⟩ := hA δ hδ hd100
  obtain ⟨XW, hW⟩ := hW δ hδ hdw
  obtain ⟨XT, hT⟩ := ordinary_truncation_small731 hC (show 0 < s / 16 by positivity) hδ
  refine ⟨s / 8, C, max (max XA XW) XT, by positivity, hC, ?_⟩
  intro X hX₀ hX₁ P r hr hrP hsel m hmhalf hm hev hg hex
  have hX : 0 < X := by linarith
  have hXA : XA ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX₀
  have hXW : XW ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX₀
  have hXT : XT ≤ X := (le_max_right _ _).trans hX₀
  have hrne : r ≠ 1 := by rintro rfl; simp at hg
  obtain ⟨hrz, χ, β, hpr, hsq, hne, hb0, hbcut, hb1, hz, _⟩ :=
    Or.resolve_left hsel (fun h => hrne h.1)
  let _ : NeZero r := hrz
  have hm0 : (0 : ℤ) < m := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hm1 : 1 ≤ m := by omega
  let M := (m.toNat : ℝ) / (m.toNat.totient : ℝ)
  have hφ : 0 < (m.toNat.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m.toNat)
  have hM : 1 ≤ M := by
    change 1 ≤ (m.toNat : ℝ) / (m.toNat.totient : ℝ)
    rw [one_le_div hφ]
    exact_mod_cast Nat.totient_le m.toNat
  have hmS : s * X * M / 2 ≤ (m : ℝ) * singSeries m := by
    have hSm := hS m hm1 hev
    change s * M ≤ singSeries m at hSm
    calc
      _ = X / 2 * (s * M) := by ring
      _ ≤ (m : ℝ) * (s * M) := mul_le_mul_of_nonneg_right hmhalf.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSm (by positivity)
  have hA := hA X hXA hX₁ r hr hrne hrP hsel hrz χ β hpr hsq hne hb0 hbcut hb1 hz m hm1 hm hev hg
  have hW := hW X hXW hX₁ r hrz hrP hsel χ β hpr hb0 hbcut hb1 hz
  let W := mvWtilde β P X χ
  let e := Real.exp (-cW / (6 * δ))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcW.le) (by positivity))
  have hWterms := Lemma3MVSplit.w_terms_le W B X 1 e 1 hB.le hX.le zero_le_one le_rfl he he1
    (by simpa only [one_mul] using hW)
  have hesmall : e ≤ 6 * δ / cW := by
    simpa only [e, neg_div, one_div_div] using exp_neg_le_inv (show 0 < cW / (6 * δ) by positivity)
  have hHsmall : H * (6 * δ / cW) ≤ s / 16 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 96 * H)).mp hdwerr
    rw [← mul_div_assoc, div_le_iff₀ hcW]
    nlinarith
  -- The polynomial truncation and the short sum remainder each use the same budget.
  have hWerr : C * M * (W * Real.sqrt X + W ^ 2) ≤ X * M * s / 16 := by
    calc
      _ ≤ C * M * ((B + B ^ 2 * 1) * X * (1 * e)) :=
        mul_le_mul_of_nonneg_left hWterms (by positivity)
      _ = X * M * (H * e) := by dsimp [H]; ring
      _ ≤ X * M * (H * (6 * δ / cW)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hesmall hH.le) (by positivity)
      _ ≤ X * M * (s / 16) := mul_le_mul_of_nonneg_left hHsmall (by positivity)
      _ = _ := by ring
  have hTerr : C * (X ^ (1 + δ) / P) ≤ X * M * s / 16 := by
    refine (hT X hXT hX).trans ?_
    have h := mul_le_mul_of_nonneg_left hM (show 0 ≤ s / 16 * X by positivity)
    nlinarith
  have h21 := DQDisplay21P0082.display21_third χ m hm0.ne' hev hex
  have hI := DQDisplay21P0082.Itilde_abs_le β P hb1.le m hm0.le
  have hIprod : |Itilde β P m * twistedSing χ m| ≤ (m : ℝ) * singSeries m / 3 := by
    rw [abs_mul]
    calc
      _ ≤ (m : ℝ) * (singSeries m / 3) := mul_le_mul hI h21 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hA' : |(R1 P X m).re - ((m : ℝ) * singSeries m + Itilde β P m * twistedSing χ m)| ≤
      C * X * divisorError r P m + X * M * s / 8 :=
    hA.trans ((add_le_add (add_le_add le_rfl hTerr) hWerr).trans_eq (by ring))
  exact DQCaseIIbP0082.combine_ii_b s C X M _ _ _ _ _ hs hX.le hM hA' hIprod hmS le_rfl

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct750

end

-- Source LeanLab.ExceptionalSet.CoprimeSelected750
section
namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct750
open Real Finset Filter Topology
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open Decomp559b (SelectedRealZero)
open Decomp527a (divisorError selected_totient_small652)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open DQLeafAbsentSelected (exp_neg_le_inv)
open DQLeafCoprimeSelected (singSeries combine_ii_a)
open DQDisplay21P0082 (Itilde twistedSing)
open Lemma3MVSplit (mvWtilde)
open PrimeProduct731 (ordinary_truncation_small731)

/-- P0082 page 363 case ii a. The absolute short sum saving also
suffices when the even frequency is coprime to the selected conductor.
The conductor ratio is small at large cutoffs. -/
private theorem caseIIa_major_lower_task750 (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A X₀ : ℝ, 0 < c ∧ 0 < A ∧
        ∀ X : ℝ, X₀ ≤ X → 1 < X →
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m → r ≠ 1 → Int.gcd m r = 1 →
              c * X ≤ (R1 P X m).re + A * X * divisorError r P m := by
  obtain ⟨B, cW, δw, hB, hcW, hδw, hW⟩ := selected_mvW_decay_task750 a ha
  obtain ⟨C, hC, hArc⟩ := BPLemma3From71.expansion_with_mv_error_proved a ha
  obtain ⟨s, hs, hS⟩ := Prep1121SingSeries.singSeriesLowerHyp_split
  obtain ⟨Pᵣ, _, hRatio⟩ := selected_totient_small652 a (s / (8 * (C + 1))) ha (by positivity)
  let H := C * (B + B ^ 2)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨min (min (1 / 100) δw) (s * cW / (96 * H)),
    lt_min (lt_min (by norm_num) hδw) (by positivity), ?_⟩
  intro δ hδ hδs
  obtain ⟨⟨hδ100, hδW⟩, hδH⟩ := by simpa only [lt_min_iff] using hδs
  have hθ : 0 < 6 * δ := by positivity
  obtain ⟨P₀, hArc⟩ := hArc (6 * δ) hθ (by linarith)
  obtain ⟨XW, hW⟩ := hW δ hδ hδW
  obtain ⟨XT, hT⟩ := ordinary_truncation_small731 hC (show 0 < s / 16 by positivity) hδ
  obtain ⟨XP, hXP⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hθ).eventually_ge_atTop (max P₀ Pᵣ))
  refine ⟨s / 4, C, max (max XW XT) XP, by positivity, hC, ?_⟩
  intro X hX₀ hX₁ P r hr hrP hsel m hmhalf hm hev hrne hg
  have hX : 0 < X := by linarith
  have hXP' : XP ≤ X := (le_max_right _ _).trans hX₀
  obtain ⟨hP₀, hPᵣ⟩ := max_le_iff.mp (hXP X hXP')
  have hXW : XW ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX₀
  have hXT : XT ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX₀
  obtain ⟨hrz, χ, β, hpr, hsq, hne, hb0, hbcut, hb1, hz, _⟩ :=
    Or.resolve_left hsel (fun h => hrne h.1)
  let _ : NeZero r := hrz
  have hm0 : (0 : ℤ) < m := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hm1 : 1 ≤ m := by omega
  let M := (m.toNat : ℝ) / (m.toNat.totient : ℝ)
  let ρ := (r : ℝ) / (r.totient : ℝ) ^ 2
  have hφ : 0 < (m.toNat.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m.toNat)
  have hM : 1 ≤ M := (one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le m.toNat)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hmS : s * X * M / 2 ≤ (m : ℝ) * singSeries m := by
    have hSm := hS m hm1 hev
    change s * M ≤ singSeries m at hSm
    calc
      _ = X / 2 * (s * M) := by ring
      _ ≤ (m : ℝ) * (s * M) := mul_le_mul_of_nonneg_right hmhalf.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSm (by positivity)
  have hA := hArc X hX hP₀ r hr hrne hrP hsel hrz χ β hpr hsq hne hbcut hb1 hz m hm1 hm hev
  rw [show (6 * δ) / 6 = δ by ring] at hA
  let W := mvWtilde β P X χ
  let e := Real.exp (-cW / (6 * δ))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcW.le) (by positivity))
  have hWnorm := hW X hXW hX₁ r hrz hrP hsel χ β hpr hb0 hbcut hb1 hz
  have hWterms := Lemma3MVSplit.w_terms_le W B X 1 e 1 hB.le hX.le zero_le_one le_rfl he he1
    (by simpa only [one_mul] using hWnorm)
  have hesmall : e ≤ 6 * δ / cW := by
    simpa only [e, neg_div, one_div_div] using exp_neg_le_inv (show 0 < cW / (6 * δ) by positivity)
  have hHsmall : H * (6 * δ / cW) ≤ s / 16 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 96 * H)).mp hδH
    rw [← mul_div_assoc, div_le_iff₀ hcW]
    nlinarith
  have hWerr : C * M * (W * Real.sqrt X + W ^ 2) ≤ X * M * s / 16 := by
    calc
      _ ≤ C * M * ((B + B ^ 2 * 1) * X * (1 * e)) :=
        mul_le_mul_of_nonneg_left hWterms (by positivity)
      _ = X * M * (H * e) := by dsimp [H]; ring
      _ ≤ X * M * (H * (6 * δ / cW)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hesmall hH.le) (by positivity)
      _ ≤ X * M * (s / 16) := mul_le_mul_of_nonneg_left hHsmall (by positivity)
      _ = _ := by ring
  have hTerr : C * (X ^ (1 + δ) / P) ≤ X * M * s / 16 := by
    refine (hT X hXT hX).trans ?_
    have h := mul_le_mul_of_nonneg_left hM (show 0 ≤ s / 16 * X by positivity)
    nlinarith
  have hK : ‖χ (m : ZMod r)‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (DirichletCharacter.norm_le_one χ (m : ZMod r)) 2
  have hCross : C * X * ‖χ (m : ZMod r)‖ ^ 2 * r / (r.totient : ℝ) ^ 2 * M ≤ C * X * M * ρ := by
    calc
      _ = C * X * M * ρ * ‖χ (m : ZMod r)‖ ^ 2 := by dsimp [ρ]; ring
      _ ≤ C * X * M * ρ * 1 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = _ := mul_one _
  have hI := DQDisplay21P0082.Itilde_abs_le β P hb1.le m hm0.le
  have hSing := CaseIIaFromLemma3.twistedSing_abs_le_coprime hr χ m hm1 hg
  have hTwist : |Itilde β P m * twistedSing χ m| ≤ X * M * ρ := by
    rw [abs_mul]
    calc
      _ ≤ (m : ℝ) * (ρ * M) := mul_le_mul hI hSing (abs_nonneg _) (by positivity)
      _ ≤ X * (ρ * M) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  have hsmall : (C + 1) * X * M * ρ ≤ X * M * s / 8 := by
    have ht := (hRatio P hPᵣ r hsel).resolve_left hrne
    change ρ ≤ s / (8 * (C + 1)) at ht
    calc
      _ ≤ (C + 1) * X * M * (s / (8 * (C + 1))) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by field_simp
  have hbound : |(R1 P X m).re - (m : ℝ) * singSeries m| ≤
      C * X * divisorError r P m + (C + 1) * X * M * ρ + X * M * s / 8 := by
    have hsplit : (R1 P X m).re - (m : ℝ) * singSeries m =
        ((R1 P X m).re - ((m : ℝ) * singSeries m + Itilde β P m * twistedSing χ m)) +
          Itilde β P m * twistedSing χ m := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith only [hA, hWerr, hTerr, hCross, hTwist])
  exact combine_ii_a s C X M _ _ _ _ _ hs hX.le hM hbound hmS hsmall le_rfl

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct750

end

-- Source LeanLab.ExceptionalSet.SPLIT_leaf_absent_prime_window
section
namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
open Finset
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (sharpSum)
open LeanLab.Linnik.ExplicitFormula

/-- LEAF. Class MEDIUM. Montgomery and Vaughan 1975 page 357, display 4.2,
and Gallagher 1970 page 337, the individual short interval bound used in display 30.
The corrected prime sum for a single primitive character is bounded by its zero
weight and a remainder. The prime range stays `P < n ≤ X`.
AI wrote the Lean code. Goldbach is open. -/
private theorem leaf_absent_prime_window : ∃ C θ₀ : ℝ, 0 ≤ C ∧ 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 2 ≤ X ^ θ →
      let N := ⌈X⌉₊
      let P := X ^ θ
      let Q := (N : ℝ) ^ θ
      ∀ k < ⌊P⌋₊, ∀ χ : DirichletCharacter ℂ (k + 1), χ.IsPrimitive →
        ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
          ‖sharpSum P X χ x h‖ ≤ C * (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3) * (h + X / P) := by
  classical
  obtain ⟨C, θ₁, hC, hθ₁, hwindow⟩ := window_corr_bound
  refine ⟨16 * C, min θ₁ (1 / 2), by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  have hθhalf : θ ≤ 1 / 2 := hθ₀.le.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := hwindow θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max 16 N₀, ?_⟩
  intro X hX hP N P Q k hk χ hχ x h hx _ hh _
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
  have hXP1 : 1 ≤ X / P := by
    have : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    linarith
  let W := asmZ k χ 0 0 N Q + Q⁻¹ ^ 3
  have hW : 0 ≤ W := by
    have hY : (0 : ℝ) < (N : ℝ) / Q ^ 8 := by positivity
    have := asmZ_nonneg k χ 0 0 (by intro h; omega) hY
    exact add_nonneg this (by positivity)
  let f : ℕ → ℂ := fun n => corrCoef χ 0 0 n * (Real.log n : ℂ)
  have hshort : ∀ l u : ℕ, l ≤ u → u ≤ N → u - l ≤ H →
      ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * H := by
    intro l u hlu hu hlen
    let M := C * ((N : ℝ) / Q) / Real.log N * W
    have hM : ∀ v ∈ Icc l u, ‖∑ n ∈ Ioc l v, corrCoef χ 0 0 n‖ ≤ M := by
      intro v hv
      obtain ⟨hlv, hvu⟩ := mem_Icc.mp hv
      have hvN : v ≤ 2 * N + 2 := by omega
      have hlen' : v - l ≤ H := by omega
      have hvLen : (v : ℝ) - l ≤ (N : ℝ) / (2 * Q) := by
        have hvNat : ((v - l : ℕ) : ℝ) ≤ H := by exact_mod_cast hlen'
        rw [Nat.cast_sub hlv] at hvNat
        exact hvNat.trans (Nat.floor_le (by positivity))
      simpa only [M, W, asmZ] using
        hN₀ N hN k hkQ χ hχ 0 0 (fun h => by omega) v l hlv hvN hvLen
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
  let l := max ⌊P⌋₊ ⌊x - h⌋₊
  let u := min ⌊X⌋₊ ⌊x⌋₊
  have hcut : (Ioc ⌊P⌋₊ ⌊X⌋₊).filter (fun n : ℕ => x - h < (n : ℝ) ∧ (n : ℝ) ≤ x) =
      Ioc l u := by
    ext n
    simp only [mem_filter, mem_Ioc, l, u, max_lt_iff, le_min_iff]
    rw [Nat.le_floor_iff hx]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      exact ⟨⟨h₁, (Nat.floor_lt' (by omega)).2 h₃⟩, h₂, h₄⟩
    · rintro ⟨⟨h₁, h₃⟩, h₂, h₄⟩
      exact ⟨⟨h₁, h₂⟩, (Nat.floor_lt' (by omega)).1 h₃, h₄⟩
  have hχ1 : χ = 1 ↔ k + 1 = 1 := by
    have hcond : χ.conductor = k + 1 := hχ
    rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hcond]
  have hsum : sharpSum P X χ x h = ∑ n ∈ Ioc l u, f n := by
    unfold sharpSum
    rw [hcut]
    apply sum_congr rfl
    intro n hn
    have hnP : ⌊P⌋₊ < n := (le_max_left _ _).trans_lt (mem_Ioc.mp hn).1
    have hP1 : (1 : ℝ) ≤ P := by linarith
    have hfloor1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hP1)
    have hn1 : 1 < n := hfloor1.trans_lt hnP
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    have hmul : (1 / (Real.log n : ℂ)) * (Real.log n : ℂ) = 1 :=
      one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hln.ne')
    simp only [f, corrCoef, hχ1, Nat.add_one_ne_zero, false_and, ite_false, add_zero, hn1,
      ite_true, sub_mul, ite_mul, zero_mul, hmul]
    split_ifs <;> ring
  rw [hsum]
  by_cases hlu : l ≤ u
  · have hu : u ≤ N := (min_le_left _ _).trans (Nat.floor_le_ceil X)
    have hux : (u : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx)
    have hxl : x - h < (l : ℝ) + 1 := by
      have hfloor : (⌊x - h⌋₊ : ℝ) ≤ l := Nat.cast_le.mpr (le_max_right _ _)
      linarith [Nat.lt_floor_add_one (x - h)]
    have hlen : (u : ℝ) - l + H ≤ 2 * (h + X / P) := by linarith
    calc ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * ((u : ℝ) - l + H) :=
          leaf_absent_window_partition f hH0 (by positivity) hshort hlu hu
      _ ≤ (8 * C * W) * (2 * (h + X / P)) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = (16 * C) * W * (h + X / P) := by ring
  · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hlu), sum_empty, norm_zero]
    change 0 ≤ (16 * C) * W * (h + X / P)
    positivity

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

end

-- Source LeanLab.ExceptionalSet.SPLIT_leaf_absent_zero_strip
section
namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (NoExceptionalReal)
open LeanLab.PNTPort.DirichletZF
open LeanLab.Linnik.ExplicitFormula (page_zeta_box page_log_Bt_le)

/-- LEAF. Class EASY. Gallagher 1970 page 336, display 26, and Montgomery and Vaughan
1975 page 357, Lemma 4.1. Absence of a real zero at cutoff `P` implies a zero-free
strip for those same conductors up to height `T ≥ P`, after reducing the strip constant.
AI wrote the Lean code. Goldbach is open. -/
private theorem leaf_absent_zero_strip (a : ℝ) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ {P T : ℝ}, 2 ≤ P → P ≤ T → NoExceptionalReal a P →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ P → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≤ T → ρ.re < 1 - b / Real.log T := by
  obtain ⟨z, hz, hzeta⟩ := page_zeta_box
  obtain ⟨K, hK, hlog⟩ := page_log_Bt_le
  obtain ⟨c, c', hc, hc', hzf⟩ := zero_free_region_real
  let b := min a (min z (c / (2 * K)))
  have hb : 0 < b := lt_min ha (lt_min hz (by positivity))
  refine ⟨b, hb, ?_⟩
  intro P T hP hPT hnone q hq hqP χ hχ ρ hρ hheight
  have hT : 2 ≤ T := hP.trans hPT
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  by_contra! hnear
  by_cases hχone : χ = 1
  · have hq1 : q = 1 := by
      have hp := hχ
      rw [DirichletCharacter.isPrimitive_def, hχone, DirichletCharacter.conductor_one] at hp
      exact hp.symm
    subst q
    have hbz : b ≤ z := (min_le_right _ _).trans (min_le_left _ _)
    have hwidth := div_le_div_of_nonneg_right hbz hlogT.le
    rw [DirichletCharacter.LFunction_modOne_eq] at hρ
    exact hzeta hT ρ (by linarith) hheight hρ
  · rcases (hzf q χ hχone).1 ρ hρ with hregion | ⟨_, _, _, him⟩
    · have hBt : 0 < Real.log (Bt q ρ.im) := by
        linarith [one_le_log_Bt (N := q) ρ.im]
      have hcomp := hlog hT (hqP.trans hPT) hheight
      have hccomp := div_le_div_of_nonneg_left hc.le hBt hcomp
      have h2 : c / (K * Real.log T) = 2 * (c / (2 * K) / Real.log T) := by
        field_simp
      rw [h2] at hccomp
      have hbc : b ≤ c / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
      have hwidth := div_le_div_of_nonneg_right hbc hlogT.le
      have hpos : 0 < c / (2 * K) / Real.log T := by positivity
      linarith
    · have hwidth : b / Real.log T ≤ a / Real.log P := by
        refine (div_le_div_of_nonneg_right (min_le_left _ _) hlogT.le).trans ?_
        exact div_le_div_of_nonneg_left ha.le hlogP (Real.log_le_log (by linarith) hPT)
      have hr : ρ.re < 1 := by
        by_contra! hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχone) hge hρ
      have hreal : (ρ.re : ℂ) = ρ := by
        apply Complex.ext <;> simp [him]
      exact hnone q hq χ (Nat.one_le_iff_ne_zero.mpr hq.ne) hqP hχ ρ.re
        (by linarith) hr (hreal ▸ hρ)

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

end

-- Source LeanLab.ExceptionalSet.SPLIT_leaf_absent_zero_mass
section
namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
open Finset
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (NoExceptionalReal)
open LeanLab.Linnik.ExplicitFormula

/-- LEAF. Class MEDIUM. Gallagher 1970 page 338, estimate after display 30.
The multiplicity-weighted zero sum and the error per character have an exponential
saving. The auxiliary height and base are from the existing explicit formula proof.
AI wrote the Lean code. Goldbach is open. -/
private theorem leaf_absent_zero_mass (a : ℝ) (ha : 0 < a) :
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ → NoExceptionalReal a P →
        let Q := (N : ℝ) ^ θ
        ∑ k ∈ range ⌊P⌋₊,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
            (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3) ≤ C * Real.exp (-c / θ) := by
  classical
  obtain ⟨b, hb, hstrip⟩ := leaf_absent_zero_strip a ha
  obtain ⟨c, C, θ₁, hc, hC, hθ₁, hmass⟩ := zero_sum_density_layer b hb
  refine ⟨c, C + 2, min θ₁ (1 / 11), hc, by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  obtain ⟨N₁, hN₁⟩ := hmass θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max N₁ (max 2 ⌈Real.exp (c / θ ^ 2)⌉₊), ?_⟩
  intro N hN P hP hPQ hnone Q
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2n : 2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2n
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hθ11 : θ ≤ 1 / 11 := hθ₀.le.trans (min_le_right _ _)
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
  have hlog : c / θ ^ 2 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hN0).2
    have hn : ⌈Real.exp (c / θ ^ 2)⌉₊ ≤ N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hQi : Q⁻¹ ≤ Real.exp (-c / θ) := by
    dsimp [Q]
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hlog hθ.le
    have e : c / θ ^ 2 * θ = c / θ := by field_simp
    rw [e] at h
    rw [neg_div]
    linarith
  let S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ := fun k χ =>
    if k < ⌊P⌋₊ ∧ χ.IsPrimitive then (zerosTo χ (Q ^ 10)).filter (fun ρ => 0 < ρ.re) else ∅
  have hS : ∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ Q ^ 10 ∧ (|ρ.im| ≤ Q ^ 5 → ρ.re < 1 - b / Real.log (Q ^ 5)) := by
    intro k χ ρ hρ
    simp only [S] at hρ
    split_ifs at hρ with hcnd
    · obtain ⟨hρz, hρpos⟩ := mem_filter.mp hρ
      obtain ⟨⟨hzero, _, hne⟩, hheight⟩ := asm_mem_zerosTo hρz
      have hq : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hcnd.1)).trans (Nat.floor_le (by linarith))
      have hT : P ≤ Q ^ 5 := hPQ.trans (le_self_pow₀ hQ1 (by norm_num))
      refine ⟨hzero, hρpos, ?_, hheight, hstrip hP hT hnone (k + 1) hq χ hcnd.2 ρ hzero⟩
      by_contra! hge
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne) hge hzero
    · simp at hρ
  have hmass' := hN₁ N hN₁' S hS
  have hfloor : ⌊P⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_le_floor hPQ
  have hsub : range ⌊P⌋₊ ⊆ range ⌊Q⌋₊ := range_mono hfloor
  have hnonneg : ∀ k (χ : DirichletCharacter ℂ (k + 1)),
      0 ≤ ∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * Y ^ (ρ.re - 1) := by
    intro k χ
    exact sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
  have hmassP : ∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * Y ^ (ρ.re - 1) ≤ C * Real.exp (-c / θ) :=
    (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sum_nonneg (fun χ _ => hnonneg k χ)).trans hmass'
  have hstep : ∀ k ∈ range ⌊P⌋₊, ∀ χ : DirichletCharacter ℂ (k + 1), χ.IsPrimitive →
      asmZ k χ 0 0 N Q + Q⁻¹ ^ 3 ≤
        (∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * Y ^ (ρ.re - 1)) + 2 * Q⁻¹ ^ 3 := by
    intro k hk χ hχ
    have hS' : S k χ = (zerosTo χ (Q ^ 10)).filter (fun ρ => 0 < ρ.re) := by
      simp [S, mem_range.mp hk, hχ]
    rw [hS']
    have h := asm_zsum_split hχ (Q ^ 10) Y hY0 (fun ρ => (mult χ ρ : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun _ => le_rfl)
    simp only [asmZ, Nat.add_one_ne_zero, false_and, ite_false, sub_zero]
    change (∑ ρ ∈ zerosTo χ (Q ^ 10), (mult χ ρ : ℝ) * Y ^ (ρ.re - 1)) + _ ≤ _
    linarith
  have hcount : ∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        (2 * Q⁻¹ ^ 3) ≤ 2 * Real.exp (-c / θ) := by
    have hfloor' := (Nat.floor_le (by linarith : 0 ≤ P)).trans hPQ
    calc _ = ∑ k ∈ range ⌊P⌋₊,
          (((univ : Finset (DirichletCharacter ℂ (k + 1))).filter
            (fun χ => χ.IsPrimitive)).card : ℝ) * (2 * Q⁻¹ ^ 3) := by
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
      _ ≤ 2 * Real.exp (-c / θ) := by linarith
  refine (sum_le_sum fun k hk => sum_le_sum fun χ hχ => hstep k hk χ (mem_filter.mp hχ).2).trans ?_
  simp only [sum_add_distrib]
  linarith

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

end

-- Source LeanLab.ExceptionalSet.SPLIT_leaf_absent_gallagher
section
namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
open Finset
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (NoExceptionalReal)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (mv_gallagher_lemma43_input838)
open LeanLab.Linnik.ExplicitFormula (asmZ)

/-- Montgomery and Vaughan 1975 pages 357 and 358, Lemma 4.3 display 4.2,
in the exact no-exception form needed for their display 7.1. Use the per-character
window bound and sum its zero weights. AI wrote the Lean code. Goldbach is open. -/
private theorem absent_gallagher_43 : mv_gallagher_lemma43_input838 := by
  classical
  intro a ha
  obtain ⟨C, θ₁, hC, hθ₁, hwindow⟩ := leaf_absent_prime_window
  obtain ⟨c, D, θ₂, hc, hD, hθ₂, hmass⟩ := leaf_absent_zero_mass a ha
  refine ⟨c, (C + 1) * D, min θ₁ θ₂ / 6, hc, by positivity, by positivity, ?_⟩
  intro δ hδ hδ₀
  let θ := 6 * δ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < min θ₁ θ₂ := by dsimp [θ]; linarith
  obtain ⟨X₁, hX₁⟩ := hwindow θ hθ (hθ'.trans_le (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := hmass θ hθ (hθ'.trans_le (min_le_right _ _))
  refine ⟨max (max X₁ (N₂ : ℝ)) (max 2 (Real.exp (Real.log 2 / θ))), ?_⟩
  intro X hX hnone
  have hX₂ : (2 : ℝ) ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  let P := X ^ θ
  let N := ⌈X⌉₊
  let Q := (N : ℝ) ^ θ
  have hP : (2 : ℝ) ≤ P := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      show P = X ^ θ by rfl,
      Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    have hXexp : Real.exp (Real.log 2 / θ) ≤ X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    have hlog := (Real.le_log_iff_exp_le hX0).2 hXexp
    exact (div_le_iff₀ hθ).1 hlog
  have hXN : X ≤ N := Nat.le_ceil X
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hX₁' : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hN₂' : N₂ ≤ N := by
    exact_mod_cast ((le_max_right X₁ (N₂ : ℝ)).trans (le_max_left _ _)).trans (hX.trans hXN)
  have hw := hX₁ X hX₁' hP
  have hm := hN₂ N hN₂' P hP hPQ hnone
  let M : (r : ℕ) → DirichletCharacter ℂ r → ℝ
    | 0 => fun _ => 0
    | k + 1 => fun χ => C * (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3)
  refine ⟨M, ?_, ?_⟩
  · intro r hr hrP χ hχ x h hx hxX hh hhX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hkP : k < ⌊P⌋₊ := Nat.lt_of_succ_le (Nat.le_floor hrP)
    exact hw k hkP χ hχ x h hx hxX hh hhX
  · have hratio : c * Real.log X / Real.log P = c / θ := by
      have hlogX : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
      change c * Real.log X / Real.log (X ^ θ) = c / θ
      rw [Real.log_rpow hX0]
      field_simp
    change (∑ r ∈ Icc 1 ⌊P⌋₊,
        ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1) ≤
      (C + 1) * D * Real.exp (-(c * Real.log X / Real.log P))
    rw [hratio, ← neg_div]
    let f : ℕ → ℝ := fun r => ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1
    have hreindex : (∑ r ∈ Icc 1 ⌊P⌋₊, f r) = ∑ k ∈ range ⌊P⌋₊, f (k + 1) := by
      have hf : Icc 1 ⌊P⌋₊ = Ico (0 + 1) (⌊P⌋₊ + 1) := by
        ext n
        simp only [mem_Icc, mem_Ico, zero_add]
        omega
      rw [hf, ← sum_Ico_add', Nat.Ico_zero_eq_range]
    change (∑ r ∈ Icc 1 ⌊P⌋₊, f r) ≤ _
    rw [hreindex]
    have heq : ∑ k ∈ range ⌊P⌋₊, f (k + 1) = C * ∑ k ∈ range ⌊P⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
          (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [f, finsum_eq_sum_of_fintype, M, mul_sum]
      exact (Finset.sum_subtype _ (by simp)
        (fun χ : DirichletCharacter ℂ (k + 1) => C * (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3))).symm
    rw [heq]
    calc _ ≤ C * (D * Real.exp (-c / θ)) := mul_le_mul_of_nonneg_left hm hC
      _ ≤ (C + 1) * D * Real.exp (-c / θ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

end

namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (NoExceptionalReal singularSeries)
private def Lemma2NoExcSmallDelta : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      NoExceptionalReal a (X ^ (6 * δ)) →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ X →
        ‖R1 (X ^ (6 * δ)) X (m : ℤ) - (((m : ℝ) * singularSeries m : ℝ) : ℂ)‖ ≤
          K * ((m : ℝ) / (m.totient : ℝ)) * X *
            Real.exp (-(c₁ * Real.log X / Real.log (X ^ (6 * δ))))


private theorem mv_71_of_walls (hG43 : mv_gallagher_lemma43_input838) : ∀ a : ℝ, 0 < a → ∃ c₆ B δ₁ : ℝ, 0 < c₆ ∧ 0 < B ∧ 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      NoExceptionalReal a (X ^ (6 * δ)) →
      mvW (X ^ (6 * δ)) X ≤
        B * Real.sqrt X * Real.exp (-(c₆ * Real.log X / Real.log (X ^ (6 * δ)))) := by
  intro a ha
  obtain ⟨C, hC, hG⟩ := mv_gallagher_lemma42_step
  obtain ⟨c₃, B, δ₁, hc₃, hB, hδ₁, hL⟩ := hG43 a ha
  refine ⟨c₃, C * B, min δ₁ (1 / 100), hc₃, by positivity, lt_min hδ₁ (by norm_num), ?_⟩
  intro δ hδ hδm
  obtain ⟨X1, hX1⟩ := hG δ hδ (lt_of_lt_of_le hδm (min_le_right _ _))
  obtain ⟨X2, hX2⟩ := hL δ hδ (lt_of_lt_of_le hδm (min_le_left _ _))
  refine ⟨max X1 (max X2 0), ?_⟩
  intro X hX hno
  have hXa : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hXb : X2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX0 : 0 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  obtain ⟨M, hM, hsum⟩ := hX2 X hXb hno
  set P := X ^ (6 * δ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg hX0 _
  have hstep : ∀ r ∈ Icc 1 ⌊P⌋₊,
      ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, Wnorm P X χ.1 ≤
        C * Real.sqrt X * ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hrP : (r : ℝ) ≤ P := le_trans (by exact_mod_cast (mem_Icc.mp hr).2) (Nat.floor_le hP0)
    have : NeZero r := ⟨by omega⟩
    rw [mul_finsum]
    refine finsum_le_finsum (Set.toFinite _) (Set.toFinite _) (fun χ => ?_)
    exact hX1 X hXa r hr1 hrP χ.1 χ.2 (M r χ.1) (hM r hr1 hrP χ.1 χ.2)
  calc mvW P X ≤ ∑ r ∈ Icc 1 ⌊P⌋₊, C * Real.sqrt X *
          ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 := sum_le_sum hstep
    _ = C * Real.sqrt X * ∑ r ∈ Icc 1 ⌊P⌋₊,
          ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 := by rw [mul_sum]
    _ ≤ C * Real.sqrt X * (B * Real.exp (-(c₃ * Real.log X / Real.log P))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * B * Real.sqrt X * Real.exp (-(c₃ * Real.log X / Real.log P)) := by ring


/-- P0082 Lemma 2 for small `δ`, "Combine (6.17) and (7.1) of Montgomery & Vaughan".
PROVED from the seven leaves above: `X^{1+δ}P⁻¹ = X·X^{-5δ}` is below `X exp(-c₆/(6δ))` once
`log X ≥ c₆/(30δ²)`, and `W² ≤ B² X exp(-2c₆ log X / log P)`. -/
private theorem lemma2_from_gallagher838 (hG43 : mv_gallagher_lemma43_input838) : Lemma2NoExcSmallDelta := by
  intro a ha
  obtain ⟨CA, hCA, hA⟩ := mv_617
  obtain ⟨c₆, B, δ₁, hc₆, hB, hδ₁, hW⟩ := mv_71_of_walls hG43 a ha
  refine ⟨c₆, CA * (1 + B + B ^ 2), hc₆, by positivity, min δ₁ (1 / 100),
    lt_min hδ₁ (by norm_num), ?_⟩
  intro δ hδ hδm
  obtain ⟨XA, hXA⟩ := hA δ hδ (lt_of_lt_of_le hδm (min_le_right _ _))
  obtain ⟨XB, hXB⟩ := hW δ hδ (lt_of_lt_of_le hδm (min_le_left _ _))
  refine ⟨max (max XA XB) (max 2 (Real.exp (c₆ / (30 * δ ^ 2)))), ?_⟩
  intro X hX hno m hm hmX
  have hXa : XA ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXb : XB ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX2 : (2 : ℝ) ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXe : Real.exp (c₆ / (30 * δ ^ 2)) ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogP : Real.log (X ^ (6 * δ)) = 6 * δ * Real.log X := Real.log_rpow hX0 _
  have hratio : c₆ * Real.log X / Real.log (X ^ (6 * δ)) = c₆ / (6 * δ) := by
    rw [hlogP]; field_simp
  have hbA := hXA X hXa m hm hmX
  have hbW := hXB X hXb hno
  rw [hratio] at hbW ⊢
  set e := Real.exp (-(c₆ / (6 * δ))) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]; have : 0 < c₆ / (6 * δ) := by positivity
    linarith
  set W := mvW (X ^ (6 * δ)) X
  have hW0 : 0 ≤ W := sum_nonneg (fun r _ => finsum_nonneg (fun χ => Real.sqrt_nonneg _))
  set ρ := (m : ℝ) / (m.totient : ℝ)
  have hφ : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hρ1 : 1 ≤ ρ := by
    rw [le_div_iff₀ hφ, one_mul]; exact_mod_cast Nat.totient_le m
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hsq0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  -- the first error term
  have hE : X ^ (1 + δ) / X ^ (6 * δ) ≤ X * e := by
    rw [Real.rpow_def_of_pos hX0, Real.rpow_def_of_pos hX0, ← Real.exp_sub, he]
    have hsplit : Real.log X * (1 + δ) - Real.log X * (6 * δ) =
        Real.log X + -(5 * δ * Real.log X) := by ring
    rw [hsplit, Real.exp_add, Real.exp_log hX0]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hX0.le
    have hl : c₆ / (30 * δ ^ 2) ≤ Real.log X := by
      rw [← Real.log_exp (c₆ / (30 * δ ^ 2))]
      exact Real.log_le_log (Real.exp_pos _) hXe
    have h30 : c₆ / (6 * δ) = 5 * δ * (c₆ / (30 * δ ^ 2)) := by field_simp; ring
    rw [h30]
    have : 5 * δ * (c₆ / (30 * δ ^ 2)) ≤ 5 * δ * Real.log X :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    linarith
  -- the W terms
  have hW1 : W * Real.sqrt X ≤ B * X * e := by
    calc W * Real.sqrt X ≤ B * Real.sqrt X * e * Real.sqrt X :=
          mul_le_mul_of_nonneg_right hbW hsq0
      _ = B * X * e := by linear_combination (B * e) * hsq
  have hW2 : W ^ 2 ≤ B ^ 2 * X * e := by
    have h1 : W ^ 2 ≤ (B * Real.sqrt X * e) ^ 2 := pow_le_pow_left₀ hW0 hbW 2
    have h2 : (B * Real.sqrt X * e) ^ 2 = B ^ 2 * X * (e * e) := by
      linear_combination (B ^ 2 * e ^ 2) * hsq
    have h3 : B ^ 2 * X * (e * e) ≤ B ^ 2 * X * e := by
      have : e * e ≤ e := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  calc _ ≤ CA * (X ^ (1 + δ) / X ^ (6 * δ)) + CA * ρ * (W * Real.sqrt X + W ^ 2) := hbA
    _ ≤ CA * (ρ * (X * e)) + CA * ρ * (B * X * e + B ^ 2 * X * e) := by
        have hXe0 : 0 ≤ X * e := by positivity
        gcongr
        calc X ^ (1 + δ) / X ^ (6 * δ) ≤ X * e := hE
          _ ≤ ρ * (X * e) := by nlinarith
    _ = CA * (1 + B + B ^ 2) * ρ * X * e := by ring

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
private theorem absent_major_formula : Lemma2MVSplit.Lemma2NoExcSmallDelta :=
  Lemma2MVSplit.lemma2_from_gallagher838 absent_gallagher_43
end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b
open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)


/-- P0082 page 358 Lemma 2 and page 362 case i. The ordinary expansion bounds both even window frequencies. -/
theorem leaf_absent_selected838 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  apply leaf_absent_selected_of_major_formula838 γ a (by linarith)
  obtain ⟨b, K, hb, hK, d, hd, h⟩ := AbsentSelected732.absent_major_formula a ha
  refine ⟨b, K, d, hb, hK, hd, fun δ hδ hdδ => ?_⟩
  obtain ⟨X₀, hX₀⟩ := h δ hδ hdδ
  refine ⟨X₀, ?_⟩
  intro X hX P hs
  refine hX₀ X hX ?_
  rcases hs with ⟨_, hfree⟩ | ⟨_, χ, _, _, _, hne, _⟩
  · exact hfree
  · exact absurd (DirichletCharacter.level_one χ) hne

/-- P0082 page 363 case ii a after display 20. The upper half estimate applies to both even window frequencies. -/
theorem leaf_coprime_selected838 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              r ≠ 1 → Int.gcd (nu γ n + j) r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  exact leaf_selected_window_by_parity838 γ a (by linarith)
    (fun r _ => r ≠ 1) (fun r m => Int.gcd m r = 1) (PrimeProduct750.caseIIa_major_lower_task750 a ha)

/-- P0082 page 363 case ii b and display 21. The upper half estimate applies to both even window frequencies. -/
theorem leaf_prime_product_selected838 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              1 < Int.gcd (nu γ n + j) r →
                (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + j) →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  exact leaf_selected_window_by_parity838 γ a (by linarith)
    (fun r m => 1 < Int.gcd m r)
    (fun r m => ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) (PrimeProduct750.caseIIb_major_lower_task750 a ha)

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b
open Real Finset Filter
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (Itilde twistedSing singFactor)

/- The two coefficients are the actual functions from displays 12 and 13. -/
end LeanLab.ExceptionalSet.UpJ200.Decomp559b

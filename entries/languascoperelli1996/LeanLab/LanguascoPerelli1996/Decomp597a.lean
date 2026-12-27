module

public import Mathlib
public import LeanLab.LanguascoPerelli1996.SPLIT_Decomp597a_828

/-!
P0071 pages 353 and 354, Theorem 2, and page 359, corrected log fourth power.
KPP1993 pages 279 through 281, displays 12 through 18.
KPP1995 corrigendum pages 215 and 216, corrected display 18.
Every lemma marked LEAF is proved; nothing is admitted.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LanguascoPerelli1996.Decomp597a
open Real Filter Topology ArithmeticFunction MeasureTheory Finset

/-- P0071 page 353 display 7, exact coefficient identity behind KPP1993 display 13. -/
theorem coefficient_split (X Q : ℝ) (m : ℕ) :
    fullCoefficient X m - mainTerm X m + majorError X Q m =
      minorCoefficient X Q m - (representationCount X m : ℂ) * tail (cutoff X Q) m := by
  unfold majorError minorCoefficient
  ring

/-- P0071 page 353 display 7, the proved finite norm split with its implicit constant two. -/
theorem display13 (X Q H : ℝ) :
    ∑ m ∈ evenInterval X H, ‖fullCoefficient X m - mainTerm X m + majorError X Q m‖ ^ 2 ≤
      2 * (∑ m ∈ evenInterval X H, ‖minorCoefficient X Q m‖ ^ 2) +
      2 * ∑ m ∈ evenInterval X H,
        ‖(representationCount X m : ℂ) * tail (cutoff X Q) m‖ ^ 2 :=
  Arithmetic597.display13 _ _ _ _ _ _ (fun m _ => coefficient_split X Q m)

/-- LEAF KPP1993 page 280 display 14, Ramanujan tail reduction to the two divisor envelopes.
The absolute convergence and squarefree Ramanujan identity are proved in the imported files. -/
theorem ramanujan_divisor_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, Real.exp 1 ≤ P → ∀ m : ℕ, 0 < m →
      ‖tail P m‖ ≤ C * (largeDivisor P m + smallDivisor P m) := by
  obtain ⟨K, hK, hrecip⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  refine ⟨2 * K, by positivity, ?_⟩
  intro P hP m hm
  have hPpos := (Real.exp_pos 1).trans_le hP
  let f := fun q : ℕ => if P < (q : ℝ) then (muPhi q : ℂ) ^ 2 * ramanujan q m else 0
  have hf (s : Finset ℕ) : ∑ q ∈ s, ‖f q‖ ≤ K * (2 * largeDivisor P m + smallDivisor P m) :=
    leaf_finite_ramanujan_envelope P hPpos m hm K hK.le hrecip s
  have hn : 0 ≤ smallDivisor P m := by
    unfold smallDivisor
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity))
  change ‖∑' q, f q‖ ≤ _
  calc
    _ ≤ ∑' q, ‖f q‖ := norm_tsum_le_tsum_norm (summable_of_sum_le (fun _ => norm_nonneg _) hf)
    _ ≤ K * (2 * largeDivisor P m + smallDivisor P m) :=
      Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hf
    _ ≤ _ := by nlinarith [mul_nonneg hK.le hn]

/-- LEAF KPP1993 page 280 display 15, large divisor second moment after dyadic summation. -/
theorem large_divisor_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X H P : ℝ, 4 ≤ X → 2 ≤ H → H ≤ X →
      Real.exp 1 ≤ P → P ^ 2 ≤ H →
      ∑ m ∈ evenInterval X H, largeDivisor P m ^ 2 ≤
        C * (H * Real.log P / P ^ 2 + Real.log X ^ 2) := by
  obtain ⟨A, hA, hkernel⟩ := leaf_large_gcd_moment
  obtain ⟨B, hB, hsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  refine ⟨A + 18 * B ^ 2, by positivity, ?_⟩
  intro X H P hX hH hHX hP hPH
  let N := ⌊2 * X⌋₊
  let D := (Icc 1 N).filter (fun d : ℕ => P < (d : ℝ))
  let f : ℕ → ℝ := fun d => 1 / (d.totient : ℝ)
  have hX₀ : 0 ≤ X := by linarith
  have hL : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (show (3 : ℝ) ≤ X by linarith))
    simpa only [Real.log_exp] using h
  have hsumD : ∑ k ∈ D, f k ≤ 3 * B * Real.log X := by
    have hN : (0 : ℝ) < N := by
      have : (1 : ℕ) ≤ N := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ 2 * X by push_cast; linarith)
      exact_mod_cast this
    have hlog : Real.log (N : ℝ) ≤ Real.log 2 + Real.log X := by
      have hh := Real.log_le_log hN (Nat.floor_le (show 0 ≤ 2 * X by positivity))
      rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : X ≠ 0)] at hh
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two.le
      simpa only [Real.log_exp] using hh
    calc
      _ ≤ ∑ k ∈ Icc 1 N, f k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ B * (1 + Real.log (N : ℝ)) := hsum _
      _ ≤ B * (3 * Real.log X) := mul_le_mul_of_nonneg_left (by linarith) hB.le
      _ = _ := by ring
  have hM (m : ℕ) (hm : m ∈ evenInterval X H) :
      largeDivisor P m ≤ ∑ k ∈ D with k ∣ m, f k := by
    unfold largeDivisor
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨hkm, _, hkP⟩ := mem_filter.mp hk
      have hd := Nat.dvd_of_mem_divisors hkm
      have hmp : 0 < m := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hkm).2
      have hmU : m ≤ N := by
        have htop : (m : ℝ) ≤ X + H := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hm).1).2).trans
          (Nat.floor_le (by linarith : 0 ≤ X + H))
        exact Nat.le_floor (by linarith)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hkm,
        (Nat.le_of_dvd hmp hd).trans hmU⟩, hkP⟩, hd⟩
    · intro k _ _
      positivity
  have hm₀ (m : ℕ) : 0 ≤ largeDivisor P m := by
    unfold largeDivisor
    exact sum_nonneg (fun _ _ => by positivity)
  have hDpos (k : ℕ) (hk : k ∈ D) : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
  have hbound := leaf_evenInterval_divisor_moment X H (by linarith) D f hDpos
    (fun _ _ => by positivity)
  calc
    _ ≤ ∑ m ∈ evenInterval X H, (∑ k ∈ D with k ∣ m, f k) ^ 2 :=
      sum_le_sum (fun m hm => pow_le_pow_left₀ (hm₀ m) (hM m hm) 2)
    _ ≤ ∑ k ∈ D, ∑ l ∈ D, f k * f l * (H / Nat.lcm k l + 2) := hbound
    _ = H * (∑ k ∈ D, ∑ l ∈ D, (k.gcd l : ℝ) * (1 / ((k : ℝ) * k.totient)) *
          (1 / ((l : ℝ) * l.totient))) + 2 * (∑ k ∈ D, f k) ^ 2 := by
      calc
        _ = ∑ k ∈ D, ∑ l ∈ D, (H * (f k * f l / Nat.lcm k l) + 2 * (f k * f l)) := by
          apply sum_congr rfl
          intro k hk
          apply sum_congr rfl
          intro l hl
          ring
        _ = _ := by
          simp only [sum_add_distrib, ← mul_sum]
          congr 1
          · congr 1
            apply sum_congr rfl
            intro k hk
            apply sum_congr rfl
            intro l hl
            exact leaf_large_lcm_kernel k l (hDpos k hk) (hDpos l hl)
          · rw [← sum_mul, ← sq]
    _ ≤ H * (A * Real.log P / P ^ 2) + 2 * (3 * B * Real.log X) ^ 2 := by
      apply add_le_add (mul_le_mul_of_nonneg_left (hkernel P N hP) (by linarith))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) hsumD 2) (by norm_num)
    _ ≤ _ := by
      have hv : 0 ≤ H * Real.log P / P ^ 2 := by
        have : 0 ≤ Real.log P := Real.log_nonneg (by linarith [Real.exp_one_gt_two])
        positivity
      have h₁ := mul_nonneg hA (sq_nonneg (Real.log X))
      have h₂ := mul_nonneg (sq_nonneg B) hv
      ring_nf at h₁ h₂ ⊢
      linarith

/-- LEAF KPP1993 page 280 display 16, small divisor second moment after the lcm sum. -/
theorem small_divisor_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X H P : ℝ, 4 ≤ X → 2 ≤ H → H ≤ X →
      Real.exp 1 ≤ P → P ^ 2 ≤ H →
      ∑ m ∈ evenInterval X H, smallDivisor P m ^ 2 ≤
        C * H * Real.log P ^ 3 / P ^ 2 := by
  obtain ⟨C, hC, hsmall⟩ := leaf_small_gcd_moment
  refine ⟨24 * C, by positivity, ?_⟩
  intro X H P hX hH hHX hP hPH
  have hPpos : 0 < P := (Real.exp_pos 1).trans_le hP
  have hlogP : 1 ≤ Real.log P := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hP
  let N := ⌊P⌋₊
  let D := Finset.Icc 1 N
  let f : ℕ → ℝ := fun k => (k : ℝ) / k.totient
  have hN₀ : 0 < N := by
    exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ P by push_cast; linarith [Real.exp_one_gt_two])
  have hlog : 1 + Real.log (N : ℝ) ≤ 2 * Real.log P := by
    have h := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast hN₀)
      (Nat.floor_le hPpos.le)
    linarith
  have hL₀ : 0 ≤ 1 + Real.log (N : ℝ) := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN₀)
    linarith
  have hM (m : ℕ) : smallDivisor P m ≤ (1 / P) * ∑ k ∈ D with k ∣ m, f k := by
    unfold smallDivisor
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨hkm, _, hkP⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hkm, Nat.le_floor hkP⟩,
        Nat.dvd_of_mem_divisors hkm⟩
    · intro k _ _
      positivity
  have hm₀ (m : ℕ) : 0 ≤ smallDivisor P m := by
    unfold smallDivisor
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity))
  have hmoment := leaf_evenInterval_divisor_moment X H (by linarith) D f
    (fun k hk => (mem_Icc.mp hk).1) (fun k _ => by positivity)
  calc
    _ ≤ ∑ m ∈ evenInterval X H, ((1 / P) * ∑ k ∈ D with k ∣ m, f k) ^ 2 :=
      sum_le_sum (fun m _ => pow_le_pow_left₀ (hm₀ m) (hM m) 2)
    _ = (1 / P) ^ 2 * ∑ m ∈ evenInterval X H, (∑ k ∈ D with k ∣ m, f k) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_pow ..)
    _ ≤ (1 / P) ^ 2 * (∑ k ∈ D, ∑ l ∈ D, f k * f l * (H / Nat.lcm k l + 2)) :=
      mul_le_mul_of_nonneg_left hmoment (sq_nonneg _)
    _ ≤ (1 / P) ^ 2 * (∑ k ∈ D, ∑ l ∈ D,
          3 * H * ((k.gcd l : ℝ) * (1 / (k.totient : ℝ)) * (1 / (l.totient : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro l hl
      have hkp : (k : ℝ) ≤ P := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans
        (Nat.floor_le hPpos.le)
      have hlp : (l : ℝ) ≤ P := (Nat.cast_le.mpr (mem_Icc.mp hl).2).trans
        (Nat.floor_le hPpos.le)
      have hlcm : (Nat.lcm k l : ℝ) ≤ H := by
        have hkl : (Nat.lcm k l : ℝ) ≤ (k : ℝ) * (l : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (mem_Icc.mp hk).1 (mem_Icc.mp hl).1)
            (Nat.lcm_dvd_mul k l)
        grw [hkl, hkp, hlp]
        simpa only [sq] using hPH
      have hpos : (0 : ℝ) < Nat.lcm k l := by
        exact_mod_cast Nat.lcm_pos (mem_Icc.mp hk).1 (mem_Icc.mp hl).1
      have hcount : H / Nat.lcm k l + 2 ≤ 3 * (H / Nat.lcm k l) := by
        linarith [(le_div_iff₀ hpos).mpr (by simpa using hlcm : (1 : ℝ) * Nat.lcm k l ≤ H)]
      calc
        _ ≤ f k * f l * (3 * (H / Nat.lcm k l)) :=
          mul_le_mul_of_nonneg_left hcount (by dsimp [f]; positivity)
        _ = 3 * H * (f k * f l / Nat.lcm k l) := by ring
        _ = _ := by rw [leaf_small_lcm_kernel k l (mem_Icc.mp hk).1 (mem_Icc.mp hl).1]
    _ = (1 / P) ^ 2 * (3 * H) * (∑ k ∈ D, ∑ l ∈ D,
          (k.gcd l : ℝ) * (1 / (k.totient : ℝ)) * (1 / (l.totient : ℝ))) := by
      simp only [mul_sum, mul_assoc]
    _ ≤ (1 / P) ^ 2 * (3 * H) * (C * (1 + Real.log (N : ℝ)) ^ 3) :=
      mul_le_mul_of_nonneg_left (hsmall N) (by positivity)
    _ ≤ (1 / P) ^ 2 * (3 * H) * (C * (2 * Real.log P) ^ 3) := by
      gcongr
    _ = _ := by ring

/-- KPP1993 pages 279 and 280 Lemma 2, from three arithmetic lemmas proved above. -/
theorem lemma2 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X H P : ℝ, 4 ≤ X → 2 ≤ H → H ≤ X →
      Real.exp 1 ≤ P → P ^ 2 ≤ H →
      ∑ m ∈ evenInterval X H, ‖tail P m‖ ^ 2 ≤
        C * (H * Real.log P ^ 3 / P ^ 2 + Real.log X ^ 2) := by
  obtain ⟨A, hA, ha⟩ := ramanujan_divisor_envelope
  obtain ⟨B, hB, hb⟩ := large_divisor_moment
  obtain ⟨C, hC, hc⟩ := small_divisor_moment
  refine ⟨2 * A ^ 2 * (B + C), by positivity, ?_⟩
  intro X H P hX hH hHX hP hPH
  have hX0 : 0 ≤ X := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hP0 : 0 < P := (Real.exp_pos 1).trans_le hP
  have hlog : 1 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos 1) hP
    simpa only [Real.log_exp] using this
  have hlog3 : Real.log P ≤ Real.log P ^ 3 := by
    simpa using pow_le_pow_right₀ hlog (by norm_num : 1 ≤ 3)
  have hlarge : (∑ m ∈ evenInterval X H, largeDivisor P m ^ 2) ≤
      B * (H * Real.log P ^ 3 / P ^ 2 + Real.log X ^ 2) := by
    refine (hb X H P hX hH hHX hP hPH).trans ?_
    gcongr
  have hsmall : (∑ m ∈ evenInterval X H, smallDivisor P m ^ 2) ≤
      C * (H * Real.log P ^ 3 / P ^ 2 + Real.log X ^ 2) := by
    have hh := hc X H P hX hH hHX hP hPH
    calc
      _ ≤ C * (H * Real.log P ^ 3 / P ^ 2) := by simpa only [mul_div_assoc, mul_assoc] using hh
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC
  have hh := Arithmetic597.lemma2_arithmetic (evenInterval X H) (tail P)
    (largeDivisor P) (smallDivisor P)
    (fun m hm => ha P hP m (by
      have hmX : X ≤ (m : ℝ) := Nat.ceil_le.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      exact_mod_cast (show (0 : ℝ) < m by linarith))) hlarge hsmall
  convert hh using 1; ring

/-- P0071 page 353, the stopped integer representation count is at most 2X. -/
theorem representationCount_le {X : ℝ} (hX : 4 ≤ X) (m : ℕ) :
    (representationCount X m : ℝ) ≤ 2 * X := by
  let s := (((Finset.Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊) ×ˢ (Finset.Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊)).filter
    fun p => p.1 + p.2 = m)
  have hc : s.card ≤ (Finset.Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq heq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      apply Prod.ext heq
      omega
  have hceil : 1 ≤ ⌈X / 4⌉₊ := by
    apply Nat.one_le_ceil_iff.mpr
    linarith
  have hcard : (Finset.Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊).card ≤ ⌊2 * X⌋₊ := by
    rw [Nat.card_Icc]
    omega
  have hh : representationCount X m ≤ ⌊2 * X⌋₊ := hc.trans hcard
  have hhR : (representationCount X m : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) := by exact_mod_cast hh
  exact hhR.trans (Nat.floor_le (by linarith : 0 ≤ 2 * X))

/-- P0071 page 353 before display 7, the actual stopped representation count has size at least X over four. -/
theorem representationCount_lower {X : ℝ} (hX : 16 ≤ X) {m : ℕ}
    (hmX : X ≤ (m : ℝ)) (hm2X : (m : ℝ) ≤ 2 * X) :
    X / 4 ≤ (representationCount X m : ℝ) := by
  let l := ⌈X / 4⌉₊
  let b := ⌊2 * X⌋₊
  have hlR : (l : ℝ) < X / 4 + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ X / 4)
  have hml : 2 * l ≤ m := by
    have hh : (2 : ℝ) * l ≤ m := by linarith
    exact_mod_cast hh
  have hmb : m ≤ b := Nat.le_floor hm2X
  have heq : representationCount X m = (Finset.Icc l (m - l)).card := by
    unfold representationCount
    change (((Finset.Icc l b ×ˢ Finset.Icc l b).filter fun p => p.1 + p.2 = m).card) = _
    symm
    apply Finset.card_bij (fun n _ => (n, m - n))
    · intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hn0 : n ≤ m := by omega
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_product.mpr
        constructor <;> apply Finset.mem_Icc.mpr <;> constructor <;> omega
      · simp only
        omega
    · intro n hn k hk he
      exact congrArg Prod.fst he
    · intro p hp
      obtain ⟨hp, hsum⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hp1l, hp1b⟩ := Finset.mem_Icc.mp hp1
      obtain ⟨hp2l, hp2b⟩ := Finset.mem_Icc.mp hp2
      refine ⟨p.1, Finset.mem_Icc.mpr ⟨hp1l, by omega⟩, ?_⟩
      apply Prod.ext
      · rfl
      · simp only
        omega
  have hcount : representationCount X m = m + 1 - 2 * l := by
    rw [heq, Nat.card_Icc]
    omega
  have hs : 2 * l ≤ m + 1 := by omega
  rw [hcount, Nat.cast_sub hs]
  push_cast
  linarith

/-- KPP1993 page 281 display 17 in the stopped normalization of P0071 page 353. -/
theorem display17 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X H P : ℝ, 4 ≤ X → 2 ≤ H → H ≤ X →
      Real.exp 1 ≤ P → P ^ 2 ≤ H →
      ∑ m ∈ evenInterval X H, ‖(representationCount X m : ℂ) * tail P m‖ ^ 2 ≤
        C * X ^ 2 * (H * Real.log P ^ 3 / P ^ 2 + Real.log X ^ 2) := by
  obtain ⟨C, hC, hc⟩ := lemma2
  refine ⟨4 * C, by positivity, ?_⟩
  intro X H P hX hH hHX hP hPH
  have hh := Arithmetic597.display17 (evenInterval X H)
    (fun m => (representationCount X m : ℝ)) (tail P)
    (fun m _ => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact representationCount_le hX m)
    (hc X H P hX hH hHX hP hPH)
  simpa only [Complex.ofReal_natCast] using (show
      (∑ m ∈ evenInterval X H, ‖((representationCount X m : ℝ) : ℂ) * tail P m‖ ^ 2) ≤
        (4 * C) * X ^ 2 * (H * Real.log P ^ 3 / P ^ 2 + Real.log X ^ 2) by nlinarith [hh])

/-- LEAF P0071 page 353 display 8, corrected KPP1993 display 12.
The general character Lemma 1 has log fourth power, as corrected on P0071 page 359.
Its major arc error is sqrt of P over Q times X log squared X plus P Q.
With P equal to Q over log to the ten this is at most a constant times X over log cubed X. -/
theorem corrected_major_arc_raw :
    GRH → ∃ A B X0 : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ X Q : ℝ, X0 ≤ X → 16 ≤ X →
      Real.exp 1 ≤ cutoff X Q → Q ≤ X ^ (1 / 2 : ℝ) / 2 →
      ∀ m ∈ evenInterval X (4 * Q ^ 2), ‖majorError X Q m‖ ≤
        A * Real.sqrt (cutoff X Q / Q * Real.log X ^ 4) * X + B * cutoff X Q * Q := by
  intro hGRH
  obtain ⟨A, X0, hA, hR⟩ := leaf_major_model_remainder hGRH
  obtain ⟨B, hB, hM⟩ := leaf_major_model_completion
  refine ⟨A, B, X0, hA, hB, ?_⟩
  intro X Q hX0 hX hP hQ m hm
  have hmX : X ≤ (m : ℝ) := Nat.ceil_le.mp (mem_Icc.mp (mem_filter.mp hm).1).1
  have hmpos : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hP₀ := (Real.exp_pos 1).le.trans hP
  let main : ℂ := (representationCount X m : ℂ) *
    (∑ q ∈ range (⌊cutoff X Q⌋₊ + 1), (muPhi q : ℂ) ^ 2 * ramanujan q m)
  have heq : majorError X Q m = main - majorCoefficient X Q m := by
    unfold majorError mainTerm
    rw [← mul_sub, leaf_truncated_singular_series _ hP₀ m hmpos]
  rw [heq]
  calc
    _ ≤ ‖main - majorModelCoefficient X Q m‖ + ‖majorModelCoefficient X Q m - majorCoefficient X Q m‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B * cutoff X Q * Q + A * Real.sqrt (cutoff X Q / Q * Real.log X ^ 4) * X := by
      rw [norm_sub_rev (majorModelCoefficient X Q m)]
      exact add_le_add (hM X Q hX hP hQ m hm) (hR X Q hX0 hX hP hQ m hm)
    _ = _ := add_comm _ _

/-- P0071 page 353 display 8, parameter arithmetic using the corrected log fourth power input. -/
theorem corrected_major_arc :
    GRH → ∃ C X0 : ℝ, 0 ≤ C ∧ ∀ X Q : ℝ, X0 ≤ X → 16 ≤ X →
      Real.exp 1 ≤ cutoff X Q → Q ≤ X ^ (1 / 2 : ℝ) / 2 →
      ∀ m ∈ evenInterval X (4 * Q ^ 2), ‖majorError X Q m‖ ≤ C * X / Real.log X ^ 3 := by
  intro hGRH
  obtain ⟨A, B, X0, hA, hB, hh⟩ := corrected_major_arc_raw hGRH
  refine ⟨A + B, X0, by positivity, ?_⟩
  intro X Q hX0 hX hP hQ m hm
  have hXpos : 0 < X := by linarith
  have hlog : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ X := le_trans Real.exp_one_lt_three.le (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hQpos : 0 < Q := by
    have hPc : 0 < Q / Real.log X ^ 10 := (Real.exp_pos 1).trans_le hP
    exact (div_pos_iff_of_pos_right (by positivity : 0 < Real.log X ^ 10)).mp hPc
  have hQQ : Q ^ 2 ≤ X := by
    have := Arithmetic597.short_interval_geometry hXpos.le hQpos.le hQ
    nlinarith
  have hPpos : 0 < cutoff X Q := (Real.exp_pos 1).trans_le hP
  have hsqrt : Real.sqrt (cutoff X Q / Q * Real.log X ^ 4) =
      Real.sqrt (cutoff X Q / Q) * Real.log X ^ 2 := by
    rw [Real.sqrt_mul (div_nonneg hPpos.le hQpos.le),
      show Real.log X ^ 4 = (Real.log X ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hraw := hh X Q hX0 hX hP hQ m hm
  rw [hsqrt] at hraw
  apply Arithmetic597.corrected_display12_scalar (P := cutoff X Q) hXpos.le hQpos hlog hA hB hQQ rfl
  convert hraw using 1 <;> ring

/-- LEAF P0071 page 353 display 9 from KPP1993 page 281 display 18.
The corrected Fejer kernel argument is in the 1995 corrigendum pages 215 and 216.
The elementary T term is included as the additive X to two plus delta contribution. -/
theorem corrected_display18 :
    GRH → ∀ δ : ℝ, 0 < δ → ∃ C X0 : ℝ, 0 ≤ C ∧
      ∀ X Q M : ℝ, X0 ≤ X → 16 ≤ X → Real.exp 1 ≤ cutoff X Q →
      Q ≤ X ^ (1 / 2 : ℝ) / 2 → 0 ≤ M →
      (∀ (q : ℕ) [NeZero q], cutoff X Q < (q : ℝ) → (q : ℝ) ≤ Q →
        ∀ a : ℕ, a.Coprime q → Ival X Q q a ≤ M) →
      ∑ m ∈ evenInterval X (4 * Q ^ 2), ‖minorCoefficient X Q m‖ ^ 2 ≤
        C * (4 * Q ^ 2 * X * Real.log X * M + X ^ (2 + δ)) := by
  intro _ δ hδ
  obtain ⟨D, hD, hminor⟩ := leaf_corrected_minor_region_mass
  let A := 24 * D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := 10 * (2 / Real.log 2) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨X0, hlogpow⟩ := eventually_atTop.mp
    (Arithmetic597.eventually_log_pow_le_rpow 23 hδ)
  refine ⟨A * (2 + 4 * K), X0, by positivity, ?_⟩
  intro X Q M hX0 hX hP hQ hM hI
  have hXpos : 0 < X := by linarith
  have hL : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (show (3 : ℝ) ≤ X by linarith))
  have hLpos : 0 < Real.log X := by linarith
  have hPpos : 0 < cutoff X Q := (Real.exp_pos 1).trans_le hP
  have hQpos : 0 < Q := (div_pos_iff_of_pos_right (by positivity : 0 < Real.log X ^ 10)).mp hPpos
  have hPQ : cutoff X Q ≤ Q := div_le_self hQpos.le (one_le_pow₀ hL)
  have hQ1 : 1 ≤ Q := (show (1 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_two]).trans
    (hP.trans hPQ)
  have hQX : Q ≤ X := by
    have hroot : X ^ (1 / 2 : ℝ) ≤ X := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith
  let U := 2 * M + K * X * Real.log X ^ 2 / cutoff X Q ^ 2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hmass (q : ℕ) (hPq : cutoff X Q < (q : ℝ)) (hq : (q : ℝ) ≤ Q)
      (a : ℕ) (ha : a.Coprime q) :
      (∫ η in (-(1 / (q * Q)))..(1 / (q * Q)), ‖S X ((a : ℝ) / q + η)‖ ^ 2) ≤ U := by
    have hq2 : (2 : ℝ) ≤ q := by linarith [Real.exp_one_gt_two]
    have hq0 : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
    let _ : NeZero q := ⟨hq0.ne'⟩
    have hqQ : (2 : ℝ) ≤ q * Q :=
      hq2.trans (le_mul_of_one_le_right (by positivity) hQ1)
    have hweight := leaf_minor_totient_weight X (cutoff X Q) q hP hPq (hq.trans hQX)
    calc
      _ ≤ 2 * Ival X Q q a + 10 * X * muPhi q ^ 2 := leaf_local_S_mass_le X Q q a hqQ hX
      _ ≤ 2 * M + 10 * X * ((2 / Real.log 2) ^ 2 * Real.log X ^ 2 / cutoff X Q ^ 2) := by
        gcongr
        exact hI q hPq hq a ha
      _ = _ := by dsimp [U, K]; ring
  have henergy :
      ∑ m ∈ evenInterval X (4 * Q ^ 2), ‖minorCoefficient X Q m‖ ^ 2 ≤
        A * (4 * Q ^ 2 * X * Real.log X * U) := by
    simp_rw [leaf_minorCoefficient_integral X Q _ hQ1]
    calc
      _ ≤ D * (4 * Q ^ 2 * (∫ η in (0 : ℝ)..1, ‖S X η‖ ^ 2) * U) :=
        hminor X Q U hX hP hQ hU hmass
      _ ≤ D * (4 * Q ^ 2 * (24 * X * Real.log X) * U) := by
        gcongr
        exact leaf_S_squared_mass X hX
      _ = _ := by dsimp [A]; ring
  have halg : 4 * Q ^ 2 * X * Real.log X * U =
      2 * (4 * Q ^ 2 * X * Real.log X * M) + 4 * K * (X ^ 2 * Real.log X ^ 23) := by
    dsimp [U, cutoff]
    field_simp [hQpos.ne', hLpos.ne']
  have herr : X ^ 2 * Real.log X ^ 23 ≤ X ^ (2 + δ) := by
    calc
      _ ≤ X ^ 2 * X ^ δ := mul_le_mul_of_nonneg_left (hlogpow X hX0) (sq_nonneg _)
      _ = _ := by rw [Real.rpow_add hXpos, Real.rpow_two]
  calc
    _ ≤ A * (4 * Q ^ 2 * X * Real.log X * U) := henergy
    _ = A * (2 * (4 * Q ^ 2 * X * Real.log X * M) + 4 * K * (X ^ 2 * Real.log X ^ 23)) := by rw [halg]
    _ ≤ A * (2 + 4 * K) * (4 * Q ^ 2 * X * Real.log X * M + X ^ (2 + δ)) := by
      calc
        _ ≤ A * (2 * (4 * Q ^ 2 * X * Real.log X * M) + 4 * K * X ^ (2 + δ)) := by
          gcongr
        _ ≤ _ := by
          have h1 : 0 ≤ A * 4 * K * (4 * Q ^ 2 * X * Real.log X * M) := by positivity
          have h2 : 0 ≤ A * 2 * X ^ (2 + δ) := by positivity
          ring_nf at h1 h2 ⊢
          linarith

/-- LEAF P0071 page 354 after display 10, the standard exceptional integer argument.
This includes the singular series lower bound and removal of proper prime power representations.
The Fourier coefficient is for the actual stopped Lambda polynomial and EH counts prime sums. -/
theorem exceptional_energy_lower :
    ∀ B : ℝ, 0 ≤ B → ∃ C X0 : ℝ, 0 ≤ C ∧ ∀ X H : ℝ,
      X0 ≤ X → 16 ≤ X → 0 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
      (∀ m ∈ evenInterval X H, ‖f m‖ ≤ B * X / Real.log X ^ 3) →
      (EH X H : ℝ) * X ^ 2 ≤ C *
        ∑ m ∈ evenInterval X H, ‖fullCoefficient X m - mainTerm X m + f m‖ ^ 2 := by
  intro B hB
  obtain ⟨m₀, hm₀⟩ := leaf_exceptional_r2_eventually_small (1 / 64) (by norm_num)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max (1 : ℝ) (32 * B)))
  refine ⟨256, max Y m₀, by norm_num, ?_⟩
  intro X H hX0 hX hH hHX f hf
  have hlog := hY X ((le_max_left _ _).trans hX0)
  have hL : 1 ≤ Real.log X := (le_max_left _ _).trans hlog
  have hBlog : 32 * B ≤ Real.log X ^ 3 := by
    apply ((le_max_right _ _).trans hlog).trans
    simpa using pow_le_pow_right₀ hL (by norm_num : 1 ≤ 3)
  have hf' (m : ℕ) (hm : m ∈ evenInterval X H) : ‖f m‖ ≤ X / 32 := by
    apply (hf m hm).trans
    have hh := mul_le_mul_of_nonneg_right hBlog (show 0 ≤ X by linarith)
    apply (div_le_iff₀ (by positivity : 0 < Real.log X ^ 3)).2
    linarith
  classical
  let bad := (evenInterval X H).filter (fun m => ¬ IsGoldbachSum m)
  have hcard : EH X H = bad.card := by
    unfold EH bad evenInterval
    rw [filter_filter]
  have hlower (m : ℕ) (hm : m ∈ bad) :
      X / 16 ≤ ‖fullCoefficient X m - mainTerm X m + f m‖ := by
    obtain ⟨hmI, hbad⟩ := mem_filter.mp hm
    obtain ⟨hmJ, hEven⟩ := mem_filter.mp hmI
    have hmX : X ≤ (m : ℝ) := Nat.ceil_le.mp (mem_Icc.mp hmJ).1
    have hmUpper : (m : ℝ) ≤ 2 * X := by
      have h0 : 0 ≤ X + H := by linarith
      have hmF := (Nat.cast_le.mpr (mem_Icc.mp hmJ).2).trans (Nat.floor_le h0)
      linarith
    have hmm₀ : m₀ ≤ m := by
      exact_mod_cast ((le_max_right Y (m₀ : ℝ)).trans hX0).trans hmX
    have hmpos : 0 < m := by
      exact_mod_cast (show (0 : ℝ) < m by linarith)
    have hσ := leaf_positive_even_series m hmpos hEven
    have hcount := representationCount_lower hX hmX hmUpper
    have hmain : X / 8 ≤ (mainTerm X m).re := by
      unfold mainTerm
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      have hh := mul_le_mul hcount hσ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (Nat.cast_nonneg _)
      linarith
    have hfull : ‖fullCoefficient X m‖ ≤ X / 32 := by
      have hr := (leaf_fullCoefficient_le_r2 X m).trans (hm₀ m hmm₀ hbad)
      linarith
    have hnorm := Complex.re_le_norm (-(fullCoefficient X m - mainTerm X m + f m))
    rw [norm_neg, Complex.neg_re, Complex.add_re, Complex.sub_re] at hnorm
    linarith [Complex.re_le_norm (fullCoefficient X m), Complex.re_le_norm (f m), hf' m hmI]
  have henergy :
      (bad.card : ℝ) * (X / 16) ^ 2 ≤
        ∑ m ∈ evenInterval X H, ‖fullCoefficient X m - mainTerm X m + f m‖ ^ 2 := by
    calc
      _ = ∑ _m ∈ bad, (X / 16) ^ 2 := by simp [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ bad, ‖fullCoefficient X m - mainTerm X m + f m‖ ^ 2 :=
        sum_le_sum (fun m hm => pow_le_pow_left₀ (by linarith) (hlower m hm) 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  rw [hcard]
  linarith only [mul_le_mul_of_nonneg_left henergy (show (0 : ℝ) ≤ 256 by norm_num),
    show 256 * ((bad.card : ℝ) * (X / 16) ^ 2) = (bad.card : ℝ) * X ^ 2 by ring]

/-- P0071 page 353, the cutoff tends past exp of one uniformly in the allowed Q range. -/
theorem eventual_cutoff {ε0 : ℝ} (hε0 : 0 < ε0) (Q : ℝ → ℝ)
    (hQ : ∃ X1 : ℝ, ∀ X : ℝ, X1 ≤ X → X ^ ε0 ≤ Q X ∧ Q X ≤ X ^ (1 / 2 : ℝ) / 2) :
    ∀ᶠ X : ℝ in atTop,
      16 ≤ X ∧ 1 ≤ Real.log X ∧ 0 < Q X ∧ Real.exp 1 ≤ cutoff X (Q X) ∧
      cutoff X (Q X) ≤ Q X ∧ Q X ≤ X ∧ Real.log (cutoff X (Q X)) ≤ Real.log X ∧
      2 ≤ 4 * Q X ^ 2 ∧ 4 * Q X ^ 2 ≤ X ∧ cutoff X (Q X) ^ 2 ≤ 4 * Q X ^ 2 := by
  obtain ⟨X1, hRange⟩ := hQ
  have hh : 0 < ε0 / 2 := by positivity
  filter_upwards [eventually_ge_atTop X1, eventually_ge_atTop (16 : ℝ),
    Arithmetic597.eventually_log_pow_le_rpow 10 hh,
    (tendsto_rpow_atTop hh).eventually_ge_atTop (Real.exp 1)] with X hX1 hX hlogpow hpow
  obtain ⟨hlo, hhi⟩ := hRange X hX1
  have hXpos : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hlog : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ X := le_trans Real.exp_one_lt_three.le (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hQpos : 0 < Q X := (Real.rpow_pos_of_pos hXpos _).trans_le hlo
  have hLpos : 0 < Real.log X ^ 10 := by positivity
  have hpowmul : X ^ (ε0 / 2) * X ^ (ε0 / 2) = X ^ ε0 := by
    rw [← Real.rpow_add hXpos]
    congr 1
    ring
  have hcut : Real.exp 1 ≤ cutoff X (Q X) := by
    apply (le_div_iff₀ hLpos).2
    calc
      _ ≤ X ^ (ε0 / 2) * X ^ (ε0 / 2) :=
        mul_le_mul hpow hlogpow (by positivity) (by positivity)
      _ = X ^ ε0 := hpowmul
      _ ≤ Q X := hlo
  have hLone : 1 ≤ Real.log X ^ 10 := one_le_pow₀ hlog
  have hPQ : cutoff X (Q X) ≤ Q X := by
    exact div_le_self hQpos.le hLone
  have hQX : Q X ≤ X := by
    have hroot : X ^ (1 / 2 : ℝ) ≤ X := by
      simpa using Real.rpow_le_rpow_of_exponent_le hXone (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith
  have hPpos : 0 < cutoff X (Q X) := (Real.exp_pos 1).trans_le hcut
  have hlogP : Real.log (cutoff X (Q X)) ≤ Real.log X :=
    Real.log_le_log hPpos (hPQ.trans hQX)
  have hQone : 1 ≤ Q X := (le_trans (by linarith [Real.exp_one_gt_two] : (1 : ℝ) ≤ Real.exp 1) hcut).trans hPQ
  have hH : 4 * Q X ^ 2 ≤ X := Arithmetic597.short_interval_geometry hXpos.le hQpos.le hhi
  exact ⟨hX, hlog, hQpos, hcut, hPQ, hQX, hlogP, by nlinarith, hH, by nlinarith⟩

/-- P0071 page 353 display 9, Bound5 at minor denominators supplies one uniform envelope. -/
theorem minor_remainder_envelope {Q : ℝ → ℝ} (h5 : Bound5 Q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B X0 : ℝ, 0 ≤ B ∧ ∀ X : ℝ, X0 ≤ X → 0 < X → 0 < Q X → 0 < cutoff X (Q X) →
      ∀ (q : ℕ) [NeZero q], cutoff X (Q X) < (q : ℝ) → (q : ℝ) ≤ Q X →
      ∀ a : ℕ, a.Coprime q →
        Ival X (Q X) q a ≤ B * X ^ (1 + δ) / (cutoff X (Q X) * Q X) := by
  obtain ⟨C, X0, hc⟩ := h5 δ hδ
  refine ⟨max C 0, X0, le_max_right _ _, ?_⟩
  intro X hX hXpos hQpos hPpos q inst hPq hq a ha
  calc
    _ ≤ C * X ^ (1 + δ) / (q * Q X) := hc X hX q hq a ha
    _ ≤ max C 0 * X ^ (1 + δ) / (q * Q X) := by
      gcongr
      exact le_max_left _ _
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
      (mul_pos hPpos hQpos) (by nlinarith)

/-- P0071 pages 353 and 354 displays 7 through 10, from the arithmetic lemmas and display 18 proved above,
under GRH and bound 5. -/
theorem energy_bound (hGRH : GRH) {ε0 : ℝ} (hε0 : 0 < ε0) (Q : ℝ → ℝ)
    (hQ : ∃ X1 : ℝ, ∀ X : ℝ, X1 ≤ X → X ^ ε0 ≤ Q X ∧ Q X ≤ X ^ (1 / 2 : ℝ) / 2)
    (h5 : Bound5 Q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D X0 : ℝ, 0 ≤ D ∧ ∀ X : ℝ, X0 ≤ X →
      (∑ m ∈ evenInterval X (4 * Q X ^ 2),
        ‖fullCoefficient X m - mainTerm X m + majorError X (Q X) m‖ ^ 2) ≤
          D * X ^ (2 + δ) * Real.log X ^ 23 := by
  obtain ⟨B, Xb, hB, hb⟩ := minor_remainder_envelope h5 hδ
  obtain ⟨C, Xc, hC, hc⟩ := corrected_display18 hGRH δ hδ
  obtain ⟨D, hD, hd⟩ := display17
  obtain ⟨Xq, hq⟩ := hQ
  let K := 2 * C * (4 * B + 1) + 10 * D
  have hK : 0 ≤ K := by dsimp [K]; positivity
  suffices ∀ᶠ X : ℝ in atTop,
      (∑ m ∈ evenInterval X (4 * Q X ^ 2),
        ‖fullCoefficient X m - mainTerm X m + majorError X (Q X) m‖ ^ 2) ≤
          K * X ^ (2 + δ) * Real.log X ^ 23 by
    obtain ⟨X0, hX0⟩ := eventually_atTop.1 this
    exact ⟨K, X0, hK, hX0⟩
  filter_upwards [eventual_cutoff hε0 Q ⟨Xq, hq⟩, eventually_ge_atTop Xb,
    eventually_ge_atTop Xc, eventually_ge_atTop Xq] with X hgeom hXb hXc hXq
  rcases hgeom with ⟨hX, hL, hQpos, hP, hPQ, hQX, hlogP, hH, hHX, hPH⟩
  have hXpos : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hPpos : 0 < cutoff X (Q X) := (Real.exp_pos 1).trans_le hP
  have hlogP0 : 0 ≤ Real.log (cutoff X (Q X)) := by
    have he : 1 ≤ cutoff X (Q X) := le_trans (by linarith [Real.exp_one_gt_two]) hP
    exact Real.log_nonneg he
  let M := B * X ^ (1 + δ) / (cutoff X (Q X) * Q X)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hminor0 := hc X (Q X) M hXc hX hP (hq X hXq).2 hM
    (hb X hXb hXpos hQpos hPpos)
  dsimp only [M] at hminor0
  rw [Arithmetic597.minor_cutoff_identity (P := cutoff X (Q X)) (B := B) (δ := δ) hXpos hQpos (by linarith : 0 < Real.log X) rfl] at hminor0
  have hL11 : Real.log X ^ 11 ≤ Real.log X ^ 23 := pow_le_pow_right₀ hL (by norm_num)
  have hL23 : 1 ≤ Real.log X ^ 23 := one_le_pow₀ hL
  have hminor : (∑ m ∈ evenInterval X (4 * Q X ^ 2), ‖minorCoefficient X (Q X) m‖ ^ 2) ≤
      C * (4 * B + 1) * X ^ (2 + δ) * Real.log X ^ 23 := by
    calc
      _ ≤ C * (4 * B * X ^ (2 + δ) * Real.log X ^ 11 + X ^ (2 + δ)) := hminor0
      _ ≤ C * (4 * B * X ^ (2 + δ) * Real.log X ^ 23 + X ^ (2 + δ) * Real.log X ^ 23) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hL23
      _ = _ := by ring
  have htail0 := hd X (4 * Q X ^ 2) (cutoff X (Q X)) (by linarith) hH hHX hP hPH
  have hscalar := Arithmetic597.tail_cutoff_scalar (X := X) hQpos hL hlogP0 hlogP (show cutoff X (Q X) = Q X / Real.log X ^ 10 from rfl)
  have hXpow : X ^ 2 ≤ X ^ (2 + δ) := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le hXone (by linarith : (2 : ℝ) ≤ 2 + δ)
  have htail : (∑ m ∈ evenInterval X (4 * Q X ^ 2),
      ‖(representationCount X m : ℂ) * tail (cutoff X (Q X)) m‖ ^ 2) ≤
        5 * D * X ^ (2 + δ) * Real.log X ^ 23 := by
    calc
      _ ≤ D * X ^ 2 * (4 * Q X ^ 2 * Real.log (cutoff X (Q X)) ^ 3 /
          cutoff X (Q X) ^ 2 + Real.log X ^ 2) := htail0
      _ = D * (X ^ 2 * (4 * Q X ^ 2 * Real.log (cutoff X (Q X)) ^ 3 /
          cutoff X (Q X) ^ 2 + Real.log X ^ 2)) := by ring
      _ ≤ D * (5 * X ^ 2 * Real.log X ^ 23) := mul_le_mul_of_nonneg_left hscalar hD
      _ ≤ D * (5 * X ^ (2 + δ) * Real.log X ^ 23) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ 2 * (∑ m ∈ evenInterval X (4 * Q X ^ 2), ‖minorCoefficient X (Q X) m‖ ^ 2) +
        2 * ∑ m ∈ evenInterval X (4 * Q X ^ 2),
          ‖(representationCount X m : ℂ) * tail (cutoff X (Q X)) m‖ ^ 2 := display13 X (Q X) _
    _ ≤ 2 * (C * (4 * B + 1) * X ^ (2 + δ) * Real.log X ^ 23) +
        2 * (5 * D * X ^ (2 + δ) * Real.log X ^ 23) := by gcongr
    _ = _ := by dsimp [K]; ring

/-- P0071 Theorem 2, page 350, with the original statement. Its only assumptions are the Generalized
Riemann Hypothesis and the mean square bound 5, both inside Theorem2. Every lemma used, including
those marked LEAF, is proved in this library. -/
theorem theorem2_decomposed : Theorem2 := by
  intro hGRH ε0 hε0 Q hQ h5 ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨D, Xd, hD, hd⟩ := energy_bound hGRH hε0 Q hQ h5 hδ
  obtain ⟨B, Xb, hB, hb⟩ := corrected_major_arc hGRH
  obtain ⟨A, Xa, hA, ha⟩ := exceptional_energy_lower B hB
  obtain ⟨Xq, hq⟩ := hQ
  suffices ∀ᶠ X : ℝ in atTop, (EH X (4 * Q X ^ 2) : ℝ) ≤ (A * D) * X ^ ε by
    obtain ⟨X0, hX0⟩ := eventually_atTop.1 this
    exact ⟨A * D, X0, hX0⟩
  filter_upwards [eventual_cutoff hε0 Q ⟨Xq, hq⟩, eventually_ge_atTop Xd,
    eventually_ge_atTop Xb, eventually_ge_atTop Xa, eventually_ge_atTop Xq,
    Arithmetic597.eventually_log_pow_le_rpow 23 hδ] with X hgeom hXd hXb hXa hXq hLog
  rcases hgeom with ⟨hX, hL, hQpos, hP, hPQ, hQX, hlogP, hH, hHX, hPH⟩
  have hXpos : 0 < X := by linarith
  have hmajor := hb X (Q X) hXb hX hP (hq X hXq).2
  have hcount := ha X (4 * Q X ^ 2) hXa hX (by positivity) hHX (majorError X (Q X)) hmajor
  have hpow : X ^ (2 + δ) * X ^ δ = X ^ 2 * X ^ ε := by
    rw [← Real.rpow_add hXpos, show 2 + δ + δ = 2 + ε by dsimp [δ]; ring,
      Real.rpow_add hXpos]
    norm_num
  have hbound : (EH X (4 * Q X ^ 2) : ℝ) * X ^ 2 ≤ ((A * D) * X ^ ε) * X ^ 2 := by
    calc
      _ ≤ A * (∑ m ∈ evenInterval X (4 * Q X ^ 2),
          ‖fullCoefficient X m - mainTerm X m + majorError X (Q X) m‖ ^ 2) := hcount
      _ ≤ A * (D * X ^ (2 + δ) * Real.log X ^ 23) := mul_le_mul_of_nonneg_left (hd X hXd) hA
      _ ≤ A * (D * X ^ (2 + δ) * X ^ δ) := by gcongr
      _ = (A * D) * (X ^ (2 + δ) * X ^ δ) := by ring
      _ = _ := by rw [hpow]; ring
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < X ^ 2)).mp hbound

end LeanLab.LanguascoPerelli1996.Decomp597a

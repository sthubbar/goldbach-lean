module

public import LeanLab.Halupczok2012.Split398aMinor

/-!
Perelli and Pintz 1993 page 48 display 24.
The additive and relative window comparison uses the averaging in Saffari and Vaughan
1977 page 25 display 6.21.
Sources https://doi.org/10.1112/jlms/s2-47.1.41 and https://www.numdam.org/item/AIF_1977__27_2_1_0/.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorWindows

open Finset MeasureTheory Set
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Split398aMinor

/-- PP1993 page 48 display 24. A bounded measurable real function
is integrable on every compact interval. -/
theorem integrableOn_Icc_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) : IntegrableOn f (Icc a b) :=
  IntegrableOn.of_bound measure_Icc_lt_top hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

set_option maxHeartbeats 800000 in
/-- PP1993 page 48 display 24. On one dyadic interval the square integral
of the fixed increment is controlled by the relative increment energies
on the enlarged interval. -/
theorem relative_block_transfer {M h K V : ℝ} (hh : 0 < h) (hM : 50 * h ≤ M)
    (hV : 0 ≤ V) (F : ℝ → ℂ) (hF : Measurable F) (hK : ∀ x, ‖F x‖ ≤ K)
    (hRel : ∀ θ ∈ Icc (h / (64 * M)) (4 * h / M),
      (∫ x in Icc M (3 * M), ‖F (x + θ * x) - F x‖ ^ 2) ≤ V) :
    (∫ x in Icc M (2 * M), ‖F (x + h / 2) - F x‖ ^ 2) ≤ 96 * V := by
  let l := h / 2
  let lo := h / (64 * M)
  let hi := 4 * h / M
  let E : ℝ → ℝ → ℝ := fun x u => ‖F (x + u) - F x‖ ^ 2
  let J : ℝ → ℝ := fun x => ∫ θ in Icc lo hi, E x (θ * x)
  have hMp : 0 < M := by linarith
  have hl : 0 < l := by positivity
  have hlo : 0 ≤ lo := by positivity
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    calc
      h / (64 * M) ≤ h / M := div_le_div_of_nonneg_left hh.le hMp (by linarith)
      _ ≤ 4 * h / M := div_le_div_of_nonneg_right (by linarith) hMp.le
  have hE0 (x u : ℝ) : 0 ≤ E x u := sq_nonneg _
  have hEbound (x u : ℝ) : ‖E x u‖ ≤ (2 * K) ^ 2 := by
    rw [Real.norm_of_nonneg (hE0 x u)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith [hK (x + u), hK x])
  have hEm : Measurable (Function.uncurry E) := by dsimp [Function.uncurry, E]; fun_prop
  have hEic {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) (a b : ℝ) :
      IntegrableOn (fun x => E (u x) (v x)) (Icc a b) :=
    integrableOn_Icc_of_bound (hEm.comp (hu.prodMk hv)) (fun _ => hEbound _ _) a b
  have hEii {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) (a b : ℝ) :
      IntervalIntegrable (fun x => E (u x) (v x)) volume a b := by
    apply intervalIntegrable_iff.mpr
    exact (hEic hu hv (min a b) (max a b)).mono_set Ioc_subset_Icc_self
  have hJm₂ : Measurable (fun p : ℝ × ℝ => E p.1 (p.2 * p.1)) :=
    hEm.comp (measurable_fst.prodMk (measurable_snd.mul measurable_fst))
  have hJm : Measurable J := hJm₂.stronglyMeasurable.integral_prod_right'.measurable
  have hJ0 (x : ℝ) : 0 ≤ J x := integral_nonneg (fun _ => hE0 _ _)
  have hJint {u : ℝ → ℝ} (hu : Measurable u) (a b : ℝ) :
      IntegrableOn (fun x => J (u x)) (Icc a b) := by
    refine integrableOn_Icc_of_bound (hJm.comp hu) (C := (hi - lo) * (2 * K) ^ 2) ?_ a b
    intro x
    change ‖J (u x)‖ ≤ _
    rw [Real.norm_of_nonneg (hJ0 _)]
    calc
      _ ≤ ∫ _θ in Icc lo hi, (2 * K) ^ 2 :=
        setIntegral_mono_on (hEic measurable_const (measurable_id.mul_const _) lo hi)
          (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
          (fun θ _ => (Real.le_norm_self _).trans (hEbound (u x) (θ * u x)))
      _ = _ := by rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlohi),
        smul_eq_mul]
  have hlocal {x u v : ℝ} (hx : x ∈ Icc M (3 * M)) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ 3 * l) :
      (∫ w in u..v, E x w) ≤ (3 * M) * J x := by
    have hxp : 0 < x := hMp.trans_le hx.1
    have hlo' : lo ≤ u / x := by
      dsimp [lo, l] at *
      rw [div_le_div_iff₀ (by positivity) hxp]
      nlinarith only [mul_le_mul_of_nonneg_left hx.2 hh.le,
        mul_le_mul_of_nonneg_right hu (show 0 ≤ 64 * M by positivity),
        mul_nonneg hh.le hMp.le]
    have hhi' : v / x ≤ hi := by
      dsimp [hi, l] at *
      rw [div_le_div_iff₀ hxp hMp]
      nlinarith only [mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ 4 * h by positivity),
        mul_le_mul_of_nonneg_right hv hMp.le, mul_nonneg hh.le hMp.le]
    have hchange : (∫ w in u..v, E x w) = x * (∫ θ in (u / x)..(v / x), E x (θ * x)) := by
      have he (w : ℝ) : E x (w * x⁻¹ * x) = E x w := by
        rw [mul_assoc, inv_mul_cancel₀ hxp.ne', mul_one]
      have hc := intervalIntegral.integral_comp_mul_right
        (fun θ => E x (θ * x)) (a := u) (b := v) (inv_ne_zero hxp.ne')
      simpa only [he, inv_inv, div_eq_mul_inv, smul_eq_mul] using hc
    rw [hchange]
    have hs := intervalIntegral.integral_mono_interval (f := fun θ => E x (θ * x))
      hlo' (div_le_div_of_nonneg_right huv hxp.le) hhi'
      (Filter.Eventually.of_forall (fun θ => hE0 x (θ * x)))
      (hEii (measurable_const (a := x)) (measurable_id.mul_const x) lo hi)
    have hJ' : (∫ θ in lo..hi, E x (θ * x)) = J x := by
      rw [intervalIntegral.integral_of_le hlohi, ← integral_Icc_eq_integral_Ioc]
    exact (mul_le_mul_of_nonneg_left (hs.trans_eq hJ') hxp.le).trans
      (mul_le_mul_of_nonneg_right hx.2 (hJ0 x))
  have hp (x : ℝ) (hx : x ∈ Icc M (2 * M)) :
      l * E x l ≤ 6 * M * (J x + J (x + l)) := by
    have hdiff (u : ℝ) : E x l ≤ 2 * (E x u + E (x + l) (u - l)) := by
      have he : F (x + u) - F x - (F (x + l + (u - l)) - F (x + l)) =
          F (x + l) - F x := by
        rw [show x + l + (u - l) = x + u by ring]
        abel
      have hn := norm_sub_le (F (x + u) - F x) (F (x + l + (u - l)) - F (x + l))
      rw [he] at hn
      have hb := pow_le_pow_left₀ (norm_nonneg _) hn 2
      dsimp [E]
      nlinarith [sq_nonneg (‖F (x + u) - F x‖ - ‖F (x + l + (u - l)) - F (x + l)‖)]
    have hu1 := hEii (measurable_const (a := x)) measurable_id (2 * l) (3 * l)
    have hu2 := hEii (measurable_const (a := x + l)) (measurable_id.sub (measurable_const (a := l))) (2 * l) (3 * l)
    have hc := intervalIntegral.integral_mono_on (by linarith : 2 * l ≤ 3 * l)
      (intervalIntegrable_const (c := E x l)) ((hu1.add hu2).const_mul 2) (fun u _ => hdiff u)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hu1 hu2] at hc
    have h1 := hlocal (x := x) ⟨hx.1, by linarith [hx.2]⟩
      (show l ≤ 2 * l by linarith) (by linarith) le_rfl
    have h2 : (∫ u in 2 * l..3 * l, E (x + l) (u - l)) ≤ 3 * M * J (x + l) := by
      rw [intervalIntegral.integral_comp_sub_right, show 2 * l - l = l by ring,
        show 3 * l - l = 2 * l by ring]
      exact hlocal ⟨by linarith [hx.1], by dsimp [l]; linarith [hx.2]⟩ le_rfl
        (by linarith) (by linarith)
    simp only [Pi.sub_apply, id_eq] at hc
    nlinarith only [hc, h1, h2]
  have hshift : (∫ x in Icc M (2 * M), J (x + l)) ≤ ∫ x in Icc M (3 * M), J x := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : M ≤ 2 * M),
      intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le (by linarith : M + l ≤ 2 * M + l),
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set (hJint measurable_id M (3 * M))
      (Filter.Eventually.of_forall hJ0) (Filter.Eventually.of_forall
        (Icc_subset_Icc (by linarith) (by dsimp [l]; linarith)))
  have hbase : (∫ x in Icc M (2 * M), J x) ≤ ∫ x in Icc M (3 * M), J x :=
    setIntegral_mono_set (hJint measurable_id _ _) (Filter.Eventually.of_forall hJ0)
      (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl (by linarith)))
  have hint := setIntegral_mono_on (μ := volume)
    ((hEic measurable_id (measurable_const (a := l)) M (2 * M)).const_mul l)
    (((hJint measurable_id M (2 * M)).add
      (hJint (measurable_id.add_const l) M (2 * M))).const_mul (6 * M))
    measurableSet_Icc hp
  change (∫ x in Icc M (2 * M), l * E x l) ≤ ∫ x in Icc M (2 * M), 6 * M * (J x + J (x + l)) at hint
  have hJi : IntegrableOn J (Icc M (2 * M)) := hJint measurable_id _ _
  have hJsi : IntegrableOn (fun x => J (x + l)) (Icc M (2 * M)) :=
    hJint (measurable_id.add_const l) _ _
  rw [integral_const_mul, integral_const_mul, integral_add hJi hJsi] at hint
  have hJswap : (∫ x in Icc M (3 * M), J x) =
      ∫ θ in Icc lo hi, ∫ x in Icc M (3 * M), E x (θ * x) := by
    exact integral_integral_swap (Integrable.of_bound hJm₂.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun p => hEbound p.1 (p.2 * p.1)))
  have hJV : (∫ x in Icc M (3 * M), J x) ≤ (4 * h / M) * V := by
    rw [hJswap]
    apply le_trans (b := ∫ _θ in Icc lo hi, V)
    · have hRi : IntegrableOn (fun θ => ∫ x in Icc M (3 * M), E x (θ * x)) (Icc lo hi) :=
        (Integrable.of_bound (μ := (volume.restrict (Icc M (3 * M))).prod (volume.restrict (Icc lo hi)))
          hJm₂.aestronglyMeasurable _
          (Filter.Eventually.of_forall fun p => hEbound p.1 (p.2 * p.1))).integral_prod_right
      exact setIntegral_mono_on hRi (integrableOn_const (by simp [Real.volume_Icc]))
        measurableSet_Icc hRel
    · rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlohi), smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ hlo) hV
  have hsmall := hint.trans (mul_le_mul_of_nonneg_left (add_le_add (hbase.trans hJV) (hshift.trans hJV))
    (by positivity : 0 ≤ 6 * M))
  apply (mul_le_mul_iff_right₀ hl).mp
  convert hsmall using 1
  dsimp [l]
  field_simp
  ring

/-- PP1993 page 48 display 24. An interval of additive windows is covered
by at most log Y over log two eligible dyadic pieces. -/
theorem dyadic_window_integral {Y h V : ℝ} (hh : 2 ≤ h) (hY : 100 * h ≤ Y)
    (hV : 0 ≤ V) (f : ℝ → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (hfI : ∀ a b : ℝ, IntegrableOn f (Icc a b))
    (hblock : ∀ M : ℝ, 50 * h ≤ M → M ≤ Y / 2 → (∫ x in Icc M (2 * M), f x) ≤ V) :
    (∫ x in Icc (100 * h) Y, f x) ≤ (Real.log Y / Real.log 2) * V := by
  let S := 100 * h
  let K := ⌈Real.log (Y / S) / Real.log 2⌉₊
  let M (j : ℕ) := Y / (2 : ℝ) ^ (j + 1)
  let W (j : ℕ) := Icc (M j) (2 * M j)
  have hS : 0 < S := by dsimp [S]; positivity
  have hYp : 0 < Y := hS.trans_le hY
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcount : (K : ℝ) ≤ Real.log Y / Real.log 2 := by
    have hlogS : Real.log 2 ≤ Real.log S := Real.log_le_log (by norm_num) (by dsimp [S]; linarith)
    have h := Nat.ceil_lt_add_one (a := Real.log (Y / S) / Real.log 2)
      (div_nonneg (Real.log_nonneg ((le_div_iff₀ hS).mpr (by simpa using hY))) hlog2.le)
    rw [Real.log_div hYp.ne' hS.ne'] at h
    have h1 : (Real.log Y - Real.log S) / Real.log 2 + 1 ≤ Real.log Y / Real.log 2 := by
      apply (le_div_iff₀ hlog2).mpr
      calc
        _ = Real.log Y - Real.log S + Real.log 2 := by field_simp
        _ ≤ _ := by linarith
    simpa only [K, Real.log_div hYp.ne' hS.ne'] using h.le.trans h1
  have hrad (j : ℕ) : 2 * M j = Y / (2 : ℝ) ^ j := by dsimp [M]; rw [pow_succ]; ring
  have hMlow {j : ℕ} (hj : j ∈ range K) : 50 * h ≤ M j := by
    have h := (lt_div_iff₀ hlog2).mp (Nat.lt_ceil.mp (mem_range.mp hj))
    rw [← Real.log_pow] at h
    have hp := (Real.log_lt_log_iff (by positivity) (by positivity)).mp h
    calc
      _ = S / 2 := by dsimp [S]; ring
      _ ≤ (Y / (2 : ℝ) ^ j) / 2 :=
        div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
          (by simpa only [mul_comm S] using ((lt_div_iff₀ hS).mp hp).le)) (by norm_num)
      _ = _ := by rw [← hrad]; ring
  have hMhi (j : ℕ) : M j ≤ Y / 2 := by
    dsimp [M]
    exact div_le_div_of_nonneg_left hYp.le (by norm_num) (by rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)])
  have hcover (x : ℝ) (hx : x ∈ Ioc S Y) : ∃ j ∈ range K, x ∈ W j := by
    have hxp := hS.trans hx.1
    have hratio : 1 ≤ Y / x := (le_div_iff₀ hxp).mpr (by simpa using hx.2)
    obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
    have hratio' : Y / x < Y / S := div_lt_div_of_pos_left hYp hS hx.1
    have hjlog := Real.log_lt_log (by positivity) (hjlo.trans_lt hratio')
    rw [Real.log_pow] at hjlog
    refine ⟨j, mem_range.mpr (Nat.lt_ceil.mpr ((lt_div_iff₀ hlog2).mpr hjlog)), ?_⟩
    change M j ≤ x ∧ x ≤ 2 * M j
    rw [hrad]
    constructor
    · dsimp [M]
      apply (div_le_iff₀ (by positivity)).mpr
      have h := (div_lt_iff₀ hxp).mp hjhi
      nlinarith only [h]
    · have h := (le_div_iff₀ hxp).mp hjlo
      exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h])
  have hpt : ∀ x : ℝ, (Ioc S Y).indicator f x ≤ ∑ j ∈ range K, (W j).indicator f x := by
    intro x
    have hnon (j : ℕ) : 0 ≤ (W j).indicator f x := indicator_nonneg (fun y _ => hfn y) _
    by_cases hx : x ∈ Ioc S Y
    · obtain ⟨j, hj, hjW⟩ := hcover x hx
      rw [indicator_of_mem hx, ← indicator_of_mem (f := f) hjW]
      exact single_le_sum (fun i _ => hnon i) hj
    · rw [indicator_of_notMem hx]
      exact sum_nonneg (fun i _ => hnon i)
  have hi (j : ℕ) : Integrable ((W j).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (hfI _ _)
  have hi₀ : Integrable ((Ioc S Y).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 ((hfI S Y).mono_set Ioc_subset_Icc_self)
  rw [integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Ioc]
  calc
    _ ≤ ∫ x, ∑ j ∈ range K, (W j).indicator f x :=
      integral_mono hi₀ (integrable_finsetSum _ fun j _ => hi j) hpt
    _ = ∑ j ∈ range K, ∫ x in W j, f x := by
      rw [integral_finsetSum _ (fun j _ => hi j)]
      exact sum_congr rfl fun j _ => integral_indicator measurableSet_Icc
    _ ≤ ∑ _j ∈ range K, V := sum_le_sum (fun j hj => hblock (M j) (hMlow hj) (hMhi j))
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount hV

set_option maxHeartbeats 800000 in
/-- PP1993 page 48 display 24. The relative window bound controls the
fixed window integral, with an explicit error for the one truncated strip
at the endpoint Y. -/
theorem pp1993_window_reduction : StmtB12 := by
  refine ⟨96 / Real.log 2 + 2, by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)], ?_⟩
  intro Y h V q inst χ hh hY hV hRel
  have hh0 : 0 < h := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hYp : 0 < Y := by linarith
  have hL1 : 1 ≤ Real.log Y := (Real.le_log_iff_exp_le hYp).mpr (by linarith [Real.exp_one_lt_three])
  let s := kRange 0 (2 * Y)
  let a (n : ℕ) : ℂ := (Λ n : ℂ) * χ n - deltaChi χ
  let F (x : ℝ) : ℂ := ∑ n ∈ s, if (n : ℝ) ≤ x then a n else 0
  let g (x : ℝ) : ℝ := ‖F (x + h / 2) - F x‖ ^ 2
  let w (x : ℝ) : ℝ := ‖winSum Y χ x (h / 2)‖ ^ 2
  let K := ∑ n ∈ s, ‖a n‖
  have hFm : Measurable F := by
    dsimp [F]
    exact Finset.measurable_sum _ (fun n _ => Measurable.ite measurableSet_Ici measurable_const measurable_const)
  have hFK (x : ℝ) : ‖F x‖ ≤ K := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    split_ifs
    · rfl
    · simp
  have hg0 (x : ℝ) : 0 ≤ g x := sq_nonneg _
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hgi (u v : ℝ) : IntegrableOn g (Icc u v) := by
    refine integrableOn_Icc_of_bound hgm (C := (2 * K) ^ 2) ?_ u v
    intro x
    rw [Real.norm_of_nonneg (hg0 x)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (by linarith [hFK (x + h / 2), hFK x])) 2
  have hFwindow {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (htop : x + d ≤ 2 * Y) :
      F (x + d) - F x = ∑ n ∈ kRange x d, a n := by
    have hsub : kRange x d ⊆ s := by
      intro n hn
      have hm := (Fourier398.window_mem x d n).mp hn
      exact (Fourier398.window_mem 0 (2 * Y) n).mpr ⟨hx.trans_lt hm.1, by linarith [hm.2]⟩
    rw [show kRange x d = s.filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + d) by
      ext n
      simp only [mem_filter, ← Fourier398.window_mem x d n]
      exact ⟨fun hn => ⟨hsub hn, hn⟩, And.right⟩]
    simp only [F, ← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : (n : ℝ) ≤ x
    · simp [hn, hn.trans (by linarith : x ≤ x + d), not_lt_of_ge hn]
    · simp [hn, lt_of_not_ge hn]
  have hblock (M : ℝ) (hM : 50 * h ≤ M) (hM' : M ≤ Y / 2) :
      ∫ x in Icc M (2 * M), g x ≤ 96 * V := by
    refine relative_block_transfer hh0 hM hV F hFm hFK ?_
    intro θ hθ
    have hMp : 0 < M := by linarith
    have hθ0 : 0 ≤ θ := (by positivity : 0 ≤ h / (64 * M)).trans hθ.1
    convert hRel M θ hM hM' hθ.1 hθ.2 using 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hθx : θ * x ≤ 12 * h := by
      have hm : 0 < M := by linarith
      calc
        _ ≤ (4 * h / M) * (3 * M) := mul_le_mul hθ.2 hx.2 hx0 (by positivity)
        _ = _ := by field_simp; ring
    dsimp only
    rw [hFwindow hx0 (by positivity) (by linarith [hx.2])]
    rfl
  have hG : (∫ x in Icc (100 * h) Y, g x) ≤ (Real.log Y / Real.log 2) * (96 * V) :=
    dyadic_window_integral hh hY (by positivity) g hg0 hgi hblock
  let Vedge := Icc (Y - h / 2) Y
  let E := 4 * h ^ 2 * Real.log Y ^ 2
  have hW (x : ℝ) (hx : x ∈ Icc (100 * h) Y) : w x ≤ g x + Vedge.indicator (fun _ => E) x := by
    by_cases hx' : x ≤ Y - h / 2
    · have hsum : winSum Y χ x (h / 2) = F (x + h / 2) - F x := by
        rw [hFwindow (by linarith [hx.1]) (by positivity) (by linarith)]
        unfold winSum
        refine sum_congr ?_ (fun _ _ => rfl)
        ext n
        simp only [mem_filter, Fourier398.window_mem, zero_add]
        constructor
        · exact And.right
        · intro hn
          exact ⟨⟨by linarith [hx.1, hn.1], by linarith [hn.2]⟩, hn⟩
      simp only [w, g, hsum]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by positivity) _)
    · have hmem : x ∈ Vedge := ⟨le_of_not_ge hx', hx.2⟩
      rw [indicator_of_mem hmem]
      have hb := pow_le_pow_left₀ (norm_nonneg _) (win_norm_le Y χ x (h / 2) hY1 (by linarith)) 2
      have h1 : (h / 2 + 1) * (Real.log Y + 1) ≤ h * (2 * Real.log Y) := by
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (h / 2 + 1) * (Real.log Y + 1)) h1 2
      dsimp [w, E]
      nlinarith [hg0 x]
  have hwm : Measurable w := by
    have hχm (n : ℕ) : MeasurableSet {x : ℝ | x < (n : ℝ) ∧ (n : ℝ) ≤ x + h / 2} :=
      (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le (measurable_const (a := (n : ℝ))) (measurable_id.add_const (h / 2)))
    unfold w winSum
    simp only [sum_filter]
    apply Measurable.pow_const
    apply Measurable.norm
    exact Finset.measurable_sum _ fun n _ =>
      Measurable.ite (hχm n) measurable_const measurable_const
  have hwi : IntegrableOn w (Icc (100 * h) Y) := by
    refine integrableOn_Icc_of_bound hwm (C := ((h / 2 + 1) * (Real.log Y + 1)) ^ 2) ?_ _ _
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (win_norm_le Y χ x (h / 2) hY1 (by linarith)) 2
  have hEall : Integrable (Vedge.indicator (fun _ => E)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp [Real.volume_Icc]))
  have hEe : (∫ x in Icc (100 * h) Y, Vedge.indicator (fun _ => E) x) ≤ 2 * h ^ 3 * Real.log Y ^ 2 := by
    calc
      _ ≤ ∫ x, Vedge.indicator (fun _ => E) x :=
        integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall (fun _ => indicator_nonneg (fun _ _ => by positivity) _)) hEall
      _ = _ := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ Y - (Y - h / 2)), smul_eq_mul]
        dsimp [E]
        ring
  have hep := setIntegral_mono_on hwi ((hgi _ _).add hEall.integrableOn) measurableSet_Icc hW
  change (∫ x in Icc (100 * h) Y, w x) ≤
    ∫ x in Icc (100 * h) Y, g x + Vedge.indicator (fun _ => E) x at hep
  rw [integral_add (hgi _ _) hEall.integrableOn] at hep
  refine hep.trans ((add_le_add hG hEe).trans ?_)
  calc
    _ = (96 / Real.log 2) * Real.log Y * V + 2 * h ^ 3 * Real.log Y ^ 2 := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (by linarith : 0 ≤ Real.log Y)) hV)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))
        (by positivity : 0 ≤ h ^ 3)) (sq_nonneg _))

end LeanLab.Halupczok2012.Task804MinorWindows

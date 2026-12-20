module

public import LeanLab.ExceptionalSet.State1539Data264

/-!
Feed 1122, the LEAF `leaf_near_zero_conductor_power` of `Feed1122_near_zero_even_index.lean`,
P0082 page 364 last lines, the step from display 10 to `X calE^(-1/10)`.

For `1 ≤ r ≤ calE^(1/7)` one has `√r (log (r + 2))^2 ≤ calE^(1/10)` once `N` is large, since
`calE = exp (κ (log N)^(3 - 2γ))` tends to infinity for `γ < 3/2`.  With `v = calE^(1/140)` we
have `r ≤ v^20`, so `√r ≤ v^10` and `log (r + 2) ≤ log (v^21) = 21 log v ≤ 42 √v`, whence
`√r (log (r + 2))^2 ≤ 1764 v^11 ≤ v^14 = calE^(1/10)` as soon as `v ≥ 40`.

This file does not import the leaf file, so the leaf file may import it.
AI wrote the Lean code, CLOUD S134.  Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Filter
open LeanLab.ExceptionalSet.U1539 (calE)

/-- `calE γ κ N` tends to infinity with `N` for `γ < 3/2` and `κ > 0`. -/
theorem calE_tendsto_s134 (γ : ℝ) (h2 : γ < 3 / 2) (κ : ℝ) (hκ : 0 < κ) :
    Tendsto (fun N : ℕ => calE γ κ N) atTop atTop := by
  unfold calE
  have ha : 0 < 3 - 2 * γ := by linarith
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (3 - 2 * γ)) atTop atTop :=
    (tendsto_rpow_atTop ha).comp hlog
  exact Real.tendsto_exp_atTop.comp (hp.const_mul_atTop hκ)

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

import v3_resume.Grid.Upper
import v3_resume.Grid.FibBound
import Mathlib.Analysis.Asymptotics.Defs

namespace Grid
open Filter Asymptotics

theorem square_bounds (k : ℕ) (hk : 1 ≤ k) :
    (1/80) * (Real.goldenRatio ^ (4*k) / Real.sqrt (k:ℝ)) ≤ (D (2*k) (2*k) : ℝ) ∧
    (D (2*k) (2*k) : ℝ) ≤ 128 * (Real.goldenRatio ^ (4*k) / Real.sqrt (k:ℝ)) :=
  ⟨(collision_lower_explicit k hk).trans (Nat.cast_le.mpr (collision_le k)), square_upper k hk⟩

theorem square_growth :
    (fun k : ℕ => (D (2*k) (2*k) : ℝ)) =Θ[atTop]
    (fun k : ℕ => Real.goldenRatio ^ (4*k) / Real.sqrt (k:ℝ)) := by
  have hn (k : ℕ) : 0 ≤ Real.goldenRatio ^ (4*k) / Real.sqrt (k:ℝ) :=
    div_nonneg (pow_nonneg Real.goldenRatio_pos.le _) (Real.sqrt_nonneg _)
  constructor
  · apply IsBigO.of_bound 128
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (D (2*k) (2*k) : ℝ) by positivity), abs_of_nonneg (hn k)]
    exact (square_bounds k hk).2
  · apply IsBigO.of_bound 80
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (D (2*k) (2*k) : ℝ) by positivity), abs_of_nonneg (hn k)]
    linarith only [(square_bounds k hk).1]
end Grid

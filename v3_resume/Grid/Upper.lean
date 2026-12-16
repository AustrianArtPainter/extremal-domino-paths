import v3_resume.Grid.Nash
import v3_resume.Grid.Strips

/-! A dimension-free constant for all square domino tilings. -/
noncomputable section
namespace Grid
open Board Finset
namespace Heat

def weighted (b : Board) (n i : ℕ) := (b.ways i (n-i) : ℝ) * r^n

theorem prefix_norm (b : Board) (n : ℕ) :
    ∑ i ∈ range (n+1), weighted b n i ^ 2 ≤ 4 * energy b n := by
  unfold energy diag
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have him := mem_range_succ_iff.mp hi
  have he : weighted b n i = g b i (n-i) * f b i (n-i) := by
    unfold weighted f
    rw [Nat.add_sub_of_le him]
    have := g_pos b i (n-i)
    field_simp
  rw [he, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [g_high b i (n-i), g_pos b i (n-i), mu_low b i (n-i)]

theorem mid_cut (b : Board) (n : ℕ) :
    (b.ways n n : ℝ)*r^(2*n) ≤ 2 * (energy b n + energy (b.turn n n) n) := by
  let d := b.turn n n
  have hr : (∑ i ∈ range (n+1), weighted d n (n-i)^2) ≤ 4 * energy d n := by
    have ha := prefix_norm d n
    rw [← sum_range_reflect] at ha
    simpa using ha
  have he : (b.ways n n : ℝ)*r^(2*n) =
      ∑ i ∈ range (n+1), weighted b n i * weighted d n (n-i) := by
    rw [square_cut, Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi
    have him := mem_range_succ_iff.mp hi
    rw [Nat.cast_mul, weighted, weighted, Nat.sub_sub_self him, two_mul, pow_add]
    dsimp [d]
    ring
  have hsum : 2 * (∑ i ∈ range (n+1), weighted b n i * weighted d n (n-i)) ≤
      (∑ i ∈ range (n+1), weighted b n i ^ 2) + ∑ i ∈ range (n+1), weighted d n (n-i)^2 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (weighted b n i - weighted d n (n-i))]
  change _ ≤ 2 * (energy b n + energy d n)
  linarith only [he, hsum, hr, prefix_norm b n]

theorem root_energy {b : Board} {k : ℕ} (hb : b.Tiling (2*k) (2*k)) :
    energy b (2*k) * Real.sqrt (k : ℝ) ≤ 32 := by
  have hh := even_decay hb k le_rfl
  have hs : (energy b (2*k) * Real.sqrt (k:ℝ)) ^ 2 ≤ 1024 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [hh, sq_nonneg (energy b (2*k))]
  nlinarith only [hs, sq_nonneg (energy b (2*k) * Real.sqrt (k:ℝ) - 32)]

theorem square_bound {b : Board} {k : ℕ} (hb : b.Tiling (2*k) (2*k)) (hk : 1 ≤ k) :
    (b.ways (2*k) (2*k) : ℝ) ≤
      128 * (Real.goldenRatio ^ (4*k) / Real.sqrt (k : ℝ)) := by
  have hh := mul_le_mul_of_nonneg_right (mid_cut b (2*k)) (Real.sqrt_nonneg (k:ℝ))
  have hs : (b.ways (2*k) (2*k) : ℝ) * r^(4*k) * Real.sqrt (k:ℝ) ≤ 128 := by
    rw [show 2*(2*k) = 4*k by omega] at hh
    linarith only [hh, root_energy hb, root_energy hb.turn]
  rw [r, inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div] at hs
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact (div_le_iff₀ (pow_pos Real.goldenRatio_pos _)).mp hs

end Heat

theorem square_upper (k : ℕ) (hk : 1 ≤ k) :
    (D (2*k) (2*k) : ℝ) ≤ 128 * (Real.goldenRatio ^ (4*k) / Real.sqrt (k:ℝ)) := by
  obtain ⟨b, hb, he⟩ := attained (2*k) (2*k)
    (P := fun a => a.Tiling (2*k) (2*k)) ⟨strip 0, aligned_tiling _ _⟩
  unfold D
  rw [← he]
  exact Heat.square_bound hb hk

end Grid

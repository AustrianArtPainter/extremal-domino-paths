import v3_resume.Grid.Energy

/-! Finite, one-dimensional Nash estimate, with an anchored left endpoint.
We use a free scalar in Young's inequality; no extremal eigenvalue is needed. -/
noncomputable section
namespace Grid.Heat
open Finset

theorem grad_succ (v : ℕ → ℝ) (t : ℕ) :
    grad v (t+1) = grad v t + (v t - v (t+1))^2 := by
  rw [grad, sum_range_succ, ← add_assoc, grad]

theorem last_point (v : ℕ → ℝ) (q : ℝ) (t : ℕ) :
    2*q*(v t)^2 + 2*q^2*(v t)^2 ≤
    grad v t + 4*q^2 * ∑ j ∈ range (t+1), (v j)^2 := by
  induction t with
  | zero =>
    simp [grad]
    nlinarith only [sq_nonneg (v 0 - q*v 0), sq_nonneg (q*v 0)]
  | succ t ih =>
    rw [sum_range_succ _ (t+1), grad_succ]
    nlinarith only [ih, sq_nonneg (v (t+1) - v t - q*(v t + v (t+1))),
      sq_nonneg (q*(v t-v (t+1)))]

theorem any_point (v : ℕ → ℝ) (q : ℝ) (t i : ℕ) (hi : i ≤ t) :
    2*q*(v i)^2 ≤ grad v t + 4*q^2 * ∑ j ∈ range (t+1), (v j)^2 := by
  induction t, hi using Nat.le_induction with
  | base => nlinarith only [last_point v q i, sq_nonneg (q*v i)]
  | succ t _ ih =>
    rw [sum_range_succ _ (t+1), grad_succ]
    nlinarith only [ih, sq_nonneg (v t - v (t+1)), sq_nonneg (q*v (t+1))]

theorem nash (v w : ℕ → ℝ) (t : ℕ) (E : ℝ) (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i, 1/4 ≤ w i)
    (hm : ∑ i ∈ range (t+1), w i * v i ≤ 1)
    (he : E = ∑ i ∈ range (t+1), w i * v i ^ 2) :
    E ^ 3 ≤ 16 * grad v t := by
  have hp : ∀ i, 0 ≤ w i := by intro i; linarith [hw i]
  have hn : 0 ≤ E := by
    rw [he]
    exact sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hs : ∑ i ∈ range (t+1), v i ^ 2 ≤ 4*E := by
    rw [he, mul_sum]
    apply sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (v i))]
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range (t+1)) v (nonempty_range_iff.mpr (by omega))
  have hem : E ≤ v i := by
    refine le_trans ?_ (mul_le_of_le_one_left (hv i) hm)
    rw [he, sum_mul]
    apply sum_le_sum
    intro j hj
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmax j hj) (mul_nonneg (hp j) (hv j))
  have hleft : E^2 ≤ (v i)^2 := by nlinarith only [hem, hn]
  have a := any_point v (E/16) t i (mem_range_succ_iff.mp hi)
  nlinarith only [a, mul_le_mul_of_nonneg_left hleft hn,
    mul_le_mul_of_nonneg_left hs (sq_nonneg E)]

theorem two_drop {b : Board} {n : ℕ} (hb : b.Tiling n n) (t : ℕ) (ht : t+2 ≤ n) :
    energy b (t+2) ^ 3 ≤ 1024 * (energy b t - energy b (t+2)) := by
  have h1 := nash (fun i => f b i (t+1-i)) (fun i => mu b i (t+1-i)) (t+1)
    (energy b (t+1)) (fun _ => f_nonneg ..) (fun _ => mu_low ..)
    (mass_le b hb.free _ (by omega)) rfl
  have h2 := gradient b hb t ht
  have h3 := pow_le_pow_left₀ (energy_nonneg b (t+2)) (energy_step b hb.free (t+1) (by omega)) 3
  linarith only [h1,h2,h3]

/-- Recurrence lemma without division by an energy, so zero is allowed. -/
theorem induct_decay (j a c : ℝ) (hj : 0 ≤ j) (hc : 0 ≤ c)
    (ha : (j+1)*a^2 ≤ 1024) (hd : c^3 ≤ 1024*(a-c)) :
    (j+1+1)*c^2 ≤ 1024 := by
  by_cases h : 512 ≤ (j+1)*c^2
  · have hy : 2*c^4 ≤ 1024*(a^2-c^2) := by
      nlinarith only [mul_le_mul_of_nonneg_left hd hc, sq_nonneg (a-c)]
    have hy' := mul_le_mul_of_nonneg_left hy (show 0 ≤ j+1 by linarith)
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg c)
    nlinarith only [hy', h', ha]
  · nlinarith only [h, mul_nonneg hj (sq_nonneg c)]

theorem even_decay {b : Board} {n : ℕ} (hb : b.Tiling n n) (k : ℕ) (hk : 2*k ≤ n) :
    ((k:ℝ)+1) * energy b (2*k) ^ 2 ≤ 1024 := by
  induction k with
  | zero =>
    norm_num
    nlinarith [energy_zero b, energy_nonneg b 0]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega, Nat.cast_succ]
    exact induct_decay _ _ _ (by positivity) (energy_nonneg ..)
      (ih (by omega))
      (two_drop hb (2*k) (by omega))

end Grid.Heat

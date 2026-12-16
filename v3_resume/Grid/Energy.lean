import v3_resume.Grid.Flux

/-! The loss at the left endpoint and the Dirichlet cost both come out
of the same energy drop. For tilings two consecutive drops suffice. -/
noncomputable section
namespace Grid.Heat
open Board Finset
variable (b : Board)

def charge (i j : ℕ) :=
  wu b i j * (f b i j - f b i (j+1))^2 +
  we b i j * (f b i j - f b (i+1) j)^2

def cost := diag (charge b)

theorem charge_nn (i j : ℕ) : 0 ≤ charge b i j :=
  add_nonneg (mul_nonneg (wu_nonneg ..) (sq_nonneg _))
    (mul_nonneg (we_nonneg ..) (sq_nonneg _))

theorem cost_nn (t : ℕ) : 0 ≤ cost b t := by
  unfold cost diag
  exact sum_nonneg fun _ _ => charge_nn ..

theorem win_energy {n : ℕ} (hb : b.Free n n) (t : ℕ) (ht : t < n) :
    diag (fun i j => win b i j * f b i j ^ 2) (t+1) + f b 0 (t+1) ^ 2 / 16 ≤
    energy b (t+1) := by
  unfold energy diag
  rw [sum_range_succ', sum_range_succ' (fun i => mu b i (t+1-i) * f b i (t+1-i)^2),
    add_assoc]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    apply mul_le_mul_of_nonneg_right (win_le b hb _ _ (by omega)) (sq_nonneg _)
  · simp only [Nat.sub_zero, win]
    nlinarith [mul_le_mul_of_nonneg_right (incoming_left b t) (sq_nonneg (f b 0 (t+1)))]

theorem decay {n : ℕ} (hb : b.Free n n) (t : ℕ) (ht : t < n) :
    cost b t + f b 0 (t+1) ^ 2 / 16 + energy b (t+1) ≤ energy b t := by
  have ha : energy b (t+1) =
      diag (fun x y => wu b x y * f b x y * f b x (y+1) +
        we b x y * f b x y * f b (x+1) y) t := by
    simpa only [energy, sq, mul_assoc] using transport b t (f b)
  have hd : cost b t + 2 * energy b (t+1) ≤ energy b t +
      diag (fun i j => win b i j * f b i j ^ 2) (t+1) := by
    rw [ha, incoming_sum b t (fun i j => f b i j ^ 2)]
    unfold cost energy diag
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    have h := outgoing b i (t-i) (hb i (by omega) (t-i) (by omega))
    dsimp only [charge]
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (f b i (t-i)))]
  linarith [win_energy b hb t ht]

theorem energy_step {n : ℕ} (hb : b.Free n n) (t : ℕ) (ht : t < n) :
    energy b (t+1) ≤ energy b t := by
  linarith [decay b hb t ht, cost_nn b t, sq_nonneg (f b 0 (t+1))]

theorem up_diff (i j : ℕ) (hu : b.u i j = 1) :
    (f b i j - f b i (j+1))^2 ≤ 8 * charge b i j := by
  unfold charge
  linarith [mul_le_mul_of_nonneg_right (wu_low b i j hu) (sq_nonneg (f b i j - f b i (j+1))),
    mul_nonneg (we_nonneg b i j) (sq_nonneg (f b i j - f b (i+1) j))]

theorem east_diff (i j : ℕ) (he : b.e i j = 1) :
    (f b i j - f b (i+1) j)^2 ≤ 8 * charge b i j := by
  unfold charge
  linarith [mul_le_mul_of_nonneg_right (we_low b i j he) (sq_nonneg (f b i j - f b (i+1) j)),
    mul_nonneg (wu_nonneg b i j) (sq_nonneg (f b i j - f b i (j+1)))]

private theorem triangle (x y z : ℝ) : (x-y)^2 ≤ 2*((x-z)^2+(y-z)^2) := by
  nlinarith only [sq_nonneg (x+y-2*z)]

/-- The two off-diagonal vertices of a cell share a parent or share a child. -/
theorem cell_gradient (i j : ℕ) (hs : b.sides i j = 3) :
    (f b i (j+1) - f b (i+1) j)^2 ≤
    32 * (charge b i j + charge b i (j+1) + charge b (i+1) j) := by
  have hu := b.u_le i j
  have he := b.e_le i j
  have hu' := b.u_le (i+1) j
  have he' := b.e_le i (j+1)
  unfold sides at hs
  rcases show b.u i j = 1 ∧ b.e i j = 1 ∨ b.u (i+1) j = 1 ∧ b.e i (j+1) = 1 by omega with a|a
  · nlinarith only [triangle (f b i (j+1)) (f b (i+1) j) (f b i j),
      up_diff b i j a.1, east_diff b i j a.2, charge_nn b i (j+1), charge_nn b (i+1) j]
  · linarith only [triangle (f b i (j+1)) (f b (i+1) j) (f b (i+1) (j+1)),
      up_diff b (i+1) j a.1, east_diff b i (j+1) a.2, charge_nn b i j,
      charge_nn b i (j+1), charge_nn b (i+1) j]

def grad (v : ℕ → ℝ) (t : ℕ) := v 0 ^ 2 + ∑ i ∈ range t, (v i - v (i+1)) ^ 2

theorem gradient {n : ℕ} (hb : b.Tiling n n) (t : ℕ) (ht : t+2 ≤ n) :
    grad (fun i => f b i (t+1-i)) (t+1) ≤ 64 * (energy b t - energy b (t+2)) := by
  have ha : (∑ i ∈ range (t+1), charge b i (t-i+1)) ≤ cost b (t+1) := by
    unfold cost diag
    rw [sum_range_succ _ (t+1)]
    apply le_trans _ (le_add_of_nonneg_right (charge_nn ..))
    apply sum_le_sum
    intro i hi
    rw [show t-i+1=t+1-i by have := mem_range.mp hi; omega]
  have hc : (∑ i ∈ range (t+1), charge b (i+1) (t-i)) ≤ cost b (t+1) := by
    unfold cost diag
    rw [sum_range_succ' _ (t+1)]
    simp only [Nat.add_sub_add_right]
    exact le_add_of_nonneg_right (charge_nn ..)
  have hd : (∑ i ∈ range (t+1), (f b i (t+1-i) - f b (i+1) (t+1-(i+1)))^2) ≤
      ∑ i ∈ range (t+1), 32 * (charge b i (t-i) + charge b i (t-i+1) + charge b (i+1) (t-i)) := by
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rw [Nat.add_sub_add_right, show t+1-i = t-i+1 by omega]
    exact cell_gradient b i (t-i) (hb.cell _ (by omega) _ (by omega))
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at hd
  change _ ≤ 32 * (cost b t + _ + _) at hd
  simp only [grad, Nat.sub_zero]
  linarith only [ha, hc, hd, decay b hb.free t (by omega), decay b hb.free (t+1) (by omega),
    cost_nn b t, sq_nonneg (f b 0 (t+1)), sq_nonneg (f b 0 (t+1+1))]

end Grid.Heat

import v3_resume.Grid.Weights

/-! Adjoint identities for the two adjacent diagonals, with one-sided mass decay. -/
noncomputable section
namespace Grid.Heat
open Board Finset

def diag (q : ℕ → ℕ → ℝ) (t : ℕ) := ∑ x ∈ range (t+1), q x (t-x)

theorem diag_zero (q : ℕ → ℕ → ℝ) : diag q 0 = q 0 0 := by simp [diag]

variable (b : Board)

def f (x y : ℕ) := (b.ways x y : ℝ) * r^(x+y) / g b x y
def mass := diag fun x y => mu b x y * f b x y
def energy := diag fun x y => mu b x y * f b x y ^ 2
def win : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, j+1 => wu b 0 j
  | i+1, 0 => we b i 0
  | i+1, j+1 => we b i (j+1) + wu b (i+1) j

theorem f_nonneg (i j : ℕ) : 0 ≤ f b i j :=
  div_nonneg (mul_nonneg (by positivity) (pow_nonneg r_pos.le _)) (g_pos ..).le

theorem energy_nonneg (t : ℕ) : 0 ≤ energy b t := by
  unfold energy diag
  exact sum_nonneg fun i _ => mul_nonneg (mu_pos b i _).le (sq_nonneg _)

theorem mass_zero : mass b 0 ≤ 1 := by
  simp only [mass, diag_zero, f, mu, ways, Nat.cast_one, Nat.add_zero, pow_zero, mul_one]
  have := g_pos b 0 0
  calc
    _ = h b 0 0 := by field_simp
    _ ≤ _ := h_high ..

theorem energy_zero : energy b 0 ≤ 2 := by
  simp only [energy, diag_zero, f, mu, ways, Nat.cast_one, Nat.add_zero, pow_zero, mul_one]
  have hh := g_pos b 0 0
  calc
    _ = h b 0 0 / g b 0 0 := by field_simp
    _ ≤ _ := (div_le_iff₀ hh).mpr (by linarith [g_low b 0 0, h_high b 0 0])

theorem left_flux (y : ℕ) :
    mu b 0 (y+1) * f b 0 (y+1) = wu b 0 y * f b 0 y := by
  have h1 := g_pos b 0 (y+1)
  have h2 := g_pos b 0 y
  simp only [f, mu, wu, ways, Nat.cast_mul, Nat.zero_add, pow_succ]
  field_simp

theorem right_flux (x : ℕ) :
    mu b (x+1) 0 * f b (x+1) 0 = we b x 0 * f b x 0 := by
  have h1 := g_pos b (x+1) 0
  have h2 := g_pos b x 0
  simp only [f, mu, we, ways, Nat.cast_mul, Nat.add_zero, pow_succ]
  field_simp

theorem mid_flux (x y : ℕ) :
    mu b (x+1) (y+1) * f b (x+1) (y+1) =
    we b x (y+1) * f b x (y+1) + wu b (x+1) y * f b (x+1) y := by
  have h1 := g_pos b (x+1) (y+1)
  have h2 := g_pos b x (y+1)
  have h3 := g_pos b (x+1) y
  simp only [f, mu, we, wu, ways, Nat.cast_mul, Nat.cast_add,
    show x+1+(y+1)=x+y+1+1 by omega, show x+1+y=x+y+1 by omega, Nat.add_assoc x y 1]
  simp only [pow_succ, ← Nat.add_assoc]
  field_simp

theorem transport (t : ℕ) (q : ℕ → ℕ → ℝ) :
    diag (fun x y => mu b x y * f b x y * q x y) (t+1) =
    diag (fun x y => wu b x y * f b x y * q x (y+1) + we b x y * f b x y * q (x+1) y) t := by
  unfold diag
  apply gather t _ (fun i => wu b i (t-i) * f b i (t-i) * q i (t-i+1))
    (fun i => we b i (t-i) * f b i (t-i) * q (i+1) (t-i))
  · simp [left_flux]
  · simp [right_flux]
  · intro i hi
    simp only [Nat.add_sub_add_right]
    rw [show t-i=t-(i+1)+1 by omega, mid_flux, add_mul]

theorem incoming_sum (t : ℕ) (q : ℕ → ℕ → ℝ) :
    diag (fun x y => win b x y * q x y) (t+1) =
    diag (fun x y => wu b x y * q x (y+1) + we b x y * q (x+1) y) t := by
  unfold diag
  apply gather t _ (fun i => wu b i (t-i) * q i (t-i+1))
    (fun i => we b i (t-i) * q (i+1) (t-i))
  · simp [win]
  · simp [win]
  · intro i hi
    simp only [Nat.add_sub_add_right]
    rw [show t-i=t-(i+1)+1 by omega, win, add_mul]

theorem mass_le {n : ℕ} (hf : b.Free n n) (t : ℕ) (ht : t ≤ n) :
    mass b t ≤ 1 := by
  induction t with
  | zero => exact mass_zero _
  | succ t ih =>
    have he := transport b t (fun _ _ => 1)
    simp only [mul_one] at he
    refine le_trans (le_of_eq he) (le_trans ?_ (ih (by omega)))
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    dsimp only
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (outgoing b _ _ (hf i (by omega) (t-i) (by omega)))
      (f_nonneg ..)

theorem win_le {n : ℕ} (hf : b.Free n n) (i j : ℕ) (ht : i+j ≤ n) :
    win b i j ≤ mu b i j := by
  cases i <;> cases j
  · exact (mu_pos ..).le
  · rename_i j
    rw [win]; linarith [incoming_left b j]
  · exact incoming_right ..
  · exact incoming b _ _ (hf _ (by omega) _ (by omega))

end Grid.Heat

import v3_resume.Grid.Cut
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two-sided weights for the directed grid, up to the middle diagonal.
Edges refer to their southwestern endpoints. -/
noncomputable section
namespace Grid.Heat
open Board

def r : ℝ := Real.goldenRatio⁻¹

theorem r_pos : 0 < r := inv_pos.mpr Real.goldenRatio_pos

theorem r_eq : r * r + r = 1 := by
  rw [r, Real.inv_goldenRatio]
  nlinarith [Real.goldenConj_sq]

theorem r_lo : (1:ℝ)/2 ≤ r := by nlinarith [r_pos, r_eq]
theorem r_hi : r ≤ (3:ℝ)/4 := by nlinarith [r_eq]
theorem r_one : r ≤ 1 := by linarith [r_hi]

def gate (a c : ℕ) := if a+c = 2 then (1:ℝ) else r

theorem gate_low (a c : ℕ) : 1/2 ≤ gate a c := by
  unfold gate
  split <;> linarith [r_lo]

theorem gate_high (a c : ℕ) : gate a c ≤ 1 := by
  unfold gate
  split <;> linarith [r_one]

theorem gate_bound {a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1)
    {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (hf : a+c=2 → x=r ∨ y=r) :
    r * (a*x + c*y) ≤ gate a c := by
  have hr := r_pos
  have he := r_eq
  have hxr := mul_le_of_le_one_right hr.le hx
  have hyr := mul_le_of_le_one_right hr.le hy
  have heither : a=1 → c=1 → x=r ∨ y=r := fun h k => hf (by omega)
  rcases Nat.eq_zero_or_pos a with h|h
  · subst a
    rcases show c=0 ∨ c=1 by omega with h|h <;> subst c <;> norm_num [gate] <;> linarith
  · have h1 : a=1 := by omega
    subst a
    rcases show c=0 ∨ c=1 by omega with h|h
    · subst c; norm_num [gate]; exact hxr
    · subst c
      rcases heither rfl rfl with f|f <;> norm_num [gate, f] <;> nlinarith

def h (b : Board) (x y : ℕ) := gate (b.u x y) (b.e x y)
def g (b : Board) : ℕ → ℕ → ℝ
  | 0, _ => r
  | _+1, 0 => r
  | i+1, j+1 => gate (b.u (i+1) j) (b.e i (j+1))

variable (b : Board) (x y : ℕ)

theorem g_low : 1/2 ≤ g b x y := by
  cases x <;> cases y <;> first | exact r_lo | exact gate_low ..
theorem g_high : g b x y ≤ 1 := by
  cases x <;> cases y <;> first | exact r_one | exact gate_high ..
theorem h_low : 1/2 ≤ h b x y := gate_low ..
theorem h_high : h b x y ≤ 1 := gate_high ..
theorem g_pos : 0 < g b x y := by linarith [g_low b x y]
theorem h_pos : 0 < h b x y := by linarith [h_low b x y]

def mu := g b x y * h b x y
def wu := r * b.u x y * g b x y * h b x (y+1)
def we := r * b.e x y * g b x y * h b (x+1) y

theorem mu_low : 1/4 ≤ mu b x y := by
  unfold mu
  nlinarith [g_low b x y, h_low b x y]
theorem mu_pos : 0 < mu b x y := by linarith [mu_low b x y]

theorem wu_nonneg : 0 ≤ wu b x y := by
  unfold wu
  exact mul_nonneg (mul_nonneg (mul_nonneg r_pos.le (by positivity)) (g_pos ..).le) (h_pos ..).le
theorem we_nonneg : 0 ≤ we b x y := by
  unfold we
  exact mul_nonneg (mul_nonneg (mul_nonneg r_pos.le (by positivity)) (g_pos ..).le) (h_pos ..).le

theorem wu_low (hu : b.u x y = 1) : 1/8 ≤ wu b x y := by
  simp only [wu, hu, Nat.cast_one, mul_one]
  calc
    (1:ℝ)/8 = (1/2)*(1/2)*(1/2) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul r_lo (g_low ..) (by norm_num) r_pos.le)
      (h_low ..) (by norm_num) (mul_pos r_pos (g_pos ..)).le

theorem we_low (he : b.e x y = 1) : 1/8 ≤ we b x y := by
  simp only [we, he, Nat.cast_one, mul_one]
  calc
    (1:ℝ)/8 = (1/2)*(1/2)*(1/2) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul r_lo (g_low ..) (by norm_num) r_pos.le)
      (h_low ..) (by norm_num) (mul_pos r_pos (g_pos ..)).le

theorem outgoing (hf : b.sides x y ≤ 3) : wu b x y + we b x y ≤ mu b x y := by
  have ha : b.u x y + b.e x y = 2 → h b x (y+1) = r ∨ h b (x+1) y = r := by
    intro he
    unfold sides at hf
    have h₁ := b.u_le x (y+1)
    have h₂ := b.e_le (x+1) y
    by_cases hc : b.u x (y+1) + b.e x (y+1) = 2
    · right; exact ite_eq_right (by omega)
    · left; exact ite_eq_right hc
  have q := gate_bound (b.u_le x y) (b.e_le x y) (h_high b x (y+1)) (h_high b (x+1) y) ha
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left q (g_pos b x y).le)
  unfold wu we
  ring

theorem g_no_e (he : b.e x y = 0) : g b (x+1) y = r := by
  cases y with
  | zero => rfl
  | succ j =>
    rw [g, gate, he, ite_eq_right]
    have := b.u_le (x+1) j
    omega

theorem g_no_u (hu : b.u x y = 0) : g b x (y+1) = r := by
  cases x with
  | zero => rfl
  | succ i =>
    rw [g, gate, hu, ite_eq_right]
    have := b.e_le i (y+1)
    omega

theorem incoming (hf : b.sides x y ≤ 3) :
    we b x (y+1) + wu b (x+1) y ≤ mu b (x+1) (y+1) := by
  have ha : b.u (x+1) y + b.e x (y+1) = 2 → g b (x+1) y = r ∨ g b x (y+1) = r := by
    intro he
    unfold sides at hf
    rcases show b.e x y=0 ∨ b.u x y=0 by omega with h1|h1
    · exact Or.inl (g_no_e b x y h1)
    · exact Or.inr (g_no_u b x y h1)
  have q := gate_bound (b.u_le (x+1) y) (b.e_le x (y+1))
    (g_high b (x+1) y) (g_high b x (y+1)) ha
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right q (h_pos b (x+1) (y+1)).le)
  unfold wu we
  ring

theorem incoming_left (j : ℕ) : wu b 0 j + 1/16 ≤ mu b 0 (j+1) := by
  have hu : (b.u 0 j : ℝ) ≤ 1 := by exact_mod_cast b.u_le 0 j
  have hl : r*(b.u 0 j : ℝ) ≤ 3/4 := (mul_le_of_le_one_right r_pos.le hu).trans r_hi
  have hh := h_low b 0 (j+1)
  have hq : 1/4 ≤ r * h b 0 (j+1) := by nlinarith [r_lo]
  simp only [wu, mu, g]
  nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ r * h b 0 (j+1) by linarith)]

theorem incoming_right (i : ℕ) : we b i 0 ≤ mu b (i+1) 0 := by
  have he : (b.e i 0 : ℝ) ≤ 1 := by exact_mod_cast b.e_le i 0
  have hg : g b i 0 ≤ 1 := g_high ..
  unfold we mu
  rw [show g b (i+1) 0 = r from rfl]
  apply mul_le_mul_of_nonneg_right _ (h_pos ..).le
  exact (mul_le_of_le_one_right (mul_nonneg r_pos.le (by positivity)) hg).trans
    (mul_le_of_le_one_right r_pos.le he)

end Grid.Heat

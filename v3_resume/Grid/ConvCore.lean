import v3_resume.Grid.Strips
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The Fibonacci convolution for the two branches of the rectangle recurrence.
All coefficients and all comparisons are in ℕ. The coefficient sequence is
that of H(x) = 1 + x³ / (1 - x - x²). -/
set_option warningAsError true

namespace Grid
open Finset

/-- Coefficients of H, starting with 1, 0, 0, 1, 1, 2. -/
def convWeight : ℕ → ℕ
  | 0 => 1
  | i+1 => Nat.fib (i-1)

def R (m s : ℕ) := conv convWeight m s
def S (m s : ℕ) := ∑ i ∈ range (m+1), convWeight i * J (m-i) s

theorem F_one (s : ℕ) : F 1 s = s+1 := by
  induction s with
  | zero => exact F_base 1
  | succ s ih => rw [F_pascal 0, F_zero, ih, Nat.add_comm]

@[simp] theorem J_zero (s : ℕ) : J 0 s = 1 := by simp [J]
theorem J_one (s : ℕ) : J 1 s = s+1 := by simp [J, F_one]
theorem J_base (m : ℕ) : J m 0 = m/2+1 := by simp [J]

theorem J_step (m s : ℕ) : J (m+2) s = F (m+2) s + J m s := by
  unfold J
  rw [show (m+2)/2=m/2+1 by omega, sum_range_succ' _ (m/2+1), Nat.add_comm]
  simp only [Nat.mul_zero, Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show m+2-2*(i+1)=m-2*i by omega]

theorem F_le_J (m s : ℕ) : F m s ≤ J m s := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => rw [F_one, J_one]
    | succ m => rw [J_step]; exact Nat.le_add_right _ _

@[simp] theorem R_zero (s : ℕ) : R 0 s = 1 := by simp [R, conv, convWeight]
@[simp] theorem S_zero (s : ℕ) : S 0 s = 1 := by simp [S, convWeight]
theorem R_one (s : ℕ) : R 1 s = s+1 := by
  simp [R, conv, convWeight, sum_range_succ, F_one]
theorem S_one (s : ℕ) : S 1 s = s+1 := by
  simp [S, convWeight, sum_range_succ, J_one]

theorem F_le_R (m s : ℕ) : F m s ≤ R m s := by
  unfold R conv
  rw [sum_range_succ', convWeight, Nat.sub_zero, Nat.one_mul]
  exact Nat.le_add_left _ _

theorem J_le_S (m s : ℕ) : J m s ≤ S m s := by
  unfold S
  rw [sum_range_succ', convWeight, Nat.sub_zero, Nat.one_mul]
  exact Nat.le_add_left _ _

theorem R_le_S (m s : ℕ) : R m s ≤ S m s := by
  unfold R S conv
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (F_le_J _ _)

theorem R_pascal (m s : ℕ) : R (m+1) (s+1) = R m (s+1) + R (m+1) s :=
  conv_step convWeight m s

theorem S_step (m s : ℕ) : S (m+2) s = R (m+2) s + S m s := by
  have h : (∑ i ∈ range (m+1), convWeight i * J (m+2-i) s) =
      (∑ i ∈ range (m+1), convWeight i * F (m+2-i) s) + S m s := by
    unfold S
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [show m+2-i=m-i+2 by have := mem_range.mp hi; omega, J_step, Nat.mul_add]
  unfold S R conv at *
  rw [sum_range_succ _ (m+2), sum_range_succ _ (m+1), h,
    sum_range_succ _ (m+2), sum_range_succ _ (m+1)]
  rw [Nat.sub_self, show m+2-(m+1)=1 by omega, J_zero, F_zero, J_one, F_one]
  omega

private theorem pascal_lift (a b : ℕ → ℕ → ℕ) (ha₀ : ∀ s, a 0 s = 1) (h₀ : ∀ s, b 0 s = 1)
    (h₁ : ∀ s, b 1 s = a 1 s) (ha : ∀ m s, a (m+1) (s+1) = a m (s+1) + a (m+1) s)
    (hb : ∀ m s, b (m+2) s = a (m+2) s + b m s) (m s : ℕ) :
    b (m+1) (s+1) = b m (s+1) + b (m+1) s := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [h₁, h₀, h₁, ha 0 s, ha₀]
  | one =>
    rw [hb 0, hb 0, ha 1, h₁, h₀, h₀, Nat.add_assoc]
  | more m ih _ =>
    rw [hb (m+1), hb m, hb (m+1), ha (m+2), ih]
    ac_rfl

theorem J_pascal (m s : ℕ) : J (m+1) (s+1) = J m (s+1) + J (m+1) s :=
  pascal_lift F J F_zero J_zero (fun s => (J_one s).trans (F_one s).symm) F_pascal J_step m s

theorem S_pascal (m s : ℕ) : S (m+1) (s+1) = S m (s+1) + S (m+1) s :=
  pascal_lift R S R_zero S_zero (fun s => (S_one s).trans (R_one s).symm) R_pascal S_step m s

theorem R_base (m : ℕ) : R (m+1) 0 = Nat.fib (m+1) := by
  induction m with
  | zero => simp [R_one]
  | succ m ih =>
    have h : R (m+2) 0 = R (m+1) 0 + Nat.fib m := by
      unfold R conv
      rw [sum_range_succ _ (m+2)]
      simp [convWeight]
    rw [h, ih, Nat.fib_add_two (n := m), Nat.add_comm]

theorem S_base (m : ℕ) : S m 0 = Nat.fib (m+1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [S_one]
  | more m ih _ =>
    rw [S_step, R_base (m+1), ih, Nat.fib_add_two (n := m+1), Nat.add_comm]

/-- The odd boundary value J m 0 is dominated by the convolution. -/
theorem S_boundary (m : ℕ) : m/2 + 1 ≤ S m 0 := by
  rw [← J_base]
  exact J_le_S _ _

theorem R_boundary (m : ℕ) : 1 ≤ R m 0 := by
  rw [← F_base m]
  exact F_le_R _ _

/-- The first odd-height branch. -/
theorem S_first (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    S (m-1) s + S m (s-1) = S m s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  exact (S_pascal m s).symm

theorem S_second (m s : ℕ) :
    R m s + (if 2 ≤ m then S (m-2) s else 0) = S m s := by
  match m with
  | 0 => simp
  | 1 => simp [R_one, S_one]
  | m+2 => simp [S_step]

theorem R_first (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    R (m-1) s + R m (s-1) = R m s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  exact (R_pascal m s).symm

/-- The zero-height relation R (m+1) 0 = S m 0 propagates by Pascal. -/
theorem R_S_bridge (m s : ℕ) :
    R (m+1) (s+1) = S m (s+1) + F (m+1) s := by
  induction m generalizing s with
  | zero => rw [R_one, S_zero, F_one]; omega
  | succ m ih =>
    induction s with
    | zero =>
      rw [R_pascal (m+1) 0, S_pascal m 0, ih 0, R_base (m+1), S_base (m+1),
        F_base, F_base]
      ac_rfl
    | succ s hs =>
      rw [R_pascal (m+1) (s+1), S_pascal m (s+1), ih (s+1), hs, F_pascal (m+1) s]
      ac_rfl

theorem R_gap (m s : ℕ) :
    R (m+2) (s+1) = S (m+2) s + R m (s+1) +
      (if s = 0 then 0 else F (m+1) (s-1)) := by
  rw [R_pascal (m+1) s, S_step, R_pascal m s]
  cases s with
  | zero =>
    rw [R_base, S_base, ite_eq_left rfl, Nat.add_zero]
    ac_rfl
  | succ s =>
    rw [R_S_bridge, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one]
    ac_rfl

/-- The exact gap at positive width for half-height at least two. -/
theorem R_second_exact (m s : ℕ) (hm : 1 ≤ m) (hs : 2 ≤ s) :
    S m (s-1) + (if 2 ≤ m then R (m-2) s else 0) + F (m-1) (s-2) = R m s := by
  match m with
  | 0 => omega
  | 1 => simp [S_one, R_one]; omega
  | m+2 =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [R_gap, ite_eq_right (by omega : s ≠ 0), ite_eq_left (by omega : 2 ≤ m+2)]
    simp

theorem R_second (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    S m (s-1) + (if 2 ≤ m then R (m-2) s else 0) ≤ R m s := by
  match m with
  | 0 => omega
  | 1 => simp [S_one, R_one]
  | m+2 =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [R_gap, ite_eq_left (by omega : 2 ≤ m+2), Nat.add_sub_cancel, Nat.succ_sub_one]
    exact Nat.le_add_right _ _

theorem F_first (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    F (m-1) s + F m (s-1) = F m s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  exact (F_pascal m s).symm

theorem J_first (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    J (m-1) s + J m (s-1) = J m s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  exact (J_pascal m s).symm

theorem J_second (m s : ℕ) :
    F m s + (if 2 ≤ m then J (m-2) s else 0) = J m s := by
  match m with
  | 0 => simp
  | 1 => simp [F_one, J_one]
  | m+2 => simp [J_step]

/-- Nonnegative correction to the even-height benchmark. -/
def C (m s : ℕ) := R m s - F m s

theorem R_eq_F_add_C (m s : ℕ) : R m s = F m s + C m s :=
  (Nat.add_sub_of_le (F_le_R m s)).symm

@[simp] theorem C_zero (s : ℕ) : C 0 s = 0 := by simp [C]
theorem C_one (s : ℕ) : C 1 s = 0 := by simp [C, R_one, F_one]

theorem C_pascal (m s : ℕ) : C (m+1) (s+1) = C m (s+1) + C (m+1) s := by
  have h := R_pascal m s
  rw [R_eq_F_add_C, R_eq_F_add_C, R_eq_F_add_C, F_pascal] at h
  omega

theorem C_two (s : ℕ) : C 2 s = 0 := by
  induction s with
  | zero => simp [C, R_base 1]
  | succ s hs => rw [C_pascal 1 s, C_one, hs]

theorem C_mono (m s : ℕ) : C m s ≤ C (m+1) s := by
  cases s with
  | zero =>
    have h : R (m+1) 0 = R m 0 + convWeight (m+1) := by
      unfold R conv
      rw [sum_range_succ _ (m+1)]
      simp
    rw [R_eq_F_add_C, R_eq_F_add_C, F_base, F_base] at h
    omega
  | succ s => rw [C_pascal]; exact Nat.le_add_right _ _

theorem C_mono_s (m s : ℕ) : C m s ≤ C m (s+1) := by
  cases m with
  | zero => simp
  | succ m => rw [C_pascal]; exact Nat.le_add_left _ _

/-- Coefficient recurrence after multiplying the correction by 1 - x - x². -/
theorem C_step (m s : ℕ) :
    C (m+3) s = F m s + C (m+2) s + C (m+1) s := by
  induction s generalizing m with
  | zero =>
    have h : R (m+3) 0 = R (m+2) 0 + R (m+1) 0 := by
      rw [R_base (m+2), R_base (m+1), R_base m, Nat.fib_add_two (n := m+1), Nat.add_comm]
    rw [R_eq_F_add_C, R_eq_F_add_C, R_eq_F_add_C, F_base, F_base, F_base] at h
    rw [F_base]
    omega
  | succ s ih =>
    induction m with
    | zero =>
      rw [C_pascal 2 s, ih 0, F_zero, F_zero, C_two, C_two, C_one, C_one]
    | succ m hm =>
      conv_lhs => rw [C_pascal (m+3) s, hm, ih (m+1)]
      conv_rhs => rw [F_pascal, C_pascal (m+1) s, C_pascal (m+2) s]
      ac_rfl

end Grid

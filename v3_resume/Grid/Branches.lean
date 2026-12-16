import v3_resume.Grid.Cut
import v3_resume.Grid.Strips

/-! Exact domains of the two local path bounds. Negative residual dimensions
mean that the corresponding branch contains no path. -/
namespace Grid.Board

variable (b : Board)

def marked : Prop := b.e 0 0 * b.u 1 0 = 0
instance : Decidable b.marked := inferInstanceAs (Decidable (b.e 0 0 * b.u 1 0 = 0))

theorem first_NN {m n : ℕ} (hb : b.Free (m+1) (n+1)) (h : ¬b.marked) :
    b.u 0 0 * b.e 0 1 = 0 := by
  have hs := hb 0 (by omega) 0 (by omega)
  simp only [sides, Nat.zero_add] at hs
  unfold marked at h
  rcases show b.u 0 0=0 ∨ b.e 0 1=0 by
    have h1 := Nat.pos_of_ne_zero (show b.e 0 0 ≠ 0 by intro z; simp [z] at h)
    have h2 := Nat.pos_of_ne_zero (show b.u 1 0 ≠ 0 by intro z; simp [z] at h)
    omega with h1|h1 <;> simp [h1]

theorem bit_mul {x : ℕ} (y : ℕ) (h : x ≤ 1) : x*y ≤ y :=
  (Nat.mul_comm _ _).trans_le (mul_bit _ h)

theorem second_bound (m n : ℕ) (h : b.marked) :
    b.ways (m+1) (n+1) ≤
    (b.off 0 1).ways (m+1) n + (if 1 ≤ m then (b.off 2 0).ways (m-1) (n+1) else 0) := by
  rw [first, Nat.add_comm]
  apply Nat.add_le_add (bit_mul _ (b.u_le ..))
  unfold marked at h
  cases m with
  | zero =>
    rw [first_u, ← Nat.mul_assoc, off_u]
    simp [h]
  | succ m =>
    rw [first, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, off_u]
    simp only [Nat.add_zero, h, Nat.zero_mul, off_off, Nat.le_add_left, Nat.add_sub_cancel,
      ite_true, Nat.one_add, Nat.zero_add]
    exact bit_mul _ ((bit_mul _ (b.e_le ..)).trans ((b.off 1 0).e_le ..))

theorem first_bound (m n : ℕ) (h : b.u 0 0 * b.e 0 1 = 0) :
    b.ways (m+1) (n+1) ≤
    (b.off 1 0).ways m (n+1) + (if 1 ≤ n then (b.off 0 2).ways (m+1) (n-1) else 0) := by
  rw [first]
  apply Nat.add_le_add (bit_mul _ (b.e_le ..))
  cases n with
  | zero =>
    rw [first_e, ← Nat.mul_assoc, off_e]
    simp [h]
  | succ n =>
    rw [first, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, off_e]
    simp only [Nat.add_zero, h, Nat.zero_mul, off_off, Nat.le_add_left, Nat.add_sub_cancel,
      ite_true, Nat.one_add, Nat.zero_add]
    exact bit_mul _ ((bit_mul _ (b.u_le ..)).trans ((b.off 0 1).u_le ..))

theorem plain_bound (m s : ℕ) (hb : b.Free (m+1) (2*(s+1))) (hm : ¬b.marked) :
    b.ways (m+1) (2*(s+1)) ≤
    (b.off 1 0).ways m (2*(s+1)) + (b.off 0 2).ways (m+1) (2*s) := by
  rw [show 2*(s+1)=2*s+1+1 by omega] at hb ⊢
  simpa using b.first_bound m (2*s+1) (b.first_NN hb hm)

theorem flat (m : ℕ) : b.ways m 0 ≤ 1 := by simpa using b.ways_le m 0
theorem thin (n : ℕ) : b.ways 0 n ≤ 1 := by simpa using b.ways_le 0 n

theorem Free.turn {b : Board} {m n : ℕ} (hf : b.Free m n) : (b.turn m n).Free m n := by
  intro i hi j hj
  have hs := hf (m-1-i) (by omega) (n-1-j) (by omega)
  simp only [sides, Board.turn, e, u] at hs ⊢
  rw [show m-1-i+1 = m-i by omega, show n-1-j+1 = n-j by omega] at hs
  rw [show m-(i+1) = m-1-i by omega, show n-(j+1) = n-1-j by omega]
  omega

end Grid.Board

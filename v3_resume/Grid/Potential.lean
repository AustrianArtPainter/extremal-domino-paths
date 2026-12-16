import v3_resume.Grid.Rough
import v3_resume.Grid.ConvBound

/-! A stopped Pascal recurrence. The last parameter counts the number of
eligible *rows of starting points*. In particular it is unchanged by an
east step, and unchanged if only the opposite corner of the board is moved. -/
namespace Grid.Board

def pay (b : Board) (m s t : ℕ) : ℕ :=
  match m,s,t with
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | _+1, _+1, 0 => 0
  | i+1, j+1, z+1 =>
    if b.marked then C (i+1) (j+1)
    else pay (b.off 1 0) i (j+1) (z+1) + pay (b.off 0 2) (i+1) j z
termination_by m+s

@[simp] theorem pay_zero (b : Board) (s t : ℕ) : b.pay 0 s t = 0 := by rw [pay]
@[simp] theorem pay_flat (b : Board) (m t : ℕ) : b.pay m 0 t = 0 := by cases m <;> rw [pay]
@[simp] theorem pay_end (b : Board) (m s : ℕ) : b.pay m s 0 = 0 := by
  cases m <;> cases s <;> rw [pay]

theorem pay_le (b : Board) (m s t : ℕ) : b.pay m s t ≤ C m s := by
  cases m with
  | zero => simp
  | succ m =>
    cases s with
    | zero => simp
    | succ s =>
      cases t with
      | zero => simp
      | succ t =>
        rw [pay]
        split
        · exact le_rfl
        · rw [C_pascal]
          exact Nat.add_le_add (pay_le _ _ _ _) (pay_le _ _ _ _)
termination_by m+s

theorem pay_plain {b : Board} (h : ¬b.marked) (m s t : ℕ) :
    b.pay (m+1) (s+1) (t+1) =
    (b.off 1 0).pay m (s+1) (t+1) + (b.off 0 2).pay (m+1) s t := by
  rw [pay, ite_eq_right h]

/-- Extending the remote corner pays for both smaller rectangles. -/
theorem pay_super (b : Board) (m s t : ℕ) :
    b.pay m (s+1) t + b.pay (m+1) s t ≤ b.pay (m+1) (s+1) t := by
  cases t with
  | zero => simp
  | succ t =>
    by_cases h : b.marked
    · conv_rhs => rw [pay, ite_eq_left h, C_pascal]
      exact Nat.add_le_add (pay_le ..) (pay_le ..)
    · rw [pay_plain h]
      have he : (b.off 1 0).pay (m-1) (s+1) (t+1) + (b.off 1 0).pay m s (t+1) ≤
          (b.off 1 0).pay m (s+1) (t+1) := by
        cases m with
        | zero => simp
        | succ i => exact pay_super (b.off 1 0) i s (t+1)
      have hu : (b.off 0 2).pay m s t + (b.off 0 2).pay (m+1) (s-1) t ≤
          (b.off 0 2).pay (m+1) s t := by
        cases s with
        | zero => simp
        | succ j => exact pay_super (b.off 0 2) m j t
      have hleft : b.pay m (s+1) (t+1) ≤
          (b.off 1 0).pay (m-1) (s+1) (t+1) + (b.off 0 2).pay m s t := by
        cases m with
        | zero => simp
        | succ i => exact (pay_plain h i s t).le
      have hright : b.pay (m+1) s (t+1) ≤
          (b.off 1 0).pay m s (t+1) + (b.off 0 2).pay (m+1) (s-1) t := by
        cases s with
        | zero => simp
        | succ j => exact (pay_plain h m j t).le
      omega
termination_by m+s
decreasing_by all_goals omega

theorem pay_all (b : Board) (m s : ℕ) (hb : b.Free m (2*s)) :
    b.ways m (2*s) ≤ F m s + b.pay m s s := by
  cases m with
  | zero => simpa using b.thin (2*s)
  | succ m =>
    cases s with
    | zero => simpa using b.flat (m+1)
    | succ s =>
      by_cases hm : b.marked
      · rw [pay, ite_eq_left hm, ← R_eq_F_add_C]
        exact hb.rough_even
      · have he := pay_all (b.off 1 0) m (s+1) (hb.off _ _ _ _ (by omega) (by omega))
        have hu := pay_all (b.off 0 2) (m+1) s (hb.off _ _ _ _ (by omega) (by omega))
        rw [F_pascal, pay_plain hm]
        have hx := b.plain_bound m s hb hm
        omega
termination_by m+s

theorem marked_strict {b : Board} {m s : ℕ} (hb : b.Free (m+1) (2*(s+1))) (hm : b.marked)
    (hs : 2*(m+1) ≤ s+1) :
    b.ways (m+1) (2*(s+1)) + C (m+1) (s+1) < F (m+1) (s+1) := by
  have h1 := marked_even hb hm
  have h2 := R_second_strict (m+1) (s+1) (by omega) hs
  rw [Nat.add_sub_cancel, R_eq_F_add_C (m+1) (s+1)] at h2
  omega

end Grid.Board

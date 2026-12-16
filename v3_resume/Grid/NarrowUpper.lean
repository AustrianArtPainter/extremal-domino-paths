import v3_resume.Grid.NarrowStep

/-! Beyond height 16 no predecessor hits an exceptional square. The
second even branch has a strict gap, propagated directly by Pascal. -/
set_option warningAsError true

namespace Grid.Narrow

private theorem seed : ∀ k < 13, quickJ k 8 < quickF (k+1) 8 := by
  decide +kernel

/-- The difference F (k+1) s − J k s is positive above the initial row.
It is the sum of the two preceding differences whenever k is positive. -/
theorem tail_gap (k s : ℕ) (hk : k ≤ 12) (hs : 8 ≤ s) : J k s < F (k+1) s := by
  induction s, hs using Nat.le_induction generalizing k with
  | base =>
    rw [← quickJ_eq, ← quickF_eq]
    exact seed k (by omega)
  | succ s _ ih =>
    induction k with
    | zero => rw [J_zero, F_one]; omega
    | succ k ihk =>
      rw [J_pascal, F_pascal (k+1) s]
      exact Nat.add_lt_add (ihk (by omega)) (ih (k+1) hk)

theorem even_second (m s : ℕ) (hm : 1 ≤ m) (hw : m ≤ 14) (hs : 8 ≤ s) :
    J m s + (if 2 ≤ m then F (m-2) (s+1) else 0) < F m (s+1) := by
  match m with
  | 0 => omega
  | 1 => rw [J_one, F_one, ite_eq_right (by decide : ¬2 ≤ 1)]; omega
  | k+2 =>
    have h := tail_gap k s (by omega) hs
    rw [J_step, ite_eq_left (by omega : 2 ≤ k+2), Nat.add_sub_cancel,
      F_pascal (k+1) s, F_pascal k s, show k+1+1=k+2 by omega]
    omega

theorem target_even {m s : ℕ} (hw : m ≤ 14) (hn : 15 ≤ 2*s) :
    target m (2*s) = F m s := by
  rw [target_of_le (by omega : m ≤ 2*s), value, ite_eq_right (by omega : ¬(m=12 ∧ 2*s=12)),
    ite_eq_right (by omega : ¬(m=14 ∧ 2*s=14)), ite_eq_left (by omega : 2*s%2=0),
    show 2*s/2=s by omega]

theorem target_odd {m s : ℕ} (hw : m ≤ 14) (hn : 15 ≤ 2*s+1) :
    target m (2*s+1) = J m s := by
  rw [target_of_le (by omega : m ≤ 2*s+1), value,
    ite_eq_right (by omega : ¬(m=12 ∧ 2*s+1=12)),
    ite_eq_right (by omega : ¬(m=14 ∧ 2*s+1=14)), ite_eq_right (by omega : ¬(2*s+1)%2=0),
    show (2*s+1)/2=s by omega]

theorem tail_even (m s : ℕ) (hm : 1 ≤ m) (hw : m ≤ 14) (hs : 8 ≤ s) :
    Case m (2*(s+1)) := by
  apply Case.of_branches hm (by omega)
  · rw [left, ite_eq_left (by omega : 2 ≤ 2*(s+1)), show 2*(s+1)-2=2*s by omega,
      target_even (m := m-1) (by omega) (by omega), target_even hw (by omega),
      target_even hw (by omega)]
    exact (F_first m (s+1) hm (by omega)).le
  · rw [right, show 2*(s+1)-1=2*s+1 by omega, target_odd hw (by omega),
      target_even (m := m-2) (by omega) (by omega), target_even hw (by omega)]
    exact (even_second m s hm hw hs).le

theorem tail_odd (m s : ℕ) (hm : 1 ≤ m) (hw : m ≤ 14) (hs : 8 ≤ s) :
    Case m (2*s+1) := by
  apply Case.of_branches hm (by omega)
  · rw [left, ite_eq_left (by omega : 2 ≤ 2*s+1), show 2*s+1-2=2*(s-1)+1 by omega,
      target_odd (m := m-1) (by omega) (by omega), target_odd hw (by omega),
      target_odd hw (by omega)]
    exact (J_first m s hm (by omega)).le
  · rw [right, Nat.add_sub_cancel, target_even hw (by omega),
      target_odd (m := m-2) (by omega) (by omega), target_odd hw (by omega)]
    exact (J_second m s).le

theorem tail_case {m n : ℕ} (hw : m ≤ 14) (hn : 17 ≤ n) : Case m n := by
  by_cases hm : m=0
  · subst m; exact zero_case n
  rcases show n=2*(n/2-1+1) ∨ n=2*(n/2)+1 by omega with h|h
  · rw [h]
    exact tail_even m _ (by omega) hw (by omega)
  · rw [h]
    exact tail_odd m _ (by omega) hw (by omega)

/-- A completed width prefix immediately gives upper bounds at all lengths. -/
theorem Through.upper {a m n : ℕ} (h : Through a) (ha : a ≤ 14)
    (hm : min m n ≤ a) : Upper m n := by
  refine from_cases a (max m n) ?_ m n hm le_rfl
  intro i j hi _ hij
  rcases le_or_gt j 16 with hj|hj
  · exact small_case (hi.trans ha) hj hij (h i j hi)
  · exact tail_case (hi.trans ha) hj

theorem Critical.upper (h : Critical) {m n : ℕ} (hm : min m n ≤ 14) : Upper m n :=
  (h.through 14).upper le_rfl hm

end Grid.Narrow

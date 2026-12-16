import v3_resume.Grid.OddFive

/-! An improved convolution bound subtracts the whole column three places
to the left. The exceptional second-branch gap at width four and height
two is paid by the already proved inequality at width four and height one. -/
set_option warningAsError true

namespace Grid

private theorem C_five (k r : ℕ) (h : 4*k ≤ r) :
    19 * C (k+2) r ≤ 5 * F k r := by
  match k with
  | 0 => simp [C_two]
  | k+1 =>
    have hc₁ : 19 * C (k+1) r ≤ F k r := C_ratio (k+1) r 4 (by decide) (by omega)
    have hc₂ : 19 * C (k+2) r ≤ F (k+1) r := C_ratio (k+2) r 4 (by decide) (by omega)
    have hf : 5 * F k r ≤ F (k+1) r := F_scale (k+1) r 4 (by omega) h
    rw [C_step k]
    omega

theorem U_large4 (m r : ℕ) (hm : 2 ≤ m) (h : 4*(m-2) ≤ r) :
    7 * U m r < 2 * F (m-2) r := by
  match m with
  | 0 | 1 => omega
  | 2 => simp [U_two]
  | k+3 =>
    rw [show k+3-2=k+1 by omega] at h ⊢
    have hf : 5 * F k r ≤ F (k+1) r := F_scale (k+1) r 4 (by omega) h
    have hp := F_pos k r
    have hc₁ : 19 * C (k+1) r ≤ F k r := C_ratio (k+1) r 4 (by decide) (by omega)
    have hc₂ := C_five k r (by omega)
    have hu := U_le_two_C (k+1) r
    rw [U_step (k+1), C_step k]
    omega

private theorem shift_gap (m s : ℕ) :
    S (m+4) s + R (m+2) (s+1) + R (m+1) (s+1) ≤
      R (m+4) (s+1) + S (m+1) s + (if m=0 then 0 else R (m-1) (s+1)) +
        (if m=0 ∧ s=0 then 1 else 0) := by
  have h : R (m+4) (s+1) = S (m+4) s + R (m+2) (s+1) +
      (if s=0 then 0 else F (m+3) (s-1)) := R_gap (m+2) s
  rw [h]
  cases m with
  | zero =>
    rw [R_one, S_one]
    have hp := F_pos (0+3) (s-1)
    split_ifs <;> omega
  | succ m =>
    rw [R_gap m s, ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one,
      ite_eq_right (by omega : ¬(m+1=0 ∧ s=0))]
    have hf : F (m+1) (s-1) ≤ F (m+1+3) (s-1) := by
      rw [F_symm, F_symm (m+1+3)]
      exact F_mono_s _ (by omega)
    rw [show m.succ + 1=m+2 by omega]
    split_ifs <;> omega

private theorem shift_base_even (m : ℕ) : 1 + R (m+1) 0 ≤ R (m+4) 0 := by
  rw [R_base m, R_base (m+3), Nat.fib_add_two (n := m+2)]
  exact Nat.add_le_add (show 1 ≤ Nat.fib (m+2) by
    simpa using Nat.fib_mono (show 1 ≤ m+2 by omega)) (Nat.fib_mono (by omega))

private theorem shift_base_odd (m : ℕ) : S (m+3) 0 + S (m+1) 0 ≤ S (m+4) 0 := by
  rw [S_base, S_base, S_base, Nat.fib_add_two (n := m+3), Nat.add_comm]
  exact Nat.add_le_add (Nat.fib_mono (by omega)) le_rfl

namespace Board

private theorem shift_first (m s : ℕ) (b : Board) (hb : b.Free (m+4) (2*s+1))
    (h : b.ways (m+4) (2*s+1) + S (m+1) s ≤ S (m+4) s) :
    b.ways (m+4) (2*s+1) + S (m+1) s + (if m=0 ∧ s=0 then 1 else 0) ≤ S (m+4) s := by
  split
  · rename_i he
    rcases he with ⟨rfl, rfl⟩
    exact hb.four_odd
  · exact h

theorem shift_three (m s : ℕ) :
    (∀ b : Board, b.Free (m+3) (2*s) → b.ways (m+3) (2*s) + R m s ≤ R (m+3) s) ∧
    (∀ b : Board, b.Free (m+3) (2*s+1) → b.ways (m+3) (2*s+1) + S m s ≤ S (m+3) s) := by
  cases m with
  | zero => simpa only [R_zero, S_zero] using three s
  | succ m =>
    have heven : ∀ b : Board, b.Free (m+4) (2*s) →
        b.ways (m+4) (2*s) + R (m+1) s ≤ R (m+4) s := by
      intro b hb
      cases s with
      | zero => exact (Nat.add_le_add_right (b.flat _) _).trans (shift_base_even m)
      | succ s =>
        by_cases ha : b.marked
        · have he : (b.off 2 0).ways (m+2) (2*(s+1)) +
              (if m=0 then 0 else R (m-1) (s+1)) ≤ R (m+2) (s+1) := by
            cases m with
            | zero =>
              rw [ite_eq_left rfl, Nat.add_zero]
              exact (rough _ _).1 _ (hb.off _ _ _ _ (by omega) (by omega))
            | succ n =>
              rw [ite_eq_right (Nat.succ_ne_zero n), Nat.succ_sub_one]
              exact (shift_three n (s+1)).1 _ (hb.off _ _ _ _ (by omega) (by omega))
          have hsub : (b.off 0 1).Free (m+4) (2*s+1) := hb.off _ _ _ _ (by omega) (by omega)
          have hn := shift_first m s _ hsub ((shift_three (m+1) s).2 _ hsub)
          have h := b.second_bound (m+3) (2*s+1) ha
          rw [ite_eq_left (by omega : 1 ≤ m+3), show m+3-1=m+2 by omega,
            show m+3+1=m+4 by omega, show 2*s+1+1=2*(s+1) by omega] at h
          have hr := shift_gap m s
          omega
        · have h := b.plain_bound (m+3) s hb ha
          have he := (shift_three m (s+1)).1 (b.off 1 0) (hb.off _ _ _ _ (by omega) (by omega))
          have hn := (shift_three (m+1) s).1 (b.off 0 2) (hb.off _ _ _ _ (by omega) (by omega))
          rw [R_pascal m s, R_pascal (m+3) s]
          rw [show m+3+1=m+4 by omega] at h ⊢
          rw [show m+1+3=m+4 by omega] at hn
          omega
    refine ⟨heven, ?_⟩
    intro b hb
    change b.Free (m+4) (2*s+1) at hb
    change b.ways (m+4) (2*s+1) + S (m+1) s ≤ S (m+4) s
    by_cases ha : b.marked
    · have h := b.second_bound (m+3) (2*s) ha
      rw [ite_eq_left (by omega : 1 ≤ m+3), show m+3-1=m+2 by omega,
        show m+3+1=m+4 by omega] at h
      have hn := heven (b.off 0 1) (hb.off _ _ _ _ (by omega) (by omega))
      have he : (b.off 2 0).ways (m+2) (2*s+1) +
          (if 2 ≤ m+1 then S (m+1-2) s else 0) ≤ S (m+2) s := by
        cases m with
        | zero =>
          rw [ite_eq_right (by decide : ¬2 ≤ 0+1), Nat.add_zero]
          exact (rough _ _).2 _ (hb.off _ _ _ _ (by omega) (by omega))
        | succ n =>
          rw [ite_eq_left (by omega : 2 ≤ n.succ+1), show n.succ+1-2=n by omega]
          exact (shift_three n s).2 _ (hb.off _ _ _ _ (by omega) (by omega))
      have h₁ := S_second (m+1) s
      have h₂ : S (m+4) s = R (m+4) s + S (m+2) s := S_step (m+2) s
      omega
    · have h := b.first_bound (m+3) (2*s) (b.first_NN hb ha)
      rw [show m+3+1=m+4 by omega] at h
      have he := (shift_three m s).2 (b.off 1 0) (hb.off _ _ _ _ (by omega) (by omega))
      cases s with
      | zero =>
        rw [ite_eq_right (by decide : ¬1 ≤ 2*0), Nat.add_zero] at h
        have h₀ := shift_base_odd m
        omega
      | succ s =>
        have hn := (shift_three (m+1) s).2 (b.off 0 2) (hb.off _ _ _ _ (by omega) (by omega))
        rw [ite_eq_left (by omega : 1 ≤ 2*(s+1)), show 2*(s+1)-1=2*s+1 by omega] at h
        rw [show m+1+3=m+4 by omega] at hn
        rw [S_pascal m s, S_pascal (m+3) s, show m+3+1=m+4 by omega]
        omega
termination_by m+s
decreasing_by all_goals omega

theorem Free.shift_odd {b : Board} {m r : ℕ} (hb : b.Free m (2*r+1)) (hm : 3 ≤ m) :
    b.ways m (2*r+1) + S (m-3) r ≤ S m r := by
  have h := (shift_three (m-3) r).2
  rw [Nat.sub_add_cancel hm] at h
  exact h b hb

theorem Free.shift_even {b : Board} {m r : ℕ} (hb : b.Free m (2*r)) (hm : 3 ≤ m) :
    b.ways m (2*r) + R (m-3) r ≤ R m r := by
  have h := (shift_three (m-3) r).1
  rw [Nat.sub_add_cancel hm] at h
  exact h b hb

theorem odd_Q_small4 {b : Board} {m r : ℕ} (hb : b.Free m (2*r+1)) (hm : 4 ≤ m)
    (hr : r < 2*(m-1)) :
    2 * F (m-2) r ≤ 4 * (S m r - b.ways m (2*r+1)) + 3 * U m r := by
  have h := hb.shift_odd (by omega)
  have hf := (F_le_J (m-3) r).trans (J_le_S _ _)
  have ht := F_ratio_rev (m-2) r 2 7 (by omega) (by omega)
  rw [show m-2-1=m-3 by omega] at ht
  have hc := C_step (m-3) r
  have hu := U_step (m-2) r
  rw [Nat.sub_add_cancel (by omega : 3 ≤ m)] at hc
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at hu
  omega

end Board
end Grid

import v3_resume.Grid.Opposite
import v3_resume.Grid.ConvCore

/-! Convolution majorants on all square-free boards, regardless of aspect ratio.
The two branches are used only at the initial cell of a subrectangle. -/
namespace Grid.Board

theorem rough (m s : ℕ) :
    (∀ b : Board, b.Free m (2*s) → b.ways m (2*s) ≤ R m s) ∧
    (∀ b : Board, b.Free m (2*s+1) → b.ways m (2*s+1) ≤ S m s) := by
  have heven : ∀ b : Board, b.Free m (2*s) → b.ways m (2*s) ≤ R m s := by
    intro b hb
    cases m with
    | zero => rw [R_zero]; exact b.thin _
    | succ m =>
      cases s with
      | zero => exact (b.flat _).trans (R_boundary _)
      | succ s =>
        by_cases ha : b.marked
        · rw [show 2*(s+1)=2*s+1+1 by omega] at hb ⊢
          refine (b.second_bound m (2*s+1) ha).trans ?_
          refine le_trans ?_ (R_second (m+1) (s+1) (by omega) (by omega))
          apply Nat.add_le_add
          · exact (rough (m+1) s).2 _ (hb.off _ _ _ _ (by omega) (by omega))
          · split
            next h =>
              rw [ite_eq_left (show 2 ≤ m+1 by omega)]
              exact (rough (m-1) (s+1)).1 _ (hb.off _ _ _ _ (by omega) (by omega))
            next => exact Nat.zero_le _
        · rw [R_pascal]
          refine (b.plain_bound m s hb ha).trans (Nat.add_le_add ?_ ?_)
          · exact (rough m (s+1)).1 _ (hb.off _ _ _ _ (by omega) (by omega))
          · exact (rough (m+1) s).1 _ (hb.off _ _ _ _ (by omega) (by omega))
  refine ⟨heven, ?_⟩
  intro b hb
  cases m with
  | zero => rw [S_zero]; exact b.thin _
  | succ m =>
    by_cases ha : b.marked
    · refine (b.second_bound m (2*s) ha).trans ?_
      rw [← S_second]
      apply Nat.add_le_add
      · exact heven _ (hb.off _ _ _ _ (by omega) (by omega))
      · split
        next h =>
          rw [ite_eq_left (show 2 ≤ m+1 by omega)]
          exact (rough (m-1) s).2 _ (hb.off _ _ _ _ (by omega) (by omega))
        next => exact Nat.zero_le _
    · refine (b.first_bound m (2*s) (b.first_NN hb ha)).trans ?_
      have h1 := (rough m s).2 (b.off 1 0) (hb.off _ _ _ _ (by omega) (by omega))
      cases s with
      | zero =>
        simp only [Nat.mul_zero]
        refine h1.trans ?_
        rw [S_base, S_base]
        exact Nat.fib_mono (by omega)
      | succ s =>
        rw [ite_eq_left (show 1 ≤ 2*(s+1) by omega), S_pascal, show 2*(s+1)-1=2*s+1 by omega]
        exact Nat.add_le_add h1 ((rough (m+1) s).2 _ (hb.off _ _ _ _ (by omega) (by omega)))
termination_by m+s
decreasing_by all_goals omega

theorem Free.rough_even {b : Board} {m s : ℕ} (hb : b.Free m (2*s)) :
    b.ways m (2*s) ≤ R m s := (rough m s).1 b hb

theorem Free.rough_odd {b : Board} {m s : ℕ} (hb : b.Free m (2*s+1)) :
    b.ways m (2*s+1) ≤ S m s := (rough m s).2 b hb

theorem marked_even {b : Board} {m s : ℕ} (hb : b.Free (m+1) (2*(s+1))) (hm : b.marked) :
    b.ways (m+1) (2*(s+1)) ≤
    S (m+1) s + (if 2 ≤ m+1 then R (m+1-2) (s+1) else 0) := by
  rw [show 2*(s+1)=2*s+1+1 by omega] at hb ⊢
  refine (b.second_bound m (2*s+1) hm).trans (Nat.add_le_add ?_ ?_)
  · exact (rough _ _).2 _ (hb.off _ _ _ _ (by omega) (by omega))
  · split
    next h =>
      rw [ite_eq_left (show 2 ≤ m+1 by omega)]
      exact (rough (m-1) (s+1)).1 _ (hb.off _ _ _ _ (by omega) (by omega))
    next => exact Nat.zero_le _
end Grid.Board

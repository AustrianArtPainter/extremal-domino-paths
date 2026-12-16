import v3_resume.Grid.OddNumbers
import v3_resume.Grid.Rough

/-! Sharper odd-height estimates. At width three the loss of one at height
zero or one propagates along either branch, without a case search. -/
set_option warningAsError true

namespace Grid
namespace Board

theorem three (s : ℕ) :
    (∀ b : Board, b.Free 3 (2*s) → b.ways 3 (2*s) + 1 ≤ R 3 s) ∧
    (∀ b : Board, b.Free 3 (2*s+1) → b.ways 3 (2*s+1) + 1 ≤ S 3 s) := by
  have heven : ∀ b : Board, b.Free 3 (2*s) → b.ways 3 (2*s) + 1 ≤ R 3 s := by
    intro b hb
    cases s with
    | zero =>
      have h := b.flat 3
      change b.ways 3 0 + 1 ≤ 2
      omega
    | succ s =>
      by_cases ha : b.marked
      · rw [show 2*(s+1)=2*s+1+1 by omega] at hb ⊢
        have h := b.second_bound 2 (2*s+1) ha
        have hn := (three s).2 (b.off 0 1) (hb.off _ _ _ _ (by omega) (by omega))
        have he := (rough 1 (s+1)).1 (b.off 2 0) (hb.off _ _ _ _ (by omega) (by omega))
        have hr := R_second 3 (s+1) (by decide) (by omega)
        rw [show 2*(s+1)=2*s+1+1 by omega] at he
        simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceLeDiff, Nat.add_sub_cancel,
          ite_true] at h hr
        omega
      · have h := b.plain_bound 2 s hb ha
        have he := (rough 2 (s+1)).1 (b.off 1 0) (hb.off _ _ _ _ (by omega) (by omega))
        have hn := (three s).1 (b.off 0 2) (hb.off _ _ _ _ (by omega) (by omega))
        rw [R_pascal 2 s, show 2+1=3 by decide]
        change b.ways 3 _ ≤ (b.off 1 0).ways 2 _ + (b.off 0 2).ways 3 _ at h
        omega
  refine ⟨heven, ?_⟩
  intro b hb
  by_cases ha : b.marked
  · have h := b.second_bound 2 (2*s) ha
    have hn := heven (b.off 0 1) (hb.off _ _ _ _ (by omega) (by omega))
    have he := (rough 1 s).2 (b.off 2 0) (hb.off _ _ _ _ (by omega) (by omega))
    change b.ways 3 _ ≤ (b.off 0 1).ways 3 _ + (b.off 2 0).ways 1 _ at h
    rw [S_step 1, show 1+2=3 by decide]
    omega
  · have h := b.first_bound 2 (2*s) (b.first_NN hb ha)
    have he := (rough 2 s).2 (b.off 1 0) (hb.off _ _ _ _ (by omega) (by omega))
    cases s with
    | zero =>
      change b.ways 3 1 ≤ (b.off 1 0).ways 2 1 + 0 at h
      change (b.off 1 0).ways 2 1 ≤ 2 at he
      change b.ways 3 1 + 1 ≤ 3
      omega
    | succ s =>
      have hn := (three s).2 (b.off 0 2) (hb.off _ _ _ _ (by omega) (by omega))
      rw [ite_eq_left (by omega : 1 ≤ 2*(s+1)), show 2*(s+1)-1=2*s+1 by omega] at h
      change b.ways 3 _ ≤ (b.off 1 0).ways 2 _ + (b.off 0 2).ways 3 _ at h
      rw [S_pascal 2 s, show 2+1=3 by decide]
      omega
termination_by s

theorem Free.three_odd {b : Board} {s : ℕ} (hb : b.Free 3 (2*s+1)) :
    b.ways 3 (2*s+1) + 1 ≤ S 3 s := (three s).2 b hb

theorem Free.three_even {b : Board} {s : ℕ} (hb : b.Free 3 (2*s)) :
    b.ways 3 (2*s) + 1 ≤ R 3 s := (three s).1 b hb

end Board

theorem U_small3 (m r : ℕ) (hm : 4 ≤ m) (h : r < 2*(m-1)) :
    F (m-2) r ≤ 3 * U m r := by
  have hf := F_ratio_rev (m-2) r 2 7 (by omega) (by omega)
  have hf' := F_ratio_rev (m-3) r 1 6 (by omega) (by omega)
  rw [show m-2-1=m-3 by omega] at hf
  rw [show m-3-1=m-4 by omega] at hf'
  have hc := C_step (m-3) r
  have hc' := C_step (m-4) r
  have hu := U_step (m-2) r
  rw [Nat.sub_add_cancel (by omega : 3 ≤ m), show m-3+2=m-1 by omega] at hc
  rw [show m-4+3=m-1 by omega] at hc'
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at hu
  omega

private theorem C_seven (k r : ℕ) (h : 6*k ≤ r) :
    41 * C (k+2) r ≤ 7 * F k r := by
  match k with
  | 0 => simp [C_two]
  | k+1 =>
    have hc₁ : 41 * C (k+1) r ≤ F k r := C_ratio (k+1) r 6 (by decide) (by omega)
    have hc₂ : 41 * C (k+2) r ≤ F (k+1) r := C_ratio (k+2) r 6 (by decide) (by omega)
    have hf : 7 * F k r ≤ F (k+1) r := F_scale (k+1) r 6 (by omega) h
    rw [C_step k]
    omega

theorem U_large6 (m r : ℕ) (hm : 2 ≤ m) (h : 6*(m-2) ≤ r) :
    11 * U m r < 2 * F (m-2) r := by
  match m with
  | 0 | 1 => omega
  | 2 => simp [U_two]
  | k+3 =>
    rw [show k+3-2=k+1 by omega] at h ⊢
    have hf : 7 * F k r ≤ F (k+1) r := F_scale (k+1) r 6 (by omega) h
    have hp := F_pos k r
    have hc₁ : 41 * C (k+1) r ≤ F k r := C_ratio (k+1) r 6 (by decide) (by omega)
    have hc₂ := C_seven k r (by omega)
    have hu := U_le_two_C (k+1) r
    rw [U_step (k+1), C_step k]
    omega

theorem S_spacing2 (n r v : ℕ) (hn : 2 ≤ n) (hr : 2*n ≤ r) (hv : r-1 ≤ v) :
    4 * S (n-1) v + F (n-1) r ≤ 2 * S n v := by
  by_cases hn' : n = 2
  · subst n
    have h := F_ratio 2 v 5 2 (by omega) (by omega)
    rw [show 2-1=1 by decide, F_one] at h
    rw [show 2-1=1 by decide, S_one, F_one, S_step 0, R_eq_F_add_C, S_zero,
      show 0+2=2 by decide, C_two]
    omega
  · have hc := C_dbl n v (by omega)
    have h' := F_mono_s (n-1) hv
    rw [S_eq_F_add_C, S_eq_F_add_C, Nat.sub_add_cancel (show 1 ≤ n by omega)]
    by_cases hn'' : n = 3
    · have h := F_ratio n v 8 3 (by omega) (by omega)
      have hf := F_ratio_height (n-1) r 3 4 (by omega) (by omega)
      omega
    · have h := F_ratio n v 11 4 (by omega) (by omega)
      have hf := F_height_32 (n-1) r (by omega)
      omega

theorem U_large5 (m r : ℕ) (hm : 2 ≤ m) (h : 6*(m-2) ≤ r) :
    5 * U m r < F (m-2) r := by
  have := U_large6 m r hm h
  omega

end Grid

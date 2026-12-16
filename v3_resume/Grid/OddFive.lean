import v3_resume.Grid.OddSharper

/-! Odd-height estimates with half-height at least five times the residual
width. The sharp comparison here uses an integer geometric-series bound
for alternate columns, encoded by a two-step induction. -/
set_option warningAsError true

namespace Grid

theorem F_pair (n r : ℕ) (hn : 2 ≤ n) (hr : 2*n ≤ r) :
    3 * F (n-2) r + 3 * F (n-2) (r-1) ≤ 6 * F (n-2) (r-1) + 8 * U n r := by
  by_cases hn' : n=2
  · subst n; simp [U_two]
  have hf := F_first (n-2) r (by omega) (by omega)
  have hc := C_step (n-3) r
  have hu := U_step (n-2) r
  rw [show n-2-1=n-3 by omega] at hf
  rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at hc
  rw [Nat.sub_add_cancel hn] at hu
  omega

private theorem C_six (k r : ℕ) (h : 5*k ≤ r) :
    29 * C (k+2) r ≤ 6 * F k r := by
  match k with
  | 0 => simp [C_two]
  | k+1 =>
    have hc₁ : 29 * C (k+1) r ≤ F k r := C_ratio (k+1) r 5 (by decide) (by omega)
    have hc₂ : 29 * C (k+2) r ≤ F (k+1) r := C_ratio (k+2) r 5 (by decide) (by omega)
    have hf : 6 * F k r ≤ F (k+1) r := F_scale (k+1) r 5 (by omega) h
    rw [C_step k]
    omega

/-- The width ratio is at most 1/6, so the even correction is bounded by
36/29 times the term three columns to the left. -/
theorem C_bound5 (k r : ℕ) (h : 5*k ≤ r) : 29 * C (k+3) r ≤ 36 * F k r := by
  have hc₁ : 29 * C (k+1) r ≤ F k r := C_ratio (k+1) r 5 (by decide) (by omega)
  have hc₂ := C_six k r h
  rw [C_step k]
  omega

/-- Taking every other column introduces a further factor 36/35. -/
theorem U_bound5 (k r : ℕ) (h : 5*k ≤ r) : 1015 * U (k+3) r ≤ 1296 * F k r := by
  have ht : 1015 * U (k+1) r ≤ 36 * F k r := by
    match k with
    | 0 => simp [U_one]
    | 1 => simp [U_two]
    | k+2 =>
      have hi := U_bound5 k r (by omega)
      have hf₁ : 6 * F k r ≤ F (k+1) r := F_scale (k+1) r 5 (by omega) (by omega)
      have hf₂ : 6 * F (k+1) r ≤ F (k+2) r := F_scale (k+2) r 5 (by omega) h
      rw [show k+2+1=k+3 by omega]
      omega
  have hc := C_bound5 k r h
  rw [U_step (k+1), show k+1+2=k+3 by omega]
  omega

theorem U_large5new (m r : ℕ) (hm : 2 ≤ m) (h : 5*(m-2) ≤ r) :
    14 * U m r < 3 * F (m-2) r := by
  match m with
  | 0 | 1 => omega
  | 2 => simp [U_two]
  | k+3 =>
    rw [show k+3-2=k+1 by omega] at h ⊢
    have hf : 6 * F k r ≤ F (k+1) r := F_scale (k+1) r 5 (by omega) h
    have hp := F_pos k r
    have hu := U_bound5 k r (by omega)
    omega

theorem U_small8 (m r : ℕ) (hm : 5 ≤ m) (h : r < 2*(m-1)) :
    3 * F (m-2) r ≤ 8 * U m r := by
  have hf := F_ratio_rev (m-2) r 3 10 (by omega) (by omega)
  have hf' := F_ratio_rev (m-3) r 2 9 (by omega) (by omega)
  have hf'' := F_ratio_rev (m-4) r 1 8 (by omega) (by omega)
  rw [show m-2-1=m-3 by omega] at hf
  rw [show m-3-1=m-4 by omega] at hf'
  rw [show m-4-1=m-5 by omega] at hf''
  have hc := C_step (m-3) r
  have hc' := C_step (m-4) r
  have hc'' := C_step (m-5) r
  have hu := U_step (m-2) r
  rw [Nat.sub_add_cancel (by omega : 3 ≤ m), show m-3+2=m-1 by omega,
    show m-3+1=m-2 by omega] at hc
  rw [show m-4+3=m-1 by omega, show m-4+2=m-2 by omega] at hc'
  rw [show m-5+3=m-2 by omega] at hc''
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at hu
  omega

namespace Board

/-- A fixed loss at both initial heights propagates, since each branch has
one child of the same width. At height one the first branch has no such child,
so its starting inequality is included separately. -/
theorem fixed_loss (m d s : ℕ) (h₀ : 1+d ≤ R (m+2) 0) (h₁ : S (m+1) 0+d ≤ S (m+2) 0) :
    (∀ b : Board, b.Free (m+2) (2*s) → b.ways (m+2) (2*s) + d ≤ R (m+2) s) ∧
    (∀ b : Board, b.Free (m+2) (2*s+1) → b.ways (m+2) (2*s+1) + d ≤ S (m+2) s) := by
  have heven : ∀ b : Board, b.Free (m+2) (2*s) → b.ways (m+2) (2*s) + d ≤ R (m+2) s := by
    intro b hb
    cases s with
    | zero => exact (Nat.add_le_add_right (b.flat _) _).trans h₀
    | succ s =>
      by_cases ha : b.marked
      · rw [show 2*(s+1)=2*s+1+1 by omega] at hb ⊢
        have h := b.second_bound (m+1) (2*s+1) ha
        have hn := (fixed_loss m d s h₀ h₁).2 (b.off 0 1) (hb.off _ _ _ _ (by omega) (by omega))
        have he := (rough m (s+1)).1 (b.off 2 0) (hb.off _ _ _ _ (by omega) (by omega))
        have hr := R_second (m+2) (s+1) (by omega) (by omega)
        rw [show 2*(s+1)=2*s+1+1 by omega] at he
        rw [ite_eq_left (by omega : 1 ≤ m+1), Nat.add_sub_cancel,
          show m+1+1=m+2 by omega] at h
        rw [ite_eq_left (by omega : 2 ≤ m+2), Nat.add_sub_cancel, Nat.add_sub_cancel] at hr
        omega
      · have h := b.plain_bound (m+1) s hb ha
        have he := (rough (m+1) (s+1)).1 (b.off 1 0) (hb.off _ _ _ _ (by omega) (by omega))
        have hn := (fixed_loss m d s h₀ h₁).1 (b.off 0 2) (hb.off _ _ _ _ (by omega) (by omega))
        rw [R_pascal (m+1) s]
        rw [show m+1+1=m+2 by omega] at h ⊢
        omega
  refine ⟨heven, ?_⟩
  intro b hb
  by_cases ha : b.marked
  · have h := b.second_bound (m+1) (2*s) ha
    have hn := heven (b.off 0 1) (hb.off _ _ _ _ (by omega) (by omega))
    have he := (rough m s).2 (b.off 2 0) (hb.off _ _ _ _ (by omega) (by omega))
    rw [ite_eq_left (by omega : 1 ≤ m+1), Nat.add_sub_cancel,
      show m+1+1=m+2 by omega] at h
    rw [S_step]
    omega
  · have h := b.first_bound (m+1) (2*s) (b.first_NN hb ha)
    have he := (rough (m+1) s).2 (b.off 1 0) (hb.off _ _ _ _ (by omega) (by omega))
    rw [show m+1+1=m+2 by omega] at h
    cases s with
    | zero =>
      rw [ite_eq_right (by decide : ¬1 ≤ 2*0), Nat.add_zero] at h
      exact (Nat.add_le_add_right (h.trans he) d).trans h₁
    | succ s =>
      have hn := (fixed_loss m d s h₀ h₁).2 (b.off 0 2) (hb.off _ _ _ _ (by omega) (by omega))
      rw [ite_eq_left (by omega : 1 ≤ 2*(s+1)), show 2*(s+1)-1=2*s+1 by omega] at h
      rw [S_pascal (m+1) s, show m+1+1=m+2 by omega]
      omega
termination_by s

theorem Free.four_odd {b : Board} {r : ℕ} (hb : b.Free 4 (2*r+1)) :
    b.ways 4 (2*r+1) + 2 ≤ S 4 r :=
  (fixed_loss 2 2 r (by decide) (by decide)).2 b hb

theorem odd_Q_small {b : Board} {m r : ℕ} (hb : b.Free m (2*r+1)) (hm : 3 ≤ m)
    (hr : r < 2*(m-1)) :
    3 * F (m-2) r ≤ 6 * (S m r - b.ways m (2*r+1)) + 8 * U m r := by
  have hc₃ : C 3 r = 1 := by rw [C_step 0, F_zero, C_two, C_one]
  rcases show m=3 ∨ m=4 ∨ 5 ≤ m by omega with h|h|h
  · subst m
    have hu : U 3 r = 1 := by rw [U_step 1, hc₃, U_one]
    have hx := hb.three_odd
    rw [show 3-2=1 by decide, F_one, hu]
    omega
  · subst m
    have hu : U 4 r = r+2 := by
      rw [U_step 2, C_step 1, F_one, hc₃, C_two, U_two]
    have hx := hb.four_odd
    have hf := F_ratio_rev 2 r 2 7 (by decide) (by omega)
    rw [show 2-1=1 by decide, F_one] at hf
    rw [show 4-2=2 by decide, hu]
    omega
  · exact (U_small8 m r h hr).trans (Nat.le_add_left _ _)

end Board
end Grid

import v3_resume.Grid.Rough
import v3_resume.Grid.OddNumbers

/-! Width two for the two-ended odd-height comparison. Only the first
unavailable north edge of the interior column matters in this base case. -/
set_option warningAsError true

namespace Grid.Board

variable {b d : Board} {m n s : ℕ}

theorem no_first_e (h : b.e 0 0 = 0) :
    b.ways (m+1) (n+1) ≤ (b.off 0 1).ways (m+1) n := by
  rw [first, h, Nat.zero_mul, Nat.zero_add]
  exact bit_mul _ (b.u_le ..)

theorem no_first_u (h : b.u 0 0 = 0) :
    b.ways (m+1) (n+1) ≤ (b.off 1 0).ways m (n+1) := by
  rw [first, h, Nat.zero_mul, Nat.add_zero]
  exact bit_mul _ (b.e_le ..)

theorem first_odd (hb : b.Free (m+1) (2*s+1)) (h : ¬b.marked) (hs : 1 ≤ s) :
    b.ways (m+1) (2*s+1) ≤
      (b.off 1 0).ways m (2*s+1) + (b.off 0 2).ways (m+1) (2*(s-1)+1) := by
  have h₁ := b.first_bound m (2*s) (b.first_NN hb h)
  rw [ite_eq_left (by omega : 1 ≤ 2*s), show 2*s-1=2*(s-1)+1 by omega] at h₁
  exact h₁

/-- After a missing first-column vertical edge, each width-one prefix
has only its final vertical extension available. -/
private theorem one_block {y : ℕ} (hb : b.Free 1 n) (hy : y ≤ n) (h : b.u 0 y = 0) :
    b.ways 1 n ≤ y/2+1 := by
  have trail : ∀ t : ℕ, y ≤ t → b.ways 0 (t+1) = 0 ∧ b.ways 1 t ≤ b.ways 1 y := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨by rw [ways, h, Nat.mul_zero], le_rfl⟩
    | succ t _ ih =>
      constructor
      · rw [ways, ih.1, Nat.zero_mul]
      · rw [ways, ih.1, Nat.zero_mul, Nat.zero_add]
        exact (mul_bit _ (b.u_le ..)).trans ih.2
  refine (trail n hy).2.trans ?_
  rcases show y = 2*(y/2) ∨ y = 2*(y/2)+1 by omega with he | ho
  · have hx := (hb.shrink (a := 1) (c := 2*(y/2)) le_rfl (by omega)).rough_even
    rw [R_one, ← he] at hx
    exact hx
  · have hx := (hb.shrink (a := 1) (c := 2*(y/2)+1) le_rfl (by omega)).rough_odd
    rw [S_one, ← ho] at hx
    exact hx

private theorem two_intact {b : Board} {s : ℕ} (hb : b.Free 2 (2*s+1))
    (hi : ∀ y < 2*s+1, b.u 1 y ≠ 0) : b.ways 2 (2*s+1) ≤ F 2 s := by
  by_cases he : b.e 0 0 = 0
  · refine (no_first_e he).trans ?_
    have hx := (hb.off 0 1 2 (2*s) (by omega) (by omega)).rough_even
    rwa [R_eq_F_add_C, C_two, Nat.add_zero] at hx
  have ha : ¬b.marked := Nat.mul_ne_zero he (hi 0 (by omega))
  have h₁ := (hb.off 1 0 1 (2*s+1) (by omega) (by omega)).rough_odd
  rw [S_one] at h₁
  cases s with
  | zero =>
    have ht := b.first_bound 1 0 (b.first_NN hb ha)
    rw [ite_eq_right (by decide : ¬1 ≤ 0), Nat.add_zero] at ht
    rw [F_base]
    exact ht.trans h₁
  | succ s =>
    refine (first_odd hb ha (by omega)).trans ?_
    rw [Nat.add_sub_cancel, F_pascal 1, F_one]
    apply Nat.add_le_add h₁
    refine two_intact (hb.off 0 2 2 (2*s+1) (by omega) (by omega)) ?_
    intro y hy
    exact hi (2+y) (by omega)
termination_by s

/-- At width two, the opposite corner forces at least one path of
deficit relative to J whenever the starting EN turn is also present. -/
theorem odd_Q_two (hb : b.Free 2 (2*s+1)) (ho : b.Opposite d 2 (2*s+1))
    (h : ¬b.marked) (h' : ¬d.marked) : b.ways 2 (2*s+1) ≤ F 2 s := by
  by_cases hi : ∀ y < 2*s+1, b.u 1 y ≠ 0
  · exact two_intact hb hi
  push Not at hi
  obtain ⟨y, hy, hbad⟩ := hi
  have htop : b.u 1 (2*s) ≠ 0 := by
    rw [ho.u 1 (2*s) 1 0 (by omega) (by omega)]
    intro h₀
    exact h' (by simp [marked, h₀])
  have hlt : y < 2*s := by
    have hne : y ≠ 2*s := fun eq => htop (eq ▸ hbad)
    omega
  refine (first_odd hb h (by omega)).trans ?_
  have h₁ := one_block (hb.off 1 0 1 (2*s+1) (by omega) (by omega)) hy.le
    (by simpa using hbad)
  have h₂ := (hb.off 0 2 2 (2*(s-1)+1) (by omega) (by omega)).rough_odd
  rw [S_step 0, S_zero, R_eq_F_add_C, C_two, show 0+2=2 by decide] at h₂
  have hf := F_first 2 s (by omega) (by omega)
  rw [show 2-1=1 by decide, F_one] at hf
  change (b.off 1 0).ways 1 (2*s+1) + (b.off 0 2).ways 2 (2*(s-1)+1) ≤ F 2 s
  omega

end Grid.Board

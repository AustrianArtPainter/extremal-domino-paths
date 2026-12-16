import v3_resume.Grid.ConvCore

/-! Integer bounds for the Fibonacci convolution. When s ≥ 2m the gap in
the second even branch is strictly greater than twice the correction.
The comparison uses only products, so no rounding is needed. -/
set_option warningAsError true

namespace Grid

theorem F_pos (m s : ℕ) : 0 < F m s := Nat.choose_pos (by omega)

theorem F_symm (m s : ℕ) : F m s = F s m := by
  unfold F
  rw [Nat.add_comm s m, Nat.choose_symm_add]

theorem F_width_mul (m s : ℕ) (hm : 1 ≤ m) :
    m * F m s = (m+s) * F (m-1) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h := Nat.choose_mul_succ_eq (m+s) s
  rw [show m+s+1-s=m+1 by omega] at h
  unfold F
  rw [Nat.succ_sub_one, show m.succ+s=m+s+1 by omega,
    Nat.mul_comm m.succ, Nat.mul_comm (m+s+1)]
  exact h.symm

theorem F_height_mul (m s : ℕ) (hs : 1 ≤ s) :
    s * F m s = (m+s) * F m (s-1) := by
  rw [F_symm m s, F_symm m (s-1), Nat.add_comm m s, F_width_mul s m hs]

/-- Convert an integer ratio of widths into the same comparison of counts. -/
theorem F_ratio (m s a b : ℕ) (hm : 1 ≤ m) (h : a*m ≤ b*(m+s)) :
    a * F (m-1) s ≤ b * F m s := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m * (a * F (m-1) s) = (a*m) * F (m-1) s := by ac_rfl
    _ ≤ (b*(m+s)) * F (m-1) s := Nat.mul_le_mul_right _ h
    _ = m * (b * F m s) := by rw [Nat.mul_assoc, ← F_width_mul _ _ hm]; ac_rfl

theorem F_ratio_rev (m s a b : ℕ) (hm : 1 ≤ m) (h : a*(m+s) ≤ b*m) :
    a * F m s ≤ b * F (m-1) s := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    m * (a * F m s) = (a*(m+s)) * F (m-1) s := by
      rw [Nat.mul_left_comm, F_width_mul _ _ hm, Nat.mul_assoc]
    _ ≤ (b*m) * F (m-1) s := Nat.mul_le_mul_right _ h
    _ = m * (b * F (m-1) s) := by ac_rfl

theorem F_ratio_height (m s a b : ℕ) (hs : 1 ≤ s) (h : a*(m+s) ≤ b*s) :
    a * F m s ≤ b * F m (s-1) := by
  rw [F_symm m s, F_symm m (s-1)]
  rw [Nat.add_comm m s] at h
  exact F_ratio_rev s m a b hs h

theorem F_ratio_sides (m s a b : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) (h : a*m ≤ b*s) :
    a * F (m-1) s ≤ b * F m (s-1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+s by omega)
  rw [Nat.mul_left_comm, ← F_width_mul _ _ hm, ← Nat.mul_assoc,
    Nat.mul_left_comm (m+s), ← F_height_mul _ _ hs, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem F_scale (m s d : ℕ) (hm : 1 ≤ m) (hs : d*m ≤ s) :
    (d+1) * F (m-1) s ≤ F m s := by
  have h : (d+1)*m ≤ 1*(m+s) := by rw [Nat.add_mul, Nat.one_mul, Nat.one_mul]; omega
  simpa only [Nat.one_mul] using F_ratio m s (d+1) 1 hm h

theorem F_triple (m s : ℕ) (hm : 1 ≤ m) (hs : 2*m ≤ s) :
    3 * F (m-1) s ≤ F m s := F_scale m s 2 hm hs

/-- The odd correction relative to F is precisely the next even correction. -/
theorem S_eq_F_add_C (m s : ℕ) : S m s = F m s + C (m+1) s := by
  cases s with
  | zero =>
    have h := R_eq_F_add_C (m+1) 0
    rw [R_base, F_base] at h
    rw [S_base, F_base, h]
  | succ s =>
    have h := R_S_bridge m s
    rw [R_eq_F_add_C, F_pascal] at h
    omega

/-- Integer form of the correction estimate. Only the ratio at width m-1
is needed, so the same lemma applies to the odd correction at width m-1. -/
theorem C_ratio (m s d : ℕ) (hd : 1 ≤ d) (hs : d*(m-1) ≤ s) :
    (d*(d+1)-1) * C m s ≤ F (m-1) s := by
  match m with
  | 0 => simp
  | 1 => simp [C_one]
  | 2 => simp [C_two]
  | m+3 =>
    rw [show m+3-1=m+2 by omega] at hs ⊢
    have h₁ : d*(m+1) ≤ s := (Nat.mul_le_mul_left d (by omega : m+1 ≤ m+2)).trans hs
    have h₂ : d*m ≤ s := (Nat.mul_le_mul_left d (by omega : m ≤ m+1)).trans h₁
    have hc₂ := C_ratio (m+2) s d hd (by simpa only [show m+2-1=m+1 by omega] using h₁)
    have hc₁ := C_ratio (m+1) s d hd (by simpa only [Nat.add_sub_cancel] using h₂)
    have hf₂ := F_scale (m+2) s d (by omega) hs
    have hf₁ := F_scale (m+1) s d (by omega) h₁
    rw [show m+2-1=m+1 by omega] at hf₂ hc₂
    rw [Nat.add_sub_cancel] at hf₁ hc₁
    have hp : 1 ≤ d*(d+1) := Nat.mul_pos hd (Nat.succ_pos _)
    have he : (d*(d+1)-1) * F m s + F m s ≤ d * F (m+1) s := by
      calc
        _ = (d*(d+1)-1+1) * F m s := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ _ := by rw [Nat.sub_add_cancel hp, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hf₁
    rw [C_step, Nat.mul_add, Nat.mul_add]
    rw [Nat.add_mul, Nat.one_mul] at hf₂
    omega

/-- At most one fifth of the preceding column. -/
theorem C_fifth (m s : ℕ) (hs : 2*m ≤ s) : 5 * C m s ≤ F (m-1) s :=
  C_ratio m s 2 (by decide) (by omega)

theorem S_ratio (m s d : ℕ) (hd : 1 ≤ d) (hs : d*m ≤ s) :
    (d*(d+1)-1) * S m s ≤ d*(d+1) * F m s := by
  have h := C_ratio (m+1) s d hd (by simpa only [Nat.add_sub_cancel] using hs)
  rw [Nat.add_sub_cancel] at h
  rw [S_eq_F_add_C, Nat.mul_add]
  have hp : 1 ≤ d*(d+1) := Nat.mul_pos hd (Nat.succ_pos _)
  exact (Nat.add_le_add_left h _).trans_eq (by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp])

theorem S_six_fifths (m s : ℕ) (hs : 2*m ≤ s) : 5 * S m s ≤ 6 * F m s :=
  S_ratio m s 2 (by decide) hs

theorem R_three_halves (m s : ℕ) (hs : m ≤ s) : 2 * R m s ≤ 3 * F m s := by
  by_cases hm : 1 ≤ m
  · have h := C_ratio m s 1 (by decide) (by omega)
    have h' := F_scale m s 1 hm (by omega)
    rw [R_eq_F_add_C]
    omega
  · rw [show m=0 by omega, R_zero, F_zero]; decide

/-- Each height decrement here retains at least two thirds of the column. -/
theorem F_gap_ratio (m s : ℕ) (hm : 1 ≤ m) (hs : 2*m ≤ s) :
    4 * F (m-1) s ≤ 9 * F (m-1) (s-2) := by
  have h := F_ratio_height (m-1) s 2 3 (by omega) (by omega)
  have h' := F_ratio_height (m-1) (s-1) 2 3 (by omega) (by omega)
  rw [show s-1-1=s-2 by omega] at h'
  omega

theorem C_gap_strict (m s : ℕ) (hm : 1 ≤ m) (hs : 2*m ≤ s) :
    2 * C m s < F (m-1) (s-2) := by
  have h := C_fifth m s hs
  have h' := F_gap_ratio m s hm hs
  have hp := F_pos (m-1) s
  omega

theorem R_second_strict (m s : ℕ) (hm : 1 ≤ m) (hs : 2*m ≤ s) :
    S m (s-1) + (if 2 ≤ m then R (m-2) s else 0) + R m s < 2 * F m s := by
  have h := R_second_exact m s hm (by omega)
  have h' := C_gap_strict m s hm hs
  have hr := R_eq_F_add_C m s
  omega

theorem R_north_strict (m s : ℕ) (hm : 1 ≤ m) (hs : 2*m ≤ s) :
    R m (s-1) + R m s < 2 * F m s := by
  have h := R_first m s hm (by omega)
  have h' := C_fifth m s hs
  have hf := F_le_R (m-1) s
  have hp := F_pos (m-1) s
  have hr := R_eq_F_add_C m s
  omega

theorem R_east_strict (m s : ℕ) (hm : 1 ≤ m) (hs : 2*m ≤ s) :
    R (m-1) s + R m s < 2 * F m s := by
  have h := R_first m s hm (by omega)
  have h' := C_fifth m s hs
  have hf := F_le_R m (s-1)
  have hp := F_pos (m-1) s
  have ht := F_ratio_sides m s 2 1 hm (by omega) (by omega)
  have hr := R_eq_F_add_C m s
  omega

end Grid

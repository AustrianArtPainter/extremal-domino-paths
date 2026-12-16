import v3_resume.Grid.OddBase

/-! Two local implications for odd-height boards. A missing north edge
at height two forces the second east step to occur very early. On the
other hand, a nearly optimal N/EE split forces a missing east edge there. -/
set_option warningAsError true

namespace Grid.Board

variable {b : Board} {n r : ℕ}

private theorem single_e_bound {k t : ℕ} (hb : b.Free (k+1) (t+1+1))
    (h : ¬b.marked) (hstop : b.u 0 1 = 0) :
    b.ways (k+1) (t+1+1) ≤ (b.off 1 0).ways k (t+1+1) := by
  have hne := b.first_NN hb h
  rw [first, first (b.off 0 1)]
  simp only [off_e, off_u, Nat.add_zero, hstop, Nat.zero_mul,
    ← Nat.mul_assoc, hne]
  exact bit_mul _ (b.e_le ..)

/-- If the initial column stops at height two, there are at most two
copies of the odd upper bound with one fewer column. -/
theorem odd_block_two (hb : b.Free n (2*r+1)) (hn : 2 ≤ n) (hr : n ≤ r)
    (hstop : b.u 0 2 = 0) : b.ways n (2*r+1) ≤ 2*S (n-1) r := by
  match n with
  | 0 | 1 => omega
  | k+2 =>
    have hs : (b.off 0 2).ways (k+2) (2*(r-1)+1) ≤ S (k+1) (r-1) := by
      refine (no_first_u (by simpa using hstop : (b.off 0 2).u 0 0 = 0)).trans ?_
      exact (hb.off 0 2 (k+2) (2*(r-1)+1) (by omega) (by omega)
        |>.off 1 0 (k+1) (2*(r-1)+1) (by omega) (by omega)).rough_odd
    have hm := S_first (k+1) r (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hm
    have hd := S_dbl k r (by omega)
    rw [show k+2-1=k+1 by omega]
    by_cases h : b.marked
    · have ha := b.second_bound (k+1) (2*r) h
      rw [ite_eq_left (by omega : 1 ≤ k+1), Nat.add_sub_cancel, show k+1+1=k+2 by omega] at ha
      have he := (hb.off 2 0 k (2*r+1) (by omega) (by omega)).rough_odd
      have h₁ := hb.off 0 1 (k+2) (2*r) (by omega) (by omega)
      by_cases hu : (b.off 0 1).marked
      · have h₂ := (b.off 0 1).second_bound (k+1) (2*(r-1)+1) hu
        rw [ite_eq_left (by omega : 1 ≤ k+1), Nat.add_sub_cancel, off_off,
          show 2*(r-1)+1+1=2*r by omega, show 0+0=0 by decide, show 1+1=2 by decide,
          show k+1+1=k+2 by omega] at h₂
        have h₃ := (h₁.off 2 0 k (2*r) (by omega) (by omega)).rough_even
        have h₄ := R_le_S k r
        omega
      · have h₂ : (b.off 0 1).ways (k+2) (2*r) ≤
            ((b.off 0 1).off 1 0).ways (k+1) (2*r) := by
          rw [show 2*r=2*(r-1)+1+1 by omega] at h₁ ⊢
          exact single_e_bound h₁ hu (by simpa using hstop)
        have h₃ := (h₁.off 1 0 (k+1) (2*r) (by omega) (by omega)).rough_even
        have h₄ := R_le_S (k+1) r
        omega
    · have ha := first_odd hb h (by omega)
      rw [show k+1+1=k+2 by omega] at ha
      have he := (hb.off 1 0 (k+1) (2*r+1) (by omega) (by omega)).rough_odd
      omega

private theorem near_even_entrance (hb : b.Free n (2*r)) (hn : 2 ≤ n) (hr : 2*n ≤ r)
    (hw : 2*R n r < 2*b.ways n (2*r) + F (n-2) r) :
    ¬b.marked ∧ b.u 0 0 ≠ 0 := by
  have hp := P_ge n r hn hr
  constructor
  · intro h
    have hs : b.ways n (2*r) ≤ S n (r-1) + (if 2 ≤ n then R (n-2) r else 0) := by
      have hx : b.Free (n-1+1) (2*(r-1+1)) := by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have h₁ := marked_even hx h
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ r)] at h₁
    have h₁ := R_second_exact n r (by omega) (by omega)
    omega
  · intro h
    have hs : b.ways n (2*r) ≤ R (n-1) r := by
      have h₁ := (hb.off 1 0 (n-1) (2*r) (by omega) (by omega)).rough_even
      refine le_trans ?_ h₁
      have hx := no_first_u (m := n-1) (n := 2*r-1) h
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ 2*r)] at hx
    have h₁ := R_first n r (by omega) (by omega)
    have h₂ := F_le_R n (r-1)
    have h₃ := F_first n (r-1) (by omega) (by omega)
    have h₄ := F_mono_s (n-1) (show r-2 ≤ r-1 by omega)
    omega

/-- If EN is blocked but the N/EE estimate is almost attained, the
unit square above the origin forces the east edge at height two shut. -/
theorem near_odd_next_e (hb : b.Free n (2*r+1)) (hn : 2 ≤ n) (hr : 2*n ≤ r)
    (h : b.marked) (hw : 2*S n r < 2*b.ways n (2*r+1) + F (n-2) r) :
    b.e 0 2 = 0 := by
  have hc := b.second_bound (n-1) (2*r) h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), ite_eq_left (by omega : 1 ≤ n-1),
    show n-1-1=n-2 by omega] at hc
  have he := (hb.off 2 0 (n-2) (2*r+1) (by omega) (by omega)).rough_odd
  have hs := S_second n r
  rw [ite_eq_left hn] at hs
  have hh := hb.off 0 1 n (2*r) (by omega) (by omega)
  obtain ⟨hm, hu⟩ := near_even_entrance hh hn hr (by omega)
  have hcell := hh 0 (by omega) 0 (by omega)
  unfold marked at hm
  obtain ⟨he₀, hu₁⟩ := Nat.mul_ne_zero_iff.mp hm
  simp only [sides, off_e, off_u, Nat.zero_add, Nat.add_zero] at hcell he₀ hu₁ hu
  rw [show 1+1=2 by decide] at hcell
  omega

end Grid.Board

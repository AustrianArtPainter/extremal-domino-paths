import v3_resume.Grid.OddLocal
import v3_resume.Grid.OddSharper

/-! A two-layer recurrence for the odd-height comparison. Scores are
nonnegative on every free board, even below the desired aspect ratio. -/
set_option warningAsError true

namespace Grid.Board

variable {b d : Board} {c m n r v : ℕ}

def oddScore (b : Board) (c m r : ℕ) : ℕ :=
  12*(S m r - b.ways m (2*r+1)) + c*U m r

theorem score_split (hb : b.Free (n+1) (2*r+1)) (h : ¬b.marked) (hr : 1 ≤ r) (c : ℕ) :
    (b.off 1 0).oddScore c n r + (b.off 0 2).oddScore c (n+1) (r-1) ≤
      b.oddScore c (n+1) r := by
  have hp := first_odd hb h hr
  have he := (hb.off 1 0 n (2*r+1) (by omega) (by omega)).rough_odd
  have hu := (hb.off 0 2 (n+1) (2*(r-1)+1) (by omega) (by omega)).rough_odd
  have hs := S_first (n+1) r (by omega) hr
  rw [Nat.add_sub_cancel] at hs
  have hx := U_pascal n (r-1)
  rw [Nat.sub_add_cancel hr] at hx
  unfold oddScore
  rw [hx, Nat.mul_add c]
  omega

theorem score_no_e (hb : b.Free m (2*v+1)) (hm : 2 ≤ m) (he : b.e 0 0 = 0) (c : ℕ) :
    12*F (m-2) v ≤ b.oddScore c m v := by
  have hn : b.ways m (2*v+1) ≤ R m v := by
    have h := no_first_e (m := m-1) (n := 2*v) he
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    exact h.trans (hb.off 0 1 m (2*v) (by omega) (by omega)).rough_even
  have hs := S_second m v
  rw [ite_eq_left hm] at hs
  have hf := (F_le_R (m-2) v).trans (R_le_S _ _)
  unfold oddScore
  omega

/-- Passing from height parameter v to v−1 either keeps the EN turn or
already incurs the full single-layer loss. Here v can be r or r−1. -/
theorem score_next (hb : b.Free (n+1) (2*v+1)) (hn : 2 ≤ n)
    (hr : 2*n ≤ r) (hv : r-1 ≤ v) (h : ¬b.marked)
    (hz : b.oddScore c (n+1) v < 6*F (n-1) r) :
    ¬(b.off 0 2).marked ∨ 12*F (n-1) (v-1) ≤ (b.off 0 2).oddScore c (n+1) (v-1) := by
  have hsplit := score_split hb h (by omega) c
  have h₁ := hb.off 1 0 n (2*v+1) (by omega) (by omega)
  have h₂ := hb.off 0 2 (n+1) (2*(v-1)+1) (by omega) (by omega)
  have north : (b.off 0 2).u 1 0 ≠ 0 := by
    intro hstop
    have hbound := odd_block_two h₁ hn (by omega) (by
      simpa only [off_u, Nat.zero_add, Nat.add_zero] using hstop)
    have hspace := S_spacing2 n r v hn hr hv
    unfold oddScore at hsplit hz
    omega
  by_cases he : (b.off 0 2).e 0 0 = 0
  · have h₀ := score_no_e h₂ (by omega) he c
    rw [show n+1-2=n-1 by omega] at h₀
    exact Or.inr h₀
  exact Or.inl (Nat.mul_ne_zero he north)

/-- At the initial layer the second outcome above is too expensive. -/
theorem score_next_open (hb : b.Free (n+1) (2*r+1)) (hn : 2 ≤ n)
    (hr : 2*n ≤ r) (h : ¬b.marked)
    (hz : b.oddScore c (n+1) r < 6*F (n-1) r) : ¬(b.off 0 2).marked := by
  rcases score_next hb hn hr (by omega) h hz with hgood | hbad
  · exact hgood
  have hs := score_split hb h (by omega) c
  have hf := F_height_2 (n-1) r (by omega)
  omega

/-- The previous east subproblem contains enough correction to cover
the difference of the targets on two consecutive layers. -/
theorem score_pair (b : Board) (hn : 2 ≤ n) (hr : 1 ≤ r) (hc : 6 ≤ c) :
    6*F (n-2) r + 6*F (n-2) (r-1) ≤ b.oddScore c n r + 12*F (n-2) (r-1) := by
  unfold oddScore
  by_cases hx : n = 2
  · rw [hx, show 2-2=0 by decide, F_zero, F_zero]
    omega
  have hf := F_first (n-2) r (by omega) hr
  rw [show n-2-1=n-3 by omega] at hf
  have h₁ := C_step (n-3) r
  rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at h₁
  have h₂ := U_step (n-2) r
  rw [Nat.sub_add_cancel hn] at h₂
  have h₃ := Nat.mul_le_mul_right (U n r) hc
  omega

/-- The only input about less elongated boards is a lower bound for
the score. The exact odd-height answer is not assumed there. -/
def OddSmall (c : ℕ) : Prop :=
  ∀ {b d : Board} {m r : ℕ}, b.Free m (2*r+1) → b.Opposite d m (2*r+1) →
    ¬b.marked → ¬d.marked → 3 ≤ m → r < 2*(m-1) →
      6*F (m-2) r ≤ b.oddScore c m r

theorem odd_induction (c m r : ℕ) (hc : 6 ≤ c) (small : OddSmall c)
    {b d : Board} (hb : b.Free m (2*r+1)) (ho : b.Opposite d m (2*r+1))
    (h : ¬b.marked) (h' : ¬d.marked) (hm : 2 ≤ m) :
    6*F (m-2) r ≤ b.oddScore c m r := by
  match m with
  | 0 => omega
  | n+1 =>
    by_cases hn : n = 1
    · subst n
      have htwo := odd_Q_two hb ho h h'
      change 6*F 0 r ≤ b.oddScore c 2 r
      rw [F_zero, oddScore, S_step 0, S_zero, show 0+2=2 by decide]
      have hle := F_le_R 2 r
      omega
    have hn' : 2 ≤ n := by omega
    by_cases hr : 2*n ≤ r
    · rw [show n+1-2=n-1 by omega]
      by_contra! bad
      have hsplit := score_split hb h (by omega) c
      have hb₁ := hb.off 0 2 (n+1) (2*(r-1)+1) (by omega) (by omega)
      have ho₁ := ho.restrict 0 2 (n+1) (2*(r-1)+1) (by omega) (by omega)
      have h₁ := score_next_open hb hn' hr h bad
      have hf := F_first (n-1) r (by omega) (by omega)
      rw [show n-1-1=n-2 by omega] at hf
      by_cases hd : 6*F (n-2) r ≤ (b.off 1 0).oddScore c n r
      · have hgood := odd_induction c (n+1) (r-1) hc small hb₁ ho₁ h₁ h' hm
        rw [show n+1-2=n-1 by omega] at hgood
        omega
      · have ha := hb.off 1 0 n (2*r+1) (by omega) (by omega)
        have hmark : (b.off 1 0).marked := by
          by_contra hplain
          have hoa := ho.restrict 1 0 n (2*r+1) (by omega) (by omega)
          exact hd (odd_induction c n r hc small ha hoa hplain h' hn')
        have he := near_odd_next_e ha hn' hr hmark (by unfold oddScore at hd; omega)
        have ha₁ := hb₁.off 1 0 n (2*(r-1)+1) (by omega) (by omega)
        have he₁ := score_no_e ha₁ hn' (by simpa using he) c
        have hp := score_pair (b.off 1 0) hn' (by omega : 1 ≤ r) hc
        have hsplit₁ := score_split hb₁ h₁ (by omega) c
        have hgood : 6*F (n-1) (r-1-1) ≤
            ((b.off 0 2).off 0 2).oddScore c (n+1) (r-1-1) := by
          rcases score_next hb₁ hn' hr le_rfl h₁ (by omega :
              (b.off 0 2).oddScore c (n+1) (r-1) < 6*F (n-1) r) with hopen | hloss
          · have hb₂ := hb₁.off 0 2 (n+1) (2*(r-1-1)+1) (by omega) (by omega)
            have ho₂ := ho₁.restrict 0 2 (n+1) (2*(r-1-1)+1) (by omega) (by omega)
            have h₂ := odd_induction c (n+1) (r-1-1) hc small hb₂ ho₂ hopen h' hm
            rwa [show n+1-2=n-1 by omega] at h₂
          · omega
        have hf₁ := F_first (n-1) (r-1) (by omega) (by omega)
        rw [show n-1-1=n-2 by omega] at hf₁
        omega
    · exact small hb ho h h' (by omega) (by omega)
termination_by m+r
decreasing_by all_goals omega

end Grid.Board

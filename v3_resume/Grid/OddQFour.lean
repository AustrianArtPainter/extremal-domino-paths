import v3_resume.Grid.OddQ
import v3_resume.Grid.OddCorner
import v3_resume.Grid.OddFour

/-! Quantitative exclusion of EN at both ends for s ≥ 4(m−2). -/
set_option warningAsError true

namespace Grid.Board

private theorem small_four : OddSmall 9 := by
  intro b d m r hb ho h h' hm hr
  by_cases hm' : 4 ≤ m
  · have h₀ := odd_Q_small4 hb hm' hr
    unfold oddScore
    omega
  have hm₃ : m = 3 := by omega
  subst m
  have hu : U 3 r = 1 := by rw [U_step 1, C_step 0, U_one, C_one, C_two, F_zero]
  rw [show 3-2=1 by decide, F_one, oddScore, hu]
  by_cases hr' : r = 3
  · subst r
    have h₀ := odd_corner_three hb ho h h'
    change b.ways 3 (2*3+1) + 2 ≤ S 3 3 at h₀
    omega
  · have h₀ := hb.three_odd
    omega

theorem odd_Q_strict4 {b d : Board} {m s : ℕ} (hb : b.Free m (2*s+1))
    (ho : b.Opposite d m (2*s+1)) (h : ¬b.marked) (h' : ¬d.marked)
    (hm : 2 ≤ m) (hs : 4*(m-2) ≤ s) : b.ways m (2*s+1) < J m s := by
  have hi := odd_induction 9 m s (by decide) small_four hb ho h h' hm
  have hu := U_large4 m s hm hs
  have hS := S_eq_J_add_U m s
  unfold oddScore at hi
  omega

end Grid.Board

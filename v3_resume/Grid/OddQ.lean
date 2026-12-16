import v3_resume.Grid.OddInduction
import v3_resume.Grid.OddFive

/-! Exclusion of the EN turn at both ends of a maximal odd-height family. -/
set_option warningAsError true

namespace Grid.Board

variable {b d : Board} {m s : ℕ}

theorem odd_Q_strict5 (hb : b.Free m (2*s+1)) (ho : b.Opposite d m (2*s+1))
    (h : ¬b.marked) (h' : ¬d.marked) (hm : 2 ≤ m) (hs : 5*(m-2) ≤ s) :
    b.ways m (2*s+1) < J m s := by
  have hsmall : OddSmall 16 := by
    intro b _ m r hb _ _ _ hm hr
    have h₀ := odd_Q_small hb hm hr
    unfold oddScore
    omega
  have hi := odd_induction 16 m s (by decide) hsmall hb ho h h' hm
  have hu := U_large5new m s hm hs
  have hS := S_eq_J_add_U m s
  unfold oddScore at hi
  omega

theorem odd_Q_strict (hb : b.Free m (2*s+1)) (ho : b.Opposite d m (2*s+1))
    (h : ¬b.marked) (h' : ¬d.marked) (hm : 2 ≤ m) (hs : 7*(m-2) ≤ s) :
    b.ways m (2*s+1) < J m s :=
  odd_Q_strict5 hb ho h h' hm (by omega)

end Grid.Board

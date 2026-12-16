import v3_resume.Grid.OddInduction

/-! One equality case of the small-width boundary, proved by the same
corner argument as in the two-layer induction. -/
set_option warningAsError true

namespace Grid.Board

private theorem full_even_two {b : Board} (hb : b.Free 2 6)
    (hw : 10 ≤ b.ways 2 6) : b.e 0 1 = 0 := by
  have hm : ¬b.marked := by
    intro h
    have hc := marked_even (m := 1) (s := 2) hb h
    exact (by decide : ¬10 ≤ S (1+1) 2 + (if 2 ≤ 1+1 then R (1+1-2) (2+1) else 0))
      (hw.trans hc)
  have hu : b.u 0 0 ≠ 0 := by
    intro h
    have hc := (hb.off 1 0 1 (2*3) (by decide) (by decide)).rough_even
    exact (by decide : ¬10 ≤ R 1 3) (hw.trans ((no_first_u h).trans hc))
  have h₀ := b.first_NN hb hm
  by_contra h₁
  exact Nat.mul_ne_zero hu h₁ h₀

private theorem full_odd_two {b d : Board} (hb : b.Free 2 7) (ho : b.Opposite d 2 7)
    (h' : ¬d.marked) (hw : 11 ≤ b.ways 2 7) : b.u 0 2 ≠ 0 ∧ b.e 0 2 = 0 := by
  constructor
  · intro h₀
    have h₁ := odd_block_two (r := 3) hb (by decide) (by decide) h₀
    exact (by decide : ¬11 ≤ 2*S (2-1) 3) (hw.trans h₁)
  · have hm : b.marked := by
      by_contra h
      have h₀ := odd_Q_two (s := 3) hb ho h h'
      exact (by decide : ¬11 ≤ F 2 3) (hw.trans h₀)
    have h₀ := b.second_bound 1 6 hm
    change b.ways 2 7 ≤ (b.off 0 1).ways 2 6 + (b.off 2 0).ways 0 7 at h₀
    have he := (b.off 2 0).thin 7
    have hn := full_even_two (hb.off 0 1 2 6 (by decide) (by decide)) (by omega)
    exact hn

/-- The two endpoint turns impose two units of deficit relative to S
in the 3 by 7 rectangle, including one more than the width-three bound. -/
theorem odd_corner_three {b d : Board} (hb : b.Free 3 7) (ho : b.Opposite d 3 7)
    (h : ¬b.marked) (h' : ¬d.marked) : b.ways 3 7 + 2 ≤ S 3 3 := by
  have ha := hb.off 1 0 2 (2*3+1) (by decide) (by decide)
  have hg := hb.off 0 2 3 (2*2+1) (by decide) (by decide)
  have hsplit := first_odd (m := 2) (s := 3) hb h (by decide)
  change b.ways 3 7 ≤ (b.off 1 0).ways 2 7 + (b.off 0 2).ways 3 5 at hsplit
  have hsum := ha.rough_odd
  change (b.off 1 0).ways 2 7 ≤ 11 at hsum
  change b.ways 3 7 + 2 ≤ 23 + 2
  by_cases hhigh : 11 ≤ (b.off 1 0).ways 2 7
  · obtain ⟨hu, he⟩ := full_odd_two ha (ho.restrict 1 0 2 7 (by decide) (by decide)) h' hhigh
    have h₁ : (b.off 0 2).ways 3 5 ≤ 12 := by
      by_cases hm : (b.off 0 2).e 0 0 = 0
      · have hn := (hg.off 0 1 3 (2*2) (by decide) (by decide)).rough_even
        exact (no_first_e hm).trans (hn.trans (by decide : R 3 2 ≤ 12))
      have ht : ¬(b.off 0 2).marked := Nat.mul_ne_zero hm (by simpa using hu)
      have h₂ := first_odd (m := 2) (s := 2) hg ht (by decide)
      have h₃ := (hg.off 1 0 2 5 (by decide) (by decide)).off 0 1 2 (2*2) (by decide)
        (by decide) |>.rough_even
      have h₄ := (hg.off 0 2 3 (2*1+1) (by decide) (by decide)).three_odd
      change (b.off 0 2).ways 3 5 ≤ R 2 2 + 6
      refine h₂.trans (Nat.add_le_add ((no_first_e (by simpa using he)).trans h₃) ?_)
      change ((b.off 0 2).off 0 2).ways 3 3 + 1 ≤ 7 at h₄
      change ((b.off 0 2).off 0 2).ways 3 3 ≤ 6
      omega
    omega
  · have h₁ := hg.three_odd
    change (b.off 0 2).ways 3 5 + 1 ≤ 14 at h₁
    omega

end Grid.Board

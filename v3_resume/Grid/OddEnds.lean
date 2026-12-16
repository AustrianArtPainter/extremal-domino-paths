import v3_resume.Grid.Caps

/-! Reduction of odd-height equality to a strict inequality in the one
case in which the east-then-north corner is present from both ends. -/
namespace Grid
open Board

namespace Board

def Gap (m s : ℕ) : Prop :=
  ∀ i ≤ m, 2 ≤ i → ∀ b d : Board, b.Free i (2*s+1) → b.Opposite d i (2*s+1) →
    ¬b.marked → ¬d.marked → b.ways i (2*s+1) < J i s

theorem bound_of_gap {m s : ℕ} (hg : Gap m s) (hs : 4*m ≤ s+2) : OddBound m s := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi b hb
    match i with
    | 0 => simpa using b.thin (2*s+1)
    | 1 => simpa [S_one,J_one] using hb.rough_odd
    | i+2 =>
      have ht := ih i (by omega) (by omega)
      by_cases hm : b.marked
      · exact marked_split hb hm (by omega) ht
      by_cases hd : (b.turn (i+2) (2*s+1)).marked
      · rw [← turn_full]
        exact marked_split hb.turn hd (by omega) ht
      exact (hg _ hi (by omega) b _ hb (opposite ..) hm hd).le

theorem Opposite.flip_same {m n : ℕ} {b d a : Board} (hop : b.Opposite d m n)
    (h : d.Same a m n) : b.Same (a.turn m n) m n := by
  constructor
  · intro x hx y hy
    exact (hop.e x y (m-1-x) (n-y) (by omega) (by omega)).trans
      (h.1 _ (by omega) _ (by omega))
  · intro x hx y hy
    exact (hop.u x y (m-x) (n-1-y) (by omega) (by omega)).trans
      (h.2 _ (by omega) _ (by omega))

theorem rigid_of_gap {b : Board} {m s : ℕ} (hg : Gap m s) (hb : b.Free m (2*s+1))
    (hm : m%2=0) (hw : 2 ≤ m) (hs : 4*m ≤ s+1) :
    b.ways m (2*s+1) = J m s ↔
    b.Same (strip 1) m (2*s+1) ∨ b.Same ((strip 1).turn m (2*s+1)) m (2*s+1) := by
  constructor
  · intro he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hw
    subst m
    have hc := bound_of_gap hg (by omega)
    by_cases hu : b.marked
    · exact Or.inl (cap_rigid hb hm hs hc he hu)
    have hd : (b.turn (k+2) (2*s+1)).marked := by
      by_contra hd
      exact (hg _ le_rfl hw b _ hb (opposite ..) hu hd).ne he
    exact Or.inr ((opposite ..).flip_same
      (cap_rigid hb.turn hm hs hc ((turn_full ..).trans he) hd))
  · rintro (h|h)
    · exact h.ways.trans (odd_aligned ..)
    · exact h.ways.trans ((turn_full ..).trans (odd_aligned ..))

end Board

theorem odd_value_of_gap {m s : ℕ} (hg : Gap m s) (hs : 4*m ≤ s+2) :
    Lambda m (2*s+1) = J m s ∧ (m%2=0 → D m (2*s+1) = J m s) := by
  have h₁ := Lambda_le (bound_of_gap hg hs m le_rfl)
  have h₂ : J m s ≤ Lambda m (2*s+1) := by
    have H := (strip_free m 1 s).le_Lambda
    rw [Nat.add_comm 1, odd_aligned] at H
    exact H
  refine ⟨le_antisymm h₁ h₂, fun hm => ?_⟩
  exact le_antisymm ((D_le_Lambda ..).trans h₁) (odd_le _ _ hm)

theorem odd_models (m s : ℕ) (hm : m%2=0) (hw : 2 ≤ m) (hs : 1 ≤ s) :
    (strip 1).Tiling m (2*s+1) ∧ ((strip 1).turn m (2*s+1)).Tiling m (2*s+1) ∧
    ¬ (strip 1).Same ((strip 1).turn m (2*s+1)) m (2*s+1) := by
  have ht : (strip 1).Tiling m (2*s+1) := by
    rw [Nat.add_comm (2*s)]
    exact strip_tiling _ _ _ (Or.inr hm)
  refine ⟨ht,ht.turn,fun h => ?_⟩
  have hy := h.2 1 (by omega) 0 (by omega)
  simp [turn, strip, u, show 1 ≤ 2*s by omega] at hy

end Grid

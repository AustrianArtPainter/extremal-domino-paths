import v3_resume.Grid.Potential

/-! Cut the half-height into two integer budgets. The charges for the ends
cancel in the sum of two inequalities, without any enumeration of boards. -/
namespace Grid
open Board

namespace Board

theorem compare_ends (b d : Board) (m s t z : ℕ)
    (hb : b.Free m (2*s)) (hd : d.Free m (2*s))
    (hop : b.Opposite d m (2*s)) (hs : t+z=s) (hz : 2*m ≤ z+1) :
    b.ways m (2*s) + b.pay m s t ≤ F m s + d.pay m s z := by
  cases t with
  | zero =>
    rw [Nat.zero_add] at hs
    subst z
    rw [pay_end, Nat.add_zero, hop.ways_eq]
    exact d.pay_all m s hd
  | succ t =>
    cases s with
    | zero => omega
    | succ s =>
      cases m with
      | zero => simpa using b.thin (2*(s+1))
      | succ m =>
        by_cases hm : b.marked
        · rw [pay, ite_eq_left hm]
          exact (marked_strict hb hm (by omega)).le.trans (Nat.le_add_right _ _)
        · have he := compare_ends (b.off 1 0) d m (s+1) (t+1) z
            (hb.off _ _ _ _ (by omega) (by omega)) (hd.shrink (by omega) le_rfl)
            (hop.restrict _ _ _ _ (by omega) (by omega)) hs (by omega)
          have hu := compare_ends (b.off 0 2) d (m+1) s t z
            (hb.off _ _ _ _ (by omega) (by omega)) (hd.shrink le_rfl (by omega))
            (hop.restrict _ _ _ _ (by omega) (by omega)) (by omega) hz
          rw [pay_plain hm, F_pascal]
          have hx := b.plain_bound m s hb hm
          have hp := d.pay_super m s z
          omega
termination_by m+s

theorem Free.long_even {b : Board} {m s : ℕ} (hb : b.Free m (2*s))
    (hs : 4*m ≤ s+2) : b.ways m (2*s) ≤ F m s := by
  let d := b.turn m (2*s)
  have hop : b.Opposite d m (2*s) := opposite ..
  have h1 := compare_ends b d m s (s/2) (s-s/2) hb hb.turn hop (by omega) (by omega)
  have h2 := compare_ends d b m s (s-s/2) (s/2) hb.turn hb hop.symm (by omega) (by omega)
  have he := hop.ways_eq
  omega

theorem balance {b d : Board} {m s t z : ℕ}
    (hb : b.Free m (2*s)) (hd : d.Free m (2*s))
    (hop : b.Opposite d m (2*s)) (hs : t+z=s) (ht : 2*m ≤ t+1) (hz : 2*m ≤ z+1)
    (he : b.ways m (2*s) = F m s) :
    b.ways m (2*s) + b.pay m s t = F m s + d.pay m s z := by
  have h1 := compare_ends b d m s t z hb hd hop hs hz
  have h2 := compare_ends d b m s z t hd hb hop.symm (by omega) ht
  have hx := hop.ways_eq
  omega

end Board

theorem even_value (m s : ℕ) (h : 4*m ≤ s+2) :
    Lambda m (2*s) = F m s ∧ D m (2*s) = F m s := by
  have h1 : Lambda m (2*s) ≤ F m s := Lambda_le fun _ hb => hb.long_even h
  have h2 := aligned_le m s
  have h3 := D_le_Lambda m (2*s)
  omega

theorem even_long (m n : ℕ) (hne : Even n) (h : 8*m ≤ n+4) :
    Lambda m n = D m n ∧ D m n = (m+n/2).choose m := by
  obtain ⟨s,rfl⟩ := hne
  rw [← two_mul, show 2*s/2=s by omega]
  obtain ⟨h₁,h₂⟩ := even_value m s (by omega)
  have he : F m s = (m+s).choose m := by
    unfold F
    rw [← Nat.choose_symm (show m ≤ m+s by omega), Nat.add_sub_cancel_left]
  exact ⟨h₁.trans h₂.symm, h₂.trans he⟩
end Grid

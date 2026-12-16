import v3_resume.Grid.LongEven

/-! Equality in the two-ended comparison. We keep one extra half-row of
overlap to read off the horizontal edges at the join. -/
namespace Grid.Board

def Same (b d : Board) (m n : ℕ) : Prop :=
  (∀ x < m, ∀ y ≤ n, b.e x y = d.e x y) ∧
  (∀ x ≤ m, ∀ y < n, b.u x y = d.u x y)

theorem Same.ways {b d : Board} {m n : ℕ} (h : b.Same d m n) :
    b.ways m n = d.ways m n := ways_congr h.1 h.2

theorem thin_full (b : Board) (n : ℕ) (h : b.ways 0 n = 1) :
    ∀ j < n, b.u 0 j = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ways] at h
    have hx := And.intro (Nat.eq_one_of_mul_eq_one_right h) (Nat.eq_one_of_mul_eq_one_left h)
    intro j hj
    rcases Nat.eq_or_lt_of_le (show j ≤ n by omega) with rfl|hlt
    · exact hx.2
    · exact ih hx.1 j hlt

theorem plain_exact (b : Board) (m n : ℕ) (h : b.u 0 0 * b.e 0 1 = 0) :
    b.ways (m+1) (n+2) =
    b.e 0 0 * (b.off 1 0).ways m (n+2) +
    b.u 0 0 * b.u 0 1 * (b.off 0 2).ways (m+1) n := by
  rw [first, first (b.off 0 1), Nat.mul_add, ← Nat.mul_assoc (b.u 0 0),
    ← Nat.mul_assoc (b.u 0 0), off_e, off_u, off_off]
  simp [h]

def Tight (b d : Board) (m s t z : ℕ) : Prop :=
  b.ways m (2*s) + b.pay m s t = F m s + d.pay m s z

theorem split_tight {b d : Board} {m s t z : ℕ}
    (hb : b.Free (m+1) (2*(s+1))) (hd : d.Free (m+1) (2*(s+1)))
    (hop : b.Opposite d (m+1) (2*(s+1))) (hs : t+z=s) (hz : 2*(m+1) ≤ z+1)
    (he : b.Tight d (m+1) (s+1) (t+1) z) :
    (b.e 0 0 = 1 ∧ b.u 0 0 = 1 ∧ b.u 0 1 = 1) ∧
    (b.off 1 0).Tight d m (s+1) (t+1) z ∧ (b.off 0 2).Tight d (m+1) s t z := by
  have hc : F (m+1) (s+1) ≤ b.ways (m+1) (2*(s+1)) + C (m+1) (s+1) := by
    unfold Tight at he
    have hp := b.pay_le (m+1) (s+1) (t+1)
    omega
  have hm : ¬ b.marked := fun h => (marked_strict hb h (by omega)).not_ge hc
  have hleft := compare_ends (b.off 1 0) d m (s+1) (t+1) z
    (hb.off _ _ _ _ (by omega) (by omega)) (hd.shrink (by omega) le_rfl)
    (hop.restrict _ _ _ _ (by omega) (by omega)) (by omega) (by omega)
  have hup := compare_ends (b.off 0 2) d (m+1) s t z
    (hb.off _ _ _ _ (by omega) (by omega)) (hd.shrink le_rfl (by omega))
    (hop.restrict _ _ _ _ (by omega) (by omega)) hs hz
  constructor
  · have hE : b.e 0 0 = 1 := by
      have hne : b.e 0 0 ≠ 0 := by intro h; apply hm; simp [marked, h]
      have := b.e_le 0 0
      omega
    have hU : b.u 0 0 * b.u 0 1 ≠ 0 := by
      intro hu
      have he' : b.ways (m+1) (2*(s+1)) = (b.off 1 0).ways m (2*(s+1)) := by
        rw [show 2*(s+1)=2*s+2 by omega] at hb ⊢
        rw [b.plain_exact m (2*s) (b.first_NN hb hm), hu, hE]
        simp
      have hcap := (rough m (s+1)).1 (b.off 1 0) (hb.off _ _ _ _ (by omega) (by omega))
      have hx := R_east_strict (m+1) (s+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel, R_eq_F_add_C (m+1) (s+1)] at hx
      omega
    have hu := b.u_le 0 0
    have hv := b.u_le 0 1
    have h1 : b.u 0 0 ≠ 0 := by intro h; simp [h] at hU
    have h2 : b.u 0 1 ≠ 0 := by intro h; simp [h] at hU
    omega
  · unfold Tight at *
    rw [pay_plain hm, F_pascal] at he
    have hx := b.plain_bound m s hb hm
    have hp := d.pay_super m s z
    omega

theorem front_tight {b d : Board} {m s t z : ℕ}
    (hb : b.Free m (2*s)) (hd : d.Free m (2*s))
    (hop : b.Opposite d m (2*s)) (hs : t+z=s) (hz : 2*m ≤ z+1)
    (he : b.Tight d m s t z) (i q : ℕ) (hi : i ≤ m) (hq : q < t) :
    (i<m → b.e i (2*q) = 1) ∧ b.u i (2*q) = 1 ∧ b.u i (2*q+1) = 1 := by
  cases m with
  | zero =>
    have hi0 : i=0 := by omega
    subst i
    have hw : b.ways 0 (2*s) = 1 := by simpa [Tight] using he
    exact ⟨by omega, thin_full _ _ hw _ (by omega), thin_full _ _ hw _ (by omega)⟩
  | succ m =>
    cases s with
    | zero => omega
    | succ s =>
      cases t with
      | zero => omega
      | succ t =>
        obtain ⟨h0,hE,hU⟩ := split_tight hb hd hop (by omega : t+z=s) hz he
        cases i with
        | succ i =>
          have hh := front_tight (hb.off _ _ _ _ (by omega) (by omega))
            (hd.shrink (by omega) (by omega)) (hop.restrict _ _ _ _ (by omega) (by omega))
            (by omega) (by omega) hE i q (by omega) hq
          simpa [Nat.one_add] using hh
        | zero =>
          cases q with
          | zero => exact ⟨fun _ => h0.1, h0.2⟩
          | succ q =>
            have hh := front_tight (hb.off _ _ _ _ (by omega) (by omega))
              (hd.shrink (by omega) (by omega)) (hop.restrict _ _ _ _ (by omega) (by omega))
              (by omega) (by omega) hU 0 q (by omega) (by omega)
            simpa [show 2*(q+1)=2+2*q by omega, Nat.add_assoc] using hh
termination_by m+s
decreasing_by all_goals omega
end Grid.Board

namespace Grid.Board

theorem all_standard {b : Board} {m s : ℕ} (hb : b.Free m (2*s))
    (hm : 1 ≤ m) (hs : 4*m ≤ s+1) (he : b.ways m (2*s) = F m s) :
    (∀ i < m, ∀ j ≤ s, b.e i (2*j) = 1) ∧
      (∀ i ≤ m, ∀ j < 2*s, b.u i j = 1) := by
  let d := b.turn m (2*s)
  have hop : b.Opposite d m (2*s) := opposite ..
  have hd : d.Free m (2*s) := hb.turn
  let z := 2*m-1
  let t := s-z
  have ht : t+z=s := by unfold t z; omega
  have hz : 2*m ≤ z+1 := by unfold z; omega
  have ht' : 2*m ≤ t+1 := by unfold t z; omega
  have hc : z < t := by unfold t z; omega
  have h1 := front_tight hb hd hop ht hz (balance hb hd hop ht ht' hz he)
  have h2 := front_tight hd hb hop.symm ht hz
    (balance hd hb hop.symm ht ht' hz (hop.ways_eq.symm.trans he))
  constructor
  · intro i hi j hj
    by_cases hjt : j<t
    · exact (h1 i j hi.le hjt).1 hi
    · rw [hop.e i (2*j) (m-1-i) (2*(s-j)) (by omega) (by omega)]
      exact (h2 _ _ (by omega) (by omega)).1 (by omega)
  · intro i hi j hj
    by_cases hjt : j/2<t
    · have hu := (h1 i (j/2) hi hjt).2
      rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with h|h
      · exact (congrArg (b.u i) h).trans hu.1
      · exact (congrArg (b.u i) h).trans hu.2
    · rw [hop.u i j (m-i) (2*s-1-j) (by omega) (by omega)]
      let v := 2*s-1-j
      have hu := (h2 (m-i) (v/2) (by omega) (by unfold v; omega)).2
      rcases show v=2*(v/2) ∨ v=2*(v/2)+1 by omega with h|h
      · exact (congrArg (d.u (m-i)) h).trans hu.1
      · exact (congrArg (d.u (m-i)) h).trans hu.2

/-- The even optimum is unique even as a restricted edge set. -/
theorem even_rigid {b : Board} {m s : ℕ} (hb : b.Free m (2*s))
    (hm : 1 ≤ m) (hs : 4*m ≤ s+1) :
    b.ways m (2*s) = F m s ↔ b.Same (strip 0) m (2*s) := by
  constructor
  · intro he
    obtain ⟨hE,hU⟩ := all_standard hb hm hs he
    constructor
    · intro i hi j hj
      by_cases hj' : j%2=0
      · have hu : b.e i j=1 := by
          convert hE i hi (j/2) (by omega) using 2
          omega
        rw [hu]
        simp [e, strip, hj']
      · let y := 2*(j/2)
        have ha : j=y+1 := by unfold y; omega
        have hy : y<2*s := by omega
        have H := hb i hi y hy
        rw [sides, hU i hi.le y hy, hU (i+1) hi y hy, ← ha] at H
        have hx : b.e i y=1 := hE i hi (j/2) (by omega)
        have he0 : b.e i j=0 := by omega
        rw [he0]
        simp [e, strip, hj', show j ≠ 0 by omega]
    · intro i hi j hj
      rw [hU i hi j hj]
      simp [u, strip]
  · intro h
    exact h.ways.trans (aligned ..)

end Grid.Board

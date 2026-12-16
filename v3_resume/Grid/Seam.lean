import v3_resume.Grid.Long
import v3_resume.Grid.Layout

/-! Closing the single possible horizontal seam when the budgets only meet.
All vertical edges then agree with the aligned board. Every odd row is
forced closed by at least one adjacent open row. Equality of path counts
propagates down the last column, then left along each even row. -/
namespace Grid.Board

variable {b d : Board} {m n s : ℕ}

structure Inside (b d : Board) (m n : ℕ) : Prop where
  horiz : ∀ x < m, ∀ y ≤ n, b.e x y ≤ d.e x y
  vert : ∀ x ≤ m, ∀ y < n, b.u x y ≤ d.u x y

theorem Inside.shrink (h : b.Inside d m n) {x y : ℕ} (hx : x ≤ m) (hy : y ≤ n) :
    b.Inside d x y :=
  ⟨fun i hi j hj => h.horiz i (hi.trans_le hx) j (hj.trans hy),
   fun i hi j hj => h.vert i (hi.trans hx) j (hj.trans_le hy)⟩

theorem Inside.le (h : b.Inside d m n) : b.ways m n ≤ d.ways m n := by
  rw [← card_words,← card_words]
  apply Finset.card_le_card
  apply words_sub
  · intro i hi j hj h1
    exact le_antisymm (d.e_le ..) (h1 ▸ h.horiz i hi j hj)
  · intro i hi j hj h1
    exact le_antisymm (d.u_le ..) (h1 ▸ h.vert i hi j hj)

theorem Inside.eq_last (h : b.Inside d (m+1) (n+1))
    (he : b.ways (m+1) (n+1) = d.ways (m+1) (n+1)) :
    b.ways m (n+1) * b.e m (n+1) = d.ways m (n+1) * d.e m (n+1) ∧
    b.ways (m+1) n * b.u (m+1) n = d.ways (m+1) n * d.u (m+1) n := by
  have h1 := Nat.mul_le_mul (h.shrink (Nat.le_succ m) le_rfl).le
    (h.horiz m (by omega) _ le_rfl)
  have h2 := Nat.mul_le_mul (h.shrink le_rfl (Nat.le_succ n)).le
    (h.vert _ le_rfl n (by omega))
  rw [ways,ways] at he
  omega

theorem down_last {b : Board} {m n : ℕ} (h : b.Inside (strip 0) (m+1) n)
    (he : b.ways (m+1) n = (strip 0).ways (m+1) n) (y : ℕ) (hy : y ≤ n) :
    b.ways (m+1) y = (strip 0).ways (m+1) y := by
  rcases Nat.eq_or_lt_of_le hy with rfl|hy
  · exact he
  cases n with
  | zero => omega
  | succ n =>
    have hu := (h.eq_last he).2
    rw [show (strip 0).u (m+1) n = 1 by simp [strip,u], Nat.mul_one] at hu
    have h' := h.shrink le_rfl (Nat.le_succ n)
    apply down_last h' _ _ (by omega)
    exact le_antisymm h'.le (hu.symm.trans_le (mul_bit _ (b.u_le ..)))
termination_by n

theorem across_row {b : Board} {m s : ℕ} (h : b.Inside (strip 0) m (2*s))
    (he : b.ways m (2*s) = (strip 0).ways m (2*s)) :
    ∀ i < m, b.e i (2*s) = 1 := by
  cases m with
  | zero => omega
  | succ m =>
    have hx : b.ways m (2*s) * b.e m (2*s) = (strip 0).ways m (2*s) := by
      have hd : (strip 0).e m (2*s) = 1 := by simp [strip,e]
      generalize 2*s = n at *
      cases n with
      | zero => rw [ways,ways,hd,Nat.mul_one] at he; exact he
      | succ n => simpa [hd] using (h.eq_last he).1
    have hbit : b.e m (2*s) = 1 := by
      have := b.e_le m (2*s)
      by_contra h0
      rw [show b.e m (2*s)=0 by omega,Nat.mul_zero,aligned] at hx
      exact (F_pos m s).ne hx
    rw [hbit,Nat.mul_one] at hx
    intro i hi
    rcases Nat.eq_or_lt_of_le (show i ≤ m by omega) with rfl|hi'
    · exact hbit
    · exact across_row (h.shrink (Nat.le_succ m) le_rfl) hx _ hi'
termination_by m

theorem seam_inside (hb : b.Free m (2*s)) (hm : 1 ≤ m) (hs : 4*m ≤ s+2)
    (he : b.ways m (2*s) = F m s) :
    b.Inside (strip 0) m (2*s) ∧ (∀ i ≤ m, ∀ j < 2*s, b.u i j = 1) := by
  let d := b.turn m (2*s)
  have hop : b.Opposite d m (2*s) := opposite ..
  have hd : d.Free m (2*s) := hb.turn
  let z := 2*m-1
  let t := s-z
  have ht : t+z=s := by unfold t z; omega
  have hz : 2*m ≤ z+1 := by unfold z; omega
  have ht' : 2*m ≤ t+1 := by unfold t z; omega
  have h1 := front_tight hb hd hop ht hz (balance hb hd hop ht ht' hz he)
  have h2 := front_tight hd hb hop.symm (show z+t=s by omega) ht'
    (balance hd hb hop.symm (by omega) hz ht' (hop.ways_eq.symm.trans he))
  have hv : ∀ i ≤ m, ∀ j < 2*s, b.u i j = 1 := by
    intro i hi j hj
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
  refine ⟨⟨?_,?_⟩,hv⟩
  · intro i hi j hj
    by_cases h : j%2=0
    · simpa [e,strip,h] using b.e_le i j
    have hz' : b.e i j = 0 := by
      by_cases hq : j/2 < t
      · let a := 2*(j/2)
        have ha : a + 1 = j := by unfold a; omega
        have he' : b.e i a = 1 := (h1 i (j/2) hi.le hq).1 hi
        have hc := hb i hi a (by omega)
        rw [sides,he',ha,hv i hi.le a (by omega),hv (i+1) hi a (by omega)] at hc
        omega
      · have he' : b.e i (j+1) = 1 := by
          rw [hop.e i (j+1) (m-1-i) (2*((2*s-1-j)/2)) (by omega) (by omega)]
          exact (h2 _ _ (by omega) (by omega)).1 (by omega)
        have hc := hb i hi j (by omega)
        rw [sides,he',hv i hi.le j (by omega),hv (i+1) hi j (by omega)] at hc
        omega
    rw [hz']; exact Nat.zero_le _
  · intro i hi j hj
    simpa [strip,u] using b.u_le i j

theorem even_rigid_sharp {b : Board} {m s : ℕ} (hb : b.Free m (2*s))
    (hm : 1 ≤ m) (hs : 4*m ≤ s+2) :
    b.ways m (2*s) = F m s ↔ b.Same (strip 0) m (2*s) := by
  refine ⟨fun he => ?_,fun h => h.ways.trans (aligned ..)⟩
  obtain ⟨h,hv⟩ := seam_inside hb hm hs he
  cases m with
  | zero => omega
  | succ m =>
    constructor
    · intro x hx y hy
      by_cases hp : y%2=0
      · obtain ⟨q,rfl⟩ : ∃ q, y=2*q := ⟨y/2,by omega⟩
        have ht := down_last h (he.trans (aligned ..).symm) (2*q) hy
        have ha := across_row (h.shrink le_rfl hy) ht x hx
        rw [ha]
        simp [strip,e]
      · have := h.horiz x hx y hy
        have hz : (strip 0).e x y = 0 := by simp [strip,e,hp,show y ≠ 0 by omega]
        omega
    · intro x hx y hy
      rw [hv x hx y hy]
      simp [strip,u]

theorem cap_rigid_sharp (hb : b.Free (m+2) (2*s+1)) (hm : (m+2)%2=0) (hs : 4*(m+2) ≤ s+2)
    (hc : OddBound (m+2) s) (he : b.ways (m+2) (2*s+1) = J (m+2) s) (h : b.marked) :
    b.Same (strip 1) (m+2) (2*s+1) := by
  obtain ⟨_,_,_,_,hN,_⟩ := cap_split hb h (by omega) hc he
  have hf := hb.off 0 1 (m+2) (2*s) (by omega) (by omega)
  obtain ⟨hh,hv⟩ := (even_rigid_sharp hf (by omega) hs).mp hN
  have ha : ∀ i<m+2, b.e i 1 = 1 := by
    intro i hi
    simpa [e, strip, off] using hh i hi 0 (by omega)
  obtain ⟨hl,hu⟩ := cap_row hb hm (by omega) hc he ha
  constructor
  · intro x hx y hy
    cases y with
    | zero => rw [hl x hx]; simp [strip,e]
    | succ j =>
      have ht := hh x hx j (by omega)
      simpa [e, strip, off, Nat.one_add] using ht
  · intro x hx y hy
    cases y with
    | zero => rw [hu x hx]; simp [strip,u]
    | succ j =>
      have ht := hv x hx j (by omega)
      simpa [u, strip, off, Nat.one_add] using ht

theorem odd_rigid_sharp {b : Board} {m s : ℕ} (hb : b.Free m (2*s+1))
    (hm : m%2=0) (hw : 2 ≤ m) (hs : 4*m ≤ s+2) :
    b.ways m (2*s+1) = J m s ↔
    b.Same (strip 1) m (2*s+1) ∨ b.Same ((strip 1).turn m (2*s+1)) m (2*s+1) := by
  constructor
  · intro he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hw
    subst m
    have hg := gap_four (k+2) s (by omega)
    have hc := bound_of_gap hg (by omega)
    by_cases hu : b.marked
    · exact Or.inl (cap_rigid_sharp hb hm hs hc he hu)
    have hd : (b.turn (k+2) (2*s+1)).marked := by
      by_contra hd
      exact (hg _ le_rfl hw b _ hb (opposite ..) hu hd).ne he
    exact Or.inr ((opposite ..).flip_same
      (cap_rigid_sharp hb.turn hm hs hc ((turn_full ..).trans he) hd))
  · rintro (h|h)
    · exact h.ways.trans (odd_aligned ..)
    · exact h.ways.trans ((turn_full ..).trans (odd_aligned ..))

end Grid.Board

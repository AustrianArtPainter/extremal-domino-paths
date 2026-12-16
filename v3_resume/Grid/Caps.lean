import v3_resume.Grid.Rigidity

/-! Rigid reconstruction of the first row of an odd-height optimizer. -/
namespace Grid.Board

theorem marked_exact (b : Board) (m n : ℕ) (h : b.marked) :
    b.ways (m+2) (n+1) = b.u 0 0 * (b.off 0 1).ways (m+2) n +
    b.e 0 0 * b.e 1 0 * (b.off 2 0).ways m (n+1) := by
  unfold marked at h
  rw [first, first (b.off 1 0), Nat.mul_add, ← Nat.mul_assoc (b.e 0 0),
    ← Nat.mul_assoc (b.e 0 0), off_e, off_u, off_off, Nat.add_comm _ (b.u 0 0 * _)]
  simp [h]

theorem J_pos (m s : ℕ) : 0 < J m s := (F_pos ..).trans_le (F_le_J ..)

def OddBound (m s : ℕ) : Prop :=
  ∀ i ≤ m, ∀ a : Board, a.Free i (2*s+1) → a.ways i (2*s+1) ≤ J i s

variable {b d : Board} {m s : ℕ}

theorem marked_split (hb : b.Free (m+2) (2*s+1)) (h : b.marked) (hs : 4*(m+2) ≤ s+2)
    (hc : ∀ a : Board, a.Free m (2*s+1) → a.ways m (2*s+1) ≤ J m s) :
    b.ways (m+2) (2*s+1) ≤ J (m+2) s := by
  rw [J_step]
  refine le_trans (b.second_bound (m+1) (2*s) h) ?_
  rw [ite_eq_left (show 1 ≤ m+1 by omega), Nat.add_sub_cancel]
  exact Nat.add_le_add ((hb.off 0 1 (m+2) (2*s) (by omega) (by omega)).long_even hs)
    (hc _ (hb.off _ _ _ _ (by omega) (by omega)))

theorem cap_split (hb : b.Free (m+2) (2*s+1)) (h : b.marked) (hs : 4*(m+2) ≤ s+2)
    (hc : OddBound (m+2) s) (he : b.ways (m+2) (2*s+1) = J (m+2) s) :
    b.e 0 0 = 1 ∧ b.e 1 0 = 1 ∧ b.u 0 0 = 1 ∧ b.u 1 0 = 0 ∧
    (b.off 0 1).ways (m+2) (2*s) = F (m+2) s ∧ (b.off 2 0).ways m (2*s+1) = J m s := by
  have hN := (hb.off 0 1 (m+2) (2*s) (by omega) (by omega)).long_even hs
  have hE := hc m (by omega) (b.off 2 0) (hb.off _ _ _ _ (by omega) (by omega))
  rw [b.marked_exact m (2*s) h, J_step] at he
  have h1 := b.e_le 0 0
  have h2 := b.e_le 1 0
  have h0 := b.u_le 0 0
  have h3 : b.e 0 0 * b.e 1 0 ≤ 1 := (bit_mul _ h1).trans h2
  have h4 := bit_mul ((b.off 0 1).ways (m+2) (2*s)) h0
  have h5 := bit_mul ((b.off 2 0).ways m (2*s+1)) h3
  have hu : b.u 0 0 = 1 := by
    by_contra hu
    rw [show b.u 0 0 = 0 by omega, Nat.zero_mul] at he
    have := F_pos (m+2) s
    omega
  have ha : b.e 0 0 * b.e 1 0 = 1 := by
    by_contra ha
    rw [show b.e 0 0 * b.e 1 0 = 0 by omega, Nat.zero_mul] at he
    have := J_pos m s
    omega
  have hl := Nat.eq_one_of_mul_eq_one_right ha
  have hr := Nat.eq_one_of_mul_eq_one_left ha
  unfold marked at h
  rw [hl, Nat.one_mul] at h
  exact ⟨hl,hr,hu,h,by omega,by omega⟩

theorem cap_mark (hb : b.Free (m+1) (2*s+1)) (hs : 2*(m+1) ≤ s)
    (he : b.ways (m+1) (2*s+1) = J (m+1) s) (hh : b.e 0 1 = 1) :
    b.marked := by
  by_contra h
  have hx := b.first_NN hb h
  rw [hh, Nat.mul_one] at hx
  rw [first, hx, Nat.zero_mul, Nat.add_zero] at he
  have hu := (hb.off 1 0 m (2*s+1) (by omega) (by omega)).rough_odd
  have ha := bit_mul ((b.off 1 0).ways m (2*s+1)) (b.e_le 0 0)
  have hq := S_six_fifths m s (by omega)
  have hr := F_triple (m+1) s (by omega) hs
  rw [Nat.add_sub_cancel] at hr
  have := F_pos m s
  have := F_le_J (m+1) s
  omega

theorem cap_row {b : Board} {m s : ℕ} (hb : b.Free m (2*s+1)) (hm : m%2=0) (hs : 4*m ≤ s+2)
    (hc : OddBound m s) (he : b.ways m (2*s+1) = J m s) (hh : ∀ i < m, b.e i 1 = 1) :
    (∀ i < m, b.e i 0 = 1) ∧ (∀ i ≤ m, b.u i 0 = (decide (i%2=0)).toNat) := by
  match m with
  | 0 =>
    simp only [J_zero] at he
    exact ⟨by omega, fun i hi => by
      have := thin_full b _ he 0 (by omega)
      simpa [show i=0 by omega] using this⟩
  | 1 => omega
  | m+2 =>
    have ha := cap_mark hb (by omega) he (hh 0 (by omega))
    obtain ⟨h0,h1,u0,u1,_,hr⟩ := cap_split hb ha hs hc he
    have hb' := hb.off 2 0 m (2*s+1) (by omega) (by omega)
    have ht : ∀ i<m, (b.off 2 0).e i 1 = 1 := by
      intro i hi
      exact hh (2+i) (by omega)
    have hc' : OddBound m s := fun i hi => hc i (by omega)
    obtain ⟨hl,hu⟩ := cap_row hb' (by omega) (by omega) hc' hr ht
    constructor
    · rintro (_|_|i) hi
      · exact h0
      · exact h1
      · simpa only [off_e, Nat.add_zero, Nat.add_comm 2 i] using hl i (by omega)
    · rintro (_|_|i) hi
      · exact u0
      · exact u1
      · simpa only [off_u, Nat.add_zero, Nat.add_comm 2 i, show (i+2)%2=i%2 by omega] using
          hu i (by omega)
termination_by m

theorem cap_rigid (hb : b.Free (m+2) (2*s+1)) (hm : (m+2)%2=0) (hs : 4*(m+2) ≤ s+1)
    (hc : OddBound (m+2) s) (he : b.ways (m+2) (2*s+1) = J (m+2) s) (h : b.marked) :
    b.Same (strip 1) (m+2) (2*s+1) := by
  obtain ⟨_,_,_,_,hN,_⟩ := cap_split hb h (by omega) hc he
  have hf := hb.off 0 1 (m+2) (2*s) (by omega) (by omega)
  obtain ⟨hh,hv⟩ := (even_rigid hf (by omega) hs).mp hN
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

end Grid.Board

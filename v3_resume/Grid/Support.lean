import v3_resume.Grid.Layout

/-! Every open edge of a domino tiling lies on a complete path.
This permits comparison of tilings as path families, even if many
different general subgraphs have the same family. -/
namespace Grid.Board

variable {b d : Board} {m n : ℕ}

theorem Tiling.pos (h : b.Tiling m n) (i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) :
    0 < b.ways i j := by
  induction i,j using ways.induct with
  | case1 => simp [ways]
  | case2 i ih =>
    rw [ways,(h.horiz i hi).1,Nat.mul_one]
    exact ih (by omega) hj
  | case3 j ih =>
    rw [ways,(h.vert j hj).1,Nat.mul_one]
    exact ih hi (by omega)
  | case4 i j ih jh =>
    have hc := h.cell i hi j hj
    have he := b.e_le i j
    have hu := b.u_le i j
    unfold sides at hc
    rw [ways]
    by_cases hz : b.e i (j+1) = 0
    · exact Nat.add_pos_right _ (Nat.mul_pos (jh hi (by omega)) (by omega))
    · exact Nat.add_pos_left (Nat.mul_pos (ih (by omega) hj) (by omega)) _

theorem Tiling.suffix (h : b.Tiling m n) (i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) :
    0 < (b.off i j).ways (m-i) (n-j) := by
  have hw := h.turn.pos (m-i) (n-j) (by omega) (by omega)
  rwa [turn_ways b _ _ _ _ (by omega) (by omega),Nat.sub_sub_self hi,Nat.sub_sub_self hj] at hw

theorem extend_e {x y i j : ℕ} {a : Bool} (h : Family.Has (b.words x y) a i j)
    (he : b.e x y = 1) : Family.Has (b.words (x+1) y) a i j := by
  obtain ⟨w,hw,hu⟩ := h
  exact ⟨false::w,(east_words ..).mpr ⟨he,hw⟩,Or.inl hu⟩

theorem extend_u {x y i j : ℕ} {a : Bool} (h : Family.Has (b.words x y) a i j)
    (he : b.u x y = 1) : Family.Has (b.words x (y+1)) a i j := by
  obtain ⟨w,hw,hu⟩ := h
  exact ⟨true::w,(north_words ..).mpr ⟨he,hw⟩,Or.inl hu⟩

theorem extend_has {x y i j : ℕ} {a : Bool} (h : Family.Has (b.words x y) a i j)
    (r s : ℕ) (hp : 0 < (b.off x y).ways r s) :
    Family.Has (b.words (x+r) (y+s)) a i j := by
  induction r,s using ways.induct generalizing x y with
  | case1 => exact h
  | case2 r ih =>
    rw [first_e,off_e,off_off,Nat.add_zero,Nat.add_zero] at hp
    have he0 := Nat.pos_of_mul_pos_right hp
    have he1 := b.e_le x y
    simpa [Nat.add_assoc,Nat.add_comm 1] using
      ih (extend_e h (by omega)) (Nat.pos_of_mul_pos_left hp)
  | case3 s ih =>
    rw [first_u,off_u,off_off,Nat.add_zero,Nat.add_zero] at hp
    have he0 := Nat.pos_of_mul_pos_right hp
    have hu := b.u_le x y
    simpa [Nat.add_assoc,Nat.add_comm 1] using
      ih (extend_u h (by omega)) (Nat.pos_of_mul_pos_left hp)
  | case4 r s ih jh =>
    rw [first,off_e,off_u,off_off,off_off] at hp
    simp only [Nat.add_zero] at hp
    have hsplit {a b : ℕ} (h : 0 < a+b) : 0<a ∨ 0<b := by omega
    rcases hsplit hp with he|hu
    · have he0 := Nat.pos_of_mul_pos_right he
      have he1 := b.e_le x y
      simpa [Nat.add_assoc,Nat.add_comm 1] using
        ih (extend_e h (by omega)) (Nat.pos_of_mul_pos_left he)
    · have hu0 := Nat.pos_of_mul_pos_right hu
      have hu1 := b.u_le x y
      simpa [Nat.add_assoc,Nat.add_comm 1] using
        jh (extend_u h (by omega)) (Nat.pos_of_mul_pos_left hu)

theorem Tiling.all_e (h : b.Tiling m n) (i j : ℕ) (hi : i < m) (hj : j ≤ n)
    (he : b.e i j = 1) : Family.Has (b.words m n) false i j := by
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (b.words i j).card by
    rw [card_words]; exact h.pos _ _ hi.le hj)
  obtain ⟨hx,hy,_⟩ := (mem_words ..).mp hw
  have ha : Family.Has (b.words (i+1) j) false i j :=
    ⟨false::w,(east_words ..).mpr ⟨he,hw⟩,Or.inr ⟨rfl,hx,hy⟩⟩
  simpa [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj] using
    extend_has ha _ _ (h.suffix _ _ hi hj)

theorem Tiling.all_u (h : b.Tiling m n) (i j : ℕ) (hi : i ≤ m) (hj : j < n)
    (hu : b.u i j = 1) : Family.Has (b.words m n) true i j := by
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (b.words i j).card by
    rw [card_words]; exact h.pos _ _ hi hj.le)
  obtain ⟨hx,hy,_⟩ := (mem_words ..).mp hw
  have ha : Family.Has (b.words i (j+1)) true i j :=
    ⟨true::w,(north_words ..).mpr ⟨hu,hw⟩,Or.inr ⟨rfl,hx,hy⟩⟩
  simpa [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj] using
    extend_has ha _ _ (h.suffix _ _ hi hj)

theorem Tiling.words_eq (hb : b.Tiling m n) (hd : d.Tiling m n) :
    b.words m n = d.words m n ↔ b.Same d m n := by
  refine ⟨fun he => ⟨?_,?_⟩,fun h => words_congr h.1 h.2⟩
  · intro i hi j hj
    have h1 : b.e i j = 1 → d.e i j = 1 := fun h =>
      contains_edges d m n (he ▸ hb.all_e i j hi hj h : Family.Has (d.words m n) false i j)
    have h2 : d.e i j = 1 → b.e i j = 1 := fun h =>
      contains_edges b m n (he.symm ▸ hd.all_e i j hi hj h : Family.Has (b.words m n) false i j)
    have := b.e_le i j
    have := d.e_le i j
    omega
  · intro i hi j hj
    have h1 : b.u i j = 1 → d.u i j = 1 := fun h =>
      contains_edges d m n (he ▸ hb.all_u i j hi hj h : Family.Has (d.words m n) true i j)
    have h2 : d.u i j = 1 → b.u i j = 1 := fun h =>
      contains_edges b m n (he.symm ▸ hd.all_u i j hi hj h : Family.Has (b.words m n) true i j)
    have := b.u_le i j
    have := d.u_le i j
    omega

end Grid.Board

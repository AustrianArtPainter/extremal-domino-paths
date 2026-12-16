import v3_resume.Grid.Alive

/-! A potential modulo two, computed from arbitrary prefixes. The sum of
the discrepancies around each cell has odd parity. -/
set_option warningAsError true
namespace Grid.Board
variable {b : Board} {m n i j : ℕ}

noncomputable def color (b : Board) (i j : ℕ) : ℕ := by
  classical
  exact if h : (b.words i j).Nonempty then Walk.area h.choose % 2 else 0

theorem color_eq (hb : b.Back m n i j) (he : b.AllEven m n) {w : Walk}
    (hw : w ∈ b.words i j) : b.color i j = Walk.area w % 2 := by
  have hn : (b.words i j).Nonempty := ⟨w,hw⟩
  rw [color,dite_eq_left hn]
  exact hb.same_parity he hn.choose_spec hw

def compatible (c : ℕ → ℕ → ℕ) : Board :=
  ⟨fun i j => decide ((c i j + j) % 2 = c (i+1) j % 2),
   fun i j => decide (c i j % 2 = c i (j+1) % 2)⟩

theorem add_compatible (hs : b.Supported m n) (he : b.AllEven m n) :
    b.Adds (compatible b.color) := by
  constructor
  · intro i j e
    obtain ⟨⟨⟨w,hw⟩,hp⟩,_,hq⟩ := hs.east i j e
    have hw' := (east_words ..).mpr ⟨e,hw⟩
    have hy := ((mem_words ..).mp hw).2.1
    simp [Board.e,compatible,color_eq hp he hw,color_eq hq he hw',Walk.area,hy]
  · intro i j u
    obtain ⟨⟨⟨w,hw⟩,hp⟩,_,hq⟩ := hs.north i j u
    have hw' := (north_words ..).mpr ⟨u,hw⟩
    simp [Board.u,compatible,color_eq hp he hw,color_eq hq he hw',Walk.area]

theorem cell_odd (c : ℕ → ℕ → ℕ) (i j : ℕ) :
    (compatible c).sides i j = 1 ∨ (compatible c).sides i j = 3 := by
  have bit (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
    by_cases h : p <;> simp [h]
  simp only [sides,e,u,compatible,bit]
  split_ifs <;> omega

theorem compatible_free (c : ℕ → ℕ → ℕ) (m n : ℕ) : (compatible c).Free m n := by
  intro i _ j _
  have := cell_odd c i j
  omega

theorem compatible_tiling (hf : b.Free m n) (hs : b.Supported m n)
    (he : b.AllEven m n) (hc : b.Closed m n) (hp : Even (m*n)) (hn : 0<n) :
    (compatible b.color).Tiling m n := by
  have ha := add_compatible hs he
  obtain ⟨south,east⟩ := outsideSE hf hs he hc
  obtain ⟨west,north⟩ := outsideSE hf.swap hs.swap (he.swap hp) hc.swap
  have hv : ∀ j<n, b.u 0 j = 1 ∧ b.u m j=1 := fun j h => ⟨west j h,east j h⟩
  have all := every_point hf hs hc hn hv
  refine ⟨fun i h => ⟨ha.east _ _ (south i h),ha.east _ _ (north i h)⟩,
          fun j h => ⟨ha.north _ _ (west j h),ha.north _ _ (east j h)⟩,?_⟩
  intro i hi j hj
  have h1 := (all i j hi.le hj.le).outgoing hi
  have h2 := (all _ _ hi hj).incoming
  have a := h1.imp (ha.east _ _) (ha.north _ _)
  have d := h2.imp (ha.east _ _) (ha.north _ _)
  apply (cell_odd ..).resolve_left
  unfold sides
  omega

theorem recover_tiling (hf : b.Free m n) (hs : b.Supported m n)
    (he : b.AllEven m n) (hc : b.Closed m n) (hp : Even (m*n)) (hn : 0<n) :
    b.Tiling m n := by
  have ht := compatible_tiling hf hs he hc hp hn
  have ha := add_compatible hs he
  have E (i : ℕ) (hi : i<m) (j : ℕ) (hj : j≤n) :
      b.e i j = (compatible b.color).e i j := by
    have f := ha.east i j
    have g : (compatible b.color).e i j = 1 → b.e i j = 1 :=
      fun e => hc.edge_of_use ht.free ha (ht.all_e i j hi hj e)
    have := b.e_le i j
    have := (compatible b.color).e_le i j
    omega
  have U (i : ℕ) (hi : i≤m) (j : ℕ) (hj : j<n) :
      b.u i j = (compatible b.color).u i j := by
    have f := ha.north i j
    have g : (compatible b.color).u i j = 1 → b.u i j = 1 :=
      fun u => hc.edge_of_use ht.free ha (ht.all_u i j hi hj u)
    have := b.u_le i j
    have := (compatible b.color).u_le i j
    omega
  constructor
  · intro i hi
    rw [E i hi 0 (Nat.zero_le _),E i hi n le_rfl]
    exact ht.horiz i hi
  · intro j hj
    rw [U 0 (Nat.zero_le _) j hj,U m le_rfl j hj]
    exact ht.vert j hj
  · intro i hi j hj
    unfold sides
    rw [E i hi j hj.le,U i hi.le j hj,E i hi _ hj,U _ hi j hj]
    exact ht.cell i hi j hj

end Grid.Board

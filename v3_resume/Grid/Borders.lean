import v3_resume.Grid.Reach

/-! To add the southeast boundary to a supported graph, only its last
corner can cause a new frame. That obstruction contains a path of area one. -/
set_option warningAsError true
namespace Grid.Board
variable {b : Board} {m n i j : ℕ}

theorem Back.last_north (h : b.Back m n m j) (hj : j<n) : b.u m j = 1 := by
  cases h with
  | done => omega
  | east _ h => have := h.bound; omega
  | north e _ => exact e

theorem Back.last_even (h : b.Back m n i j) (ha : b.AllEven m n) (hi : i=m)
    {w : Walk} (hw : w ∈ b.words i j) : Walk.area w % 2 = 0 := by
  induction h generalizing w with
  | done => exact ha w hw
  | east _ h _ => have := h.bound; omega
  | north e _ ih =>
    have ht := ih hi ((north_words ..).mpr ⟨e,hw⟩)
    simpa only [Walk.area] using ht

theorem Live.south (h : b.Live m n (i+1) 0) : b.e i 0 = 1 := by
  have hc := Finset.card_pos.mpr h.1
  rw [card_words,ways] at hc
  have := Nat.pos_of_mul_pos_left hc
  have := b.e_le i 0
  omega

theorem no_detour (hs : b.Supported m n) (he : b.AllEven m n) (hi : i+1=m)
    (u : b.u i 0 = 1) (e : b.e i 1 = 1) : False := by
  obtain ⟨w,hw⟩ := (hs.north _ _ u).1.1
  have hu := (north_words ..).mpr ⟨u,hw⟩
  have hx := (east_words ..).mpr ⟨e,hu⟩
  have hj := (hs.east _ _ e).2.2.last_even he hi hx
  have hy := ((mem_words ..).mp hw).2.1
  simp only [Walk.area,Walk.y,hy,Walk.area_axis hy] at hj
  contradiction

def southeast (b : Board) (m : ℕ) : Board :=
  ⟨fun i j => if j=0 then true else b.east i j,
   fun i j => if i=m then true else b.north i j⟩

theorem southeast_adds (b : Board) (m : ℕ) : b.Adds (b.southeast m) := by
  constructor
  · intro i j e
    by_cases h : j = 0 <;> simp [Board.e,southeast,h] at e ⊢; assumption
  · intro i j e
    by_cases h : i = m <;> simp [u,southeast,h] at e ⊢; assumption

theorem Free.addSE (hf : b.Free m n) (hs : b.Supported m n) (he : b.AllEven m n) :
    (b.southeast m).Free m n := by
  intro i hi j hj
  have hn : (b.southeast m).u i j = b.u i j := by simp [u,southeast,hi.ne]
  have et : (b.southeast m).e i (j+1) = b.e i (j+1) := by simp [e,southeast]
  have a := (b.southeast m).e_le i j
  have c := (b.southeast m).u_le (i+1) j
  have f := b.e_le i (j+1)
  have g := b.u_le i j
  have h := hf i hi j hj
  unfold sides at h ⊢
  rw [hn,et]
  by_contra bad
  have ee : b.e i (j+1) = 1 := by omega
  have uu : b.u i j = 1 := by omega
  have oldN : i+1≠m → b.u (i+1) j = 1 := by
    intro hneq
    have hu : (b.southeast m).u (i+1) j = b.u (i+1) j := by simp [u,southeast,hneq]
    omega
  have oldE : j≠0 → b.e i j = 1 := by
    intro hneq
    have hue : (b.southeast m).e i j = b.e i j := by simp [e,southeast,hneq]
    omega
  by_cases im : i+1=m
  · by_cases hj0 : j=0
    · subst j
      exact no_detour hs he im uu ee
    · have hbe := oldE hj0
      have hb := (hs.east _ _ hbe).2.2
      subst m
      have := hb.last_north hj
      omega
  · have huu := oldN im
    by_cases hj0 : j = 0
    · subst j
      have := (hs.north _ _ huu).1.south
      omega
    · have := oldE hj0
      omega

theorem outsideSE (hf : b.Free m n) (hs : b.Supported m n)
    (he : b.AllEven m n) (hc : b.Closed m n) :
    (∀ i < m, b.e i 0 = 1) ∧ (∀ j < n, b.u m j = 1) := by
  let d := b.southeast m
  have hd := hf.addSE hs he
  have ha := southeast_adds b m
  have E (i : ℕ) : d.e i 0 = 1 := rfl
  have U (j : ℕ) : d.u m j = 1 := by simp [d,u,southeast]
  have pre (i : ℕ) : (d.words i 0).Nonempty := by
    induction i with
    | zero => exact ⟨[],(nil_words ..).mpr ⟨rfl,rfl⟩⟩
    | succ i ih =>
      obtain ⟨w,hw⟩ := ih
      exact ⟨_,(east_words ..).mpr ⟨E i,hw⟩⟩
  have suf (j : ℕ) (hj : j≤n) : d.Back m n m j := by
    induction hj using Nat.decreasingInduction with
    | self => exact .done
    | of_succ j _ ih => exact .north (U j) ih
  constructor
  · intro i hi
    have trail (k : ℕ) (hk : k≤m) : d.Back m n k 0 := by
      induction hk using Nat.decreasingInduction with
      | self => exact suf 0 (Nat.zero_le _)
      | of_succ k _ ih => exact .east (E k) ih
    exact hc.edge_of_use hd ha ((trail _ hi).used_e (pre i) (E i))
  · intro j hj
    have trail (k : ℕ) : (d.words m k).Nonempty := by
      induction k with
      | zero => exact pre m
      | succ k ih =>
        obtain ⟨w,hw⟩ := ih
        exact ⟨_,(north_words ..).mpr ⟨U k,hw⟩⟩
    exact hc.edge_of_use hd ha ((suf _ hj).used_u (trail j) (U j))

end Grid.Board

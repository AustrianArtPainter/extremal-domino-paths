import v3_resume.Grid.Steps

/-! A direct definition of square-free families, including the case where
the four sides would be supplied by four different words. -/
namespace Grid

namespace Family

def Has (S : Family) (a : Bool) (x y : ℕ) : Prop :=
  ∃ w ∈ S, Walk.Uses w a x y

def Eligible (S : Family) (m n : ℕ) : Prop :=
  (∀ w ∈ S, Walk.x w = m ∧ Walk.y w = n) ∧
  ∀ i < m, ∀ j < n, ¬(Has S false i j ∧ Has S true i j ∧
                         Has S false i (j+1) ∧ Has S true (i+1) j)

noncomputable def graph (S : Family) : Board := by
  classical
  exact ⟨fun x y => decide (Has S false x y), fun x y => decide (Has S true x y)⟩

theorem mem_graph (S : Family) (a : Bool) (i j : ℕ) :
    (graph S).edge a i j = 1 ↔ Has S a i j := by
  classical
  cases a <;> simp [graph,Board.edge,Board.u,Board.e]

theorem graph_free {S : Family} {m n : ℕ} (h : Eligible S m n) : (graph S).Free m n := by
  intro i hi j hj
  by_contra ha
  unfold Board.sides at ha
  have h1 := (graph S).e_le i j
  have h2 := (graph S).u_le i j
  have h3 := (graph S).e_le i (j+1)
  have h4 := (graph S).u_le (i+1) j
  apply h.2 i hi j hj
  simp only [← mem_graph,Board.edge,Bool.false_eq_true,↓reduceIte]
  omega

theorem subset_graph {S : Family} {m n : ℕ} (h : Eligible S m n) :
    S ⊆ (graph S).words m n := by
  intro w hw
  rw [Board.mem_words]
  exact ⟨(h.1 w hw).1, (h.1 w hw).2, fun a i j hu =>
    (mem_graph S a i j).mpr ⟨w,hw,hu⟩⟩

theorem card_le {S : Family} {m n : ℕ} (h : Eligible S m n) :
    S.card ≤ Lambda m n := by
  have hc := Finset.card_le_card (subset_graph h)
  rw [Board.card_words] at hc
  exact hc.trans (graph_free h).le_Lambda

theorem complete {S : Family} {m n : ℕ} (h : Eligible S m n)
    (ho : S.card = Lambda m n) : S = (graph S).words m n := by
  refine Finset.eq_of_subset_of_card_le (subset_graph h) ?_
  rw [Board.card_words,ho]
  exact (graph_free h).le_Lambda

end Family

namespace Board

theorem contains_edges (b : Board) (m n : ℕ) {a : Bool} {x y : ℕ}
    (h : Family.Has (b.words m n) a x y) : b.edge a x y = 1 := by
  obtain ⟨w,hw,h⟩ := h
  exact ((mem_words ..).mp hw).2.2 a x y h

theorem Free.eligible {b : Board} {m n : ℕ} (hf : b.Free m n) :
    Family.Eligible (b.words m n) m n := by
  constructor
  · intro w hw
    exact ((mem_words ..).mp hw).imp_right And.left
  · rintro i hi j hj ⟨h1,h2,h3,h4⟩
    have hx := hf i hi j hj
    have he : b.e i j = 1 := contains_edges b m n h1
    have hu : b.u i j = 1 := contains_edges b m n h2
    have he' : b.e i (j+1) = 1 := contains_edges b m n h3
    have hu' : b.u (i+1) j = 1 := contains_edges b m n h4
    simp [sides,he,hu,he',hu'] at hx

theorem words_sub {b d : Board} {m n : ℕ}
    (hh : ∀ i < m, ∀ j ≤ n, b.e i j = 1 → d.e i j = 1)
    (hv : ∀ i ≤ m, ∀ j < n, b.u i j = 1 → d.u i j = 1) :
    b.words m n ⊆ d.words m n := by
  intro w hw
  rw [mem_words] at hw ⊢
  refine ⟨hw.1,hw.2.1,fun a i j hu => ?_⟩
  have hz := Walk.in_box hu
  rw [hw.1,hw.2.1] at hz
  have he := hw.2.2 a i j hu
  cases a <;> simp only [Bool.false_eq_true,↓reduceIte] at hz
  · exact hh i (by omega) j (by omega) he
  · exact hv i (by omega) j (by omega) he

theorem words_congr {b d : Board} {m n : ℕ}
    (hh : ∀ i < m, ∀ j ≤ n, b.e i j = d.e i j)
    (hv : ∀ i ≤ m, ∀ j < n, b.u i j = d.u i j) :
    b.words m n = d.words m n := by
  apply Finset.Subset.antisymm
  · exact words_sub (fun i hi j hj h => (hh _ hi _ hj).symm.trans h)
      (fun i hi j hj h => (hv _ hi _ hj).symm.trans h)
  · exact words_sub (fun i hi j hj h => (hh _ hi _ hj).trans h)
      (fun i hi j hj h => (hv _ hi _ hj).trans h)

end Board

noncomputable def pathMax (m n : ℕ) :=
  sSup {z : ℕ | ∃ S : Family, Family.Eligible S m n ∧ S.card = z}

theorem pathMax_eq (m n : ℕ) : pathMax m n = Lambda m n := by
  have hu : ∀ z ∈ {c : ℕ | ∃ S : Family, Family.Eligible S m n ∧ S.card = c},
      z ≤ Lambda m n := by
    rintro z ⟨S,h,rfl⟩
    exact Family.card_le h
  refine le_antisymm (csSup_le' hu) (Lambda_le fun b hb => ?_)
  rw [← Board.card_words]
  exact le_csSup ⟨_,hu⟩ ⟨_,hb.eligible,rfl⟩

theorem pathMax_attained (m n : ℕ) :
    ∃ S : Family, Family.Eligible S m n ∧ S.card = pathMax m n := by
  obtain ⟨b,hb,he⟩ := attained m n (P := fun b => b.Free m n)
    ⟨⟨fun _ _ => false, fun _ _ => false⟩, fun _ _ _ _ => by simp [Board.sides,Board.e,Board.u]⟩
  refine ⟨b.words m n, hb.eligible, ?_⟩
  rw [Board.card_words,pathMax_eq]
  exact he
end Grid

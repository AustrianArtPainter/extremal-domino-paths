import v3_resume.Grid.Color
import v3_resume.Grid.MSE

/-! Area parity is sufficient under inclusion maximality, and necessary
for any family supported on one common layout. For the original extremal
problem a maximum-cardinality witness is required. -/
set_option warningAsError true
namespace Grid
open Board
variable {S : Family} {m n : ℕ}

namespace Family

def EvenAreas (S : Family) : Prop := ∀ w ∈ S, Walk.area w % 2 = 0

def Maximal (S : Family) (m n : ℕ) : Prop :=
  Eligible S m n ∧ ∀ T : Family, Eligible T m n → S ⊆ T → T ⊆ S

theorem graph_supported (h : Eligible S m n) : (graph S).Supported m n := by
  apply supported_of_words
  intro a i j e
  obtain ⟨w,hw,hu⟩ := (mem_graph ..).mp e
  exact ⟨w,subset_graph h hw,hu⟩

theorem Maximal.full (h : Maximal S m n) : S = (graph S).words m n :=
  Finset.Subset.antisymm (subset_graph h.1)
    (h.2 _ (graph_free h.1).eligible (subset_graph h.1))

theorem Maximal.closed (h : Maximal S m n) : (graph S).Closed m n := by
  intro d hd ha
  exact Finset.Subset.trans (h.2 _ hd.eligible
    (Finset.Subset.trans (subset_graph h.1) (ha.mono m n))) (subset_graph h.1)

theorem EvenAreas.of_layout {l : Layout} (h : l.Valid m n) (hs : S ⊆ l.paths m n) :
    EvenAreas S := fun w hw => h.tiling.allEven w (hs hw)

theorem Maximal.parity (h : Maximal S m n) (hn : 0<n) (hp : Even (m*n)) :
    EvenAreas S ↔ (graph S).Tiling m n := by
  constructor
  · intro ha
    have he : (graph S).AllEven m n := fun w hw => ha w (h.full.symm ▸ hw)
    exact recover_tiling (graph_free h.1) (graph_supported h.1) he h.closed hp hn
  · intro ht w hw
    exact ht.allEven w (subset_graph h.1 hw)

theorem Maximal.layout_iff (h : Maximal S m n) (hn : 0<n) (hp : Even (m*n)) :
    EvenAreas S ↔ ∃ l : Layout, l.Valid m n ∧ S = l.paths m n := by
  constructor
  · intro he
    have ht := (h.parity hn hp).mp he
    exact ⟨_,Layout.decode_valid ht,h.full.trans (Layout.recover_paths ht).symm⟩
  · rintro ⟨l,hl,hs⟩
    exact EvenAreas.of_layout hl hs.subset

theorem Maximal.cover_iff (h : Maximal S m n) (hn : 0<n) (hp : Even (m*n)) :
    EvenAreas S ↔ ∃ l : Layout, l.Valid m n ∧ S ⊆ l.paths m n := by
  constructor
  · intro he
    obtain ⟨l,hl,hs⟩ := (h.layout_iff hn hp).mp he
    exact ⟨l,hl,hs.subset⟩
  · rintro ⟨l,hl,hs⟩
    exact EvenAreas.of_layout hl hs

end Family

theorem Best.maximal (h : Best S m n) : Family.Maximal S m n := by
  refine ⟨h.1,fun T ht hs => ?_⟩
  have hc := Family.card_le ht
  rw [← pathMax_eq,← h.2] at hc
  exact (Finset.eq_of_subset_of_card_le hs hc).symm.subset

theorem parity_criterion (hn : 0<n) (hp : Even (m*n)) :
    pathMax m n = dominoMax m n ↔
      ∃ S : Family, Best S m n ∧ Family.EvenAreas S := by
  constructor
  · intro he
    obtain ⟨l,hl,hc⟩ := domino_attained m n hp
    exact ⟨l.paths m n,⟨hl.tiling.free.eligible,hc.trans he.symm⟩,hl.tiling.allEven⟩
  · rintro ⟨S,hs,hp'⟩
    obtain ⟨l,hl,hc⟩ := (hs.maximal.layout_iff hn hp).mp hp'
    have hm := hs.2
    rw [hc,Layout.paths,card_words] at hm
    refine le_antisymm ?_ ?_
    · rw [← hm,dominoMax_eq]
      exact hl.tiling.le_D
    · rw [pathMax_eq,dominoMax_eq]
      exact D_le_Lambda m n

theorem mse_parity : MSEQuestion ↔
    ∀ m n : ℕ, 0 < m → 0 < n → Even (m*n) →
      ∃ S : Family, Best S m n ∧ Family.EvenAreas S :=
  ⟨fun h m n hm hn hp => (parity_criterion hn hp).mp (h m n hm hn hp),
    fun h m n hm hn hp => (parity_criterion hn hp).mpr (h m n hm hn hp)⟩

end Grid

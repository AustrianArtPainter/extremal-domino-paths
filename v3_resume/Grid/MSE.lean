import v3_resume.Grid.Seam
import v3_resume.Grid.Support

/-! The original extremal problem, with quantification over finite families
and single common domino layouts. The unrestricted assertion is defined
here. Only the stated size regimes have proofs. -/
namespace Grid
open Board

def MSEQuestion : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → Even (m*n) → pathMax m n = dominoMax m n

theorem mse_iff : MSEQuestion ↔ MSE5147538 := by
  simp only [MSEQuestion,MSE5147538,pathMax_eq,dominoMax_eq]

theorem domino_attained (m n : ℕ) (he : Even (m*n)) :
    ∃ l : Layout, l.Valid m n ∧ (l.paths m n).card = dominoMax m n := by
  have hex : ∃ b : Board, b.Tiling m n := by
    rcases height_cases he with hn|⟨hm,hn⟩
    · obtain ⟨s,rfl⟩ := hn
      rw [← two_mul]
      exact ⟨_,aligned_tiling m s⟩
    · have ht := strip_tiling m 1 (n/2) (Or.inr hm)
      rw [Nat.add_comm 1, ← hn] at ht
      exact ⟨_,ht⟩
  obtain ⟨b,hb,hc⟩ := attained m n hex
  refine ⟨Layout.decode b m n,Layout.decode_valid hb,?_⟩
  rw [Layout.recover_paths hb,card_words,dominoMax_eq]
  exact hc

theorem max_iff_layout (m n : ℕ) (he : Even (m*n)) :
    pathMax m n = dominoMax m n ↔
    ∀ S : Family, Family.Eligible S m n →
      ∃ l : Layout, l.Valid m n ∧ S.card ≤ (l.paths m n).card := by
  constructor
  · intro h S hs
    obtain ⟨l,hl,hc⟩ := domino_attained m n he
    refine ⟨l,hl,?_⟩
    rw [hc,← h,pathMax_eq]
    exact Family.card_le hs
  · intro h
    obtain ⟨S,hS,hc⟩ := pathMax_attained m n
    obtain ⟨l,hl,hle⟩ := h S hS
    rw [hc,Layout.paths,card_words] at hle
    have hle' := hle.trans hl.tiling.le_D
    rw [dominoMax_eq]
    refine le_antisymm hle' ?_
    rw [pathMax_eq]
    exact D_le_Lambda m n

theorem mse_long (m n : ℕ) (he : Even (m*n)) (h : 8*min m n ≤ max m n + 4) :
    pathMax m n = dominoMax m n := by
  rw [pathMax_eq,dominoMax_eq]
  exact long_rectangle m n he h

theorem mse_value (m n : ℕ) (he : Even (m*n)) (h : 8*m ≤ n+4) :
    pathMax m n = heightValue m n ∧ dominoMax m n = heightValue m n := by
  rw [pathMax_eq,dominoMax_eq]
  obtain ⟨h1,h2⟩ := tall m n he h
  exact ⟨h1.trans h2,h2⟩

def Best (S : Family) (m n : ℕ) : Prop :=
  Family.Eligible S m n ∧ S.card = pathMax m n

theorem Best.closed {S : Family} {m n : ℕ} (h : Best S m n) :
    S = (Family.graph S).words m n ∧ (Family.graph S).ways m n = Lambda m n := by
  have he := h.2.trans (pathMax_eq m n)
  have hc := Family.complete h.1 he
  exact ⟨hc, (card_words ..).symm.trans ((congrArg Finset.card hc.symm).trans he)⟩

theorem best_even (S : Family) {m s : ℕ} (hm : 1 ≤ m) (h : 4*m ≤ s+2) :
    Best S m (2*s) ↔ S = (strip 0).words m (2*s) := by
  have he := (even_value m s h).1
  constructor
  · intro hs
    obtain ⟨hS,hc⟩ := hs.closed
    have hr := (even_rigid_sharp (Family.graph_free hs.1) hm h).mp (hc.trans he)
    exact hS.trans (words_congr hr.1 hr.2)
  · rintro rfl
    exact ⟨(aligned_tiling m s).free.eligible,by rw [card_words,aligned,pathMax_eq,he]⟩

theorem best_odd (S : Family) {m s : ℕ} (hm : m%2=0) (hw : 2 ≤ m) (h : 4*m ≤ s+2) :
    Best S m (2*s+1) ↔ S = (strip 1).words m (2*s+1) ∨
      S = ((strip 1).turn m (2*s+1)).words m (2*s+1) := by
  have he := (odd_value m s hm h).1
  obtain ⟨h1,h2,_⟩ := odd_models m s hm hw (by omega)
  constructor
  · intro hs
    obtain ⟨hS,hc⟩ := hs.closed
    rcases (odd_rigid_sharp (Family.graph_free hs.1) hm hw h).mp (hc.trans he) with hr|hr
    · exact Or.inl (hS.trans (words_congr hr.1 hr.2))
    · exact Or.inr (hS.trans (words_congr hr.1 hr.2))
  · rintro (rfl|rfl)
    · exact ⟨h1.free.eligible,by rw [card_words,odd_aligned,pathMax_eq,he]⟩
    · exact ⟨h2.free.eligible,by rw [card_words,turn_full,odd_aligned,pathMax_eq,he]⟩

theorem odd_distinct (m s : ℕ) (hm : m%2=0) (hw : 2 ≤ m) (hs : 1 ≤ s) :
    (strip 1).words m (2*s+1) ≠ ((strip 1).turn m (2*s+1)).words m (2*s+1) := by
  obtain ⟨h1,h2,hne⟩ := odd_models m s hm hw hs
  exact fun he => hne ((h1.words_eq h2).mp he)

theorem best_covered (S : Family) {m n : ℕ} (hm : 1 ≤ m) (he : Even (m*n)) (h : 8*m ≤ n+4)
    (hs : Best S m n) : ∃ l : Layout, l.Valid m n ∧ S = l.paths m n := by
  suffices ∃ b : Board, b.Tiling m n ∧ S = b.words m n by
    obtain ⟨b,hb,hS⟩ := this
    exact ⟨_,Layout.decode_valid hb,hS.trans (Layout.recover_paths hb).symm⟩
  rcases height_cases he with hn|⟨hw,hn⟩
  · obtain ⟨s,rfl⟩ := hn
    rw [← two_mul] at h hs ⊢
    exact ⟨_,aligned_tiling m s,(best_even S hm (by omega)).mp hs⟩
  · obtain ⟨s,hs'⟩ : ∃ s, n=2*s+1 := ⟨n/2,hn⟩
    subst n
    obtain ⟨h1,h2,_⟩ := odd_models m s hw (by omega) (by omega)
    rcases (best_odd S hw (by omega) (by omega)).mp hs with h'|h'
    · exact ⟨_,h1,h'⟩
    · exact ⟨_,h2,h'⟩

end Grid

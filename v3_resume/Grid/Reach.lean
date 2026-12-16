import v3_resume.Grid.Area

/-! Prefix and suffix witnesses in a directed board. Back is indexed
by the point where a remaining trip to the prescribed sink begins. -/
set_option warningAsError true
namespace Grid.Board

inductive Back (b : Board) (m n : ℕ) : ℕ → ℕ → Prop
  | done : Back b m n m n
  | east {i j} : b.e i j = 1 → Back b m n (i+1) j → Back b m n i j
  | north {i j} : b.u i j = 1 → Back b m n i (j+1) → Back b m n i j

def Live (b : Board) (m n i j : ℕ) :=
  (b.words i j).Nonempty ∧ b.Back m n i j

structure Supported (b : Board) (m n : ℕ) : Prop where
  east : ∀ i j, b.e i j = 1 → b.Live m n i j ∧ b.Live m n (i+1) j
  north : ∀ i j, b.u i j = 1 → b.Live m n i j ∧ b.Live m n i (j+1)

structure Adds (b d : Board) : Prop where
  east : ∀ i j, b.e i j = 1 → d.e i j = 1
  north : ∀ i j, b.u i j = 1 → d.u i j = 1

def Closed (b : Board) (m n : ℕ) : Prop :=
  ∀ d : Board, d.Free m n → b.Adds d → d.words m n ⊆ b.words m n

variable {b d : Board} {m n i j : ℕ}

theorem Adds.mono (h : b.Adds d) (i j : ℕ) : b.words i j ⊆ d.words i j :=
  words_sub (fun x _ y _ => h.east x y) (fun x _ y _ => h.north x y)

theorem Adds.back (h : b.Adds d) (p : b.Back m n i j) : d.Back m n i j := by
  induction p with
  | done => exact .done
  | east e _ ih => exact .east (h.east _ _ e) ih
  | north e _ ih => exact .north (h.north _ _ e) ih

theorem Back.swap (h : b.Back m n i j) : b.swap.Back n m j i := by
  induction h with
  | done => exact .done
  | east e _ ih => exact .north e ih
  | north e _ ih => exact .east e ih

theorem Live.swap (h : b.Live m n i j) : b.swap.Live n m j i :=
  ⟨let ⟨w,hw⟩ := h.1; ⟨_,(word_swap b w i j).mpr hw⟩,h.2.swap⟩

theorem Supported.swap (h : b.Supported m n) : b.swap.Supported n m := by
  refine ⟨fun i j e => ?_,fun i j e => ?_⟩
  · exact (h.north j i e).imp Live.swap Live.swap
  · exact (h.east j i e).imp Live.swap Live.swap

theorem Closed.swap (h : b.Closed m n) : b.swap.Closed n m := by
  intro d hd ha w hw
  have hp : b.Adds d.swap :=
    ⟨fun i j => ha.north j i,fun i j => ha.east j i⟩
  have hw' := h d.swap hd.swap hp ((word_swap d w n m).mpr hw)
  simpa only [Walk.reflect_twice] using (word_swap b _ m n).mpr hw'

theorem Back.bound (h : b.Back m n i j) : i≤m ∧ j≤n := by
  induction h <;> omega

theorem Back.has (h : b.Back m n i j) {a : Bool} {x y : ℕ}
    (hu : Family.Has (b.words i j) a x y) : Family.Has (b.words m n) a x y := by
  induction h with
  | done => exact hu
  | east e _ ih => exact ih (extend_e hu e)
  | north e _ ih => exact ih (extend_u hu e)

theorem Back.used_e (h : b.Back m n (i+1) j) (hp : (b.words i j).Nonempty)
    (e : b.e i j = 1) : Family.Has (b.words m n) false i j := by
  obtain ⟨w,hw⟩ := hp
  obtain ⟨hx,hy,_⟩ := (mem_words ..).mp hw
  exact h.has ⟨_,(east_words ..).mpr ⟨e,hw⟩,Or.inr ⟨rfl,hx,hy⟩⟩

theorem Back.used_u (h : b.Back m n i (j+1)) (hp : (b.words i j).Nonempty)
    (e : b.u i j = 1) : Family.Has (b.words m n) true i j := by
  obtain ⟨w,hw⟩ := hp
  obtain ⟨hx,hy,_⟩ := (mem_words ..).mp hw
  exact h.has ⟨_,(north_words ..).mpr ⟨e,hw⟩,Or.inr ⟨rfl,hx,hy⟩⟩

theorem Closed.edge_of_use (h : b.Closed m n) (hd : d.Free m n) (ha : b.Adds d)
    {a : Bool} (hu : Family.Has (d.words m n) a i j) : b.edge a i j = 1 := by
  obtain ⟨w,hw,hu⟩ := hu
  exact contains_edges _ _ _ ⟨w,h d hd ha hw,hu⟩

theorem used_live {w : Walk} {a : Bool}
    (hw : b.Follows w) (he : b.Back m n (Walk.x w) (Walk.y w))
    (hu : Walk.Uses w a i j) :
    b.Live m n i j ∧ (if a then b.Live m n i (j+1) else b.Live m n (i+1) j) := by
  induction w with
  | nil => simp [Walk.Uses] at hu
  | cons c w ih =>
    obtain ⟨hw,hc⟩ := (follows_cons ..).mp hw
    have hb : b.Back m n (Walk.x w) (Walk.y w) := by
      cases c
      · exact .east hc he
      · exact .north hc he
    rcases hu with hp|⟨rfl,rfl,rfl⟩
    · exact ih hw hb hp
    · have hw' := (mem_words b _ _ w).mpr ⟨rfl,rfl,hw⟩
      refine ⟨⟨⟨w,hw'⟩,hb⟩,?_⟩
      cases c
      · exact ⟨⟨_,(east_words ..).mpr ⟨hc,hw'⟩⟩,he⟩
      · exact ⟨⟨_,(north_words ..).mpr ⟨hc,hw'⟩⟩,he⟩

theorem supported_of_words
    (h : ∀ a i j, b.edge a i j = 1 → Family.Has (b.words m n) a i j) :
    b.Supported m n := by
  have aux (a : Bool) (i j : ℕ) (e : b.edge a i j = 1) :
      b.Live m n i j ∧ (if a then b.Live m n i (j+1) else b.Live m n (i+1) j) := by
    obtain ⟨w,hw,hu⟩ := h a i j e
    obtain ⟨rfl,rfl,hf⟩ := (mem_words ..).mp hw
    exact used_live hf .done hu
  exact ⟨aux false,aux true⟩

theorem Back.same_parity (h : b.Back m n i j) (he : b.AllEven m n) {w v : Walk}
    (hw : w ∈ b.words i j) (hv : v ∈ b.words i j) :
    Walk.area w % 2 = Walk.area v % 2 := by
  induction h generalizing w v with
  | done => rw [he w hw,he v hv]
  | east e _ ih =>
    have hh := ih ((east_words ..).mpr ⟨e,hw⟩) ((east_words ..).mpr ⟨e,hv⟩)
    rw [Walk.area,Walk.area,((mem_words ..).mp hw).2.1,((mem_words ..).mp hv).2.1] at hh
    omega
  | north e _ ih =>
    have hh := ih ((north_words ..).mpr ⟨e,hw⟩) ((north_words ..).mpr ⟨e,hv⟩)
    simpa only [Walk.area] using hh

end Grid.Board

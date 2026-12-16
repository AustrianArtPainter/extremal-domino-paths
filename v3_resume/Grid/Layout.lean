import v3_resume.Grid.Paths
import v3_resume.Grid.Rigidity

/-! A layout places actual pairs of cells, specified by the coordinates
of the first cell and an orientation. The two occupancy flags are counted
separately, so a horizontal and a vertical start at one cell would overlap. -/
namespace Grid

structure Layout where
  across : ℕ → ℕ → Bool
  along : ℕ → ℕ → Bool

namespace Layout

def fromLeft (l : Layout) : ℕ → ℕ → Bool
  | 0, _ => false
  | x+1, y => l.across x y

def fromBelow (l : Layout) : ℕ → ℕ → Bool
  | _, 0 => false
  | x, y+1 => l.along x y

def covers (l : Layout) (x y : ℕ) :=
  (l.across x y).toNat + (l.along x y).toNat +
  (l.fromLeft x y).toNat + (l.fromBelow x y).toNat

structure Valid (l : Layout) (m n : ℕ) : Prop where
  h : ∀ i j, l.across i j = true → i+1<m ∧ j<n
  v : ∀ i j, l.along i j = true → i<m ∧ j+1<n
  exactCover : ∀ i < m, ∀ j < n, l.covers i j = 1

/-- A unit segment is available precisely when no pair straddles it. -/
def boundary (l : Layout) : Board :=
  ⟨fun x y => !(l.fromBelow x y), fun x y => !(l.fromLeft x y)⟩

def paths (l : Layout) (m n : ℕ) : Family := l.boundary.words m n

theorem complement (l : Layout) (x y : ℕ) :
    l.covers x y + l.boundary.sides x y = 4 := by
  change (l.across x y).toNat + (l.along x y).toNat + (l.fromLeft x y).toNat +
    (l.fromBelow x y).toNat + ((!l.fromBelow x y).toNat + (!l.fromLeft x y).toNat +
      (!l.along x y).toNat + (!l.across x y).toNat) = 4
  cases l.across x y <;> cases l.along x y <;> cases l.fromLeft x y <;>
    cases l.fromBelow x y <;> rfl

theorem Valid.tiling {l : Layout} {m n : ℕ} (h : l.Valid m n) : l.boundary.Tiling m n := by
  constructor
  · intro x _
    refine ⟨rfl, ?_⟩
    cases n with
    | zero => rfl
    | succ n =>
      have hu : l.along x n = false := by
        apply Bool.eq_false_iff.mpr
        intro hg
        have := h.v x n hg
        omega
      simp [Board.e,boundary,fromBelow,hu]
  · intro y _
    refine ⟨rfl,?_⟩
    cases m with
    | zero => rfl
    | succ m =>
      have hu : l.across m y = false := by
        apply Bool.eq_false_iff.mpr
        intro hg
        have := h.h m y hg
        omega
      simp [Board.u,boundary,fromLeft,hu]
  · intro x hx y hy
    have := l.complement x y
    have := h.exactCover x hx y hy
    omega

def decode (b : Board) (m n : ℕ) : Layout :=
  ⟨fun i j => decide (i+1<m ∧ j<n) && !(b.north (i+1) j),
   fun i j => decide (i<m ∧ j+1<n) && !(b.east i (j+1))⟩

theorem recover {b : Board} {m n : ℕ} (hb : b.Tiling m n) :
    (decode b m n).boundary.Same b m n := by
  constructor
  · intro x hx y hy
    cases y with
    | zero => exact (hb.horiz x hx).1.symm
    | succ y =>
      rcases Nat.eq_or_lt_of_le hy with he|hlt
      · have hv : b.e x (y+1)=1 := he.symm ▸ (hb.horiz x hx).2
        rw [hv]
        subst n
        simp [Board.e,boundary,decode,fromBelow]
      · simp [Board.e,boundary,decode,fromBelow,hx,hlt]
  · intro x hx y hy
    cases x with
    | zero => exact (hb.vert y hy).1.symm
    | succ x =>
      rcases Nat.eq_or_lt_of_le hx with he|hlt
      · have hv : b.u (x+1) y=1 := he.symm ▸ (hb.vert y hy).2
        rw [hv]
        subst m
        simp [Board.u,boundary,decode,fromLeft]
      · simp [Board.u,boundary,decode,fromLeft,hy,hlt]

theorem decode_valid {b : Board} {m n : ℕ} (hb : b.Tiling m n) :
    (decode b m n).Valid m n := by
  constructor
  · intro i j h
    simp [decode] at h
    exact h.1
  · intro i j h
    simp [decode] at h
    exact h.1
  · intro i hi j hj
    have h := (decode b m n).complement i j
    obtain ⟨hh,hv⟩ := recover hb
    rw [Board.sides,hh i hi j hj.le,hv i hi.le j hj,hh i hi (j+1) hj,hv (i+1) hi j hj] at h
    have := hb.cell i hi j hj
    unfold Board.sides at this
    omega

theorem recover_paths {b : Board} {m n : ℕ} (hb : b.Tiling m n) :
    (decode b m n).paths m n = b.words m n :=
  Board.words_congr (recover hb).1 (recover hb).2

theorem decode_back {l : Layout} {m n : ℕ} (hl : l.Valid m n) :
    decode l.boundary m n = l := by
  cases l with
  | mk a b =>
    simp only [decode,boundary,fromLeft,fromBelow,Bool.not_not]
    congr 1
    · funext i j
      cases he : a i j with
      | false => simp
      | true =>
        obtain ⟨hx,hy⟩ := hl.h i j he
        simp [hx,hy]
    · funext i j
      cases he : b i j with
      | false => simp
      | true =>
        obtain ⟨hx,hy⟩ := hl.v i j he
        simp [hx,hy]

end Layout

noncomputable def dominoMax (m n : ℕ) :=
  sSup {z : ℕ | ∃ l : Layout, l.Valid m n ∧ (l.paths m n).card = z}

theorem dominoMax_eq (m n : ℕ) : dominoMax m n = D m n := by
  have hu : ∀ z ∈ {c : ℕ | ∃ l : Layout, l.Valid m n ∧ (l.paths m n).card = c},
      z ≤ D m n := by
    rintro z ⟨l,h,rfl⟩
    rw [Layout.paths,Board.card_words]
    exact h.tiling.le_D
  refine le_antisymm (csSup_le' hu) (D_le fun b hb => ?_)
  refine le_csSup ⟨_,hu⟩ ⟨Layout.decode b m n,Layout.decode_valid hb,?_⟩
  rw [Layout.recover_paths hb,Board.card_words]

end Grid

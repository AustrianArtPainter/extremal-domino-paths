import v3_resume.Grid.Liu

/-! The rectangular claim in the KIT notes. Quantify over actual
uniform coverings, so that impossible orientations are never candidates. -/
set_option warningAsError true
namespace Grid
open Board

def Layout.Uniform (l : Layout) : Prop :=
  (∀ x y, l.across x y = false) ∨ (∀ x y, l.along x y = false)

def KitQuestion : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → Even (m*n) →
    ∃ l : Layout, l.Valid m n ∧ l.Uniform ∧ (l.paths m n).card = dominoMax m n

theorem allU_same {m n : ℕ} {b d : Board} (hb : b.Tiling m n) (hd : d.Tiling m n)
    (hu : ∀ x ≤ m, ∀ y < n, b.u x y = d.u x y) : b.Same d m n := by
  refine ⟨?_,hu⟩
  intro x hx y hy
  induction y with
  | zero => exact (hb.horiz _ hx).1.trans (hd.horiz _ hx).1.symm
  | succ y ih =>
    have h := ih (by omega)
    have a := hb.cell x hx y hy
    have c := hd.cell x hx y hy
    unfold sides at a c
    rw [h, hu x hx.le y hy, hu (x+1) hx y hy] at a
    omega

theorem uniform_square (k : ℕ) (l : Layout) (hl : l.Valid (2*k) (2*k)) (hu : l.Uniform) :
    nSquare k l = (3*k).choose k := by
  rw [nSquare,Layout.paths,card_words]
  have h := hl.tiling
  rcases hu with v | u
  · apply Eq.trans _ (aligned_square k).1
    apply Same.ways
    apply allU_same h (aligned_tiling _ _)
    intro x _ y _
    cases x <;> simp [Board.u,Layout.boundary,Layout.fromLeft,strip,v]
  · rw [← ways_swap]
    apply Eq.trans _ (aligned_square k).1
    apply Same.ways
    apply allU_same h.swap (aligned_tiling _ _)
    intro x _ y _
    cases x <;> simp [Board.u,Board.swap,Layout.boundary,Layout.fromBelow,strip,u]

theorem kit_strict (k : ℕ) (hk : 6 ≤ k) :
    (twoBand k).Valid (2*k) (2*k) ∧
    ∀ l : Layout, l.Valid (2*k) (2*k) → l.Uniform → nSquare k l < nSquare k (twoBand k) := by
  have A := liu_counterexamples k hk
  refine ⟨A.1, fun l hl hu => ?_⟩
  rw [uniform_square k l hl hu, ← (aligned_layouts k).2.2.2.2.1]
  exact A.2.2.1

theorem kit_false : ¬KitQuestion := by
  intro h
  obtain ⟨l,hl,hu,he⟩ := h 12 12 (by decide) (by decide) ⟨72,rfl⟩
  have hh := liu_strict 6 le_rfl
  exact hh.ne ((uniform_square 6 l hl hu).symm.trans he)

end Grid

import v3_resume.Grid.Branches

/-! Keep two coordinates for the same rectangle. Restricting one end leaves
the board at the opposite end unchanged, including any unused exterior data. -/
namespace Grid.Board

structure Opposite (b d : Board) (m n : ℕ) : Prop where
  e : ∀ i j x y, i+x+1=m → j+y=n → b.e i j = d.e x y
  u : ∀ i j x y, i+x=m → j+y+1=n → b.u i j = d.u x y

variable {b d : Board} {m n : ℕ}

theorem opposite (b : Board) (m n : ℕ) : b.Opposite (b.turn m n) m n := by
  constructor
  · intro i j x y hi hj
    simp only [Board.e, turn, show m-1-x=i by omega, show n-y=j by omega]
  · intro i j x y hi hj
    simp only [Board.u, turn, show m-x=i by omega, show n-1-y=j by omega]

theorem Opposite.symm (h : b.Opposite d m n) : d.Opposite b m n := by
  constructor
  · intro i j x y hi hj
    exact (h.e x y i j (by omega) (by omega)).symm
  · intro i j x y hi hj
    exact (h.u x y i j (by omega) (by omega)).symm

theorem Opposite.ways_eq (h : b.Opposite d m n) : b.ways m n = d.ways m n := by
  rw [← d.turn_full m n]
  apply ways_congr
  · intro x hx y hy
    exact h.e x y (m-1-x) (n-y) (by omega) (by omega)
  · intro x hx y hy
    exact h.u x y (m-x) (n-1-y) (by omega) (by omega)

theorem Opposite.restrict (h : b.Opposite d m n) (i j a c : ℕ) (hx : i+a=m) (hy : j+c=n) :
    (b.off i j).Opposite d a c := by
  constructor
  · intro v w x y hi hj
    exact h.e (i+v) (j+w) x y (by omega) (by omega)
  · intro v w x y hi hj
    exact h.u (i+v) (j+w) x y (by omega) (by omega)

theorem Free.shrink (h : b.Free m n) {a c : ℕ} (hx : a ≤ m) (hy : c ≤ n) : b.Free a c :=
  fun x i y j => h x (i.trans_le hx) y (j.trans_le hy)

end Grid.Board

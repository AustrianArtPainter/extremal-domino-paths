import v3_resume.Grid.Rigidity
open Grid

example (m n : ℕ) (hn : Even n) (h : 8*m ≤ n+4) :
    Lambda m n = D m n ∧ D m n = (m+n/2).choose m := even_long m n hn h

example (m s : ℕ) (hm : 0 < m) (hs : 4*m ≤ s+1)
    (b : Board) (hb : b.Free m (2*s)) :
    b.ways m (2*s) = Lambda m (2*s) ↔ b.Same (strip 0) m (2*s) := by
  rw [(even_value m s (by omega)).1, Board.even_rigid hb hm hs]

#print axioms Grid.even_long
#print axioms Grid.even_value
#print axioms Grid.Board.even_rigid
#print axioms Grid.Board.all_standard
#print axioms Grid.Board.compare_ends
#print axioms Grid.Board.front_tight
#print axioms Grid.Board.pay_super
#print axioms Grid.Board.marked_strict
#print axioms Grid.Board.Free.long_even
#print axioms Grid.Board.rough
#print axioms Grid.Board.Opposite.ways_eq
#print axioms Grid.R_second_strict
#print axioms Grid.C_pascal
#print axioms Grid.aligned_le

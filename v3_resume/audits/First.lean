import v3_resume.Grid.Threshold
import v3_resume.Grid.Wedge

open Grid
example (k : ℕ) (hk : 6 ≤ k) : (3*k).choose k < D (2*k) (2*k) :=
  square_strict k hk
example : ¬ LiuHypothesis := not_Liu
example (k : ℕ) : (∑ j ∈ Finset.range (k+1), ((2*k-j).choose j)^2) ≤ D (2*k) (2*k) := by
  simpa [collision, show 2*k/2=k by omega] using collision_le k

#print axioms Grid.square_strict
#print axioms Grid.square_witness
#print axioms Grid.aligned_square
#print axioms Grid.not_Liu
#print axioms Grid.witness12
#print axioms Grid.two_rows
#print axioms Grid.odd_aligned
#print axioms Grid.odd_le
#print axioms Grid.aligned_le
#print axioms Grid.Board.square_cut
#print axioms Grid.D_le_Lambda
#print axioms Grid.collision_le
#print axioms Grid.wedge_tiling

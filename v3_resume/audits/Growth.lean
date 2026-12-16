import v3_resume.Grid.Growth

open Grid Asymptotics Filter
example :
    (fun k : ℕ => (D (2*k) (2*k) : ℝ)) =Θ[atTop]
    (fun k : ℕ => ((1+Real.sqrt 5)/2) ^ (4*k) / Real.sqrt (k:ℝ)) :=
  square_growth
#print axioms Grid.square_growth
#print axioms Grid.square_bounds
#print axioms Grid.square_upper
#print axioms Grid.Heat.square_bound
#print axioms Grid.Heat.even_decay
#print axioms Grid.Heat.nash
#print axioms Grid.Heat.gradient
#print axioms Grid.Heat.decay
#print axioms Grid.Heat.mass_le
#print axioms Grid.Heat.mid_cut
#print axioms Grid.collision_lower_explicit
#print axioms Grid.collision_lower
#print axioms Grid.collision_le
#print axioms Grid.wedge_tiling

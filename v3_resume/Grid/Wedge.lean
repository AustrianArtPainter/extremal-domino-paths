import v3_resume.Grid.Cut
import v3_resume.Grid.Strips
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A lower bound by matching two halves across an antidiagonal.
The numerical collision sum is classical (OEIS A051286, A188648). -/
namespace Grid
open Board Finset

/-- Partition into 2 by 2 blocks. Below the block diagonal use vertical dominoes,
on the far side use horizontal dominoes. -/
def wedge (k : ℕ) : Board :=
  ⟨fun i j => decide (j%2 = 0 ∨ k ≤ i/2+j/2),
   fun i j => decide (i%2 = 0 ∨ i/2+j/2 < k)⟩

theorem wedge_tiling (k : ℕ) : (wedge k).Tiling (2*k) (2*k) := by
  constructor
  · intro i _
    simp [wedge, e]
  · intro j _
    simp [wedge, u]
  · intro i _ j _
    simp only [sides, e, u, wedge, bit_decide]
    split_ifs <;> omega

theorem near_wedge (k i j : ℕ) (h : i+j ≤ 2*k) :
    (wedge k).ways i j = (strip 0).ways i j := by
  apply ways_congr
  · intro x hx y hy
    simp only [e, wedge, strip, bit_decide]
    split_ifs <;> omega
  · intro x hx y hy
    simp only [u, wedge, strip, bit_decide]
    split_ifs <;> omega

theorem far_wedge (k i j : ℕ) (h : i+j = k) :
    ((wedge k).turn (2*k) (2*k)).ways (2*i) (2*j) =
      (strip 0).swap.ways (2*i) (2*j) := by
  apply ways_congr
  · intro x hx y hy
    simp only [e, turn, wedge, swap, strip, bit_decide]
    split_ifs <;> omega
  · intro x hx y hy
    simp only [u, turn, wedge, swap, strip, bit_decide]
    split_ifs <;> omega

/-- A051286(n), including the short compositions. -/
def collision (n : ℕ) := ∑ j ∈ range (n/2+1), ((n-j).choose j)^2

theorem collision_le (k : ℕ) : collision (2*k) ≤ D (2*k) (2*k) := by
  apply le_trans _ (wedge_tiling k).le_D
  rw [square_cut, ← sum_range_reflect]
  let f := fun i => (wedge k).ways (2*k-i) i *
      ((wedge k).turn (2*k) (2*k)).ways i (2*k-i)
  calc
    collision (2*k) = ∑ j ∈ range (2*k/2+1), f (2*j) := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      dsimp only [f]
      rw [show 2*k-2*j = 2*(k-j) by omega, near_wedge _ _ _ (by omega),
        far_wedge _ _ _ (by omega), ways_swap, aligned, F,
        show 2*(k-j)+j = 2*k-j by omega, sq]
    _ ≤ ∑ i ∈ range (2*k+1), f i := by
      rw [← evens]
      apply sum_le_sum
      intro i _
      split <;> simp
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      dsimp only [f]
      rw [show 2*k+1-1-i = 2*k-i by omega, show 2*k-(2*k-i) = i by omega]
end Grid

import v3_resume.Grid.Core

namespace Grid
open Finset

/-- Reindex the two contributions to each point of the next diagonal.
Endpoints have only one predecessor. -/
theorem gather {α : Type*} [AddCommMonoid α] (t : ℕ) (v a c : ℕ → α)
    (hl : v 0 = a 0) (hr : v (t+1) = c t)
    (hm : ∀ i < t, v (i+1) = c i + a (i+1)) :
    (∑ i ∈ range (t+2), v i) = ∑ i ∈ range (t+1), (a i + c i) := by
  rw [sum_range_succ, hr, sum_range_succ' v, hl, sum_congr rfl
    (show ∀ i ∈ range t, v (i+1) = c i + a (i+1) from fun i hi => hm i (mem_range.mp hi)),
    sum_add_distrib, sum_add_distrib, sum_range_succ' a, sum_range_succ c]
  ac_rfl

namespace Board

@[simp] theorem off_e (b : Board) (i j x y : ℕ) :
    (b.off i j).e x y = b.e (i+x) (j+y) := rfl
@[simp] theorem off_u (b : Board) (i j x y : ℕ) :
    (b.off i j).u x y = b.u (i+x) (j+y) := rfl
@[simp] theorem off_zero (b : Board) : b.off 0 0 = b := by
  simp [off]
@[simp] theorem off_off (b : Board) (x y i j : ℕ) :
    (b.off x y).off i j = b.off (x+i) (y+j) := by
  simp [off, Nat.add_assoc]

/-- First-step formulas, derived from the last-step definition. -/
theorem first_e (b : Board) (m : ℕ) :
    b.ways (m+1) 0 = b.e 0 0 * (b.off 1 0).ways m 0 := by
  induction m with
  | zero => simp [ways]
  | succ m ih =>
    conv_lhs => rw [ways, ih]
    conv_rhs => rw [ways]
    simp [Nat.add_comm 1 m, Nat.mul_assoc]

theorem first_u (b : Board) (n : ℕ) :
    b.ways 0 (n+1) = b.u 0 0 * (b.off 0 1).ways 0 n := by
  induction n with
  | zero => simp [ways]
  | succ n ih =>
    conv_lhs => rw [ways, ih]
    conv_rhs => rw [ways]
    simp [Nat.add_comm 1 n, Nat.mul_assoc]

theorem first (b : Board) (m n : ℕ) :
    b.ways (m+1) (n+1) =
      b.e 0 0 * (b.off 1 0).ways m (n+1) + b.u 0 0 * (b.off 0 1).ways (m+1) n := by
  induction m, n using ways.induct with
  | case1 => simp [ways]; ring
  | case2 m ih =>
    conv_lhs => rw [ways, first_e b, ih]
    conv_rhs => rw [ways.eq_4, ways.eq_2 (b.off 0 1)]
    simp only [off_e, off_u, Nat.zero_add, Nat.one_add, Nat.succ_eq_add_one]
    ring
  | case3 n ih =>
    conv_lhs => rw [ways, first_u, ih]
    conv_rhs => rw [ways.eq_4, ways.eq_3 (b.off 1 0)]
    simp only [off_e, off_u, Nat.zero_add, Nat.one_add, Nat.succ_eq_add_one]
    ring
  | case4 m n ix iy =>
    conv_lhs => rw [ways, ix, iy]
    conv_rhs =>
      lhs
      rhs
      rw [ways]
    conv_rhs =>
      rhs
      rhs
      rw [ways]
    simp only [off_e, off_u, Nat.zero_add, Nat.one_add, Nat.succ_eq_add_one]
    ring

/-- Half-turn of the whole rectangle. Only the indicated finite region matters. -/
def turn (b : Board) (m n : ℕ) : Board :=
  ⟨fun i j => b.east (m-1-i) (n-j), fun i j => b.north (m-i) (n-1-j)⟩

theorem ways_congr {a b : Board} {m n : ℕ}
    (he : ∀ x < m, ∀ y ≤ n, a.e x y = b.e x y)
    (hu : ∀ x ≤ m, ∀ y < n, a.u x y = b.u x y) :
    a.ways m n = b.ways m n := by
  induction m, n using ways.induct with
  | case1 => simp [ways]
  | case2 x ih =>
    simp only [ways, he x (by omega) 0 le_rfl,
      ih (fun i h j k => he i (by omega) j k) (fun i h j k => hu i (by omega) j k)]
  | case3 y ih =>
    simp only [ways, hu 0 le_rfl y (by omega),
      ih (fun i h j k => he i h j (by omega)) (fun i h j k => hu i h j (by omega))]
  | case4 x y ix iy =>
    simp only [ways, he x (by omega) (y+1) le_rfl, hu (x+1) le_rfl y (by omega),
      ix (fun i h j k => he i (by omega) j k) (fun i h j k => hu i (by omega) j k),
      iy (fun i h j k => he i h j (by omega)) (fun i h j k => hu i h j (by omega))]

theorem turn_ways (b : Board) (m n i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) :
    (b.turn m n).ways i j = (b.off (m-i) (n-j)).ways i j := by
  induction i, j using ways.induct with
  | case1 => simp [ways]
  | case2 i ih =>
    rw [ways, first_e, ih (by omega) hj, off_off, off_e]
    rw [show m-(i+1)+1 = m-i by omega, Nat.mul_comm]
    simp [e, turn, Nat.sub_sub, Nat.add_comm 1 i]
  | case3 j ih =>
    rw [ways, first_u, ih hi (by omega), off_off, off_u]
    rw [show n-(j+1)+1 = n-j by omega, Nat.mul_comm]
    simp [u, turn, Nat.sub_sub, Nat.add_comm 1 j]
  | case4 i j ix iy =>
    rw [ways, first, ix (by omega) hj, iy hi (by omega), off_off, off_off, off_e, off_u]
    rw [show m-(i+1)+1 = m-i by omega, show n-(j+1)+1 = n-j by omega]
    simp only [Nat.add_zero, e, u, turn, Nat.sub_sub, Nat.add_comm 1 i, Nat.add_comm 1 j]
    rw [Nat.mul_comm, Nat.mul_comm _ (b.north _ _).toNat]

theorem turn_full (b : Board) (m n : ℕ) :
    (b.turn m n).ways m n = b.ways m n := by
  simpa using b.turn_ways m n m n le_rfl le_rfl

theorem Tiling.turn {b : Board} {m n : ℕ} (h : b.Tiling m n) :
    (b.turn m n).Tiling m n := by
  constructor
  · intro x hx
    simpa [Board.turn, e] using (h.horiz (m-1-x) (by omega)).symm
  · intro y hy
    simpa [Board.turn, u] using (h.vert (n-1-y) (by omega)).symm
  · intro x hx y hy
    have H := h.cell (m-1-x) (by omega) (n-1-y) (by omega)
    simp only [sides, Board.turn, e, u] at H ⊢
    rw [show m-1-x+1 = m-x by omega, show n-1-y+1 = n-y by omega] at H
    rw [show m-(x+1) = m-1-x by omega, show n-(y+1) = n-1-y by omega]
    omega

/-- A conserved pairing of prefix counts with a backward solution. -/
theorem cut (b : Board) (f : ℕ → ℕ → ℕ) (t : ℕ)
    (hf : ∀ x y, x+y < t →
        f x y = b.e x y * f (x+1) y + b.u x y * f x (y+1)) :
    f 0 0 = ∑ i ∈ range (t+1), b.ways i (t-i) * f i (t-i) := by
  induction t with
  | zero => simp [ways]
  | succ t ih =>
    rw [ih fun x y h => hf x y (by omega)]
    let a := fun i => b.ways i (t-i) * b.u i (t-i) * f i (t-i+1)
    let c := fun i => b.ways i (t-i) * b.e i (t-i) * f (i+1) (t-i)
    trans ∑ i ∈ range (t+1), (a i + c i)
    · apply sum_congr rfl
      intro i hi
      rw [hf i (t-i) (by have := mem_range.mp hi; omega)]
      dsimp [a, c]
      ring
    · symm
      apply gather
      · simp [ways, a]
      · simp [ways, c]
      · intro i h
        simp only [a, c, Nat.add_sub_add_right]
        rw [show t-i = t-(i+1)+1 by omega, ways, Nat.add_mul]

theorem square_cut (b : Board) (n : ℕ) :
    b.ways n n = ∑ i ∈ range (n+1), b.ways i (n-i) * (b.turn n n).ways (n-i) i := by
  let f := fun x y => (b.turn n n).ways (n-x) (n-y)
  have aux := b.cut f n (by
    intro x y h
    dsimp [f]
    rw [show n-x = n-(x+1)+1 by omega, show n-y = n-(y+1)+1 by omega, ways]
    have he : (b.turn n n).e (n-(x+1)) (n-(y+1)+1) = b.e x y := by
      simp only [e, turn]
      rw [show n-1-(n-(x+1)) = x by omega, show n-(n-(y+1)+1) = y by omega]
    have hu : (b.turn n n).u (n-(x+1)+1) (n-(y+1)) = b.u x y := by
      simp only [u, turn]
      rw [show n-1-(n-(y+1)) = y by omega, show n-(n-(x+1)+1) = x by omega]
    rw [he, hu, Nat.mul_comm, Nat.mul_comm _ (b.u x y)])
  simp only [f, Nat.sub_zero, turn_full] at aux
  rw [aux]
  apply sum_congr rfl
  intro i hi
  rw [Nat.sub_sub_self (mem_range_succ_iff.mp hi)]
end Board
end Grid

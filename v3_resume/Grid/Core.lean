import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! A board records the available unit edges, by their initial endpoints.
The second coordinate increases in the direction of travel (down for Liu,
up for MSE). Edges outside the rectangle are immaterial. -/
namespace Grid

structure Board where
  east : ℕ → ℕ → Bool
  north : ℕ → ℕ → Bool

namespace Board

def e (b : Board) (x y : ℕ) := (b.east x y).toNat
def u (b : Board) (x y : ℕ) := (b.north x y).toNat
theorem e_le (b : Board) (x y : ℕ) : b.e x y ≤ 1 := Bool.toNat_le _
theorem u_le (b : Board) (x y : ℕ) : b.u x y ≤ 1 := Bool.toNat_le _

def sides (b : Board) (x y : ℕ) :=
  b.e x y + b.u x y + b.e x (y+1) + b.u (x+1) y

def Free (b : Board) (m n : ℕ) : Prop :=
  ∀ x < m, ∀ y < n, b.sides x y ≤ 3

/-- Every exterior side is present and every cell lacks exactly one side.
The missing side is shared with its unique mate in the rectangle. -/
structure Tiling (b : Board) (m n : ℕ) : Prop where
  horiz : ∀ x < m, b.e x 0 = 1 ∧ b.e x n = 1
  vert : ∀ y < n, b.u 0 y = 1 ∧ b.u m y = 1
  cell : ∀ x < m, ∀ y < n, b.sides x y = 3

theorem Tiling.free {b : Board} {m n : ℕ} (h : b.Tiling m n) : b.Free m n :=
  fun i hi j hj => (h.cell i hi j hj).le

/-- Count by the final directed edge. -/
def ways (b : Board) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | x+1, 0 => b.ways x 0 * b.e x 0
  | 0, y+1 => b.ways 0 y * b.u 0 y
  | x+1, y+1 => b.ways x (y+1) * b.e x (y+1) + b.ways (x+1) y * b.u (x+1) y
termination_by x y => x+y

theorem mul_bit {y : ℕ} (x : ℕ) (h : y ≤ 1) : x*y ≤ x :=
  (Nat.mul_le_mul_left x h).trans_eq (Nat.mul_one x)

theorem ways_le (b : Board) (m n : ℕ) : b.ways m n ≤ (m+n).choose m := by
  induction m, n using ways.induct with
  | case1 => simp [ways]
  | case2 x ih =>
    rw [ways]
    exact (mul_bit _ (b.e_le ..)).trans (by simpa using ih)
  | case3 y ih =>
    rw [ways]
    exact (mul_bit _ (b.u_le ..)).trans (by simpa using ih)
  | case4 x y ix iy =>
    rw [ways, show x+1+(y+1) = (x+y+1)+1 by omega, Nat.choose_succ_succ]
    apply Nat.add_le_add
    · exact (mul_bit _ (b.e_le ..)).trans ix
    · rw [show x+y+1 = x+1+y by omega]
      exact (mul_bit _ (b.u_le ..)).trans iy

def swap (b : Board) : Board :=
  ⟨fun i j => b.north j i, fun i j => b.east j i⟩

theorem ways_swap (b : Board) (m n : ℕ) : b.swap.ways m n = b.ways n m := by
  induction m, n using ways.induct with
  | case1 => simp [ways]
  | case2 x ih =>
    simp only [ways, ih]
    rfl
  | case3 y ih =>
    simp only [ways, ih]
    rfl
  | case4 x y ix iy =>
    simp only [ways, ix, iy]
    rw [Nat.add_comm]
    rfl

theorem Tiling.swap {b : Board} {m n : ℕ} (h : b.Tiling m n) : b.swap.Tiling n m := by
  refine ⟨h.vert, h.horiz, ?_⟩
  intro x hx y hy
  have H := h.cell y hy x hx
  change b.u y x + b.e y x + b.u (y+1) x + b.e y (x+1) = 3
  unfold sides at H
  omega

theorem Free.swap {b : Board} {m n : ℕ} (h : b.Free m n) : b.swap.Free n m := by
  intro x hx y hy
  have H := h y hy x hx
  change b.u y x + b.e y x + b.u (y+1) x + b.e y (x+1) ≤ 3
  unfold sides at H
  omega

def off (b : Board) (i j : ℕ) : Board :=
  ⟨fun x y => b.east (i+x) (j+y), fun x y => b.north (i+x) (j+y)⟩

theorem Free.off {b : Board} {m n : ℕ} (h : b.Free m n)
    (i j a c : ℕ) (hx : i+a ≤ m) (hy : j+c ≤ n) : (b.off i j).Free a c := by
  intro x xlt y ylt
  exact h (i+x) (by omega) (j+y) (by omega)

end Board

noncomputable def maximum (m n : ℕ) (P : Board → Prop) :=
  sSup {c : ℕ | ∃ b : Board, P b ∧ b.ways m n = c}

noncomputable def D (m n : ℕ) := maximum m n fun b => b.Tiling m n
noncomputable def Lambda (m n : ℕ) := maximum m n fun b => b.Free m n

theorem bounded (m n : ℕ) (P : Board → Prop) :
    BddAbove {c : ℕ | ∃ b : Board, P b ∧ b.ways m n = c} := by
  refine ⟨(m+n).choose m, ?_⟩
  rintro c ⟨b, _, rfl⟩
  exact b.ways_le m n

theorem attained (m n : ℕ) {P : Board → Prop} (h : ∃ b, P b) :
    ∃ b, P b ∧ b.ways m n = maximum m n P := by
  obtain ⟨b, hb⟩ := h
  exact Nat.sSup_mem (s := {c : ℕ | ∃ a : Board, P a ∧ a.ways m n = c}) ⟨_, b, hb, rfl⟩ (bounded m n P)

theorem Board.Tiling.le_D {b : Board} {m n : ℕ} (h : b.Tiling m n) :
    b.ways m n ≤ D m n :=
  le_csSup (bounded m n fun a => a.Tiling m n) ⟨b, h, rfl⟩

theorem Board.Free.le_Lambda {b : Board} {m n : ℕ} (h : b.Free m n) :
    b.ways m n ≤ Lambda m n :=
  le_csSup (bounded m n fun a => a.Free m n) ⟨b, h, rfl⟩

theorem Lambda_le {m n v : ℕ} (h : ∀ b : Board, b.Free m n → b.ways m n ≤ v) :
    Lambda m n ≤ v := by
  apply csSup_le'
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

theorem D_le {m n v : ℕ} (h : ∀ b : Board, b.Tiling m n → b.ways m n ≤ v) :
    D m n ≤ v := by
  apply csSup_le'
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

theorem D_le_Lambda (m n : ℕ) : D m n ≤ Lambda m n :=
  D_le fun _ hb => hb.free.le_Lambda

theorem Lambda_swap (m n : ℕ) : Lambda m n = Lambda n m := by
  apply le_antisymm <;> apply Lambda_le <;> intro b hb <;>
    simpa only [Board.ways_swap] using hb.swap.le_Lambda

theorem D_swap (m n : ℕ) : D m n = D n m := by
  apply le_antisymm <;> apply D_le <;> intro b hb <;>
    simpa only [Board.ways_swap] using hb.swap.le_D

def MSE5147538 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → Even (m*n) → Lambda m n = D m n

def LiuHypothesis : Prop :=
  ∀ k : ℕ, 0 < k → D (2*k) (2*k) = (3*k).choose k
end Grid

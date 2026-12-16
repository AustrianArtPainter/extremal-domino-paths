import v3_resume.Grid.Branches
import v3_resume.Grid.ConvCore

/-! A common interface for the finite-width bounds. Each critical case may
use only bounds for strict subrectangles. A table lookup is proved equal
to the closed formula independently of any board or certificate. -/
set_option warningAsError true

namespace Grid.Narrow

/-- Formula in the orientation m ≤ n. -/
def value (m n : ℕ) : ℕ :=
  if m=12 ∧ n=12 then 18666 else
  if m=14 ∧ n=14 then 118008 else
  if n%2=0 then F m (n/2) else J m (n/2)

def target (m n : ℕ) := value (min m n) (max m n)

theorem target_swap (m n : ℕ) : target m n = target n m := by
  rw [target, target, min_comm, max_comm]

theorem target_of_le {m n : ℕ} (h : m ≤ n) : target m n = value m n := by
  rw [target, min_eq_left h, max_eq_right h]

def Upper (m n : ℕ) : Prop :=
  ∀ b : Board, b.Free m n → b.ways m n ≤ target m n

def Earlier (m n : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ m → j ≤ n → i+j < m+n → Upper i j

def Case (m n : ℕ) : Prop := Earlier m n → Upper m n

theorem Upper.transposed {m n : ℕ} (h : Upper m n) : Upper n m := by
  intro b hb
  simpa only [Board.ways_swap, target_swap m n] using h b.swap hb.swap

theorem Earlier.transposed {m n : ℕ} (h : Earlier m n) : Earlier n m := by
  intro i j hi hj hij
  exact (h j i hj hi (by omega)).transposed

theorem Case.transposed {m n : ℕ} (h : Case m n) : Case n m :=
  fun prev => (h prev.transposed).transposed

theorem Upper.of_le {m n k : ℕ} (h : ∀ b : Board, b.Free m n → b.ways m n ≤ k)
    (hk : k ≤ target m n) : Upper m n :=
  fun b hb => (h b hb).trans hk

/-- The 24 nontrivial cases in the width-14 table, in increasing
lexicographic order. No upper bound is assumed for the current rectangle. -/
structure Critical : Prop where
  cap04_04 : Case 4 4
  cap04_05 : Case 4 5
  cap05_05 : Case 5 5
  cap05_06 : Case 5 6
  cap06_06 : Case 6 6
  cap06_07 : Case 6 7
  cap07_07 : Case 7 7
  cap07_08 : Case 7 8
  cap08_08 : Case 8 8
  cap08_09 : Case 8 9
  cap09_09 : Case 9 9
  cap09_10 : Case 9 10
  cap10_10 : Case 10 10
  cap10_11 : Case 10 11
  cap11_11 : Case 11 11
  cap11_12 : Case 11 12
  cap12_12 : Case 12 12
  cap12_13 : Case 12 13
  cap12_14 : Case 12 14
  cap13_13 : Case 13 13
  cap13_14 : Case 13 14
  cap14_14 : Case 14 14
  cap14_15 : Case 14 15
  cap14_16 : Case 14 16

/-- Row m lists the columns m through 16. -/
private def smallRow : ℕ → List ℕ
  | 0 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => [1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9]
  | 2 => [3, 4, 6, 7, 10, 11, 15, 16, 21, 22, 28, 29, 36, 37, 45]
  | 3 => [6, 10, 13, 20, 24, 35, 40, 56, 62, 84, 91, 120, 128, 165]
  | 4 => [15, 22, 35, 46, 70, 86, 126, 148, 210, 239, 330, 367, 495]
  | 5 => [34, 56, 80, 126, 166, 252, 314, 462, 553, 792, 920, 1287]
  | 6 => [84, 130, 210, 296, 462, 610, 924, 1163, 1716, 2083, 3003]
  | 7 => [200, 330, 496, 792, 1106, 1716, 2269, 3432, 4352, 6435]
  | 8 => [495, 791, 1287, 1897, 3003, 4166, 6435, 8518, 12870]
  | 9 => [1211, 2002, 3108, 5005, 7274, 11440, 15792, 24310]
  | 10 => [3003, 4900, 8008, 12174, 19448, 27966, 43758]
  | 11 => [7476, 12376, 19650, 31824, 47616, 75582]
  | 12 => [18666, 30738, 50388, 78354, 125970]
  | 13 => [46782, 77520, 125136, 203490]
  | 14 => [118008, 194634, 319770]
  | _ => []

/-- Lookup in either orientation. Zero outside the supported table. -/
def smallCap (m n : ℕ) : ℕ := (smallRow (min m n)).getD (max m n - min m n) 0

theorem smallCap_swap (m n : ℕ) : smallCap m n = smallCap n m := by
  rw [smallCap, smallCap, min_comm, max_comm]

/-- Factorials prevent exponential expansion of Pascal's recurrence in
closed kernel computations. -/
def quickF (m s : ℕ) := (m+s).factorial / (m.factorial * s.factorial)

def quickJ : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, s => s+1
  | m+2, s => quickF (m+2) s + quickJ m s

theorem quickF_eq (m s : ℕ) : quickF m s = F m s := (Nat.add_choose m s).symm

theorem quickJ_eq (m s : ℕ) : quickJ m s = J m s := by
  induction m using Nat.twoStepInduction with
  | zero => rw [quickJ, J_zero]
  | one => rw [quickJ, J_one]
  | more m h _ => rw [quickJ, quickF_eq, J_step, h]

private def quick (m n : ℕ) :=
  if m=12 ∧ n=12 then 18666 else
  if m=14 ∧ n=14 then 118008 else
  if n%2=0 then quickF m (n/2) else quickJ m (n/2)

private theorem quick_eq (m n : ℕ) : quick m n = value m n := by
  simp only [quick, value, quickF_eq, quickJ_eq]

set_option maxHeartbeats 1000000 in
private theorem check_table :
    ∀ m < 15, ∀ n < 17, m ≤ n → smallCap m n = quick m n := by
  decide +kernel

theorem smallCap_eq_target (m n : ℕ) (hm : m ≤ 14) (hn : n ≤ 16) :
    smallCap m n = target m n := by
  rcases le_total m n with h|h
  · rw [target_of_le h, ← quick_eq]
    exact check_table m (by omega) n (by omega) h
  · rw [smallCap_swap, target_swap, target_of_le h, ← quick_eq]
    exact check_table n (by omega) m (by omega) h

theorem smallCap_eq_target_swap (m n : ℕ) (hm : m ≤ 16) (hn : n ≤ 14) :
    smallCap m n = target m n := by
  rw [smallCap_swap, target_swap]
  exact smallCap_eq_target n m hn hm

theorem Earlier.bound {m n : ℕ} (h : Earlier m n) (hm : m ≤ 14) (hn : n ≤ 16)
    (i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) (hij : i+j < m+n)
    (b : Board) (hb : b.Free i j) : b.ways i j ≤ smallCap i j := by
  rw [smallCap_eq_target i j (hi.trans hm) (hj.trans hn)]
  exact h i j hi hj hij b hb

theorem Case.of_smallCap {m n : ℕ} (hm : m ≤ 14) (hn : n ≤ 16)
    (h : Earlier m n → ∀ b : Board, b.Free m n → b.ways m n ≤ smallCap m n) :
    Case m n := by
  intro prev b hb
  rw [← smallCap_eq_target m n hm hn]
  exact h prev b hb

end Grid.Narrow

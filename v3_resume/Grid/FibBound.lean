import v3_resume.Grid.Wedge
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The collision sum is classical (OEIS A051286, A188648).
For n = 2k, two moment recurrences put at least half the mass of the row
choose(n-j,j) in an interval containing at most 5√k indices. Cauchy–Schwarz
on this interval gives the explicit lower bound with constant 1/80. -/
set_option warningAsError true

noncomputable section
namespace Grid
open Finset
open scoped goldenRatio

namespace FibRow

def coeff (n j : ℕ) : ℝ := (n-j).choose j

/-- Sum weighted by the antidiagonal of Pascal’s triangle. -/
def row (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ antidiagonal n, (p.1.choose p.2 : ℝ) * f p.2

theorem row_eq (n : ℕ) (f : ℕ → ℝ) :
    row n f = ∑ j ∈ range (n/2 + 1), coeff n j * f j := by
  unfold row
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply sum_subset (range_mono (by omega))
  intro j hj hj'
  rw [mem_range] at hj
  rw [mem_range] at hj'
  simp [coeff, Nat.choose_eq_zero_of_lt (show n-j < j by omega)]

theorem row_step (n : ℕ) (f : ℕ → ℝ) :
    row (n+2) f = row n (fun j => f (j+1)) + row (n+1) f := by
  unfold row
  rw [Finset.Nat.antidiagonal_succ_succ', Finset.Nat.antidiagonal_succ']
  simp [Nat.choose_succ_succ, add_mul, sum_add_distrib, add_left_comm]

def mass (n : ℕ) : ℝ := Nat.fib (n+1)

theorem mass_eq (n : ℕ) : mass n = ∑ j ∈ range (n/2 + 1), coeff n j := by
  simpa [mass, row, Nat.fib_succ_eq_sum_choose] using row_eq n (fun _ => 1)

theorem mass_step (n : ℕ) : mass (n+2) = mass n + mass (n+1) := by
  unfold mass
  rw [Nat.fib_add_two (n := n+1), Nat.cast_add]

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := Nat.cast_nonneg _

theorem mass_lower (n : ℕ) : φ ^ n ≤ 2 * mass n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [mass]
  | one => simpa [mass] using Real.goldenRatio_lt_two.le
  | more n h₀ h₁ =>
    rw [mass_step]
    linarith [Real.goldenRatio_pow_sub_goldenRatio_pow n]

/-- Center at n / (φ + 2) and rescale. The branches add φ and -1 respectively. -/
def dev (n j : ℕ) : ℝ := (φ+2) * j - n

def first (n : ℕ) : ℝ := row n (dev n)
def second (n : ℕ) : ℝ := row n (fun j => dev n j ^ 2)

theorem dev_left (n j : ℕ) : dev (n+2) (j+1) = dev n j + φ := by
  unfold dev
  push_cast
  ring

theorem dev_right (n j : ℕ) : dev (n+2) j = dev (n+1) j + (-1) := by
  unfold dev
  push_cast
  ring

theorem first_shift (n : ℕ) (a : ℝ) :
    row n (fun j => dev n j + a) = first n + a * mass n := by
  rw [first, row_eq, row_eq, mass_eq, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem second_shift (n : ℕ) (a : ℝ) :
    row n (fun j => (dev n j + a)^2) =
      second n + 2*a * first n + a^2 * mass n := by
  rw [second, first, row_eq, row_eq, row_eq, mass_eq, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem first_step (n : ℕ) :
    first (n+2) = first n + first (n+1) - ψ ^ (n+1) := by
  rw [first, row_step]
  change row n (fun j => dev (n+2) (j+1)) + row (n+1) (fun j => dev (n+2) j) = _
  simp only [dev_left n, dev_right n]
  rw [first_shift, first_shift, ← Real.fib_succ_sub_goldenRatio_mul_fib, mass, mass]
  ring

theorem second_step (n : ℕ) :
    second (n+2) = second n + 2*φ * first n + φ^2 * mass n +
      (second (n+1) - 2 * first (n+1) + mass (n+1)) := by
  rw [second, row_step]
  simp only [dev_left n, dev_right n]
  rw [second_shift, second_shift]
  ring

/-- The slack of one absorbs the bounded conjugate term at each recurrence. -/
theorem first_bound (n : ℕ) : |first n| ≤ 2 * mass n - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [first, row_eq, dev, coeff, mass]
  | one => norm_num [first, row_eq, dev, coeff, mass]
  | more n h₀ h₁ =>
    have hψ : |ψ ^ (n+1)| ≤ 1 := by
      rw [abs_pow]
      apply pow_le_one₀ (abs_nonneg _)
      rw [abs_of_neg Real.goldenConj_neg]
      linarith [Real.neg_one_lt_goldenConj]
    rw [first_step, mass_step]
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le (first n) (first (n+1))]

theorem second_bound (n : ℕ) : second n ≤ 6 * n * mass n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [second, row_eq, dev, coeff, mass]
  | one => norm_num [second, row_eq, dev, coeff, mass]
  | more n h₀ h₁ =>
    have hu := (abs_le.mp (first_bound n)).2
    have hl := (abs_le.mp (first_bound (n+1))).1
    have hφ := mul_le_mul_of_nonneg_left hu Real.goldenRatio_pos.le
    have hφ' := mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le (mass_nonneg n)
    rw [second_step, mass_step, Real.goldenRatio_sq]
    push_cast at h₁ ⊢
    linarith only [h₀, h₁, hl, hφ, hφ', Real.goldenRatio_pos, mass_nonneg n, mass_nonneg (n+1)]

abbrev near (k j : ℕ) := |dev (2*k) j| ≤ 5 * Real.sqrt k

def window (k : ℕ) : Finset ℕ :=
  (range (2*k/2 + 1)).filter (near k)

/-- Outside the window the squared deviation is at least 25k. The mean
squared deviation is at most 12k, leaving at least half the mass inside. -/
theorem window_mass (k : ℕ) (hk : 1 ≤ k) :
    mass (2*k) ≤ 2 * ∑ j ∈ window k, coeff (2*k) j := by
  let s := range (2*k/2 + 1)
  let t := s.filter (fun j => ¬near k j)
  have ht : 24 * (k : ℝ) * (∑ j ∈ t, coeff (2*k) j) ≤ second (2*k) := by
    rw [second, row_eq, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => ¬near k j) s) ?_)
    · apply sum_le_sum
      intro j hj
      have ha := not_le.mp (mem_filter.mp hj).2
      have hb : (5 * Real.sqrt k)^2 ≤ |dev (2*k) j|^2 :=
        pow_le_pow_left₀ (by positivity) ha.le 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), sq_abs] at hb
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (Nat.cast_nonneg _)
    · intro j _ _
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hv := second_bound (2*k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hv
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h' : 2 * (∑ j ∈ t, coeff (2*k) j) ≤ mass (2*k) := by
    apply le_of_mul_le_mul_left _ hk'
    linarith
  have hall : (∑ j ∈ window k, coeff (2*k) j) + ∑ j ∈ t, coeff (2*k) j =
      mass (2*k) := by
    rw [mass_eq]
    exact sum_filter_add_sum_filter_not s (near k) _
  linarith

/-- Count integer indices between the smallest and largest members. -/
theorem window_card (k : ℕ) (hk : 1 ≤ k) :
    ((window k).card : ℝ) ≤ 5 * Real.sqrt k := by
  by_cases h : (window k).Nonempty
  · let a := (window k).min' h
    let b := (window k).max' h
    have ha : a ∈ window k := min'_mem _ _
    have hb : b ∈ window k := max'_mem _ _
    have hab : a ≤ b := min'_le _ _ hb
    have hc : (window k).card ≤ b+1-a := by
      rw [← Nat.card_Icc]
      apply card_le_card
      intro j hj
      exact mem_Icc.mpr ⟨min'_le _ _ hj, le_max' _ _ hj⟩
    have hd : (window k).card + a ≤ b+1 := by omega
    have he : ((window k).card : ℝ) + a ≤ b+1 := by exact_mod_cast hd
    have ha' : -(5 * Real.sqrt k) ≤ dev (2*k) a := (abs_le.mp (mem_filter.mp ha).2).1
    have hb' : dev (2*k) b ≤ 5 * Real.sqrt k := (abs_le.mp (mem_filter.mp hb).2).2
    have hf := mul_le_mul_of_nonneg_right Real.one_lt_goldenRatio.le
      (sub_nonneg.mpr (Nat.cast_le.mpr hab : (a:ℝ) ≤ b))
    have hg : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
    unfold dev at ha' hb'
    linarith only [he, ha', hb', hf, hg]
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    positivity

theorem norm_bound (k : ℕ) :
    (∑ j ∈ window k, coeff (2*k) j)^2 ≤ (window k).card * (collision (2*k) : ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq (window k) (fun _ => (1:ℝ)) (coeff (2*k))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [collision, Nat.cast_sum]
  simp only [Nat.cast_pow]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset (near k) _)
  intro j _ _
  exact sq_nonneg _

end FibRow
open FibRow

theorem collision_lower_explicit (k : ℕ) (hk : 1 ≤ k) :
    (1/80) * (φ ^ (4*k) / Real.sqrt (k : ℝ)) ≤ (collision (2*k) : ℝ) := by
  have hm : φ ^ (2*k) ≤ 4 * ∑ j ∈ window k, coeff (2*k) j := by
    linarith only [mass_lower (2*k), window_mass k hk]
  have hsq := pow_le_pow_left₀ (pow_nonneg Real.goldenRatio_pos.le _) hm 2
  rw [← pow_mul, show 2*k*2 = 4*k by omega, mul_pow] at hsq
  have hc := (norm_bound k).trans (mul_le_mul_of_nonneg_right (window_card k hk)
    (Nat.cast_nonneg _))
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  linarith only [hsq, hc]

theorem collision_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      c * (Real.goldenRatio ^ (4*k) / Real.sqrt (k : ℝ)) ≤ (collision (2*k) : ℝ) :=
  ⟨1/80, by norm_num, collision_lower_explicit⟩

end Grid

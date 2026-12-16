import v3_resume.Grid.Strips
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Basic

/-! The strict counterexample, uniformly for all k ≥ 6.
Clear the denominators toward the smallest binomial, so everything lives in ℕ. -/
namespace Grid
open Finset Board
namespace Certificate

def rise (a t : ℕ) := (a+1).ascFactorial t

theorem rise_step (a t : ℕ) : rise a (t+1) = (a+t+1) * rise a t := by
  rw [rise, Nat.ascFactorial_succ, show a+1+t=a+t+1 by omega]
  rfl

theorem rise_add (a t d : ℕ) : rise a (t+d) = rise a t * rise (a+t) d := by
  induction d with
  | zero => simp [rise]
  | succ d ih =>
    rw [← Nat.add_assoc, rise_step, ih, rise_step (a+t) d]
    ring

theorem scale (a s t : ℕ) :
    F (a+t) s * rise a t = F a s * rise (a+s) t := by
  induction t with
  | zero => simp [rise]
  | succ t ih =>
    have hn : F (a+t+1) s * (a+t+1) = F (a+t) s * (a+s+t+1) := by
      have ht := Nat.choose_mul_succ_eq (a+t+s) s
      rw [show a+t+s+1-s=a+t+1 by omega] at ht
      unfold F
      rw [show a+t+1+s=a+t+s+1 by omega, show a+s+t+1=a+t+s+1 by omega]
      exact ht.symm
    rw [← Nat.add_assoc, rise_step, rise_step, ← Nat.mul_assoc, hn,
      Nat.mul_right_comm _ (a+s+t+1), ih]
    ring

def numerator (a s t : ℕ) := rise (a+s) t * rise (a+t) (10-t)

theorem common (a s t : ℕ) (ht : t ≤ 10) :
    F (a+t) s * rise a 10 = F a s * numerator a s t := by
  have he := rise_add a t (10-t)
  rw [Nat.add_sub_of_le ht] at he
  rw [he, ← Nat.mul_assoc, scale, Nat.mul_assoc]
  rfl

def six (f : ℕ → ℕ) := f 10 + 2*f 8 + 3*f 6 + 4*f 4 + 5*f 2 + 6*f 0

def part (a s : ℕ) := six fun t => F (a+t) s

theorem common_six (a s : ℕ) :
    part a s * rise a 10 = F a s * six (numerator a s) := by
  unfold part six
  simp only [Nat.add_mul, Nat.mul_assoc]
  rw [common _ _ 10 (by decide), common _ _ 8 (by decide),
    common _ _ 6 (by decide), common _ _ 4 (by decide), common _ _ 2 (by decide),
    common _ _ 0 (by decide)]
  ring

def Q (u : ℕ) := 3009600 + 11003208*u + 12779908*u^2 + 7182242*u^3 +
    2217219*u^4 + 384141*u^5 + 34961*u^6 + 1297*u^7

set_option maxHeartbeats 3200000 in
theorem polynomial (u : ℕ) :
    six (numerator (2*u+2) (u+5)) =
    3 * numerator (2*u+2) (u+5) 10 + 6*(u+3)*(u+4)*(u+5)*Q u := by
  norm_num [six, numerator, rise, Nat.ascFactorial, Q]
  ring

theorem strict_six (u : ℕ) :
    3 * F (2*u+2+10) (u+5) < part (2*u+2) (u+5) := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (rise (2*u+2) 10))
  rw [common_six, Nat.mul_assoc, common _ _ 10 (by decide), polynomial,
    Nat.mul_add, Nat.mul_left_comm 3]
  have hf : 0 < F (2*u+2) (u+5) := Nat.choose_pos (by omega)
  unfold Q
  exact Nat.lt_add_of_pos_right (by positivity)

theorem aligned_factor (u : ℕ) :
    (3*(u+6)).choose (u+6) = 3 * F (2*u+2+10) (u+5) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < u+5+1 by omega)
  have hx := Nat.add_one_mul_choose_eq (2*u+2+10+(u+5)) (u+5)
  rw [show 2*u+2+10+(u+5)+1=3*(u+6) by omega] at hx
  unfold F
  rw [← hx]
  ring

theorem part_le (u : ℕ) : part (2*u+2) (u+5) ≤ twoCount (u+6) (u+5) := by
  unfold twoCount
  let f := fun j => (j+1) * F (2*(u+6)-2*j) (u+5)
  have h : (∑ i ∈ range 6, f i) ≤ ∑ i ∈ range (u+6+1), f i := by
    rw [show u+6+1=6+(u+1) by omega, sum_range_add]
    exact Nat.le_add_right ..
  refine le_trans (le_of_eq ?_) h
  have hi : ∀ j ≤ 5, 2*(u+6)-2*j = 2*u+2+(10-2*j) := by intro j hj; omega
  simp only [part, six, sum_range_succ, sum_range_zero, f]
  rw [hi 0 (by decide), hi 1 (by decide), hi 2 (by decide), hi 3 (by decide),
      hi 4 (by decide), hi 5 (by decide)]
  norm_num

end Certificate

theorem aligned_square (k : ℕ) :
    (strip 0).ways (2*k) (2*k) = (3*k).choose k ∧
    (strip 0).swap.ways (2*k) (2*k) = (3*k).choose k := by
  rw [ways_swap, aligned, F, show 2*k+k=3*k by omega]
  exact ⟨rfl, rfl⟩

theorem square_witness (k : ℕ) (hk : 6 ≤ k) :
    (strip 2).Tiling (2*k) (2*k) ∧
    (strip 2).ways (2*k) (2*k) = twoCount k (k-1) ∧
    (3*k).choose k < (strip 2).ways (2*k) (2*k) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := strip_tiling (2*(u+6)) 2 (u+5) (Or.inr (by omega))
  have hw := two_rows (u+6) (u+5)
  rw [show 2+2*(u+5) = 2*(u+6) by omega] at h hw
  refine ⟨h, hw, ?_⟩
  rw [hw, Certificate.aligned_factor]
  exact (Certificate.strict_six u).trans_le (Certificate.part_le u)

theorem square_strict (k : ℕ) (hk : 6 ≤ k) : (3*k).choose k < D (2*k) (2*k) :=
  (square_witness k hk).2.2.trans_le (square_witness k hk).1.le_D

theorem not_Liu : ¬ LiuHypothesis :=
  fun h => (square_strict 6 le_rfl).ne (h 6 (by decide)).symm

theorem witness12 :
    (strip 2).ways 12 12 = 18666 ∧ (strip 0).ways 12 12 = 18564 := by
  rw [(square_witness 6 le_rfl).2.1, (aligned_square 6).1]
  decide +kernel
end Grid

import v3_resume.Grid.NarrowBase

/-! The first-square recurrence and the finite part of the induction.
The census is a computation on the proved table of numbers. It only
classifies the 24 cases that require separate board inequalities. -/
set_option warningAsError true

namespace Grid.Narrow

def keys : List (ℕ × ℕ) :=
  [(4,4), (4,5), (5,5), (5,6), (6,6), (6,7),
   (7,7), (7,8), (8,8), (8,9), (9,9), (9,10),
   (10,10), (10,11), (11,11), (11,12), (12,12), (12,13),
   (12,14), (13,13), (13,14), (14,14), (14,15), (14,16)]

/-- A prefix can be used without having certificates for larger widths. -/
def Through (a : ℕ) : Prop :=
  ∀ m n : ℕ, m ≤ a → (m,n) ∈ keys → Case m n

theorem Critical.through (h : Critical) (a : ℕ) : Through a := by
  intro m n _ hkey
  simp only [keys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hkey
  rcases hkey with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.cap04_04
  · exact h.cap04_05
  · exact h.cap05_05
  · exact h.cap05_06
  · exact h.cap06_06
  · exact h.cap06_07
  · exact h.cap07_07
  · exact h.cap07_08
  · exact h.cap08_08
  · exact h.cap08_09
  · exact h.cap09_09
  · exact h.cap09_10
  · exact h.cap10_10
  · exact h.cap10_11
  · exact h.cap11_11
  · exact h.cap11_12
  · exact h.cap12_12
  · exact h.cap12_13
  · exact h.cap12_14
  · exact h.cap13_13
  · exact h.cap13_14
  · exact h.cap14_14
  · exact h.cap14_15
  · exact h.cap14_16

def left (p : ℕ → ℕ → ℕ) (m n : ℕ) :=
  p (m-1) n + (if 2 ≤ n then p m (n-2) else 0)

def right (p : ℕ → ℕ → ℕ) (m n : ℕ) :=
  p m (n-1) + (if 2 ≤ m then p (m-2) n else 0)

theorem Case.of_branches {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hl : left target m n ≤ target m n) (hr : right target m n ≤ target m n) :
    Case m n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  intro prev b hb
  by_cases h : b.marked
  · refine (b.second_bound m n h).trans (le_trans ?_ hr)
    apply Nat.add_le_add
    · exact prev _ _ (by omega) (by omega) (by omega) _ (hb.off _ _ _ _ (by omega) (by omega))
    · split
      next hp =>
        rw [ite_eq_left (by omega : 2 ≤ m.succ)]
        exact prev _ _ (by omega) (by omega) (by omega) _ (hb.off _ _ _ _ (by omega) (by omega))
      next => exact Nat.zero_le _
  · refine (b.first_bound m n (b.first_NN hb h)).trans (le_trans ?_ hl)
    apply Nat.add_le_add
    · exact prev _ _ (by omega) (by omega) (by omega) _ (hb.off _ _ _ _ (by omega) (by omega))
    · split
      next hp =>
        rw [ite_eq_left (by omega : 2 ≤ n.succ)]
        exact prev _ _ (by omega) (by omega) (by omega) _ (hb.off _ _ _ _ (by omega) (by omega))
      next => exact Nat.zero_le _

@[simp] theorem target_zero (n : ℕ) : target 0 n = 1 := by
  rw [target_of_le (Nat.zero_le _)]
  simp [value]

theorem zero_case (n : ℕ) : Case 0 n := by
  intro _ b _
  rw [target_zero]
  exact b.thin _

set_option maxHeartbeats 2000000 in
/-- At every positive table entry the two-step maximum is either equal to
the target or strictly above it. The latter happens exactly at the keys. -/
theorem census :
    ∀ m < 15, ∀ n < 17, 1 ≤ m → m ≤ n →
      (if (m,n) ∈ keys
       then smallCap m n < max (left smallCap m n) (right smallCap m n)
       else smallCap m n = max (left smallCap m n) (right smallCap m n)) := by
  decide +kernel

theorem small_case {m n : ℕ} (hm : m ≤ 14) (hn : n ≤ 16) (hw : m ≤ n)
    (hc : (m,n) ∈ keys → Case m n) : Case m n := by
  by_cases hm₀ : m=0
  · subst m; exact zero_case n
  by_cases hk : (m,n) ∈ keys
  · exact hc hk
  have h := census m (by omega) n (by omega) (by omega) hw
  rw [ite_eq_right hk, left, right, smallCap_eq_target _ _ hm hn,
    smallCap_eq_target (m-1) n (by omega) hn, smallCap_eq_target m (n-2) hm (by omega),
    smallCap_eq_target m (n-1) hm (by omega), smallCap_eq_target (m-2) n (by omega) hn] at h
  exact Case.of_branches (by omega) (by omega)
    ((le_max_left _ _).trans_eq h.symm) ((le_max_right _ _).trans_eq h.symm)

/-- Strong induction on the sum carries both orientations and both axes. -/
theorem from_cases (a b : ℕ)
    (hcase : ∀ m n : ℕ, m ≤ a → n ≤ b → m ≤ n → Case m n)
    (m n : ℕ) (hm : min m n ≤ a) (hn : max m n ≤ b) : Upper m n := by
  have prev : Earlier m n := by
    intro i j hi hj hij
    exact from_cases a b hcase i j (by omega) (by omega)
  rcases le_total m n with hw|hw
  · exact hcase m n (by omega) (by omega) hw prev
  · exact (hcase n m (by omega) (by omega) hw prev.transposed).transposed
termination_by m+n

theorem Through.base {a m n : ℕ} (h : Through a) (ha : a ≤ 14)
    (hm : min m n ≤ a) (hn : max m n ≤ 16) : Upper m n := by
  apply from_cases a 16 _ m n hm hn
  exact fun i j hi hj hw => small_case (hi.trans ha) hj hw (h i j hi)

theorem Critical.base (h : Critical) {m n : ℕ} (hm : min m n ≤ 14)
    (hn : max m n ≤ 16) : Upper m n :=
  (h.through 14).base le_rfl hm hn

end Grid.Narrow

import v3_resume.Grid.OddQFour
import v3_resume.Grid.OddEnds

/-! Exact values and the two shapes at odd height. -/
namespace Grid
open Board

theorem gap_four (m s : ℕ) (h : 4*(m-2) ≤ s) : Gap m s := by
  intro i hi hw b d hb ho u v
  exact odd_Q_strict4 hb ho u v hw (by omega)

theorem odd_value (m s : ℕ) (hm : m%2=0) (ha : 4*m ≤ s+2) :
    Lambda m (2*s+1) = J m s ∧ D m (2*s+1) = J m s := by
  obtain ⟨h,h'⟩ := odd_value_of_gap (gap_four m s (by omega)) ha
  exact ⟨h,h' hm⟩

theorem Board.odd_rigid {b : Board} {m s : ℕ} (hf : b.Free m (2*s+1))
    (hm : m%2=0) (hw : 2 ≤ m) (ha : 4*m ≤ s+1) :
    b.ways m (2*s+1) = J m s ↔
    b.Same (strip 1) m (2*s+1) ∨ b.Same ((strip 1).turn m (2*s+1)) m (2*s+1) :=
  rigid_of_gap (gap_four m s (by omega)) hf hm hw ha

theorem height_cases {m n : ℕ} (he : Even (m*n)) :
    Even n ∨ (m%2=0 ∧ n=2*(n/2)+1) := by
  rw [Nat.even_iff, Nat.mul_mod] at he
  rw [Nat.even_iff]
  by_cases hn : n%2=0
  · exact Or.inl hn
  · have hn' : n%2=1 := by omega
    rw [hn',Nat.mul_one,Nat.mod_mod] at he
    exact Or.inr ⟨he, by omega⟩

def heightValue (m n : ℕ) : ℕ :=
  if n%2=0 then F m (n/2) else J m (n/2)

theorem tall (m n : ℕ) (he : Even (m*n)) (ha : 8*m ≤ n+4) :
    Lambda m n = D m n ∧ D m n = heightValue m n := by
  rcases height_cases he with hn|⟨hm,hn⟩
  · obtain ⟨s,rfl⟩ := hn
    rw [← two_mul]
    obtain ⟨h,h'⟩ := even_value m s (by omega)
    exact ⟨h.trans h'.symm,by simpa [heightValue, show 2*s/2=s by omega] using h'⟩
  · obtain ⟨h,h'⟩ := odd_value m (n/2) hm (by omega)
    rw [← hn] at h h'
    exact ⟨h.trans h'.symm,by simpa [heightValue, show ¬ n%2=0 by omega] using h'⟩

theorem long_rectangle (m n : ℕ) (he : Even (m*n)) (h : 8*min m n ≤ max m n + 4) :
    Lambda m n = D m n := by
  rcases le_total m n with h'|h'
  · rw [min_eq_left h', max_eq_right h'] at h
    exact (tall m n he h).1
  · rw [min_eq_right h', max_eq_left h'] at h
    rw [Lambda_swap, D_swap]
    rw [Nat.mul_comm] at he
    exact (tall n m he h).1

theorem old_long (m n : ℕ) (he : Even (m*n)) (h : 2^26 * min m n ≤ max m n) :
    Lambda m n = D m n := long_rectangle m n he (by norm_num at h; omega)

end Grid

import v3_resume.Grid.Critical
import v3_resume.Grid.NarrowTail

/-! Unconditional statements, with no finite certificate premises in the
public theorems. The residual equivalence does not prove its right side. -/
set_option warningAsError true
namespace Grid

theorem width14 (m n : ℕ) (hm : min m n ≤ 14) : Narrow.Values m n :=
  Narrow.certified.values hm

theorem width14_value (m n : ℕ) (hm : m ≤ 14) (hn : m ≤ n) :
    Lambda m n = Narrow.value m n ∧ pathMax m n = Narrow.value m n ∧
    (Even (m*n) → D m n = Narrow.value m n ∧ dominoMax m n = Narrow.value m n) :=
  narrow_value Narrow.certified m n hm hn

theorem width14_layout (m n : ℕ) (he : Even (m*n)) (hm : min m n ≤ 14) :
    (Narrow.layout m n).Valid m n ∧
    ∀ S : Family, Family.Eligible S m n → S.card ≤ ((Narrow.layout m n).paths m n).card :=
  (width14 m n hm).cover he

theorem mse_width14 (m n : ℕ) (he : Even (m*n)) (h : min m n ≤ 14) :
    pathMax m n = dominoMax m n :=
  (width14 m n h).mse he

theorem mse_proved (m n : ℕ) (he : Even (m*n))
    (h : min m n ≤ 14 ∨ 8*min m n ≤ max m n + 4) :
    pathMax m n = dominoMax m n :=
  h.elim (mse_width14 m n he) (mse_long m n he)

theorem rectangles_proved (m n : ℕ) (he : Even (m*n))
    (h : min m n ≤ 14 ∨ 8*min m n ≤ max m n + 4) :
    Lambda m n = D m n := by
  rw [← pathMax_eq, ← dominoMax_eq]
  exact mse_proved m n he h

theorem mse_remaining : MSEQuestion ↔
    ∀ m n : ℕ, 15 ≤ min m n → max m n + 4 < 8*min m n → Even (m*n) →
      pathMax m n = dominoMax m n := by
  constructor
  · intro all m n hm _ he
    exact all m n (by omega) (by omega) he
  · intro rest m n _ _ he
    by_cases h : min m n ≤ 14 ∨ 8*min m n ≤ max m n + 4
    · exact mse_proved m n he h
    · exact rest m n (by omega) (by omega) he

theorem square12_exact :
    pathMax 12 12 = 18666 ∧ dominoMax 12 12 = 18666 := by
  have h := width14_value 12 12 (by decide) le_rfl
  exact ⟨h.2.1, (h.2.2 ⟨72,rfl⟩).2⟩

theorem square14_exact :
    pathMax 14 14 = 118008 ∧ dominoMax 14 14 = 118008 := by
  have h := width14_value 14 14 (by decide) le_rfl
  exact ⟨h.2.1, (h.2.2 ⟨98,rfl⟩).2⟩

end Grid

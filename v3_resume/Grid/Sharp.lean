import v3_resume.Grid.Caps10
import v3_resume.Grid.NarrowTail
import v3_resume.Grid.Kit

/-! Exact threshold for the square claim. Only the fourteen critical
certificates up to width ten are needed. -/
set_option warningAsError true

namespace Grid
namespace Narrow

theorem through_ten : Through 10 := by
  have h3 : Through 3 := through_three
  have h4 : Through 4 := h3.extend cap04_04 cap04_05 (by omega)
  have h5 : Through 5 := h4.extend cap05_05 cap05_06 (by omega)
  have h6 : Through 6 := h5.extend cap06_06 cap06_07 (by omega)
  have h7 : Through 7 := h6.extend cap07_07 cap07_08 (by omega)
  have h8 : Through 8 := h7.extend cap08_08 cap08_09 (by omega)
  have h9 : Through 9 := h8.extend cap09_09 cap09_10 (by omega)
  have h10 : Through 10 := h9.extend cap10_10 cap10_11 (by omega)
  exact h10

end Narrow

theorem small_aligned (k : ℕ) (hk : k ≤ 5) :
    pathMax (2*k) (2*k) = (3*k).choose k ∧ dominoMax (2*k) (2*k) = (3*k).choose k := by
  have v : Narrow.Values (2*k) (2*k) := Narrow.through_ten.values (by decide) (by omega)
  have he : Even (2*k*(2*k)) := ⟨k*(2*k),by ring⟩
  have ht : Narrow.target (2*k) (2*k) = (3*k).choose k := by
    rw [Narrow.target_of_le le_rfl, Narrow.value, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), show 2*k/2 = k by omega, F,
      show 2*k+k=3*k by omega]
  exact ⟨v.family.trans ht, (v.domino he).trans ht⟩

theorem liu_exact_threshold (k : ℕ) :
    dominoMax (2*k) (2*k) = (3*k).choose k ↔ k ≤ 5 := by
  constructor
  · intro he
    by_contra h
    exact (liu_strict k (by omega)).ne he.symm
  · exact fun h => (small_aligned k h).2

theorem liu_strict_iff (k : ℕ) :
    (3*k).choose k < dominoMax (2*k) (2*k) ↔ 6 ≤ k := by
  constructor
  · intro h
    by_contra hc
    exact h.ne (small_aligned k (by omega)).2.symm
  · exact liu_strict k

theorem liu_layout_iff (k : ℕ) :
    (∀ l : Layout, l.Valid (2*k) (2*k) →
      nSquare k l ≤ nSquare k (vertical k) ∧ nSquare k l ≤ nSquare k (horizontal k)) ↔
      k ≤ 5 := by
  constructor
  · intro h
    by_contra hi
    have hc := liu_counterexamples k (by omega)
    exact hc.2.2.1.not_ge (h _ hc.1).1
  · intro hk l hl
    obtain ⟨_,_,_,_,hv,hh⟩ := aligned_layouts k
    have hm : nSquare k l ≤ dominoMax (2*k) (2*k) := by
      rw [nSquare, Layout.paths, Board.card_words, dominoMax_eq]
      exact hl.tiling.le_D
    rw [hv,hh]
    have h := hm.trans_eq (liu_exact_threshold k |>.mpr hk)
    exact ⟨h,h⟩

theorem kit_square_iff (k : ℕ) :
    (∃ l : Layout, l.Valid (2*k) (2*k) ∧ l.Uniform ∧ nSquare k l = dominoMax (2*k) (2*k)) ↔
      k ≤ 5 := by
  rw [← liu_exact_threshold]
  constructor
  · rintro ⟨l,hl,hu,he⟩
    exact he.symm.trans (uniform_square k l hl hu)
  · intro he
    obtain ⟨hv,_,hl,_,hc,_⟩ := aligned_layouts k
    exact ⟨vertical k,hv,Or.inl hl,hc.trans he.symm⟩

end Grid

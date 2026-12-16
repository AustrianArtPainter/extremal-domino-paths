import v3_resume.Grid.NarrowUpper
import v3_resume.Grid.NarrowLower
import v3_resume.Grid.MSE

/-! Exact narrow-rectangle values conditional on the individual finite
certificates. The hypotheses remain explicit in every theorem that needs
them. Partial certificates can also be used one width at a time. -/
set_option warningAsError true

namespace Grid
namespace Narrow

private theorem key_shape : ∀ p ∈ keys,
    4 ≤ p.1 ∧ p.1 ≤ 14 ∧
    (p.2=p.1 ∨ p.2=p.1+1 ∨ ((p.1=12 ∨ p.1=14) ∧ p.2=p.1+2)) := by
  decide +kernel

theorem through_three : Through 3 := by
  intro m n hm hk
  have h : 4 ≤ m := (key_shape (m,n) hk).1
  omega

/-- Extend a prefix using this width's two or three critical cases. -/
theorem Through.extend {a : ℕ} (h : Through a)
    (sq : Case (a+1) (a+1)) (next : Case (a+1) (a+2))
    (extra : a+1=12 ∨ a+1=14 → Case (a+1) (a+3)) : Through (a+1) := by
  intro m n hm hk
  by_cases ha : m ≤ a
  · exact h m n ha hk
  have he : m=a+1 := by omega
  subst m
  have hs : n=a+1 ∨ n=a+1+1 ∨ ((a+1=12 ∨ a+1=14) ∧ n=a+1+2) :=
    (key_shape (_,n) hk).2.2
  rcases hs with rfl|rfl|⟨hc,rfl⟩
  · exact sq
  · exact next
  · exact extra hc

/-- One explicit family and, for even area, one common layout. -/
def layout (m n : ℕ) := Layout.decode (board m n) m n

theorem family_spec (m n : ℕ) :
    Family.Eligible ((board m n).words m n) m n ∧
    ((board m n).words m n).card = target m n := by
  obtain ⟨hf,_,hw⟩ := board_spec m n
  exact ⟨hf.eligible, (Board.card_words ..).trans hw⟩

theorem layout_spec (m n : ℕ) (he : Even (m*n)) :
    (layout m n).Valid m n ∧ ((layout m n).paths m n).card = target m n := by
  have ht := (board_spec m n).2.1 he
  refine ⟨Layout.decode_valid ht, ?_⟩
  rw [layout, Layout.recover_paths ht]
  exact (family_spec m n).2

structure Values (m n : ℕ) : Prop where
  free : Lambda m n = target m n
  family : pathMax m n = target m n
  tiling : Even (m*n) → D m n = target m n
  domino : Even (m*n) → dominoMax m n = target m n

theorem Upper.values {m n : ℕ} (h : Upper m n) : Values m n := by
  have hu : Lambda m n ≤ target m n := Lambda_le h
  have hl := le_antisymm hu (lower m n)
  have hd : Even (m*n) → D m n = target m n :=
    fun he => le_antisymm ((D_le_Lambda m n).trans hu) (domino_lower m n he)
  exact ⟨hl, (pathMax_eq m n).trans hl, hd, fun he => (dominoMax_eq m n).trans (hd he)⟩

theorem Through.values {a m n : ℕ} (h : Through a) (ha : a ≤ 14)
    (hm : min m n ≤ a) : Values m n := (h.upper ha hm).values

theorem Critical.values (h : Critical) {m n : ℕ} (hm : min m n ≤ 14) : Values m n :=
  (h.upper hm).values

theorem Values.cover {m n : ℕ} (h : Values m n) (he : Even (m*n)) :
    (layout m n).Valid m n ∧
    ∀ S : Family, Family.Eligible S m n → S.card ≤ ((layout m n).paths m n).card := by
  obtain ⟨ht,hc⟩ := layout_spec m n he
  refine ⟨ht, fun S hs => ?_⟩
  rw [hc, ← h.free]
  exact Family.card_le hs

theorem Values.mse {m n : ℕ} (h : Values m n) (he : Even (m*n)) :
    pathMax m n = dominoMax m n := h.family.trans (h.domino he).symm

end Narrow

theorem narrow_value (cert : Narrow.Critical) (m n : ℕ) (hm : m ≤ 14) (hn : m ≤ n) :
    Lambda m n = Narrow.value m n ∧ pathMax m n = Narrow.value m n ∧
    (Even (m*n) → D m n = Narrow.value m n ∧ dominoMax m n = Narrow.value m n) := by
  have h : Narrow.Values m n := cert.values (by omega)
  rw [← Narrow.target_of_le hn]
  exact ⟨h.free, h.family, fun he => ⟨h.tiling he, h.domino he⟩⟩

theorem mse_narrow (cert : Narrow.Critical) (m n : ℕ) (he : Even (m*n))
    (h : min m n ≤ 14) : pathMax m n = dominoMax m n :=
  (cert.values h).mse he

theorem narrow_rectangles (cert : Narrow.Critical) (m n : ℕ) (he : Even (m*n))
    (h : min m n ≤ 14) : Lambda m n = D m n :=
  (cert.values h).free.trans ((cert.values h).tiling he).symm

end Grid

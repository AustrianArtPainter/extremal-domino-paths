import v3_resume.Grid.Layout
import v3_resume.Grid.Threshold
import v3_resume.Grid.Growth

/-! Statements about a single fixed covering by pairs of cells. -/
namespace Grid
open Board Asymptotics Filter

def nSquare (k : ℕ) (l : Layout) := (l.paths (2*k) (2*k)).card

def vertical (k : ℕ) := Layout.decode (strip 0) (2*k) (2*k)
def horizontal (k : ℕ) := Layout.decode (strip 0).swap (2*k) (2*k)
def twoBand (k : ℕ) := Layout.decode (strip 2) (2*k) (2*k)

theorem aligned_layouts (k : ℕ) :
    (vertical k).Valid (2*k) (2*k) ∧ (horizontal k).Valid (2*k) (2*k) ∧
    (∀ i j, (vertical k).across i j = false) ∧
    (∀ i j, (horizontal k).along i j = false) ∧
    nSquare k (vertical k) = (3*k).choose k ∧ nSquare k (horizontal k) = (3*k).choose k := by
  have ht := aligned_tiling (2*k) k
  refine ⟨Layout.decode_valid ht, Layout.decode_valid ht.swap, ?_, ?_, ?_, ?_⟩
  · simp [vertical,Layout.decode,strip]
  · simp [horizontal,Layout.decode,strip,swap]
  · rw [nSquare,vertical,Layout.recover_paths ht,card_words]
    exact (aligned_square k).1
  · rw [nSquare,horizontal,Layout.recover_paths ht.swap,card_words]
    exact (aligned_square k).2

/-- Both aligned layouts are asserted to maximize, allowing ties. -/
def LiuQuestion : Prop :=
  ∀ k : ℕ, 0 < k → ∀ l : Layout, l.Valid (2*k) (2*k) →
    nSquare k l ≤ nSquare k (vertical k) ∧ nSquare k l ≤ nSquare k (horizontal k)

theorem liu_iff : LiuQuestion ↔ LiuHypothesis := by
  constructor
  · intro h k hk
    obtain ⟨_,_,_,_,hv,_⟩ := aligned_layouts k
    refine le_antisymm (D_le fun b hb => ?_) ?_
    · have hd := (h k hk _ (Layout.decode_valid hb)).1.trans_eq hv
      rwa [nSquare,Layout.recover_paths hb,card_words] at hd
    · exact (aligned_square k).1.symm.trans_le (aligned_tiling (2*k) k).le_D
  · intro h k hk l hl
    obtain ⟨_,_,_,_,hv,hh⟩ := aligned_layouts k
    have hle : nSquare k l ≤ (3*k).choose k := by
      rw [nSquare,Layout.paths,card_words]
      exact hl.tiling.le_D.trans_eq (h k hk)
    exact ⟨hle.trans_eq hv.symm, hle.trans_eq hh.symm⟩

theorem liu_counterexamples (k : ℕ) (hk : 6 ≤ k) :
    (twoBand k).Valid (2*k) (2*k) ∧ nSquare k (twoBand k) = twoCount k (k-1) ∧
    nSquare k (vertical k) < nSquare k (twoBand k) ∧
    nSquare k (horizontal k) < nSquare k (twoBand k) := by
  obtain ⟨ht,hc,hg⟩ := square_witness k hk
  obtain ⟨_,_,_,_,hv,hh⟩ := aligned_layouts k
  refine ⟨Layout.decode_valid ht, ?_⟩
  rw [hv,hh,nSquare,twoBand,Layout.recover_paths ht,card_words]
  exact ⟨hc,hg,hg⟩

theorem liu_false : ¬ LiuQuestion := mt liu_iff.mp not_Liu

theorem liu12 : nSquare 6 (twoBand 6) = 18666 ∧ nSquare 6 (vertical 6) = 18564 := by
  have hh := (liu_counterexamples 6 le_rfl).2.1
  obtain ⟨_,_,_,_,hv,_⟩ := aligned_layouts 6
  rw [hh,hv]
  decide +kernel

theorem liu_strict (k : ℕ) (hk : 6 ≤ k) :
    (3*k).choose k < dominoMax (2*k) (2*k) := by
  rw [dominoMax_eq]
  exact square_strict k hk

theorem liu_bounds (k : ℕ) (hk : 1 ≤ k) :
    (1/80) * (Real.goldenRatio ^ (4*k) / Real.sqrt (k:ℝ)) ≤ (dominoMax (2*k) (2*k) : ℝ) ∧
    (dominoMax (2*k) (2*k) : ℝ) ≤ 128 * (Real.goldenRatio ^ (4*k) / Real.sqrt (k:ℝ)) := by
  rw [dominoMax_eq]
  exact square_bounds k hk

theorem liu_growth :
    (fun k : ℕ => (dominoMax (2*k) (2*k) : ℝ)) =Θ[atTop]
    (fun k : ℕ => Real.goldenRatio ^ (4*k) / Real.sqrt (k:ℝ)) := by
  simpa only [dominoMax_eq] using square_growth

end Grid

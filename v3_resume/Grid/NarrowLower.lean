import v3_resume.Grid.NarrowBase

/-! Explicit witnesses in both orientations. These lower bounds hold
independently of every finite upper-bound certificate. -/
set_option warningAsError true

namespace Grid.Narrow

/-- Number of horizontal rows before switching to vertical pairs. -/
def band (m n : ℕ) : ℕ :=
  if m=12 ∧ n=12 then 2 else
  if m=14 ∧ n=14 then 2 else n%2

def board (m n : ℕ) : Board :=
  if m ≤ n then strip (band m n) else (strip (band n m)).swap

theorem square_counts : twoCount 6 5 = 18666 ∧ twoCount 7 6 = 118008 := by
  simp only [twoCount, ← quickF_eq]
  decide +kernel

private theorem ordinary_count (m n : ℕ) :
    (strip (n%2)).ways m n = if n%2=0 then F m (n/2) else J m (n/2) := by
  by_cases h : n%2=0
  · rw [ite_eq_left h, h]
    have hw := aligned m (n/2)
    rwa [show 2*(n/2)=n by omega] at hw
  · rw [ite_eq_right h, show n%2=1 by omega]
    have hw := odd_aligned m (n/2)
    rwa [show 2*(n/2)+1=n by omega] at hw

theorem strip_spec (m n : ℕ) :
    (strip (band m n)).Free m n ∧
    (Even (m*n) → (strip (band m n)).Tiling m n) ∧
    (strip (band m n)).ways m n = value m n := by
  by_cases h₁ : m=12 ∧ n=12
  · rcases h₁ with ⟨rfl,rfl⟩
    have ht : (strip 2).Tiling 12 12 := strip_tiling 12 2 5 (Or.inr (by decide))
    exact ⟨ht.free, fun _ => ht, (two_rows 6 5).trans square_counts.1⟩
  by_cases h₂ : m=14 ∧ n=14
  · rcases h₂ with ⟨rfl,rfl⟩
    have ht : (strip 2).Tiling 14 14 := strip_tiling 14 2 6 (Or.inr (by decide))
    exact ⟨ht.free, fun _ => ht, (two_rows 7 6).trans square_counts.2⟩
  simp only [band, value, ite_eq_right h₁, ite_eq_right h₂]
  have hn : n%2+2*(n/2)=n := by omega
  refine ⟨?_, ?_, ordinary_count m n⟩
  · simpa only [hn] using strip_free m (n%2) (n/2)
  · intro he
    have hm : n%2=0 ∨ m%2=0 := by
      rw [Nat.even_iff, Nat.mul_mod] at he
      by_cases h : n%2=0
      · exact Or.inl h
      · rw [show n%2=1 by omega, Nat.mul_one, Nat.mod_mod] at he
        exact Or.inr he
    simpa only [hn] using strip_tiling m (n%2) (n/2) hm

theorem board_spec (m n : ℕ) :
    (board m n).Free m n ∧
    (Even (m*n) → (board m n).Tiling m n) ∧
    (board m n).ways m n = target m n := by
  unfold board
  split
  next h =>
    rw [target_of_le h]
    exact strip_spec m n
  next h =>
    obtain ⟨hf,ht,hw⟩ := strip_spec n m
    rw [target_swap, target_of_le (by omega : n ≤ m), Board.ways_swap]
    exact ⟨hf.swap, fun he => (ht (by rwa [Nat.mul_comm])).swap, hw⟩

theorem lower (m n : ℕ) : target m n ≤ Lambda m n := by
  obtain ⟨hf,_,hw⟩ := board_spec m n
  exact hw.symm.trans_le hf.le_Lambda

theorem domino_lower (m n : ℕ) (he : Even (m*n)) : target m n ≤ D m n := by
  obtain ⟨_,ht,hw⟩ := board_spec m n
  exact hw.symm.trans_le (ht he).le_D

end Grid.Narrow

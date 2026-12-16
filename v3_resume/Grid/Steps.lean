import v3_resume.Grid.Core

/-! A path is a finite word of unit steps. The most recent step is at
the head. False denotes east and true denotes north (down in Liu's axes). -/
namespace Grid

abbrev Walk := List Bool
abbrev Family := Finset Walk

namespace Walk

def x : Walk → ℕ
  | [] => 0
  | false :: w => x w + 1
  | true :: w => x w

def y : Walk → ℕ
  | [] => 0
  | false :: w => y w
  | true :: w => y w + 1

def Uses : Walk → Bool → ℕ → ℕ → Prop
  | [], _, _, _ => False
  | d :: w, a, i, j => Uses w a i j ∨ (d=a ∧ x w=i ∧ y w=j)

theorem in_box {w : Walk} {a : Bool} {i j : ℕ} (hu : Uses w a i j) :
    i + (if a then 0 else 1) ≤ x w ∧ j + (if a then 1 else 0) ≤ y w := by
  induction w with
  | nil => simp [Uses] at hu
  | cons d w ih =>
    rcases hu with h|⟨rfl,rfl,rfl⟩
    · have := ih h
      cases d <;> simp only [x,y] <;> omega
    · cases d <;> simp [x,y]
end Walk

namespace Board

def edge (b : Board) (a : Bool) (i j : ℕ) : ℕ :=
  if a then b.u i j else b.e i j

def Follows (b : Board) (w : Walk) : Prop :=
  ∀ a i j, Walk.Uses w a i j → b.edge a i j = 1

theorem follows_cons (b : Board) (a : Bool) (w : Walk) :
    b.Follows (a::w) ↔ b.Follows w ∧ b.edge a (Walk.x w) (Walk.y w) = 1 := by
  constructor
  · intro h
    exact ⟨fun d x y hu => h d x y (Or.inl hu), h _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩)⟩
  · rintro ⟨h,k⟩ d x y h'
    rcases h' with hu|⟨rfl,rfl,rfl⟩
    · exact h _ _ _ hu
    · exact k

def extend (S : Family) (a : Bool) (z : ℕ) : Family :=
  if z=1 then S.map ⟨List.cons a, List.cons_injective⟩ else ∅

theorem mem_extend (w : Walk) (S : Family) (a : Bool) (z : ℕ) :
    w ∈ extend S a z ↔ z=1 ∧ ∃ v ∈ S, a::v=w := by
  by_cases h : z=1 <;> simp [extend,h]

theorem card_extend (S : Family) (a : Bool) {z : ℕ} (hz : z ≤ 1) :
    (extend S a z).card = S.card * z := by
  rcases show z=0 ∨ z=1 by omega with rfl|rfl <;> simp [extend]

theorem disjoint_extend (S T : Family) (z r : ℕ) :
    Disjoint (extend S false z) (extend T true r) := by
  rw [Finset.disjoint_left]
  intro w h h'
  obtain ⟨_,v,_,rfl⟩ := (mem_extend ..).mp h
  simp [mem_extend] at h'

def words (b : Board) : ℕ → ℕ → Family
  | 0, 0 => {[]}
  | m+1, 0 => extend (b.words m 0) false (b.e m 0)
  | 0, n+1 => extend (b.words 0 n) true (b.u 0 n)
  | m+1, n+1 => extend (b.words m (n+1)) false (b.e m (n+1)) ∪
                 extend (b.words (m+1) n) true (b.u (m+1) n)
termination_by m n => m+n

theorem card_words (b : Board) (m n : ℕ) : (b.words m n).card = b.ways m n := by
  induction m, n using ways.induct with
  | case1 => simp [words,ways]
  | case2 m ih => rw [ways, words, card_extend _ _ (e_le ..), ih]
  | case3 n ih => rw [ways, words, card_extend _ _ (u_le ..), ih]
  | case4 m n h1 h2 =>
    rw [ways, words, Finset.card_union_of_disjoint (disjoint_extend ..),
      card_extend _ _ (e_le ..), card_extend _ _ (u_le ..), h1, h2]

theorem nil_words (b : Board) (m n : ℕ) :
    [] ∈ b.words m n ↔ m=0 ∧ n=0 := by
  cases m <;> cases n <;> simp [words,mem_extend]

theorem east_words (b : Board) (m n : ℕ) (w : Walk) :
    false::w ∈ b.words (m+1) n ↔ b.e m n = 1 ∧ w ∈ b.words m n := by
  cases n <;> simp [words,mem_extend]

theorem north_words (b : Board) (m n : ℕ) (w : Walk) :
    true::w ∈ b.words m (n+1) ↔ b.u m n = 1 ∧ w ∈ b.words m n := by
  cases m <;> simp [words,mem_extend]

theorem mem_words (b : Board) (m n : ℕ) (w : Walk) :
    w ∈ b.words m n ↔ Walk.x w=m ∧ Walk.y w=n ∧ b.Follows w := by
  induction w generalizing m n with
  | nil => simp [nil_words, Walk.x, Walk.y, Follows, Walk.Uses,eq_comm]
  | cons a w ih =>
    cases a with
    | false =>
      cases m with
      | zero => cases n <;> simp [words,mem_extend,Walk.x]
      | succ m =>
        rw [east_words, ih, follows_cons]
        simp only [Walk.x, Walk.y, Nat.add_right_cancel_iff,edge,Bool.false_eq_true,↓reduceIte]
        constructor
        · rintro ⟨he,rfl,rfl,h⟩; exact ⟨rfl,rfl,h,he⟩
        · rintro ⟨rfl,rfl,h,he⟩; exact ⟨he,rfl,rfl,h⟩
    | true =>
      cases n with
      | zero => cases m <;> simp [words,mem_extend,Walk.y]
      | succ n =>
        rw [north_words,ih,follows_cons]
        simp only [Walk.x,Walk.y,Nat.add_right_cancel_iff,edge,↓reduceIte]
        constructor
        · rintro ⟨hu,rfl,rfl,h⟩; exact ⟨rfl,rfl,h,hu⟩
        · rintro ⟨rfl,rfl,h,hu⟩; exact ⟨hu,rfl,rfl,h⟩

end Board
end Grid

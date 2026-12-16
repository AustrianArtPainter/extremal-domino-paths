import v3_resume.Grid.Support

/-! The number of cells on the southeast side of a word. The list is in
reverse chronological order. Each east step contributes its height. -/
set_option warningAsError true
namespace Grid
namespace Walk

def area : Walk → ℕ
  | [] => 0
  | true :: w => area w
  | false :: w => area w + y w

def reflect : Walk → Walk
  | [] => []
  | a :: w => (!a) :: reflect w

theorem reflect_x (w : Walk) : x (reflect w) = y w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [reflect, x, y, ih]

theorem reflect_y (w : Walk) : y (reflect w) = x w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [reflect, x, y, ih]

theorem reflect_twice (w : Walk) : reflect (reflect w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [reflect, ih]

theorem area_reflect (w : Walk) :
    area w + area (reflect w) = x w * y w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [reflect,Bool.not_true,Bool.not_false,area,x,y,reflect_y,
        Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] <;> omega

theorem area_axis {w : Walk} (h : y w = 0) : area w = 0 := by
  have ha := area_reflect w
  rw [h,Nat.mul_zero] at ha
  omega

end Walk
namespace Board

variable {b : Board} {m n : ℕ}

def AllEven (b : Board) (m n : ℕ) : Prop :=
  ∀ w ∈ b.words m n, Walk.area w % 2 = 0

theorem word_swap (b : Board) (w : Walk) (m n : ℕ) :
    Walk.reflect w ∈ b.swap.words n m ↔ w ∈ b.words m n := by
  have hs : b.swap.Follows (Walk.reflect w) ↔ b.Follows w := by
    induction w with
    | nil => simp [Walk.reflect,Follows,Walk.Uses]
    | cons a w ih =>
      rw [Walk.reflect,follows_cons,follows_cons,ih,Walk.reflect_x,Walk.reflect_y]
      cases a <;> rfl
  rw [mem_words,mem_words,Walk.reflect_x,Walk.reflect_y,hs]
  exact ⟨fun e => ⟨e.2.1,e.1,e.2.2⟩,fun e => ⟨e.2.1,e.1,e.2.2⟩⟩

theorem AllEven.swap (h : b.AllEven m n) (hm : Even (m*n)) : b.swap.AllEven n m := by
  intro w hw
  have h' : Walk.reflect w ∈ b.words m n :=
    (word_swap b (Walk.reflect w) m n).mp (by simpa [Walk.reflect_twice] using hw)
  obtain ⟨i,hi⟩ := hm
  have hs := Walk.area_reflect w
  obtain ⟨hx,hy,_⟩ := (mem_words ..).mp hw
  rw [hx,hy,Nat.mul_comm,hi] at hs
  have := h _ h'
  omega

/-- Count missing north edges on each column below the given endpoint. -/
def shade (b : Board) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => shade b i j + (1 - b.u i j)

theorem Tiling.shadow (h : b.Tiling m n) (i j : ℕ) (hi : i<m) (hj : j≤n) :
    b.shade (i+1) j % 2 = (b.shade i j + j + (1 - b.e i j)) % 2 := by
  induction j with
  | zero => simp [shade,(h.horiz i hi).1]
  | succ j ih =>
    have hp := ih (by omega)
    have he := b.e_le i j
    have hen := b.e_le i (j+1)
    have hu := b.u_le i j
    have hun := b.u_le (i+1) j
    have hc := h.cell i hi j hj
    unfold sides at hc
    rw [shade,shade]
    omega

theorem Tiling.shade_area (h : b.Tiling m n) {w : Walk} {i j : ℕ}
    (hw : w ∈ b.words i j) (hi : i≤m) (hj : j≤n) :
    b.shade i j % 2 = Walk.area w % 2 := by
  induction w generalizing i j with
  | nil =>
    obtain ⟨rfl,rfl⟩ := (nil_words ..).mp hw
    rfl
  | cons a w ih =>
    obtain ⟨rfl,rfl,_⟩ := (mem_words ..).mp hw
    cases a <;> simp only [Walk.x,Walk.y,Walk.area] at hw hi hj ⊢
    · obtain ⟨he,hw⟩ := (east_words ..).mp hw
      have hp := ih hw (by omega) hj
      rw [h.shadow _ _ hi hj,he]
      omega
    · obtain ⟨he,hw⟩ := (north_words ..).mp hw
      have hp := ih hw hi (by omega)
      rw [shade,he]
      omega

theorem Tiling.allEven (h : b.Tiling m n) : b.AllEven m n := by
  intro w hw
  have hz (i : ℕ) (hi : i≤n) : b.shade m i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [shade,(h.vert i hi).2,ih (by omega)]
  rw [← h.shade_area hw le_rfl le_rfl,hz n le_rfl]

end Board
end Grid

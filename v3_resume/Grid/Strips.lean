import v3_resume.Grid.Core

/-! Vertically aligned pairs, with an optional initial band of horizontal dominoes. -/
namespace Grid
open Finset Board

def strip (h : ℕ) : Board :=
  ⟨fun _ y => decide (y ≤ h ∨ (y-h)%2 = 0),
   fun x y => decide (h ≤ y ∨ x%2 = 0)⟩

theorem bit_decide (P : Prop) [Decidable P] : (decide P).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

theorem strip_tiling (m h s : ℕ) (hm : h = 0 ∨ m%2 = 0) :
    (strip h).Tiling m (h+2*s) := by
  constructor
  · intro x _
    simp [e, strip]
  · intro y _
    simp [u, strip]
    omega
  · intro x _ y _
    simp only [sides, e, u, strip, bit_decide]
    split_ifs <;> omega

theorem strip_free (m h s : ℕ) : (strip h).Free m (h+2*s) := by
  intro x hx y hy
  exact ((strip_tiling (2*m) h s (Or.inr (by omega))).cell x (by omega) y hy).le

def F (m s : ℕ) := (m+s).choose s

theorem F_pascal (m s : ℕ) : F (m+1) (s+1) = F m (s+1) + F (m+1) s := by
  unfold F
  rw [show m+1+(s+1) = (m+1+s)+1 by omega, Nat.choose_succ_succ,
    show m+(s+1) = m+1+s by omega, Nat.add_comm _ ((m+1+s).choose (s+1))]

@[simp] theorem F_zero (s : ℕ) : F 0 s = 1 := by simp [F]
@[simp] theorem F_base (m : ℕ) : F m 0 = 1 := by simp [F]

theorem strip_axis (h y : ℕ) : (strip h).ways 0 y = 1 := by
  induction y with
  | zero => simp [ways]
  | succ y ih => rw [ways, ih]; simp [u, strip]

theorem strip_base (h x : ℕ) : (strip h).ways x 0 = 1 := by
  induction x with
  | zero => simp [ways]
  | succ x ih => rw [ways, ih]; simp [e, strip]

theorem strip_odd (h x s : ℕ) :
    (strip h).ways x (h+2*s+1) = (strip h).ways x (h+2*s) := by
  cases x with
  | zero => simp [strip_axis]
  | succ x =>
    rw [ways.eq_4]
    have a : (strip h).e x (h+2*s+1) = 0 := by simp [e, strip]; omega
    have c : (strip h).u (x+1) (h+2*s) = 1 := by simp [u, strip]
    simp [a, c]

theorem strip_step (h x s : ℕ) :
    (strip h).ways (x+1) (h+2*(s+1)) =
    (strip h).ways x (h+2*(s+1)) + (strip h).ways (x+1) (h+2*s) := by
  rw [show h+2*(s+1)=h+2*s+1+1 by omega, ways.eq_4, strip_odd]
  have a : (strip h).e x (h+2*s+1+1) = 1 := by
    simp [e, strip, show (h+2*s+1+1-h)%2=0 by omega]
  have c : (strip h).u (x+1) (h+2*s+1) = 1 := by
    simp [u, strip, show h ≤ h+2*s+1 by omega]
  simp only [a, c, Nat.mul_one]

theorem aligned (x s : ℕ) : (strip 0).ways x (2*s) = F x s := by
  induction s generalizing x with
  | zero => simp [strip_base]
  | succ s ih =>
    induction x with
    | zero => simp [strip_axis]
    | succ x ix =>
      rw [F_pascal, ← ix, ← ih (x+1)]
      simpa only [Nat.zero_add] using strip_step 0 x s

theorem aligned_tiling (x s : ℕ) : (strip 0).Tiling x (2*s) := by
  simpa using strip_tiling x 0 s (Or.inl rfl)

theorem aligned_le (x s : ℕ) : F x s ≤ D x (2*s) := by
  rw [← aligned]
  exact (aligned_tiling x s).le_D

/-- Pascal propagation of arbitrary row data. -/
def conv (g : ℕ → ℕ) (m s : ℕ) := ∑ i ∈ range (m+1), g i * F (m-i) s

theorem conv_step (g : ℕ → ℕ) (m s : ℕ) :
    conv g (m+1) (s+1) = conv g m (s+1) + conv g (m+1) s := by
  unfold conv
  rw [sum_range_succ _ (m+1), sum_range_succ (fun i => g i * F (m+1-i) s) (m+1),
    ← Nat.add_assoc, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [show m+1-i=m-i+1 by have := mem_range.mp hi; omega, F_pascal, Nat.mul_add]
  · simp

def weight (h i : ℕ) := (strip (h+1)).ways i h * (strip (h+1)).u i h

theorem strip_edge (m h : ℕ) :
    (strip (h+1)).ways m (h+1) = conv (weight h) m 0 := by
  induction m with
  | zero => simp [conv, weight, strip_axis]; simp [strip, u]
  | succ m ih =>
    rw [ways.eq_4, ih, show (strip (h+1)).e m (h+1) = 1 by simp [strip, e], Nat.mul_one]
    unfold conv
    rw [sum_range_succ _ (m+1)]
    simp only [weight, F_base, Nat.mul_one]

theorem strip_conv (m h s : ℕ) :
    (strip (h+1)).ways m (h+1+2*s) = conv (weight h) m s := by
  induction s generalizing m with
  | zero => simpa using strip_edge m h
  | succ s ih =>
    induction m with
    | zero =>
      simp [conv, weight, strip_axis]
      simp [u, strip]
    | succ m im => rw [strip_step, conv_step, im, ih]

theorem evens (f : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range (m+1), if i%2 = 0 then f i else 0) =
    ∑ j ∈ range (m/2+1), f (2*j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ _ (m+1), ih]
    split
    next hm =>
      rw [show (m+1)/2=m/2+1 by omega, sum_range_succ _ (m/2+1),
        show 2*(m/2+1)=m+1 by omega]
    next hm => rw [show (m+1)/2=m/2 by omega, Nat.add_zero]

theorem strip_even_sum (m h s : ℕ) :
    (strip (h+1)).ways m (h+1+2*s) =
    ∑ j ∈ range (m/2+1), (strip (h+1)).ways (2*j) h * F (m-2*j) s := by
  rw [strip_conv]
  refine Eq.trans ?_ (evens (fun i => (strip (h+1)).ways i h * F (m-i) s) m)
  apply sum_congr rfl
  intro i _
  by_cases p : i%2 = 0 <;> simp [weight, u, strip, p]

def J (m s : ℕ) := ∑ j ∈ range (m/2+1), F (m-2*j) s

theorem odd_aligned (m s : ℕ) : (strip 1).ways m (2*s+1) = J m s := by
  simpa only [show 0+1+2*s=2*s+1 by omega, strip_base, Nat.one_mul, J] using
    strip_even_sum m 0 s

theorem odd_le (m s : ℕ) (hm : m%2 = 0) : J m s ≤ D m (2*s+1) := by
  rw [← odd_aligned]
  apply Tiling.le_D
  rw [Nat.add_comm]
  exact strip_tiling m 1 s (Or.inr hm)

theorem two_first (i : ℕ) : (strip 2).ways (2*i) 1 = i+1 := by
  induction i with
  | zero => simp [strip_axis]
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega, ways.eq_4, ways.eq_4, ih,
      strip_base, strip_base]
    simp [e, u, strip, show (2*i+1+1)%2 = 0 by omega]

def twoCount (k s : ℕ) := ∑ j ∈ range (k+1), (j+1) * F (2*k-2*j) s

theorem two_rows (k s : ℕ) : (strip 2).ways (2*k) (2+2*s) = twoCount k s := by
  simpa only [show 1+1=2 by rfl, show 2*k/2=k by omega, two_first, twoCount] using
    strip_even_sum (2*k) 1 s
end Grid

import v3_resume.Grid.CertCost

/-! Every upper bound is relative to strict subrectangles of M × N.
Only the listed bits of p are needed. A split removes its own bit
from each branch before taking the union of the four remaining sets. -/
set_option warningAsError true
namespace Grid.Narrow.Cert
open Board

def Bound (M N w h p z : ℕ) : Prop :=
  M ≤ 23 → Earlier M N → w ≤ M → h ≤ N →
    ∀ b : Board, b.Free w h → Miss b w h p → b.ways w h ≤ z

theorem cap (M N w h : ℕ)
    (ok : ((w.ble 14 && h.ble 16) && (w+h).blt (M+N)) = true) :
    Bound M N w h 0 (smallCap w h) := by
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  intro _ early hw hh b hb _
  rw [smallCap_eq_target w h ok.1.1 ok.1.2]
  exact early w h hw hh ok.2 b hb

theorem axisE (M N w i : ℕ) (ok : i.blt w = true) :
    Bound M N w 0 (bit (pos i 0)) 0 := by
  rw [Nat.blt_eq] at ok
  intro _ _ _ _ b _ hc
  have a := hc.e i ok 0 le_rfl (at_bit _)
  have s := b.flat w
  by_contra! h
  have t := thin_full b.swap w (by rw [ways_swap]; omega) i ok
  change b.e i 0 = 1 at t
  omega

theorem axisU (M N h i : ℕ) (ok : i.blt h = true) :
    Bound M N 0 h (bit (pos 0 i+1)) 0 := by
  rw [Nat.blt_eq] at ok
  intro _ _ _ _ b _ hc
  have a := hc.u 0 le_rfl i ok (at_bit _)
  have s := b.thin h
  by_contra! hh
  have t := thin_full b h (by omega) i ok
  omega

def move (rev : Bool) (p d : ℕ) : ℕ :=
  if rev then p else p <<< d

def stopE (w h k : ℕ) (rev : Bool) :=
  if k ≤ w then bit (if rev then pos (w-k) h else pos (k-1) 0) else 0

def stopU (w h k : ℕ) (rev : Bool) :=
  if k ≤ h then bit ((if rev then pos w (h-k) else pos 0 (k-1)) + 1) else 0

def East (M N w h : ℕ) (rev : Bool) (k p z : ℕ) : Prop :=
  M ≤ 23 → Earlier M N → w ≤ M → h ≤ N →
    ∀ b : Board, b.Free w h → Miss b w h p → ce (fromEnd b w h rev) w h k ≤ z

def North (M N w h : ℕ) (rev : Bool) (k p z : ℕ) : Prop :=
  M ≤ 23 → Earlier M N → w ≤ M → h ≤ N →
    ∀ b : Board, b.Free w h → Miss b w h p → cu (fromEnd b w h rev) w h k ≤ z

theorem east (M N w h : ℕ) (rev : Bool) (k p z : ℕ) (ok : Nat.blt 0 k = true)
    (v : Bound M N (w-k) h p z) :
    East M N w h rev k (move rev p (pos k 0)) z := by
  rw [Nat.blt_eq] at ok
  intro a e hw hh b hb hc
  by_cases kx : k ≤ w
  · cases rev
    · change ce b w h k ≤ z
      rw [ce, ite_eq_left kx]
      exact (bit_mul _ (b.e_le ..)).trans (v a e (by omega) hh (b.off k 0)
        (hb.off _ _ _ _ (by omega) (by omega)) (Miss.off hc (by omega) (by omega)))
    · change ce (b.turn w h) w h k ≤ z
      rw [end_ce _ _ _ _ ok kx]
      exact (bit_mul _ (b.e_le ..)).trans (v a e (by omega) hh b
        (hb.shrink (by omega) le_rfl) (hc.shrink (by omega) le_rfl))
  · simp [ce, kx]

theorem north (M N w h : ℕ) (rev : Bool) (k p z : ℕ) (ok : Nat.blt 0 k = true)
    (v : Bound M N w (h-k) p z) :
    North M N w h rev k (move rev p (pos 0 k)) z := by
  rw [Nat.blt_eq] at ok
  intro a e hw hh b hb hc
  by_cases ky : k ≤ h
  · cases rev
    · change cu b w h k ≤ z
      rw [cu, ite_eq_left ky]
      exact (bit_mul _ (b.u_le ..)).trans (v a e hw (by omega) (b.off 0 k)
        (hb.off _ _ _ _ (by omega) (by omega)) (Miss.off hc (by omega) (by omega)))
    · change cu (b.turn w h) w h k ≤ z
      rw [end_cu _ _ _ _ ok ky]
      exact (bit_mul _ (b.u_le ..)).trans (v a e hw (by omega) b
        (hb.shrink le_rfl (by omega)) (hc.shrink le_rfl (by omega)))
  · simp [cu, ky]

theorem blockE (M N w h : ℕ) (rev : Bool) (k : ℕ) (ok : Nat.blt 0 k = true) :
    East M N w h rev k (stopE w h k rev) 0 := by
  rw [Nat.blt_eq] at ok
  intro _ _ _ _ b _ hc
  by_cases kx : k ≤ w
  · cases rev
    · simp only [stopE, kx, ite_true, Bool.false_eq_true, ite_false] at hc
      simp [fromEnd, ce, kx, hc.e (k-1) (by omega) 0 (by omega) (at_bit _)]
    · simp only [stopE, kx, ite_true] at hc
      change ce (b.turn w h) w h k ≤ 0
      rw [end_ce _ _ _ _ ok kx, hc.e (w-k) (by omega) h le_rfl (at_bit _), zero_mul]
  · simp [ce, kx]

theorem blockU (M N w h : ℕ) (rev : Bool) (k : ℕ) (ok : Nat.blt 0 k = true) :
    North M N w h rev k (stopU w h k rev) 0 := by
  rw [Nat.blt_eq] at ok
  intro _ _ _ _ b _ hc
  by_cases ky : k ≤ h
  · cases rev
    · simp only [stopU, ky, ite_true, Bool.false_eq_true, ite_false] at hc
      simp [fromEnd, cu, ky, hc.u 0 (by omega) (k-1) (by omega) (at_bit _)]
    · simp only [stopU, ky, ite_true] at hc
      change cu (b.turn w h) w h k ≤ 0
      rw [end_cu _ _ _ _ ok ky, hc.u w le_rfl (h-k) (by omega) (at_bit _), zero_mul]
  · simp [cu, ky]

theorem one (M N w h : ℕ) (rev : Bool) (p a q c : ℕ)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true)
    (ev : East M N w h rev 1 p a) (uv : North M N w h rev 1 q c) :
    Bound M N w h (p ||| q) (a+c) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at ok
  intro s e hw hh b hb hc
  rw [← end_eq b w h rev, pair _ ok.1 ok.2]
  exact Nat.add_le_add (ev s e hw hh b hb hc.join.1) (uv s e hw hh b hb hc.join.2)

theorem two (M N w h : ℕ) (rev : Bool) (p a q c r d t f : ℕ)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true)
    (ev : East M N w h rev 1 p a) (uv : North M N w h rev 1 q c)
    (ee : East M N w h rev 2 r d) (uu : North M N w h rev 2 t f) :
    Bound M N w h ((p ||| q) ||| (r ||| t)) (max (a+f) (c+d)) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at ok
  intro s e hw hh b hb hc
  rcases hc.join with ⟨h₁,h₂⟩
  rw [← end_eq b w h rev]
  apply (quad _ ok.1 ok.2 (end_free hb rev)).trans
  exact max_le_max (Nat.add_le_add (ev s e hw hh b hb h₁.join.1) (uu s e hw hh b hb h₂.join.2))
    (Nat.add_le_add (uv s e hw hh b hb h₁.join.2) (ee s e hw hh b hb h₂.join.1))

theorem split (M N i j p a q c r d t f : ℕ)
    (ok : (i.blt M && j.blt N) = true)
    (top : Bound M N M N p a) (right : Bound M N M N q c)
    (bot : Bound M N M N r d) (left : Bound M N M N t f) :
    Bound M N M N
      ((erase p (pos i (j+1)) ||| erase q (pos (i+1) j + 1)) |||
       (erase r (pos i j) ||| erase t (pos i j + 1))) (max (max a c) (max d f)) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at ok
  intro s e hw hh b hb hc
  rcases hc.join with ⟨h₁,h₂⟩
  have h3 := hb i ok.1 j ok.2
  unfold sides at h3
  rcases show b.e i (j+1)=0 ∨ b.u (i+1) j=0 ∨ b.e i j=0 ∨ b.u i j=0 by omega with ht|hr|hb'|hl
  · exact (top s e hw hh b hb (h₁.join.1.restoreE s ok.1.le ht)).trans
      ((le_max_left ..).trans (le_max_left ..))
  · exact (right s e hw hh b hb (h₁.join.2.restoreU s ok.1 hr)).trans
      ((le_max_right ..).trans (le_max_left ..))
  · exact (bot s e hw hh b hb (h₂.join.1.restoreE s ok.1.le hb')).trans
      ((le_max_left ..).trans (le_max_right ..))
  · exact (left s e hw hh b hb (h₂.join.2.restoreU s ok.1.le hl)).trans
      ((le_max_right ..).trans (le_max_right ..))

theorem finish (M N z : ℕ) (ok : ((M.ble 14 && N.ble 16) && z.ble (smallCap M N)) = true)
    (root : Bound M N M N 0 z) : Case M N := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok
  apply Case.of_smallCap ok.1.1 ok.1.2
  intro early b hb
  exact (root (by omega) early le_rfl le_rfl b hb (.empty ..)).trans ok.2

end Grid.Narrow.Cert

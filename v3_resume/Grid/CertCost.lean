import v3_resume.Grid.CertBits
import v3_resume.Grid.Rigidity

/-! Each summand charges the *last* edge of a run of one or two
straight moves, with tariff zero when that run would leave the board. -/
set_option warningAsError true

namespace Grid.Narrow.Cert
open Board

def ce (a : Board) (w h k : ℕ) :=
  if k ≤ w then a.e (k-1) 0 * (a.off k 0).ways (w-k) h else 0

def cu (a : Board) (w h k : ℕ) :=
  if k ≤ h then a.u 0 (k-1) * (a.off 0 k).ways w (h-k) else 0

theorem pair (a : Board) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    a.ways w h = ce a w h 1 + cu a w h 1 := by
  cases w <;> cases h <;> first | omega | simp [ce, cu, first]

theorem forceU (a : Board) {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (hu : a.u 0 0 * a.e 0 1 = 0) :
    a.ways w h ≤ ce a w h 1 + cu a w h 2 := by
  obtain _|m := w
  · omega
  cases h with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [pair _ hw hh]
      apply Nat.add_le_add_left
      simp [cu, first_e, ← Nat.mul_assoc, hu]
    | succ n =>
      rw [plain_exact a m n hu]
      apply Nat.add_le_add
      · simp [ce]
      simp only [cu, Nat.le_add_left, ite_true, Nat.reduceSub]
      rw [Nat.mul_assoc]
      exact bit_mul _ (a.u_le ..)

theorem forceE (a : Board) {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (he : a.marked) :
    a.ways w h ≤ cu a w h 1 + ce a w h 2 := by
  have hx : a.swap.u 0 0 * a.swap.e 0 1 = 0 := he
  have eq : ∀ x y, a.swap.off x y = (a.off y x).swap := fun _ _ => rfl
  have z := forceU a.swap hh hw hx
  simp only [ce, cu, eq, ways_swap] at z
  exact z

theorem quad (a : Board) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) (ha : a.Free w h) :
    a.ways w h ≤ max (ce a w h 1 + cu a w h 2) (cu a w h 1 + ce a w h 2) := by
  by_cases he : a.marked
  · exact (forceE a hw hh he).trans (le_max_right ..)
  obtain _|m := w
  · omega
  obtain _|n := h
  · omega
  exact (forceU a hw hh (a.first_NN ha he)).trans (le_max_left ..)

def fromEnd (b : Board) (w h : ℕ) (rev : Bool) : Board :=
  if rev then b.turn w h else b

theorem end_free {b : Board} {w h : ℕ} (hb : b.Free w h) (rev : Bool) :
    (fromEnd b w h rev).Free w h := by
  cases rev
  · exact hb
  · exact hb.turn

theorem end_eq (b : Board) (w h : ℕ) (rev : Bool) :
    (fromEnd b w h rev).ways w h = b.ways w h := by
  cases rev
  · rfl
  · exact b.turn_full ..

theorem end_ce (b : Board) (w h k : ℕ) (hk : 0 < k) (hf : k ≤ w) :
    ce (b.turn w h) w h k = b.e (w-k) h * b.ways (w-k) h := by
  have ht := (opposite b w h).symm
  rw [ce, ite_eq_left hf, (ht.restrict k 0 (w-k) h (by omega) (by omega)).ways_eq,
    ht.e (k-1) 0 (w-k) h (by omega) (by omega)]

theorem end_cu (b : Board) (w h k : ℕ) (hk : 0 < k) (hf : k ≤ h) :
    cu (b.turn w h) w h k = b.u w (h-k) * b.ways w (h-k) := by
  have ht := (opposite b w h).symm
  rw [cu, ite_eq_left hf, (ht.restrict 0 k w (h-k) (by omega) (by omega)).ways_eq,
    ht.u 0 (k-1) w (h-k) (by omega) (by omega)]

end Grid.Narrow.Cert

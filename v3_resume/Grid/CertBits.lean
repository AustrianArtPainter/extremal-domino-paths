import v3_resume.Grid.NarrowBase
import v3_resume.Grid.Opposite

/-! Local edge requirements. Moving to a subrectangle amounts to translating
the indices of its missing edges. The stride separates all x ≤ 23. -/
set_option warningAsError true
namespace Grid.Narrow.Cert
open Board

def pos (x y : ℕ) : ℕ := 2*x + 48*y
def bit (j : ℕ) : ℕ := 1 <<< j
def erase (p j : ℕ) : ℕ := p ^^^ (p &&& bit j)

structure Miss (b : Board) (w h p : ℕ) : Prop where
  e : ∀ i < w, ∀ j ≤ h, p.testBit (pos i j) → b.e i j = 0
  u : ∀ i ≤ w, ∀ j < h, p.testBit (pos i j + 1) → b.u i j = 0

variable {b : Board} {w h p q : ℕ}

theorem at_bit (i : ℕ) : (bit i).testBit i = true := by
  simp [bit, Nat.shiftLeft_eq]

theorem at_erase {i j : ℕ} (h : p.testBit i) (hne : j ≠ i) :
    (erase p j).testBit i = true := by
  simp [erase, bit, Nat.shiftLeft_eq, Nat.testBit_xor, Nat.testBit_and,
    h, hne]

theorem Miss.empty (b : Board) (w h : ℕ) : Miss b w h 0 := by
  constructor <;> simp

theorem Miss.join (hp : Miss b w h (p ||| q)) : Miss b w h p ∧ Miss b w h q := by
  constructor <;> constructor
  · intro i hi j hj h0
    exact hp.e i hi j hj (by simp [Nat.testBit_or, h0])
  · intro i hi j hj h0
    exact hp.u i hi j hj (by simp [Nat.testBit_or, h0])
  · intro i hi j hj h0
    exact hp.e i hi j hj (by simp [Nat.testBit_or, h0])
  · intro i hi j hj h0
    exact hp.u i hi j hj (by simp [Nat.testBit_or, h0])

theorem Miss.shrink {a c : ℕ} (hp : Miss b w h p) (ha : a ≤ w) (hc : c ≤ h) :
    Miss b a c p :=
  ⟨fun i hi j hj => hp.e i (hi.trans_le ha) j (hj.trans hc),
   fun i hi j hj => hp.u i (hi.trans ha) j (hj.trans_le hc)⟩

theorem Miss.off {a c x y : ℕ} (hp : Miss b w h (p <<< pos x y))
    (ha : x+a ≤ w) (hc : y+c ≤ h) : Miss (b.off x y) a c p := by
  constructor
  · intro i hi j hj ht
    rw [off_e]
    apply hp.e _ (by omega) _ (by omega)
    rw [Nat.testBit_shiftLeft, show pos (x+i) (y+j) - pos x y = pos i j by unfold pos; omega]
    simp [ht, show pos (x+i) (y+j) ≥ pos x y by unfold pos; omega]
  · intro i hi j hj ht
    rw [off_u]
    apply hp.u _ (by omega) _ (by omega)
    rw [Nat.testBit_shiftLeft, show pos (x+i) (y+j)+1 - pos x y = pos i j + 1 by unfold pos; omega]
    simp [ht, show pos (x+i) (y+j)+1 ≥ pos x y by unfold pos; omega]

theorem Miss.restoreE {x y : ℕ} (hp : Miss b w h (erase p (pos x y)))
    (hw : w ≤ 23) (hx : x ≤ w) (hz : b.e x y = 0) : Miss b w h p := by
  constructor
  · intro i hi j hj ht
    by_cases e : pos x y = pos i j
    · unfold pos at e
      have : x=i := by omega
      have : y=j := by omega
      simpa only [*] using hz
    · exact hp.e i hi j hj (at_erase ht e)
  · intro i hi j hj ht
    exact hp.u i hi j hj (at_erase ht (by unfold pos; omega))

theorem Miss.restoreU {x y : ℕ} (hp : Miss b w h (erase p (pos x y + 1)))
    (hw : w ≤ 23) (hx : x ≤ w) (hz : b.u x y = 0) : Miss b w h p := by
  constructor
  · intro i hi j hj ht
    exact hp.e i hi j hj (at_erase ht (by unfold pos; omega))
  · intro i hi j hj ht
    by_cases e : pos x y+1 = pos i j+1
    · unfold pos at e
      have : x=i := by omega
      have : y=j := by omega
      simpa only [*] using hz
    · exact hp.u i hi j hj (at_erase ht e)

end Grid.Narrow.Cert

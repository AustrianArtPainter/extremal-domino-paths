import v3_resume.Grid.CertRule

/-! Mechanical specializations of Cert.one and Cert.two. Regenerate with
finite/circuit/rules.py. Flags select missing or out-of-range summands. -/
set_option warningAsError true
namespace Grid.Narrow.Cert

theorem pack2_0 (M N w h : ℕ) (rev : Bool) (p0 z0 p1 z1 : ℕ)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true)
    (b0 : Bound M N (w-1) h p0 z0)
    (b1 : Bound M N w (h-1) p1 z1) :
    Bound M N w h ((move rev p0 (pos 1 0)) ||| (move rev p1 (pos 0 1))) (z0+z1) :=
  one M N w h rev _ _ _ _ ok
    (east M N w h rev 1 p0 z0 rfl b0)
    (north M N w h rev 1 p1 z1 rfl b1)

theorem pack2_1 (M N w h : ℕ) (rev : Bool) (p1 z1 : ℕ)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true)
    (b1 : Bound M N w (h-1) p1 z1) :
    Bound M N w h ((stopE w h 1 rev) ||| (move rev p1 (pos 0 1))) (0+z1) :=
  one M N w h rev _ _ _ _ ok
    (blockE M N w h rev 1 rfl)
    (north M N w h rev 1 p1 z1 rfl b1)

theorem pack2_2 (M N w h : ℕ) (rev : Bool) (p0 z0 : ℕ)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true)
    (b0 : Bound M N (w-1) h p0 z0) :
    Bound M N w h ((move rev p0 (pos 1 0)) ||| (stopU w h 1 rev)) (z0+0) :=
  one M N w h rev _ _ _ _ ok
    (east M N w h rev 1 p0 z0 rfl b0)
    (blockU M N w h rev 1 rfl)

theorem pack2_3 (M N w h : ℕ) (rev : Bool)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true) :
    Bound M N w h ((stopE w h 1 rev) ||| (stopU w h 1 rev)) (0+0) :=
  one M N w h rev _ _ _ _ ok
    (blockE M N w h rev 1 rfl)
    (blockU M N w h rev 1 rfl)

theorem pack4_0 (M N w h : ℕ) (rev : Bool) (p0 z0 p1 z1 p2 z2 p3 z3 : ℕ)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true)
    (b0 : Bound M N (w-1) h p0 z0)
    (b1 : Bound M N w (h-1) p1 z1)
    (b2 : Bound M N (w-2) h p2 z2)
    (b3 : Bound M N w (h-2) p3 z3) :
    Bound M N w h (((move rev p0 (pos 1 0)) ||| (move rev p1 (pos 0 1))) ||| ((move rev p2 (pos 2 0)) ||| (move rev p3 (pos 0 2)))) (max (z0+z3) (z1+z2)) :=
  two M N w h rev _ _ _ _ _ _ _ _ ok
    (east M N w h rev 1 p0 z0 rfl b0)
    (north M N w h rev 1 p1 z1 rfl b1)
    (east M N w h rev 2 p2 z2 rfl b2)
    (north M N w h rev 2 p3 z3 rfl b3)

theorem pack4_4 (M N w h : ℕ) (rev : Bool) (p0 z0 p1 z1 p3 z3 : ℕ)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true)
    (b0 : Bound M N (w-1) h p0 z0)
    (b1 : Bound M N w (h-1) p1 z1)
    (b3 : Bound M N w (h-2) p3 z3) :
    Bound M N w h (((move rev p0 (pos 1 0)) ||| (move rev p1 (pos 0 1))) ||| ((stopE w h 2 rev) ||| (move rev p3 (pos 0 2)))) (max (z0+z3) (z1+0)) :=
  two M N w h rev _ _ _ _ _ _ _ _ ok
    (east M N w h rev 1 p0 z0 rfl b0)
    (north M N w h rev 1 p1 z1 rfl b1)
    (blockE M N w h rev 2 rfl)
    (north M N w h rev 2 p3 z3 rfl b3)

theorem pack4_8 (M N w h : ℕ) (rev : Bool) (p0 z0 p1 z1 p2 z2 : ℕ)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true)
    (b0 : Bound M N (w-1) h p0 z0)
    (b1 : Bound M N w (h-1) p1 z1)
    (b2 : Bound M N (w-2) h p2 z2) :
    Bound M N w h (((move rev p0 (pos 1 0)) ||| (move rev p1 (pos 0 1))) ||| ((move rev p2 (pos 2 0)) ||| (stopU w h 2 rev))) (max (z0+0) (z1+z2)) :=
  two M N w h rev _ _ _ _ _ _ _ _ ok
    (east M N w h rev 1 p0 z0 rfl b0)
    (north M N w h rev 1 p1 z1 rfl b1)
    (east M N w h rev 2 p2 z2 rfl b2)
    (blockU M N w h rev 2 rfl)

theorem pack4_12 (M N w h : ℕ) (rev : Bool) (p0 z0 p1 z1 : ℕ)
    (ok : (Nat.blt 0 w && Nat.blt 0 h) = true)
    (b0 : Bound M N (w-1) h p0 z0)
    (b1 : Bound M N w (h-1) p1 z1) :
    Bound M N w h (((move rev p0 (pos 1 0)) ||| (move rev p1 (pos 0 1))) ||| ((stopE w h 2 rev) ||| (stopU w h 2 rev))) (max (z0+0) (z1+0)) :=
  two M N w h rev _ _ _ _ _ _ _ _ ok
    (east M N w h rev 1 p0 z0 rfl b0)
    (north M N w h rev 1 p1 z1 rfl b1)
    (blockE M N w h rev 2 rfl)
    (blockU M N w h rev 2 rfl)

end Grid.Narrow.Cert

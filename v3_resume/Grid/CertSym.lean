import v3_resume.Grid.CertRule

/-! For a square the right and left branches at (0,0) are the
transposes of the top and bottom branches respectively. -/
set_option warningAsError true
namespace Grid.Narrow.Cert
open Board

theorem square (M p a q c : ℕ) (ok : Nat.blt 0 M = true)
    (top : Bound M M M M p a) (bot : Bound M M M M q c)
    (clear : (erase p (pos 0 1) ||| erase q (pos 0 0)) = 0) :
    Bound M M M M 0 (max a c) := by
  rw [Nat.blt_eq] at ok
  intro s early hw hh b hb hc
  have h : ∀ d : Board, d.Free M M → (d.e 0 1 = 0 ∨ d.e 0 0 = 0) → d.ways M M ≤ max a c := by
    intro d hd hm
    have m : Miss d M M (erase p (pos 0 1) ||| erase q (pos 0 0)) := clear.symm ▸ Miss.empty d M M
    rcases hm with et | eb
    · exact (top s early hw hh d hd (m.join.1.restoreE s (by omega) et)).trans (le_max_left ..)
    · exact (bot s early hw hh d hd (m.join.2.restoreE s (by omega) eb)).trans (le_max_right ..)
  have h3 := hb 0 ok 0 ok
  simp only [sides, Nat.zero_add] at h3
  rcases show (b.e 0 1=0 ∨ b.e 0 0=0) ∨ (b.u 1 0=0 ∨ b.u 0 0=0) by omega with he | hu
  · exact h b hb he
  · rw [← ways_swap b]
    exact h b.swap hb.swap hu

end Grid.Narrow.Cert

import v3_resume.Grid.Borders

/-! Fill horizontal gaps across unused points. A new horizontal edge
has a previously unused endpoint, so cannot complete a frame. -/
set_option warningAsError true
namespace Grid.Board
variable {b : Board} {m n : ℕ}

noncomputable def bridge (b : Board) (m n : ℕ) : Board := by
  classical
  exact ⟨fun i j => decide (b.e i j=1 ∨ ¬b.Live m n i j ∨ ¬b.Live m n (i+1) j),b.north⟩

theorem on_bridge (b : Board) (m n i j : ℕ) :
    (b.bridge m n).e i j = 1 ↔ b.e i j=1 ∨ ¬b.Live m n i j ∨ ¬b.Live m n (i+1) j := by
  classical
  simp [bridge,e]

theorem bridge_adds (b : Board) (m n : ℕ) : b.Adds (b.bridge m n) :=
  ⟨fun _ _ he => (on_bridge ..).mpr (.inl he),fun _ _ hu => hu⟩

theorem bridge_free (hf : b.Free m n) (hs : b.Supported m n) :
    (b.bridge m n).Free m n := by
  intro i hi j hj
  have h := hf i hi j hj
  have h0 := (b.bridge m n).e_le i j
  have h1 := (b.bridge m n).e_le i (j+1)
  have u0 := b.u_le i j
  have u1 := b.u_le (i+1) j
  unfold sides at h ⊢
  change (b.bridge m n).e i j + b.u i j + (b.bridge m n).e i (j+1) + b.u (i+1) j ≤ 3
  by_contra hbad
  have l := hs.north i j (by omega)
  have r := hs.north (i+1) j (by omega)
  have close (k : ℕ) (h0 : b.Live m n i k) (h1 : b.Live m n (i+1) k)
      (he : (b.bridge m n).e i k = 1) : b.e i k = 1 :=
    ((on_bridge ..).mp he).resolve_right (not_or.mpr ⟨not_not.mpr h0,not_not.mpr h1⟩)
  have hl := close j l.1 r.1 (by omega)
  have hr := close (j+1) l.2 r.2 (by omega)
  omega

theorem bridge_back (hs : b.Supported m n) (hv : ∀ j<n, b.u m j = 1)
    (i j : ℕ) (hi : i≤m) (hj : j≤n) :
    (b.bridge m n).Back m n i j := by
  have ha := bridge_adds b m n
  induction hi using Nat.decreasingInduction with
  | self =>
    by_cases h : j=n
    · subst j
      exact .done
    · exact ha.back (hs.north m j (hv j (by omega))).1.2
  | of_succ i _ ih =>
    by_cases h : b.Live m n i j
    · exact ha.back h.2
    · exact .east ((on_bridge ..).mpr (.inr (.inl h))) ih

theorem every_point (hf : b.Free m n) (hs : b.Supported m n) (hc : b.Closed m n)
    (hn : 0<n) (hv : ∀ j<n, b.u 0 j = 1 ∧ b.u m j=1)
    (i j : ℕ) (hi : i≤m) (hj : j≤n) : b.Live m n i j := by
  induction i with
  | zero =>
    cases j with
    | zero => exact (hs.north _ _ (hv 0 hn).1).1
    | succ j => exact (hs.north _ _ (hv j hj).1).2
  | succ i ih =>
    by_contra hu
    have ha := bridge_adds b m n
    have ed := (on_bridge b m n i j).mpr (.inr (.inr hu))
    have hp := (ih (by omega)).1.mono (ha.mono i j)
    have sb := bridge_back hs (fun x hx => (hv x hx).2) (i+1) j hi hj
    have he : b.e i j = 1 := hc.edge_of_use (bridge_free hf hs) ha (sb.used_e hp ed)
    exact hu (hs.east _ _ he).2

theorem Live.outgoing {i j : ℕ} (h : b.Live m n i j) (hi : i<m) :
    b.e i j = 1 ∨ b.u i j = 1 := by
  cases h.2 with
  | done => omega
  | east e _ => exact .inl e
  | north e _ => exact .inr e

theorem Live.incoming {i j : ℕ} (h : b.Live m n (i+1) (j+1)) :
    b.e i (j+1) = 1 ∨ b.u (i+1) j = 1 := by
  have ht := Finset.card_pos.mpr h.1
  have he := b.e_le i (j+1)
  have hu := b.u_le (i+1) j
  rw [card_words,ways] at ht
  by_cases hz : b.e i (j+1) = 1
  · exact .inl hz
  · have h0 : b.e i (j+1) = 0 := by omega
    rw [h0,Nat.mul_zero,zero_add] at ht
    have := Nat.pos_of_mul_pos_left ht
    omega

end Grid.Board

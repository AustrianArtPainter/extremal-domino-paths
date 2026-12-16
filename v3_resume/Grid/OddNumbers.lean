import v3_resume.Grid.ConvBound

/-! Numerical inequalities for odd heights. The function U measures the
correction to the odd benchmark J, just as C does for F. -/
set_option warningAsError true

namespace Grid

def U (m s : ℕ) := S m s - J m s

theorem S_eq_J_add_U (m s : ℕ) : S m s = J m s + U m s :=
  (Nat.add_sub_of_le (J_le_S m s)).symm

@[simp] theorem U_zero (s : ℕ) : U 0 s = 0 := by simp [U]
theorem U_one (s : ℕ) : U 1 s = 0 := by simp [U, S_one, J_one]

theorem U_pascal (m s : ℕ) : U (m+1) (s+1) = U m (s+1) + U (m+1) s := by
  have h := S_pascal m s
  rw [S_eq_J_add_U, S_eq_J_add_U, S_eq_J_add_U, J_pascal] at h
  omega

theorem U_step (m s : ℕ) : U (m+2) s = C (m+2) s + U m s := by
  have h := S_step m s
  rw [S_eq_J_add_U, S_eq_J_add_U, R_eq_F_add_C, J_step] at h
  omega

theorem U_two (s : ℕ) : U 2 s = 0 := by rw [U_step 0, C_two, U_zero]

theorem U_mono_s (m s : ℕ) : U m s ≤ U m (s+1) := by
  cases m with
  | zero => simp
  | succ m => rw [U_pascal]; exact Nat.le_add_left _ _

theorem U_mono (m s : ℕ) : U m s ≤ U (m+1) s := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [U_one, U_two]
  | more m h _ =>
    rw [U_step m, U_step (m+1)]
    exact Nat.add_le_add (C_mono (m+2) s) h

theorem F_height_2 (k r : ℕ) (h : k ≤ r) : F k r ≤ 2 * F k (r-1) := by
  by_cases hr : 1 ≤ r
  · simpa only [Nat.one_mul] using F_ratio_height k r 1 2 hr (by omega)
  · rw [show k = 0 by omega, F_zero, F_zero]; decide

theorem P_ge (k r : ℕ) (hk : 2 ≤ k) (hr : 2*k ≤ r) :
    F (k-2) r ≤ F (k-1) (r-2) := by
  have h := F_gap_ratio k r (by omega) hr
  have h' := F_triple (k-1) r (by omega) (by omega)
  rw [show k-1-1=k-2 by omega] at h'
  omega

theorem F_height_32 (k r : ℕ) (h : 2*k ≤ r) : 2 * F k r ≤ 3 * F k (r-1) := by
  by_cases hr : 1 ≤ r
  · exact F_ratio_height k r 2 3 hr (by omega)
  · rw [show k = 0 by omega, F_zero, F_zero]; decide

theorem F_mono_s (m : ℕ) {s t : ℕ} (h : s ≤ t) : F m s ≤ F m t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ht =>
    cases m with
    | zero => simp
    | succ m => rw [F_pascal]; exact ht.trans (Nat.le_add_left _ _)

theorem F_dbl (k v : ℕ) (h : k+1 ≤ v) : 2 * F k v ≤ F (k+1) v := by
  simpa only [Nat.add_sub_cancel] using F_scale (k+1) v 1 (by omega) (by omega)

theorem C_dbl (k v : ℕ) (h : k ≤ v) : 2 * C k v ≤ C (k+1) v := by
  match k with
  | 0 => simp
  | 1 => simp [C_one]
  | 2 => simp [C_two]
  | k+3 =>
    have hc₁ := C_dbl (k+1) v (by omega)
    have hc₂ := C_dbl (k+2) v (by omega)
    have hf := F_dbl k v (by omega)
    rw [show k+1+1=k+2 by omega] at hc₁
    rw [show k+2+1=k+3 by omega] at hc₂
    conv_lhs => rw [C_step]
    conv_rhs => rw [C_step (k+1)]
    rw [show k+1+2=k+3 by omega, show k+1+1=k+2 by omega]
    omega

theorem S_dbl (k v : ℕ) (h : k+1 ≤ v) : 2 * S k v ≤ S (k+1) v := by
  rw [S_eq_F_add_C, S_eq_F_add_C]
  have hc := C_dbl (k+1) v h
  have hf := F_dbl k v h
  omega

private theorem F_spacing (n r v : ℕ) (hn : 2 ≤ n) (hr : 2*n ≤ r) (hv : r-1 ≤ v) :
    10 * F (n-1) v + 2 * F (n-1) r ≤ 5 * F n v := by
  by_cases hn' : n = 2
  · subst n
    have h := F_ratio 2 v 5 2 (by omega) (by omega)
    rw [show 2-1=1 by decide, F_one] at h
    rw [show 2-1=1 by decide, F_one, F_one]
    omega
  · have h := F_ratio n v 8 3 (by omega) (by omega)
    have h' := F_height_32 (n-1) r (by omega)
    have h'' := F_mono_s (n-1) hv
    omega

theorem S_spacing (n r v : ℕ) (hn : 2 ≤ n) (hr : 2*n ≤ r) (hv : r-1 ≤ v) :
    10 * S (n-1) v + 2 * F (n-1) r ≤ 5 * S n v := by
  have hc := C_dbl n v (by omega)
  have hf := F_spacing n r v hn hr hv
  rw [S_eq_F_add_C, S_eq_F_add_C, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  omega

theorem U_small (m r : ℕ) (hm : 3 ≤ m) (h : r < 2*(m-1)) :
    F (m-2) r ≤ 4 * U m r := by
  have hf := F_ratio_rev (m-2) r 1 4 (by omega) (by omega)
  rw [Nat.one_mul, show m-2-1=m-3 by omega] at hf
  have hc := C_step (m-3) r
  have hu := U_step (m-2) r
  rw [Nat.sub_add_cancel hm] at hc
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at hu
  omega

/-- The correction U is no more than twice C at the same width. -/
theorem U_le_two_C (m r : ℕ) : U m r ≤ 2 * C m r := by
  match m with
  | 0 => simp
  | 1 => simp [U_one]
  | m+2 =>
    have h := S_eq_F_add_C (m+2) r
    rw [S_eq_J_add_U, J_step, C_step m] at h
    have hf := F_le_J m r
    have hc := C_mono (m+1) r
    rw [show m+1+1=m+2 by omega] at hc
    omega

private theorem C_eight (k r : ℕ) (h : 7*k ≤ r) :
    55 * C (k+2) r ≤ 8 * F k r := by
  match k with
  | 0 => simp [C_two]
  | k+1 =>
    have hc₁ : 55 * C (k+1) r ≤ F k r := C_ratio (k+1) r 7 (by decide) (by omega)
    have hc₂ : 55 * C (k+2) r ≤ F (k+1) r := C_ratio (k+2) r 7 (by decide) (by omega)
    have hf : 8 * F k r ≤ F (k+1) r := F_scale (k+1) r 7 (by omega) h
    rw [C_step k]
    omega

theorem U_large (m r : ℕ) (hm : 2 ≤ m) (h : 7*(m-2) ≤ r) :
    13 * U m r < 2 * F (m-2) r := by
  match m with
  | 0 | 1 => omega
  | 2 => simp [U_two]
  | k+3 =>
    rw [show k+3-2=k+1 by omega] at h ⊢
    have hf : 8 * F k r ≤ F (k+1) r := F_scale (k+1) r 7 (by omega) h
    have hp := F_pos k r
    have hc₁ : 55 * C (k+1) r ≤ F k r := C_ratio (k+1) r 7 (by decide) (by omega)
    have hc₂ := C_eight k r (by omega)
    have hu := U_le_two_C (k+1) r
    rw [U_step (k+1), C_step k]
    omega

end Grid

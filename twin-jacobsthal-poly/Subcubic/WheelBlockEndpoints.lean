import Subcubic.WheelBlocks

/-! Floor endpoints and the uniform logarithmic comparison for complete blocks. -/
namespace Subcubic

noncomputable def wheelBlockLo (W : ℝ) (B p : ℕ) : ℕ := ⌊W/((B:ℝ)*p^2)⌋₊+1
noncomputable def wheelBlockHi (W : ℝ) (B p : ℕ) : ℕ := ⌊W/((B:ℝ)*p)⌋₊

theorem wheel_block_member {W : ℝ} {B p k r : ℕ}
    (hW : 0 ≤ W) (hB : 0 < B) (hp : 0 < p)
    (hk : k ∈ Finset.Ico (wheelBlockLo W B p) (wheelBlockHi W B p))
    (hr : 0 < r ∧ r ≤ B) (hc : r.Coprime B)
    (hcover : ∀ q : ℕ, q.Prime → q < p → q ∣ B) :
    WheelBase W p (k*B+r) := by
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  obtain ⟨hklo,hkhi⟩ := Finset.mem_Ico.mp hk
  have hlow := Nat.lt_floor_add_one (W/((B:ℝ)*p^2))
  have hkl : (wheelBlockLo W B p:ℝ) ≤ k := by exact_mod_cast hklo
  have hkh : (k:ℝ)+1 ≤ wheelBlockHi W B p := by exact_mod_cast hkhi
  have hhigh := Nat.floor_le (div_nonneg hW (mul_pos hBR hpR).le)
  change (wheelBlockHi W B p:ℝ) ≤ W/((B:ℝ)*p) at hhigh
  have hlow' : W/((B:ℝ)*p^2) < k := by
    dsimp [wheelBlockLo] at hkl
    push_cast at hkl
    linarith
  have hlo : W/(p:ℝ)^2 < (k*B+r:ℕ) := by
    have hl := (div_lt_iff₀ (mul_pos hBR (sq_pos_of_pos hpR))).mp hlow'
    apply (div_lt_iff₀ (sq_pos_of_pos hpR)).mpr
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr.1
    push_cast
    nlinarith [mul_pos hr0 (sq_pos_of_pos hpR)]
  have hhi : ((k*B+r:ℕ):ℝ) ≤ W/p := by
    have hh := (le_div_iff₀ (mul_pos hBR hpR)).mp (hkh.trans hhigh)
    apply (le_div_iff₀ hpR).mpr
    have hrB : (r:ℝ) ≤ B := by exact_mod_cast hr.2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hrB hpR.le]
  apply wheelBase_of_coprime hlo hhi _ hcover
  simpa only [Nat.add_comm] using (Nat.coprime_add_mul_right_left r B k).mpr hc

theorem wheel_block_endpoints_order {W : ℝ} {B p : ℕ}
    (hB : 0 < B) (hp : 2 ≤ p) (hW : 2*(B:ℝ)*p^2 ≤ W) :
    wheelBlockLo W B p ≤ wheelBlockHi W B p := by
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hW0 : 0 ≤ W := le_trans (by positivity) hW
  have hl := Nat.floor_le (div_nonneg hW0 (by positivity : 0 ≤ (B:ℝ)*p^2))
  apply Nat.le_floor
  change (↑(⌊W/((B:ℝ)*p^2)⌋₊+1):ℝ) ≤ W/((B:ℝ)*p)
  push_cast
  have hA : (2:ℝ) ≤ W/((B:ℝ)*p^2) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have he : W/((B:ℝ)*p) = (W/((B:ℝ)*p^2))*p := by field_simp; ring
  rw [he]
  nlinarith

theorem wheel_block_ratio_lower {W : ℝ} {B p : ℕ}
    (hW : 0 < W) (hB : 0 < B) (hp : 0 < p) :
    (p:ℝ)*W/(W+2*B*p^2) ≤
      ((wheelBlockHi W B p:ℝ)+1)/((wheelBlockLo W B p:ℝ)+1) := by
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hl := Nat.floor_le (div_nonneg hW.le (by positivity : 0 ≤ (B:ℝ)*p^2))
  have hh := Nat.lt_floor_add_one (W/((B:ℝ)*p))
  have hden : (wheelBlockLo W B p:ℝ)+1 ≤ W/((B:ℝ)*p^2)+2 := by
    dsimp [wheelBlockLo]
    push_cast
    linarith
  have hnum : W/((B:ℝ)*p) ≤ (wheelBlockHi W B p:ℝ)+1 := hh.le
  have h := div_le_div₀ (by positivity : (0:ℝ) ≤ (wheelBlockHi W B p:ℝ)+1)
    hnum (by positivity : (0:ℝ) < (wheelBlockLo W B p:ℝ)+1) hden
  have he : (W/((B:ℝ)*p))/(W/((B:ℝ)*p^2)+2) =
      (p:ℝ)*W/(W+2*B*p^2) := by field_simp; ring
  rwa [he] at h

theorem wheel_ratio_mono {W V : ℝ} {B p : ℕ}
    (hV : 0 < V) (hW : V ≤ W) (hB : 0 < B) (hp : 0 < p) :
    (p:ℝ)*V/(V+2*B*p^2) ≤ (p:ℝ)*W/(W+2*B*p^2) := by
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hW0 := hV.trans_le hW
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hW) (by positivity : (0:ℝ) ≤ 2*B*p^3)]

end Subcubic

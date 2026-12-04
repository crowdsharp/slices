import TwinJacobsthal.Pass143Stability
import TwinJacobsthal.Pass143RenewalCertificate
import TwinJacobsthal.Pass143HighRenewal
namespace TwinJacobsthal.Pass143
open Set Pass103 Pass107 Pass102.J0Mesh
noncomputable section

theorem arithmetic_high_cell {q i : ℕ} (hq : Real.exp 600000+1≤(q:ℝ)) (hi : i<160)
    {x : ℝ} (hx : x∈Icc (node i) (node (i+1))) :
    err q x ≤ allowance i := by
  have h1 : (1:ℝ)≤q := by linarith [Real.add_one_le_exp (600000:ℝ)]
  exact stability_with_seed allowance (70/1000000) (300/1000000) (12/1000000) seed0 seed1 allowance_step (E:=err q) (fun _ => abs_nonneg _) (err_integrable h1)
    (fun _ h => err_bound q h) (fun _ h => by simpa only [show (70/10^6:ℝ)=70/1000000 by norm_num] using err_seed0_high hq h) (fun _ h => by simpa only [show (300/10^6:ℝ)=300/1000000 by norm_num] using err_seed1_high hq h)
    (fun _ h => err_renewal_high hq h) i hi x hx

theorem arithmetic_high_through_five {q : ℕ} (hq : Real.exp 600000+1≤(q:ℝ))
    {x : ℝ} (hx : 0≤x) (hu : x≤5) :
    |arithmetic q x-model coefficient x|≤969/1000000 := by
  let k := ⌊32*x⌋₊
  let i := min k 159
  have hi : i<160 := by dsimp [i]; omega
  have hl : node i≤x := by
    have h : (i:ℝ)≤k := by exact_mod_cast (min_le_left k 159)
    have hh := Nat.floor_le (show 0≤32*x by positivity)
    change (k:ℝ)≤32*x at hh
    unfold node; linarith
  have hh : x≤node (i+1) := by
    by_cases hk : k≤159
    · have h := Nat.lt_floor_add_one (32*x)
      change 32*x<(k:ℝ)+1 at h
      simp only [node,i,min_eq_left hk,Nat.cast_add_one]; linarith
    · have h : i=159 := min_eq_right (by omega)
      rw [h]; norm_num [node]; exact hu
  exact (arithmetic_high_cell hq hi ⟨hl,hh⟩).trans (allowance_upper hi)

theorem signed_high_through_five {q : ℕ} (hq : Real.exp 600000+1≤(q:ℝ))
    {x : ℝ} (hx : 0≤x) (hu : x≤5) :
    |Pass101.signedFour q ((q:ℝ)^x)-model coefficient x|≤970/1000000 := by
  have hq₆ : Real.exp 6000 ≤ (q:ℝ) := (Real.exp_le_exp.mpr
    (by norm_num : (6000:ℝ)≤600000)).trans (by linarith)
  have h := abs_le.mp (arithmetic_high_through_five hq hx hu)
  have g := arithmetic_signed_gap hq₆ hu
  exact abs_le.mpr ⟨by linarith only [h.1,g.2],by linarith only [h.2,g.1]⟩

end
end TwinJacobsthal.Pass143

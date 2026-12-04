import TwinJacobsthal.Pass107Volterra
import TwinJacobsthal.Pass107Certificate
import TwinJacobsthal.Pass107Arithmetic
namespace TwinJacobsthal.Pass107
open Set Pass103 Pass102.J0Mesh
noncomputable section

theorem signed_cell {q i : ℕ} (hq : Real.exp 6000≤(q:ℝ)) (hi : i<160)
    {x : ℝ} (hx : x∈Icc (node i) (node (i+1))) :
    -(allowance i+1/1000000000)≤Pass101.signedFour q ((q:ℝ)^x)-model coefficient x ∧
    Pass101.signedFour q ((q:ℝ)^x)-model coefficient x≤allowance i := by
  have h1 : (1:ℝ)≤q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have h := stability allowance seed0 seed1 allowance_step (E:=err q) (fun _ => abs_nonneg _) (err_integrable h1)
    (fun _ h => err_bound q h) (fun _ h => err_seed0 hq h) (fun _ h => err_seed1 hq h)
    (fun _ h => err_renewal hq h) i hi x hx
  have h5 : x≤5 := by
    have hu := hx.2
    have hix : (i:ℝ)≤159 := by exact_mod_cast (show i≤159 by omega)
    unfold node at hu; push_cast at hu; linarith
  have g := arithmetic_signed_gap hq h5
  exact ⟨by linarith only [(abs_le.mp h).1,g.2],by linarith only [(abs_le.mp h).2,g.1]⟩

theorem signed_through_five {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {x : ℝ} (hx : 0≤x) (hu : x≤5) :
    |Pass101.signedFour q ((q:ℝ)^x)-model coefficient x|≤8706/1000000 := by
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
  have h := signed_cell hq hi ⟨hl,hh⟩
  exact abs_le.mpr ⟨by linarith only [h.1,allowance_upper hi],by linarith only [h.2,allowance_upper hi]⟩

/-- All 10,241 printed continuous mesh enclosures now transfer to the
actual signed arithmetic sum with a uniform additive allowance. -/
theorem signed_all_nodes {q i : ℕ} (hq : Real.exp 6000≤(q:ℝ)) (hi : i≤10240) :
    let x := (i:ℝ)/grid
    (lower i:ℝ)/scale-8706/1000000≤Pass101.signedFour q ((q:ℝ)^x) ∧
    Pass101.signedFour q ((q:ℝ)^x)≤(upper i:ℝ)/scale+8706/1000000 := by
  have hg : (0:ℝ)<grid := by norm_num [grid]
  have hu : (i:ℝ)/grid≤5 := (div_le_iff₀ hg).mpr (by norm_num [grid]; exact_mod_cast hi)
  have hs := abs_le.mp (signed_through_five hq (by positivity) hu)
  have hm := model_nodes i hi
  constructor <;> linarith only [hm.1,hm.2,hs.1,hs.2]

theorem signed_five_lower {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) :
    (982048/1000000:ℝ)≤Pass101.signedFour q ((q:ℝ)^5) := by
  have h := (abs_le.mp (signed_through_five hq (show (0:ℝ)≤5 by norm_num) le_rfl)).1
  rw [show (q:ℝ)^(5:ℝ)=(q:ℝ)^5 by exact Real.rpow_natCast ..] at h
  linarith only [h,model_at_five.1]

end
end TwinJacobsthal.Pass107

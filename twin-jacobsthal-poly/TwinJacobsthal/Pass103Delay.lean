import TwinJacobsthal.Pass103Comparison
import Mathlib.Tactic.Ring

namespace TwinJacobsthal.Pass103
open TwinJacobsthal.Pass102.J0Mesh
noncomputable section

/-- The enclosure in unscaled physical coordinates. The normalized state
y(u) = j(u)/u² for u>0 has a continuous extension to zero. -/
theorem delay_enclosure (j y : ℝ → ℝ)
    (hrel : ∀ u ∈ Set.Icc (0:ℝ) 5, j u = y u*u^2)
    (hstart : ∀ u ∈ Set.Icc (0:ℝ) 1, (cLower:ℝ)/scale≤y u ∧ y u≤(cUpper:ℝ)/scale)
    (hmono : MonotoneOn j (Set.Icc 0 5))
    (hcont : ContinuousOn y (Set.Icc 1 5))
    (hder : ∀ u ∈ Set.Ioo (1:ℝ) 5, HasDerivAt y (-2*j (u-1)/u^3) u)
    (i : ℕ) (hi : i≤10240) :
    (lower i:ℝ)/scale ≤ j ((i:ℝ)/grid) ∧ j ((i:ℝ)/grid) ≤ (upper i:ℝ)/scale := by
  let J := fun t : ℝ => (scale:ℝ)*j (t/grid)
  let Y := fun t : ℝ => (scale:ℝ)*y (t/grid)
  have hg : 0<(grid:ℝ) := by norm_num [grid]
  have hs : 0<(scale:ℝ) := by norm_num [scale]
  have h5 : 5*(grid:ℝ)=10240 := by norm_num [grid]
  have inI {t : ℝ} (h : t∈Set.Icc (0:ℝ) 10240) : t/(grid:ℝ)∈Set.Icc (0:ℝ) 5 :=
    ⟨div_nonneg h.1 hg.le,(div_le_iff₀ hg).mpr (h5.symm ▸ h.2)⟩
  have R := enclose_nodes J Y (fun k hk => by
    dsimp [J,Y]
    rw [hrel _ (inI ⟨Nat.cast_nonneg _,by exact_mod_cast hk⟩)]
    ring) (fun k hk => by
    obtain ⟨lo,up⟩ := hstart ((k:ℝ)/grid)
      ⟨by positivity,(div_le_iff₀ hg).mpr (by simpa using (show (k:ℝ)≤grid by exact_mod_cast hk))⟩
    simpa [Y,mul_comm] using And.intro ((div_le_iff₀ hs).mp lo) ((le_div_iff₀ hs).mp up))
    (fun a ha b hb hab => mul_le_mul_of_nonneg_left
      (hmono (inI ha) (inI hb) (div_le_div_of_nonneg_right hab hg.le)) hs.le)
    (fun k hk hk' => by
      let a := (k:ℝ)/grid
      let b := ((k:ℝ)+1)/grid
      have hab : a<b := (div_lt_div_iff_of_pos_right hg).mpr (by linarith)
      have ha : 1≤a := (le_div_iff₀ hg).mpr (by simpa using (show (grid:ℝ)≤k by exact_mod_cast hk))
      have hb : b≤5 := (div_le_iff₀ hg).mpr (by rw [h5]; exact_mod_cast hk')
      obtain ⟨v,hv,H⟩ := exists_hasDerivAt_eq_slope y (fun u => -2*j (u-1)/u^3) hab
        (hcont.mono (fun x hx => ⟨ha.trans hx.1,hx.2.trans hb⟩))
        (fun x hx => hder x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
      refine ⟨v*grid,(div_le_iff₀ hg).mp hv.1.le,(le_div_iff₀ hg).mp hv.2.le,?_⟩
      have hv0 : v≠0 := by linarith [hv.1]
      have H' := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp H
      dsimp [a,b] at H'
      dsimp [J,Y]
      push_cast
      rw [show (v*(grid:ℝ)-grid)/grid=v-1 by field_simp; ring]
      have hba : ((k:ℝ)+1)/grid-k/grid=1/(grid:ℝ) := by ring
      rw [hba] at H'
      field_simp [hg.ne',hv0] at H' ⊢
      linear_combination (scale:ℝ)*grid^2*H') i hi
  obtain ⟨lo,up⟩ := R.2
  exact ⟨(div_le_iff₀ hs).mpr (by simpa [J,mul_comm] using lo),
    (le_div_iff₀ hs).mpr (by simpa [J,mul_comm] using up)⟩

end
end TwinJacobsthal.Pass103

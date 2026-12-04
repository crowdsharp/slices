import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

namespace TwinJacobsthal.Pass103
open Set
noncomputable section

/-- The dimension-two delay equation preserves strict increase from its initial
quadratic arc. A first failure of the lag-one gap would have strictly positive
derivative up to that point, contradicting the failed gap itself. -/
theorem increasing_of_delay (j : ℝ → ℝ) (hc : ContinuousOn j (Icc 0 5))
    (hbase : StrictMonoOn j (Icc 0 1))
    (hd : ∀ u ∈ Ioo (1:ℝ) 5, HasDerivAt j (2*(j u-j (u-1))/u) u) :
    StrictMonoOn j (Icc 0 5) := by
  let B := {x ∈ Icc (1:ℝ) 5 | j x ≤ j (x-1)}
  have hsub : B ⊆ Icc 1 5 := fun _ h => h.1
  have hclosed : IsClosed B := isClosed_Icc.isClosed_le
    (hc.mono (Icc_subset_Icc (by norm_num) le_rfl))
    (hc.comp (continuousOn_id.sub continuousOn_const) (fun x hx =>
      ⟨by change 0≤x-1; linarith [hx.1],by change x-1≤5; linarith [hx.2]⟩))
  have large {a : ℝ} (ha : a≤5) (good : ∀ x ∈ Ioo 1 a, j (x-1)<j x) :
      StrictMonoOn j (Icc 1 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (hc.mono (Icc_subset_Icc (by norm_num) ha))
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x ⟨hx.1,hx.2.trans_le ha⟩).deriv]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr (good x hx))) (by linarith [hx.1])
  have noBad : ∀ x, x ∉ B := by
    intro x hx
    obtain ⟨a,hm,least⟩ := (isCompact_Icc.of_isClosed_subset hclosed hsub).exists_isLeast ⟨x,hx⟩
    have h1 := (hsub hm).1
    have h5 := (hsub hm).2
    have bad : j a≤j (a-1) := hm.2
    have inc := large h5 (fun u hu => lt_of_not_ge (fun h => (not_le.mpr hu.2)
      (least (show u∈B from ⟨⟨hu.1.le,hu.2.le.trans h5⟩,h⟩))))
    by_cases hh : 1≤a-1
    · exact (not_lt_of_ge bad) (inc ⟨hh,by linarith⟩ ⟨h1,le_rfl⟩ (by linarith))
    · have h := hbase ⟨by linarith,le_of_not_ge hh⟩ ⟨by norm_num,le_rfl⟩ (lt_of_not_ge hh)
      exact (not_lt_of_ge bad) (h.trans_le (inc.monotoneOn ⟨le_rfl,h1⟩ ⟨h1,le_rfl⟩ h1))
  have inc := large (a:=5) le_rfl (fun u hu => lt_of_not_ge (fun h => noBad u ⟨⟨hu.1.le,hu.2.le⟩,h⟩))
  intro a ha b hb hab
  by_cases hb' : b≤1
  · exact hbase ⟨ha.1,hab.le.trans hb'⟩ ⟨hb.1,hb'⟩ hab
  by_cases ha' : 1≤a
  · exact inc ⟨ha',ha.2⟩ ⟨ha'.trans hab.le,hb.2⟩ hab
  exact (hbase ⟨ha.1,le_of_not_ge ha'⟩ ⟨by norm_num,le_rfl⟩ (lt_of_not_ge ha')).trans
    (inc ⟨le_rfl,by norm_num⟩ ⟨(lt_of_not_ge hb').le,hb.2⟩ (lt_of_not_ge hb'))

end
end TwinJacobsthal.Pass103

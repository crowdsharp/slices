import Subcubic.MixedSieve
import Subcubic.ExtendedSieveForms

/-! The ten literal rows of Table 9 and their exact algebraic domains.
No numerical positivity conclusion is assumed in this table. -/
namespace Subcubic

structure SieveWindow where
  β : ℝ
  N : ℝ
  k₁ : ℝ
  k₂ : ℝ
  s : ℝ

noncomputable def tableWindow (i : Fin 10) : SieveWindow :=
  match i.val with
  | 0 => ⟨247/100, 230*10^40, 169/20, 203/100, 457/100⟩
  | 1 => ⟨247/100, 10^43, 17/2, 101/50, 231/50⟩
  | 2 => ⟨247/100, 10^45, 44/5, 101/50, 477/100⟩
  | 3 => ⟨247/100, 10^49, 44/5, 2, 477/100⟩
  | 4 => ⟨247/100, 10^72, 43/5, 97/50, 467/100⟩
  | 5 => ⟨62/25, 132*10^40, 42/5, 203/100, 457/100⟩
  | 6 => ⟨62/25, 10^43, 17/2, 101/50, 463/100⟩
  | 7 => ⟨62/25, 10^45, 44/5, 2, 24/5⟩
  | 8 => ⟨62/25, 10^50, 43/5, 199/100, 47/10⟩
  | _ => ⟨62/25, 10^72, 17/2, 97/50, 119/25⟩

noncomputable def SieveWindow.θ (w : SieveWindow) : ℝ := 1-1/w.β
noncomputable def SieveWindow.τ (w : SieveWindow) : ℝ := w.s/w.k₁
noncomputable def SieveWindow.b₀ (w : SieveWindow) : ℝ := 1/w.k₁
noncomputable def SieveWindow.b₃ (w : SieveWindow) : ℝ := w.τ-3/w.k₁
noncomputable def SieveWindow.bSp (w : SieveWindow) : ℝ := w.τ-(199/100)/w.k₁
noncomputable def SieveWindow.bEnd (w : SieveWindow) : ℝ := 1/w.k₂

structure WindowAdmissible (w : SieveWindow) : Prop where
  beta_lower : (247/100 : ℝ) ≤ w.β
  beta_upper : w.β ≤ 5/2
  base_large : (132*10^40 : ℝ) ≤ w.N
  k₁_pos : 0 < w.k₁
  k₂_pos : 0 < w.k₂
  k₂_upper : w.k₂ ≤ 5/2
  s_lower : 4 < w.s
  s_upper : w.s ≤ 5
  tau_lt_theta : w.τ < w.θ
  first_lt_three : w.b₀ < w.b₃
  three_lt_split : w.b₃ < w.bSp
  split_lt_end : w.bSp < w.bEnd
  end_lt_tau : w.bEnd < w.τ

theorem tableWindow_admissible (i : Fin 10) : WindowAdmissible (tableWindow i) := by
  fin_cases i <;> constructor <;>
    norm_num [tableWindow, SieveWindow.θ, SieveWindow.τ, SieveWindow.b₀,
      SieveWindow.b₃, SieveWindow.bSp, SieveWindow.bEnd]

theorem window_base_gt_one {w : SieveWindow} (hw : WindowAdmissible w)
    {X : ℝ} (hX : w.N ≤ X) : 1 < X := by
  linarith [hw.base_large]

theorem window_boundaries_positive {w : SieveWindow} (hw : WindowAdmissible w) :
    0 < w.b₀ ∧ 0 < w.b₃ ∧ 0 < w.bSp ∧ 0 < w.bEnd ∧ 0 < w.τ := by
  have h0 : 0 < w.b₀ := one_div_pos.mpr hw.k₁_pos
  have h3 := h0.trans hw.first_lt_three
  have hsp := h3.trans hw.three_lt_split
  have he := hsp.trans hw.split_lt_end
  exact ⟨h0,h3,hsp,he,he.trans hw.end_lt_tau⟩

theorem window_positive_decay_exponents {w : SieveWindow} (hw : WindowAdmissible w) :
    0 < w.θ-w.τ ∧ 0 < w.θ-w.bSp ∧ 0 < w.θ-1/2 := by
  have hb := hw.split_lt_end.trans (hw.end_lt_tau.trans hw.tau_lt_theta)
  have hβ : 2 < w.β := by linarith [hw.beta_lower]
  have hdiv : 1/w.β < (1/2 : ℝ) := by
    apply (div_lt_iff₀ (by linarith : 0 < w.β)).mpr
    linarith
  exact ⟨sub_pos.mpr hw.tau_lt_theta,sub_pos.mpr hb,by
    dsimp [SieveWindow.θ]; linarith⟩

theorem window_normalization_positive {w : SieveWindow} (hw : WindowAdmissible w)
    {X : ℝ} (hX : w.N ≤ X) : 0 < 2*w.β*X^w.θ/Real.log X := by
  have hx := window_base_gt_one hw hX
  exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith [hw.beta_lower]))
    (Real.rpow_pos_of_pos (by linarith) _)) (Real.log_pos hx)

end Subcubic

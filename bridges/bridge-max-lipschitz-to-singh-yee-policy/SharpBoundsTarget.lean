/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-max-lipschitz-to-singh-yee-policy (finite-max-linf-lipschitz-const -> singh-yee-greedy-policy-loss-const)
   Formula:  C_SinghYee = 2 * u  (1 -> 2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- @donor: finite-stochastic-bellman-bounds | Finite stochastic averages preserve uniform errors, and greedy fixed points obey the discounted residual bound. -/
section CrowdSharpDonor

namespace CrowdSharpBellman

theorem average_le {ι : Type*} [Fintype ι] (p f : ι → ℝ) (u : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hf : ∀ i, f i ≤ u) :
    ∑ i, p i * f i ≤ u := by
  calc
    ∑ i, p i * f i ≤ ∑ i, p i * u :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i)
    _ = u := by rw [← Finset.sum_mul, hs, one_mul]

theorem average_difference {ι : Type*} [Fintype ι] (p f g : ι → ℝ) (ε : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (h : ∀ i, |f i - g i| ≤ ε) :
    |(∑ i, p i * f i) - ∑ i, p i * g i| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply abs_le.2
  refine ⟨?_, average_le p _ ε hp hs fun i => (abs_le.1 (h i)).2⟩
  have h₁ := average_le p (fun i => -(f i - g i)) ε hp hs
    (fun i => neg_le.2 (abs_le.1 (h i)).1)
  simp only [mul_neg, Finset.sum_neg_distrib] at h₁
  simpa only [neg_neg] using neg_le_neg h₁

theorem discount_residual (γ E D : ℝ) (hγ : γ < 1) (h : D ≤ γ * D + E) :
    D ≤ E / (1 - γ) := by
  exact (le_div_iff₀ (sub_pos.2 hγ)).2 (by linarith)

theorem max_difference {ι : Type*} (f g : ι → ℝ) (mf mg D : ℝ)
    (h : ∀ i, |f i - g i| ≤ D) (hf : ∀ i, f i ≤ mf) (hg : ∀ i, g i ≤ mg)
    (hfm : ∃ i, mf = f i) (hgm : ∃ i, mg = g i) :
    |mf - mg| ≤ D := by
  obtain ⟨a, ha⟩ := hfm
  obtain ⟨b, hb⟩ := hgm
  exact abs_le.2 ⟨by linarith [(abs_le.1 (h b)).1, hf b],
    by linarith [(abs_le.1 (h a)).2, hg a]⟩

theorem optimal_backup_contraction {S A : Type*} [Fintype S]
    (R : S → A → ℝ) (P : S → A → S → ℝ) (γ ε : ℝ)
    (u v Tu Tv : S → ℝ) (hγ : 0 ≤ γ)
    (hP : ∀ s a, (∀ t, 0 ≤ P s a t) ∧ ∑ t, P s a t = 1)
    (huv : ∀ s, |u s - v s| ≤ ε)
    (hTu : ∀ s, (∀ a, R s a + γ * (∑ t, P s a t * u t) ≤ Tu s) ∧
      ∃ a, Tu s = R s a + γ * (∑ t, P s a t * u t))
    (hTv : ∀ s, (∀ a, R s a + γ * (∑ t, P s a t * v t) ≤ Tv s) ∧
      ∃ a, Tv s = R s a + γ * (∑ t, P s a t * v t)) :
    ∀ s, |Tu s - Tv s| ≤ γ * ε := by
  intro s
  apply max_difference _ _ _ _ _ _ (hTu s).1 (hTv s).1 (hTu s).2 (hTv s).2
  intro a
  have h := average_difference (P s a) u v ε (hP s a).1 (hP s a).2 huv
  rw [show R s a + γ * (∑ t, P s a t * u t) - (R s a + γ * (∑ t, P s a t * v t)) =
      γ * ((∑ t, P s a t * u t) - ∑ t, P s a t * v t) by ring, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left h hγ

theorem greedy_loss {S A : Type*} [Fintype S] [Nonempty S] (γ ε : ℝ)
    (R : S → A → ℝ) (P : S → A → S → ℝ)
    (V_star V_hat V_pi : S → ℝ) (pi : S → A)
    (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hP : ∀ s a, (∀ t, 0 ≤ P s a t) ∧ ∑ t, P s a t = 1)
    (hopt : ∀ s, ∃ a, V_star s = R s a + γ * (∑ t, P s a t * V_star t))
    (herr : ∀ s, |V_hat s - V_star s| ≤ ε)
    (hgreedy : ∀ s a, R s a + γ * (∑ t, P s a t * V_hat t) ≤
      R s (pi s) + γ * (∑ t, P s (pi s) t * V_hat t))
    (hpi : ∀ s, V_pi s = R s (pi s) + γ * (∑ t, P s (pi s) t * V_pi t)) :
    ∀ s, V_star s - V_pi s ≤ (2 * γ * ε) / (1 - γ) := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun s => V_star s - V_pi s)
    Finset.univ_nonempty
  have hmax (s : S) : V_star s - V_pi s ≤ V_star m - V_pi m :=
    hm s (Finset.mem_univ s)
  obtain ⟨a, ha⟩ := hopt m
  have herror (b : A) := average_difference (P m b) V_hat V_star ε (hP m b).1 (hP m b).2 herr
  have hl := mul_le_mul_of_nonneg_left (abs_le.1 (herror a)).1 hγ
  have hr := mul_le_mul_of_nonneg_left (abs_le.1 (herror (pi m))).2 hγ
  have htransition := average_le (P m (pi m)) (fun t => V_star t - V_pi t)
    (V_star m - V_pi m) (hP m (pi m)).1 (hP m (pi m)).2 hmax
  simp only [mul_sub, Finset.sum_sub_distrib] at htransition hl hr
  have hh := mul_le_mul_of_nonneg_left htransition hγ
  rw [mul_sub] at hh
  have hresidual : V_star m - V_pi m ≤ γ * (V_star m - V_pi m) + 2 * γ * ε := by
    have hg := hgreedy m a
    linarith only [ha, hpi m, hg, hl, hr, hh]
  exact fun s => (hmax s).trans (discount_residual γ (2 * γ * ε) _ hγ₁ hresidual)

example : (2 : ℝ) ≤ (2 * (1/2) * 1) / (1 - 1/2) :=
  discount_residual (1/2) (2 * (1/2) * 1) 2 (by norm_num) (by norm_num)

end CrowdSharpBellman
end CrowdSharpDonor
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `finite-max-linf-lipschitz-const` to `singh-yee-greedy-policy-loss-const`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 1 ≤ u →
    ∀ (γ ε D : ℝ),
      0 < γ → γ < 1 → 0 ≤ ε → 0 ≤ D →
      D ≤ γ * D + 2 * γ * ε →
      D ≤ ((2 * u) * γ * ε) / (1 - γ)

theorem target_bridge : target_bound := by
  intro u hu γ ε D hγ hγ₁ hε _ hD
  refine (CrowdSharpBellman.discount_residual γ (2 * γ * ε) D hγ₁ hD).trans ?_
  apply div_le_div_of_nonneg_right _ (sub_nonneg.2 hγ₁.le)
  have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ 2 * γ * ε by positivity)
  linarith only [show (2 * u) * γ * ε = u * (2 * γ * ε) by ring, h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge

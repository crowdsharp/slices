import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Uniform Reciprocal Zeta Lower Bound |1 / ζ(σ + it)| ≥ ζ(4)/ζ(2) ≥ C Across All σ ≥ 2 (`inf_{sigma >= 2} prod_p (1 + p^(-sigma))^(-1) = zeta(4)/zeta(2) = pi^2/15 >= C  (0.60 -> 0.65797)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p_list : Finset ℕ, (∀ p ∈ p_list, p.Prime) → C ≤ p_list.prod (fun p => 1 - (1 : ℝ) / (p : ℝ) ^ 2) ∧ C ≤ 6 / Real.pi ^ 2

end SharpBounds

namespace SharpBounds
open Filter Topology

private noncomputable def oneMinusInvSq (p : ℕ) : ℝ := 1 - (1 : ℝ)/(p : ℝ)^2

private theorem recipProdLimit :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, oneMinusInvSq p)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hz := riemannZeta_eulerProduct (s := (2 : ℂ)) (by norm_num)
  have hz₀ : riemannZeta (2 : ℂ) ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)) (by norm_num)
  have hi := hz.inv₀ hz₀
  simp only [← Finset.prod_inv_distrib, inv_inv, Complex.cpow_neg,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at hi
  have hl (N : ℕ) :
      (∏ p ∈ Nat.primesBelow N, (1 - ((p : ℂ)^2)⁻¹)) =
        ((∏ p ∈ Nat.primesBelow N, oneMinusInvSq p : ℝ) : ℂ) := by
    push_cast [oneMinusInvSq, one_div]
    rfl
  have hc : Tendsto (fun N : ℕ => ((∏ p ∈ Nat.primesBelow N, oneMinusInvSq p : ℝ) : ℂ))
      atTop (𝓝 ((riemannZeta (2 : ℂ))⁻¹)) := hi.congr hl
  rw [riemannZeta_two, inv_div] at hc
  have hh := (Complex.continuous_re.continuousAt (x := (6 : ℂ) / (Real.pi : ℂ)^2)).tendsto.comp hc
  have hs : (6 : ℂ) / (Real.pi : ℂ)^2 = ((6 / Real.pi^2 : ℝ) : ℂ) := by push_cast; rfl
  simp only [hs, Complex.ofReal_re, Function.comp_def] at hh
  exact hh

theorem target_bound : target_pred (6079271018540266286604/10000000000000000000000 : ℝ) := by
  have hπ : Real.pi^2 ≤ (3.14159265358979323847 : ℝ)^2 := by
    exact pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  have hC : (6079271018540266286604/10000000000000000000000 : ℝ) ≤ 6 / Real.pi^2 := by
    apply (le_div_iff₀ (by positivity : 0 < Real.pi^2)).2
    have h := mul_le_mul_of_nonneg_left hπ (show (0 : ℝ) ≤ 6079271018540266286604/10000000000000000000000 by norm_num)
    linarith only [h]
  intro F hF
  refine ⟨hC.trans ?_, hC⟩
  apply le_of_tendsto recipProdLimit
  filter_upwards [eventually_ge_atTop (F.sup id + 1)] with N hN
  have hs : F ⊆ Nat.primesBelow N := by
    intro p hp
    have h := Finset.le_sup (f := id) hp
    exact Nat.mem_primesBelow.mpr ⟨by dsimp at h; omega,hF p hp⟩
  refine Finset.prod_le_prod_of_subset_of_le_one₀ hs (fun p hp => ?_) (fun p hp hnot => ?_)
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.two_le_of_mem_primesBelow hp)
    have hp0 : 0 < (p : ℝ)^2 := by positivity
    have hq : (1 : ℝ) / (p : ℝ)^2 ≤ 1 := (div_le_one hp0).2 (by nlinarith)
    exact sub_nonneg.mpr hq
  · exact sub_le_self 1 (by positivity)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

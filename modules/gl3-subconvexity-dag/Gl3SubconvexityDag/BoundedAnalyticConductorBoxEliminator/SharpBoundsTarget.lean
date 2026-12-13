import Gl3SubconvexityDag.Specs
import Mathlib.Topology.Order.Compact
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace Gl3SubconvexityDag.BoundedAnalyticConductorBoxEliminator

private noncomputable def line (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I

private theorem line_ne_one (t : ℝ) : line t ≠ 1 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num [line, Complex.add_re, Complex.mul_re, Complex.div_re] at hh

private theorem line_continuous : Continuous line :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem bounded_qt_box_lfunc_ok : Gl3SubconvexityDag.Specs.BoundedAnalyticConductorBoxEliminatorSpec := by
  intro Q hQ
  have single (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ t : ℝ, |t| ≤ Q →
        ‖χ.LFunction (line t)‖ ≤ b := by
    let f (t : ℝ) := ‖χ.LFunction (line t)‖
    have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t =>
      ((χ.differentiableAt_LFunction _ (Or.inl (line_ne_one t))).continuousAt.comp
        line_continuous.continuousAt).norm)
    obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image (f := f) (K := Set.Icc (-Q) Q) hf.continuousOn
    exact ⟨max 0 b, le_max_left _ _, fun t ht => (hb ⟨t, abs_le.mp ht, rfl⟩).trans (le_max_right _ _)⟩
  have per (q : ℕ) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
        |t| ≤ Q → ‖χ.LFunction (line t)‖ ≤ b := by
    by_cases hq : q = 0
    · subst q
      refine ⟨0, le_rfl, ?_⟩
      intro _ _ _ _
      exact (NeZero.ne (0 : ℕ) rfl).elim
    · let _ : NeZero q := ⟨hq⟩
      let _ : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
      choose B h₀ h₁ using fun χ : DirichletCharacter ℂ q => single q χ
      refine ⟨∑ χ, B χ, Finset.sum_nonneg (fun χ _ => h₀ χ), ?_⟩
      intro _ χ t ht
      exact (h₁ χ t ht).trans (Finset.single_le_sum (fun ψ _ => h₀ ψ) (Finset.mem_univ χ))
  choose B h₀ h₁ using per
  let s := Finset.range (⌊Q⌋₊+1)
  let C := 1+∑ q ∈ s, B q
  have hC : 0 < C := by
    have hb : 0 ≤ ∑ q ∈ s, B q := Finset.sum_nonneg (fun q _ => h₀ q)
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro q _ χ t hq _ ht hprod
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hqQ : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by linarith) ht).trans hprod
  have htQ : |t| ≤ Q := (le_mul_of_one_le_left (by linarith) hq').trans hprod
  have hmem : q ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqQ))
  have hs : B q ≤ ∑ i ∈ s, B i := Finset.single_le_sum (fun i _ => h₀ i) hmem
  exact (h₁ q χ t htQ).trans (by dsimp [C]; linarith)

end Gl3SubconvexityDag.BoundedAnalyticConductorBoxEliminator

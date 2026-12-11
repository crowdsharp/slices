/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.CramerRaoFisherProductFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : CramerRaoFisherProductFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cr/cramer-rao-fisher-product-floor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Cramér–Rao Variance–Information Product Constant (Var(T) · I(θ) ≥ C · (g'(θ))², Sharp C = 1) (`cramer-rao-fisher-product-floor`):
    Largest universal constant C ≤ 1 such that Var_p(T) · I_p(dp) ≥ C · (∑ T dp)² for all p > 0 with ∑ p = 1 and ∑ dp = 0. -/
def CramerRaoFisherProductFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ {Ω : Type} [Fintype Ω] (p dp T : Ω → ℝ),
    (∀ x : Ω, 0 < p x) →
    (∑ x : Ω, p x = 1) →
    (∑ x : Ω, dp x = 0) →
    C * ((∑ x : Ω, T x * dp x) ^ 2) ≤
      (∑ x : Ω, (T x - (∑ y : Ω, T y * p y)) ^ 2 * p x) *
      (∑ x : Ω, ((dp x / p x) ^ 2) * p x)

private theorem center_score {Ω : Type} [Fintype Ω] (dp T : Ω → ℝ) (mu : ℝ)
    (hd : ∑ x : Ω, dp x = 0) :
    (∑ x : Ω, (T x-mu)*dp x) = ∑ x : Ω, T x*dp x := by
  simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hd,mul_zero,sub_zero]

private theorem wcauchy {Ω : Type} [Fintype Ω] (p a b : Ω → ℝ) (hp : ∀ x, 0≤p x) :
    (∑ x : Ω, a x*b x*p x)^2 ≤
      (∑ x : Ω, (a x)^2*p x)*(∑ x : Ω, (b x)^2*p x) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact mul_nonneg (sq_nonneg _) (hp i)
  · intro i _
    exact mul_nonneg (sq_nonneg _) (hp i)
  · intro i _
    exact le_of_eq (by ring)

theorem target_bound : CramerRaoFisherProductFloor 1 := by
  refine ⟨by norm_num,?_⟩
  intro Ω _ p dp T hp hsum hd
  let μ := ∑ y : Ω, T y*p y
  have hh := wcauchy p (fun x => T x-μ) (fun x => dp x/p x) (fun x => (hp x).le)
  have he : (∑ x : Ω, (T x-μ)*(dp x/p x)*p x) = ∑ x : Ω, T x*dp x := by
    trans ∑ x : Ω, (T x-μ)*dp x
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,div_mul_cancel₀ _ (hp i).ne']
    · exact center_score dp T μ hd
  rw [he] at hh
  simpa only [one_mul] using hh

private theorem sum_bool_pair (f : Bool → ℝ) : ∑ i : Bool, f i = f true+f false := by
  rw [Fintype.univ_bool,Finset.sum_insert (by decide),Finset.sum_singleton]

theorem coefficient_ceiling (C : ℝ) (h : CramerRaoFisherProductFloor C) : C ≤ 1 := by
  let t (b : Bool) : ℝ := if b then 1 else -1
  have hh := h.2 (Ω:=Bool) (fun _ => 1/2) t t (by norm_num)
    (by rw [sum_bool_pair]; norm_num) (by rw [sum_bool_pair]; norm_num [t])
  norm_num [sum_bool_pair,t] at hh
  linarith only [hh]

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds

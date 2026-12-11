import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PlanarUnitDistanceUpperExponentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PlanarUnitDistanceUpperExponentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pl/planar-unit-distance-upper-exponent/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Planar Unit-Distance Upper Growth Exponent (u(n) ≤ 2 · n^C for All n ≥ 1) (`planar-unit-distance-upper-exponent`):
    Universal exponent C in u(n) <= 2 * n^C bounding planar unit-distance pairs. -/
def PlanarUnitDistanceUpperExponentBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (n : ℕ) (pts : Fin n → Fin 2 → ℝ),
    1 ≤ n → Function.Injective pts →
    (((Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (pts p.1 0 - pts p.2 0) ^ 2 + (pts p.1 1 - pts p.2 1) ^ 2 = 1)).card : ℕ) : ℝ) ≤
      2 * ((n : ℝ) ^ C)

private theorem twoCircle {a b p₀ p₁ p₂ : Fin 2 → ℝ} (hab : a ≠ b)
    (h₀ : ((p₀ 0 - a 0) ^ 2 + (p₀ 1 - a 1) ^ 2 = 1 ∧ (p₀ 0 - b 0) ^ 2 + (p₀ 1 - b 1) ^ 2 = 1))
    (h₁ : ((p₁ 0 - a 0) ^ 2 + (p₁ 1 - a 1) ^ 2 = 1 ∧ (p₁ 0 - b 0) ^ 2 + (p₁ 1 - b 1) ^ 2 = 1))
    (h₂ : ((p₂ 0 - a 0) ^ 2 + (p₂ 1 - a 1) ^ 2 = 1 ∧ (p₂ 0 - b 0) ^ 2 + (p₂ 1 - b 1) ^ 2 = 1)) :
    p₀ = p₁ ∨ p₀ = p₂ ∨ p₁ = p₂ := by
  let E (x : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
  have hE : Function.Injective E := WithLp.toLp_injective 2
  have hd (x y : Fin 2 → ℝ) (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1) :
      dist (E x) (E y) = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    change Real.sqrt (dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2) = 1
    simp only [Real.dist_eq, sq_abs, h, Real.sqrt_one]
  by_cases h01 : p₀ = p₁
  · exact Or.inl h01
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have he := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim
    (fun h => hab (hE h)) (fun h => h01 (hE h))
    (hd p₀ a h₀.1) (hd p₁ a h₁.1) (hd p₂ a h₂.1) (hd p₀ b h₀.2) (hd p₁ b h₁.2) (hd p₂ b h₂.2)
  exact Or.inr (he.imp (fun h => (hE h).symm) (fun h => (hE h).symm))

theorem target_bound : PlanarUnitDistanceUpperExponentBound (3/2) := by
  classical
  refine ⟨by norm_num, ?_⟩
  intro n pts _ hinj
  let R (u v : Fin n) : Prop :=
    (pts u 0 - pts v 0) ^ 2 + (pts u 1 - pts v 1) ^ 2 = 1
  let A (u v : Fin n) : ℝ := if R u v then 1 else 0
  let deg (u : Fin n) := ∑ v : Fin n, A u v
  let K (u v : Fin n) := ∑ w : Fin n, A w u * A w v
  let Cn (u v : Fin n) := Finset.univ.filter (fun w => R w u ∧ R w v)
  have hcard (u v : Fin n) : K u v = (Cn u v).card := by
    simp only [Cn]
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h₁ : R w u <;> by_cases h₂ : R w v <;> simp [A, h₁, h₂]
  have htwo (u v : Fin n) (hne : u ≠ v) : (Cn u v).card ≤ 2 := by
    by_contra h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (lt_of_not_ge h)
    have hh := twoCircle (fun he => hne (hinj he)) (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
    rcases hh with hAB | hAC | hBC
    · exact hab (hinj hAB)
    · exact hac (hinj hAC)
    · exact hbc (hinj hBC)
  have hK (u v : Fin n) : K u v ≤ 2 + if v = u then (n : ℝ) else 0 := by
    rw [hcard]
    by_cases h : v = u
    · have hc : (Cn u v).card ≤ n := by
        simpa only [Cn, Finset.card_univ, Fintype.card_fin] using
          Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun w => R w u ∧ R w v)
      rw [ite_eq_left h]
      have hh : ((Cn u v).card : ℝ) ≤ n := by exact_mod_cast hc
      linarith only [hh]
    · rw [ite_eq_right h, add_zero]
      exact_mod_cast htwo u v (Ne.symm h)
  have hsq : (∑ w : Fin n, (deg w) ^ 2) = ∑ u : Fin n, ∑ v : Fin n, K u v := by
    calc
      _ = ∑ w : Fin n, ∑ u : Fin n, ∑ v : Fin n, A w u * A w v := by
        apply Finset.sum_congr rfl
        intro w _
        simp only [deg]
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
  have hsum : (∑ u : Fin n, ∑ v : Fin n, K u v) ≤ 3 * (n : ℝ) ^ 2 := calc
    _ ≤ ∑ u : Fin n, ∑ v : Fin n, (2 + if v = u then (n : ℝ) else 0) :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hK u v))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.mem_univ,
        ite_true, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  let D := ∑ v : Fin n, deg v
  have hD : D ^ 2 ≤ 3 * (n : ℝ) ^ 3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) deg (fun _ => (1 : ℝ))
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcs
    calc
      _ ≤ (∑ w : Fin n, deg w ^ 2) * (n : ℝ) := hcs
      _ ≤ (3 * (n : ℝ) ^ 2) * (n : ℝ) := by rw [hsq]; exact mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := by ring
  let edge := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ R p.1 p.2)
  have hedge : (edge.card : ℝ) ≤ D := by
    simp only [edge, D, deg]
    rw [Finset.card_filter, Nat.cast_sum, ← Fintype.sum_prod_type' A]
    apply Finset.sum_le_sum
    intro p _
    by_cases h : R p.1 p.2 <;> by_cases hj : p.1 < p.2 <;> simp [A, h, hj]
  have hr : (((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2) = (n : ℝ) ^ 3 := calc
    _ = ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_two _).symm
    _ = (n : ℝ) ^ (3 : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
    _ = _ := by norm_cast
  have hD' : D ≤ 2 * ((n : ℝ) ^ (3 / 2 : ℝ)) := by
    have hright : 0 ≤ 2 * ((n : ℝ) ^ (3 / 2 : ℝ)) := by positivity
    apply le_of_not_gt
    intro hgt
    have hs := (sq_lt_sq₀ hright (hright.trans hgt.le)).mpr hgt
    rw [mul_pow, hr] at hs
    have hpos : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith only [hD, hs, hpos]
  exact hedge.trans hD'

end SharpBounds

#print axioms SharpBounds.target_bound

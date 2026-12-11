import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under el/b66-elliptic-torsion-mazur-max/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Mazur's maximum cyclic torsion order over `ℚ` (`12`): `∀ m : ℕ, m = 12 → C ≤ m`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (E : WeierstrassCurve ℚ) (m : ℕ) (P : E.toAffine.Point),
    E.Δ ≠ 0 ∧ 1 ≤ m ∧ C ≤ (m : ℝ) ∧ m • P = 0 ∧
    ∀ k : ℕ, 1 ≤ k → k < m → k • P ≠ 0

open WeierstrassCurve.Affine

private def torsionCurve : WeierstrassCurve ℚ := ⟨43, -210, -210, 0, 0⟩

private def torsionPoint : torsionCurve.toAffine.Point :=
  .some (0) (210) (by
    rw [nonsingular_iff, equation_iff]
    norm_num [torsionCurve, WeierstrassCurve.toAffine])

private def p2 : torsionCurve.toAffine.Point :=
  .some (210) (0) (by
    rw [nonsingular_iff, equation_iff]
    norm_num [torsionCurve, WeierstrassCurve.toAffine])

private def p3 : torsionCurve.toAffine.Point :=
  .some (-42) (1764) (by
    rw [nonsingular_iff, equation_iff]
    norm_num [torsionCurve, WeierstrassCurve.toAffine])

private def p4 : torsionCurve.toAffine.Point :=
  .some (30) (-180) (by
    rw [nonsingular_iff, equation_iff]
    norm_num [torsionCurve, WeierstrassCurve.toAffine])

private def p6 : torsionCurve.toAffine.Point :=
  .some (14) (-196) (by
    rw [nonsingular_iff, equation_iff]
    norm_num [torsionCurve, WeierstrassCurve.toAffine])

private theorem add_p2 : torsionPoint + torsionPoint = p2 := by
  unfold torsionPoint p2
  rw [Point.add_self_of_Y_ne (by norm_num [torsionCurve, WeierstrassCurve.toAffine, negY])]
  norm_num [Point.some.injEq, addX, addY, negAddY, slope, torsionCurve, WeierstrassCurve.toAffine, negY]

private theorem add_p3 : p2 + torsionPoint = p3 := by
  unfold p2 torsionPoint p3
  rw [Point.add_of_X_ne (by norm_num [torsionCurve, WeierstrassCurve.toAffine, negY])]
  norm_num [Point.some.injEq, addX, addY, negAddY, slope, torsionCurve, WeierstrassCurve.toAffine, negY]

private theorem add_p4 : p2 + p2 = p4 := by
  unfold p2 p4
  rw [Point.add_self_of_Y_ne (by norm_num [torsionCurve, WeierstrassCurve.toAffine, negY])]
  norm_num [Point.some.injEq, addX, addY, negAddY, slope, torsionCurve, WeierstrassCurve.toAffine, negY]

private theorem add_p6 : p3 + p3 = p6 := by
  unfold p3 p6
  rw [Point.add_self_of_Y_ne (by norm_num [torsionCurve, WeierstrassCurve.toAffine, negY])]
  norm_num [Point.some.injEq, addX, addY, negAddY, slope, torsionCurve, WeierstrassCurve.toAffine, negY]

private theorem m2 : (2 : ℕ) • torsionPoint = p2 := by
  rw [two_nsmul, add_p2]

private theorem m3 : (3 : ℕ) • torsionPoint = p3 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, m2, one_nsmul, add_p3]

private theorem m4 : (4 : ℕ) • torsionPoint = p4 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, m2, add_p4]

private theorem m6 : (6 : ℕ) • torsionPoint = p6 := by
  rw [show (6 : ℕ) = 3 + 3 by rfl, add_nsmul, m3, add_p6]

private theorem twelve_eq_zero : (12 : ℕ) • torsionPoint = 0 := by
  rw [show (12 : ℕ) = 6 + 6 by rfl, add_nsmul, m6]
  unfold p6
  exact Point.add_self_of_Y_eq (by norm_num [torsionCurve, WeierstrassCurve.toAffine, negY])

private theorem torsion_order : addOrderOf torsionPoint = 12 := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul twelve_eq_zero
  intro p hp hpd
  have hprod : p ∣ 2 * (2 * 3) := hpd
  have hcases : p = 2 ∨ p = 3 := by
    rcases hp.dvd_mul.mp hprod with h2 | h6
    · exact Or.inl ((Nat.dvd_prime Nat.prime_two).1 h2 |>.resolve_left hp.ne_one)
    · rcases hp.dvd_mul.mp h6 with h2 | h3
      · exact Or.inl ((Nat.dvd_prime Nat.prime_two).1 h2 |>.resolve_left hp.ne_one)
      · exact Or.inr ((Nat.dvd_prime Nat.prime_three).1 h3 |>.resolve_left hp.ne_one)
  rcases hcases with rfl | rfl
  · rw [show (12 : ℕ) / 2 = 6 by rfl, m6]
    exact Point.some_ne_zero _
  · rw [show (12 : ℕ) / 3 = 4 by rfl, m4]
    exact Point.some_ne_zero _

theorem target_bound : target_pred (12) := by
  refine ⟨torsionCurve, 12, torsionPoint, ?_, by decide, by norm_num, twelve_eq_zero, ?_⟩
  · norm_num [torsionCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  · intro k hk hk' hz
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.2 hz
    rw [torsion_order] at hd
    exact (not_le_of_gt hk') (Nat.le_of_dvd hk hd)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

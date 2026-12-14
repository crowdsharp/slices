import DanzerConvexPiercingDag.Specs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith.Frontend

open scoped Classical

namespace DanzerConvexPiercingDag.HalfIntegerLatticeQuadraticDensityWitness

open scoped Pointwise
theorem half_int_lattice_quad_dens_ok : DanzerConvexPiercingDag.Specs.HalfIntegerLatticeQuadraticDensityWitnessSpec := by

  let D : Set (ℝ × ℝ) := {p | ∃ m n : ℤ, p.1 = (m : ℝ)/2 ∧ p.2 = (n : ℝ)/2}
  change ∀ R : ℝ, 1 ≤ R → (D ∩ Metric.closedBall (0 : ℝ × ℝ) R).Finite ∧ _
  intro R hR
  let N : ℤ := ⌊2*R⌋
  let I : Finset ℤ := Finset.Icc (-N) N
  let f (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ)/2, (p.2 : ℝ)/2)
  have hf : Function.Injective f := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (a.1 : ℝ)/2 = (b.1 : ℝ)/2 at h₁
    change (a.2 : ℝ)/2 = (b.2 : ℝ)/2 at h₂
    exact Prod.ext (by exact_mod_cast (show (a.1 : ℝ) = (b.1 : ℝ) by linarith))
      (by exact_mod_cast (show (a.2 : ℝ) = (b.2 : ℝ) by linarith))
  have hs : D ∩ Metric.closedBall (0 : ℝ × ℝ) R ⊆ f '' (↑(I ×ˢ I) : Set (ℤ × ℤ)) := by
    rintro p ⟨⟨m, n, hm, hn⟩, hb⟩
    rw [Metric.mem_closedBall, Prod.dist_eq] at hb
    have hb' : |p.1| ≤ R ∧ |p.2| ≤ R := by simpa [max_le_iff, Real.dist_eq] using hb
    have hcoord (z : ℤ) (hz : |(z : ℝ)/2| ≤ R) : z ∈ I := by
      obtain ⟨hl, hu⟩ := abs_le.mp hz
      have hUpper : z ≤ N := Int.le_floor.mpr (by linarith)
      have hLower : -z ≤ N := Int.le_floor.mpr (by push_cast; linarith)
      exact Finset.mem_Icc.mpr ⟨by omega, hUpper⟩
    refine ⟨(m,n), Finset.mem_product.mpr ⟨hcoord m (hm ▸ hb'.1), hcoord n (hn ▸ hb'.2)⟩, ?_⟩
    exact Prod.ext hm.symm hn.symm
  have hfin : (f '' (↑(I ×ˢ I) : Set (ℤ × ℤ))).Finite :=
    (I ×ˢ I).finite_toSet.image f
  refine ⟨hfin.subset hs, ?_⟩
  have hcard := Set.ncard_le_ncard hs hfin
  rw [Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset, Finset.card_product] at hcard
  have hN : (N : ℝ) ≤ 2*R := Int.floor_le _
  have hN0 : (0 : ℤ) ≤ N := Int.le_floor.mpr (by push_cast; linarith)
  have hI : (I.card : ℤ) = N+1-(-N) := Int.card_Icc_of_le (-N) N (by omega)
  have hIR : (I.card : ℝ) ≤ 5*R := by
    have he := congrArg (fun z : ℤ => (z : ℝ)) hI
    push_cast at he
    linarith
  calc
    ((D ∩ Metric.closedBall (0 : ℝ × ℝ) R).ncard : ℝ) ≤ ((I.card * I.card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    _ ≤ 25 * R^2 := by
      rw [Nat.cast_mul, ← pow_two]
      have h := pow_le_pow_left₀ (show 0 ≤ (I.card : ℝ) by positivity) hIR 2
      nlinarith only [h]


end DanzerConvexPiercingDag.HalfIntegerLatticeQuadraticDensityWitness

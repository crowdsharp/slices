import LovaszSaksLogrankDag.Specs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace LovaszSaksLogrankDag.ExponentialTwoPowRankRowCoverWitness


theorem exp_two_pow_rank_row_cover_ok : LovaszSaksLogrankDag.Specs.ExponentialTwoPowRankRowCoverWitnessSpec := by
  intro m n r M U V _ hM
  classical
  let col (j : Fin n) : Fin r → ℝ := fun t => V t j
  let d := Module.finrank ℝ (Submodule.span ℝ (Set.range col))
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range col)
  have hd : d ≤ r := by
    simpa [d, Module.finrank_pi] using Submodule.finrank_le (Submodule.span ℝ (Set.range col))
  have hp : ∀ t : Fin d, ∃ j : Fin n, col j = f t := hf
  choose pick hpick using hp
  let bit (x : ℝ) : Bool := decide (x = 1)
  have hbit (i : Fin m) (j : Fin n) :
      (if bit (M i j) then (1 : ℝ) else 0) = M i j := by
    rcases (hM i j).1 with h | h <;> simp [bit, h]
  let code (i : Fin m) (t : Fin d) : Bool := bit (M i (pick t))
  let evalRow (i : Fin m) : (Fin r → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun x => ∑ t, U i t * x t
    map_add' := by
      intro x y
      simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by ring) }
  have heval (i : Fin m) (j : Fin n) : evalRow i (col j) = M i j := (hM i j).2.symm
  have hsame (i i' : Fin m) (hc : code i = code i') (j : Fin n) : M i j = M i' j := by
    have hgen : Set.EqOn (evalRow i) (evalRow i') (Set.range f) := by
      rintro _ ⟨t, rfl⟩
      have he : bit (M i (pick t)) = bit (M i' (pick t)) := congrFun hc t
      rw [← hpick t, heval, heval, ← hbit i (pick t), ← hbit i' (pick t), he]
    rw [← heval i j, ← heval i' j]
    apply LinearMap.eqOn_span hgen
    rw [hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Tag := (Fin d → Bool) × Bool
  let e := Fintype.equivFin Tag
  let K := Fintype.card Tag
  have hK : K = 2 ^ (d + 1) := by
    simp [K, Tag, pow_succ]
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [hK]
    exact Nat.one_le_pow _ _ (by decide)
  · rw [hK]
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd)
  refine ⟨fun i j => e (code i, bit (M i j)),
    fun q i => code i = (e.symm q).1,
    fun q j => ∀ i, code i = (e.symm q).1 → bit (M i j) = (e.symm q).2,
    fun q => if (e.symm q).2 then (1 : ℝ) else 0, ?_, ?_⟩
  · intro i j
    simp only [Equiv.symm_apply_apply, true_and]
    refine ⟨fun i' hi' => ?_, (hbit i j).symm⟩
    exact congrArg bit (hsame i' i hi' j)
  · intro q i j hi hj
    exact (hbit i j).symm.trans (by rw [hj i hi])

end LovaszSaksLogrankDag.ExponentialTwoPowRankRowCoverWitness

import BirkhoffVonNeumannDag.Specs
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

open scoped Classical

namespace BirkhoffVonNeumannDag.BirkhoffCaratheodoryDimensionBoundWitness

-- The margin calculation is adapted from CrowdSharp record #5846.
private theorem permutationMargins {n K : ℕ} (w : Fin K → ℝ)
    (σ : Fin K → Equiv.Perm (Fin n)) (hw : ∑ r, w r = 1) :
    (∀ i : Fin n, ∑ j : Fin n, (∑ r : Fin K, w r * (if σ r i = j then (1 : ℝ) else 0)) = 1) ∧
    (∀ j : Fin n, ∑ i : Fin n, (∑ r : Fin K, w r * (if σ r i = j then (1 : ℝ) else 0)) = 1) := by
  constructor
  · intro i
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [hw, eq_comm]
  · intro j
    rw [Finset.sum_comm]
    have he (r : Fin K) (i : Fin n) : σ r i = j ↔ i = (σ r).symm j :=
      (σ r).eq_symm_apply.symm
    simp_rw [he, ← Finset.mul_sum]
    simp [hw]
theorem bvn_caratheodory_bound_ok : BirkhoffVonNeumannDag.Specs.BirkhoffCaratheodoryDimensionBoundWitnessSpec := by
  classical
  intro n M hn hnon hrow hcol
  cases n with
  | zero => omega
  | succ n =>
    let top : Matrix (Fin (n+1)) (Fin (n+1)) ℝ →ₗ[ℝ] (Fin n × Fin n → ℝ) :=
      { toFun := fun A ij => A ij.1.castSucc ij.2.castSucc
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let s : Set (Fin n × Fin n → ℝ) :=
      Set.range (fun σ : Equiv.Perm (Fin (n+1)) => top (σ.permMatrix ℝ))
    have hM : M ∈ doublyStochastic ℝ (Fin (n+1)) :=
      mem_doublyStochastic_iff_sum.mpr ⟨hnon,hrow,hcol⟩
    obtain ⟨u, hu, hu1, hsum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
    have hcut : top M ∈ convexHull ℝ s := by
      refine mem_convexHull_of_exists_fintype (s := s) u
        (fun σ : Equiv.Perm (Fin (n+1)) => top (σ.permMatrix ℝ)) hu hu1 (fun σ => ⟨σ,rfl⟩) ?_
      simpa only [map_sum, map_smul] using congrArg top hsum
    obtain ⟨ι, inst, z, w, hz, hAI, hw, hw1, hwz⟩ :=
      eq_pos_convex_span_of_mem_convexHull hcut
    let : Fintype ι := inst
    have hK : Fintype.card ι ≤ (n : ℕ)^2 + 1 := by
      refine hAI.card_le_finrank_succ.trans (Nat.add_le_add_right ?_ 1)
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
        Fintype.card_fin, pow_two] using
        (Submodule.finrank_le (vectorSpan ℝ (Set.range z)))
    have hpre (r : ι) : ∃ σ : Equiv.Perm (Fin (n+1)), top (σ.permMatrix ℝ) = z r :=
      hz (Set.mem_range_self r)
    choose σ hσ using hpre
    let e := (Fintype.equivFin ι).symm
    let v (r : Fin (Fintype.card ι)) := w (e r)
    let p (r : Fin (Fintype.card ι)) := σ (e r)
    have hv1 : ∑ r, v r = 1 := (e.sum_comp w).trans hw1
    let D (i j : Fin (n+1)) := ∑ r, v r * (if p r i = j then (1 : ℝ) else 0)
    have hblock (i j : Fin n) : M i.castSucc j.castSucc = D i.castSucc j.castSucc := by
      have h := congrFun hwz (i,j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hσ] at h
      have he :
          (∑ r : ι, w r * (if σ r i.castSucc = j.castSucc then (1 : ℝ) else 0)) =
            M i.castSucc j.castSucc := by
        change (∑ r : ι, w r * (σ r).permMatrix ℝ i.castSucc j.castSucc) =
          M i.castSucc j.castSucc at h
        simpa [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm] using h
      exact he.symm.trans (e.sum_comp _).symm
    obtain ⟨hDrow,hDcol⟩ := permutationMargins v p hv1
    have hlastCol (j : Fin n) : M (Fin.last n) j.castSucc = D (Fin.last n) j.castSucc := by
      have ha := hcol j.castSucc
      have hb := hDcol j.castSucc
      rw [Fin.sum_univ_castSucc] at ha hb
      have he : (∑ i : Fin n, M i.castSucc j.castSucc) =
          ∑ i : Fin n, D i.castSucc j.castSucc := Finset.sum_congr rfl (fun i _ => hblock i j)
      linarith only [ha,hb,he]
    have hbeforeLast (i : Fin (n+1)) (j : Fin n) : M i j.castSucc = D i j.castSucc :=
      Fin.lastCases (hlastCol j) (fun i => hblock i j) i
    have hlastRow (i : Fin (n+1)) : M i (Fin.last n) = D i (Fin.last n) := by
      have ha := hrow i
      have hb := hDrow i
      rw [Fin.sum_univ_castSucc] at ha hb
      have he : (∑ j : Fin n, M i j.castSucc) =
          ∑ j : Fin n, D i j.castSucc := Finset.sum_congr rfl (fun j _ => hbeforeLast i j)
      linarith only [ha,hb,he]
    refine ⟨Fintype.card ι, v, p, by simpa using hK, fun r => (hw (e r)).le, hv1, ?_⟩
    exact fun i j => Fin.lastCases (hlastRow i) (hbeforeLast i) j

end BirkhoffVonNeumannDag.BirkhoffCaratheodoryDimensionBoundWitness

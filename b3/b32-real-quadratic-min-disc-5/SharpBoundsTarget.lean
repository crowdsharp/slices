/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b32-real-quadratic-min-disc-5/ (exclude .lake/) -/

import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SharpBounds

/-- Sharp real quadratic discriminant lower bound `|d_K| ≥ C` (`C = 5` exact, attained by `ℚ(√5)`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 → NumberField.InfinitePlace.nrComplexPlaces K = 0 →
    C ≤ (Int.natAbs (NumberField.discr K) : ℝ)

private theorem discr_ne_four (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K=2) : NumberField.discr K ≠ 4 := by
  classical
  intro hd
  let idx : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K) ≃ Fin 2 :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (NumberField.integralBasis K),hK])
  let b (i : Fin 2) : K := NumberField.integralBasis K (idx.symm i)
  let e : Fin 2 ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,AlgHom.card ℚ K ℂ,hK])
  have hd' : Algebra.discr ℚ b = 4 := by
    have hb : Algebra.discr ℚ b = Algebra.discr ℚ (NumberField.integralBasis K) := by
      exact Algebra.discr_reindex ℚ (NumberField.integralBasis K) idx
    rw [hb,← NumberField.coe_discr,hd]
    norm_num
  let d : ℂ := e 0 (b 0)*e 1 (b 1)-e 1 (b 0)*e 0 (b 1)
  have hs : d^2 = 4 := by
    have h := (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e).symm
    simpa [hd',Algebra.embeddingsMatrixReindex,Matrix.det_fin_two,d] using h
  have htrace (x : K) :
      algebraMap ℚ ℂ (Algebra.trace ℚ K x) = e 0 x + e 1 x := by
    rw [trace_eq_sum_embeddings ℂ]
    calc
      (∑ σ : K →ₐ[ℚ] ℂ, σ x) = ∑ i : Fin 2, e i x :=
        (Fintype.sum_equiv e (fun i => e i x) (fun σ => σ x) (fun _ => rfl)).symm
      _ = _ := Fin.sum_univ_two _
  let y := algebraMap ℚ K (Algebra.trace ℚ K (b 1))*b 0 -
    algebraMap ℚ K (Algebra.trace ℚ K (b 0))*b 1
  have h0 : e 0 y = d := by
    simp only [y,map_sub,map_mul,AlgHom.commutes,htrace,d]
    ring
  have h1 : e 1 y = -d := by
    simp only [y,map_sub,map_mul,AlgHom.commutes,htrace,d]
    ring
  have hfac : (d-2)*(d+2) = 0 := by
    calc
      (d-2)*(d+2) = d^2-4 := by ring
      _ = 0 := by rw [hs,sub_self]
  have hE (i : Fin 2) : e i (2 : K) = (2 : ℂ) := by
    change e i ((2 : ℕ) : K) = ((2 : ℕ) : ℂ)
    exact map_natCast (e i) 2
  have hNeg (i : Fin 2) : e i (-2 : K) = (-2 : ℂ) := by
    rw [map_neg,hE]
  rcases mul_eq_zero.mp hfac with hx|hx
  · have hdx : d=2 := sub_eq_zero.mp hx
    have hy : y=2 := (e 0).injective (by
      change e 0 y = e 0 (2 : K)
      rw [h0,hE 0,hdx])
    rw [hy,hdx,hE 1] at h1
    norm_num at h1
  · have hdx : d= -2 := by linear_combination hx
    have hy : y= -2 := (e 0).injective (by
      change e 0 y = e 0 (-2 : K)
      rw [h0,hNeg 0,hdx])
    rw [hy,hdx,hNeg 1] at h1
    norm_num at h1

theorem target_bound : target_pred 5 := by
  refine ⟨by norm_num,?_⟩
  intro K _ _ hK hReal
  have ht := NumberField.abs_discr_ge' K
  rw [hK,hReal] at ht
  norm_num [Nat.factorial] at ht
  have hInt : (4 : ℤ) ≤ |NumberField.discr K| := by exact_mod_cast ht
  rw [← Int.natCast_natAbs] at hInt
  have hs := NumberField.sign_discr K
  rw [hReal,pow_zero] at hs
  have hd : NumberField.discr K = ((NumberField.discr K).natAbs : ℤ) := by
    simpa only [hs,one_mul] using (Int.sign_mul_natAbs (NumberField.discr K)).symm
  have h4 : 4 ≤ (NumberField.discr K).natAbs := by omega
  have h5 : 5 ≤ (NumberField.discr K).natAbs := by
    by_contra! hh
    have he : (NumberField.discr K).natAbs=4 := by omega
    exact discr_ne_four K hK (hd.trans (by simp [he]))
  exact_mod_cast h5

#print axioms target_bound

end SharpBounds

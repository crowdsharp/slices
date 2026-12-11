/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MubDim6MaxBasesUpperBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MubDim6MaxBasesUpperBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mu/mub-dim6-max-bases-upper/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Dimension-6 Mutually Unbiased Bases Upper Bound (N_MUB(6) ≤ C) (`mub-dim6-max-bases-upper`):
    Upper bound C on the number of mutually unbiased orthonormal bases in ℂ⁶. -/
def MubDim6MaxBasesUpperBound (C : ℝ) : Prop :=
  ∀ (m : ℕ) (U : Fin m → Fin 6 → Fin 6 → ℂ),
    (∀ (b : Fin m) (i j : Fin 6),
      (∑ k : Fin 6, (starRingEnd ℂ (U b i k)) * (U b j k)) = (if i = j then 1 else 0)) →
    (∀ (b₁ b₂ : Fin m) (i j : Fin 6), b₁ ≠ b₂ →
      ‖∑ k : Fin 6, (starRingEnd ℂ (U b₁ i k)) * (U b₂ j k)‖ ^ 2 = (1 / 6 : ℝ)) →
    (m : ℝ) ≤ C

theorem target_bound : MubDim6MaxBasesUpperBound 7 := by
  intro m U horth hunb
  let P (b : Fin m) (i : Fin 6) : Matrix (Fin 6) (Fin 6) ℂ :=
    fun k l => U b i k * starRingEnd ℂ (U b i l)
  let ℓ (b : Fin m) (i : Fin 6) : Matrix (Fin 6) (Fin 6) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => ∑ k, ∑ l, starRingEnd ℂ (P b i k l) * X k l
      map_add' := by
        intro X Y
        simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a X
        simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring }
  have gram (b c : Fin m) (i j : Fin 6) :
      ℓ b i (P c j) = if b=c then (if i=j then 1 else 0) else 1/6 := by
    let T := ∑ k, starRingEnd ℂ (U b i k) * U c j k
    have hp : ℓ b i (P c j) = starRingEnd ℂ T * T := by
      change (∑ k, ∑ l, starRingEnd ℂ (P b i k l) * P c j k l) = _
      calc
        _ = ∑ k, ∑ l, (starRingEnd ℂ (U b i k) * U c j k) *
            (U b i l * starRingEnd ℂ (U c j l)) := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          simp only [P,map_mul,starRingEnd_self_apply]
          ring
        _ = T * starRingEnd ℂ T := by
          dsimp [T]
          simp only [← Finset.mul_sum, ← Finset.sum_mul, map_sum, map_mul,starRingEnd_self_apply]
        _ = _ := mul_comm _ _
    rw [hp,Complex.conj_mul']
    by_cases hbc : b=c
    · subst c
      have he : T = if i=j then 1 else 0 := horth _ _ _
      by_cases hij : i=j <;> simp [he,hij]
    · have hv : ‖T‖^2 = (1:ℝ)/6 := hunb _ _ _ _ hbc
      have hc := congrArg Complex.ofReal hv
      simpa only [Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
        ite_eq_right hbc] using hc
  let D (p : Fin m × Fin 5) := P p.1 p.2.castSucc - P p.1 (Fin.last 5)
  have dual (p q : Fin m × Fin 5) :
      ℓ p.1 p.2.castSucc (D q) = if p=q then 1 else 0 := by
    rcases p with ⟨b,i⟩
    rcases q with ⟨c,j⟩
    simp only [D,map_sub,gram]
    by_cases hbc : b=c
    · subst c
      have hlast : i.castSucc ≠ (5 : Fin 6) := by
        intro he
        have h := congrArg Fin.val he
        have := i.isLt
        change i.val = 5 at h
        omega
      simp [hlast]
    · simp [hbc]
  have hLI : LinearIndependent ℂ D := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg p
    have hh := congrArg (ℓ p.1 p.2.castSucc) hg
    simpa only [map_sum,map_smul,map_zero,dual,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hh
  have hdim := hLI.fintype_card_le_finrank
  have hN : m*5 ≤ 36 := by
    simpa [Fintype.card_prod,Module.finrank_matrix] using hdim
  exact_mod_cast (show m ≤ 7 by omega)

#print axioms target_bound

end SharpBounds

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.LogRankPartitionExponentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : LogRankPartitionExponentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/log-rank-partition-exponent/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Boolean Matrix Rank-to-Monochromatic-Partition Exponent (log₂ K ≤ r^C + 1) (`log-rank-partition-exponent`):
    Exponent C in log₂ K ≤ r^C + 1 bounding monochromatic rectangle partitions of rank-r Boolean matrices. -/
def LogRankPartitionExponentBound (C : ℝ) : Prop :=
  ∀ (m n r : ℕ) (M : Fin m → Fin n → ℝ) (U : Fin m → Fin r → ℝ) (V : Fin r → Fin n → ℝ),
    2 ≤ r →
    (∀ i : Fin m, ∀ j : Fin n, (M i j = 0 ∨ M i j = 1) ∧ M i j = ∑ t : Fin r, U i t * V t j) →
    ∃ (K : ℕ) (lbl : Fin m → Fin n → Fin K) (Rset : Fin K → Fin m → Prop)
      (Cset : Fin K → Fin n → Prop) (val : Fin K → ℝ),
      1 ≤ K ∧
      (Real.log (K : ℝ) / Real.log 2) ≤ ((r : ℝ) ^ C) + 1 ∧
      (∀ i j, Rset (lbl i j) i ∧ Cset (lbl i j) j ∧ M i j = val (lbl i j)) ∧
      (∀ q i j, Rset q i → Cset q j → M i j = val q)

theorem target_bound : LogRankPartitionExponentBound 1 := by
  intro m n r M U V _ hM
  let col (j : Fin n) : Fin r → ℝ := fun t => V t j
  let S := Submodule.span ℝ (Set.range col)
  let d := Module.finrank ℝ S
  obtain ⟨f,hf,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range col)
  have hD : d ≤ r := by
    have h := Submodule.finrank_le S
    simpa [d,Module.finrank_fin_fun] using h
  let pick (j : Fin d) : Fin n := (hf j).choose
  have hpick (j : Fin d) : col (pick j) = f j := (hf j).choose_spec
  let rowMap (i : Fin m) : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ t, U i t * x t
      map_add' := by
        intro a b
        simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring }
  have hm (i : Fin m) (j : Fin n) : rowMap i (col j) = M i j := (hM i j).2.symm
  let bit (i : Fin m) (j : Fin n) : Bool := decide (M i j = 1)
  have hb (i : Fin m) (j : Fin n) : M i j = if bit i j then 1 else 0 := by
    rcases (hM i j).1 with h | h <;> simp [bit,h]
  let tag (i : Fin m) : Fin d → Bool := fun k => bit i (pick k)
  have eq_row (i i' : Fin m) (he : tag i = tag i') (j : Fin n) : M i j = M i' j := by
    let T := LinearMap.ker (rowMap i - rowMap i')
    have hT : Submodule.span ℝ (Set.range f) ≤ T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change (rowMap i - rowMap i') (f k) = 0
      rw [← hpick k,LinearMap.sub_apply,hm,hm,sub_eq_zero,hb i,hb i']
      have hk : bit i (pick k) = bit i' (pick k) := congrFun he k
      rw [hk]
    have hj : col j ∈ Submodule.span ℝ (Set.range f) := by
      rw [hspan]
      exact Submodule.subset_span ⟨j,rfl⟩
    have hTj := hT hj
    change (rowMap i - rowMap i') (col j) = 0 at hTj
    simpa only [LinearMap.sub_apply,hm,sub_eq_zero] using hTj
  let K := 2^(d+1)
  have hK : 1 ≤ K := by
    exact Nat.pow_pos (by decide : 0 < (2:ℕ))
  have hc : Fintype.card ((Fin d → Bool) × Bool) = K := by
    simp [K,Fintype.card_prod,pow_succ]
  let e : ((Fin d → Bool) × Bool) ≃ Fin K := Fintype.equivFinOfCardEq hc
  let lbl (i : Fin m) (j : Fin n) := e (tag i,bit i j)
  let Rset (q : Fin K) (i : Fin m) := tag i = (e.symm q).1
  let Cset (q : Fin K) (j : Fin n) :=
    ∀ i : Fin m, tag i = (e.symm q).1 → bit i j = (e.symm q).2
  let val (q : Fin K) : ℝ := if (e.symm q).2 then 1 else 0
  have hLog : Real.log (K : ℝ) / Real.log 2 = (d:ℝ)+1 := by
    simp only [K,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
  refine ⟨K,lbl,Rset,Cset,val,hK,?_,?_,?_⟩
  · rw [hLog,Real.rpow_one]
    have hdr : (d:ℝ) ≤ (r:ℝ) := by exact_mod_cast hD
    exact add_le_add hdr le_rfl
  · intro i j
    have he : e.symm (lbl i j) = (tag i,bit i j) := e.symm_apply_apply _
    refine ⟨by simp [Rset,he],?_,by simpa [val,he] using hb i j⟩
    intro i' hi'
    have htag : tag i' = tag i := by simpa only [he] using hi'
    have hh := eq_row i' i htag j
    simp only [he,bit,hh]
  · intro q i j hR hC
    have hb' : bit i j = (e.symm q).2 := hC i hR
    simpa only [hb',val] using hb i j

#print axioms target_bound

end SharpBounds

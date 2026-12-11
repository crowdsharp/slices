/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_mms_divisible_baranyai_k1_k2_cases/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- MMS Sharpness Witness at n = 11, k = 3 (Four −5s and Seven +3s Have Total Sum +1 ≥ 0 Yet Only C(7, 3) = 35 < C(10, 2) = 45 Nonnegative Triples!) (`lemma-mms-divisible-baranyai-k1-k2-cases`): Demonstrates why a linear threshold above 3k is required in the Manickam–Miklós–Singhi Conjecture: at k = 3, n = 10 = 3k + 1, three copies of −7 and seven copies of +3 sum to 0, yet every nonnegative 3-subset must omit −7, giving only C(7, 3) = 35 < C(9, 2) = 36 nonnegative 3-subsets. -/
def lemma_mms_divisible_baranyai_k1_k2_cases_spec : Prop :=
  -- Exact n = 10, k = 3 counterexample below 4k = 12 (three -7s and seven +3s: sum = 0, only 35 < 36 nonnegative 3-sets!):
  let x : Fin 10 → ℝ := fun i => if i.val < 3 then (-7 : ℝ) else (3 : ℝ)
  (∑ i : Fin 10, x i = 0) ∧
  (((Finset.univ.powersetCard 3).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card = 35) ∧
  (35 < Nat.choose (10 - 1) (3 - 1))

theorem target_lemma : lemma_mms_divisible_baranyai_k1_k2_cases_spec := by
  let y : Fin 10 → ℤ := fun i => if i.val < 3 then -7 else 3
  let x : Fin 10 → ℝ := fun i => if i.val < 3 then -7 else 3
  change (∑ i, x i = 0) ∧
    (((Finset.univ.powersetCard 3).filter fun S => 0 ≤ ∑ i ∈ S, x i).card = 35) ∧
    (35 < Nat.choose (10 - 1) (3 - 1))
  have he (i) : x i = (y i : ℝ) := by dsimp [x,y]; split <;> norm_num
  have hsum : (∑ i, y i) = 0 := by decide +kernel
  have hcount : ((Finset.univ.powersetCard 3).filter fun S => 0 ≤ ∑ i ∈ S, y i).card = 35 := by
    decide +kernel
  refine ⟨?_, ?_, by decide⟩
  · simp only [he]
    exact_mod_cast hsum
  · have hfilter :
        ((Finset.univ.powersetCard 3).filter fun S => 0 ≤ ∑ i ∈ S, x i) =
        ((Finset.univ.powersetCard 3).filter fun S => 0 ≤ ∑ i ∈ S, y i) := by
        ext S
        simp only [Finset.mem_filter, he]
        constructor
        · rintro ⟨hs, hx⟩
          exact ⟨hs, by exact_mod_cast hx⟩
        · rintro ⟨hs, hy⟩
          exact ⟨hs, by exact_mod_cast hy⟩
    rwa [hfilter]

#print axioms target_lemma

end CrowdSharp.Lemmas

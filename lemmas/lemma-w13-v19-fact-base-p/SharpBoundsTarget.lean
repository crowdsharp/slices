/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_v19_fact_base_p/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace CrowdSharp.Lemmas

/-- v_19(19!) = 1 -/
noncomputable def lemma_w13_v19_fact_base_p_spec : Prop :=
  padicValNat 19 (Nat.factorial 19) = 1

private instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem valuation_formula {n : ℕ} (h0 : n ≠ 0) (hn : n < 19 ^ 3) :
    padicValNat 19 n.factorial = n / 19 + n / 361 := by
  have hlog : Nat.log 19 n < 3 :=
    (Nat.log_lt_iff_lt_pow (by decide) h0).2 hn
  have h := multiplicity_factorial (p := 19) hlog
  have hs : Finset.Ico (1 : ℕ) 3 = {1, 2} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  norm_num at h
  simpa only [padicValNat, Nat.fst_maxPowDvdDiv] using h
theorem target_lemma : lemma_w13_v19_fact_base_p_spec := by
  unfold lemma_w13_v19_fact_base_p_spec
  rw [valuation_formula (by decide) (by decide)]

#print axioms target_lemma

end CrowdSharp.Lemmas

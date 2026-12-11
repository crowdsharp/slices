import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kr/b78-kripke-s5-equiv-3/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Number of S5 equivalence frames on 3 worlds: `1 + 3 + 1 = 5 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let eqs := (Finset.univ : Finset (Fin 3 → Fin 3 → Bool)).filter
    (fun R => (∀ i, R i i = true) ∧ (∀ i j, R i j = R j i) ∧ (∀ i j k, R i j = true → R j k = true → R i k = true))
  C ≤ (eqs.card : ℝ) ∧ (∀ i : Fin 3, (Finset.univ : Finset (Fin 3)).card = 3)

theorem target_bound : target_pred (5) := by
  unfold target_pred
  let T := (Finset.univ : Finset (Fin 3 → Fin 3 → Bool)).filter
    (fun R => (∀ i, R i i = true) ∧ (∀ i j, R i j = R j i) ∧
      (∀ i j k, R i j = true → R j k = true → R i k = true))
  change (5 : ℝ) ≤ (T.card : ℝ) ∧ _
  have hcount : T.card = 5 := by decide
  refine ⟨?_, fun _ => by simp only [Finset.card_univ, Fintype.card_fin]⟩
  rw [hcount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

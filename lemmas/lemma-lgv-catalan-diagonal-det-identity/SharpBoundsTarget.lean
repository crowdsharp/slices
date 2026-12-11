import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_lgv_catalan_diagonal_det_identity/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- LGV Diagonal Catalan Identity (C(2m, m)² − C(2m, m − 1) C(2m, m + 1) = C(2m, m)² / (m + 1)) (`lemma-lgv-catalan-diagonal-det-identity`): Since C(2m, m−1) = (m/(m+1)) C(2m, m) = C(2m, m+1), the 2 × 2 LGV determinant at n = 2m, k = m satisfies (m + 1)² det(M) = (2m + 1) C(2m, m)², proving strict positivity and exact Narayana divisibility. -/
def lemma_lgv_catalan_diagonal_det_identity_spec : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ((m + 1) ^ 2) * ((Nat.choose (2 * m) m) ^ 2 - (Nat.choose (2 * m) (m - 1)) * (Nat.choose (2 * m) (m + 1))) =
      (2 * m + 1) * ((Nat.choose (2 * m) m) ^ 2)

theorem target_lemma : lemma_lgv_catalan_diagonal_det_identity_spec := by
  intro m hm
  let b := (2 * m).choose m
  let c := (2 * m).choose (m + 1)
  have hsame : (2 * m).choose (m - 1) = c := by
    have h := Nat.choose_symm (show m + 1 ≤ 2 * m by omega)
    simpa only [c, show 2 * m - (m + 1) = m - 1 by omega] using h
  have hrel : c * (m + 1) = b * m := by
    simpa only [b, c, show 2 * m - m = m by omega] using Nat.choose_succ_right_eq (2 * m) m
  change (m + 1)^2 * (b^2 - (2*m).choose (m-1) * c) = (2*m+1) * b^2
  rw [hsame, Nat.mul_sub_left_distrib]
  have hprod : (m + 1)^2 * (c * c) = (b * m)^2 := by
    calc
      _ = (c * (m + 1))^2 := by ring
      _ = _ := by rw [hrel]
  rw [hprod]
  have hring : (m + 1)^2 * b^2 = (2*m+1) * b^2 + (b * m)^2 := by ring
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

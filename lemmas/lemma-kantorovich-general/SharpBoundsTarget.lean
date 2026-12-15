/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_kantorovich_general_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_kantorovich_general_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-kantorovich-general`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-kantorovich-general/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- General Kantorovich Inequality on [m, M]: (∑ p_i x_i)(∑ p_i / x_i) ≤ (m + M)² / (4 m M) -/
noncomputable def lemma_kantorovich_general_spec : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ) (m M : ℝ),
    0 < m → m ≤ M → (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i) = 1 →
    (∀ i, m ≤ x i ∧ x i ≤ M) →
    (∑ i : Fin n, p i * x i) * (∑ i : Fin n, p i / x i) ≤ (m + M) ^ 2 / (4 * m * M)

theorem target_lemma : lemma_kantorovich_general_spec := by
  intro n x p m M hm hmM hp hmass hrai
  have hM : 0 < M := hm.trans_le hmM
  let c := m*M
  have hc : 0 < c := mul_pos hm hM
  let A := ∑ i, p i * x i
  let B := ∑ i, p i / x i
  have hx (i : Fin n) : 0 < x i := hm.trans_le (hrai i).1
  have hterm (i : Fin n) : p i*x i + c*(p i/x i) ≤ (m+M)*p i := by
    have hfac := mul_nonneg (sub_nonneg.mpr (hrai i).2) (sub_nonneg.mpr (hrai i).1)
    have hlocal : x i + c / x i ≤ m+M := by
      rw [← le_sub_iff_add_le', div_le_iff₀ (hx i)]
      dsimp [c]
      nlinarith only [hfac]
    convert mul_le_mul_of_nonneg_right hlocal (hp i) using 1
    field_simp [(hx i).ne']
  have hsum : A+c*B ≤ m+M := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm i)
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib, hmass, mul_one, A, B] using h
  have hzero : 0 ≤ A+c*B :=
    add_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hx i).le))
      (mul_nonneg hc.le (Finset.sum_nonneg (fun i _ => div_nonneg (hp i) (hx i).le)))
  apply (le_div_iff₀ (show 0 < 4*m*M by positivity)).2
  have hl : 4*c*(A*B) ≤ (A+c*B)^2 := by nlinarith only [sq_nonneg (A-c*B)]
  have hh := pow_le_pow_left₀ hzero hsum 2
  have h := hl.trans hh
  change A*B*(4*m*M) ≤ _
  simpa only [c, mul_assoc, mul_left_comm, mul_comm] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

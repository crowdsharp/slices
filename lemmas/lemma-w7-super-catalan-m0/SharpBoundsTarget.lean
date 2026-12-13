import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_super_catalan_m0_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_super_catalan_m0_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-super-catalan-m0`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-super-catalan-m0/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Super-Catalan Boundary S(0, n) = C(2n, n). -/
noncomputable def lemma_w7_super_catalan_m0_spec : Prop :=
  ∀ n : ℕ, (Nat.factorial 0 * Nat.factorial (2 * n)) / (Nat.factorial 0 * Nat.factorial n * Nat.factorial (0 + n)) = Nat.choose (2 * n) n

theorem target_lemma : lemma_w7_super_catalan_m0_spec := by
  intro n
  rw [Nat.choose_eq_factorial_div_factorial (show n ≤ 2 * n by omega)]
  rw [show 2 * n - n = n by omega]
  simp only [Nat.factorial_zero, Nat.one_mul, Nat.zero_add]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_book_trees_ge_pow2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_book_trees_ge_pow2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-book-trees-ge-pow2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-book-trees-ge-pow2/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Book Spanning Trees Exponential Lower Bound τ(B_n) ≥ 2^n. -/
noncomputable def lemma_w8_book_trees_ge_pow2_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 ^ n ≤ (n + 2) * 2 ^ (n - 1)

theorem target_lemma : lemma_w8_book_trees_ge_pow2_spec := by
  intro n hn
  have e : n = (n-1)+1 := by omega
  calc
    2^n = 2^(n-1)*2 := (congrArg (fun k : Nat => (2:Nat)^k) e).trans (Nat.pow_succ _ _)
    _ = 2*2^(n-1) := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

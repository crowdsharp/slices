/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_karp_lipton_self_reducibility : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_karp_lipton_self_reducibility := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-karp-lipton-self-reducibility`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-karp-lipton-self-reducibility/ (exclude .lake/) -/

import Mathlib.Data.Fin.VecNotation

/-!
# SAT Downward Self-Reducibility Split (Karp–Lipton Engine)
CrowdSharp Structural Lemma `lemma-pnp-karp-lipton-self-reducibility` (P vs. NP Buildup — `summit-structural-complexity-ph-toda-mip`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-karp-lipton-self-reducibility`. -/
def pnp_karp_lipton_self_reducibility : Prop :=
  ∀ (n : ℕ) (φ : (Fin (n + 1) → Bool) → Bool),
    (∃ x, φ x = true) ↔
      (∃ y : Fin n → Bool, φ (Fin.cons false y) = true) ∨
      (∃ y : Fin n → Bool, φ (Fin.cons true y) = true)

theorem target_lemma : pnp_karp_lipton_self_reducibility := by
  intro n φ
  constructor
  · rintro ⟨x, hx⟩
    cases hbit : x 0
    · have he : Fin.cons false (Fin.tail x) = x := by rw [← hbit, Fin.cons_self_tail]
      exact Or.inl ⟨Fin.tail x, by simpa only [he] using hx⟩
    · have he : Fin.cons true (Fin.tail x) = x := by rw [← hbit, Fin.cons_self_tail]
      exact Or.inr ⟨Fin.tail x, by simpa only [he] using hx⟩
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact ⟨Fin.cons false y, hy⟩
    · exact ⟨Fin.cons true y, hy⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

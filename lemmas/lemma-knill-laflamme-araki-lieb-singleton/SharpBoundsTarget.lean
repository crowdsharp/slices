import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Knill–Laflamme Entropy Decoupling Proof of Quantum Singleton Bound (S(R) + S(A) = S(BC) ≤ S(B) + S(C) ⇒ n − k ≥ 2(d − 1)) (`lemma-knill-laflamme-araki-lieb-singleton`): Adding the two purified decoupling inequalities k + S_A = S_{RA} = S_{BC} ≤ S_B + S_C and k + S_B = S_{RB} = S_{AC} ≤ S_A + S_C cancels S_A + S_B directly to yield 2k ≤ 2 S_C ≤ 2(n − 2(d − 1)), proving the Quantum Singleton bound n − k ≥ 2(d − 1). -/
def lemma_knill_laflamme_araki_lieb_singleton_spec : Prop :=
  ∀ (k n d : ℕ) (SA SB SC : ℝ),
    2 * (d - 1) ≤ n →
    (k : ℝ) + SA ≤ SB + SC →
    (k : ℝ) + SB ≤ SA + SC →
    SC ≤ ((n - 2 * (d - 1) : ℕ) : ℝ) →
    2 * (d - 1) + k ≤ n

theorem target_lemma : lemma_knill_laflamme_araki_lieb_singleton_spec := by
  intro k n d a b c hn h1 h2 h3
  have bound : (k:ℝ) ≤ c := by linarith
  have hk : k ≤ n-2*(d-1) := by exact_mod_cast (bound.trans h3)
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_pollock_17_requires_five_tetrahedral_numbers/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pollock Sharpness Obstruction at n = 17 (17 Is Not a Sum of ≤ 4 Tetrahedral Numbers, 17 = 10 + 4 + 1 + 1 + 1) (`lemma-pollock-17-requires-five-tetrahedral-numbers`): Since T₄ = 20 > 17, any representation of 17 uses {0, 1, 4, 10}, and exhaustive check shows 4 summands from {0, 1, 4, 10} never sum to 17 while 10 + 4 + 1 + 1 + 1 = 17 uses 5. -/
def tetNumL (k : ℕ) : ℕ := k * (k + 1) * (k + 2) / 6

def lemma_pollock_17_requires_five_tetrahedral_numbers_spec : Prop :=
  (17 = tetNumL 3 + tetNumL 2 + tetNumL 1 + tetNumL 1 + tetNumL 1) ∧
  (∀ a b c d : ℕ, tetNumL a + tetNumL b + tetNumL c + tetNumL d ≠ 17)

theorem target_lemma : lemma_pollock_17_requires_five_tetrahedral_numbers_spec := by
  refine ⟨by decide, ?_⟩
  intro a b c d h
  have small (x : ℕ) (hx : tetNumL x ≤ 17) : x ≤ 3 := by
    by_contra! hn
    have hprod : 120 ≤ x*(x+1)*(x+2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (show 4 ≤ x by omega) (show 5 ≤ x+1 by omega))
        (show 6 ≤ x+2 by omega)
    dsimp only [tetNumL] at hx
    omega
  have ha := small a (by omega)
  have hb := small b (by omega)
  have hc := small c (by omega)
  have hd := small d (by omega)
  have hex : ∀ i j k l : Fin 4, tetNumL i.val + tetNumL j.val + tetNumL k.val + tetNumL l.val ≠ 17 :=
    by decide
  exact hex ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

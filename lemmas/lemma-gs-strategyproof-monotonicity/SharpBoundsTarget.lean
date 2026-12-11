import Mathlib.Order.Fin.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Gibbard–Satterthwaite Monotonicity Lemma (Lifting Winner f(P) in Voter i's Ranking Preserves Winner f(P') = f(P)) (`lemma-gs-strategyproof-monotonicity`): Proves Maskin/Benoit monotonicity of strategy-proof voting rules: if a = f(P) wins and voter i moves a upward to r'_i, then a' = f(P') ≠ a cannot lie above a in r'_i (else i would deviate from P to P', since P_i also ranks a' above a!) nor below a in r'_i (else i would deviate from P' back to P!), forcing f(P') = a. -/
def lemma_gs_strategyproof_monotonicity_spec : Prop :=
  ∀ {n m : ℕ} (f : (Fin n → Equiv.Perm (Fin m)) → Fin m),
    (∀ (P : Fin n → Equiv.Perm (Fin m)) (i : Fin n) (r' : Equiv.Perm (Fin m)),
      ¬ (P i (f P) < P i (f (Function.update P i r')))) →
    ∀ (P : Fin n → Equiv.Perm (Fin m)) (i : Fin n) (r' : Equiv.Perm (Fin m)),
      (∀ b : Fin m, r' (f P) < r' b → P i (f P) < P i b) →
      f (Function.update P i r') = f P

theorem target_lemma : lemma_gs_strategyproof_monotonicity_spec := by
  intro n m f hs P i r hmono
  let Q := Function.update P i r
  have hrev : Function.update Q i (P i)=P := by simp [Q]
  have hnew := hs Q i (P i)
  rw [hrev] at hnew
  have hQi : Q i=r := Function.update_self _ _ _
  rw [hQi] at hnew
  change f Q=f P
  by_contra ne
  have hd : r (f Q) ≠ r (f P) := fun he => ne (r.injective he)
  exact hs P i r (hmono _ (lt_of_le_of_ne (le_of_not_gt hnew) (Ne.symm hd)))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

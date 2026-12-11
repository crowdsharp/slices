/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_walsh_hadamard_character_orthogonality/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Walsh–Hadamard Character Orthogonality on {0, 1}ⁿ (∑_r (-1)^{⟨x ⊕ y, r⟩} = 2ⁿ · 1_{x = y}) (`lemma-walsh-hadamard-character-orthogonality`): Proves exact orthogonality of the 2ⁿ Walsh–Hadamard characters χ_x(r) = (-1)^{⟨x, r⟩}: if x ≠ y at coordinate i₀, pairing each r with r ⊕ e_{i₀} flips (-1)^{⟨x⊕y, r⟩} and cancels the sum to 0. -/
def lemma_walsh_hadamard_character_orthogonality_spec : Prop :=
  ∀ (n : ℕ) (x y : Fin n → Bool),
    (Finset.univ.sum (fun r : Fin n → Bool =>
      (if ((Finset.univ.filter (fun i : Fin n => (x i != y i) && r i)).card % 2 = 1)
       then (-1 : ℝ) else (1 : ℝ)))) =
      if x = y then (2 ^ n : ℝ) else 0

private noncomputable def sign (b : Bool) : ℝ := if b then -1 else 1

private theorem sign_prod {ι : Type} (s : Finset ι) (p : ι → Bool) :
    (∏ i ∈ s, sign (p i)) = if ((s.filter fun i => p i).card % 2 = 1) then -1 else 1 := by
  classical
  unfold sign
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  rw [neg_one_pow_eq_pow_mod_two]
  rcases (show (s.filter fun i => p i).card % 2 = 0 ∨
      (s.filter fun i => p i).card % 2 = 1 by omega) with h|h <;> simp [h]

private theorem sum_bool_pair (f : Bool → ℝ) : ∑ i : Bool, f i = f true+f false := by
  rw [Fintype.univ_bool,Finset.sum_insert (by decide),Finset.sum_singleton]

private theorem local_sum (a b : Bool) :
    (∑ r : Bool, sign ((a != b) && r)) = if a=b then 2 else 0 := by
  rw [sum_bool_pair]
  cases a <;> cases b <;> norm_num [sign]

private theorem sign_ortho {n : ℕ} (x y : Fin n → Bool) :
    (∑ r : Fin n → Bool, ∏ i : Fin n, sign ((x i != y i) && r i)) =
      if x = y then (2:ℝ)^n else 0 := by
  rw [← Fintype.prod_sum (fun (i : Fin n) (t : Bool) => sign ((x i != y i) && t))]
  simp only [local_sum]
  by_cases h : x=y
  · subst y
    simp [Fintype.card_fin]
  · rw [ite_eq_right h]
    have hd : ∃ i, x i ≠ y i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := hd
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem target_lemma : lemma_walsh_hadamard_character_orthogonality_spec := by
  intro n x y
  simpa only [sign_prod] using sign_ortho x y

#print axioms target_lemma

end CrowdSharp.Lemmas

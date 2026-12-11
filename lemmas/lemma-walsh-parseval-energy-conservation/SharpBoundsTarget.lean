/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_walsh_parseval_energy_conservation/ -/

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

/-- Boolean Walsh–Hadamard Parseval Identity (∑_{x ∈ {0,1}ⁿ} ĝ(x)² = 2⁻ⁿ ∑_{r ∈ {0,1}ⁿ} g(r)²) (`lemma-walsh-parseval-energy-conservation`): Proves Parseval's energy conservation theorem on the Boolean hypercube: the sum of squared Fourier–Walsh coefficients equals the empirical second moment 2⁻ⁿ ∑_r g(r)². -/
def lemma_walsh_parseval_energy_conservation_spec : Prop :=
  ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ),
    (Finset.univ.sum (fun x : Fin n → Bool =>
      ((1 / (2 ^ n : ℝ)) * Finset.univ.sum (fun r : Fin n → Bool =>
        g r * (if ((Finset.univ.filter (fun i : Fin n => x i && r i)).card % 2 = 1)
               then (-1 : ℝ) else 1))) ^ 2)) =
      (1 / (2 ^ n : ℝ)) * Finset.univ.sum (fun r : Fin n → Bool => (g r) ^ 2)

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

private noncomputable def char {n : ℕ} (x r : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, sign (x i && r i)

private theorem char_card {n : ℕ} (x r : Fin n → Bool) :
    char x r = if ((Finset.univ.filter fun i : Fin n => x i && r i).card % 2 = 1)
      then -1 else 1 := sign_prod _ _

private theorem char_ortho {n : ℕ} (r s : Fin n → Bool) :
    (∑ x : Fin n → Bool, char x r*char x s) = if r=s then (2:ℝ)^n else 0 := by
  calc
    _ = ∑ x : Fin n → Bool, ∏ i : Fin n, sign ((r i != s i) && x i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [char,char,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      cases hx : x i <;> cases hr : r i <;> cases hs : s i <;> norm_num [sign,hx,hr,hs]
    _ = _ := sign_ortho r s

private noncomputable def coeffW {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (1/(2:ℝ)^n) * ∑ r : Fin n → Bool, g r * char x r

private theorem parsevalW {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, (coeffW g x)^2) = (1/(2:ℝ)^n) * ∑ r : Fin n → Bool, (g r)^2 := by
  let D : ℝ := 2^n
  let A (x r s : Fin n → Bool) := (g r*g s)*(char x r*char x s)
  have hs (x : Fin n → Bool) : (coeffW g x)^2 =
      (1/D)^2 * ∑ r : Fin n → Bool, ∑ s : Fin n → Bool, A x r s := by
    unfold coeffW
    rw [mul_pow,show (∑ r : Fin n → Bool, g r*char x r)^2 =
      (∑ r : Fin n → Bool, g r*char x r)*(∑ r : Fin n → Bool, g r*char x r) from pow_two _,
      Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    unfold A
    ring
  have swap : (∑ x : Fin n → Bool, ∑ r : Fin n → Bool, ∑ s : Fin n → Bool, A x r s) =
      ∑ r : Fin n → Bool, ∑ s : Fin n → Bool, ∑ x : Fin n → Bool, A x r s := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
  have hin (r : Fin n → Bool) :
      (∑ s : Fin n → Bool, ∑ x : Fin n → Bool, A x r s) = (g r)^2 * D := by
    classical
    simp only [A,← Finset.mul_sum,char_ortho]
    rw [Finset.sum_eq_single r]
    · simp [pow_two,D]
    · intro s _ hsr
      simp [Ne.symm hsr]
    · simp
  rw [Finset.sum_congr rfl (fun x _ => hs x),← Finset.mul_sum,swap,
    Finset.sum_congr rfl (fun r _ => hin r),← Finset.sum_mul]
  change (1/D)^2 * ((∑ r : Fin n → Bool, (g r)^2)*D) = (1/D)*_
  field_simp [show D ≠ 0 by dsimp [D]; positivity]

theorem target_lemma : lemma_walsh_parseval_energy_conservation_spec := by
  intro n g
  simpa only [coeffW,char_card] using parsevalW g

#print axioms target_lemma

end CrowdSharp.Lemmas

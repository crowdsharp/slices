/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_mols_universal_n_minus_one_cap/ -/

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Universal MOLS Upper Bound (At Most n − 1 Pairwise Orthogonal Latin Squares of Order n ≥ 2 Can Exist) (`lemma-mols-universal-n-minus-one-cap`): Relabeling the symbols of each of k MOLS so row 0 reads (0, 1, …, n − 1) preserves pairwise orthogonality; then cell (1, 0) cannot equal 0 (already in column 0 at row 0), and no two squares can share value s at (1, 0) (else pair (s, s) repeats (0, s)'s (s, s)!), limiting k ≤ n − 1! -/
def lemma_mols_universal_n_minus_one_cap_spec : Prop :=
  ∀ (n k : ℕ) (L : Fin k → Fin n → Fin n → Fin n),
    2 ≤ n →
    (∀ r : Fin k, (∀ i : Fin n, Function.Bijective (fun j => L r i j)) ∧
                  (∀ j : Fin n, Function.Bijective (fun i => L r i j))) →
    (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      Function.Injective (fun p : Fin n × Fin n => (L r₁ p.1 p.2, L r₂ p.1 p.2))) →
    k ≤ n - 1

theorem target_lemma : lemma_mols_universal_n_minus_one_cap_spec := by
  intro n k L hn hL horth
  let zero : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  let e (r : Fin k) : Equiv.Perm (Fin n) := Equiv.ofBijective (L r zero) ((hL r).1 zero)
  let f (r : Fin k) := (e r).symm (L r one zero)
  have hf (r) : L r zero (f r) = L r one zero := (e r).apply_symm_apply _
  have hnz (r) : f r ≠ zero := by
    intro h
    have he := hf r
    rw [h] at he
    have he' := ((hL r).2 zero).injective he
    have hh := congrArg Fin.val he'
    change 0 = 1 at hh
    omega
  have hinj : Function.Injective f := by
    intro r s h
    by_contra hne
    have hpair : (L r zero (f r), L s zero (f r)) = (L r one zero, L s one zero) := by
      rw [hf r, h, hf s]
    have hpt := (horth r s hne) (show (L r (zero,f r).1 (zero,f r).2, L s (zero,f r).1 (zero,f r).2) =
        (L r (one,zero).1 (one,zero).2, L s (one,zero).1 (one,zero).2) from hpair)
    have he := congrArg (fun p : Fin n × Fin n => p.1.val) hpt
    change 0 = 1 at he
    omega
  let g (r : Fin k) : ↥(({zero} : Set (Fin n))ᶜ) := ⟨f r, hnz r⟩
  have hg : Function.Injective g := fun _ _ h => hinj (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective g hg
  simpa only [Fintype.card_compl_set, @Fintype.card_unique ({zero} : Set (Fin n)), Fintype.card_fin] using hc

#print axioms target_lemma

end CrowdSharp.Lemmas

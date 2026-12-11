import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum.Prime

/- @donor: finite-residue-wheel-union-budget | Bounds the number of covered and uncovered points for an arbitrary finite ambient wheel and event family. -/
section CrowdSharpDonor
namespace CrowdSharpWheel
open scoped BigOperators
open Finset

theorem cover_eq {α ι : Type*} [DecidableEq α] [Fintype ι] (U : Finset α) (E : ι → Finset α)
    (d : ∀ x, Decidable (∃ i, x ∈ E i)) :
    (U.biUnion (fun x => @ite (Finset α) (∃ i, x ∈ E i) (d x) {x} ∅)) =
      univ.biUnion (fun i => U ∩ E i) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, hax⟩ := mem_biUnion.mp hx
    split at hax
    · rename_i h
      obtain ⟨i, hi⟩ := h
      have he := mem_singleton.mp hax
      subst x
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨ha, hi⟩⟩
    · exact (notMem_empty _ hax).elim
  · intro hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨hu, he⟩ := mem_inter.mp hi
    exact mem_biUnion.mpr ⟨x, hu, by rw [if_pos ⟨i, he⟩]; exact mem_singleton_self _⟩

theorem coverCardInt {α ι : Type*} [DecidableEq α] [Fintype ι] (U : Finset α) (E : ι → Finset α)
    (d : ∀ x, Decidable (∃ i, x ∈ E i)) :
    ((U.biUnion (fun x => @ite (Finset α) (∃ i, x ∈ E i) (d x) {x} ∅)).card : ℤ) ≤
      ∑ i, ((U ∩ E i).card : ℤ) := by
  rw [cover_eq]
  exact_mod_cast (card_biUnion_le (s := univ) (t := fun i => U ∩ E i))

theorem uncoveredCardInt {α ι : Type*} [DecidableEq α] [Fintype ι] (U : Finset α) (E : ι → Finset α) :
    (U.card : ℤ) - (∑ i, ((U ∩ E i).card : ℤ)) ≤
      (U \ (univ.biUnion fun i => U ∩ E i)).card := by
  have hm : univ.biUnion (fun i => U ∩ E i) ⊆ U :=
    fun _ hx => (mem_inter.mp (mem_biUnion.mp hx).choose_spec.2).1
  have hcard := card_sdiff_add_card_eq_card hm
  have hb := coverCardInt U E (fun _ => inferInstance)
  rw [cover_eq] at hb
  omega

example : ((({1, 2, 3} : Finset ℕ).biUnion (fun x =>
      if ∃ i : Fin 1, x ∈ (fun _ : Fin 1 => ({2} : Finset ℕ)) i
      then ({x} : Finset ℕ) else ∅)).card : ℤ) ≤
    ∑ _i : Fin 1, ((({1, 2, 3} : Finset ℕ) ∩ {2}).card : ℤ) :=
  coverCardInt {1, 2, 3} (fun _ : Fin 1 => {2}) (fun _ => inferInstance)

end CrowdSharpWheel
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-staircase-bonferroni-wheelcaps/ -/



namespace CrowdSharp.Lemmas

/-- Wheel-30030 coprime density and pairwise Bonferroni lower-bound inequality on finite residue sets:
    `φ(30030) = 5760` and for any finite ambient set `U` and prime residue events `E : Fin k → Finset ℕ`,
    `|U \ ⋃_i E_i| ≥ |U| - ∑_i |E_i|`. -/
def staircase_bonferroni_wheel_spec : Prop :=
  Nat.totient 30030 = 5760 ∧
  ∀ (U : Finset ℕ) (k : ℕ) (E : Fin k → Finset ℕ),
    ((U.biUnion (fun x => if ∃ i, x ∈ E i then ({x} : Finset ℕ) else ∅)).card : ℤ) ≤
      ∑ i : Fin k, ((U ∩ E i).card : ℤ)

theorem target_lemma : staircase_bonferroni_wheel_spec := by
  refine ⟨?_, fun U k E => CrowdSharpWheel.coverCardInt U E (fun _ => inferInstance)⟩
  have hfactor : (30030 : ℕ) = (((((2 * 3) * 5) * 7) * 11) * 13) := rfl
  rw [hfactor, Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_mul (by decide)]
  rw [Nat.totient_prime (by norm_num : Nat.Prime 2),
    Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime (by norm_num : Nat.Prime 7),
    Nat.totient_prime (by norm_num : Nat.Prime 11),
    Nat.totient_prime (by norm_num : Nat.Prime 13)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

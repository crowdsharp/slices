import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/- @donor: admissible-tuple-finite-residue-test | Only primes at most the tuple cardinality can cover every residue, with generic witness construction. -/
section CrowdSharpDonor
namespace CrowdSharpAdmissible

/-- It suffices to examine the primes up to the number of shifts. -/
theorem of_small_prime_test (S : Finset ℕ)
    (h : ∀ p, p.Prime → p ≤ S.card → (S.image (fun x => x % p)).card < p) :
    ∀ p, p.Prime → (S.image (fun x => x % p)).card < p := by
  intro p hp
  by_cases hn : p ≤ S.card
  · exact h p hp hn
  · exact Finset.card_image_le.trans_lt (Nat.lt_of_not_ge hn)

/-- The numerical test can instead provide one missing residue for each small prime. -/
theorem of_small_missing_residues (S : Finset ℕ)
    (h : ∀ p, p.Prime → p ≤ S.card → ∃ r < p, r ∉ S.image (fun x => x % p)) :
    ∀ p, p.Prime → (S.image (fun x => x % p)).card < p := by
  apply of_small_prime_test
  intro p hp hsize
  obtain ⟨r, hr, hmiss⟩ := h p hp hsize
  have hs : S.image (fun x => x % p) ⊂ Finset.range p := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, fun heq => hmiss (heq ▸ Finset.mem_range.mpr hr)⟩
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt a hp.pos)
  simpa only [Finset.card_range] using Finset.card_lt_card hs

example : ∀ p, p.Prime → (({0, 2, 6} : Finset ℕ).image (fun x => x % p)).card < p := by
  apply of_small_prime_test
  intro p hp hsize
  have hcard : ({0, 2, 6} : Finset ℕ).card = 3 := by decide
  have htwo := hp.two_le
  rw [hcard] at hsize
  have he : p = 2 ∨ p = 3 := by omega
  rcases he with rfl | rfl <;> decide

end CrowdSharpAdmissible
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/ad/b37-admissible-6tuple-minimal-diameter-upper/ (exclude .lake/) -/



namespace SharpBounds

/-- Minimal Diameter h₅ − h₀ ≤ C of an Admissible Prime 6-Tuple (`exists H subseteq N, |H| = 6, 0 in H, admissible, max(H) <= C  (sharp diameter = 16 via {0, 4, 6, 10, 12, 16})`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ H : Finset ℕ, 0 ∈ H ∧ H.card = 6 ∧ (∀ p : ℕ, Nat.Prime p → (H.image (fun h => h % p)).card < p) ∧ (∀ h ∈ H, (h : ℝ) ≤ C)

theorem target_bound : target_pred (16) := by
  unfold target_pred
  let S : Finset ℕ := {0, 4, 6, 10, 12, 16}
  have hcard : S.card = 6 := by decide
  have hadm := CrowdSharpAdmissible.of_small_prime_test S (by
    intro p hp hsize
    rw [hcard] at hsize
    have hlo := hp.two_le
    interval_cases p <;> first | decide | norm_num at hp)
  have hmax : ∀ x ∈ S, (x : ℝ) ≤ 16 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact ⟨S, by decide, hcard, hadm, hmax⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

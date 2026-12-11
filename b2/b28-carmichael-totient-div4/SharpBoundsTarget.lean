import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b28-carmichael-totient-div4/ (exclude .lake/) -/


namespace SharpBounds

/-- Elementary Carmichael totient theorem: upper bound `C ≥ 0` on the count of positive integers `n`
    having unique totient multiplicity `φ⁻¹(φ(n)) = {n}` with `4 ∤ n` beyond `n ∈ {1, 2}` (`C = 0` for `n ≥ 3`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ S : Finset ℕ,
    (∀ n ∈ S, 3 ≤ n ∧ (∀ m : ℕ, Nat.totient m = Nat.totient n → m = n) ∧ ¬ (4 ∣ n)) →
    (S.card : ℝ) ≤ C

theorem target_bound : target_pred (0) := by
  refine ⟨le_rfl,?_⟩
  intro S h
  have hEmpty : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hn₃, hU, h4⟩ := h n hn
    by_cases he : Even n
    · obtain ⟨k,hk⟩ := he.two_dvd
      have hok : Odd k := Nat.odd_iff.mpr (by
        by_contra hh
        have he' : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨j,hj⟩ := he'
        exact h4 ⟨j,by rw [hk,hj,←Nat.mul_assoc]; rfl⟩)
      have heq : k.totient = n.totient := by rw [hk,Nat.totient_two_mul_of_odd hok]
      have hkn := hU k heq
      omega
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      have hEq := hU (2*n) (Nat.totient_two_mul_of_odd ho)
      omega
  simp only [hEmpty,Finset.card_empty,Nat.cast_zero,le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

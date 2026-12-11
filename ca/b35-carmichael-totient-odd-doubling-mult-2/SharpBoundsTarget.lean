import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b35-carmichael-totient-odd-doubling-mult-2/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Elementary Involution Multiplicity Floor: Every Odd Preimage n ≥ 1 Gives ≥ C Solutions to φ(x) = φ(n) (`For every odd n >= 1, #{x in {n, 2*n} : phi(x) = phi(n)} >= C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 2 = 1 → C ≤ (({n, 2 * n} : Finset ℕ).filter (fun x => Nat.totient x = Nat.totient n)).card

theorem target_bound : target_pred (2) := by
  intro n hn hodd
  have ht := Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr hodd)
  have hne : n ≠ 2*n := by omega
  have he : ({n,2*n} : Finset ℕ).filter (fun x => x.totient = n.totient) = {n,2*n} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.left
    · intro hx
      refine ⟨hx,?_⟩
      rcases hx with rfl | rfl
      · rfl
      · exact ht
  rw [he,Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hne),
    Finset.card_singleton]
  exact le_rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

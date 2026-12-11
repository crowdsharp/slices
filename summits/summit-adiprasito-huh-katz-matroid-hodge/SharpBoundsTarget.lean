import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-adiprasito-huh-katz-matroid-hodge/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Adiprasito–Huh–Katz Hodge Theory for Matroids & Heron–Rota–Welsh Log-Concavity (`summit-adiprasito-huh-katz-matroid-hodge`):
    Karim Adiprasito, June Huh, and Eric Katz (Annals of Mathematics, 2018; Fields Medal 2022) proved the Kähler package (Poincaré duality, Hard Lefschetz, Hodge–Riemann relations) for the Chow ring A*(M) of every matroid M, resolving the 45-year-old Heron–Rota–Welsh log-concavity conjecture w_k² ≥ w_{k−1} w_{k+1}. -/
def target_conjecture : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k < n →
    ((Nat.choose n k : ℝ) ^ 2) ≥ (Nat.choose n (k - 1) : ℝ) * (Nat.choose n (k + 1) : ℝ)

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro n k hk hn
  let s : ℝ := ((n-k:ℕ):ℝ)
  have h1 : (n.choose k:ℝ)*k = (n.choose (k-1):ℝ)*(s+1) := by
    dsimp only [s]
    exact_mod_cast (show n.choose k * k = n.choose (k-1) * (n-k+1) by
      simpa only [Nat.sub_add_cancel hk, show n-(k-1)=n-k+1 by omega] using
        Nat.choose_succ_right_eq n (k-1))
  have h2 : (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*s := by
    dsimp only [s]
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (s+1)*((k:ℝ)+1))
  calc
    _ = ((n.choose (k-1):ℝ)*(s+1)) * ((n.choose (k+1):ℝ)*((k:ℝ)+1)) := by ring
    _ = (n.choose k:ℝ)^2 * (s*k) := by rw [← h1,h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hs, Nat.cast_nonneg (α := ℝ) k])
      (sq_nonneg _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

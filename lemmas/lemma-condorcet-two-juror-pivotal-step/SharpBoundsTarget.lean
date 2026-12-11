/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_condorcet_two_juror_pivotal_step/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Condorcet Two-Juror Pivotal Difference Identity (P_{2m+3}(p) − P_{2m+1}(p) = C(2m+1, m) p^{m+1}(1−p)^{m+1}(2p − 1)) (`lemma-condorcet-two-juror-pivotal-step`): Proves the exact closed-form increment of odd-jury majority accuracy when adding 2 jurors: because C(2m+1, m) = C(2m+1, m+1), p²(1−p) − p(1−p)² factors as p(1−p)(2p − 1), making strict monotonicity immediate for all p ∈ (1/2, 1) (and strict degradation for p ∈ (0, 1/2)!). -/
def lemma_condorcet_two_juror_pivotal_step_spec : Prop :=
  ∀ (m : ℕ) (p : ℝ),
    ((Finset.Icc (m + 2) (2 * m + 3)).sum (fun k =>
      (Nat.choose (2 * m + 3) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 3 - k))) -
    ((Finset.Icc (m + 1) (2 * m + 1)).sum (fun k =>
      (Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k))) =
    (Nat.choose (2 * m + 1) m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (2 * p - 1)

private noncomputable def mass (p : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k:ℝ) * p^k * (1-p)^(n-k)

private noncomputable def tail (p : ℝ) (n l : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc l n, mass p n k

private theorem tail_left (p : ℝ) (n l : ℕ) (hl : l ≤ n) :
    tail p n l = mass p n l + tail p n (l+1) := by
  have he : Finset.Icc l n = insert l (Finset.Icc (l+1) n) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  unfold tail
  rw [he,Finset.sum_insert]
  simp

private theorem tail_right (p : ℝ) (n l : ℕ) (hl : l ≤ n+1) :
    (∑ k ∈ Finset.Icc l (n+1), mass p n k) = tail p n l := by
  have he : Finset.Icc l (n+1) = insert (n+1) (Finset.Icc l n) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [he,Finset.sum_insert]
  · simp [mass,tail]
  · simp

private theorem sum_shift (f : ℕ → ℝ) (l n : ℕ) :
    (∑ k ∈ Finset.Icc (l+1) (n+1), f k) =
      ∑ k ∈ Finset.Icc l n, f (k+1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range]
  rw [show n+1+1-(l+1)=n+1-l by omega]
  refine Finset.sum_congr rfl ?_
  intro k _
  congr 1
  omega

private theorem mass_pascal (p : ℝ) (n k : ℕ) (hk : k≤n) :
    mass p (n+1) (k+1) = p*mass p n k + (1-p)*mass p n (k+1) := by
  unfold mass
  rw [Nat.choose_succ_succ',Nat.cast_add,show n+1-(k+1)=n-k by omega]
  rcases lt_or_eq_of_le hk with hk'|rfl
  · rw [show n-k=(n-(k+1))+1 by omega]
    simp only [pow_succ]
    ring
  · simp only [Nat.sub_self,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),
      Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one,pow_succ]
    ring

private theorem tail_pascal (p : ℝ) (n l : ℕ) (hl : l≤n) :
    tail p (n+1) (l+1) = p*tail p n l + (1-p)*tail p n (l+1) := by
  calc
    _ = ∑ k ∈ Finset.Icc l n, mass p (n+1) (k+1) := sum_shift _ _ _
    _ = ∑ k ∈ Finset.Icc l n, (p*mass p n k + (1-p)*mass p n (k+1)) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      exact mass_pascal p n k (Finset.mem_Icc.mp hk).2
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        ← sum_shift,tail_right p n (l+1) (by omega)]
      rfl

theorem target_lemma : lemma_condorcet_two_juror_pivotal_step_spec := by
  intro m p
  change tail p (2*m+3) (m+2) - tail p (2*m+1) (m+1) = _
  have h₁ := tail_pascal p (2*m+2) (m+1) (by omega)
  have h₂ := tail_pascal p (2*m+1) m (by omega)
  have h₃ := tail_pascal p (2*m+1) (m+1) (by omega)
  have h₄ := tail_left p (2*m+1) m (by omega)
  have h₅ := tail_left p (2*m+1) (m+1) (by omega)
  rw [h₁,h₂,h₃,h₄]
  have h₆ : tail p (2*m+1) (m+1+1) = tail p (2*m+1) (m+1) - mass p (2*m+1) (m+1) := by
    linear_combination -h₅
  rw [h₆]
  simp only [mass,Nat.choose_symm_half,
    show 2*m+1-m=m+1 by omega,show 2*m+1-(m+1)=m by omega,pow_succ]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas

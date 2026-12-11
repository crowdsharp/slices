module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

set_option maxHeartbeats 400000 in
private theorem sternNonrepresentation5777 {p b : ℕ} (hp : p.Prime) : p + 2*b^2 ≠ 5777 := by
  intro he
  have hb : b < 54 := by
    by_contra! h
    have hbig : (54:ℕ)^2 ≤ b^2 := Nat.pow_le_pow_left h 2
    norm_num at hbig
    omega
  interval_cases b
  · have e : p = 5777 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5775 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5769 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5759 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5745 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5727 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5705 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5679 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5649 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5615 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5577 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5535 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5489 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5439 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5385 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5327 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5265 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5199 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5129 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5055 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4977 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4895 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4809 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4719 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4625 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4527 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4425 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4319 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4209 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4095 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3977 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3855 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3729 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3599 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3465 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3327 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3185 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3039 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2889 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2735 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2577 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2415 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2249 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2079 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1905 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1727 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1545 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1359 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1169 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 975 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 777 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 575 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 369 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 159 := by norm_num at he; omega
    subst p
    norm_num at hp

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b41-stern-5777-min-distance-prime-plus-2sq/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Minimum Nonzero Miss min_{p Prime, b ≥ 1} |5777 − (p + 2b²)| ≥ C at Stern's First Exception (`min_{b in [1..54], p prime <= 5800} |5777 - (p + 2*b^2)| >= C  (1 -> sharp 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ b ∈ Finset.Icc 1 55, ∀ p ∈ (Finset.Icc 2 5800).filter Nat.Prime, C ≤ |(5777 : ℝ) - ((p + 2 * b ^ 2 : ℕ) : ℝ)|

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (2) := by
  unfold target_pred
  intro b _ p hp
  have hprime := (Finset.mem_filter.mp hp).2
  have hneq := sternNonrepresentation5777 (p:=p) (b:=b) hprime
  have hgap : p+2*b^2 ≤ 5775 ∨ 5779 ≤ p+2*b^2 := by
    rcases hprime.eq_two_or_odd with rfl | hpodd
    · by_cases hb : b ≤ 53
      · have hl := Nat.pow_le_pow_left hb 2
        norm_num at hl
        omega
      · have ha : 54 ≤ b := by omega
        have hi := Nat.pow_le_pow_left ha 2
        norm_num at hi
        omega
    · omega
  rcases hgap with hlo | hhi
  · have hr : ((p+2*b^2 : ℕ) : ℝ) ≤ 5775 := by exact_mod_cast hlo
    rw [abs_of_nonneg (by linarith only [hr])]
    linarith only [hr]
  · have hr : (5779:ℝ) ≤ ((p+2*b^2 : ℕ) : ℝ) := by exact_mod_cast hhi
    rw [abs_of_nonpos (by linarith only [hr])]
    linarith only [hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

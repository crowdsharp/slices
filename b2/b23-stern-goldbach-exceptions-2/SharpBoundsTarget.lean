module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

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

set_option maxHeartbeats 400000 in
private theorem sternNonrepresentation5993 {p b : ℕ} (hp : p.Prime) : p + 2*b^2 ≠ 5993 := by
  intro he
  have hb : b < 55 := by
    by_contra! h
    have hbig : (55:ℕ)^2 ≤ b^2 := Nat.pow_le_pow_left h 2
    norm_num at hbig
    omega
  interval_cases b
  · have e : p = 5993 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5991 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5985 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5975 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5961 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5943 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5921 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5895 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5865 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5831 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5793 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5751 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5705 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5655 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5601 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5543 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5481 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5415 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5345 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5271 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5193 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5111 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 5025 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4935 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4841 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4743 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4641 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4535 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4425 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4311 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4193 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 4071 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3945 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3815 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3681 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3543 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3401 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3255 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 3105 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2951 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2793 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2631 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2465 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2295 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 2121 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1943 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1761 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1575 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1385 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 1191 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 993 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 791 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 585 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 375 := by norm_num at he; omega
    subst p
    norm_num at hp
  · have e : p = 161 := by norm_num at he; omega
    subst p
    norm_num at hp

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23SternGoldbachExceptions2Bound (K : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23SternGoldbachExceptions2Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b23-stern-goldbach-exceptions-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct odd composite integers `n` cannot be written
    as `p + 2*b²` with `p` prime and `b : ℕ` (`K = 2` for `{5777, 5993}`). -/
def B23SternGoldbachExceptions2Bound (K : ℝ) : Prop :=
  ∃ S : Finset ℕ, K ≤ (S.card : ℝ) ∧
    ∀ n ∈ S, Odd n ∧ 3 ≤ n ∧ ¬ n.Prime ∧
      ∀ p b : ℕ, p.Prime → p + 2 * b ^ 2 ≠ n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B23SternGoldbachExceptions2Bound (2) := by
  unfold B23SternGoldbachExceptions2Bound
  refine ⟨{5777,5993}, by norm_num [Finset.card_insert_of_notMem], ?_⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact ⟨⟨2888, by norm_num⟩, by norm_num, by norm_num, fun _ _ => sternNonrepresentation5777⟩
  · exact ⟨⟨2996, by norm_num⟩, by norm_num, by norm_num, fun _ _ => sternNonrepresentation5993⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

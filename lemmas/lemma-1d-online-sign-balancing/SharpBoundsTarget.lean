import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_1d_online_sign_balancing/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- 1D Online Unit-Scalar Prefix Sign-Balancing (|∑_{i≤t} ε_i x_i| ≤ 1) (`lemma-1d-online-sign-balancing`): Choosing ε_i opposite in sign to the running partial sum keeps every prefix sum of scalars x_i ∈ [−1, 1] inside [−1, 1]. -/
def lemma_1d_online_sign_balancing_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    (∀ i : Fin n, |x i| ≤ 1) →
    ∃ ε : Fin n → Bool,
      ∀ k : ℕ, k ≤ n →
        |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (if ε i then x i else -x i)| ≤ 1

private theorem greedyPrefixSigns (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∃ ε : Fin n → Bool, ∀ k : ℕ, k ≤ n →
      |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (if ε i then x i else -x i)| ≤ 1 := by
  classical
  let y (i : ℕ) : ℝ := if hi : i < n then x ⟨i, hi⟩ else 0
  have hy (i : ℕ) : |y i| ≤ 1 := by
    by_cases hi : i < n
    · simpa only [y, dite_eq_left hi] using hx ⟨i, hi⟩
    · simp only [y, dite_eq_right hi, abs_zero, zero_le_one]
  let choose (a b : ℝ) : Bool :=
    if 0 ≤ a then (if 0 ≤ b then false else true) else (if 0 ≤ b then true else false)
  let acc (i : ℕ) : ℝ :=
    Nat.rec 0 (fun k t => t + (if choose t (y k) then y k else -y k)) i
  have hacc (i : ℕ) : |acc i| ≤ 1 := by
    induction i with
    | zero => simp only [acc, Nat.rec_zero, abs_zero, zero_le_one]
    | succ k hk =>
      change |acc k + (if choose (acc k) (y k) then y k else -y k)| ≤ 1
      have hka := abs_le.mp hk
      have hky := abs_le.mp (hy k)
      apply abs_le.mpr
      rcases le_or_gt 0 (acc k) with ha | ha
      · rcases le_or_gt 0 (y k) with hb | hb
        · simp only [choose, ite_eq_left ha, ite_eq_left hb, Bool.false_eq_true, ite_false]
          constructor <;> linarith only [hka.1, hka.2, hky.1, hky.2, ha, hb]
        · simp only [choose, ite_eq_left ha, ite_eq_right (not_le.mpr hb), ite_true]
          constructor <;> linarith only [hka.1, hka.2, hky.1, hky.2, ha, hb]
      · rcases le_or_gt 0 (y k) with hb | hb
        · simp only [choose, ite_eq_right (not_le.mpr ha), ite_eq_left hb, ite_true]
          constructor <;> linarith only [hka.1, hka.2, hky.1, hky.2, ha, hb]
        · simp only [choose, ite_eq_right (not_le.mpr ha), ite_eq_right (not_le.mpr hb), Bool.false_eq_true, ite_false]
          constructor <;> linarith only [hka.1, hka.2, hky.1, hky.2, ha, hb]
  let ε (i : Fin n) := choose (acc i.val) (y i.val)
  have hs (k : ℕ) : acc k = ∑ i ∈ Finset.range k, (if choose (acc i) (y i) then y i else -y i) := by
    induction k with
    | zero => simp only [acc, Nat.rec_zero, Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      change acc k + _ = _
      rw [← ih]
  refine ⟨ε, fun k hk => ?_⟩
  have hconvert :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (if ε i then x i else -x i)) =
        ∑ i ∈ Finset.range k, (if choose (acc i) (y i) then y i else -y i) := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro i hi
      have hik := Finset.mem_range.mp hi
      exact ⟨⟨i, hik.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩
    · intro i _
      have hiy : y i.val = x i := by simp only [y, dite_eq_left i.isLt, Fin.eta]
      simp only [ε, hiy]
  rw [hconvert, ← hs]
  exact hacc k

theorem target_lemma : lemma_1d_online_sign_balancing_spec := by
  exact greedyPrefixSigns

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

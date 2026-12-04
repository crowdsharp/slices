/- SharpBounds Locked Spec: dioph-markov-uniqueness-log10
   Markov Uniqueness Conjecture Verified Limit log10(m)
   Formula: Every Markov number m <= 10^T appears as the max of a unique Markov triple
   Domain:  Markov tree search frontier (OEIS A002559) -/
import Mathlib

namespace SharpBounds

/-- Canonical target predicate for `dioph-markov-uniqueness-log10` (audit & refine Mathlib signature before unlocking). -/
def DiophMarkovUniquenessLog10Bound (C actual : ℝ) : Prop :=
  C ≤ actual

end SharpBounds

namespace SharpBounds

def MarkovTriple (a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c

instance (a b c : ℕ) : Decidable (MarkovTriple a b c) := by
  unfold MarkovTriple
  infer_instance

def markovVerifiedLimit : ℕ := 100

private theorem small_first_coordinate {a b c : ℕ} (h : MarkovTriple a b c)
    (hmax : c ≤ markovVerifiedLimit) : a < 7 := by
  obtain ⟨ha, hab, hbc, heq⟩ := h
  have hc : 0 < c := by omega
  have hab₂ : a ^ 2 ≤ b ^ 2 := by gcongr
  have hbc₂ : b ^ 2 ≤ b * c := by simpa only [pow_two] using Nat.mul_le_mul_left b hbc
  have h₁ : (3 * (a * b)) * c ≤ (c + 2 * b) * c := by nlinarith only [heq, hab₂, hbc₂]
  have h₂ := Nat.le_of_mul_le_mul_right h₁ hc
  change c ≤ 100 at hmax
  by_contra! h₃
  have hb : 7 ≤ b := by omega
  have h₄ := Nat.mul_le_mul_right b h₃
  omega

private def markovCandidates (c : ℕ) : List (ℕ × ℕ) :=
  (List.range 7).flatMap fun a =>
    (List.range (c + 1)).filterMap fun b => if MarkovTriple a b c then some (a, b) else none

private theorem mem_markovCandidates {a b c : ℕ} (h : MarkovTriple a b c)
    (hmax : c ≤ markovVerifiedLimit) : (a, b) ∈ markovCandidates c := by
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (small_first_coordinate h hmax),
    List.mem_filterMap.mpr ⟨b, List.mem_range.mpr (Nat.lt_succ_of_le h.2.2.1), if_pos h⟩⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem markov_check :
    (List.range (markovVerifiedLimit + 1)).all (fun c => decide ((markovCandidates c).length ≤ 1)) = true := by
  decide +kernel

private theorem eq_of_mem_short {α : Type*} {a b : α} {l : List α}
    (ha : a ∈ l) (hb : b ∈ l) (hl : l.length ≤ 1) : a = b := by
  cases l with
  | nil => simp at ha
  | cons q tail =>
    have ht : tail.length = 0 := by simpa using hl
    have hn : tail = [] := List.length_eq_zero_iff.mp ht
    subst tail
    simp only [List.mem_singleton] at ha hb
    exact ha.trans hb.symm

theorem markov_unique_through_100 {a b a' b' c : ℕ} (hmax : c ≤ markovVerifiedLimit)
    (h : MarkovTriple a b c) (h' : MarkovTriple a' b' c) : (a, b) = (a', b') := by
  have hb := List.all_eq_true.mp markov_check c (List.mem_range.mpr (Nat.lt_succ_of_le hmax))
  exact eq_of_mem_short (mem_markovCandidates h hmax) (mem_markovCandidates h' hmax) (of_decide_eq_true hb)

structure MarkovUniquenessRange where
  limit : ℕ
  unique : ∀ {a b a' b' c : ℕ}, c ≤ limit → MarkovTriple a b c → MarkovTriple a' b' c → (a, b) = (a', b')

def checkedMarkovRange : MarkovUniquenessRange := ⟨markovVerifiedLimit, @markov_unique_through_100⟩

/-- The base-10 logarithm of the certified uniqueness range. -/
noncomputable def markovVerifiedLog10 : ℝ := Real.logb 10 (checkedMarkovRange.limit : ℝ)

theorem target_bound : DiophMarkovUniquenessLog10Bound 2 markovVerifiedLog10 := by
  change (2 : ℝ) ≤ Real.logb 10 100
  rw [show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)] <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound


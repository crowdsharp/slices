import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace SharpBounds

/-- Verified Markov uniqueness prefix: every `c ≤ C` has at most one ordered pair `1 ≤ a ≤ b ≤ c` solving `a² + b² + c² = 3abc`. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (c a₁ b₁ a₂ b₂ : ℕ), 1 ≤ c → (c : ℝ) ≤ C →
    1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ c → a₁ ^ 2 + b₁ ^ 2 + c ^ 2 = 3 * a₁ * b₁ * c →
    1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ c → a₂ ^ 2 + b₂ ^ 2 + c ^ 2 = 3 * a₂ * b₂ * c →
    a₁ = a₂ ∧ b₁ = b₂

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
set_option maxHeartbeats 800000 in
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

theorem target_bound : target_pred (100) := by
  refine ⟨by norm_num, ?_⟩
  intro c a₁ b₁ a₂ b₂ _ hc ha₁ hab₁ hbc₁ he₁ ha₂ hab₂ hbc₂ he₂
  have hu : c ≤ 100 := by exact_mod_cast hc
  exact Prod.mk.inj (markov_unique_through_100 hu ⟨ha₁,hab₁,hbc₁,he₁⟩ ⟨ha₂,hab₂,hbc₂,he₂⟩)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

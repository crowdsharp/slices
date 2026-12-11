import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_zaremba_two_step_denominators/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Zaremba Alphabet-{1..5} Closed Family: All Denominators q ∈ [2, 6] and q = b·k + 1 (b, k ≤ 5) (`lemma-zaremba-two-step-denominators`): Explicit infinite family satisfying Zaremba's B = 5 Conjecture: taking a = k for q = b*k + 1 (1 <= b <= 5, 1 <= k <= 5) gives q = b*a + 1 (quotient b in {1..5}, remainder 1) followed by a = a*1 + 0 (quotient k in {1..5}, remainder 0). -/
def lemma_zaremba_two_step_denominators_spec : Prop :=
  ∀ b k : ℕ, 1 ≤ b → b ≤ 5 → 1 ≤ k → k ≤ 5 →
    let q := b * k + 1
    ∃ (a L : ℕ) (r : ℕ → ℕ),
      1 ≤ a ∧ a < q ∧ r 0 = q ∧ r 1 = a ∧ r L = 1 ∧ r (L + 1) = 0 ∧
      (∀ i : ℕ, i < L → 0 < r (i + 1) ∧ 1 ≤ r i / r (i + 1) ∧ r i / r (i + 1) ≤ 5 ∧ r (i + 2) = r i % r (i + 1))

private theorem two_steps (a b : ℕ) (ha : 2 ≤ a) (ha5 : a ≤ 5) (hb : 1 ≤ b) (hb5 : b ≤ 5) :
    ∃ (x L : ℕ) (r : ℕ → ℕ),
      1 ≤ x ∧ x < b*a+1 ∧ r 0 = b*a+1 ∧ r 1 = x ∧ r L = 1 ∧ r (L+1) = 0 ∧
      (∀ i : ℕ, i < L → 0 < r (i+1) ∧ 1 ≤ r i / r (i+1) ∧ r i / r (i+1) ≤ 5 ∧ r (i+2) = r i % r (i+1)) := by
  have hba : a ≤ b*a := by simpa only [one_mul] using Nat.mul_le_mul_right a hb
  refine ⟨a,2,fun i => if i=0 then b*a+1 else if i=1 then a else if i=2 then 1 else 0,
    by omega,by omega,rfl, rfl, rfl, rfl,?_⟩
  intro i hi
  have hd : (b*a+1)/a = b := by
    rw [mul_comm b a,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]
  have hm : (b*a+1)%a = 1 := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  interval_cases i
  · change 0 < a ∧ 1 ≤ (b*a+1)/a ∧ (b*a+1)/a ≤ 5 ∧ 1 = (b*a+1)%a
    exact ⟨by omega,by rw [hd]; exact hb,by rw [hd]; exact hb5,hm.symm⟩
  · change 0 < (1:ℕ) ∧ 1 ≤ a/1 ∧ a/1 ≤ 5 ∧ 0 = a%1
    rw [Nat.div_one,Nat.mod_one]
    exact ⟨by decide,by omega,ha5,rfl⟩

theorem target_lemma : lemma_zaremba_two_step_denominators_spec := by
  intro b k hb hb5 hk hk5
  dsimp only
  by_cases hk1 : k = 1
  · subst k
    rw [Nat.mul_one]
    by_cases hb1 : b = 1
    · subst b
      refine ⟨1,1,fun i => if i = 0 then 2 else if i = 1 then 1 else 0, by decide, by decide,
        rfl, rfl, rfl, rfl,?_⟩
      intro i hi
      have he : i = 0 := by omega
      subst i
      decide
    · have hb2 : 2 ≤ b := by omega
      simpa only [one_mul] using two_steps b 1 hb2 hb5 (by decide) (by decide)
  · exact two_steps k b (by omega) hk5 hb hb5

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-covering-system-sierpinski/ -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Covering-system prime-obstruction bridge: if S covers ℤ and each congruence forces a prime divisor p ∈ P < k·2^n+1, then k·2^n+1 is composite for all n ≥ 1. -/
def bridge_covering_sierpinski_spec : Prop :=
  ∀ (k : ℕ) (S : Finset (ℕ × ℕ × ℕ)),
    1 ≤ k →
    (∀ n : ℕ, 1 ≤ n → ∃ t ∈ S, 1 ≤ t.2.1 ∧ n % t.2.1 = t.1 % t.2.1) →
    (∀ t ∈ S, Nat.Prime t.2.2 ∧ t.2.2 ≤ k ∧ ∀ n : ℕ, 1 ≤ n → n % t.2.1 = t.1 % t.2.1 → t.2.2 ∣ k * 2 ^ n + 1) →
    ∀ n : ℕ, 1 ≤ n → ¬ Nat.Prime (k * 2 ^ n + 1)

theorem target_lemma : bridge_covering_sierpinski_spec := by
  intro k S hk hcover hdiv n hn hp
  obtain ⟨t, ht, _, hmatch⟩ := hcover n hn
  obtain ⟨htP, htk, hd⟩ := hdiv t ht
  have htd := hd n hn hmatch
  rcases (Nat.dvd_prime hp).mp htd with h | h
  · exact htP.ne_one h
  · have htwo : 1 ≤ (2 : ℕ) ^ n := Nat.succ_le_iff.mpr (by positivity)
    have hmul : k ≤ k * 2 ^ n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k htwo
    omega

#print axioms target_lemma

end CrowdSharp.Lemmas

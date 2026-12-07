/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-divisor-sqrt-complementary-pairing/ -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr

namespace CrowdSharp.Lemmas

/-- Complementary divisor pairing around `Nat.sqrt n`: the map `d ↦ n / d` injects divisors
    strictly above `Nat.sqrt n` into divisors at or below `Nat.sqrt n`, yielding `d(n) ≤ 2√n`. -/
def divisor_sqrt_pairing_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((n.divisors.filter (fun d => Nat.sqrt n < d)).card ≤
      (n.divisors.filter (fun d => d ≤ Nat.sqrt n)).card) ∧
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ)

theorem target_lemma : divisor_sqrt_pairing_spec := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  let s := n.divisors.filter (fun d => d ≤ n.sqrt)
  let t := n.divisors.filter (fun d => n.sqrt < d)
  have hcard : t.card ≤ s.card := by
    apply Finset.card_le_card_of_injOn (fun d => n / d)
    · intro d hd
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hd
      have h := Nat.dvd_of_mem_divisors hm
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h, hn0⟩,
        (Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' h).symm).resolve_left (Nat.not_le.mpr hl)⟩
    · intro a ha b hb he
      have da := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
      have db := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1
      simpa [Nat.div_div_self da hn0, Nat.div_div_self db hn0] using congrArg (n / ·) he
  refine ⟨hcard, ?_⟩
  have hs : s.card ≤ n.sqrt := by
    calc
      s.card ≤ (Finset.Icc 1 n.sqrt).card := Finset.card_le_card (by
        intro d hd
        obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm, hl⟩)
      _ = _ := by simp
  have he : s.card + t.card = n.divisors.card := by
    simpa [s, t] using n.divisors.card_filter_add_card_filter_not (fun d => d ≤ n.sqrt)
  have hnat : n.divisors.card ≤ 2 * n.sqrt := by omega
  calc
    _ ≤ (2 : ℝ) * n.sqrt := by exact_mod_cast hnat
    _ ≤ _ := by gcongr; exact Real.nat_sqrt_le_real_sqrt

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

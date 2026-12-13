/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.CuckooN3BicyclicOverflowThreshold (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : CuckooN3BicyclicOverflowThreshold (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/cuckoo-n3-m4-bicyclic-collision-excess/ (exclude .lake/) -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/- @donor: finite-two-choice-overflow-cutoff | A universal no-placement threshold for n buckets is feasible exactly when it lies strictly above n. -/
section CrowdSharpDonor

theorem finite_cuckoo_overflow_threshold_iff (n : ℕ) (C : ℝ) :
    (∀ (m : ℕ), C ≤ (m : ℝ) → ∀ (h1 h2 : Fin m → Fin n),
      ¬ ∃ (slot : Fin m → Fin n), Function.Injective slot ∧
        ∀ i : Fin m, slot i = h1 i ∨ slot i = h2 i) ↔ (n : ℝ) < C := by
  constructor
  · intro h
    by_contra! hnc
    apply h n hnc id id
    refine ⟨id, fun _ _ e => e, fun i => Or.inl rfl⟩
  · intro hc m hm h₁ h₂
    rintro ⟨slot, hinj, _⟩
    have hle := Fintype.card_le_of_injective slot hinj
    simp only [Fintype.card_fin] at hle
    have hreal : (m : ℝ) ≤ n := by exact_mod_cast hle
    exact (not_lt_of_ge hreal) (hc.trans_le hm)

example : ∀ (m : ℕ), (4 : ℝ) ≤ m → ∀ (h1 h2 : Fin m → Fin 3),
    ¬ ∃ slot : Fin m → Fin 3, Function.Injective slot ∧
        ∀ i : Fin m, slot i = h1 i ∨ slot i = h2 i :=
  (finite_cuckoo_overflow_threshold_iff 3 4).2 (by norm_num)

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Minimal Unplaceable Cuckoo Core Key Threshold on 3 Buckets (m ≥ C Forces Cuckoo Failure on n = 3) (`cuckoo-n3-m4-bicyclic-collision-excess`):
    Smallest integer threshold C ≥ 4 such that for every m ≥ C and every h₁, h₂ : Fin m → Fin 3, no injective Cuckoo placement exists. -/
def CuckooN3BicyclicOverflowThreshold (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (m : ℕ), C ≤ (m : ℝ) →
    ∀ (h1 h2 : Fin m → Fin 3),
      ¬ ∃ slot : Fin m → Fin 3,
        Function.Injective slot ∧ ∀ e : Fin m, slot e = h1 e ∨ slot e = h2 e

theorem target_bound : CuckooN3BicyclicOverflowThreshold 3.000000000001 := by
  exact ⟨by norm_num,(finite_cuckoo_overflow_threshold_iff 3 _).2 (by norm_num)⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

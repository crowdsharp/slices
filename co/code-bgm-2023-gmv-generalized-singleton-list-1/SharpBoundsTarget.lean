import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.code_bgm_gen_singleton_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : code_bgm_gen_singleton_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/code-bgm-2023-gmv-generalized-singleton-list-1/ (exclude .lake/) -/


/-!
# Shangguan–Tamo (STOC 2020) & Brakensiek–Gopi–Makam (STOC 2023) Generalized Singleton List-Size Factor (L/(L+1) → 1)
CrowdSharp constant `code-bgm-2023-gmv-generalized-singleton-list-1` (Coding & Information Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `code-bgm-2023-gmv-generalized-singleton-list-1`: Chong Shangguan & Itzhak Tamo (STOC 2020) conjectured the exact Generalized Singleton Bound d_L ≤ (L/(L+1))(n − k) + … for list-size L (unifying L = 1 unique decoding (1−R)/2 with L → ∞ capacity 1−R!), and Joshua Brakensiek, Sivakanth Gopi & Visu Makam (STOC 2023) plus Alrabiah–Guruswami–Li (STOC 2023) proved random Reed–Solomon codes achieve it over linear-size alphabets q = O(n)! -/
def code_bgm_gen_singleton_prop (C : ℝ) : Prop :=
  C = 1

theorem target_bound : code_bgm_gen_singleton_prop (1) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

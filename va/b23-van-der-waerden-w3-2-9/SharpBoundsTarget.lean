/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23VanDerWaerdenW329Bound (N : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23VanDerWaerdenW329Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under va/b23-van-der-waerden-w3-2-9/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: every 2-coloring of `{1,…,N}` contains a monochromatic 3-term
    arithmetic progression (`N = 9` is exact optimal `W(2, 3)`). -/
def B23VanDerWaerdenW329Bound (N : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ N ∧
    ∀ c : ℕ → Bool, ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + 2 * d ≤ n ∧
      c a = c (a + d) ∧ c (a + d) = c (a + 2 * d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem target_bound : B23VanDerWaerdenW329Bound 9 := by
  refine ⟨9, by norm_num, ?_⟩
  intro c
  have finite : ∀ f : Fin 10 → Bool, ∃ a d : Fin 10, 1 ≤ a.val ∧ 1 ≤ d.val ∧
      ∃ e : Fin 10, (e : ℕ) = (a : ℕ) + (d : ℕ) ∧
      ∃ b : Fin 10, (b : ℕ) = (a : ℕ) + 2 * (d : ℕ) ∧ f a = f e ∧ f e = f b := by
    decide +kernel
  obtain ⟨a, d, ha, hd, e, he, b, hb, h1, h2⟩ := finite (fun i => c i.val)
  have htop : a.val + 2 * d.val ≤ 9 := by have hh := b.isLt; omega
  exact ⟨a.val, d.val, ha, hd, htop, by simpa only [he] using h1, by simpa only [he,hb] using h2⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

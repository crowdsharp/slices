import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

set_option maxRecDepth 4096

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b40-congruent-curve-e5-integral-pts-box50/ (exclude .lake/) -/


namespace SharpBounds

/-- Integral Points on the Congruent Curve E₅ : y² = x³ − 25x in |x| ≤ 50, |y| ≤ 400 (Count ≥ C) (`|{(x, y) in [-50, 50] x [-400, 400] : y^2 = x^3 - 25*x}| >= C  (3 torsion -> sharp 7)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((((Finset.Icc (-50 : ℤ) 50) ×ˢ (Finset.Icc (-400 : ℤ) 400)).filter (fun pt => pt.2 ^ 2 = pt.1 ^ 3 - 25 * pt.1)).card : ℕ) : ℝ)

theorem target_bound : target_pred (7) := by
  let W : Finset (ℤ × ℤ) := {(-5, 0), (-4, -6), (-4, 6), (0,0), (5,0), (45,-300), (45,300)}
  have hcard : W.card = 7 := rfl
  have hle {s : Finset (ℤ × ℤ)} (h : W ⊆ s) : (7 : ℝ) ≤ (s.card : ℝ) := by
    have hn := Finset.card_le_card h
    rw [hcard] at hn
    exact_mod_cast hn
  unfold target_pred
  apply hle
  intro v hv
  simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  all_goals rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_Icc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

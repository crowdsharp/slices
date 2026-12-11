/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b38-legendre-three-squares-excluded-count-200/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Count of Legendre Three-Square Obstructions n = 4ᵃ(8b + 7) ≤ 200 Not Equal to x² + y² + z²: ≥ C (`|{1 <= n <= 200 : not exists x,y,z in N, x^2 + y^2 + z^2 = n}| >= C  (exact count = 32)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => ¬ ∃ x ∈ Finset.Icc 0 15, ∃ y ∈ Finset.Icc 0 15, ∃ z ∈ Finset.Icc 0 15, x ^ 2 + y ^ 2 + z ^ 2 = n)).card : ℕ) : ℝ)

private def excluded : Finset ℕ := [7,15,23,28,31,39,47,55,60,63,71,79,87,92,95,103,111,112,119,124,127,135,143,151,156,159,167,175,183,188,191,199].toFinset

private theorem no_three : ∀ a b c : Fin 16,
    a.val^2 + b.val^2 + c.val^2 ∉ excluded := by
  decide +kernel

private theorem count_excluded (p : ℕ → Prop) [DecidablePred p]
    (h : ∀ n ∈ excluded, p n) : 32 ≤ ((Finset.Icc 1 200).filter p).card := by
  have hrange : excluded ⊆ Finset.Icc 1 200 := by decide +kernel
  have hcard : excluded.card = 32 := by decide +kernel
  rw [← hcard]
  apply Finset.card_le_card
  exact fun n hn => Finset.mem_filter.mpr ⟨hrange hn,h n hn⟩

theorem target_bound : target_pred 32 := by
  unfold target_pred
  change ((32:ℕ):ℝ) ≤ _
  apply Nat.cast_le.mpr
  apply count_excluded
  intro n hn
  rintro ⟨a,ha,b,hb,c,hc,rfl⟩
  exact no_three ⟨a, by have := (Finset.mem_Icc.1 ha).2; omega⟩
    ⟨b, by have := (Finset.mem_Icc.1 hb).2; omega⟩
    ⟨c, by have := (Finset.mem_Icc.1 hc).2; omega⟩ hn

#print axioms target_bound

end SharpBounds

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/b64-sperner-1d-parity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

open Classical

namespace SharpBounds

/-- 1D Sperner's lemma: any `c : ℕ → Bool` with `c 0 = false` and `c n = true` has `≥ C` color transitions (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (c : ℕ → Bool), 1 ≤ n → c 0 = false → c n = true →
    C ≤ (((Finset.range n).filter (fun i => c i ≠ c (i + 1))).card : ℝ)

private theorem find_transition (c : ℕ → Bool) (n : ℕ) (h : c 0 ≠ c n) :
    ∃ i < n, c i ≠ c (i + 1) := by
  induction n with
  | zero => exact (h rfl).elim
  | succ n ih =>
    by_cases he : c n = c (n + 1)
    · obtain ⟨i, hi, hc⟩ := ih (fun hfirst => h (hfirst.trans he))
      exact ⟨i, by omega, hc⟩
    · exact ⟨n, Nat.lt_succ_self n, he⟩

theorem target_bound : target_pred 1 := by
  intro n c _ h₀ hₙ
  have hd : c 0 ≠ c n := by rw [h₀, hₙ]; decide
  obtain ⟨i, hi, hc⟩ := find_transition c n hd
  have hne : ((Finset.range n).filter (fun i => c i ≠ c (i + 1))).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hc⟩⟩
  exact_mod_cast (show 1 ≤ ((Finset.range n).filter (fun i => c i ≠ c (i + 1))).card
    from Finset.card_pos.mpr hne)

#print axioms target_bound

end SharpBounds

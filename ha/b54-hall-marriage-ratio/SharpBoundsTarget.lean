import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b54-hall-marriage-ratio/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hall's Marriage Theorem:
    if `|N(S)| ≥ C · |S|` for every subset `S ⊆ Fin n`, then a perfect matching exists (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ S : Finset (Fin n),
      C * (S.card : ℝ) ≤ ((Finset.univ.filter (fun y : Fin n => ∃ x ∈ S, adj x y = true)).card : ℝ)) →
    ∃ f : Fin n → Fin n, Function.Bijective f ∧ ∀ x : Fin n, adj x (f x) = true

theorem target_bound : target_pred (1) := by
  classical
  refine ⟨by norm_num, ?_⟩
  intro n adj h
  have hh (S : Finset (Fin n)) :
      S.card ≤ (Finset.univ.filter (fun y : Fin n => ∃ x ∈ S, adj x y = true)).card := by
    have hr := h S
    rw [one_mul] at hr
    exact_mod_cast hr
  obtain ⟨f,hf,hA⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun x y : Fin n => adj x y = true)).mp (by
      intro S
      convert hh S using 2
      ext y
      simp only [Finset.mem_filter])
  exact ⟨f, ⟨hf, Finite.surjective_of_injective hf⟩, hA⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.NatAbs

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_graceful_caterpillar_star_path/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Ringel–Kotzig Graceful Tree Base Families: All Stars K_{1,m} and Alternating Path Labelings P_{m+1} (`lemma-graceful-caterpillar-star-path`): Proves both foundational extremities of the Ringel–Kotzig–Rosa Graceful Tree Conjecture in Lean 4: stars K_{1,m} (center 0, leaves 1..m) and paths P_{m+1} (Rosa's alternating labeling i ↦ i/2 vs m − i/2) produce bijective edge differences {1, ..., m}. -/
def lemma_graceful_caterpillar_star_path_spec : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∃ f : Fin (m + 1) → Fin (m + 1),
      Function.Bijective f ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ m →
        ∃ i : Fin m, Int.natAbs ((f ⟨0, by omega⟩ : ℤ) - (f ⟨i.val + 1, by omega⟩ : ℤ)) = d) ∧
    (∃ g : Fin (m + 1) → Fin (m + 1),
      Function.Bijective g ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ m →
        ∃ i : Fin m, Int.natAbs ((g ⟨i.val, by omega⟩ : ℤ) - (g ⟨i.val + 1, by omega⟩ : ℤ)) = d)

theorem target_lemma : lemma_graceful_caterpillar_star_path_spec := by
  intro m hm
  constructor
  · refine ⟨id, Function.bijective_id, ?_⟩
    intro d hd hdm
    refine ⟨⟨d - 1, by omega⟩, ?_⟩
    change Int.natAbs (0 - (↑(d - 1 + 1) : ℤ)) = d
    rw [zero_sub, Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_add_cancel hd]
  · let g (i : Fin (m + 1)) : Fin (m + 1) :=
      ⟨if i.val % 2 = 0 then i.val / 2 else m - i.val / 2, by
        have hi := i.isLt
        split <;> omega⟩
    have hinj : Function.Injective g := by
      intro i j he
      have hi := i.isLt
      have hj := j.isLt
      have hv := congrArg Fin.val he
      change (if i.val % 2 = 0 then i.val / 2 else m - i.val / 2) =
        (if j.val % 2 = 0 then j.val / 2 else m - j.val / 2) at hv
      apply Fin.ext
      split at hv <;> split at hv <;> omega
    refine ⟨g, ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_⟩
    intro d hd hdm
    let k := m - d
    have hk : k < m := by omega
    refine ⟨⟨k, hk⟩, ?_⟩
    change Int.natAbs ((↑(if k % 2 = 0 then k / 2 else m - k / 2) : ℤ) -
      (↑(if (k + 1) % 2 = 0 then (k + 1) / 2 else m - (k + 1) / 2) : ℤ)) = d
    by_cases h : k % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (show (k + 1) % 2 ≠ 0 by omega),
        Int.natAbs_natCast_sub_natCast_of_le (by omega)]
      omega
    · rw [ite_eq_right h, ite_eq_left (show (k + 1) % 2 = 0 by omega),
        Int.natAbs_natCast_sub_natCast_of_ge (by omega)]
      omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

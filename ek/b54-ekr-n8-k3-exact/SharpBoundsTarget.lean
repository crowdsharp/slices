module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ek/b54-ekr-n8-k3-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Erdős–Ko–Rado on `3`-subsets of `Fin 8`:
    every pairwise intersecting family of `3`-subsets of `Fin 8` has size `≤ C` (exact `C(7, 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ F : Finset (Finset (Fin 8)),
    (∀ A ∈ F, A.card = 3) →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    (F.card : ℝ) ≤ C

theorem target_bound : target_pred (21) := by
  unfold target_pred
  intro F hsize hmeet
  have hi : (F : Set (Finset (Fin 8))).Intersecting := by
    intro s hs t ht hdis
    obtain ⟨x,hx⟩ := hmeet s hs t ht
    obtain ⟨hxs,hxt⟩ := Finset.mem_inter.mp hx
    exact Finset.disjoint_left.mp hdis hxs hxt
  have h := Finset.erdos_ko_rado (r := 3) hi (fun _ hs => hsize _ hs) (by norm_num)
  norm_num [Nat.choose] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

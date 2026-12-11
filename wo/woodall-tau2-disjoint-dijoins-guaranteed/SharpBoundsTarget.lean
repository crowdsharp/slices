/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.WoodallTau2DisjointDijoinsGuaranteedBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : WoodallTau2DisjointDijoinsGuaranteedBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wo/woodall-tau2-disjoint-dijoins-guaranteed/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Guaranteed Disjoint Dijoins When Minimum Dicut ≥ 2 (ν_dijoin ≥ C) (`woodall-tau2-disjoint-dijoins-guaranteed`):
    Maximum integer count C of disjoint dijoins guaranteed in every digraph with minimum dicut size >= 2. -/
def WoodallTau2DisjointDijoinsGuaranteedBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∃ k : ℕ, C ≤ (k : ℝ) ∧
    ∀ (n m : ℕ) (u v : Fin m → Fin n),
      (∀ U : Finset (Fin n),
        (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
        (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
        2 ≤ (Finset.univ.filter (fun e : Fin m => u e ∈ U ∧ v e ∉ U)).card) →
      ∃ color : Fin m → Option (Fin k),
        ∀ (r : Fin k) (U : Finset (Fin n)),
          (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
          (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
          ∃ e : Fin m, u e ∈ U ∧ v e ∉ U ∧ color e = some r

theorem target_bound : WoodallTau2DisjointDijoinsGuaranteedBound 1 := by
  refine ⟨le_rfl,1,by norm_num,?_⟩
  intro n m u v _
  refine ⟨fun _ => some 0, ?_⟩
  intro r U _ hu
  obtain ⟨e,he,he'⟩ := hu
  exact ⟨e,he,he',congrArg some (Subsingleton.elim _ _)⟩

theorem coefficient_ceiling (C : ℝ) (h : WoodallTau2DisjointDijoinsGuaranteedBound C) :
    C ≤ 2 := by
  obtain ⟨_,k,hk,h⟩ := h
  let u : Fin 2 → Fin 2 := fun _ => 0
  let v : Fin 2 → Fin 2 := fun _ => 1
  have hcuts (U : Finset (Fin 2)) :
      (∀ e : Fin 2, ¬(u e ∉ U ∧ v e ∈ U)) →
      (∃ e : Fin 2, u e ∈ U ∧ v e ∉ U) →
      2 ≤ (Finset.univ.filter (fun e : Fin 2 => u e ∈ U ∧ v e ∉ U)).card := by
    rintro _ ⟨e,he,he'⟩
    change (0 : Fin 2) ∈ U at he
    change (1 : Fin 2) ∉ U at he'
    simp [u,v,he,he']
  obtain ⟨color,hcolor⟩ := h 2 2 u v hcuts
  have hhit (r : Fin k) : ∃ e : Fin 2, color e = some r := by
    obtain ⟨e,_,_,he⟩ := hcolor r {0} (by simp [u]) ⟨0,by simp [u,v]⟩
    exact ⟨e,he⟩
  have hinj : Function.Injective (fun r : Fin k => (hhit r).choose) := by
    intro r s hrs
    apply Option.some.inj
    calc
      some r = color (hhit r).choose := (hhit r).choose_spec.symm
      _ = color (hhit s).choose := congrArg color hrs
      _ = some s := (hhit s).choose_spec
  have hle : k ≤ 2 := by simpa using Fintype.card_le_of_injective _ hinj
  exact hk.trans (by exact_mod_cast hle)

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds

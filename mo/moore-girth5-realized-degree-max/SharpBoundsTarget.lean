import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MooreGirth5RealizedDegreeMaxBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MooreGirth5RealizedDegreeMaxBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/moore-girth5-realized-degree-max/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Maximum Realized Degree d of a Diameter-2 Moore Graph srg(d² + 1, d, 0, 1) (d ≥ C) (`moore-girth5-realized-degree-max`):
    Largest degree C for which an explicit diameter-2 Moore graph srg(d^2+1, d, 0, 1) is constructed. -/
def MooreGirth5RealizedDegreeMaxBound (C : ℝ) : Prop :=
  ∃ (d : ℕ) (adj : Fin (d ^ 2 + 1) → Fin (d ^ 2 + 1) → Bool),
    2 ≤ d ∧ d ≤ 60 ∧ C ≤ (d : ℝ) ∧
    (∀ u, adj u u = false) ∧
    (∀ u v, adj u v = adj v u) ∧
    (∀ u, (Finset.univ.filter (fun w => adj u w = true)).card = d) ∧
    (∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = 0) ∧
    (∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = 1)

private def mod5AddAdjacent (step i j : ℕ) : Bool :=
  ((i + step) % 5 == j) || ((j + step) % 5 == i)

private def hoffmanSingleton (u v : Fin 50) : Bool :=
  let a := u.val % 5
  let b := v.val % 5
  let p := (u.val / 5) % 5
  let q := (v.val / 5) % 5
  if u.val < 25 then
    if v.val < 25 then (p == q) && mod5AddAdjacent 1 a b
    else ((p*q + a) % 5 == b)
  else if v.val < 25 then ((q*p + b) % 5 == a)
  else (p == q) && mod5AddAdjacent 2 a b

private def verifiedRow (u : Fin 50) : Prop :=
    hoffmanSingleton u u = false ∧
    (Finset.univ.filter (fun w => hoffmanSingleton u w = true)).card = 7 ∧
    ∀ v : Fin 50, hoffmanSingleton u v = hoffmanSingleton v u ∧
      (u ≠ v → (Finset.univ.filter (fun w =>
        hoffmanSingleton u w = true ∧ hoffmanSingleton v w = true)).card =
        if hoffmanSingleton u v then 0 else 1)

private instance (u : Fin 50) : Decidable (verifiedRow u) := by
  unfold verifiedRow
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem verifiedRows : ∀ u : Fin 50, verifiedRow u := by decide +kernel

theorem target_bound : MooreGirth5RealizedDegreeMaxBound (7) := by
  refine ⟨7, hoffmanSingleton, by decide, by decide, le_rfl,
    fun u => (verifiedRows u).1,
    fun u v => ((verifiedRows u).2.2 v).1,
    fun u => (verifiedRows u).2.1, ?_, ?_⟩
  · intro u v hn h
    have hc := ((verifiedRows u).2.2 v).2 hn
    simp only [h, ite_true] at hc
    convert hc using 1
  · intro u v hn h
    have hc := ((verifiedRows u).2.2 v).2 hn
    simp only [h, Bool.false_eq_true, ite_false] at hc
    convert hc using 1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

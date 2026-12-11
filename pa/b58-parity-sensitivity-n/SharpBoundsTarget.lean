import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Function.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b58-parity-sensitivity-n/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Parity Boolean Sensitivity:
    at every input `x : Fin n → Bool`, flipping any coordinate flips parity, so `s(Parity_n, x) ≥ C · n` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Bool),
    let par := fun y : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => y i = true)).card % 2
    C * (n : ℝ) ≤ ((Finset.univ.filter (fun i : Fin n => par (Function.update x i (!x i)) ≠ par x)).card : ℝ)

theorem target_bound : target_pred (1) := by
  intro n x
  dsimp
  let T := Finset.univ.filter (fun j : Fin n => x j = true)
  have ht (i : Fin n) :
      (Finset.univ.filter (fun j : Fin n => Function.update x i (!x i) j = true)).card % 2 ≠ T.card % 2 := by
    by_cases hx : x i = true
    · have hm : i ∈ T := by simp [T,hx]
      have he : Finset.univ.filter (fun j : Fin n => Function.update x i (!x i) j = true) = T.erase i := by
        ext j
        by_cases hj : j=i
        · subst j
          simp [T,hx]
        · simp [T,hj]
      rw [he,Finset.card_erase_of_mem hm]
      have hpos := Finset.card_pos.mpr ⟨i,hm⟩
      omega
    · have hxf : x i = false := by
        cases hb : x i <;> simp_all
      have hn : i ∉ T := by simp [T,hxf]
      have he : Finset.univ.filter (fun j : Fin n => Function.update x i (!x i) j = true) = insert i T := by
        ext j
        by_cases hj : j=i
        · subst j
          simp [T,hxf]
        · simp [T,hj]
      rw [he,Finset.card_insert_of_notMem hn]
      omega
  have hf : Finset.univ.filter (fun i : Fin n =>
      (Finset.univ.filter (fun j : Fin n => Function.update x i (!x i) j = true)).card % 2 ≠ T.card % 2) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => ht i)
  change (1:ℝ)*n ≤ ((Finset.univ.filter (fun i : Fin n => _ ≠ T.card % 2)).card : ℝ)
  rw [hf,Finset.card_univ,Fintype.card_fin,one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

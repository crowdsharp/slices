import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

set_option maxRecDepth 8192

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under st/b57-stirling2-s5-3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Stirling Number of the Second Kind `S(5, 3) ≥ C`:
    surjections from `Fin 5` onto `Fin 3` divided by `3!`. -/
def target_pred (C : ℝ) : Prop :=
  C * (Nat.factorial 3 : ℝ) ≤
    ((Finset.univ.filter (fun f : Fin 5 → Fin 3 => Function.Surjective f)).card : ℝ)

private def ternaryWords : (n : ℕ) → List (Fin n → Fin 3)
  | 0 => [Fin.elim0]
  | n + 1 => (List.finRange 3).flatMap fun a => (ternaryWords n).map (Fin.cons a)

private theorem words_complete (n : ℕ) (f : Fin n → Fin 3) : f ∈ ternaryWords n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    exact List.mem_flatMap.mpr ⟨f 0, List.mem_finRange _, List.mem_map.mpr
      ⟨Fin.tail f, ih _, Fin.cons_self_tail f⟩⟩

private theorem words_nodup (n : ℕ) : (ternaryWords n).Nodup := by
  induction n with
  | zero => exact List.nodup_singleton _
  | succ n ih =>
    apply List.nodup_flatMap.mpr
    refine ⟨fun a _ => ih.map ?_, (List.nodup_finRange 3).imp ?_⟩
    · intro f g h
      simpa only [Fin.tail_cons] using congrArg Fin.tail h
    · intro a b h
      intro x ha hb
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨g, _, he⟩ := List.mem_map.mp hb
      exact h (by simpa only [Fin.cons_zero] using congrFun he.symm 0)

private def checkSurjective {n : ℕ} (f : Fin n → Fin 3) : Bool :=
  let vals := (List.finRange n).map f
  vals.contains 0 && vals.contains 1 && vals.contains 2

private theorem check_iff {n : ℕ} (f : Fin n → Fin 3) :
    checkSurjective f = true ↔ Function.Surjective f := by
  simp only [checkSurjective, Bool.and_eq_true, List.contains_iff_mem, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ a
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨⟨h 0,h 1⟩,h 2⟩

private theorem count_from_list (n : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin 3)).filter Function.Surjective).card =
      ((ternaryWords n).filter checkSurjective).length := by
  classical
  rw [← List.toFinset_card_of_nodup ((words_nodup n).filter _)]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, words_complete, check_iff]

theorem target_bound : target_pred (25) := by
  have hc : ((ternaryWords 5).filter checkSurjective).length = 150 := rfl
  unfold target_pred
  rw [count_from_list, hc]
  rw [show Nat.factorial 3 = 6 by rfl]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

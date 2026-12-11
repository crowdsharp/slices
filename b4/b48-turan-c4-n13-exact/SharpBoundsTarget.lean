/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/b48-turan-c4-n13-exact/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for `ex(13, C_4) ≥ C`:
    existence of a simple `C_4`-free graph on `Fin 13` with at least `C` undirected edges (`2*C` ordered pairs). -/
def target_pred (C : ℝ) : Prop :=
  ∃ adj : Fin 13 → Fin 13 → Bool,
    (∀ u : Fin 13, adj u u = false) ∧
    (∀ u v : Fin 13, adj u v = adj v u) ∧
    (¬ ∃ a b c d : Fin 13, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true) ∧
    2 * C ≤ ((Finset.univ.filter (fun p : Fin 13 × Fin 13 => adj p.1 p.2 = true)).card : ℝ)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private def countTrue (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => countTrue p k + if p k then 1 else 0

private theorem countTrue_eq_sum (p : ℕ → Bool) (k : ℕ) :
    countTrue p k = ∑ i ∈ Finset.range k, if p i then 1 else 0 := by
  induction k with
  | zero => simp [countTrue]
  | succ k ih => rw [countTrue, Finset.sum_range_succ, ih]

private theorem finite_count (p : ℕ → Bool) (k : ℕ) :
    (Finset.univ.filter (fun i : Fin k => p i.val = true)).card = countTrue p k := by
  rw [Finset.card_filter, countTrue_eq_sum]
  exact Fin.sum_univ_eq_sum_range (fun i => if p i then 1 else 0) k

private def sumRows (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumRows f k + f k

private theorem sumRows_eq_sum (f : ℕ → ℕ) (k : ℕ) :
    sumRows f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [sumRows]
  | succ k ih => simp [sumRows, Finset.sum_range_succ, ih]

private theorem pair_count (adj : ℕ → ℕ → Bool) (m n : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin n => adj p.1.val p.2.val = true)).card =
      sumRows (fun i => countTrue (adj i) n) m := by
  rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product, sumRows_eq_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => countTrue (adj i) n)]
  exact Finset.sum_congr rfl (fun i _ => by rw [← Finset.card_filter]; exact finite_count (adj i.val) n)

private def boundedAll (k : ℕ) (p : ℕ → Bool) : Bool := (List.range k).all p

private theorem boundedAll_apply {k : ℕ} {p : ℕ → Bool}
    (h : boundedAll k p = true) (i : Fin k) : p i.val = true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt)

private def validRows (m n : ℕ) (adj : ℕ → ℕ → Bool) : Bool :=
  boundedAll m fun u => boundedAll m fun v =>
    if u = v then true else decide (countTrue (fun x => adj u x && adj v x) n ≤ 1)

private theorem common_unique {adj : ℕ → ℕ → Bool} {m n : ℕ}
    (valid : validRows m n adj = true) {u v : Fin m} {x y : Fin n}
    (huv : u ≠ v) (ux : adj u.val x.val = true) (uy : adj u.val y.val = true)
    (vx : adj v.val x.val = true) (vy : adj v.val y.val = true) : x = y := by
  have hu := boundedAll_apply valid u
  have h := boundedAll_apply hu v
  have huv' : u.val ≠ v.val := fun he => huv (Fin.ext he)
  simp only [huv', ite_false, decide_eq_true_eq] at h
  let S := Finset.univ.filter (fun i : Fin n => (adj u.val i.val && adj v.val i.val) = true)
  have hS : S.card ≤ 1 := by
    change (Finset.univ.filter (fun i : Fin n => (adj u.val i.val && adj v.val i.val) = true)).card ≤ 1
    rw [finite_count (fun i => adj u.val i && adj v.val i) n]
    exact h
  apply Finset.card_le_one_iff.mp hS
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ux, vx]⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [uy, vy]⟩

private def adjacency (rows : List ℕ) (u v : ℕ) : Bool :=
  (rows[u]?.getD 0).testBit v

private def matrix := adjacency [7680, 804, 658, 4544, 2116, 1090, 4152, 1036, 2058, 4103, 2209, 1297, 585]

theorem target_bound : target_pred 24 := by
  let adj (u v : Fin 13) := matrix u.val v.val
  have hs : ∀ u v : Fin 13, adj u v = adj v u := by
    intro u v
    have h : boundedAll 13 (fun i => boundedAll 13 (fun j => decide (matrix i j = matrix j i))) = true := rfl
    exact of_decide_eq_true (boundedAll_apply (boundedAll_apply h u) v)
  refine ⟨adj, ?_, hs, ?_, ?_⟩
  · intro u
    have h : boundedAll 13 (fun i => !matrix i i) = true := rfl
    change matrix u.val u.val = false
    simpa using boundedAll_apply h u
  · rintro ⟨a,b,c,d,_,hac,_,_,hbd,_,hab,hbc,hcd,hda⟩
    have hvalid : validRows 13 13 matrix = true := rfl
    exact hbd (common_unique hvalid hac hab ((hs a d).trans hda) ((hs c b).trans hbc) hcd)
  · change 2 * (24 : ℝ) ≤ ((Finset.univ.filter (fun p : Fin 13 × Fin 13 => matrix p.1.val p.2.val = true)).card : ℝ)
    rw [pair_count, show sumRows (fun i => countTrue (matrix i) 13) 13 = 48 from rfl]
    norm_num

#print axioms target_bound

end SharpBounds

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b38-sato-tate-second-moment-x3-minus-x-plus-1-p199/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Empirical Sato–Tate Second Moment (1/44) ∑_{5≤p≤199} a_p(E)² / p ≤ C on E : y² = x³ − x + 1 (`(1 / #{5<=p<=199 prime}) * sum_{5<=p<=199 prime} a_p(y^2=x^3-x+1)^2 / p <= C  (0.951175... vs asymptotic 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 5 199).filter Nat.Prime).sum (fun p => (((((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2 + xy.1) % p = (xy.1 ^ 3 + 1) % p)).card : ℝ) - (p : ℝ)) ^ 2) / (p : ℝ)))) ≤ C * ((((Finset.Icc 5 199).filter Nat.Prime).card : ℕ) : ℝ)

private def pointCount (p : ℕ) : ℕ :=
  let squares := (List.range p).map (fun y => y^2 % p)
  ((List.range p).map (fun x =>
    let rhs := (x^3 + 1 - x) % p
    (squares.map (fun z => if z = rhs then 1 else 0)).sum)).sum

private theorem sum_range_list (p : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.range p, f x) = ((List.range p).map f).sum := rfl

private theorem pointCount_eq (p : ℕ) :
    pointCount p =
      ((Finset.range p ×ˢ Finset.range p).filter
        (fun pt => (pt.2 ^ 2 + pt.1) % p = (pt.1 ^ 3 + 1) % p)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [pointCount, List.map_map, Function.comp_def, ← sum_range_list]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hsub : (x^3+1-x) + x = x^3+1 :=
    Nat.sub_add_cancel ((Nat.le_self_pow (by decide : 3 ≠ 0) x).trans (Nat.le_succ _))
  apply if_congr
  · change (y^2 ≡ x^3+1-x [MOD p]) ↔ (y^2+x ≡ x^3+1 [MOD p])
    exact ⟨fun h => hsub ▸ h.add_right x,
      fun h => Nat.ModEq.add_right_cancel' x (hsub.symm ▸ h)⟩
  · rfl
  · rfl

private def primes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199]

private def counts : List ℕ :=
  [7, 11, 9, 18, 13, 21, 22, 36, 34, 35, 50, 51, 38, 51,
   59, 63, 53, 74, 76, 85, 75, 77, 97, 99, 111, 105, 109, 133,
   144, 146, 149, 140, 135, 138, 157, 168, 175, 191, 204, 163, 189, 176,
   188, 209]

set_option maxRecDepth 8192 in
private theorem counts₁ : (primes.take 11).map pointCount = counts.take 11 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem counts₂ : ((primes.drop 11).take 11).map pointCount =
    (counts.drop 11).take 11 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem counts₃ : ((primes.drop 22).take 11).map pointCount =
    (counts.drop 22).take 11 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem counts₄ : (primes.drop 33).map pointCount = counts.drop 33 := by decide +kernel

private theorem counts_verified : primes.map pointCount = counts := by
  have hp : primes.take 11 ++ (primes.drop 11).take 11 ++
      (primes.drop 22).take 11 ++ primes.drop 33 = primes := rfl
  have hc : counts.take 11 ++ (counts.drop 11).take 11 ++
      (counts.drop 22).take 11 ++ counts.drop 33 = counts := rfl
  rw [← hp, ← hc]
  simp only [List.map_append, counts₁, counts₂, counts₃, counts₄]

private theorem map_zip {α β γ : Type*} (f : α → β) (g : α → β → γ) (xs : List α) :
    xs.map (fun x => g x (f x)) = (xs.zip (xs.map f)).map (fun t => g t.1 t.2) := by
  induction xs <;> simp [*]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem target_bound : target_pred (138880807935038374535163622633995856374599750655634554024875265862102396233/146009730904742611058180960138798633342692624571700185979155580705024914015) := by
  have hp : (Finset.Icc 5 199).filter Nat.Prime = primes.toFinset := by decide
  have hn : primes.Nodup := by decide
  unfold target_pred
  rw [hp, List.toFinset_card_of_nodup hn, List.sum_toFinset _ hn]
  simp only [← pointCount_eq]
  rw [map_zip pointCount (fun p n : ℕ => ((n : ℝ) - p)^2 / p) primes, counts_verified]
  norm_num [primes, counts, List.zip, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

#print axioms target_bound

end SharpBounds

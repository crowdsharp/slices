import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Common
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- The Tverberg and Colorful Carathéodory helpers below are adapted from
sneed-and-feed/lean-theorems-1, commit 774fb492a47b8c7962bed282564d6bd612ba8ac4,
released under CC0 1.0 Universal. The indexed-family wrapper is new. -/

section

/- Formalization.TverbergsTheorem.Basis -/

/-!
# Auxiliary Basis and Affine Coordinates for Tverberg's Theorem

This module defines the zero-sum auxiliary basis vectors, lifted affine coordinates,
and the fundamental Tverberg partition predicate.

## Main Definitions
* `auxVec`: Standard auxiliary basis vectors in $\mathbb{R}^m$ with zero sum.
* `liftAffine`: Lifted point in affine space $\mathbb{R}^{d+1}$ ($x \mapsto (x, 1)$).
* `IsTverbergPartition`: Predicate defining a valid Tverberg partition of a point set.
* `IsTverbergPartition.extend_superset`: Extension of a Tverberg partition to a superset.

## References
* H. Tverberg (1966), *A generalization of Radon's theorem*, J. London Math. Soc. 41:123–128.
* K. S. Sarkaria (1992), *A generalized van Kampen-Flores theorem*, Proc. Amer. Math. Soc. 115:339–346.
-/

namespace TverbergsTheorem

open Finset BigOperators

variable {d r : ℕ}

/-- Standard auxiliary basis vectors in ℝ^m with zero sum. -/
def auxVec (m : ℕ) (k : Fin (m + 1)) : Fin m → ℝ :=
  if h : k.1 < m then Pi.single ⟨k.1, h⟩ 1 else fun _ ↦ -1

lemma auxVec_castSucc (m : ℕ) (j : Fin m) : auxVec m (Fin.castSucc j) = Pi.single j 1 := by
  dsimp [auxVec]; split_ifs with h <;> [congr; omega]

lemma auxVec_last (m : ℕ) : auxVec m (Fin.last m) = fun _ ↦ -1 := by
  dsimp [auxVec]; split_ifs with h <;> [omega; rfl]

lemma sum_auxVec_zero (m : ℕ) : ∑ k : Fin (m + 1), auxVec m (k : Fin (m + 1)) = (0 : Fin m → ℝ) := by
  rw [Fin.sum_univ_castSucc]
  simp_rw [auxVec_castSucc, auxVec_last]
  ext j
  simp [Finset.sum_pi_single j (fun _ ↦ (1 : ℝ))]

/-- Lifted point in affine space ℝ^{d+1}. -/
def liftAffine (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc x 1

lemma liftAffine_last (x : Fin d → ℝ) : liftAffine x (Fin.last d) = 1 := by simp [liftAffine]
lemma liftAffine_castSucc (x : Fin d → ℝ) (t : Fin d) : liftAffine x (Fin.castSucc t) = x t := by simp [liftAffine]

/-- **Tverberg's Partition Property:**
A collection of `r` pairwise disjoint subsets of `S` that partition `S`
and whose convex hulls have a non-empty intersection. -/
def IsTverbergPartition (S : Finset (Fin d → ℝ)) (P : Fin r → Finset (Fin d → ℝ)) : Prop :=
  (∀ i, P i ⊆ S) ∧
  (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
  (Finset.biUnion Finset.univ P = S) ∧
  (⋂ i : Fin r, convexHull ℝ (P i : Set (Fin d → ℝ))).Nonempty

/-- A Tverberg partition of a subset extends to the whole finite set: assign every
new point to one distinguished block. Enlarging that block preserves the common
point of the convex hulls. -/
lemma IsTverbergPartition.extend_superset (hr : 1 ≤ r)
    {T S : Finset (Fin d → ℝ)} {P : Fin r → Finset (Fin d → ℝ)}
    (hTS : T ⊆ S) (hP : IsTverbergPartition T P) :
    ∃ Q : Fin r → Finset (Fin d → ℝ), IsTverbergPartition S Q := by
  classical
  rcases hP with ⟨hP_sub, hP_disj, hP_cov, ⟨x, hx⟩⟩
  let i₀ : Fin r := ⟨0, hr⟩
  let Q : Fin r → Finset (Fin d → ℝ) := fun i ↦ if i = i₀ then P i ∪ (S \ T) else P i
  have hPQ : ∀ i, P i ⊆ Q i := fun i y hy ↦ by
    by_cases hi : i = i₀
    · subst hi; exact Finset.mem_union_left _ hy
    · simpa [Q, hi] using hy
  have hQS : ∀ i, Q i ⊆ S := by
    intro i y hy
    by_cases hi : i = i₀
    · subst hi; simp only [Q, ite_true, mem_union, mem_sdiff] at hy
      exact hy.elim (fun h ↦ hTS (hP_sub i₀ h)) And.left
    · simp only [Q, hi, ite_false] at hy; exact hTS (hP_sub i hy)
  have hQ_disj : ∀ i j, i ≠ j → Disjoint (Q i) (Q j) := by
    intro i j hij
    rw [Finset.disjoint_iff_ne]
    rintro u hu v hv rfl
    by_cases hi : i = i₀
    · subst hi
      have hj : j ≠ i₀ := hij.symm
      simp only [Q, ite_true, hj, ite_false, mem_union, mem_sdiff] at hu hv
      rcases hu with hu | ⟨_, hu⟩
      · exact Finset.disjoint_left.mp (hP_disj i₀ j hij) hu hv
      · exact hu (hP_sub j hv)
    · by_cases hj : j = i₀
      · subst hj
        simp only [Q, hi, ite_true, ite_false, mem_union, mem_sdiff] at hu hv
        rcases hv with hv | ⟨_, hv⟩
        · exact Finset.disjoint_left.mp (hP_disj i i₀ hij) hu hv
        · exact hv (hP_sub i hu)
      · simp only [Q, hi, hj, ite_false] at hu hv
        exact Finset.disjoint_left.mp (hP_disj i j hij) hu hv
  have hQ_cov : Finset.biUnion Finset.univ Q = S := by
    ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hy⟩ ↦ hQS i hy, fun hy ↦ ?_⟩
    by_cases hyT : y ∈ T
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hP_cov ▸ hyT)
      exact ⟨i, hPQ i hi⟩
    · exact ⟨i₀, by simp [Q, Finset.mem_sdiff.mpr ⟨hy, hyT⟩]⟩
  refine ⟨Q, hQS, hQ_disj, hQ_cov, ⟨x, Set.mem_iInter.mpr fun i ↦
    convexHull_mono (fun _ hy ↦ hPQ i hy) (Set.mem_iInter.mp hx i)⟩⟩

end TverbergsTheorem

end

section

/- Formalization.TverbergsTheorem.Sarkaria -/

/-!
# Sarkaria's Algebraic Reduction and Radon's Theorem

This module formalizes Sarkaria's tensor lifting reduction and provides completed proofs
of Radon's theorem ($r = 2$) and low-order Tverberg partitions ($r \le 2$).

## Main Definitions & Theorems
* `sarkariaLift`: Sarkaria tensor lifting of a point with color index into $\mathbb{R}^{(d+1) \times m}$.
* `sarkaria_vector`: Standard literature alias for `sarkariaLift`.
* `projElim`: Projection eliminating a coordinate along a non-zero vector.
* `colorful_zero_sum_two`: Colorful Carathéodory zero-sum selection for 2-element color classes.
* `sarkaria_tverberg`: Sarkaria-Bárány algebraic reduction from zero-sum tensor combinations.
* `radons_theorem`: Classical Radon lemma ($r = 2$).
* `tverbergs_theorem_one`: Trivial Tverberg partition for $r = 1$.
* `tverbergs_theorem_le_two`: Tverberg's theorem for $r \le 2$.

## References
* K. S. Sarkaria (1992), *Tverberg's theorem via number of roots of polynomial systems*,
  Israel J. Math. 79:317–320.
* J. Radon (1921), *Mengen konvexer Körper, die einen gemeinsamen Punkt enthalten*,
  Math. Ann. 83:113–115.
-/

namespace TverbergsTheorem

open Finset BigOperators

variable {d r : ℕ}

/-- Sarkaria tensor lifting of a point x with color k into Fin (d + 1) → Fin m → ℝ. -/
def sarkariaLift (m : ℕ) (x : Fin d → ℝ) (k : Fin (m + 1)) : Fin (d + 1) → Fin m → ℝ :=
  fun i j ↦ (liftAffine x i) * (auxVec m k j)

/-- Standard literature alias for `sarkariaLift`. -/
abbrev sarkaria_vector (m : ℕ) (x : Fin d → ℝ) (k : Fin (m + 1)) : Fin (d + 1) → Fin m → ℝ :=
  sarkariaLift m x k

lemma sum_sarkariaLift_zero (m : ℕ) (x : Fin d → ℝ) :
    ∑ k : Fin (m + 1), sarkariaLift m x k = (0 : Fin (d + 1) → Fin m → ℝ) := by
  ext i j
  simp only [sarkariaLift, Finset.sum_apply, Pi.zero_apply, ← Finset.mul_sum]
  rw [show (∑ k : Fin (m + 1), auxVec m k j) = (∑ k : Fin (m + 1), auxVec m k) j by simp, sum_auxVec_zero]
  simp

lemma sum_fiberwise_univ {α β M : Type*} [DecidableEq β] [Fintype α] [Fintype β] [AddCommMonoid M]
    (k : α → β) (f : α → M) :
    ∑ i : α, f i = ∑ c : β, ∑ i ∈ Finset.univ.filter (fun i ↦ k i = c), f i := by
  classical exact (Finset.sum_fiberwise Finset.univ k f).symm

lemma sarkaria_fiber_eq (m : ℕ) (N : ℕ)
    (x : Fin N → (Fin d → ℝ)) (k : Fin N → Fin (m + 1)) (w : Fin N → ℝ)
    (h_zero : (∑ i : Fin N, w i • sarkariaLift m (x i) (k i)) = 0)
    (j : Fin m) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ k i = Fin.castSucc j), w i • liftAffine (x i)) =
    (∑ i ∈ Finset.univ.filter (fun i ↦ k i = Fin.last m), w i • liftAffine (x i)) := by
  classical
  ext μ
  have hj := congr_fun (congr_fun h_zero μ) j
  simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sarkariaLift] at hj
  rw [sum_fiberwise_univ k (fun i ↦ w i * (liftAffine (x i) μ * auxVec m (k i) j))] at hj
  have h_fiber (c : Fin (m + 1)) :
      (∑ i ∈ Finset.univ.filter (fun i ↦ k i = c), w i * (liftAffine (x i) μ * auxVec m (k i) j)) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ k i = c), w i * liftAffine (x i) μ) * auxVec m c j := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, ← mul_assoc]), ← Finset.sum_mul]
  simp_rw [h_fiber] at hj
  have hk_ne : (Fin.castSucc j : Fin (m + 1)) ≠ Fin.last m := Fin.castSucc_ne_last j
  rw [Finset.sum_eq_add_of_mem (a := Fin.castSucc j) (b := Fin.last m) (Finset.mem_univ _) (Finset.mem_univ _) hk_ne] at hj
  · rw [auxVec_castSucc, auxVec_last] at hj
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hj ⊢
    linarith
  · intro x_c _ hx
    obtain ⟨t, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last x_c
    · rw [auxVec_castSucc, Pi.single_eq_of_ne (fun ht ↦ hx.1 (by rw [ht])), mul_zero]
    · exact (hx.2 rfl).elim

lemma sarkaria_fiber_all_eq (m : ℕ) (N : ℕ)
    (x : Fin N → (Fin d → ℝ)) (k : Fin N → Fin (m + 1)) (w : Fin N → ℝ)
    (h_zero : (∑ i : Fin N, w i • sarkariaLift m (x i) (k i)) = 0)
    (c : Fin (m + 1)) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ k i = c), w i • liftAffine (x i)) =
    (∑ i ∈ Finset.univ.filter (fun i ↦ k i = Fin.last m), w i • liftAffine (x i)) := by
  obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last c <;> [exact sarkaria_fiber_eq m N x k w h_zero j; rfl]


end TverbergsTheorem

end

section

/- Formalization.ColorfulCaratheodory.Basic -/

open BigOperators Finset

noncomputable section

namespace ColorfulCaratheodory

variable {d : ℕ}

/-- Standard Euclidean inner product on `Fin d → ℝ`. -/
def dotProd (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def euclideanSq (x : Fin d → ℝ) : ℝ := dotProd x x

@[simp]
lemma dotProd_comm (x y : Fin d → ℝ) : dotProd x y = dotProd y x := by
  simp only [dotProd, mul_comm]

@[simp] lemma dotProd_zero_left (x : Fin d → ℝ) : dotProd 0 x = 0 := by simp [dotProd]
@[simp] lemma dotProd_zero_right (x : Fin d → ℝ) : dotProd x 0 = 0 := by simp [dotProd]

lemma dotProd_add_left (x y z : Fin d → ℝ) : dotProd (x + y) z = dotProd x z + dotProd y z := by
  simp only [dotProd, Pi.add_apply, add_mul, sum_add_distrib]

lemma dotProd_add_right (x y z : Fin d → ℝ) : dotProd x (y + z) = dotProd x y + dotProd x z := by
  simp only [dotProd, Pi.add_apply, mul_add, sum_add_distrib]

lemma dotProd_neg_left (x y : Fin d → ℝ) : dotProd (-x) y = -dotProd x y := by
  simp only [dotProd, Pi.neg_apply, neg_mul, ← sum_neg_distrib]

lemma dotProd_neg_right (x y : Fin d → ℝ) : dotProd x (-y) = -dotProd x y := by
  simp only [dotProd, Pi.neg_apply, mul_neg, ← sum_neg_distrib]

lemma dotProd_sub_left (x y z : Fin d → ℝ) : dotProd (x - y) z = dotProd x z - dotProd y z := by
  simp only [sub_eq_add_neg, dotProd_add_left, dotProd_neg_left]

lemma dotProd_sub_right (x y z : Fin d → ℝ) : dotProd x (y - z) = dotProd x y - dotProd x z := by
  simp only [sub_eq_add_neg, dotProd_add_right, dotProd_neg_right]

lemma dotProd_smul_left (c : ℝ) (x y : Fin d → ℝ) : dotProd (c • x) y = c * dotProd x y := by
  simp only [dotProd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

lemma dotProd_smul_right (c : ℝ) (x y : Fin d → ℝ) : dotProd x (c • y) = c * dotProd x y := by
  simp only [dotProd_comm x (c • y), dotProd_smul_left, dotProd_comm x y]

lemma dotProd_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) (y : Fin d → ℝ) :
    dotProd (∑ i ∈ s, f i) y = ∑ i ∈ s, dotProd (f i) y := by
  simp only [dotProd, Finset.sum_apply, sum_mul, sum_comm (s := univ) (t := s)]

lemma dotProd_sum_right {ι : Type*} (s : Finset ι) (x : Fin d → ℝ) (f : ι → Fin d → ℝ) :
    dotProd x (∑ i ∈ s, f i) = ∑ i ∈ s, dotProd x (f i) := by
  simp only [dotProd, Finset.sum_apply, mul_sum, sum_comm (s := univ) (t := s)]

lemma dotProd_sum_smul_left {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → Fin d → ℝ) (y : Fin d → ℝ) :
    dotProd (∑ i ∈ s, w i • f i) y = ∑ i ∈ s, w i * dotProd (f i) y := by
  simp only [dotProd_sum_left, dotProd_smul_left]

lemma dotProd_sum_smul_right {ι : Type*} (s : Finset ι) (x : Fin d → ℝ) (w : ι → ℝ) (f : ι → Fin d → ℝ) :
    dotProd x (∑ i ∈ s, w i • f i) = ∑ i ∈ s, w i * dotProd x (f i) := by
  simp only [dotProd_sum_right, dotProd_smul_right]

lemma euclideanSq_eq_sum_sq (x : Fin d → ℝ) : euclideanSq x = ∑ i, (x i) ^ 2 := by
  simp [euclideanSq, dotProd, sq]

lemma euclideanSq_nonneg (x : Fin d → ℝ) : 0 ≤ euclideanSq x :=
  euclideanSq_eq_sum_sq x ▸ sum_nonneg fun i _ ↦ sq_nonneg (x i)

@[simp] lemma euclideanSq_zero : euclideanSq (0 : Fin d → ℝ) = 0 := by simp [euclideanSq]

lemma euclideanSq_eq_zero_iff (x : Fin d → ℝ) : euclideanSq x = 0 ↔ x = 0 := by
  rw [euclideanSq_eq_sum_sq, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [funext_iff]

lemma euclideanSq_pos_iff (x : Fin d → ℝ) : 0 < euclideanSq x ↔ x ≠ 0 := by
  simp [lt_iff_le_and_ne, euclideanSq_nonneg, ne_comm, euclideanSq_eq_zero_iff]

lemma euclideanSq_sub_self_eq_zero (x : Fin d → ℝ) : euclideanSq (x - x) = 0 := by
  rw [sub_self, euclideanSq_zero]

lemma euclideanSq_sub_comm (x y : Fin d → ℝ) : euclideanSq (x - y) = euclideanSq (y - x) := by
  simp only [euclideanSq_eq_sum_sq, Pi.sub_apply]; congr 1; ext i; ring

lemma euclideanSq_smul_add_smul (a b : ℝ) (v u : Fin d → ℝ) :
    euclideanSq (a • v + b • u) =
      a ^ 2 * euclideanSq v + 2 * a * b * dotProd v u + b ^ 2 * euclideanSq u := by
  simp only [euclideanSq, dotProd_add_left, dotProd_add_right, dotProd_smul_left, dotProd_smul_right,
    dotProd_comm u v]; ring

end ColorfulCaratheodory

end

section

/- Formalization.ColorfulCaratheodory.Separation -/

open BigOperators Finset

noncomputable section

namespace ColorfulCaratheodory

variable {d : ℕ}

lemma sum_smul_sub_eq_zero {S : Finset (Fin d → ℝ)} {w : (Fin d → ℝ) → ℝ} {p : Fin d → ℝ}
    (hw_sum : ∑ y ∈ S, w y = 1) (hp : ∑ y ∈ S, w y • y = p) :
    ∑ y ∈ S, w y • (y - p) = 0 := by
  simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hp, hw_sum, one_smul, sub_self]

/-- If $p \in \operatorname{conv}(S)$ for a finite set $S$, and $\langle v, s - p \rangle > 0$
for all $s \in S$, we obtain a contradiction $0 > 0$. -/
lemma dotProd_sub_pos_contradiction {S : Finset (Fin d → ℝ)} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ (S : Set (Fin d → ℝ))) (v : Fin d → ℝ)
    (h_pos : ∀ s ∈ S, 0 < dotProd v (s - p)) : False := by
  obtain ⟨w, hw_nonneg, hw_sum, hp_cm⟩ := Finset.mem_convexHull.mp hp
  have hp_eq : ∑ y ∈ S, w y • y = p := by dsimp [centerMass] at hp_cm; rwa [hw_sum, inv_one, one_smul] at hp_cm
  have h_zero : ∑ y ∈ S, w y * dotProd v (y - p) = 0 := by
    rw [← dotProd_sum_smul_right, sum_smul_sub_eq_zero hw_sum hp_eq, dotProd_zero_right]
  have ⟨s0, hs0, hw_s0⟩ : ∃ s ∈ S, 0 < w s := by
    by_contra! h_le
    exact ne_of_gt (by linarith : 0 < ∑ s ∈ S, w s) (sum_eq_zero fun s hs ↦ le_antisymm (h_le s hs) (hw_nonneg s hs))
  have h_pos_sum : 0 < ∑ y ∈ S, w y * dotProd v (y - p) :=
    (mul_pos hw_s0 (h_pos s0 hs0)).trans_le
      (single_le_sum (fun y hy ↦ mul_nonneg (hw_nonneg y hy) (le_of_lt (h_pos y hy))) hs0)
  linarith

/-- Linear functional separation on convex hulls: If $p \in \operatorname{conv}(S)$ for a finite set $S$,
there exists $s \in S$ satisfying $\langle v, s - p \rangle \le 0$. -/
lemma exists_nonpos_dotProd_of_mem_convexHull {S : Finset (Fin d → ℝ)} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ (S : Set (Fin d → ℝ))) (v : Fin d → ℝ) :
    ∃ s ∈ S, dotProd v (s - p) ≤ 0 := by
  by_contra! h; exact dotProd_sub_pos_contradiction hp v h

/-- Alias for `exists_nonpos_dotProd_of_mem_convexHull`. -/
lemma exists_dotProd_sub_le_zero {S : Finset (Fin d → ℝ)} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ (S : Set (Fin d → ℝ))) (v : Fin d → ℝ) :
    ∃ s ∈ S, dotProd v (s - p) ≤ 0 :=
  exists_nonpos_dotProd_of_mem_convexHull hp v

end ColorfulCaratheodory

end

section

/- Formalization.ColorfulCaratheodory.Perturbation -/

open BigOperators Finset

noncomputable section

namespace ColorfulCaratheodory

variable {d : ℕ}

/-- Given $q, p, s$ with $\|q - p\|^2 > 0$ and $\langle q - p, s - p \rangle \le 0$,
there exists $\varepsilon \in (0, 1)$ such that the interpolated point
$y = (1 - \varepsilon) q + \varepsilon s$ satisfies $\|y - p\|^2 < \|q - p\|^2$. -/
lemma exists_strictly_decreasing_segment_point (p q s : Fin d → ℝ)
    (hv : 0 < euclideanSq (q - p)) (hdot : dotProd (q - p) (s - p) ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      euclideanSq ((1 - ε) • q + ε • s - p) < euclideanSq (q - p) := by
  let v := q - p; let u := s - p
  let Ev := euclideanSq v; let Eu := euclideanSq u
  have hdenom : 0 < Ev + Eu + 1 := by linarith [euclideanSq_nonneg u]
  let ε := Ev / (Ev + Eu + 1)
  have hε : 0 < ε := div_pos hv hdenom
  have hε1 : ε < 1 := (div_lt_one hdenom).mpr (by linarith [euclideanSq_nonneg u])
  refine ⟨ε, hε, hε1, ?_⟩
  have h_comb : (1 - ε) • q + ε • s - p = (1 - ε) • v + ε • u := by
    ext i; simp only [v, u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h_comb, euclideanSq_smul_add_smul (1 - ε) ε v u]
  have h_frac : ε * (Ev + Eu) < Ev := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]; nlinarith
  have h_bound : (1 - ε) ^ 2 * Ev + 2 * (1 - ε) * ε * dotProd v u + ε ^ 2 * Eu ≤ (1 - ε) ^ 2 * Ev + ε ^ 2 * Eu := by
    have : 2 * (1 - ε) * ε * dotProd v u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hdot
    linarith
  have h_quad : (1 - ε) ^ 2 * Ev + ε ^ 2 * Eu < Ev := by
    have : (1 - ε) ^ 2 * Ev + ε ^ 2 * Eu - Ev = ε * (ε * (Ev + Eu) - Ev) - ε * Ev := by ring
    have : ε * (ε * (Ev + Eu) - Ev) < 0 := mul_neg_of_pos_of_neg hε (by linarith [h_frac])
    linarith [mul_pos hε hv]
  exact lt_of_le_of_lt h_bound h_quad

/-- Point-existence form of the segment distance strictly decreasing lemma. -/
lemma exists_closer_point_on_segment (p q s : Fin d → ℝ)
    (hv : q ≠ p) (hdot : dotProd (q - p) (s - p) ≤ 0) :
    ∃ y : Fin d → ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      y = (1 - ε) • q + ε • s ∧ euclideanSq (y - p) < euclideanSq (q - p) := by
  have hpos : 0 < euclideanSq (q - p) := (euclideanSq_pos_iff _).mpr (sub_ne_zero.mpr hv)
  obtain ⟨ε, hε_pos, hε_lt1, hlt⟩ := exists_strictly_decreasing_segment_point p q s hpos hdot
  exact ⟨_, ε, hε_pos, hε_lt1, rfl, hlt⟩

/-- Convex hull membership preservation under segment interpolation. -/
lemma segment_mem_convexHull_insert (s : Fin d → ℝ) (T : Set (Fin d → ℝ)) (q : Fin d → ℝ)
    (hq : q ∈ convexHull ℝ T) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) • q + ε • s ∈ convexHull ℝ (insert s T) :=
  convex_convexHull ℝ _ (convexHull_mono (Set.subset_insert s T) hq)
    (subset_convexHull ℝ _ (Set.mem_insert s T)) (by linarith) hε0 (by ring)

end ColorfulCaratheodory

end

section

/- Formalization.ColorfulCaratheodory.Transversals -/

open BigOperators Finset

noncomputable section

namespace ColorfulCaratheodory

variable {d : ℕ}

/-- Colorful transversal type: dependent functions selecting an element from each color class. -/
def ColorfulChoice (S : Fin (d + 1) → Finset (Fin d → ℝ)) :=
  (i : Fin (d + 1)) → { x : Fin d → ℝ // x ∈ S i }

instance (S : Fin (d + 1) → Finset (Fin d → ℝ)) : Fintype (ColorfulChoice S) := by
  dsimp [ColorfulChoice]; infer_instance

/-- The point selection function associated to a colorful choice. -/
def ColorfulChoice.val {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S) :
    Fin (d + 1) → (Fin d → ℝ) := fun i ↦ (c i).1

lemma ColorfulChoice.val_mem {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S) (i : Fin (d + 1)) :
    c.val i ∈ S i := (c i).2

/-- Finset of all colorful point selections. -/
def colorfulTransversals (S : Fin (d + 1) → Finset (Fin d → ℝ)) :
    Finset (Fin (d + 1) → (Fin d → ℝ)) :=
  (Finset.univ : Finset (ColorfulChoice S)).image ColorfulChoice.val

lemma mem_colorfulTransversals_iff (S : Fin (d + 1) → Finset (Fin d → ℝ))
    (f : Fin (d + 1) → (Fin d → ℝ)) :
    f ∈ colorfulTransversals S ↔ ∀ i : Fin (d + 1), f i ∈ S i := by
  simp only [colorfulTransversals, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, hc⟩ i ↦ hc ▸ (c i).2, fun hf ↦ ⟨fun i ↦ ⟨f i, hf i⟩, rfl⟩⟩

lemma colorfulTransversals_nonempty_iff (S : Fin (d + 1) → Finset (Fin d → ℝ)) :
    (colorfulTransversals S).Nonempty ↔ ∀ i : Fin (d + 1), (S i).Nonempty := by
  simp_rw [Finset.Nonempty, mem_colorfulTransversals_iff]
  exact ⟨fun ⟨f, hf⟩ i ↦ ⟨f i, hf i⟩, fun h ↦ by choose f hf using h; exact ⟨f, hf⟩⟩

lemma colorfulChoice_nonempty_iff (S : Fin (d + 1) → Finset (Fin d → ℝ)) :
    Nonempty (ColorfulChoice S) ↔ ∀ i : Fin (d + 1), (S i).Nonempty := by
  simp_rw [Finset.Nonempty]
  exact ⟨fun ⟨c⟩ i ↦ ⟨(c i).1, (c i).2⟩, fun h ↦ by choose f hf using h; exact ⟨fun i ↦ ⟨f i, hf i⟩⟩⟩

/-- Update a colorful choice at coordinate `k` with a new point `s ∈ S k`. -/
def updateColorfulChoice {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S)
    (k : Fin (d + 1)) (s : Fin d → ℝ) (hs : s ∈ S k) : ColorfulChoice S :=
  fun i ↦ if h : i = k then ⟨s, by subst h; exact hs⟩ else c i

@[simp]
lemma updateColorfulChoice_same {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S)
    (k : Fin (d + 1)) (s : Fin d → ℝ) (hs : s ∈ S k) :
    (updateColorfulChoice c k s hs).val k = s := by
  dsimp [updateColorfulChoice, ColorfulChoice.val]; simp

@[simp]
lemma updateColorfulChoice_ne {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S)
    (k : Fin (d + 1)) (s : Fin d → ℝ) (hs : s ∈ S k)
    {i : Fin (d + 1)} (hik : i ≠ k) :
    (updateColorfulChoice c k s hs).val i = c.val i := by
  dsimp [updateColorfulChoice, ColorfulChoice.val]; simp [hik]

lemma range_updateColorfulChoice {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S)
    (k : Fin (d + 1)) (s : Fin d → ℝ) (hs : s ∈ S k) :
    Set.range (updateColorfulChoice c k s hs).val = insert s (c.val '' (Set.univ \ {k})) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hik : i = k
    · subst hik; exact Or.inl (updateColorfulChoice_same c i s hs)
    · exact Or.inr ⟨i, hik, (updateColorfulChoice_ne c k s hs hik).symm⟩
  · rintro (rfl | ⟨i, hik, rfl⟩)
    · exact ⟨k, updateColorfulChoice_same c k _ hs⟩
    · exact ⟨i, updateColorfulChoice_ne c k s hs hik⟩

end ColorfulCaratheodory

end

section

/- Formalization.ColorfulCaratheodory.Dim1 -/

open BigOperators Finset

noncomputable section

namespace ColorfulCaratheodory

/-- Predicate stating that `f` is a colorful choice (transversal) from a family of sets `S`. -/
def IsColorfulChoice {d : ℕ} (S : Fin (d + 1) → Set (Fin d → ℝ)) (f : Fin (d + 1) → Fin d → ℝ) : Prop :=
  ∀ i : Fin (d + 1), f i ∈ S i

/-- The colorful simplex (convex hull of the points) formed by a transversal `f`. -/
def colorfulSimplex {d : ℕ} (f : Fin (d + 1) → Fin d → ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range f)

lemma ext_fin1 (x y : Fin 1 → ℝ) (h : x 0 = y 0) : x = y :=
  funext fun i ↦ Subsingleton.elim i 0 ▸ h

lemma exists_le_and_ge_of_mem_convexHull_dim1 {S : Set (Fin 1 → ℝ)} {p : Fin 1 → ℝ}
    (hp : p ∈ convexHull ℝ S) :
    (∃ a ∈ S, a 0 ≤ p 0) ∧ (∃ b ∈ S, p 0 ≤ b 0) := by
  let F := Caratheodory.minCardFinsetOfMemConvexHull hp
  have hF_sub : (F : Set (Fin 1 → ℝ)) ⊆ S := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hp
  have hpF : p ∈ convexHull ℝ (F : Set (Fin 1 → ℝ)) := Caratheodory.mem_minCardFinsetOfMemConvexHull hp
  let v_pos : Fin 1 → ℝ := fun _ ↦ 1
  let v_neg : Fin 1 → ℝ := fun _ ↦ -1
  have h_dot_pos (x : Fin 1 → ℝ) : dotProd v_pos (x - p) = x 0 - p 0 := by
    simp only [dotProd, Fin.sum_univ_one, Pi.sub_apply, v_pos, one_mul]
  have h_dot_neg (x : Fin 1 → ℝ) : dotProd v_neg (x - p) = -(x 0 - p 0) := by
    simp only [dotProd, Fin.sum_univ_one, Pi.sub_apply, v_neg, neg_mul, one_mul]
  obtain ⟨a, haF, h_le_a⟩ := exists_nonpos_dotProd_of_mem_convexHull hpF v_pos
  obtain ⟨b, hbF, h_le_b⟩ := exists_nonpos_dotProd_of_mem_convexHull hpF v_neg
  rw [h_dot_pos] at h_le_a
  rw [h_dot_neg] at h_le_b
  refine ⟨⟨a, hF_sub haF, by linarith⟩, ⟨b, hF_sub hbF, by linarith⟩⟩

lemma mem_convexHull_pair_dim1 (a b p : Fin 1 → ℝ) (h : a 0 ≤ p 0 ∧ p 0 ≤ b 0) :
    p ∈ convexHull ℝ {a, b} := by
  rcases h with ⟨ha, hb⟩
  by_cases heq : a 0 = b 0
  · have : p = a := ext_fin1 p a (by linarith)
    exact this ▸ subset_convexHull ℝ {a, b} (Set.mem_insert a {b})
  · have hlt : a 0 < b 0 := lt_of_le_of_ne (ha.trans hb) heq
    have hdenom : 0 < b 0 - a 0 := sub_pos.mpr hlt
    let c := (b 0 - p 0) / (b 0 - a 0)
    have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hb) (le_of_lt hdenom)
    have hc1 : c ≤ 1 := (div_le_one hdenom).mpr (by linarith)
    have hcomb : p = c • a + (1 - c) • b := by
      apply ext_fin1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
      have hd : b 0 - a 0 ≠ 0 := ne_of_gt hdenom
      have h_cancel : (b 0 - p 0) / (b 0 - a 0) * (b 0 - a 0) = b 0 - p 0 := div_mul_cancel₀ _ hd
      linarith
    rw [hcomb]
    exact convex_convexHull ℝ {a, b}
      (subset_convexHull ℝ _ (Set.mem_insert a {b}))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem a (Set.mem_singleton b)))
      hc0 (by linarith) (by ring)

/-- **Colorful Carathéodory Theorem in Dimension 1**:
For any two color classes $S_0, S_1 \subset \mathbb{R}^1$ whose convex hulls both contain $p$,
there exists a colorful transversal $f$ ($f(0) \in S_0, f(1) \in S_1$) such that $p \in \operatorname{conv}(\operatorname{range} f)$. -/
theorem colorful_caratheodory_dim1 (S : Fin 2 → Set (Fin 1 → ℝ)) (p : Fin 1 → ℝ)
    (hp : ∀ i : Fin 2, p ∈ convexHull ℝ (S i)) :
    ∃ f : Fin 2 → Fin 1 → ℝ, IsColorfulChoice S f ∧ p ∈ colorfulSimplex f := by
  obtain ⟨⟨a, ha, ha_le⟩, -⟩ := exists_le_and_ge_of_mem_convexHull_dim1 (hp 0)
  obtain ⟨-, ⟨b, hb, hb_ge⟩⟩ := exists_le_and_ge_of_mem_convexHull_dim1 (hp 1)
  let f : Fin 2 → Fin 1 → ℝ := fun i ↦ if i = 0 then a else b
  have hf_choice : IsColorfulChoice S f := by
    intro i
    fin_cases i
    · simp [f, ha]
    · simp [f, hb]
  have h_range : Set.range f = {a, b} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  refine ⟨f, hf_choice, ?_⟩
  dsimp [colorfulSimplex]
  rw [h_range]
  exact mem_convexHull_pair_dim1 a b p ⟨ha_le, hb_ge⟩

end ColorfulCaratheodory

end

section

/- Formalization.ColorfulCaratheodory.Selection -/

open BigOperators Finset
open Classical

noncomputable section

namespace ColorfulCaratheodory

/-- Point ordering relation on `Fin 1 → ℝ` based on the single coordinate. -/
def pointLE (x y : Fin 1 → ℝ) : Prop := x 0 ≤ y 0

instance : DecidableRel pointLE := fun _ _ ↦ Classical.dec _
instance : IsTrans (Fin 1 → ℝ) pointLE where trans _ _ _ := le_trans
instance : Std.Antisymm pointLE where antisymm _ _ hxy hyx := ext_fin1 _ _ (le_antisymm hxy hyx)
instance : Std.Total pointLE where total _ _ := le_total _ _

lemma get_le_get_of_sorted (P : Finset (Fin 1 → ℝ)) (i j : ℕ)
    (hi : i < (P.sort pointLE).length) (hj : j < (P.sort pointLE).length) (hij : i ≤ j) :
    (P.sort pointLE)[i] 0 ≤ (P.sort pointLE)[j] 0 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_get.mp (Finset.pairwise_sort P pointLE) ⟨i, hi⟩ ⟨j, hj⟩ hlt

lemma get_lt_get_of_sorted (P : Finset (Fin 1 → ℝ)) (i j : ℕ)
    (hi : i < (P.sort pointLE).length) (hj : j < (P.sort pointLE).length) (hij : i < j) :
    (P.sort pointLE)[i] 0 < (P.sort pointLE)[j] 0 :=
  lt_of_le_of_ne (get_le_get_of_sorted P i j hi hj hij.le) fun heq ↦ by
    have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup P pointLE)).mp (ext_fin1 _ _ heq)
    omega

/-- **Centerpoint Theorem in Dimension 1**:
For any finite nonempty set $P \subset \mathbb{R}^1$, there exists a centerpoint $p \in \mathbb{R}^1$
(the median) such that every closed half-line containing $p$ contains at least
$\lfloor (|P| + 1) / 2 \rfloor = \lceil |P| / 2 \rceil$ points of $P$. -/
theorem centerpoint_1d (P : Finset (Fin 1 → ℝ)) (hP : P.Nonempty) :
    ∃ p : Fin 1 → ℝ,
      (P.card + 1) / 2 ≤ (P.filter (fun x ↦ x 0 ≤ p 0)).card ∧
      (P.card + 1) / 2 ≤ (P.filter (fun x ↦ p 0 ≤ x 0)).card := by
  let L := P.sort pointLE
  have hL_len : L.length = P.card := Finset.length_sort pointLE
  have hL_nodup : L.Nodup := Finset.sort_nodup P pointLE
  let m := P.card / 2
  have hm : m < L.length := by
    rw [hL_len]
    exact Nat.div_lt_self (Finset.card_pos.mpr hP) (by omega)
  let p := L[m]
  refine ⟨p, ?_, ?_⟩
  · let s1 : Finset (Fin 1 → ℝ) := (Finset.univ : Finset (Fin (m + 1))).image (fun i ↦ L[i.1])
    have hs1_sub : s1 ⊆ P.filter (fun x ↦ x 0 ≤ p 0) := by
      rintro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      have hi_len : i.1 < L.length := by omega
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sort pointLE).mp (List.getElem_mem hi_len),
        get_le_get_of_sorted P i.1 m hi_len hm (by omega)⟩
    have hs1_card : s1.card = m + 1 := by
      rw [Finset.card_image_of_injective _ (fun i j h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp h)),
          Finset.card_univ, Fintype.card_fin]
    have h_le := Finset.card_le_card hs1_sub
    omega
  · let s2 : Finset (Fin 1 → ℝ) := (Finset.univ : Finset (Fin (P.card - m))).image (fun i ↦ L[m + i.1])
    have hs2_sub : s2 ⊆ P.filter (fun x ↦ p 0 ≤ x 0) := by
      rintro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      have hi_len : m + i.1 < L.length := by omega
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sort pointLE).mp (List.getElem_mem hi_len),
        get_le_get_of_sorted P m (m + i.1) hm hi_len (by omega)⟩
    have hs2_card : s2.card = P.card - m := by
      rw [Finset.card_image_of_injective _ (fun i j h ↦ Fin.ext (by have := (List.Nodup.getElem_inj_iff hL_nodup).mp h; omega)),
          Finset.card_univ, Fintype.card_fin]
    have h_le := Finset.card_le_card hs2_sub
    omega

/-- **Bárány's First Selection Lemma in Dimension 1**:
For any finite set $P \subset \mathbb{R}^1$ with $|P| \ge 2$, there exists a point $p \in \mathbb{R}^1$
(the median) with halfspace depth at least $\lfloor (|P| + 1) / 2 \rfloor = \lceil |P| / 2 \rceil$
and contained in at least $(|P| / 2) \cdot (|P| - |P| / 2)$ pairs $\{a, b\} \subseteq P$ whose convex hull contains $p$. -/
theorem first_selection_lemma_1d (P : Finset (Fin 1 → ℝ)) (hP : 2 ≤ P.card) :
    ∃ p : Fin 1 → ℝ,
      (P.card + 1) / 2 ≤ (P.filter (fun x ↦ x 0 ≤ p 0)).card ∧
      (P.card + 1) / 2 ≤ (P.filter (fun x ↦ p 0 ≤ x 0)).card ∧
      (P.card / 2) * (P.card - P.card / 2) ≤
        ((P.powersetCard 2).filter (fun (s : Finset (Fin 1 → ℝ)) ↦ p ∈ convexHull ℝ (s : Set (Fin 1 → ℝ)))).card := by
  let L := P.sort pointLE
  have hL_len : L.length = P.card := Finset.length_sort pointLE
  have hL_nodup : L.Nodup := Finset.sort_nodup P pointLE
  let m := P.card / 2
  have hm_len : m < L.length := by rw [hL_len]; exact Nat.div_lt_self (by omega) (by omega)
  let p := L[m]
  have hs1_le : (P.card + 1) / 2 ≤ (P.filter (fun x ↦ x 0 ≤ p 0)).card := by
    let s1 : Finset (Fin 1 → ℝ) := (Finset.univ : Finset (Fin (m + 1))).image (fun i ↦ L[i.1])
    have hs1_sub : s1 ⊆ P.filter (fun x ↦ x 0 ≤ p 0) := by
      rintro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      have hi_len : i.1 < L.length := by omega
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sort pointLE).mp (List.getElem_mem hi_len),
        get_le_get_of_sorted P i.1 m hi_len hm_len (by omega)⟩
    have hs1_card : s1.card = m + 1 := by
      rw [Finset.card_image_of_injective _ (fun i j h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp h)),
          Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hs1_sub
    omega
  have hs2_le : (P.card + 1) / 2 ≤ (P.filter (fun x ↦ p 0 ≤ x 0)).card := by
    let s2 : Finset (Fin 1 → ℝ) := (Finset.univ : Finset (Fin (P.card - m))).image (fun i ↦ L[m + i.1])
    have hs2_sub : s2 ⊆ P.filter (fun x ↦ p 0 ≤ x 0) := by
      rintro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      have hi_len : m + i.1 < L.length := by omega
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sort pointLE).mp (List.getElem_mem hi_len),
        get_le_get_of_sorted P m (m + i.1) hm_len hi_len (by omega)⟩
    have hs2_card : s2.card = P.card - m := by
      rw [Finset.card_image_of_injective _ (fun i j h ↦ Fin.ext (by have := (List.Nodup.getElem_inj_iff hL_nodup).mp h; omega)),
          Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hs2_sub
    omega
  let g (ij : Fin m × Fin (P.card - m)) : Finset (Fin 1 → ℝ) := {L[ij.1.1], L[m + ij.2.1]}
  have hg_sub : (Finset.univ : Finset (Fin m × Fin (P.card - m))).image g ⊆
      (P.powersetCard 2).filter (fun (s : Finset (Fin 1 → ℝ)) ↦ p ∈ convexHull ℝ (s : Set (Fin 1 → ℝ))) := by
    rintro s hs
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.mp hs
    have hi_len : i.1 < L.length := by omega
    have hj_len : m + j.1 < L.length := by omega
    have h_lt : L[i.1] 0 < L[m + j.1] 0 := get_lt_get_of_sorted P i.1 (m + j.1) hi_len hj_len (by omega)
    have hs_card : ({L[i.1], L[m + j.1]} : Finset (Fin 1 → ℝ)).card = 2 :=
      Finset.card_pair (fun h ↦ ne_of_lt h_lt (congrArg (fun x ↦ x 0) h))
    have hs_subset : ({L[i.1], L[m + j.1]} : Finset (Fin 1 → ℝ)) ⊆ P := by
      rintro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact (Finset.mem_sort pointLE).mp (List.getElem_mem (by omega))
    have hs_power := Finset.mem_powersetCard.mpr ⟨hs_subset, hs_card⟩
    have hp_mem : p ∈ convexHull ℝ ({L[i.1], L[m + j.1]} : Set (Fin 1 → ℝ)) :=
      mem_convexHull_pair_dim1 L[i.1] L[m + j.1] p
        ⟨get_le_get_of_sorted P i.1 m hi_len hm_len (by omega),
         get_le_get_of_sorted P m (m + j.1) hm_len hj_len (by omega)⟩
    exact Finset.mem_filter.mpr ⟨hs_power, by rwa [Finset.coe_pair]⟩
  have hg_inj : ∀ ij1 ij2 : Fin m × Fin (P.card - m), g ij1 = g ij2 → ij1 = ij2 := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ hg_eq
    have hi1_len : i1.1 < L.length := by omega
    have hj1_len : m + j1.1 < L.length := by omega
    have hi2_len : i2.1 < L.length := by omega
    have hj2_len : m + j2.1 < L.length := by omega
    have h_lt1 : L[i1.1] 0 < L[m + j1.1] 0 := get_lt_get_of_sorted P i1.1 (m + j1.1) hi1_len hj1_len (by omega)
    have h_lt2 : L[i2.1] 0 < L[m + j2.1] 0 := get_lt_get_of_sorted P i2.1 (m + j2.1) hi2_len hj2_len (by omega)
    have hi1_mem : L[i1.1] ∈ g (i2, j2) := by rw [← hg_eq]; simp [g]
    have hj1_mem : L[m + j1.1] ∈ g (i2, j2) := by rw [← hg_eq]; simp [g]
    dsimp [g] at hi1_mem hj1_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1_mem hj1_mem
    rcases hi1_mem with heq_i1 | heq_i2 <;> rcases hj1_mem with heq_j1 | heq_j2
    · have heq : L[i1.1] 0 = L[m + j1.1] 0 := (congrArg (fun x ↦ x 0) heq_i1).trans (congrArg (fun x ↦ x 0) heq_j1).symm
      linarith
    · have heq1 := (List.Nodup.getElem_inj_iff hL_nodup).mp heq_i1
      have heq2 := (List.Nodup.getElem_inj_iff hL_nodup).mp heq_j2
      have hj_eq : j1.1 = j2.1 := by omega
      exact Prod.ext (Fin.ext heq1) (Fin.ext hj_eq)
    · exfalso
      have heq_i0 : L[i1.1] 0 = L[m + j2.1] 0 := congrArg (fun x ↦ x 0) heq_i2
      have heq_j0 : L[m + j1.1] 0 = L[i2.1] 0 := congrArg (fun x ↦ x 0) heq_j1
      linarith
    · have heq : L[i1.1] 0 = L[m + j1.1] 0 := (congrArg (fun x ↦ x 0) heq_i2).trans (congrArg (fun x ↦ x 0) heq_j2).symm
      linarith
  have h_le := Finset.card_le_card hg_sub
  rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h_le
  refine ⟨p, hs1_le, hs2_le, h_le⟩

/-- Combinatorial cross-product lower bound for colorful selection in dimension 1. -/
theorem colorful_selection_lemma_1d_product (S : Fin 2 → Finset (Fin 1 → ℝ)) (p : Fin 1 → ℝ) :
    ((S 0).filter (fun x ↦ x 0 ≤ p 0)).card * ((S 1).filter (fun x ↦ p 0 ≤ x 0)).card ≤
      ((S 0 ×ˢ S 1).filter (fun (ab : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ↦
        p ∈ convexHull ℝ ({ab.1, ab.2} : Set (Fin 1 → ℝ)))).card := by
  let A := (S 0).filter (fun x ↦ x 0 ≤ p 0)
  let B := (S 1).filter (fun x ↦ p 0 ≤ x 0)
  have h_sub : A ×ˢ B ⊆ (S 0 ×ˢ S 1).filter (fun ab ↦ p ∈ convexHull ℝ ({ab.1, ab.2} : Set (Fin 1 → ℝ))) := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hab.1.1, hab.2.1⟩,
      mem_convexHull_pair_dim1 a b p ⟨hab.1.2, hab.2.2⟩⟩
  rw [← Finset.card_product]
  exact Finset.card_le_card h_sub

/-- **Colorful Selection Lemma in Dimension 1**:
For any two finite color classes $S_0, S_1 \subset \mathbb{R}^1$ whose convex hulls both contain a point $p$,
there exists at least one colorful pair $(a, b) \in S_0 \times S_1$ whose convex hull contains $p$. -/
theorem colorful_selection_lemma_1d (S : Fin 2 → Finset (Fin 1 → ℝ)) (p : Fin 1 → ℝ)
    (hp : ∀ i : Fin 2, p ∈ convexHull ℝ (S i : Set (Fin 1 → ℝ))) :
    1 ≤ ((S 0 ×ˢ S 1).filter (fun (ab : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ↦
      p ∈ convexHull ℝ ({ab.1, ab.2} : Set (Fin 1 → ℝ)))).card := by
  obtain ⟨⟨a, ha_mem, ha_le⟩, -⟩ := exists_le_and_ge_of_mem_convexHull_dim1 (hp 0)
  obtain ⟨-, ⟨b, hb_mem, hb_ge⟩⟩ := exists_le_and_ge_of_mem_convexHull_dim1 (hp 1)
  have hA_pos : 0 < ((S 0).filter (fun x ↦ x 0 ≤ p 0)).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_mem, ha_le⟩⟩
  have hB_pos : 0 < ((S 1).filter (fun x ↦ p 0 ≤ x 0)).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb_mem, hb_ge⟩⟩
  have h_pos : 1 ≤ ((S 0).filter (fun x ↦ x 0 ≤ p 0)).card * ((S 1).filter (fun x ↦ p 0 ≤ x 0)).card := by
    nlinarith
  exact h_pos.trans (colorful_selection_lemma_1d_product S p)

end ColorfulCaratheodory

end

section

/- Formalization.ColorfulCaratheodory -/

/-!
# Bárány's Colorful Carathéodory Theorem (1982) - Root Module

This module formalizes Bárány's Colorful Carathéodory Theorem, Selection Lemmas,
and the Centerpoint Theorem from first principles without custom axioms.

## Mathematical Framework (Bárány 1982)

Let $d \ge 0$.
* Ambient space: Euclidean vector space $\mathbb{R}^d$ modeled as `Fin d → ℝ`.
* Color classes: $d + 1$ sets $S_0, S_1, \dots, S_d \subset \mathbb{R}^d$.
* Colorful choice: A selection $x \in \prod_{i=0}^d S_i$, i.e. $x_i \in S_i$ for all $i \in \{0, \dots, d\}$.

## Main Results

1. `colorful_caratheodory_dim0`: Colorful Carathéodory in dimension $d = 0$.
2. `colorful_caratheodory_dim1`: Colorful Carathéodory in dimension $d = 1$.
3. `colorful_caratheodory_dim1_origin`: Colorful Carathéodory in dimension $d = 1$ centered at the origin.
4. `colorful_caratheodory_dim2`: Colorful Carathéodory in dimension $d = 2$.
5. `colorful_caratheodory_dim2_origin`: Colorful Carathéodory in dimension $d = 2$ centered at the origin.
6. `colorful_caratheodory_point`: Bárány's Colorful Carathéodory Theorem for general dimension $d$.
7. `colorful_caratheodory_origin`: Colorful Carathéodory Theorem centered at origin for general dimension $d$.
8. `caratheodory_classical`: Classical Carathéodory Theorem bound ($|T| \le d + 1$).
9. `caratheodory_classical_deduction`: Deduction of classical Carathéodory from colorful selection.
10. `centerpoint_1d`: 1D Centerpoint Theorem (median contains $\ge \lfloor (|P|+1)/2 \rfloor = \lceil |P|/2 \rceil$ points in each half-line).
11. `first_selection_lemma_1d`: Bárány's First Selection Lemma in dimension 1 (depth bound $\ge \lfloor (|P|+1)/2 \rfloor$ and $\ge (|P|/2)(|P|-|P|/2)$ pairs).
12. `colorful_selection_lemma_1d`: Colorful Selection Lemma in dimension 1 (cross-product bounds & $\ge 1$ colorful pair).

## Reference
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Mathematics 40 (1982), 141–152.
  https://doi.org/10.1016/0012-365X(82)90115-7
-/

open BigOperators Finset

noncomputable section

namespace ColorfulCaratheodory

variable {d : ℕ}

-- ============================================================================
-- Section 1: Core Definitions
-- ============================================================================

/-- Colorful choice predicate specialized to finsets. -/
def IsColorfulChoiceFinset (S : Fin (d + 1) → Finset (Fin d → ℝ)) (f : Fin (d + 1) → Fin d → ℝ) : Prop :=
  ∀ i : Fin (d + 1), f i ∈ S i

lemma isColorfulChoice_coe (S : Fin (d + 1) → Finset (Fin d → ℝ)) (f : Fin (d + 1) → Fin d → ℝ) :
    IsColorfulChoice (fun i ↦ (S i : Set (Fin d → ℝ))) f ↔ IsColorfulChoiceFinset S f :=
  Iff.rfl

lemma isColorfulChoiceFinset_iff_mem_transversals (S : Fin (d + 1) → Finset (Fin d → ℝ))
    (f : Fin (d + 1) → Fin d → ℝ) :
    IsColorfulChoiceFinset S f ↔ f ∈ colorfulTransversals S :=
  (mem_colorfulTransversals_iff S f).symm

/-- Bárány's Colorful Carathéodory Theorem statement:
If the target point $p$ is in the convex hull of each color class $S_i$,
then there exists a colorful choice $f$ whose convex hull contains $p$. -/
def ColorfulCaratheodoryStatement : Prop :=
  ∀ (d : ℕ) (S : Fin (d + 1) → Finset (Fin d → ℝ)) (p : Fin d → ℝ),
    (∀ i : Fin (d + 1), p ∈ convexHull ℝ (S i : Set (Fin d → ℝ))) →
      ∃ f : Fin (d + 1) → Fin d → ℝ,
        IsColorfulChoiceFinset S f ∧ p ∈ colorfulSimplex f

-- ============================================================================
-- Section 2: Classical Carathéodory Bound & Deduction
-- ============================================================================

/-- Cardinality bound for affine-independent subsets in `Fin d → ℝ`: any affine-independent
finset has cardinality at most $d + 1$. -/
lemma card_le_of_affineIndependent {d : ℕ} {T : Finset (Fin d → ℝ)}
    (h_aff : AffineIndependent ℝ ((↑) : T → (Fin d → ℝ))) :
    T.card ≤ d + 1 := by
  have h_le := AffineIndependent.card_le_finrank_succ h_aff
  have h_sub : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range ((↑) : T → Fin d → ℝ))) ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
  have h_dim : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  rw [Fintype.card_coe] at h_le
  omega

/-- **Classical Carathéodory Theorem (1907)**:
Any point $p \in \operatorname{conv}(S)$ in $\mathbb{R}^d$ can be expressed as a convex combination
of at most $d + 1$ points of $S$. -/
theorem caratheodory_classical (S_single : Set (Fin d → ℝ)) (p : Fin d → ℝ)
    (hp : p ∈ convexHull ℝ S_single) :
    ∃ (T : Finset (Fin d → ℝ)), (T : Set (Fin d → ℝ)) ⊆ S_single ∧ T.card ≤ d + 1 ∧ p ∈ convexHull ℝ (T : Set (Fin d → ℝ)) :=
  ⟨Caratheodory.minCardFinsetOfMemConvexHull hp,
   Caratheodory.minCardFinsetOfMemConvexHull_subseteq hp,
   card_le_of_affineIndependent (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hp),
   Caratheodory.mem_minCardFinsetOfMemConvexHull hp⟩

/-- **Classical Carathéodory Theorem as a Deduction from Colorful Selection**:
Deduction of the classical Carathéodory bound $|T| \le d + 1$ from Bárány's colorful transversal selection.
Setting all $d + 1$ color classes to $S_{single}$, any colorful choice $f$ selects points from $S_{single}$,
and the range of $f$ has cardinality at most $d + 1$. -/
theorem caratheodory_classical_deduction (S_single : Set (Fin d → ℝ)) (p : Fin d → ℝ)
    (_hp : p ∈ convexHull ℝ S_single)
    (h_colorful : ∃ f : Fin (d + 1) → Fin d → ℝ,
      IsColorfulChoice (fun _ ↦ S_single) f ∧ p ∈ colorfulSimplex f) :
    ∃ (T : Finset (Fin d → ℝ)), (T : Set (Fin d → ℝ)) ⊆ S_single ∧ T.card ≤ d + 1 ∧ p ∈ convexHull ℝ (T : Set (Fin d → ℝ)) := by
  obtain ⟨f, h_choice, h_conv⟩ := h_colorful
  let T : Finset (Fin d → ℝ) := Finset.univ.image f
  have hT_range : (T : Set (Fin d → ℝ)) = Set.range f := by
    ext y; simp only [T, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨T, by rw [hT_range]; rintro y ⟨i, rfl⟩; exact h_choice i,
    by simpa using Finset.card_image_le (s := Finset.univ) (f := f), ?_⟩
  rwa [colorfulSimplex, ← hT_range] at h_conv

lemma exists_subset_erase_of_not_injective {n m : ℕ} (f : Fin n → Fin m → ℝ)
    {q : Fin m → ℝ} (hq : q ∈ convexHull ℝ (Set.range f))
    (h_not_inj : ¬ Function.Injective f) :
    ∃ k : Fin n, q ∈ convexHull ℝ (f '' (Set.univ \ {k})) := by
  obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp h_not_inj
  refine ⟨j, convexHull_mono ?_ hq⟩
  rintro y ⟨k, rfl⟩
  by_cases h : k = j
  · subst h; exact ⟨i, ⟨Set.mem_univ i, hij_ne⟩, hij_eq⟩
  · exact ⟨k, ⟨Set.mem_univ k, h⟩, rfl⟩

lemma exists_subset_erase_of_not_all {n m : ℕ} (f : Fin n → Fin m → ℝ)
    {q : Fin m → ℝ} (_hq : q ∈ convexHull ℝ (Set.range f))
    {T : Finset (Fin m → ℝ)} (hT_sub : (T : Set (Fin m → ℝ)) ⊆ Set.range f)
    (hT_mem : q ∈ convexHull ℝ (T : Set (Fin m → ℝ)))
    {k : Fin n} (hk : f k ∉ T) :
    ∃ j : Fin n, q ∈ convexHull ℝ (f '' (Set.univ \ {j})) := by
  refine ⟨k, convexHull_mono (fun y hy ↦ ?_) hT_mem⟩
  obtain ⟨m_idx, rfl⟩ := hT_sub hy
  exact ⟨m_idx, ⟨Set.mem_univ m_idx, fun h_eq ↦ hk (h_eq ▸ hy)⟩, rfl⟩

/-- If a point $q \in \operatorname{conv}(\operatorname{range} f)$ can be supported by at most $d$ points,
there exists a color index $k \in \operatorname{Fin}(d + 1)$ that is not needed to represent $q$,
so $q \in \operatorname{conv}(f '' (\operatorname{univ} \setminus \{k\}))$. -/
lemma exists_subset_erase_of_mem_convexHull {d : ℕ} (f : Fin (d + 1) → Fin d → ℝ)
    {q : Fin d → ℝ} (hq : q ∈ convexHull ℝ (Set.range f))
    (h_card : (Caratheodory.minCardFinsetOfMemConvexHull hq).card ≤ d) :
    ∃ k : Fin (d + 1), q ∈ convexHull ℝ (f '' (Set.univ \ {k})) := by
  let T := Caratheodory.minCardFinsetOfMemConvexHull hq
  have hT_sub := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hq
  have hT_mem := Caratheodory.mem_minCardFinsetOfMemConvexHull hq
  by_cases h_all : ∀ i : Fin (d + 1), f i ∈ T
  · have h_not_inj : ¬ Function.Injective f := fun h_inj ↦ by
      have h_card_univ : (Finset.univ.image f).card = d + 1 := by
        rw [Finset.card_image_of_injective _ h_inj, Finset.card_univ, Fintype.card_fin]
      have h_image_sub : Finset.univ.image f ⊆ T := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact h_all i
      have h_le := (Finset.card_le_card h_image_sub).trans h_card
      omega
    exact exists_subset_erase_of_not_injective f hq h_not_inj
  · obtain ⟨k, hk⟩ : ∃ k, f k ∉ T := by contrapose! h_all; exact h_all
    exact exists_subset_erase_of_not_all f hq hT_sub hT_mem hk

/-- If a linear functional vanishes on a difference spanning set, it vanishes on the vectorSpan. -/
lemma dotProd_eq_zero_of_mem_vectorSpan {d : ℕ} {s : Set (Fin d → ℝ)} (v : Fin d → ℝ)
    (h_orth : ∀ x ∈ s, ∀ y ∈ s, dotProd v (x - y) = 0) :
    ∀ w ∈ vectorSpan ℝ s, dotProd v w = 0 := by
  intro w hw
  rw [vectorSpan_def] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact h_orth a ha b hb
  | zero => simp [dotProd_zero_right]
  | add x y _ _ ihx ihy => rw [dotProd_add_right, ihx, ihy, add_zero]
  | smul c x _ ih => rw [dotProd_smul_right, ih, mul_zero]

/-- If the vectorSpan of `s` is `⊤` and `v` is orthogonal to all differences in `s`, then `v = 0`. -/
lemma eq_zero_of_dotProd_vectorSpan_top {d : ℕ} {s : Set (Fin d → ℝ)} (v : Fin d → ℝ)
    (h_span : vectorSpan ℝ s = ⊤)
    (h_orth : ∀ x ∈ s, ∀ y ∈ s, dotProd v (x - y) = 0) :
    v = 0 := by
  have h_w : dotProd v v = 0 := by
    apply dotProd_eq_zero_of_mem_vectorSpan v h_orth
    rw [h_span]
    exact Submodule.mem_top
  exact (euclideanSq_eq_zero_iff v).mp h_w

/-- If `T` is an affinely independent subset of `Fin d → ℝ` with `card T = d + 1`, its vectorSpan is `⊤`. -/
lemma vectorSpan_eq_top_of_card_eq {d : ℕ} {T : Finset (Fin d → ℝ)}
    (h_aff : AffineIndependent ℝ ((↑) : T → (Fin d → ℝ)))
    (h_card : T.card = d + 1) :
    vectorSpan ℝ (T : Set (Fin d → ℝ)) = ⊤ := by
  have hc : Fintype.card T = Module.finrank ℝ (Fin d → ℝ) + 1 := by
    rw [Fintype.card_coe, h_card, Module.finrank_fin_fun]
  have h_top := AffineIndependent.vectorSpan_eq_top_of_card_eq_finrank_add_one h_aff hc
  have h_range : Set.range ((↑) : T → Fin d → ℝ) = (T : Set (Fin d → ℝ)) := Subtype.range_coe
  rwa [h_range] at h_top

/-- First-order optimality condition: at a distance-minimizing point `q` in a convex hull,
the directional derivative towards any point `s` in the set is non-negative. -/
lemma dotProd_sub_nonneg_of_isMinOn {d : ℕ} {T : Finset (Fin d → ℝ)} {q p : Fin d → ℝ}
    (hq : q ∈ convexHull ℝ (T : Set (Fin d → ℝ)))
    (h_min : ∀ x ∈ convexHull ℝ (T : Set (Fin d → ℝ)), euclideanSq (q - p) ≤ euclideanSq (x - p))
    (s : Fin d → ℝ) (hs : s ∈ T) :
    0 ≤ dotProd (q - p) (s - q) := by
  by_contra! h_neg
  let v := q - p; let u := s - q
  have hu_nonneg : 0 ≤ euclideanSq u := euclideanSq_nonneg u
  have hdenom : 0 < euclideanSq u + 1 := by linarith
  let ε := (- dotProd v u) / (euclideanSq u + 1)
  have hε_pos : 0 < ε := div_pos (by linarith) hdenom
  let ε' := min (1 / 2) ε
  have hε'_pos : 0 < ε' := lt_min (by norm_num) hε_pos
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_left _ _
  have hε'_le_ε : ε' ≤ ε := min_le_right _ _
  have hε'_lt1 : ε' < 1 := by linarith
  let y := (1 - ε') • q + ε' • s
  have hy_mem : y ∈ convexHull ℝ (T : Set (Fin d → ℝ)) := by
    exact convex_convexHull ℝ (T : Set (Fin d → ℝ)) hq (subset_convexHull ℝ _ hs) (by linarith) (by linarith) (by ring)
  have hy_dist : euclideanSq (y - p) < euclideanSq (q - p) := by
    have h_comb : y - p = v + ε' • u := by
      ext i; simp only [y, v, u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h_exp : euclideanSq (y - p) = euclideanSq v + 2 * ε' * dotProd v u + ε' ^ 2 * euclideanSq u := by
      rw [h_comb]
      simp only [euclideanSq, dotProd_add_left, dotProd_add_right, dotProd_smul_left, dotProd_smul_right, dotProd_comm u v]
      ring
    rw [h_exp]
    have h1 : 2 * ε' * dotProd v u + ε' ^ 2 * euclideanSq u < 0 := by
      have : ε' * (2 * dotProd v u + ε' * euclideanSq u) < 0 := by
        apply mul_neg_of_pos_of_neg hε'_pos
        have h_le : ε' * euclideanSq u ≤ ε * euclideanSq u := mul_le_mul_of_nonneg_right hε'_le_ε hu_nonneg
        have h_eps_val : ε * euclideanSq u < - dotProd v u := by
          dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
          nlinarith [show 0 < - dotProd v u by linarith]
        linarith
      linarith
    linarith
  have h_le := h_min y hy_mem
  linarith

lemma exists_erase_mem_convexHull_of_isMinOn {d : ℕ} {T : Finset (Fin d → ℝ)} {q p : Fin d → ℝ}
    (hq : q ∈ convexHull ℝ (T : Set (Fin d → ℝ)))
    (h_min : ∀ x ∈ convexHull ℝ (T : Set (Fin d → ℝ)), euclideanSq (q - p) ≤ euclideanSq (x - p))
    (h_aff : AffineIndependent ℝ ((↑) : T → (Fin d → ℝ)))
    (h_card : T.card = d + 1)
    (hne : q ≠ p) :
    ∃ s ∈ T, q ∈ convexHull ℝ ((T.erase s : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  obtain ⟨w, hw_nonneg, hw_sum, hq_cm⟩ := Finset.mem_convexHull.mp hq
  have hq_eq : ∑ y ∈ T, w y • y = q := by dsimp [centerMass] at hq_cm; rwa [hw_sum, inv_one, one_smul] at hq_cm
  have h_nonneg_dot : ∀ s ∈ T, 0 ≤ dotProd (q - p) (s - q) := fun s hs ↦ dotProd_sub_nonneg_of_isMinOn hq h_min s hs
  by_cases h_exists_zero : ∃ s ∈ T, w s = 0
  · obtain ⟨s, hs, hw_s⟩ := h_exists_zero
    refine ⟨s, hs, Finset.mem_convexHull.mpr ?_⟩
    have hw'_sum : ∑ y ∈ T.erase s, w y = 1 := by
      have := (Finset.sum_erase_add T w hs).symm
      rwa [hw_s, add_zero, hw_sum, eq_comm] at this
    have hq'_cm : q = (T.erase s).centerMass w id := by
      dsimp [centerMass]
      rw [hw'_sum, inv_one, one_smul]
      have := (Finset.sum_erase_add T (fun y ↦ w y • y) hs).symm
      rwa [hw_s, zero_smul, add_zero, hq_eq] at this
    exact ⟨w, fun y hy ↦ hw_nonneg y (Finset.mem_of_mem_erase hy), hw'_sum, hq'_cm.symm⟩
  · have h_pos_w : ∀ s ∈ T, 0 < w s := fun s hs ↦ lt_of_le_of_ne (hw_nonneg s hs) (fun h ↦ h_exists_zero ⟨s, hs, h.symm⟩)
    have h_dot_zero : ∀ s ∈ T, dotProd (q - p) (s - q) = 0 := by
      intro s hs
      by_contra! h_gt
      have h_term_pos : 0 < w s * dotProd (q - p) (s - q) := mul_pos (h_pos_w s hs) (lt_of_le_of_ne (h_nonneg_dot s hs) h_gt.symm)
      have h_sum_pos : 0 < ∑ y ∈ T, w y * dotProd (q - p) (y - q) :=
        h_term_pos.trans_le (single_le_sum (fun y hy ↦ mul_nonneg (hw_nonneg y hy) (h_nonneg_dot y hy)) hs)
      have h_zero : ∑ y ∈ T, w y * dotProd (q - p) (y - q) = 0 := by
        rw [← dotProd_sum_smul_right, sum_smul_sub_eq_zero hw_sum hq_eq, dotProd_zero_right]
      linarith
    have h_orth : ∀ x ∈ (T : Set (Fin d → ℝ)), ∀ y ∈ (T : Set (Fin d → ℝ)), dotProd (q - p) (x - y) = 0 := by
      intro x hx y hy
      have : x - y = (x - q) - (y - q) := by simp
      rw [this, dotProd_sub_right, h_dot_zero x hx, h_dot_zero y hy, sub_self]
    have h_top : vectorSpan ℝ (T : Set (Fin d → ℝ)) = ⊤ := vectorSpan_eq_top_of_card_eq h_aff h_card
    have h_qp_zero : q - p = 0 := eq_zero_of_dotProd_vectorSpan_top (q - p) h_top h_orth
    exact False.elim (hne (sub_eq_zero.mp h_qp_zero))

-- ============================================================================
-- Section 3: Low-Dimensional Colorful Carathéodory Theorems
-- ============================================================================

/-- **Colorful Carathéodory Theorem in Dimension 0**:
In dimension $0$, the ambient space `Fin 0 → ℝ` consists of a single point $0$.
Any non-empty color class $S_0$ trivially contains the target point $p = 0$. -/
theorem colorful_caratheodory_dim0 (S : Fin 1 → Set (Fin 0 → ℝ)) (p : Fin 0 → ℝ)
    (hp : ∀ i : Fin 1, p ∈ convexHull ℝ (S i)) :
    ∃ f : Fin 1 → Fin 0 → ℝ, IsColorfulChoice S f ∧ p ∈ colorfulSimplex f := by
  have ⟨x, hx⟩ : (S 0).Nonempty := convexHull_nonempty_iff.mp ⟨p, hp 0⟩
  refine ⟨fun _ ↦ x, fun i ↦ by fin_cases i; exact hx, ?_⟩
  rw [Subsingleton.elim p x]
  exact subset_convexHull ℝ _ ⟨0, rfl⟩

/-- **Colorful Carathéodory Theorem in Dimension 1 (Origin Form)**:
Specialization to dimension $d = 1$ centered at the origin. -/
theorem colorful_caratheodory_dim1_origin (S : Fin 2 → Set (Fin 1 → ℝ))
    (h_origin : ∀ i : Fin 2, (0 : Fin 1 → ℝ) ∈ convexHull ℝ (S i)) :
    ∃ f : Fin 2 → Fin 1 → ℝ, IsColorfulChoice S f ∧ (0 : Fin 1 → ℝ) ∈ colorfulSimplex f :=
  colorful_caratheodory_dim1 S 0 h_origin

/-- Helper: If the target point $p$ belongs directly to one of the color classes $S_j$,
a colorful transversal containing $p$ is immediately constructed by selecting $p$ at color $j$
and arbitrary witnesses at all other colors. -/
lemma colorful_caratheodory_of_mem (S : Fin (d + 1) → Set (Fin d → ℝ)) (p : Fin d → ℝ)
    (hp_conv : ∀ i : Fin (d + 1), p ∈ convexHull ℝ (S i))
    (j : Fin (d + 1)) (hp_mem : p ∈ S j) :
    ∃ f : Fin (d + 1) → Fin d → ℝ, IsColorfulChoice S f ∧ p ∈ colorfulSimplex f := by
  have h_nonempty : ∀ i : Fin (d + 1), (S i).Nonempty := fun i ↦ convexHull_nonempty_iff.mp ⟨p, hp_conv i⟩
  choose g hg using h_nonempty
  refine ⟨fun i ↦ if h : i = j then p else g i, fun i ↦ by dsimp; split_ifs with hij <;> [subst hij; skip] <;> [exact hp_mem; exact hg i], ?_⟩
  exact subset_convexHull ℝ _ ⟨j, by simp⟩

-- ============================================================================
-- Section 4: General Dimension Colorful Carathéodory
-- ============================================================================

/-- **Bárány's Colorful Carathéodory Theorem (General Point Form, 1982)**:
Let $S_0, \dots, S_d \subset \mathbb{R}^d$ be $d+1$ sets of points such that a target point
$p \in \mathbb{R}^d$ belongs to the convex hull of each set:
$$p \in \operatorname{conv}(S_i) \quad \text{for all } i \in \{0, 1, \dots, d\}.$$
Then there exists a colorful choice $f$ ($f(i) \in S_i$ for each $i$) such that $p$ lies
in the colorful simplex formed by $f$:
$$p \in \operatorname{conv}(\operatorname{range} f) = \operatorname{conv}(\{f(0), \dots, f(d)\}).$$ -/
theorem colorful_caratheodory_point (S : Fin (d + 1) → Set (Fin d → ℝ)) (p : Fin d → ℝ)
    (hp : ∀ i : Fin (d + 1), p ∈ convexHull ℝ (S i)) :
    ∃ f : Fin (d + 1) → Fin d → ℝ, IsColorfulChoice S f ∧ p ∈ colorfulSimplex f := by
  let F : Fin (d + 1) → Finset (Fin d → ℝ) := fun i ↦ Caratheodory.minCardFinsetOfMemConvexHull (hp i)
  have hF_sub : ∀ i, (F i : Set (Fin d → ℝ)) ⊆ S i := fun i ↦ Caratheodory.minCardFinsetOfMemConvexHull_subseteq (hp i)
  have hF_mem : ∀ i, p ∈ convexHull ℝ (F i : Set (Fin d → ℝ)) := fun i ↦ Caratheodory.mem_minCardFinsetOfMemConvexHull (hp i)
  have hChoice : Nonempty (ColorfulChoice F) :=
    (colorfulChoice_nonempty_iff F).mpr (fun i ↦ Caratheodory.minCardFinsetOfMemConvexHull_nonempty (hp i))
  have hChoice_univ : (Finset.univ : Finset (ColorfulChoice F)).Nonempty := ⟨Classical.choice hChoice, Finset.mem_univ _⟩
  have h_witness : ∀ c : ColorfulChoice F, ∃ q ∈ convexHull ℝ (Set.range c.val),
      ∀ x ∈ convexHull ℝ (Set.range c.val), euclideanSq (q - p) ≤ euclideanSq (x - p) := fun c ↦ by
    have h_cont : Continuous (fun x ↦ euclideanSq (x - p)) := by
      simp only [euclideanSq_eq_sum_sq]
      exact continuous_finsetSum Finset.univ (fun i _ ↦ ((continuous_apply i).sub continuous_const).pow 2)
    exact (Set.finite_range c.val).isCompact_convexHull ℝ |>.exists_isMinOn ⟨c.val 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩ h_cont.continuousOn
  let closest (c : ColorfulChoice F) : Fin d → ℝ := Classical.choose (h_witness c)
  have closest_mem (c : ColorfulChoice F) : closest c ∈ convexHull ℝ (Set.range c.val) := (Classical.choose_spec (h_witness c)).1
  have closest_min (c : ColorfulChoice F) (x : Fin d → ℝ) (hx : x ∈ convexHull ℝ (Set.range c.val)) :
      euclideanSq (closest c - p) ≤ euclideanSq (x - p) := (Classical.choose_spec (h_witness c)).2 x hx
  obtain ⟨best, -, hbest⟩ := Finset.exists_min_image (Finset.univ : Finset (ColorfulChoice F)) (fun c ↦ euclideanSq (closest c - p)) hChoice_univ
  let f_best := best.val
  refine ⟨f_best, fun i ↦ hF_sub i (best.val_mem i), ?_⟩
  dsimp [colorfulSimplex, f_best]
  by_contra h_not_in
  have h_closest_ne_p : closest best ≠ p := fun h_eq ↦ h_not_in (h_eq ▸ closest_mem best)
  have hq_mem := closest_mem best
  have h_unused : ∃ k : Fin (d + 1), closest best ∈ convexHull ℝ (f_best '' (Set.univ \ {k})) := by
    let T := Caratheodory.minCardFinsetOfMemConvexHull hq_mem
    have hT_sub : (T : Set (Fin d → ℝ)) ⊆ Set.range f_best := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hq_mem
    have hT_mem : closest best ∈ convexHull ℝ (T : Set (Fin d → ℝ)) := Caratheodory.mem_minCardFinsetOfMemConvexHull hq_mem
    have h_aff := Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hq_mem
    rcases lt_or_eq_of_le (card_le_of_affineIndependent h_aff) with h_lt | h_eq
    · exact exists_subset_erase_of_mem_convexHull f_best hq_mem (Nat.le_of_lt_succ h_lt)
    · have h_min_T : ∀ x ∈ convexHull ℝ (T : Set (Fin d → ℝ)), euclideanSq (closest best - p) ≤ euclideanSq (x - p) :=
        fun x hx ↦ closest_min best x (convexHull_mono hT_sub hx)
      obtain ⟨s, hs, hq_erase⟩ := exists_erase_mem_convexHull_of_isMinOn hT_mem h_min_T h_aff h_eq h_closest_ne_p
      obtain ⟨m_idx, rfl⟩ := hT_sub hs
      have hs_not_in : f_best m_idx ∉ T.erase (f_best m_idx) := Finset.notMem_erase (f_best m_idx) T
      have h_sub_erase : ((T.erase (f_best m_idx) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ Set.range f_best :=
        (Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hT_sub
      exact exists_subset_erase_of_not_all f_best hq_mem h_sub_erase hq_erase hs_not_in
  obtain ⟨k, hk_erase⟩ := h_unused
  obtain ⟨s, hs, hdot_s⟩ := exists_nonpos_dotProd_of_mem_convexHull (hF_mem k) (closest best - p)
  let replacement := updateColorfulChoice best k s hs
  obtain ⟨y, ε, hε0, hε1, hy_eq, hy_lt⟩ := exists_closer_point_on_segment p (closest best) s h_closest_ne_p hdot_s
  have hy_mem_replacement : y ∈ convexHull ℝ (Set.range replacement.val) := by
    rw [hy_eq, range_updateColorfulChoice]
    exact segment_mem_convexHull_insert s (f_best '' (Set.univ \ {k})) (closest best) hk_erase (le_of_lt hε0) (le_of_lt hε1)
  have h_closest_repl := closest_min replacement y hy_mem_replacement
  have h_best_le := hbest replacement (Finset.mem_univ replacement)
  linarith

/-- **Bárány's Colorful Carathéodory Theorem (Origin Form, 1982)**:
If the origin $0 \in \mathbb{R}^d$ belongs to the convex hull of each of the $d + 1$
color classes $S_i \subset \mathbb{R}^d$, then there exists a colorful choice $f$
such that $0 \in \operatorname{conv}(\operatorname{range} f)$. -/
theorem colorful_caratheodory_origin (S : Fin (d + 1) → Set (Fin d → ℝ))
    (h_origin : ∀ i : Fin (d + 1), (0 : Fin d → ℝ) ∈ convexHull ℝ (S i)) :
    ∃ f : Fin (d + 1) → Fin d → ℝ, IsColorfulChoice S f ∧ (0 : Fin d → ℝ) ∈ colorfulSimplex f :=
  colorful_caratheodory_point S 0 h_origin

/-- **Colorful Carathéodory Theorem in Dimension 2 (Colorful Triangle Theorem)**:
For any three color classes $S_0, S_1, S_2 \subset \mathbb{R}^2$ whose convex hulls all contain $p$,
there exists a colorful transversal $f$ ($f(0) \in S_0, f(1) \in S_1, f(2) \in S_2$)
such that $p \in \operatorname{conv}(\operatorname{range} f)$. -/
theorem colorful_caratheodory_dim2 (S : Fin 3 → Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ)
    (hp : ∀ i : Fin 3, p ∈ convexHull ℝ (S i)) :
    ∃ f : Fin 3 → Fin 2 → ℝ, IsColorfulChoice S f ∧ p ∈ colorfulSimplex f :=
  colorful_caratheodory_point S p hp

/-- Specialization to dimension $d = 2$ centered at the origin. -/
theorem colorful_caratheodory_dim2_origin (S : Fin 3 → Set (Fin 2 → ℝ))
    (h_origin : ∀ i : Fin 3, (0 : Fin 2 → ℝ) ∈ convexHull ℝ (S i)) :
    ∃ f : Fin 3 → Fin 2 → ℝ, IsColorfulChoice S f ∧ (0 : Fin 2 → ℝ) ∈ colorfulSimplex f :=
  colorful_caratheodory_origin S h_origin

-- ============================================================================
-- Section 5: Selection Lemmas and Centerpoints in Dimension 1
-- ============================================================================

#check centerpoint_1d
#check first_selection_lemma_1d
#check colorful_selection_lemma_1d


end ColorfulCaratheodory

end

section

/- Formalization.TverbergsTheorem.Bridge -/

open scoped BigOperators

namespace TverbergsTheorem

/-- Any point in the convex hull of the range of a finite family can be represented
as an authentic convex combination with non-negative weights summing to 1. -/
lemma exists_weights_of_mem_convexHull_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → E) (x : E)
    (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • v i = x) := by
  rw [convexHull_range_eq_exists_affineCombination] at hx
  rcases hx with ⟨s, w, hw0, hw1, haff⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at haff
  let w' : ι → ℝ := fun i ↦ if i ∈ s then w i else 0
  refine ⟨w', fun i ↦ by dsimp [w']; split_ifs with hi <;> [exact hw0 i hi; rfl],
    by dsimp [w']; rw [Finset.sum_ite_mem_eq, hw1],
    by dsimp [w']; simp_rw [ite_smul, zero_smul, Finset.sum_ite_mem_eq, haff]⟩

/-- If a finite family of m + 1 vectors sums to 0, then 0 lies in the convex hull
of its range (witnessed by the center of mass with uniform weights). -/
lemma zero_mem_convexHull_of_sum_zero (m : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E] (z : Fin (m + 1) → E)
    (hz_zero : ∑ k : Fin (m + 1), z k = 0) :
    (0 : E) ∈ convexHull ℝ (Set.range z) := by
  have h_cm : (Finset.univ : Finset (Fin (m + 1))).centerMass (fun _ ↦ (1 : ℝ)) z = 0 := by
    dsimp [Finset.centerMass]; simp [hz_zero]
  rw [← h_cm]
  exact Finset.centerMass_mem_convexHull Finset.univ (fun _ _ ↦ by positivity) (by simp; positivity)
    (fun k _ ↦ Set.mem_range_self k)


end TverbergsTheorem

end

open TverbergsTheorem

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Tverberg's (r − 1)(d + 1) + 1 Intersecting Convex-Hull Partition & Radon's d + 2 Theorem (`summit-tverberg-radon-convex-hull-partition`):
    Every family of N = (r − 1)(d + 1) + 1 points in ℝ^d (for r ≥ 2, d ≥ 1) can be partitioned into r pairwise-disjoint non-empty subsets whose convex hulls share a common intersection point x* ∈ ℝ^d (generalizing Radon's r = 2, d + 2 theorem)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-tverberg-radon-convex-hull-partition/`. -/
def target_conjecture : Prop :=
  ∀ (d r : ℕ) (pts : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ),
    2 ≤ r →
    ∃ (part : Fin ((r - 1) * (d + 1) + 1) → Fin r)
      (w : Fin ((r - 1) * (d + 1) + 1) → ℝ)
      (x_star : Fin d → ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∀ q : Fin r, (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i) = 1) ∧
      (∀ q : Fin r, ∀ j : Fin d,
        (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i * pts i j) = x_star j)


theorem target_theorem : target_conjecture := by
  intro d r pts hr
  let m := r - 1
  let D := (d + 1) * m
  have hm : m + 1 = r := by dsimp [m]; omega
  let e : Fin (D + 1) ≃ Fin ((r - 1) * (d + 1) + 1) :=
    finCongr (by dsimp [D, m]; rw [Nat.mul_comm])
  let x : Fin (D + 1) → Fin d → ℝ := pts ∘ e
  let matToVec : (Fin (d + 1) → Fin m → ℝ) → Fin D → ℝ :=
    fun M t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  have hinj : Function.Injective matToVec := by
    intro A B h
    funext i j
    have ht := congr_fun h (finProdFinEquiv (i,j))
    dsimp [matToVec] at ht
    rwa [Equiv.symm_apply_apply] at ht
  have hzero : matToVec 0 = 0 := rfl
  have hsum (M : Fin (m + 1) → Fin (d + 1) → Fin m → ℝ) :
      matToVec (∑ j, M j) = ∑ j, matToVec (M j) := by
    ext t
    simp [matToVec, Finset.sum_apply]
  have hsmul (a : Fin (D + 1) → ℝ) (M : Fin (D + 1) → Fin (d + 1) → Fin m → ℝ) :
      matToVec (∑ i, a i • M i) = ∑ i, a i • matToVec (M i) := by
    ext t
    simp [matToVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let V : Fin (D + 1) → Set (Fin D → ℝ) :=
    fun i => Set.range (fun k : Fin (m + 1) => matToVec (sarkariaLift m (x i) k))
  have hV (i : Fin (D+1)) : 0 ∈ convexHull ℝ (V i) := by
    apply zero_mem_convexHull_of_sum_zero m
    rw [← hsum, sum_sarkariaLift_zero, hzero]
  obtain ⟨f, hf, hfc⟩ := ColorfulCaratheodory.colorful_caratheodory_origin V hV
  choose k hk using fun i => Set.mem_range.mp (hf i)
  obtain ⟨a, ha, ha1, haf⟩ := exists_weights_of_mem_convexHull_range f 0 hfc
  have hlift : (∑ i, a i • sarkariaLift m (x i) (k i)) = 0 := by
    apply hinj
    rw [hsmul, Finset.sum_congr rfl (fun i _ => by rw [hk i]), haf, hzero]
  let s (q : Fin (m+1)) : Finset (Fin (D+1)) := Finset.univ.filter (fun i => k i = q)
  let u : Fin (d+1) → ℝ := ∑ i ∈ s (Fin.last m), a i • liftAffine (x i)
  have hu (q : Fin (m+1)) : (∑ i ∈ s q, a i • liftAffine (x i)) = u :=
    sarkaria_fiber_all_eq m (D+1) x k a hlift q
  have huweight (q : Fin (m+1)) : (∑ i ∈ s q, a i) = u (Fin.last d) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftAffine_last, mul_one]
      using congr_fun (hu q) (Fin.last d)
  have hscale : (↑(m+1) : ℝ) * u (Fin.last d) = 1 := by
    calc
      _ = ∑ q : Fin (m+1), u (Fin.last d) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ = ∑ q : Fin (m+1), ∑ i ∈ s q, a i :=
        Finset.sum_congr rfl (fun q _ => (huweight q).symm)
      _ = 1 := by dsimp [s]; rw [← sum_fiberwise_univ, ha1]
  let g : Fin (m+1) ≃ Fin r := finCongr hm
  let part := fun i => g (k (e.symm i))
  let w := fun i => (↑(m+1) : ℝ) * a (e.symm i)
  refine ⟨part, w, fun j => (↑(m+1) : ℝ) * u (Fin.castSucc j), ?_, ?_, ?_⟩
  · intro i
    exact mul_nonneg (by positivity) (ha _)
  · intro q
    have hs : (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i) =
        ∑ i ∈ s (g.symm q), (↑(m+1) : ℝ) * a i := by
      simp only [Finset.sum_filter, part, w, s]
      apply Fintype.sum_equiv e.symm
      intro i
      have h : g (k (e.symm i)) = q ↔ k (e.symm i) = g.symm q := (Equiv.eq_symm_apply g).symm
      simp only [h]
    rw [hs, ← Finset.mul_sum, huweight, hscale]
  · intro q j
    have hs : (∑ i ∈ Finset.univ.filter (fun i => part i = q), w i * pts i j) =
        ∑ i ∈ s (g.symm q), (↑(m+1) : ℝ) * (a i * x i j) := by
      simp only [Finset.sum_filter, part, w, s]
      apply Fintype.sum_equiv e.symm
      intro i
      have h : g (k (e.symm i)) = q ↔ k (e.symm i) = g.symm q := (Equiv.eq_symm_apply g).symm
      simp only [h, mul_assoc, x, Function.comp_apply, Equiv.apply_symm_apply]
    rw [hs, ← Finset.mul_sum]
    congr 1
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftAffine_castSucc]
      using congr_fun (hu (g.symm q)) (Fin.castSucc j)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

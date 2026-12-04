import Goldbach.LocalSieve
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
noncomputable section
namespace Goldbach

/-- A finite family of prime supports, closed under taking subsets. -/
def DownwardClosed {ι : Type*} [DecidableEq ι] (S : Finset (Finset ι)) : Prop :=
  ∀ m ∈ S, ∀ d ⊆ m, d ∈ S

/-- Selberg J, indexed by prime supports to avoid an arithmetic reindexing assumption. -/
def selbergJ {ι : Type*} [DecidableEq ι] (S : Finset (Finset ι)) (h : ι → ℝ) : ℝ :=
  ∑ m ∈ S, ∏ p ∈ m, h p

/-- Absolute-weight formula in the finite support model. v(p) = (1-g(p))^(-1). -/
def selbergAbsWeight {ι : Type*} [DecidableEq ι]
    (S : Finset (Finset ι)) (h v : ι → ℝ) (d : Finset ι) : ℝ :=
  (∏ p ∈ d, v p) *
    (∑ m ∈ S, if d ⊆ m then ∏ p ∈ m \ d, h p else 0) / selbergJ S h

/-- Q numerator, with prime-value function w. -/
def selbergQ {ι : Type*} [DecidableEq ι]
    (S : Finset (Finset ι)) (h w : ι → ℝ) : ℝ :=
  ∑ m ∈ S, (∏ p ∈ m, h p) * ∏ p ∈ m, (w p + 1)

/-- The exact local cancellation behind Lemma 2.3. -/
theorem cancellation_local {p ν : ℝ} (hp : p ≠ 0) (hpν : p - ν ≠ 0) :
    (1 / (1 - ν / p)) * ν = (ν / (p - ν)) * p := by
  field_simp
  ring

/-- Multiplicative form of local cancellation for d contained in m. -/
theorem cancellation_product {ι : Type*} [DecidableEq ι]
    (h v ν w : ι → ℝ) (hloc : ∀ p, v p * ν p = h p * w p)
    {d m : Finset ι} (hdm : d ⊆ m) :
    (∏ p ∈ d, v p) * (∏ p ∈ d, ν p) * (∏ p ∈ m \ d, h p) =
      (∏ p ∈ m, h p) * ∏ p ∈ d, w p := by
  rw [← Finset.prod_mul_distrib]
  simp_rw [hloc]
  rw [Finset.prod_mul_distrib]
  have hh : (∏ p ∈ d, h p) * (∏ p ∈ m \ d, h p) = ∏ p ∈ m, h p := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hdm]
  calc
    (∏ p ∈ d, h p) * (∏ p ∈ d, w p) * (∏ p ∈ m \ d, h p) =
        ((∏ p ∈ d, h p) * (∏ p ∈ m \ d, h p)) * ∏ p ∈ d, w p := by ring
    _ = _ := by rw [hh]

/-- Changing the order of the finite divisor sum produces product(p+1). -/
theorem divisor_sum_reindex {ι : Type*} [DecidableEq ι]
    (S : Finset (Finset ι)) (hS : DownwardClosed S) (H : Finset ι → ℝ) (w : ι → ℝ) :
    (∑ d ∈ S, ∑ m ∈ S, if d ⊆ m then H m * ∏ p ∈ d, w p else 0) =
      ∑ m ∈ S, H m * ∏ p ∈ m, (w p + 1) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have he : S.filter (fun d => d ⊆ m) = m.powerset := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hS m hm d h, h⟩⟩
  rw [← Finset.sum_filter, he, ← Finset.mul_sum, ← Finset.prod_add_one]

/-- Natural product cutoffs are downward closed, as required for the cancellation. -/
def sieveSupport (P : Finset ℕ) (W : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun d => (∏ p ∈ d, p) ≤ W)

theorem sieveSupport_downward (P : Finset ℕ) (W : ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) : DownwardClosed (sieveSupport P W) := by
  intro m hm d hdm
  obtain ⟨hmP, hmW⟩ := Finset.mem_filter.mp hm
  have hmP' := Finset.mem_powerset.mp hmP
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (hdm.trans hmP'), ?_⟩
  calc
    (∏ p ∈ d, p) ≤ ∏ p ∈ m, p :=
      Finset.prod_le_prod_of_subset_of_one_le' hdm (fun p hp _ => hP p (hmP' hp))
    _ ≤ W := hmW

/-- Exact finite Selberg weight-decay identity. No analytic estimates are assumed. -/
theorem weight_decay_identity {ι : Type*} [DecidableEq ι]
    (S : Finset (Finset ι)) (hS : DownwardClosed S)
    (h v ν w : ι → ℝ) (hloc : ∀ p, v p * ν p = h p * w p) :
    (∑ d ∈ S, selbergAbsWeight S h v d * ∏ p ∈ d, ν p) =
      selbergQ S h w / selbergJ S h := by
  unfold selbergAbsWeight
  simp_rw [div_mul_eq_mul_div]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  calc
    (∑ d ∈ S, (∏ p ∈ d, v p) *
        (∑ m ∈ S, if d ⊆ m then ∏ p ∈ m \ d, h p else 0) * ∏ p ∈ d, ν p) =
      ∑ d ∈ S, ∑ m ∈ S, if d ⊆ m then
        (∏ p ∈ m, h p) * ∏ p ∈ d, w p else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hdm : d ⊆ m
      · simp only [hdm, if_true]
        calc
          _ = (∏ p ∈ d, v p) * (∏ p ∈ d, ν p) * (∏ p ∈ m \ d, h p) := by ring
          _ = _ := cancellation_product h v ν w hloc hdm
      · simp [hdm]
    _ = selbergQ S h w := divisor_sum_reindex S hS (fun m => ∏ p ∈ m, h p) w

/-- An empty support contributes 1, ensuring the denominator is positive. -/
theorem selbergJ_pos {ι : Type*} [DecidableEq ι]
    (S : Finset (Finset ι)) (h : ι → ℝ) (he : ∅ ∈ S) (hh : ∀ p, 0 ≤ h p) :
    0 < selbergJ S h := by
  have h1 : (1 : ℝ) ≤ selbergJ S h := by
    calc
      1 = ∏ p ∈ (∅ : Finset ι), h p := by simp
      _ ≤ selbergJ S h := Finset.single_le_sum (f := fun m : Finset ι => ∏ p ∈ m, h p)
        (fun m _ => Finset.prod_nonneg (fun p _ => hh p)) he
  linarith

def selbergSignedWeight {ι : Type*} [DecidableEq ι]
    (S : Finset (Finset ι)) (h v : ι → ℝ) (d : Finset ι) : ℝ :=
  (-1) ^ d.card * selbergAbsWeight S h v d

theorem selbergAbsWeight_nonneg {ι : Type*} [DecidableEq ι]
    (S : Finset (Finset ι)) (h v : ι → ℝ)
    (hh : ∀ p, 0 ≤ h p) (hv : ∀ p, 0 ≤ v p) (d : Finset ι) :
    0 ≤ selbergAbsWeight S h v d := by
  unfold selbergAbsWeight selbergJ
  apply div_nonneg
  · apply mul_nonneg
    · exact Finset.prod_nonneg (fun p _ => hv p)
    · apply Finset.sum_nonneg
      intro m hm
      split_ifs
      · exact Finset.prod_nonneg (fun p _ => hh p)
      · exact le_rfl
  · exact Finset.sum_nonneg (fun m _ => Finset.prod_nonneg (fun p _ => hh p))

theorem abs_selbergSignedWeight {ι : Type*} [DecidableEq ι]
    (S : Finset (Finset ι)) (h v : ι → ℝ)
    (hh : ∀ p, 0 ≤ h p) (hv : ∀ p, 0 ≤ v p) (d : Finset ι) :
    |selbergSignedWeight S h v d| = selbergAbsWeight S h v d := by
  simp only [selbergSignedWeight, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (selbergAbsWeight_nonneg S h v hh hv d)]

/-- Exact absolute-weight identity, including the Möbius sign on squarefree supports. -/
theorem signed_weight_decay_identity {ι : Type*} [DecidableEq ι]
    (S : Finset (Finset ι)) (hS : DownwardClosed S)
    (h v ν w : ι → ℝ) (hh : ∀ p, 0 ≤ h p) (hv : ∀ p, 0 ≤ v p)
    (hloc : ∀ p, v p * ν p = h p * w p) :
    (∑ d ∈ S, |selbergSignedWeight S h v d| * ∏ p ∈ d, ν p) =
      selbergQ S h w / selbergJ S h := by
  simp_rw [abs_selbergSignedWeight S h v hh hv]
  exact weight_decay_identity S hS h v ν w hloc

/-- Abstract finite Rankin tail inequality, ready for exponential/product bounds. -/
theorem finite_rankin_tail {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) (hTS : T ⊆ S) (a weight : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hw : ∀ i ∈ S, 0 ≤ weight i)
    (ht : ∀ i ∈ T, 1 ≤ weight i) :
    (∑ i ∈ T, a i) ≤ ∑ i ∈ S, a i * weight i := by
  calc
    (∑ i ∈ T, a i) ≤ ∑ i ∈ T, a i * weight i := by
      apply Finset.sum_le_sum
      intro i hi
      exact le_mul_of_one_le_right (ha i (hTS hi)) (ht i hi)
    _ ≤ ∑ i ∈ S, a i * weight i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTS
      intro i hi _
      exact mul_nonneg (ha i hi) (hw i hi)

/-- A positive finite weighted functional has a positive summand. -/
theorem positive_weighted_witness {ι : Type*} (S : Finset ι) (score weight : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ weight i) (hpos : 0 < ∑ i ∈ S, score i * weight i) :
    ∃ i ∈ S, 0 < score i := by
  by_contra hn
  push_neg at hn
  have hnon : (∑ i ∈ S, score i * weight i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    exact mul_nonpos_of_nonpos_of_nonneg (hn i hi) (hw i hi)
  linarith

end Goldbach

import Goldbach.SupportRemoval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact finite inclusion-exclusion for squarefree supports. No approximation
is made by allowing the removed primes to occur again in the cofactor. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

/-- Alternating subset weights are the exact indicator of an empty support. -/
theorem alternating_powerset (S : Finset ℕ) :
    (∑ d ∈ S.powerset, (-1 : ℝ)^d.card) = if S=∅ then 1 else 0 := by
  have h := Finset.prod_add_one (s := S) (f := fun _ : ℕ => (-1 : ℝ))
  simp only [Finset.prod_const] at h
  rw [← h]
  by_cases hS : S=∅
  · simp [hS]
  · simp [hS, Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)]

theorem subset_indicator (B m : Finset ℕ) :
    (∑ d ∈ B.powerset, if d ⊆ m then (-1 : ℝ)^d.card else 0) =
      if Disjoint B m then 1 else 0 := by
  have hf : B.powerset.filter (fun d => d ⊆ m) = (B ∩ m).powerset := by
    ext d
    simp [Finset.subset_inter_iff]
  rw [← Finset.sum_filter, hf, alternating_powerset]
  simp only [← Finset.disjoint_iff_inter_eq_empty]

def containingMass (P d : Finset ℕ) (F : Finset ℕ → ℝ) : ℝ :=
  ∑ m ∈ P.powerset, if d ⊆ m then F m else 0

/-- Exact weighted inclusion-exclusion, before multiplicative reindexing. -/
theorem avoiding_sum_identity (P B : Finset ℕ) (F : Finset ℕ → ℝ) :
    (∑ m ∈ (P \ B).powerset, F m) =
      ∑ d ∈ B.powerset, (-1 : ℝ)^d.card * containingMass P d F := by
  unfold containingMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he : ∀ m : Finset ℕ,
      (∑ d ∈ B.powerset, (-1 : ℝ)^d.card * (if d ⊆ m then F m else 0)) =
      if Disjoint B m then F m else 0 := by
    intro m
    calc
      _ = (∑ d ∈ B.powerset, if d ⊆ m then (-1 : ℝ)^d.card else 0) * F m := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d hd
        split_ifs <;> ring
      _ = _ := by rw [subset_indicator]; split_ifs <;> ring
  simp_rw [he]
  have hf : P.powerset.filter (fun m => Disjoint B m) = (P \ B).powerset := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    rw [disjoint_comm]
  rw [← Finset.sum_filter, hf]


/-- Supersets of d correspond bijectively to cofactors disjoint from d. -/
theorem containingMass_reindex {P d : Finset ℕ} (hd : d ⊆ P)
    (F : Finset ℕ → ℝ) :
    containingMass P d F = ∑ e ∈ (P \ d).powerset, F (d ∪ e) := by
  unfold containingMass
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun e _ => d ∪ e)
  · intro e he
    have heP := Finset.mem_powerset.mp he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
    exact Finset.union_subset hd (heP.trans Finset.sdiff_subset)
  · intro e he f hf hef
    have heP := Finset.mem_powerset.mp he
    have hfP := Finset.mem_powerset.mp hf
    ext x
    have h := Finset.ext_iff.mp hef x
    simp only [Finset.mem_union] at h
    have heD : x ∈ e → x ∉ d := fun hx => (Finset.mem_sdiff.mp (heP hx)).2
    have hfD : x ∈ f → x ∉ d := fun hx => (Finset.mem_sdiff.mp (hfP hx)).2
    aesop
  · intro m hm
    obtain ⟨hmP, hdm⟩ := Finset.mem_filter.mp hm
    refine ⟨m \ d, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hdm⟩
    exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hmP) (Finset.Subset.refl _)
  · intro e he
    rfl

/-- Factorization retains P\d, the necessary exclusion of every removed prime. -/
theorem containingMass_factor {P d : Finset ℕ} (hd : d ⊆ P)
    (hp : ∀ p ∈ P, 0 < p) (h : ℕ → ℝ) (W : ℝ) :
    containingMass P d (fun m => if (∏ p ∈ m, (p : ℝ)) ≤ W then ∏ p ∈ m, h p else 0) =
      (∏ p ∈ d, h p) * supportSum (P \ d) h (W/(∏ p ∈ d, (p : ℝ))) := by
  rw [containingMass_reindex hd]
  unfold supportSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have heD := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp he)).2
  rw [Finset.prod_union heD.symm, Finset.prod_union heD.symm]
  have hpos : (0 : ℝ) < ∏ p ∈ d, (p : ℝ) :=
    Finset.prod_pos (fun p hpd => by exact_mod_cast hp p (hd hpd))
  have heq : (∏ p ∈ d, (p : ℝ)) * (∏ p ∈ e, (p : ℝ)) ≤ W ↔
      (∏ p ∈ e, (p : ℝ)) ≤ W/(∏ p ∈ d, (p : ℝ)) := by
    rw [le_div_iff₀ hpos, mul_comm]
  simp only [heq]
  split_ifs <;> simp

/-- Exact finite-depth inclusion-exclusion with the correct cofactor restriction. -/
theorem support_inclusion_exclusion {P B : Finset ℕ} (hB : B ⊆ P)
    (hp : ∀ p ∈ P, 0 < p) (h : ℕ → ℝ) (W : ℝ) :
    supportSum (P \ B) h W =
      ∑ d ∈ B.powerset, (-1 : ℝ)^d.card * (∏ p ∈ d, h p) *
        supportSum (P \ d) h (W/(∏ p ∈ d, (p : ℝ))) := by
  rw [supportSum, avoiding_sum_identity P B]
  apply Finset.sum_congr rfl
  intro d hd
  rw [containingMass_factor ((Finset.mem_powerset.mp hd).trans hB) hp]
  ring


/-- No positive squarefree product has size below one. -/
theorem supportSum_eq_zero_of_lt_one {P : Finset ℕ} (hp : ∀ p ∈ P, 1 ≤ p)
    (h : ℕ → ℝ) {W : ℝ} (hW : W < 1) : supportSum P h W = 0 := by
  unfold supportSum
  apply Finset.sum_eq_zero
  intro d hd
  have hdP := Finset.mem_powerset.mp hd
  have hprod : (1 : ℝ) ≤ ∏ p ∈ d, (p : ℝ) := by
    calc
      (1 : ℝ) = ∏ p ∈ d, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ d, (p : ℝ) := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun p hpd => by exact_mod_cast hp p (hdP hpd))
  exact if_neg (by linarith)

/-- Any removed support with more than R primes exceeds the cutoff. -/
theorem cofactor_zero_of_large_card {P B d : Finset ℕ} {R : ℕ} {z W : ℝ}
    (hp : ∀ p ∈ P, 1 ≤ p) (hd : d ⊆ B) (hz : 1 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^(R+1)) (hcard : R < d.card)
    (h : ℕ → ℝ) : supportSum (P \ d) h (W/(∏ p ∈ d, (p : ℝ))) = 0 := by
  have hz0 : 0 ≤ z := by linarith
  have hprod : z^d.card ≤ ∏ p ∈ d, (p : ℝ) := by
    calc
      z^d.card = ∏ p ∈ d, z := by simp
      _ ≤ ∏ p ∈ d, (p : ℝ) := Finset.prod_le_prod (fun _ _ => hz0) (fun p hp' => hBz p (hd hp'))
  have hpow : z^(R+1) ≤ z^d.card := pow_le_pow_right₀ hz (by omega)
  have hpos : (0 : ℝ) < ∏ p ∈ d, (p : ℝ) :=
    lt_of_lt_of_le (pow_pos (by linarith : 0 < z) _) hprod
  apply supportSum_eq_zero_of_lt_one (fun p hp' => hp p (Finset.mem_sdiff.mp hp').1)
  apply (div_lt_one hpos).mpr
  exact hcut.trans_le (hpow.trans hprod)

/-- The exact sum terminates at depth R under the explicit product cutoff.
No unproved convergence, analytic continuation, or asymptotic estimate is used. -/
theorem support_inclusion_exclusion_depth {P B : Finset ℕ} {R : ℕ} {z W : ℝ}
    (hB : B ⊆ P) (hp : ∀ p ∈ P, 1 ≤ p) (hz : 1 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^(R+1)) (h : ℕ → ℝ) :
    supportSum (P \ B) h W =
      ∑ d ∈ B.powerset.filter (fun d => d.card ≤ R),
        (-1 : ℝ)^d.card * (∏ p ∈ d, h p) *
          supportSum (P \ d) h (W/(∏ p ∈ d, (p : ℝ))) := by
  rw [support_inclusion_exclusion hB (fun p hp' => lt_of_lt_of_le Nat.zero_lt_one (hp p hp'))]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hc : d.card ≤ R
  · rw [if_pos hc]
  · rw [if_neg hc, cofactor_zero_of_large_card hp (Finset.mem_powerset.mp hd) hz hBz hcut (by omega)]
    ring

end LogDP
end Goldbach

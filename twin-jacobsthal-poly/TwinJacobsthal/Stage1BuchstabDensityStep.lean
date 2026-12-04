import TwinJacobsthal.Stage1DensityEndpointAbel
import TwinJacobsthal.Overnight21WeakLower
import TwinJacobsthal.Pass139SweepBudget

namespace TwinJacobsthal.Stage1

open Pass126 Pass127 Pass128 Pass139
open scoped BigOperators
noncomputable section

/-- A step with its anchor and all prime children charged to one
normalized sieve-density measure. -/
theorem stratum_weighted_prime_budget {z : ℝ} (cut : ℕ → ℝ) (w lo hi : ℕ → ℚ)
    (n : ℕ) (boundary cap : ℚ) (f : ℕ → ℝ) (h0 : cut 0 = z)
    (hcut : ∀ k ≤ n, 5 ≤ cut (k+1) ∧ cut (k+1) ≤ cut k)
    (hlo : ∀ k < n+1, (lo (k+1):ℝ) ≤ sieveV (cut (k+1))/sieveV z)
    (hhi : ∀ k < n+1, sieveV (cut (k+1))/sieveV z ≤ (hi (k+1):ℝ))
    (hf : ∀ k ≤ n, ∀ p ∈ primeBin (cut (k+1)) (cut k),
      f p ≤ (w k:ℝ)*((2/(p:ℝ))*(sieveV p/sieveV z)))
    (hcap : densityEndpointBudget w lo hi n boundary 1 ≤ cap) :
    (∑ p ∈ primeBin (cut (n+1)) z, f p) +
      (boundary:ℝ)*(sieveV (cut (n+1))/sieveV z) ≤ (cap:ℝ) := by
  have hp := prime_bin_sum_partition cut (n+1) (fun k hk => (hcut k (by omega)).2) f
  rw [h0] at hp
  rw [hp]
  apply le_trans _ (stratum_sieve_density_budget cut w lo hi n boundary cap h0 hcut hlo hhi hcap)
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro k hk
  unfold densityBinMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun p hp => hf k (by have := Finset.mem_range.mp hk; omega) p hp)

private theorem reaches_root {z : ℝ} (cut : ℕ → ℝ) (n : ℕ)
    (h0 : cut 0 = z) (hcut : ∀ k ≤ n, cut (k+1) ≤ cut k) : cut (n+1) ≤ z := by
  have h (m : ℕ) (hm : m ≤ n+1) : cut m ≤ z := by
    induction m with
    | zero => exact h0.le
    | succ m ih => exact (hcut m (by omega)).trans (ih (by omega))
  exact h (n+1) le_rfl

def stratumMainFactor (z : ℝ) (w : Finset ℕ → ℚ) : ℝ :=
  (sieveMain (strictSievePrimes z) w (fun p => 2/(p:ℚ)):ℝ)/sieveV z

/-- Positive values represent a loss from the lower side and an excess
from the upper side. -/
def stratumMainDebit (upper : Bool) (z : ℝ) (w : Finset ℕ → ℚ) : ℝ :=
  if upper then stratumMainFactor z w-1 else 1-stratumMainFactor z w

/-- A checked rational density cap bounds a signed Buchstab step. An upper
step may use an identically zero function at a lower child. -/
theorem stratum_buchstab_main {z : ℝ} (cut : ℕ → ℝ) (n : ℕ) (upper : Bool)
    (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (w lo hi : ℕ → ℚ) (boundary cap : ℚ) (h0 : cut 0 = z)
    (hcut : ∀ k ≤ n, 5 ≤ cut (k+1) ∧ cut (k+1) ≤ cut k)
    (hlo : ∀ k < n+1, (lo (k+1):ℝ) ≤ sieveV (cut (k+1))/sieveV z)
    (hhi : ∀ k < n+1, sieveV (cut (k+1))/sieveV z ≤ (hi (k+1):ℝ))
    (hA : stratumMainDebit upper (cut (n+1)) anchor ≤ (boundary:ℝ))
    (hC : ∀ k ≤ n, ∀ p ∈ primeBin (cut (k+1)) (cut k),
      stratumMainDebit (!upper) (p:ℝ) (child p) ≤ (w k:ℝ))
    (hcap : densityEndpointBudget w lo hi n boundary 1 ≤ cap) :
    stratumMainDebit upper z (primeChain (cut (n+1)) z anchor child) ≤ (cap:ℝ) := by
  let a := cut (n+1)
  have ha : 5 ≤ a := (hcut n le_rfl).1
  have haz : a ≤ z := reaches_root cut n h0 (fun k hk => (hcut k hk).2)
  have hC' (k p : ℕ) (hk : k ≤ n) (hp : p ∈ primeBin (cut (k+1)) (cut k)) :
      ((2/(p:ℝ))*(sieveV p/sieveV z))*stratumMainDebit (!upper) (p:ℝ) (child p) ≤
        (w k:ℝ)*((2/(p:ℝ))*(sieveV p/sieveV z)) := by
    rw [mul_comm ((w k:ℚ):ℝ)]
    exact mul_le_mul_of_nonneg_left (hC k hk p hp)
      (mul_nonneg (by positivity) (div_nonneg (sieveV_pos _).le (sieveV_pos _).le))
  have hB := stratum_weighted_prime_budget cut w lo hi n boundary cap
    (fun p => ((2/(p:ℝ))*(sieveV p/sieveV z))*stratumMainDebit (!upper) (p:ℝ) (child p))
    h0 hcut hlo hhi (fun k hk p hp => hC' k p hk hp) hcap
  have hA' := mul_le_mul_of_nonneg_right hA (div_nonneg (sieveV_pos a).le (sieveV_pos z).le)
  cases upper
  · have hd := primeChain_lower_centered ha haz anchor child
    simp only [stratumMainDebit,stratumMainFactor, Bool.not_false, if_true, Bool.false_eq_true, if_false] at hA' hB ⊢
    rw [hd]
    dsimp only [a] at hd
    linarith only [hB,hA',show (sieveV a/sieveV z)*(1-stratumMainFactor a anchor) =
      (1-stratumMainFactor a anchor)*(sieveV a/sieveV z) by ring]
  · have hd := primeChain_upper_centered ha haz anchor child
    simp only [stratumMainDebit,stratumMainFactor, Bool.not_true, if_true, Bool.false_eq_true, if_false] at hA' hB ⊢
    rw [hd]
    linarith only [hB,hA',show (sieveV a/sieveV z)*(stratumMainFactor a anchor-1) =
      (stratumMainFactor a anchor-1)*(sieveV a/sieveV z) by ring]

/-- Propagate a full divisor norm with relative budgets on the anchor and
children, using the same signed endpoint certificate as the main term. -/
theorem stratum_buchstab_full_norm {z level : ℝ} (hlevel : 0 < level)
    (cut : ℕ → ℝ) (n : ℕ) (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (w lo hi : ℕ → ℚ) (boundary cap : ℚ) (h0 : cut 0 = z)
    (hcut : ∀ k ≤ n, 5 ≤ cut (k+1) ∧ cut (k+1) ≤ cut k)
    (hlo : ∀ k < n+1, (lo (k+1):ℝ) ≤ sieveV (cut (k+1))/sieveV z)
    (hhi : ∀ k < n+1, sieveV (cut (k+1))/sieveV z ≤ (hi (k+1):ℝ))
    (hA : fullNorm (cut (n+1)) anchor ≤ (boundary:ℝ)*level*sieveV (cut (n+1)))
    (hC : ∀ k ≤ n, ∀ p ∈ primeBin (cut (k+1)) (cut k),
      fullNorm (p:ℝ) (child p) ≤ (w k:ℝ)*(level/(p:ℝ))*sieveV p)
    (hcap : densityEndpointBudget w lo hi n boundary 1 ≤ cap) :
    fullNorm z (primeChain (cut (n+1)) z anchor child) ≤ (cap:ℝ)*level*sieveV z := by
  let a := cut (n+1)
  let S := level*sieveV z
  have hS : 0 < S := mul_pos hlevel (sieveV_pos z)
  have ha : 5 ≤ a := (hcut n le_rfl).1
  have haz : a ≤ z := reaches_root cut n h0 (fun k hk => (hcut k hk).2)
  have hCn (k p : ℕ) (hk : k ≤ n) (hp : p ∈ primeBin (cut (k+1)) (cut k)) :
      2*fullNorm (p:ℝ) (child p)/S ≤ (w k:ℝ)*((2/(p:ℝ))*(sieveV p/sieveV z)) := by
    apply (div_le_iff₀ hS).mpr
    have hh := mul_le_mul_of_nonneg_left (hC k hk p hp) (by norm_num : (0:ℝ) ≤ 2)
    refine hh.trans_eq ?_
    unfold S
    have hpn : (p:ℝ) ≠ 0 := by exact_mod_cast (mem_primeBin.mp hp).1.ne_zero
    field_simp [(sieveV_pos z).ne',hpn]
    <;> ring
  have hB := stratum_weighted_prime_budget cut w lo hi n boundary cap
    (fun p => 2*fullNorm (p:ℝ) (child p)/S) h0 hcut hlo hhi (fun k hk p hp => hCn k p hk hp) hcap
  have hAn : fullNorm a anchor / S ≤ (boundary:ℝ)*(sieveV a/sieveV z) := by
    apply (div_le_iff₀ hS).mpr
    refine hA.trans_eq ?_
    unfold S a
    field_simp [(sieveV_pos z).ne']
    <;> ring
  have hn : fullNorm z (primeChain a z anchor child)/S ≤ (cap:ℝ) := by
    rw [full_primeChain_norm ha haz,add_div,Finset.sum_div]
    linarith only [hB,hAn]
  exact ((div_le_iff₀ hS).mp hn).trans_eq (by unfold S; ring)


private theorem mem_prime_bin_descending {p n : ℕ} (cut : ℕ → ℝ)
    (hcut : ∀ k < n, cut (k+1) ≤ cut k) (hp : p ∈ primeBin (cut n) (cut 0)) :
    ∃ k < n, p ∈ primeBin (cut (k+1)) (cut k) := by
  induction n with
  | zero =>
    have h := mem_primeBin.mp hp
    exact (not_lt_of_ge h.2.1 h.2.2).elim
  | succ n ih =>
    have hmono : ∀ m ≤ n+1, cut m ≤ cut 0 := by
      intro m hm
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact (hcut m (by omega)).trans (ih (by omega))
    rw [primeBin_split (hcut n (Nat.lt_succ_self n)) (hmono n (by omega))] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ⟨n, Nat.lt_succ_self n, hp⟩
    · obtain ⟨k,hk,hm⟩ := ih (fun k hk => hcut k (by omega)) hp
      exact ⟨k,Nat.lt_trans hk (Nat.lt_succ_self n),hm⟩

/-- Signed sweep with checked main and full-norm budgets. A lower child
of an upper sweep may carry the identically zero weights. -/
theorem stratum_buchstab_signed_step {z level : ℝ} (hlevel : 0 < level)
    (cut : ℕ → ℝ) (n : ℕ) (upper : Bool)
    (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (main norm lo hi : ℕ → ℚ) (mainBoundary normBoundary mainCap normCap : ℚ)
    (h0 : cut 0 = z) (hcut : ∀ k ≤ n, 5 ≤ cut (k+1) ∧ cut (k+1) ≤ cut k)
    (hlo : ∀ k < n+1, (lo (k+1):ℝ) ≤ sieveV (cut (k+1))/sieveV z)
    (hhi : ∀ k < n+1, sieveV (cut (k+1))/sieveV z ≤ (hi (k+1):ℝ))
    (hAnchorSign : if upper then SieveUpper (strictSievePrimes (cut (n+1))) anchor
      else SieveLower (strictSievePrimes (cut (n+1))) anchor)
    (hChildSign : ∀ k ≤ n, ∀ p ∈ primeBin (cut (k+1)) (cut k),
      if upper then Overnight13.SieveLowerOrZero (strictSievePrimes (p:ℝ)) (child p)
      else SieveUpper (strictSievePrimes (p:ℝ)) (child p))
    (hAnchorMain : stratumMainDebit upper (cut (n+1)) anchor ≤ (mainBoundary:ℝ))
    (hChildMain : ∀ k ≤ n, ∀ p ∈ primeBin (cut (k+1)) (cut k),
      stratumMainDebit (!upper) (p:ℝ) (child p) ≤ (main k:ℝ))
    (hAnchorNorm : fullNorm (cut (n+1)) anchor ≤ (normBoundary:ℝ)*level*sieveV (cut (n+1)))
    (hChildNorm : ∀ k ≤ n, ∀ p ∈ primeBin (cut (k+1)) (cut k),
      fullNorm (p:ℝ) (child p) ≤ (norm k:ℝ)*(level/(p:ℝ))*sieveV p)
    (hmain : densityEndpointBudget main lo hi n mainBoundary 1 ≤ mainCap)
    (hnorm : densityEndpointBudget norm lo hi n normBoundary 1 ≤ normCap) :
    let result := primeChain (cut (n+1)) z anchor child
    (if upper then SieveUpper (strictSievePrimes z) result
      else SieveLower (strictSievePrimes z) result) ∧
      stratumMainDebit upper z result ≤ (mainCap:ℝ) ∧
      fullNorm z result ≤ (normCap:ℝ)*level*sieveV z := by
  dsimp only
  refine ⟨?_, stratum_buchstab_main cut n upper anchor child main lo hi mainBoundary mainCap
    h0 hcut hlo hhi hAnchorMain hChildMain hmain,
    stratum_buchstab_full_norm hlevel cut n anchor child norm lo hi normBoundary normCap
      h0 hcut hlo hhi hAnchorNorm hChildNorm hnorm⟩
  have ha : 5 ≤ cut (n+1) := (hcut n le_rfl).1
  have haz := reaches_root cut n h0 (fun k hk => (hcut k hk).2)
  have hc (p : ℕ) (hp : p ∈ primeBin (cut (n+1)) z) :
      if upper then Overnight13.SieveLowerOrZero (strictSievePrimes (p:ℝ)) (child p)
      else SieveUpper (strictSievePrimes (p:ℝ)) (child p) := by
    rw [← h0] at hp
    obtain ⟨k,hk,hm⟩ := mem_prime_bin_descending cut (fun k hk => (hcut k (by omega)).2) hp
    exact hChildSign k (Nat.lt_succ_iff.mp hk) p hm
  cases upper
  · exact primeChain_lower ha haz _ _ hAnchorSign hc
  · exact Overnight13.prime_chain_upper_with_zero ha haz _ _ hAnchorSign hc

end
end TwinJacobsthal.Stage1

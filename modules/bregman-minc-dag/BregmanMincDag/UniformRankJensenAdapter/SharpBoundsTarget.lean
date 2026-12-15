import BregmanMincDag.Specs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace BregmanMincDag.UniformRankJensenAdapter
open BregmanMincDag.Specs

private def rank {n : ℕ} (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (s.filter fun j => p i ≤ p j).card

private theorem rank_pos {n : ℕ} {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s)
    (p : Equiv.Perm (Fin n)) : 0 < rank s p i :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, le_rfl⟩⟩

private theorem prod_ranks {n : ℕ} (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) :
    (∏ i ∈ s, rank s p i) = s.card.factorial := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have hp := hs.image p
      obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image p) hp)
      have hmin (j : Fin n) (hj : j ∈ s) : p i ≤ p j :=
        hei.symm ▸ Finset.min'_le (s.image p) (p j) (Finset.mem_image_of_mem p hj)
      have hi_rank : rank s p i = s.card := by
        unfold rank
        rw [Finset.filter_true_of_mem (fun j hj => hmin j hj)]
      have hrest (j : Fin n) (hj : j ∈ s.erase i) : rank s p j = rank (s.erase i) p j := by
        obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
        have hji : ¬ p j ≤ p i := not_le_of_gt (lt_of_le_of_ne (hmin j hjs) (fun h => hne (p.injective h.symm)))
        unfold rank
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨⟨fun hki => hji (hki ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
      calc
        _ = rank s p i * ∏ j ∈ s.erase i, rank s p j :=
          (Finset.mul_prod_erase _ _ hi).symm
        _ = s.card * ∏ j ∈ s.erase i, rank (s.erase i) p j := by
          rw [hi_rank]
          congr 1
          exact Finset.prod_congr rfl hrest
        _ = s.card * (s.erase i).card.factorial := by rw [ih _ (Finset.erase_ssubset hi)]
        _ = _ := by
          nth_rw 2 [← Finset.card_erase_add_one hi]
          rw [Nat.factorial_succ]
          congr 1
          exact (Finset.card_erase_add_one hi).symm
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private theorem rank_swap {n : ℕ} {s : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ s) (hj : j ∈ s) (p : Equiv.Perm (Fin n)) :
    rank s ((Equiv.swap i j).trans p) i = rank s p j := by
  classical
  let e := Equiv.swap i j
  have he (k : Fin n) : e k ∈ s ↔ k ∈ s := by
    by_cases hki : k = i
    · subst k
      simp [e, hi, hj]
    by_cases hkj : k = j
    · subst k
      simp [e, hi, hj]
    · simp [e, Equiv.swap_apply_of_ne_of_ne hki hkj]
  unfold rank
  apply Finset.card_bij (fun k _ => e k)
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨(he k).mpr hk.1, ?_⟩
    simpa [e] using hk.2
  · intro a _ b _ hab
    exact e.injective hab
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    refine ⟨e k, Finset.mem_filter.mpr ⟨(he k).mpr hk'.1, ?_⟩, by simp [e]⟩
    simpa [e] using hk'.2

private theorem sum_log_rank_swap {n : ℕ} {s : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ s) (hj : j ∈ s) :
    (∑ π : Equiv.Perm (Fin n), Real.log (rank s π.symm i : ℝ)) =
      ∑ π : Equiv.Perm (Fin n), Real.log (rank s π.symm j : ℝ) := by
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := {
    toFun := fun π => π.trans (Equiv.swap i j)
    invFun := fun π => π.trans (Equiv.swap i j)
    left_inv := fun π => by apply Equiv.ext; intro k; simp
    right_inv := fun π => by apply Equiv.ext; intro k; simp }
  apply Fintype.sum_equiv e.symm
  intro π
  have h := rank_swap hi hj π.symm
  change Real.log (rank s π.symm i : ℝ) = Real.log (rank s ((Equiv.swap i j).trans π.symm) j : ℝ)
  have h' := rank_swap hj hi π.symm
  rw [Equiv.swap_comm j i] at h'
  rw [h']

private theorem log_rank_mean {n : ℕ} {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    (n.factorial : ℝ)⁻¹ * (∑ π : Equiv.Perm (Fin n), Real.log (rank s π.symm i : ℝ)) =
      (s.card : ℝ)⁻¹ * Real.log (s.card.factorial : ℝ) := by
  have hsum : (s.card : ℝ) * (∑ π : Equiv.Perm (Fin n), Real.log (rank s π.symm i : ℝ)) =
      (n.factorial : ℝ) * Real.log (s.card.factorial : ℝ) := by
    calc
      _ = ∑ j ∈ s, ∑ π : Equiv.Perm (Fin n), Real.log (rank s π.symm j : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl (fun j hj => sum_log_rank_swap hi hj)
      _ = ∑ π : Equiv.Perm (Fin n), ∑ j ∈ s, Real.log (rank s π.symm j : ℝ) := Finset.sum_comm
      _ = _ := by
        have hlog (π : Equiv.Perm (Fin n)) :
            (∑ j ∈ s, Real.log (rank s π.symm j : ℝ)) = Real.log (s.card.factorial : ℝ) := by
          rw [← Real.log_prod (fun j hj => by exact_mod_cast (rank_pos hj π.symm).ne'),
            ← Nat.cast_prod, prod_ranks]
        simp [hlog, Finset.sum_const, nsmul_eq_mul, Fintype.card_perm]
  have hs : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp [hs, hn]
  linarith

private def neighbors {n : ℕ} (A : Fin n → Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => A i (σ j) = 1

private theorem card_neighbors {n : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsZeroOneMatrix n A)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : (neighbors A σ i).card = ∑ j : Fin n, A i j := by
  have hsum := Fintype.sum_equiv σ (fun j => A i (σ j)) (A i) (fun _ => rfl)
  rw [← hsum]
  simp only [neighbors, Finset.card_filter]
  exact Finset.sum_congr rfl (fun j _ => by rcases hA i (σ j) with h | h <;> simp [h])

private theorem avail_rank {n : ℕ} (A : Fin n → Fin n → ℕ) (σ π : Equiv.Perm (Fin n)) (i : Fin n) :
    availDeg A σ π i = rank (neighbors A σ i) π.symm i := by
  unfold availDeg rank
  apply Finset.card_bij (fun j _ => σ.symm j)
  · intro j hj
    simpa [neighbors, Finset.mem_filter] using hj
  · intro j _ k _ he
    exact σ.symm.injective he
  · intro j hj
    refine ⟨σ j, ?_, by simp⟩
    simpa [neighbors, Finset.mem_filter] using hj

set_option maxHeartbeats 1800000 in
theorem uniform_rank_jensen_ok : UniformRankJensenAdapterSpec := by
  classical
  unfold UniformRankJensenAdapterSpec
  intro n A _ hA hrows σ hσ
  let d (i : Fin n) : ℕ := ∑ j : Fin n, A i j
  let w : ℝ := (n.factorial : ℝ)⁻¹
  let W (π : Equiv.Perm (Fin n)) := ∏ i : Fin n, (1 : ℝ) / (availDeg A σ π i : ℝ)
  let L : ℝ := ∏ i : Fin n, (((d i).factorial : ℝ) ^ ((1 : ℝ) / (d i : ℝ)))⁻¹
  have hrow (i : Fin n) : i ∈ neighbors A σ i := by
    simpa [neighbors] using (Finset.mem_filter.mp hσ).2 i
  have hd (π : Equiv.Perm (Fin n)) (i : Fin n) : (0 : ℝ) < (availDeg A σ π i : ℝ) := by
    rw [avail_rank]
    exact_mod_cast rank_pos (hrow i) π.symm
  have hw : 0 < w := inv_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  have hwSum : (∑ _π : Equiv.Perm (Fin n), w) = 1 := by
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    simp [w, Fintype.card_perm, Finset.sum_const, nsmul_eq_mul, hn]
  have hW (π : Equiv.Perm (Fin n)) : 0 < W π :=
    Finset.prod_pos fun i _ => one_div_pos.mpr (hd π i)
  have hL : 0 < L := Finset.prod_pos fun i _ =>
    inv_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos (d i)) _)
  have havg : 0 < w * ∑ π, W π :=
    mul_pos hw (Finset.sum_pos (fun π _ => hW π) ⟨1, Finset.mem_univ _⟩)
  have hmean (i : Fin n) : w * (∑ π : Equiv.Perm (Fin n), Real.log (availDeg A σ π i : ℝ)) =
      (d i : ℝ)⁻¹ * Real.log ((d i).factorial : ℝ) := by
    simp_rw [avail_rank]
    simpa [w, d, card_neighbors hA] using log_rank_mean (hrow i)
  have hlogW (π : Equiv.Perm (Fin n)) :
      Real.log (W π) = -∑ i : Fin n, Real.log (availDeg A σ π i : ℝ) := by
    rw [Real.log_prod (fun i _ => (one_div_pos.mpr (hd π i)).ne')]
    simp [one_div, Real.log_inv, Finset.sum_neg_distrib]
  have hlogL : Real.log L = -∑ i : Fin n, (d i : ℝ)⁻¹ * Real.log ((d i).factorial : ℝ) := by
    have hfac (i : Fin n) : (0 : ℝ) < ((d i).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (d i)
    rw [Real.log_prod (fun i _ => (inv_pos.mpr (Real.rpow_pos_of_pos (hfac i) _)).ne')]
    have hterm (i : Fin n) : Real.log (((((d i).factorial : ℝ) ^ (1 / (d i : ℝ)))⁻¹)) =
        -((d i : ℝ)⁻¹ * Real.log ((d i).factorial : ℝ)) := by
      rw [Real.log_inv, Real.log_rpow (hfac i), one_div]
    simp_rw [hterm, Finset.sum_neg_distrib]
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (w := fun _ => w) (p := W)
    (fun _ _ => hw.le) hwSum (fun π _ => hW π)
  change L ≤ w * ∑ π, W π
  apply (Real.log_le_log_iff hL havg).mp
  calc
    _ = ∑ π : Equiv.Perm (Fin n), w * Real.log (W π) := by
      simp_rw [hlogL, hlogW, mul_neg, Finset.sum_neg_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hmean]
    _ ≤ _ := by simpa only [smul_eq_mul, Finset.mul_sum] using hjensen

#print axioms uniform_rank_jensen_ok
end BregmanMincDag.UniformRankJensenAdapter

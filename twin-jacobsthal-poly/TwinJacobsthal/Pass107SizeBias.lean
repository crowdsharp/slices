import TwinJacobsthal.Pass107Distribution
namespace TwinJacobsthal.Pass107
open Goldbach Goldbach.LogDP
noncomputable section

private def selected (P : Finset ℕ) (t : ℕ → ℝ) (x : ℝ) (p : ℕ) :=
  ∑ D ∈ P.powerset, if p∈D then atom P D*cut x (∑ r ∈ D,t r) else 0

private theorem selected_insert {P : Finset ℕ} {p : ℕ} (hp : p∉P) (hp3 : 3≤p) (t : ℕ → ℝ) (x : ℝ) :
    selected (insert p P) t x p=(2/(p:ℝ))*cdf P t (x-t p) := by
  rw [selected,Finset.sum_powerset_insert hp]
  have hn (D : Finset ℕ) (hD : D∈P.powerset) : p∉D := fun h => hp (Finset.mem_powerset.mp hD h)
  rw [Finset.sum_eq_zero (fun D hD => if_neg (hn D hD)),zero_add,cdf,expectation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  rw [if_pos (Finset.mem_insert_self ..),atom_present hp hD hp3,Finset.sum_insert (hn D hD),cut,cut]
  simp only [show (t p+∑ r ∈ D,t r ≤ x) ↔ (∑ r ∈ D,t r ≤ x-t p) by constructor <;> intro h <;> linarith]
  ring

theorem size_bias_identity {P : Finset ℕ} (hP : ∀ p∈P,3≤p) (t : ℕ → ℝ) (x : ℝ) :
    expectation P t (fun u => u*cut x u) =
      ∑ p ∈ P, t p*(2/(p:ℝ))*cdf (P.erase p) t (x-t p) := by
  have he (p : ℕ) (hp : p∈P) :
      selected P t x p=(2/(p:ℝ))*cdf (P.erase p) t (x-t p) := by
    have h := selected_insert (Finset.not_mem_erase p P) (hP p hp) t x
    rwa [Finset.insert_erase hp] at h
  calc
    _ = ∑ p ∈ P,t p*selected P t x p := by
      unfold selected expectation
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro D hD
      have hs := Finset.mem_powerset.mp hD
      simp_rw [mul_ite,mul_zero]
      rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs]
      rw [←Finset.sum_mul]; ring
    _ = _ := by apply Finset.sum_congr rfl; intro p hp; rw [he p hp]; ring

/-- The finite arithmetic CDF satisfies a size-bias identity with a one-sided,
explicit correction for sampling the same prime twice. -/
theorem size_bias_error {P : Finset ℕ} (hP : ∀ p∈P,3≤p) {t : ℕ → ℝ}
    (ht : ∀ p∈P,0≤t p) (x : ℝ) :
    let E := expectation P t (fun u => u*cut x u) -
      ∑ p ∈ P,t p*(2/(p:ℝ))*cdf P t (x-t p)
    0≤E ∧ E≤∑ p ∈ P,t p*(2/(p:ℝ))^2 := by
  dsimp only
  rw [size_bias_identity hP,←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  have hpos (p : ℕ) (h : p∈P) : 0≤t p*(2/(p:ℝ)) := mul_nonneg (ht p h) (by positivity)
  constructor
  · exact Finset.sum_nonneg (fun p hp => mul_nonneg (hpos p hp) (erase_error hP hp (ht p hp) _).1)
  · apply Finset.sum_le_sum; intro p hp
    calc _ ≤ t p*(2/(p:ℝ))*(2/(p:ℝ)) := mul_le_mul_of_nonneg_left (erase_error hP hp (ht p hp) _).2 (hpos p hp)
         _ = _ := by ring

def prefixMean (P : Finset ℕ) (t : ℕ → ℝ) (y : ℝ) :=
  ∑ p ∈ P,t p*(2/(p:ℝ))*cut y (t p)

theorem shifted_sum {P : Finset ℕ} (t : ℕ → ℝ) (x : ℝ) :
    (∑ p ∈ P,t p*(2/(p:ℝ))*cdf P t (x-t p)) =
      expectation P t (fun u => prefixMean P t (x-u)) := by
  unfold cdf expectation prefixMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro D _
  apply Finset.sum_congr rfl; intro p _
  unfold cut
  simp only [show ((∑ r ∈ D,t r)≤x-t p) ↔ (t p≤x-∑ r ∈ D,t r) by constructor <;> intro h <;> linarith]
  ring

end
end TwinJacobsthal.Pass107

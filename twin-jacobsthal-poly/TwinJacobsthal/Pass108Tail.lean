import TwinJacobsthal.Pass107SizeBias
namespace TwinJacobsthal.Pass108
open Goldbach Goldbach.LogDP Pass107
noncomputable section

private theorem cdf_full {P : Finset ℕ} (hp : ∀ p ∈ P, 3 ≤ p) {t : ℕ → ℝ}
    {x : ℝ} (h : ∀ D ∈ P.powerset, (∑ p ∈ D, t p) ≤ x) : cdf P t x = 1 := by
  calc
    _ = ∑ D ∈ P.powerset, atom P D := by
      unfold cdf expectation
      exact Finset.sum_congr rfl (fun D hD => by rw [cut,if_pos (h D hD),mul_one])
    _ = 1 := atom_total hp

private theorem first_moment {P : Finset ℕ} (hp : ∀ p ∈ P, 3 ≤ p) {t : ℕ → ℝ}
    (ht : ∀ p ∈ P, 0 ≤ t p ∧ t p ≤ 1) :
    expectation P t id = ∑ p ∈ P,t p*(2/(p:ℝ)) := by
  let B := (∑ p ∈ P,t p)+1
  have bound {D : Finset ℕ} (h : D ⊆ P) : (∑ p ∈ D,t p) ≤ ∑ p ∈ P,t p :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun p h _ => (ht p h).1)
  have h := size_bias_identity hp t B
  calc
    expectation P t id = expectation P t (fun u => u*cut B u) := by
      unfold expectation
      apply Finset.sum_congr rfl; intro D hD
      have hDB : (∑ p ∈ D,t p) ≤ B := by dsimp [B]; linarith [bound (Finset.mem_powerset.mp hD)]
      simp only [id_eq,cut,if_pos hDB,mul_one]
    _ = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl; intro p hP
      have c := cdf_full (P:=P.erase p) (t:=t) (x:=B-t p)
        (fun r hr => hp r (Finset.mem_of_mem_erase hr)) (by
          intro D hD
          have hb := bound ((Finset.mem_powerset.mp hD).trans (Finset.erase_subset p P))
          dsimp [B]; linarith [ (ht p hP).2 ])
      rw [c,mul_one]

/-- The uncounted mass beyond x contracts by at most mean/x per unit shift. -/
theorem tail_step {P : Finset ℕ} (hp : ∀ p ∈ P, 3 ≤ p) {t : ℕ → ℝ}
    (ht : ∀ p ∈ P, 0 ≤ t p ∧ t p ≤ 1) (x : ℝ) :
    x*(1-cdf P t x) ≤ (∑ p ∈ P, t p*(2/(p:ℝ)))*(1-cdf P t (x-1)) := by
  have lo := expect_mono hp t (F:=fun u => x*(1-cut x u)) (G:=fun u => u-u*cut x u)
    (fun u => by by_cases h : u ≤ x <;> simp [cut,h] <;> linarith)
  have left : expectation P t (fun u => x*(1-cut x u))=x*(1-cdf P t x) := by
    have mass : (∑ D ∈ P.powerset,atom P D*x)=x := by rw [←Finset.sum_mul,atom_total hp,one_mul]
    simp only [cdf,expectation,mul_sub,mul_one,Finset.sum_sub_distrib,mass]
    rw [Finset.mul_sum]; congr 1
    apply Finset.sum_congr rfl; intro D _; ring
  have right : expectation P t (fun u => u-u*cut x u)=expectation P t id-expectation P t (fun u => u*cut x u) := by
    unfold expectation; rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro D _; simp [mul_sub]
  rw [left,right,first_moment hp ht,size_bias_identity hp,←Finset.sum_sub_distrib] at lo
  refine lo.trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro p hP
  have he := (erase_error hp hP (ht p hP).1 (x-t p)).1
  have hm := cdf_mono hp t (show x-1 ≤ x-t p by linarith [(ht p hP).2])
  rw [mul_sub,mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith only [he,hm])
    (mul_nonneg (ht p hP).1 (by positivity))) _

end
end TwinJacobsthal.Pass108

import TwinJacobsthal.Pass102Moment
import TwinJacobsthal.Pass105Signed

namespace TwinJacobsthal.Pass107
open Goldbach Goldbach.LogDP
noncomputable section

def atom (P D : Finset ℕ) := LogDP.sieveDensity P * ∏ p ∈ D,jWeight p
def expectation (P : Finset ℕ) (t : ℕ → ℝ) (F : ℝ → ℝ) :=
  ∑ D ∈ P.powerset, atom P D * F (∑ p ∈ D,t p)
def cut (x u : ℝ) := if u≤x then (1:ℝ) else 0
def cdf (P : Finset ℕ) (t : ℕ → ℝ) (x : ℝ) := expectation P t (cut x)

theorem atom_nonneg {P D : Finset ℕ} (hP : ∀ p∈P,3≤p) (hD : D∈P.powerset) : 0≤atom P D :=
  mul_nonneg (LogDP.sieveDensity_pos hP).le (Finset.prod_nonneg (fun p hp => jWeight_nonneg (hP p (Finset.mem_powerset.mp hD hp))))

theorem atom_total {P : Finset ℕ} (hP : ∀ p∈P,3≤p) : ∑ D ∈ P.powerset,atom P D = 1 := by
  simp only [atom,←Finset.mul_sum,powerset_weight_sum,density_euler_identity hP]

theorem expect_mono {P : Finset ℕ} (hP : ∀ p∈P,3≤p) (t : ℕ → ℝ) {F G : ℝ → ℝ}
    (h : ∀ x,F x≤G x) : expectation P t F ≤ expectation P t G :=
  Finset.sum_le_sum (fun D hD => mul_le_mul_of_nonneg_left (h _) (atom_nonneg hP hD))

theorem cdf_bounds {P : Finset ℕ} (hP : ∀ p∈P,3≤p) (t : ℕ → ℝ) (x : ℝ) :
    0≤cdf P t x ∧ cdf P t x≤1 := by
  have h1 := expect_mono hP t (F:=fun _ => 0) (G:=cut x) (fun u => by unfold cut; split_ifs <;> norm_num)
  have h2 := expect_mono hP t (F:=cut x) (G:=fun _ => 1) (fun u => by unfold cut; split_ifs <;> norm_num)
  simpa [cdf,expectation,atom_total hP] using And.intro h1 h2

theorem cdf_mono {P : Finset ℕ} (hP : ∀ p∈P,3≤p) (t : ℕ → ℝ) : Monotone (cdf P t) := by
  intro x y h; apply expect_mono hP; intro u; unfold cut; split_ifs <;> norm_num <;> linarith

private theorem factor (p : ℕ) (hp : 3≤p) : (1-2/(p:ℝ))*jWeight p=2/p := by
  have hr : (3:ℝ)≤p := by exact_mod_cast hp
  unfold jWeight; field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-2≠0 by linarith]; ring

theorem atom_absent {P D : Finset ℕ} {p : ℕ} (hp : p∉P) :
    atom (insert p P) D=(1-2/(p:ℝ))*atom P D := by rw [atom,atom,LogDP.sieveDensity_insert hp]; ring

theorem atom_present {P D : Finset ℕ} {p : ℕ} (hp : p∉P) (hD : D∈P.powerset) (hp3 : 3≤p) :
    atom (insert p P) (insert p D)=(2/(p:ℝ))*atom P D := by
  have hd : p∉D := fun h => hp (Finset.mem_powerset.mp hD h)
  calc atom (insert p P) (insert p D) = ((1-2/(p:ℝ))*jWeight p)*atom P D := by
         rw [atom,atom,LogDP.sieveDensity_insert hp,Finset.prod_insert hd]; ring
       _ = _ := by rw [factor p hp3]

theorem cdf_insert {P : Finset ℕ} {p : ℕ} (hp : p∉P) (hp3 : 3≤p) (t : ℕ → ℝ) (x : ℝ) :
    cdf (insert p P) t x=(1-2/(p:ℝ))*cdf P t x+(2/(p:ℝ))*cdf P t (x-t p) := by
  unfold cdf expectation
  rw [Finset.sum_powerset_insert hp,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro D _; rw [atom_absent hp]; ring
  · apply Finset.sum_congr rfl; intro D hD
    have hd : p∉D := fun h => hp (Finset.mem_powerset.mp hD h)
    rw [atom_present hp hD hp3,Finset.sum_insert hd,cut,cut]
    simp only [show (t p + ∑ r ∈ D,t r ≤ x) ↔ (∑ r ∈ D,t r ≤ x-t p) by constructor <;> intro h <;> linarith]
    ring

theorem erase_error {P : Finset ℕ} (hP : ∀ p∈P,3≤p) {p : ℕ} (hp : p∈P) {t : ℕ → ℝ}
    (ht : 0≤t p) (x : ℝ) :
    0≤cdf (P.erase p) t x-cdf P t x ∧ cdf (P.erase p) t x-cdf P t x≤2/(p:ℝ) := by
  let Q := P.erase p
  have hQ : ∀ r∈Q,3≤r := fun r h => hP r (Finset.mem_of_mem_erase h)
  have he := cdf_insert (Finset.not_mem_erase p P) (hP p hp) t x
  rw [Finset.insert_erase hp] at he
  have hm := cdf_mono hQ t (by linarith : x-t p≤x)
  have hv := cdf_bounds hQ t x
  have hu := cdf_bounds hQ t (x-t p)
  have ha : 0≤2/(p:ℝ) := by positivity
  change cdf P t x = (1-2/(p:ℝ))*cdf Q t x + (2/(p:ℝ))*cdf Q t (x-t p) at he
  change 0≤cdf Q t x-cdf P t x ∧ cdf Q t x-cdf P t x≤_
  constructor <;> linarith only [he,mul_le_mul_of_nonneg_left hm ha,
    mul_le_mul_of_nonneg_left hv.2 ha,mul_nonneg ha hu.1]

/-- The distribution is evaluated at the manuscript's actual normalized prime-product cutoff. -/
theorem cdf_eq_normalized {P : Finset ℕ} (hP : ∀ p∈P,3≤p) {q : ℝ} (hq : 1<q) (x : ℝ) :
    cdf P (fun p => Real.log p/Real.log q) x = normalizedJ P (q^x) := by
  unfold cdf expectation normalizedJ supportSum
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl
  intro D hD
  have hp (p : ℕ) (h:p∈D) : 0<(p:ℝ) := by exact_mod_cast (by have := hP p (Finset.mem_powerset.mp hD h); omega : 0<p)
  have hprod := Finset.prod_pos hp
  have he : (∑ p ∈ D, Real.log (p:ℝ)/Real.log q)≤x ↔ (∏ p ∈ D,(p:ℝ)) ≤ q^x := by
    rw [←Finset.sum_div,div_le_iff₀ (Real.log_pos hq),←Real.log_rpow (by linarith : 0<q),
      ←Real.log_prod D (fun p : ℕ => (p:ℝ)) (fun p h => (hp p h).ne'),Real.log_le_log_iff hprod (Real.rpow_pos_of_pos (by linarith) x)]
  unfold atom cut; simp only [he]; split_ifs <;> ring

end
end TwinJacobsthal.Pass107

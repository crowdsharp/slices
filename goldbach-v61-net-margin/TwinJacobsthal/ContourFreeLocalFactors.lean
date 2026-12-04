import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace TwinJacobsthal
noncomputable section

/-- The cubic correction factor in the updated contour-free Q envelope.
This is local algebra; no infinite product or analytic error bound is assumed. -/
def qContourKernel (p X : ℝ) : ℝ :=
  1 + 6 / (p-2) * X - (3*p+6) / (p-2) * X^2 + (2*p+2) / (p-2) * X^3

def gContourKernel (p X : ℝ) : ℝ :=
  1 + 4 / (p*(p-2)) * X - (3*p+2) / (p^2*(p-2)) * X^2 +
    2 / (p^2*(p-2)) * X^3

theorem qContourKernel_factorization {p : ℝ} (hp : p≠2) (X : ℝ) :
    (1-X)^2 * (1 + 2*(p+1)/(p-2)*X) = qContourKernel p X := by
  have h : p-2≠0 := sub_ne_zero.mpr hp
  unfold qContourKernel
  field_simp
  ring

theorem gContourKernel_factorization {p : ℝ} (hp0 : p≠0) (hp2 : p≠2) (X : ℝ) :
    (1-X/p)^2 * (1 + 2/(p-2)*X) = gContourKernel p X := by
  have h : p-2≠0 := sub_ne_zero.mpr hp2
  unfold gContourKernel
  field_simp
  ring

theorem qContourKernel_at_inverse {p : ℝ} (hp0 : p≠0) (hp2 : p≠2) :
    qContourKernel p (1/p) = (p-1)^2*(p^2+2)/(p^3*(p-2)) := by
  rw [← qContourKernel_factorization hp2]
  have h : p-2≠0 := sub_ne_zero.mpr hp2
  field_simp
  ring

theorem gContourKernel_at_one {p : ℝ} (hp0 : p≠0) (hp2 : p≠2) :
    gContourKernel p 1 = (p-1)^2/(p*(p-2)) := by
  rw [← gContourKernel_factorization hp0 hp2]
  have h : p-2≠0 := sub_ne_zero.mpr hp2
  field_simp
  ring

theorem contourTail_telescope {k : ℝ} (hlo : 2*k-1≠0) (hhi : 2*k+1≠0) :
    6/((2*k+1)*(2*k-1)) = 3*(1/(2*k-1)-1/(2*k+1)) := by
  field_simp
  ring

/-- The stated numerical scaling factor for an odd single-progression wheel.
Its relationship to an optimized sieve still requires a separate proof. -/
def singleProgressionWheelFactor (p : ℝ) : ℝ := (p-2)*(p^2/(p^2+2))^2

theorem singleProgressionWheelFactor_three :
    singleProgressionWheelFactor 3=81/121 ∧ singleProgressionWheelFactor 3<1 := by
  norm_num [singleProgressionWheelFactor]

theorem singleProgressionWheelFactor_five :
    singleProgressionWheelFactor 5=625/243 ∧ 1<singleProgressionWheelFactor 5 := by
  norm_num [singleProgressionWheelFactor]

theorem singleProgressionWheelFactor_gt_one {p : ℝ} (hp : 5≤p) :
    1<singleProgressionWheelFactor p := by
  have ht : 0≤p-5 := by linarith
  have he : (p-2)*p^4-(p^2+2)^2 =
      (p-5)^5+22*(p-5)^4+190*(p-5)^3+796*(p-5)^2+1585*(p-5)+1146 := by ring
  have hpos : 0<(p-5)^5+22*(p-5)^4+190*(p-5)^3+796*(p-5)^2+1585*(p-5)+1146 := by
    positivity
  rw [← he] at hpos
  have hd : 0<(p^2+2)^2 := by positivity
  unfold singleProgressionWheelFactor
  rw [div_pow, ← mul_div_assoc]
  apply (lt_div_iff₀ hd).mpr
  nlinarith

theorem singleProgressionWheelFactor_prod_ge_one (S : Finset ℕ)
    (hp : ∀ p∈S,5≤p) : 1≤∏ p∈S,singleProgressionWheelFactor p := by
  revert hp
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a S ha ih =>
    intro hp
    have ha' : 1≤singleProgressionWheelFactor a :=
      (singleProgressionWheelFactor_gt_one (by exact_mod_cast hp a (Finset.mem_insert_self a S))).le
    have hs := ih (fun p hpS => hp p (Finset.mem_insert_of_mem hpS))
    rw [Finset.prod_insert ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hs)]

theorem singleProgressionWheelFactor_prod_gt_one (S : Finset ℕ)
    (hne : S.Nonempty) (hp : ∀ p∈S,5≤p) : 1<∏ p∈S,singleProgressionWheelFactor p := by
  obtain ⟨p,hpS⟩ := hne
  have ha : 1<singleProgressionWheelFactor p :=
    singleProgressionWheelFactor_gt_one (by exact_mod_cast hp p hpS)
  have hs := singleProgressionWheelFactor_prod_ge_one (S.erase p)
    (fun q hq => hp q (Finset.mem_of_mem_erase hq))
  rw [← Finset.mul_prod_erase S (fun q => singleProgressionWheelFactor q) hpS]
  nlinarith [mul_nonneg (by linarith : 0≤singleProgressionWheelFactor p) (sub_nonneg.mpr hs)]

end
end TwinJacobsthal

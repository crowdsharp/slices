import Subcubic.PowerOddBoard
import Subcubic.OddRichert

/-! Endpoint-calibrated P2 weights. The effective Richert parameter is k2*rho,
where rho bounds log(U)/log(X), while the prime cutoff stays y=X^(1/k2).
Prime-square deletion uses every prime up to sqrt(U), including the endpoint. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

noncomputable def primeSquareWindow (z U : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊Real.sqrt U⌋₊+1)).filter (fun p => p.Prime ∧ z ≤ (p : ℝ))

theorem mem_primeSquareWindow {z U : ℝ} {p : ℕ} :
    p ∈ primeSquareWindow z U ↔ p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt U := by
  classical
  simp only [primeSquareWindow, Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff,
    Nat.le_floor_iff (Real.sqrt_nonneg U)]
  tauto

theorem square_prime_mem_window {a p : ℕ} {z U : ℝ}
    (ha : 0 < a) (hp : p.Prime) (hpz : z ≤ (p : ℝ))
    (hmax : (a : ℝ) ≤ U) (hd : p^2 ∣ a) : p ∈ primeSquareWindow z U := by
  have hnat := Nat.le_of_dvd ha hd
  have hs : (p : ℝ)^2 ≤ U := (by exact_mod_cast hnat : (p : ℝ)^2 ≤ a).trans hmax
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (Nat.cast_nonneg p)] at hr
  exact mem_primeSquareWindow.mpr ⟨hp,hpz,hr⟩

theorem squarefree_of_sifted_and_square_deletion {a : ℕ} {z U : ℝ}
    (ha : 0 < a) (hmax : (a : ℝ) ≤ U) (hsift : Sifted z a)
    (hclean : ∀ p ∈ primeSquareWindow z U, ¬p^2 ∣ a) : Squarefree a := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hd' : p^2 ∣ a := by simpa only [pow_two] using hd
  by_cases hz : (p : ℝ) < z
  · exact hsift p hp hz (dvd_trans (dvd_pow_self p (by norm_num : (2 : ℕ)≠0)) hd')
  · exact hclean p (square_prime_mem_window ha hp (le_of_not_gt hz) hmax hd') hd'

theorem endpoint_richert_size_bound {a : ℕ} {X U k₂ ρ : ℝ}
    (ha : 0 < a) (hX : 1 < X) (hk₂ : 0 < k₂) (hmax : (a : ℝ) ≤ U)
    (hratio : Real.log U/Real.log X ≤ ρ) :
    Real.log a ≤ (k₂*ρ)*Real.log (X^(1/k₂)) := by
  have haR : (0 : ℝ)<a := by exact_mod_cast ha
  have hl := Real.log_le_log haR hmax
  have hr := (div_le_iff₀ (Real.log_pos hX)).mp hratio
  rw [Real.log_rpow (by linarith : 0<X)]
  have he : (k₂*ρ)*((1/k₂)*Real.log X)=ρ*Real.log X := by field_simp; ring
  rw [he]
  linarith only [hl,hr]

theorem endpoint_positive_weight_implies_odd_squarefree_P2
    {a : ℕ} {X U k₂ ρ z : ℝ} (ha : 0<a) (hX : 1<X) (hk₂ : 0<k₂)
    (hz : 2<z) (hmax : (a : ℝ)≤U) (hratio : Real.log U/Real.log X≤ρ)
    (hsift : Sifted z a) (hclean : ∀ p ∈ primeSquareWindow z U, ¬p^2 ∣ a)
    (hw : 0<richertWeight 2 (k₂*ρ) z (X^(1/k₂)) a) :
    OddSquarefreeAlmostPrime 2 a := by
  have hsq := squarefree_of_sifted_and_square_deletion ha hmax hsift hclean
  refine ⟨sifted_odd hz hsift,hsq,?_⟩
  apply positive_richertWeight_implies_almostPrime ha
    (Real.one_lt_rpow hX (one_div_pos.mpr hk₂)) hsift ?_
    (endpoint_richert_size_bound ha hX hk₂ hmax hratio) hw
  intro p hp hd
  exact Nat.squarefree_iff_prime_squarefree.mp hsq p (mem_primeWindow.mp hp).1
    (by simpa only [pow_two] using hd)

/-- The paper's explicit rho=1+1e-14 satisfies the size hypothesis on every
integer in the actual subcubic interval. -/
theorem subcubic_endpoint_richert_size_bound {x β k₂ : ℝ} {a : ℕ}
    (hx : 1≤x) (hβlo : (247/100 : ℝ)≤β) (hβhi : β≤5/2)
    (hX : (132*10^40 : ℝ)≤x^β) (hk₂ : 0<k₂) (ha : a∈powerOddInterval β x) :
    Real.log a ≤ (k₂*(1+(1/10^14 : ℝ)))*Real.log ((x^β)^(1/k₂)) := by
  obtain ⟨hint,_⟩ := mem_powerOddInterval.mp ha
  have hapos : (0 : ℝ)<a := by have := hint.1; linarith
  exact endpoint_richert_size_bound (by exact_mod_cast hapos) (by linarith) hk₂ hint.2.le
    (uniform_power_endpoint_log_ratio hx hβlo hβhi hX).le

end Subcubic

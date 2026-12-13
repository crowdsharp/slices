import ShortApPrimesDag.Specs
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ShortApPrimesDag.OnePlusEpsilonDirichletIntervalEliminator
open Filter
open scoped Topology BigOperators

theorem superlinear_ap_primes_ok : Specs.OnePlusEpsilonDirichletIntervalEliminatorSpec := by
  intro ε hε q a hq ha
  letI : NeZero q := ⟨by omega⟩
  let S (N : ℕ) := (Finset.Ioc 0 N).filter (fun p => p.Prime ∧ p ≡ a [MOD q])
  let Θ (x : ℝ) := ∑ p ∈ S ⌊x⌋₊, Real.log (p : ℝ)
  let c : ℝ := (Nat.totient q : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega))
  have hT : Tendsto (fun x : ℝ => Θ x / x) atTop (𝓝 c) :=
    Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha
  have hlo : ∀ᶠ x : ℝ in atTop, (3/4)*c < Θ x/x :=
    hT.eventually_const_lt (by linarith only [hc])
  have hhi : ∀ᶠ x : ℝ in atTop, Θ x/x < (5/4)*c :=
    hT.eventually_lt_const (by linarith only [hc])
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (hlo.and hhi)
  refine ⟨max 1 ⌈B⌉₊, fun N hN => ?_⟩
  have hN₁ : 1 ≤ N := (le_max_left _ _).trans hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  have hpos : 0 < (N : ℝ) := by linarith only [hNr]
  have hBN : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast (le_max_right 1 ⌈B⌉₊).trans hN)
  have atN := (hB N hBN).2
  have at2N := (hB (2*(N : ℝ)) (by linarith only [hBN,hNr])).1
  have strict : Θ (N : ℝ) < Θ (2*(N : ℝ)) := by
    have h1 := (div_lt_iff₀ hpos).mp atN
    have h2 := (lt_div_iff₀ (by positivity : 0 < 2*(N:ℝ))).mp at2N
    nlinarith only [h1,h2,mul_pos hc hpos]
  have hstrict : (∑ p ∈ S N, Real.log (p : ℝ)) < ∑ p ∈ S (2*N), Real.log (p : ℝ) := by
    have hco : (2 : ℝ)*(N : ℝ) = ((2*N : ℕ) : ℝ) := by push_cast; rfl
    simpa only [Θ,hco,Nat.floor_natCast] using strict
  have hsub : S N ⊆ S (2*N) := by
    intro p hp
    simp only [S,Finset.mem_filter,Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1,by omega⟩,hp.2⟩
  have hneq : S N ≠ S (2*N) := by
    intro he
    rw [he] at hstrict
    exact (lt_irrefl _) hstrict
  have hss : S N ⊂ S (2*N) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩
  obtain ⟨p,hp,hnp⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hss)
  simp only [S,Finset.mem_filter,Finset.mem_Ioc] at hp hnp
  have hNle : N ≤ p := by
    by_contra! hn
    exact hnp ⟨⟨hp.1.1,hn.le⟩,hp.2⟩
  have hpow : (N : ℝ) ≤ (N : ℝ)^ε := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNr hε
  have hceil : N ≤ ⌈(N : ℝ)^ε⌉₊ := by
    exact_mod_cast hpow.trans (Nat.le_ceil _)
  exact ⟨p,Finset.mem_Icc.mpr ⟨hNle,by omega⟩,hp.2.1,hp.2.2⟩

#print axioms superlinear_ap_primes_ok
end ShortApPrimesDag.OnePlusEpsilonDirichletIntervalEliminator

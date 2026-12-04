import TwinJacobsthal.Pass105Powers
namespace TwinJacobsthal.Pass109
open scoped BigOperators
noncomputable section

def steps : ℕ → ℕ
  | 1 => 42
  | 2 => 31
  | 3 => 20
  | 4 => 9
  | _ => 0

def loCut (N k : ℕ) := N/(k+1)
def hiCut (N k j : ℕ) := (64*N)/(64*k+(j+1))
def inBand (N k j p : ℕ) : Prop := loCut N k<p ∧ p≤hiCut N k j
instance (N k j p : ℕ) : Decidable (inBand N k j p) := inferInstanceAs (Decidable (_ ∧ _))

private theorem band_rung {N k j p : ℕ} (hp : 0<p) (h : inBand N k j p) :
    N/p=k ∧ j<64*(N%p)/p := by
  obtain ⟨hl,hh⟩ := h
  have hd : 0<64*k+(j+1) := by omega
  have a := (Nat.div_lt_iff_lt_mul (by omega : 0<k+1)).mp hl
  have b := (Nat.le_div_iff_mul_le hd).mp hh
  have kpn : k*p≤N := by nlinarith only [b,Nat.zero_le ((j+1)*p)]
  have hk : N/p=k := Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith only [a])))
    ((Nat.le_div_iff_mul_le hp).mpr kpn)
  refine ⟨hk,(Nat.le_div_iff_mul_le hp).mpr ?_⟩
  have hn := Nat.div_add_mod N p; rw [hk] at hn
  nlinarith only [b,hn]

theorem band_count (N p : ℕ) (hp : 0<p) :
    (∑ k ∈ Finset.range 5,∑ j ∈ Finset.range (steps k),if inBand N k j p then 1 else 0) ≤ 64*(N%p)/p := by
  let d := 64*(N%p)/p
  have row (k : ℕ) :
      (∑ j ∈ Finset.range (steps k),if inBand N k j p then 1 else 0) ≤ (if N/p=k then d else 0) := by
    rw [Finset.sum_boole]
    split_ifs with hk
    · have sub : (Finset.range (steps k)).filter (fun j => inBand N k j p) ⊆ Finset.range d :=
        fun j hj => Finset.mem_range.mpr (band_rung hp (Finset.mem_filter.mp hj).2).2
      simpa using Finset.card_le_card sub
    · have emp : (Finset.range (steps k)).filter (fun j => inBand N k j p)=∅ := by
        apply Finset.eq_empty_of_forall_not_mem; intro j h
        exact hk (band_rung hp (Finset.mem_filter.mp h).2).1
      simp [emp]
  have h := Finset.sum_le_sum (s:=Finset.range 5) (fun k _ => row k)
  simp only [Finset.sum_ite_eq] at h
  change _ ≤ d
  split_ifs at h
  · exact h
  · exact h.trans (Nat.zero_le d)

theorem fraction_budget (N p : ℕ) (hp : p.Prime) :
    ((N.factorial).factorization p:ℝ) +
      (∑ k ∈ Finset.range 5,∑ j ∈ Finset.range (steps k),if inBand N k j p then (1:ℝ) else 0)/64 ≤ (N:ℝ)/((p:ℝ)-1) := by
  have pp : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have p0 : (0:ℝ)<p := by linarith
  have a := band_count N p hp.pos
  have b := (Nat.le_div_iff_mul_le hp.pos).mp a
  have br := (Nat.cast_le (α:=ℝ)).mpr b
  push_cast at br
  have hn := Nat.cast_inj (R:=ℝ) |>.mpr (Nat.div_add_mod N p)
  push_cast at hn
  have hdiv : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := (le_div_iff₀ p0).mpr (by linarith only [hn,Nat.cast_nonneg (α:=ℝ) (N%p)])
  have hv := factorial_valuation_le_real_div (N/p) hp
  rw [Pass100.factorial_valuation_recurrence N hp,Nat.cast_add]
  have e : (N:ℝ)/((p:ℝ)-1) = (N:ℝ)/p+((N:ℝ)/p)/((p:ℝ)-1) := by field_simp [p0.ne',sub_ne_zero.mpr pp.ne'] <;> ring
  rw [e]
  have ht := div_le_div_of_nonneg_right hdiv (by linarith : (0:ℝ)≤(p:ℝ)-1)
  have hrem := (le_div_iff₀ p0).mpr (show
      (((N/p:ℕ):ℝ)+(∑ k ∈ Finset.range 5,∑ j ∈ Finset.range (steps k),if inBand N k j p then (1:ℝ) else 0)/64)*(p:ℝ)≤N by
      linarith only [br,hn])
  linarith only [hrem,hv,ht]

end
end TwinJacobsthal.Pass109

import Pass79Evaluator

namespace TwinBrunSieve.Certificate88
open Certificate69
def massScale : ℕ := 10^16

def rationalWeight (q : ℕ) : ℚ :=
  if q.Coprime 6 then
    if q.primeFactorsList.Nodup then ∏ p ∈ q.primeFactorsList.toFinset, 2/((p:ℚ)-2) else 0
  else 0

theorem rationalWeight_eq {q : ℕ} (hq : q ≠ 0) : rationalWeight q = fiveRoughSieve q := by
  rw [Certificate52.fiveRoughSieve_of_factor_list hq (Nat.prod_primeFactorsList hq)
    (fun p hp => Nat.prime_of_mem_primeFactorsList hp)]
  unfold rationalWeight
  split_ifs <;> simp_all

def massUnits (q : ℕ) : ℕ := ⌊(massScale:ℚ)*rationalWeight q⌋₊

theorem mass_enclosure (N : ℕ) {u : ℕ} (hu : blockSum massUnits 1 N = u) :
    (u:ℚ) ≤ massScale*fiveRoughJ N ∧ massScale*fiveRoughJ N ≤ (u:ℚ)+N := by
  have hc : ∑ q ∈ Finset.Icc 1 N, (massUnits q : ℚ) = (u:ℚ) := by
    rw [← hu,blockSum_eq,Nat.add_comm 1 N,Nat.Ico_succ_right,Nat.cast_sum]
  have hs : (0:ℚ) ≤ massScale := by norm_num [massScale]
  unfold fiveRoughJ
  rw [Nat.floor_natCast,Finset.mul_sum]
  constructor
  · rw [← hc]
    apply Finset.sum_le_sum
    intro q hq
    have hp : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    unfold massUnits
    rw [rationalWeight_eq hp]
    exact Nat.floor_le (mul_nonneg hs (by exact_mod_cast Certificate52.fiveRoughSieve_nonneg_real q))
  · calc
      _ ≤ ∑ q ∈ Finset.Icc 1 N, ((massUnits q : ℚ)+1) := by
        apply Finset.sum_le_sum
        intro q hq
        have hp : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
        unfold massUnits
        rw [rationalWeight_eq hp]
        exact (Nat.lt_floor_add_one _).le
      _ = _ := by rw [Finset.sum_add_distrib,hc]; simp [Nat.card_Icc]

end TwinBrunSieve.Certificate88

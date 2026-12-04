import TwinJacobsthal.TwinPrimeConstant

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

def twinPrimeFactorNat (n : ℕ) : ℝ :=
  if n.Prime ∧ 3≤n then twinLocalFactor (n:ℝ) else 1
def twinPrimePartialProduct (N : ℕ) : ℝ := ∏ n ∈ Finset.range N, twinPrimeFactorNat n

theorem twinPrimeFactorNat_pos (n : ℕ) : 0<twinPrimeFactorNat n := by
  unfold twinPrimeFactorNat
  split_ifs with h
  · exact twinLocalFactor_pos (by exact_mod_cast h.2)
  · norm_num

theorem twinPrimeFactorNat_le_one (n : ℕ) : twinPrimeFactorNat n≤1 := by
  unfold twinPrimeFactorNat
  split_ifs <;> first | exact twinLocalFactor_le_one _ | rfl

theorem twinLocalFactor_le_primeFactor (n : ℕ) : twinLocalFactor (n:ℝ)≤twinPrimeFactorNat n := by
  unfold twinPrimeFactorNat
  split_ifs <;> first | exact le_rfl | exact twinLocalFactor_le_one _

theorem twinPrimeFactorNat_hasProd : HasProd twinPrimeFactorNat twinPrimeConstant := by
  let f : ℕ → ℝ := fun n => if 3≤n then twinLocalFactor (n:ℝ) else 1
  have hp : HasProd (f ∘ Subtype.val : {n : ℕ // n.Prime} → ℝ) twinPrimeConstant :=
    twinPrimeConstant_product_value
  have h := hasProd_subtype_iff_mulIndicator.mp hp
  change HasProd ({n : ℕ | n.Prime}.mulIndicator f) twinPrimeConstant at h
  convert h using 1
  funext n
  by_cases hn : n.Prime
  · rw [Set.mulIndicator_of_mem (s:={m : ℕ | m.Prime}) (f:=f) hn]
    simp [twinPrimeFactorNat, hn, f]
  · rw [Set.mulIndicator_of_not_mem (s:={m : ℕ | m.Prime}) (f:=f) hn]
    simp [twinPrimeFactorNat, hn]

theorem twinPrimePartialProduct_tendsto :
    Tendsto twinPrimePartialProduct atTop (𝓝 twinPrimeConstant) :=
  twinPrimeFactorNat_hasProd.tendsto_prod_nat

theorem twinPrimePartialProduct_pos (N : ℕ) : 0<twinPrimePartialProduct N :=
  Finset.prod_pos (fun n _ => twinPrimeFactorNat_pos n)

theorem twinPrimePartialProduct_le_one (N : ℕ) : twinPrimePartialProduct N≤1 :=
  Finset.prod_le_one (fun n _ => (twinPrimeFactorNat_pos n).le) (fun n _ => twinPrimeFactorNat_le_one n)

theorem twinPrimePartialProduct_add (N k : ℕ) :
    twinPrimePartialProduct (N+k)=twinPrimePartialProduct N*
      (∏ i ∈ Finset.range k, twinPrimeFactorNat (N+i)) := by
  exact Finset.prod_range_add _ _ _

theorem twinPrimePartialProduct_antitone : Antitone twinPrimePartialProduct := by
  intro N M hNM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [twinPrimePartialProduct_add]
  apply mul_le_of_le_one_right (twinPrimePartialProduct_pos N).le
  exact Finset.prod_le_one (fun i _ => (twinPrimeFactorNat_pos _).le)
    (fun i _ => twinPrimeFactorNat_le_one _)

end
end TwinJacobsthal

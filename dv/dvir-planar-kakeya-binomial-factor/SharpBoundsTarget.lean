import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Planar 𝔽_p² Kakeya Cardinality Prefactor (|K| ≥ C · p(p + 1) for All Primes p) (`dvir-planar-kakeya-binomial-factor`):
    Largest universal constant C ≤ 1/2 such that every Kakeya set K ⊆ (ZMod p)² has |K| ≥ C · p(p + 1) for every prime p. -/
def DvirPlanarKakeyaBinomialFactor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Finset (Fin 2 → ZMod p)),
    (∀ v : Fin 2 → ZMod p, (v 0 ≠ 0 ∨ v 1 ≠ 0) →
      ∃ a : Fin 2 → ZMod p, ∀ t : ZMod p, (fun i => a i + t * v i) ∈ K) →
    C * ((p * (p + 1) : ℕ) : ℝ) ≤ (K.card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem affineLines {p : ℕ} [Fact (Nat.Prime p)] (K : Finset (Fin 2 → ZMod p))
    (hk : ∀ v : Fin 2 → ZMod p, (v 0≠0 ∨ v 1≠0) → ∃ a : Fin 2 → ZMod p,∀ t : ZMod p,(fun i => a i+t*v i)∈K) :
    ∃ b : ZMod p → ZMod p, ∀ s x, ![x,x*s+b s]∈K := by
  classical
  have one (s : ZMod p) : ∃ b : ZMod p,∀ x : ZMod p, ![x,x*s+b]∈K := by
    obtain ⟨a,ha⟩ := hk ![1,s] (.inl (by simp))
    refine ⟨a 1-a 0*s,?_⟩
    intro x
    convert ha (x-a 0) using 1
    funext i
    fin_cases i <;> simp <;> ring
  choose b h using one
  exact ⟨b,h⟩
theorem target_bound : DvirPlanarKakeyaBinomialFactor (1/2) := by
  classical
  refine ⟨by norm_num,?_⟩
  intro p _ K hk
  obtain ⟨b,has⟩ := affineLines K hk
  let m := ZMod.finEquiv p
  let cross (i j : Fin p) := (b (m j)-b (m i))/(m i-m j)
  let used (i : Fin p) := (Finset.Iio i).image (cross i)
  let avail (i : Fin p) := Finset.univ \ used i
  let pt (i : Fin p) (x : ZMod p) : Fin 2 → ZMod p := ![x,x*(m i)+b (m i)]
  let L (i : Fin p) := (avail i).image (pt i)
  have size (i : Fin p) : p-i.val ≤ (L i).card := by
    have inj : Function.Injective (pt i) := fun x y h => congrFun h 0
    have bound : (used i).card ≤ i.val := by simpa [used,Fin.card_Iio] using Finset.card_image_le (s:=Finset.Iio i) (f:=cross i)
    rw [show (L i).card=(avail i).card from Finset.card_image_of_injective _ inj]
    simp [avail,Finset.card_sdiff_of_subset (Finset.subset_univ _),ZMod.card]
    omega
  have dis (i j : Fin p) (lt : i<j) : Disjoint (L i) (L j) := by
    refine Finset.disjoint_left.mpr ?_
    intro w wi wj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp wi
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp wj
    have xy : y=x := congrFun eq 0
    subst y
    have same : x*(m j)+b (m j)=x*(m i)+b (m i) := congrFun eq 1
    have nd : m j≠m i := fun h => lt.ne' (m.injective h)
    have xc : cross j i = x := by
      apply (div_eq_iff (sub_ne_zero.mpr nd)).2
      linear_combination -same
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨i,Finset.mem_Iio.mpr lt,xc⟩)
  have pair : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint L := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact dis i j lt
    · exact (dis j i lt).symm
  have sub : (Finset.univ.biUnion L) ⊆ K := by
    intro w hw
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact has (m i) x
  have lim := Finset.card_le_card sub
  rw [Finset.card_biUnion pair] at lim
  have sum := (Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin p))) (fun i _ => size i)).trans lim
  let f (i : Fin p) := p-i.val
  have rev := Equiv.sum_comp (@Fin.revPerm p) f
  have hpair (i : Fin p) : f (Fin.revPerm i)+f i = p+1 := by
    change (p-(p-(i.val+1)))+(p-i.val)=p+1
    omega
  have dup : (∑ i,f i)+(∑ i,f i)=p*(p+1) := by
    conv_lhs => lhs; rw [← rev]
    rw [← Finset.sum_add_distrib]
    simp only [hpair,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have natb : p*(p+1) ≤ 2*K.card := dup ▸ (by dsimp [f]; omega)
  have rr : ((p*(p+1):ℕ):ℝ) ≤ 2*(K.card:ℝ) := by exact_mod_cast natb
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound

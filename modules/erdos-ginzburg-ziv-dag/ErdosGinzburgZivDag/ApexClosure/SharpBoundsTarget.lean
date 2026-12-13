/- CrowdSharp Constructive Sub-DAG Sink Module: `ErdosGinzburgZivDag.ApexClosure`
   Role: Top-level .olean assembly sink importing ErdosGinzburgZivDag building blocks to close summit-erdos-ginzburg-ziv
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Prime.Basic
import ErdosGinzburgZivDag.Specs
import ErdosGinzburgZivDag.ModTwoAllDimensionsPigeonholeEliminator
import ErdosGinzburgZivDag.DimensionOneClassicalEgzWitness
import ErdosGinzburgZivDag.MultiplicativeModulusLiftAdapter
import ErdosGinzburgZivDag.OddPrimeModulusHighDimEgzGate

open scoped Classical

/- Formalizes Han and Zhang, arXiv:2610.40095, using an elementary upper bound
   on the number of low-degree binomial moments sufficient for the locked coefficient.
   https://arxiv.org/abs/2610.40095 -/

namespace Mode5EGZ

open scoped Classical Pointwise
open Finset

private theorem span_words {R : Type*} [CommRing R] {d : ℕ} (Y : Fin d → R)
    (k : ℕ) : (Ideal.span (Set.range Y))^k =
      Ideal.span {x | ∃ a : Fin k → Fin d, x = ∏ i, Y (a i)} := by
  induction k with
  | zero =>
    simp only [pow_zero,Ideal.one_eq_top]
    symm
    apply (Ideal.eq_top_iff_one _).mpr
    exact Ideal.subset_span ⟨Fin.elim0,by simp⟩
  | succ k ih =>
    rw [pow_succ,ih,Ideal.span_mul_span]
    congr 1
    ext x
    constructor
    · rintro ⟨u,⟨a,rfl⟩,v,⟨i,rfl⟩,rfl⟩
      refine ⟨Fin.snoc a i,?_⟩
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last]
    · rintro ⟨a,rfl⟩
      refine ⟨∏ i : Fin k,Y (a i.castSucc),⟨fun i => a i.castSucc,rfl⟩,
        Y (a (Fin.last k)),⟨_,rfl⟩,?_⟩
      rw [Fin.prod_univ_castSucc]

theorem nilpotent_span_of_coordinate_pows {R : Type*} [CommRing R] {d p : ℕ}
    (Y : Fin d → R) (hY : ∀ i, Y i ^ p = 0) :
    (Ideal.span (Set.range Y)) ^ (d*(p-1)+1) = ⊥ := by
  rw [span_words]
  apply le_antisymm (Ideal.span_le.mpr ?_) bot_le
  rintro x ⟨a,rfl⟩
  change (∏ i, Y (a i)) ∈ (⊥ : Ideal R)
  have hcount : ∑ j : Fin d, ((univ : Finset (Fin (d*(p-1)+1))).filter (fun i => a i=j)).card =
      d*(p-1)+1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (fun i _ => mem_univ (a i))]
    simp
  have hlarge : ∃ j : Fin d, p ≤ ((univ : Finset (Fin (d*(p-1)+1))).filter (fun i => a i=j)).card := by
    by_contra! h
    have hle : ∑ j : Fin d, ((univ : Finset (Fin (d*(p-1)+1))).filter (fun i => a i=j)).card ≤
        ∑ _j : Fin d,(p-1) := Finset.sum_le_sum fun j _ => by have := h j; omega
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hle
    exact Nat.not_succ_le_self _ (hcount ▸ hle)
  obtain ⟨j,hj⟩ := hlarge
  rw [← Finset.prod_fiberwise (g:=a) (f:=fun i => Y (a i))]
  apply Ideal.mem_bot.mpr
  apply Finset.prod_eq_zero (mem_univ j)
  let S := (univ : Finset (Fin (d*(p-1)+1))).filter (fun i => a i=j)
  change p ≤ S.card at hj
  change (∏ i ∈ S,Y (a i))=0
  calc
    _ = ∏ _i ∈ S,Y j := prod_congr rfl (fun i hi => congrArg Y (mem_filter.mp hi).2)
    _ = 0 := by
      rw [prod_const,show S.card=p+(S.card-p) by omega,pow_add,hY,zero_mul]

abbrev GroupRing (p d : ℕ) := AddMonoidAlgebra (ZMod p) (Fin d → ZMod p)

noncomputable def atom {p d : ℕ} (a : Fin d → ZMod p) : GroupRing p d :=
  AddMonoidAlgebra.single a 1

noncomputable def aug {p d : ℕ} : Ideal (GroupRing p d) :=
  Ideal.span (Set.range fun j : Fin d => atom (Pi.single j (1 : ZMod p)) - 1)

theorem atom_pow_prime {p d : ℕ} [Fact p.Prime] (a : Fin d → ZMod p) :
    atom a ^ p = (1 : GroupRing p d) := by
  have hz : p • a = 0 := by
    funext i
    change p • a i = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  simp only [atom,AddMonoidAlgebra.single_pow,hz,one_pow]
  rfl

theorem augmentation_nilpotent {p d : ℕ} [Fact p.Prime] :
    (aug (p:=p) (d:=d)) ^ (d*(p-1)+1) = ⊥ := by
  letI : CharP (GroupRing p d) p := charP_of_injective_algebraMap' (ZMod p) p
  apply nilpotent_span_of_coordinate_pows
  intro j
  rw [sub_pow_char,atom_pow_prime,one_pow,sub_self]

theorem product_of_prime_many_degree_d_errors_zero {p d : ℕ} [Fact p.Prime]
    (hpos : 0 < d) (f : Fin p → GroupRing p d) (h : ∀ i, f i ∈ (aug (p:=p) (d:=d))^d) :
    ∏ i,f i = 0 := by
  have hj : (∏ i,f i) ∈ (aug (p:=p) (d:=d))^(d*p) := by
    let I : Ideal (GroupRing p d) := (aug (p:=p) (d:=d))^d
    have hmem : ∀ S : Finset (Fin p), (∏ i ∈ S, f i) ∈ I^S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hI ih =>
        rw [prod_insert hI,card_insert_of_notMem hI,pow_succ']
        exact Ideal.mul_mem_mul (by simpa only [pow_one,I] using h i) ih
    rw [pow_mul]
    simpa only [card_univ,Fintype.card_fin,I] using hmem univ
  have hle : d*(p-1)+1 ≤ d*p := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    calc
      _ ≤ d*(p-1)+d := by omega
      _ = d*((p-1)+1) := by simp only [mul_add,mul_one]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hh := Ideal.pow_le_pow_right (I:=aug (p:=p) (d:=d)) hle hj
  rwa [augmentation_nilpotent] at hh
end Mode5EGZ




namespace Mode5EGZ
open Finset Polynomial
open scoped Classical
variable {R ι : Type*} [CommRing R] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP R p]

private theorem choose_coeff (c : ℕ) (hc : c < p) :
    ((2*p-1-c).choose (p-1) : R) = if c=0 then 1 else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hk : p-1 < p := by omega
  have hkc : p-1-c < p := by omega
  have hn : 2*p-1-c=p+(p-1-c) := by omega
  have hm : (2*p-1-c)%p=p-1-c := by rw [hn,Nat.add_mod_left,Nat.mod_eq_of_lt hkc]
  have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=2*p-1-c) (k:=p-1) (p:=p)
  rw [hm,Nat.mod_eq_of_lt hk,Nat.div_eq_of_lt hk,Nat.choose_zero_right,mul_one] at he
  have hcast : ((2*p-1-c).choose (p-1) : R) = ((p-1-c).choose (p-1) : R) := by
    rw [CharP.cast_eq_mod R p ((2*p-1-c).choose (p-1)),
      CharP.cast_eq_mod R p ((p-1-c).choose (p-1))]
    exact congrArg (Nat.cast : ℕ → R) he
  rw [hcast]
  by_cases h : c=0
  · simp [h]
  · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem prod_mem_ideal_power (S : Finset ι) (I : Ideal R) (δ : ι → R)
    (hδ : ∀ i ∈ S, δ i ∈ I) : ∏ i ∈ S,δ i ∈ I^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact Ideal.mul_mem_mul (by simpa only [pow_one] using hδ i (mem_insert_self _ _))
      (ih (fun j hj => hδ j (mem_insert_of_mem hj)))

theorem elementary_from_nilpotent_shift (S : Finset ι) (hS : S.card = 2*p-1)
    (I : Ideal R) (hI : I^p = ⊥) (u : R) (δ : ι → R) (hδ : ∀ i ∈ S, δ i ∈ I) :
    ∑ A ∈ S.powersetCard p, ∏ i ∈ A,(u+δ i) = u^p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hK : p-1 ≤ S.card := by omega
  have hP : S.card-(p-1) = p := by omega
  rw [← hP]
  rw [← Finset.prod_X_add_C_coeff S (fun i => u+δ i) hK]
  rw [hP]
  have hpoly : (∏ i ∈ S, (X+C (u+δ i))) =
      ∑ A ∈ S.powerset, C (∏ i ∈ A,δ i) * (X+C u)^(S.card-A.card) := by
    have hl : (∏ i ∈ S,(X+C (u+δ i))) = ∏ i ∈ S,(C (δ i)+(X+C u)) := by
      apply prod_congr rfl
      intro i _
      rw [map_add]
      abel
    rw [hl,Finset.prod_add]
    apply sum_congr rfl
    intro A hA
    rw [prod_const,card_sdiff_of_subset (mem_powerset.mp hA),map_prod]
  rw [hpoly,finsetSum_coeff]
  simp_rw [coeff_C_mul,coeff_X_add_C_pow]
  rw [sum_eq_single ∅]
  · have he := choose_coeff (R:=R) 0 hp
    simp only [Nat.sub_zero,ite_true] at he
    rw [card_empty,prod_empty,one_mul,Nat.sub_zero,hS,he,mul_one]
    congr 1
    omega
  · intro A hA hne
    by_cases hp' : p ≤ A.card
    · have hh := prod_mem_ideal_power A I δ (fun i hi => hδ i (mem_powerset.mp hA hi))
      have hz := Ideal.pow_le_pow_right (I:=I) hp' hh
      rw [hI,Ideal.mem_bot] at hz
      rw [hz,zero_mul]
    · rw [hS,choose_coeff (R:=R) A.card (by omega),
        ite_eq_right (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hne)),mul_zero,mul_zero]
  · simp
end Mode5EGZ




namespace Mode5EGZ

open Finset
open scoped Classical
variable {p d : ℕ} [Fact p.Prime]

noncomputable def Y (i : Fin d) : GroupRing p d := atom (Pi.single i (1 : ZMod p)) - 1

def binomMom (a : Fin d → ZMod p) (e : Fin d → Fin p) : ZMod p :=
  ∏ i, ((a i).val.choose (e i).val : ZMod p)

noncomputable def monomial (e : Fin d → Fin p) : GroupRing p d :=
  ∏ i,Y i ^ (e i).val

private theorem single_sum (S : Finset (Fin d)) (a : Fin d → (Fin d → ZMod p)) :
    ∏ i ∈ S, atom (a i) = atom (∑ i ∈ S,a i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    rfl
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,ih]
    simp [atom,AddMonoidAlgebra.single_mul_single]

private theorem atom_expand_coord (a : ZMod p) (i : Fin d) :
    (1+Y i : GroupRing p d)^a.val = ∑ k : Fin p, algebraMap (ZMod p) (GroupRing p d)
      (a.val.choose k.val) * Y i ^ k.val := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one]
  let f (k : ℕ) := algebraMap (ZMod p) (GroupRing p d) (a.val.choose k) * Y i ^ k
  have ha := ZMod.val_lt a
  have hsmall : range (a.val+1) ⊆ range p := Finset.range_subset_range.mpr (by omega)
  calc
    _ = ∑ k ∈ range (a.val+1),f k := by
      apply sum_congr rfl
      intro k _
      have hc := map_natCast (algebraMap (ZMod p) (GroupRing p d)) (a.val.choose k)
      dsimp only [f]
      rw [hc,mul_comm]
    _ = ∑ k ∈ range p,f k := sum_subset hsmall (fun k hk hk' => by
      have hk'': a.val < k := by rw [mem_range] at hk'; omega
      simp [f,Nat.choose_eq_zero_of_lt hk''])
    _ = _ := (Fin.sum_univ_eq_sum_range f p).symm

theorem atom_as_moments (a : Fin d → ZMod p) :
    atom a = ∑ e : Fin d → Fin p, algebraMap (ZMod p) (GroupRing p d) (binomMom a e) * monomial e := by
  have he : (∑ i : Fin d, (a i).val • (Pi.single i (1 : ZMod p))) = a := by
    funext j
    rw [Finset.sum_apply]
    rw [sum_eq_single j]
    · simp only [Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  calc
    atom a = ∏ i : Fin d, atom (Pi.single i (1 : ZMod p)) ^ (a i).val := by
      simp only [atom,AddMonoidAlgebra.single_pow,one_pow]
      change atom a = ∏ i ∈ univ, atom ((a i).val • (Pi.single i (1 : ZMod p)))
      rw [single_sum,he]
    _ = ∏ i : Fin d, (1+Y i)^((a i).val) := by
      apply prod_congr rfl
      intro i _
      rw [show (1+Y i : GroupRing p d) = atom (Pi.single i (1 : ZMod p)) by unfold Y; abel]
    _ = _ := by
      simp_rw [atom_expand_coord]
      rw [Finset.prod_univ_sum]
      simp only [Fintype.piFinset_univ]
      apply sum_congr rfl
      intro e _
      simp only [binomMom,monomial,map_prod,prod_mul_distrib]

private theorem high_monomial_mem {e : Fin d → Fin p} (h : d ≤ ∑ i, (e i).val) :
    monomial e ∈ (aug (p:=p) (d:=d))^d := by
  let J : Ideal (GroupRing p d) := aug
  have hsingle (i : Fin d) : Y i ∈ J := Ideal.subset_span ⟨i,rfl⟩
  have hprod : ∀ S : Finset (Fin d), ∏ i ∈ S,Y i ^ (e i).val ∈ J^(∑ i ∈ S,(e i).val) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi,sum_insert hi,pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hsingle i) _) ih
  exact Ideal.pow_le_pow_right (I:=J) h (hprod univ)

theorem equal_low_moments_give_error {ι : Type*} (S : Finset ι) (a : ι → Fin d → ZMod p)
    (w : ι → ZMod p) (v : Fin d → ZMod p)
    (hm : ∀ e : Fin d → Fin p, (∑ i,(e i).val) < d →
      ∑ i ∈ S, w i * binomMom (a i) e = binomMom v e) :
    (∑ i ∈ S, algebraMap (ZMod p) (GroupRing p d) (w i) * atom (a i)) - atom v ∈ (aug (p:=p) (d:=d))^d := by
  simp_rw [atom_as_moments,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  apply (aug (p:=p) (d:=d) ^ d).sum_mem
  intro e _
  simp_rw [← mul_assoc,← map_mul,← sum_mul,← map_sum,← sub_mul]
  by_cases h : (∑ i,(e i).val) < d
  · rw [hm e h,sub_self,zero_mul]
    exact Ideal.zero_mem _
  · exact Ideal.mul_mem_left _ _ (high_monomial_mem (le_of_not_gt h))

end Mode5EGZ




namespace Mode5EGZ
open Finset
open scoped Classical
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

private theorem basis_subset (v : ι → V) (S : Finset ι) :
    ∃ B : Finset ι, B ⊆ S ∧ B.card ≤ Module.finrank K V ∧
      ∀ i ∈ S, v i ∈ Submodule.span K (v '' (B : Set ι)) := by
  obtain ⟨κ,f,hf,hspan,hli⟩ := exists_linearIndependent' K (fun i : S => v i.val)
  letI : Finite κ := Finite.of_injective f hf
  letI : Fintype κ := Fintype.ofFinite κ
  let g : κ → ι := fun x => (f x).val
  let B := univ.image g
  have hB : (B : Set ι) = Set.range g := by
    ext i
    simp [B]
  refine ⟨B,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact (f x).property
  · exact card_image_le.trans (by simpa using LinearIndependent.fintype_card_le_finrank hli)
  · intro i hi
    rw [hB,← Set.range_comp]
    change v i ∈ Submodule.span K (Set.range ((fun x : S => v x.val) ∘ f))
    rw [hspan]
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem disjoint_spanning_blocks (v : ι → V) (S : Finset ι) (k b : ℕ)
    (hb : Module.finrank K V ≤ b) (hS : k*b+1 ≤ S.card) :
    ∃ anchor ∈ S, ∃ B : Fin (k+1) → Finset ι,
      (∀ j, B j ⊆ S) ∧ Pairwise (fun j j' => Disjoint (B j) (B j')) ∧
      ∀ j, v anchor ∈ Submodule.span K (v '' ((B j : Finset ι) : Set ι)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    refine ⟨x,hx,fun _ => {x},fun _ => singleton_subset_iff.mpr hx,?_,?_⟩
    · exact fun j j' hne => (hne (Fin.ext (by have := j.isLt; have := j'.isLt; omega))).elim
    · intro j
      exact Submodule.subset_span ⟨x,mem_singleton_self _,rfl⟩
  | succ k ih =>
    obtain ⟨T,hTS,hTb,hTv⟩ := basis_subset (K:=K) v S
    have hTb' := hTb.trans hb
    have hsize : k*b+1 ≤ (S \ T).card := by
      rw [card_sdiff_of_subset hTS]
      rw [Nat.succ_mul] at hS
      omega
    obtain ⟨x,hx,B,hB,hpair,hBv⟩ := ih (S\T) hsize
    have hxS := (mem_sdiff.mp hx).1
    refine ⟨x,hxS,Fin.cons T B,?_,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_zero] using hTS
      · simpa only [Fin.cons_succ] using (hB j).trans sdiff_subset
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · intro _
          simp only [Fin.cons_zero,Fin.cons_succ]
          exact disjoint_left.mpr fun x hT hBx => (mem_sdiff.mp (hB j hBx)).2 hT
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro _
          simp only [Fin.cons_zero,Fin.cons_succ]
          exact disjoint_right.mpr fun x hT hBx => (mem_sdiff.mp (hB i hBx)).2 hT
        · intro hne
          simp only [Fin.cons_succ]
          exact hpair (fun he => hne (congrArg Fin.succ he))
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_zero] using hTv x hxS
      · simpa only [Fin.cons_succ] using hBv j

variable {p d : ℕ}

abbrev LowMoments (p d : ℕ) := {e : Fin d → Fin p // (∑ i, (e i).val) < d}

private def prefixSum (e : LowMoments p d) (i : Fin d) : ℕ :=
    ∑ j ∈ Iic i,(e.val j).val

private noncomputable def momIndex (e : LowMoments p d) (i : Fin d) : Fin (2*d-1) :=
    ⟨i.val+prefixSum e i,by
      have he : prefixSum e i ≤ ∑ j,(e.val j).val :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => Nat.zero_le _)
      have hi := i.isLt
      have hp := e.property
      omega⟩

private theorem momIndex_mono (e : LowMoments p d) : StrictMono (momIndex e) := by
  intro i j hij
  have h : prefixSum e i ≤ prefixSum e j :=
    sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hij.le) (fun j _ _ => Nat.zero_le _)
  change i.val + prefixSum e i < j.val + prefixSum e j
  omega

private noncomputable def encodeMom (e : LowMoments p d) : Finset (Fin (2*d-1)) :=
  univ.image (momIndex e)

private theorem encodeMom_injective : Function.Injective (encodeMom (p:=p) (d:=d)) := by
  intro e f h
  have hR : Set.range (momIndex e) = Set.range (momIndex f) := by
    ext x
    have hx := congrArg (fun s : Finset (Fin (2*d-1)) => x ∈ s) h
    simpa [encodeMom] using hx
  have hfun := (momIndex_mono e).range_inj (momIndex_mono f) |>.mp hR
  have hp (i : Fin d) : prefixSum e i = prefixSum f i := by
    have hi := congrArg Fin.val (congrFun hfun i)
    change i.val+prefixSum e i = i.val+prefixSum f i at hi
    omega
  apply Subtype.ext
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hs : (∑ j ∈ (Iic i).erase i,(e.val j).val) = ∑ j ∈ (Iic i).erase i,(f.val j).val := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨hj',hj''⟩ := mem_erase.mp hj
      have hji : j < i := (mem_Iic.mp hj'').lt_of_ne hj'
      exact congrArg Fin.val (ih j hji)
    have he := sum_erase_add (Iic i) (fun j => (e.val j).val) (mem_Iic.mpr le_rfl)
    have hf := sum_erase_add (Iic i) (fun j => (f.val j).val) (mem_Iic.mpr le_rfl)
    have hi := hp i
    change (∑ j ∈ Iic i,(e.val j).val) = ∑ j ∈ Iic i,(f.val j).val at hi
    exact Fin.ext (by omega)

theorem moment_card_le (p d : ℕ) :
    Fintype.card (LowMoments p d) ≤ 2^(2*d-1) := by
  simpa using Fintype.card_le_of_injective (encodeMom (p:=p) (d:=d)) encodeMom_injective

end Mode5EGZ





namespace Mode5EGZ
open Finset
open scoped Classical
variable {p d : ℕ} [Fact p.Prime]

private theorem block_prod_zero_coeff {ι κ : Type} {A : Finset κ} (hA : A.card=p)
    (B : κ → Finset ι) (hB : Pairwise fun j j' => Disjoint (B j) (B j'))
    (v : ι → Fin d → ZMod p) (w : κ → ι → ZMod p)
    (hno : ¬ ∃ T : Finset ι, T.card=p ∧ ∑ i ∈ T,v i = 0) :
    (∏ j ∈ A, ∑ i ∈ B j, algebraMap (ZMod p) (GroupRing p d) (w j i) * atom (v i)).coeff 0 = 0 := by
  have hsingle (a : Fin d → ZMod p) (c : ZMod p) :
      algebraMap (ZMod p) (GroupRing p d) c * atom a = AddMonoidAlgebra.single a c := by
    change AddMonoidAlgebra.single (0 : Fin d → ZMod p) c *
      AddMonoidAlgebra.single a 1 = _
    rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
  simp_rw [hsingle]
  rw [Finset.prod_sum,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro f hf
  let sel (j : A) : ι := f j.val j.property
  have hsel (j : A) : sel j ∈ B j := (mem_pi.mp hf) j.val j.property
  have hinj : Function.Injective sel := by
    intro j j' h
    apply Subtype.ext
    by_contra! hne
    exact (disjoint_left.mp (hB hne) (hsel j)) (h.symm ▸ hsel j')
  let T := A.attach.image sel
  have hT : T.card=p := by
    rw [card_image_of_injective _ hinj,card_attach,hA]
  have hs : (∑ j ∈ A.attach, v (sel j)) ≠ 0 := by
    intro he
    apply hno
    exact ⟨T,hT,(sum_image (fun j _ j' _ h => hinj h)).trans he⟩
  rw [AddMonoidAlgebra.prod_single]
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right hs]

private theorem prime_scaling (d : ℕ) (hd : 0 < d) :
    2 * Fintype.card (LowMoments p d) ≤ 4^d := by
  calc
    _ ≤ 2 * 2^(2*d-1) := Nat.mul_le_mul_left _ (moment_card_le p d)
    _ = 2^(2*d) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*d)]
    _ = _ := by rw [pow_mul]; rfl

set_option maxHeartbeats 600000 in
theorem prime_zero_sum {ι : Type} [Fintype ι] (hd : 0 < d)
    (hsize : 4^d*(p-1)+1 ≤ Fintype.card ι) (v : ι → Fin d → ZMod p) :
    ∃ T : Finset ι, T.card=p ∧ ∑ i ∈ T,v i = 0 := by
  classical
  by_contra hno
  let W := LowMoments p d → ZMod p
  let vv (i : ι) : W := fun e => binomMom (v i) e.val
  let b := Fintype.card (LowMoments p d)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hN : (2*p-2)*b+1 ≤ (univ : Finset ι).card := by
    rw [card_univ]
    apply le_trans _ hsize
    have hh := Nat.mul_le_mul_right (p-1) (prime_scaling (p:=p) d hd)
    have he : 2*p-2 = 2*(p-1) := by omega
    rw [he]
    exact Nat.add_le_add_right (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hh) _
  obtain ⟨anchor,_,B,_,hB,hMv⟩ :=
    disjoint_spanning_blocks (K:=ZMod p) vv (univ : Finset ι) (2*p-2) b (by change Module.finrank (ZMod p) (LowMoments p d → ZMod p) ≤ _; rw [Module.finrank_pi]) hN
  let P := Fin (2*p-2+1)
  let J : Ideal (GroupRing p d) := aug (p:=p) (d:=d)
  have hI : (J^d)^p = ⊥ := by
    rw [← pow_mul]
    apply le_antisymm _ bot_le
    rw [← augmentation_nilpotent (p:=p) (d:=d)]
    apply Ideal.pow_le_pow_right
    calc
      _ ≤ d*(p-1)+d := by omega
      _ = d*((p-1)+1) := by simp only [mul_add,mul_one]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hW (j : P) : ∃ w : ι → ZMod p, (∑ i ∈ B j,w i • vv i) = vv anchor :=
    (Submodule.mem_span_image_finset_iff_exists_fun' (ZMod p)).mp (hMv j)
  choose w hw using hW
  let U := atom (v anchor)
  let F (j : P) := ∑ i ∈ B j, algebraMap (ZMod p) (GroupRing p d) (w j i) * atom (v i)
  have hErr (j : P) : F j-U ∈ J^d := by
    apply equal_low_moments_give_error
    intro e he
    have hh := congrFun (hw j) (⟨e,he⟩ : LowMoments p d)
    change (∑ i ∈ B j, (fun e' : LowMoments p d => w j i * binomMom (v i) e'.val))
      ⟨e,he⟩ = binomMom (v anchor) e at hh
    rw [Finset.sum_apply] at hh
    exact hh
  let S : Finset P := univ
  have hS : S.card=2*p-1 := by simp only [S,P,card_univ,Fintype.card_fin]; omega
  let : CharP (GroupRing p d) p := charP_of_injective_algebraMap' (ZMod p) p
  have hh := elementary_from_nilpotent_shift (R:=GroupRing p d) S hS (J^d) hI U
    (fun j => F j-U) (fun j _ => hErr j)
  have hsum : (∑ A ∈ S.powersetCard p,∏ j ∈ A,F j) = (1 : GroupRing p d) := by
    have hh' : U^p=(1 : GroupRing p d) := atom_pow_prime _
    have E (j : P) : U+(F j-U)=F j := by abel
    simpa only [E,hh'] using hh
  have hz := congrArg (fun a : GroupRing p d => a.coeff 0) hsum
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_one_zero] at hz
  have hz' : (∑ A ∈ S.powersetCard p,(∏ j ∈ A,F j).coeff 0) = 0 := by
    apply sum_eq_zero
    intro A hA
    exact block_prod_zero_coeff (mem_powersetCard.mp hA).2 B hB v w hno
  rw [hz'] at hz
  exact zero_ne_one hz

theorem odd_prime_for_locked_egz (d p : ℕ) (hd : 0 < d) (hp : p.Prime) :
    ErdosGinzburgZivDag.Specs.HasZeroSumNSubset d p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have ht := prime_zero_sum (p:=p) (d:=d) hd (by rw [Fintype.card_fin])
    (fun i j => (f i j : ZMod p))
  obtain ⟨T,hT,hZ⟩ := ht
  refine ⟨T,hT,fun j => ?_⟩
  have he := congrFun hZ j
  rw [Finset.sum_apply] at he
  rw [← Nat.cast_sum] at he
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp he)

end Mode5EGZ



namespace SharpBounds

def target_conjecture : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → ∀ f : Fin (4 ^ d * (n - 1) + 1) → (Fin d → ℕ), ∃ S : Finset (Fin (4 ^ d * (n - 1) + 1)), S.card = n ∧ ∀ j : Fin d, (S.sum (fun i => f i j)) % n = 0

-- Prove `theorem target_theorem : target_conjecture := ...` by combining the verified upstream `ErdosGinzburgZivDag.*` modules:
-- theorem target_theorem : target_conjecture := ...


theorem target_theorem : target_conjecture := by
  exact ErdosGinzburgZivDag.OddPrimeModulusHighDimEgzGate.odd_prime_high_dim_egz_gate_ok
    ErdosGinzburgZivDag.ModTwoAllDimensionsPigeonholeEliminator.mod_two_all_dim_egz_ok
    ErdosGinzburgZivDag.DimensionOneClassicalEgzWitness.dim_one_classical_egz_ok
    ErdosGinzburgZivDag.MultiplicativeModulusLiftAdapter.multiplicative_modulus_egz_lift_ok
    (fun d p hd hp _ => Mode5EGZ.odd_prime_for_locked_egz d p (by omega) hp)

end SharpBounds

#print axioms SharpBounds.target_theorem

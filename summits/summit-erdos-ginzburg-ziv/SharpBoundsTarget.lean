import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-erdos-ginzburg-ziv`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-erdos-ginzburg-ziv/ (exclude .lake/) -/


namespace SharpBounds

/-- Grand Problem Specification — Higher-Dimensional Erdős–Ginzburg–Ziv Constant s(ℤ_n^d) (`summit-erdos-ginzburg-ziv`):
    Determine the zero-sum constant s(ℤ_n^d) for d ≥ 3 (exact in d = 1, 2; open for d ≥ 4).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-erdos-ginzburg-ziv/`. -/
def target_conjecture : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → ∀ f : Fin (4 ^ d * (n - 1) + 1) → (Fin d → ℕ), ∃ S : Finset (Fin (4 ^ d * (n - 1) + 1)), S.card = n ∧ ∀ j : Fin d, (S.sum (fun i => f i j)) % n = 0

end SharpBounds

/- Formalizes Han and Zhang, arXiv:2610.40095, https://arxiv.org/abs/2610.40095. -/





/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-erdos-ginzburg-ziv`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-erdos-ginzburg-ziv/ (exclude .lake/) -/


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




/- CrowdSharp Locked Root Specification Module: `ErdosGinzburgZivDag.Specs`
   Parent Summit: `summit-erdos-ginzburg-ziv` (Higher-Dimensional Erdős–Ginzburg–Ziv Zero-Sum Constant `s(ℤ_n^d) ≤ 4^d (n - 1) + 1`)
   Read-only 0-sorry specification proving All-Dimension `n = 2` Parity Pigeonhole, Classical `d = 1` EGZ, Multiplicative Modulus Lifting, and High-`d` Prime Gate. -/

open scoped Classical

namespace ErdosGinzburgZivDag.Specs

def HasZeroSumNSubset (d n : ℕ) : Prop :=
  ∀ f : Fin (4 ^ d * (n - 1) + 1) → (Fin d → ℕ),
    ∃ S : Finset (Fin (4 ^ d * (n - 1) + 1)), S.card = n ∧ ∀ j : Fin d, (S.sum (fun i => f i j)) % n = 0

/-- All-Dimension `n = 2` Parity Pigeonhole Eliminator: for `n = 2` and EVERY dimension `d ≥ 1`, `4^d * (2 - 1) + 1 > 2^d` vectors have two distinct indices with identical mod-2 coordinates, giving a `2`-element subset with even coordinate sums! -/
def ModTwoAllDimensionsPigeonholeEliminatorSpec : Prop :=
  ∀ d : ℕ, 1 ≤ d → HasZeroSumNSubset d 2

/-- Classical `d = 1` Erdős–Ginzburg–Ziv Theorem Witness (1961): for `d = 1` (`4^1 (n - 1) + 1 = 4n - 3 ≥ 2n - 1`), `HasZeroSumNSubset 1 n` holds for EVERY `n ≥ 2`! -/
def DimensionOneClassicalEgzWitnessSpec : Prop :=
  ∀ n : ℕ, 2 ≤ n → HasZeroSumNSubset 1 n

/-- Multiplicative Modulus Block-Grouping Adapter: if `HasZeroSumNSubset d a` and `HasZeroSumNSubset d b` hold (`2 ≤ a, b`), extracting disjoint `a`-element zero-sum-mod-`a` blocks from `4^d * (a * b - 1) + 1` vectors and applying `HasZeroSumNSubset d b` to their divided block sums proves `HasZeroSumNSubset d (a * b)`! -/
def MultiplicativeModulusLiftAdapterSpec : Prop :=
  ∀ d a b : ℕ, 1 ≤ d → 2 ≤ a → 2 ≤ b →
    HasZeroSumNSubset d a → HasZeroSumNSubset d b → HasZeroSumNSubset d (a * b)

/-- Exact Summit Target Conjecture (`summit-erdos-ginzburg-ziv`). -/
def ApexTargetSpec : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 2 ≤ n → ∀ f : Fin (4 ^ d * (n - 1) + 1) → (Fin d → ℕ), ∃ S : Finset (Fin (4 ^ d * (n - 1) + 1)), S.card = n ∧ ∀ j : Fin d, (S.sum (fun i => f i j)) % n = 0

/-- Conditional Sufficiency Gate: by `MultiplicativeModulusLiftAdapter` + `n = 2` + `d = 1`, reduces `ApexTargetSpec` strictly to odd primes `p ≥ 3` in dimensions `d ≥ 2`! -/
def OddPrimeModulusHighDimEgzGateSpec : Prop :=
  ModTwoAllDimensionsPigeonholeEliminatorSpec →
  DimensionOneClassicalEgzWitnessSpec →
  MultiplicativeModulusLiftAdapterSpec →
  (∀ d p : ℕ, 2 ≤ d → Nat.Prime p → 3 ≤ p → HasZeroSumNSubset d p) →
  ApexTargetSpec

end ErdosGinzburgZivDag.Specs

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


namespace ErdosGinzburgZivDag.ModTwoAllDimensionsPigeonholeEliminator

open Specs

theorem mod_two_all_dim_egz_ok : ModTwoAllDimensionsPigeonholeEliminatorSpec := by
  intro d _ f
  let parity (i : Fin (4 ^ d * (2 - 1) + 1)) (j : Fin d) : Fin 2 :=
    ⟨f i j % 2, Nat.mod_lt _ (by decide)⟩
  have hle : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) _
  have hdup : ∃ i j, i ≠ j ∧ parity i = parity j := by
    by_contra h
    have hinj : Function.Injective parity := by
      intro i j hij
      by_contra hne
      exact h ⟨i, j, hne, hij⟩
    have hc := Fintype.card_le_of_injective parity hinj
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.reduceSub, Nat.mul_one] at hc
    omega
  obtain ⟨i, j, hij, hp⟩ := hdup
  have hi : i ∉ ({j} : Finset _) := by simpa
  refine ⟨{i, j}, by rw [Finset.card_insert_of_notMem hi, Finset.card_singleton], ?_⟩
  intro t
  rw [Finset.sum_insert hi, Finset.sum_singleton]
  have he := congrArg Fin.val (congrFun hp t)
  change f i t % 2 = f j t % 2 at he
  omega


end ErdosGinzburgZivDag.ModTwoAllDimensionsPigeonholeEliminator

/- CrowdSharp Record #48882 | b17-reiher-kemnitz-d2 = 4 (exact: 4)
   Contributor: albenweeks (golfer)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/re/b17-reiher-kemnitz-d2
   SHA-256: b028fe09d998afadd4a23a249c2222d8a93f5725f73c933cf5f1868dca3d5cc0
-/


set_option maxHeartbeats 400000

open Finset MvPolynomial

namespace ClassicalEgzDonor

private noncomputable def moment {ι : Type*} {p : ℕ} (s : Finset ι)
    (weight : ι → ZMod p) : MvPolynomial s (ZMod p) :=
  ∑ i : s, weight i • X i ^ (p - 1)

private theorem degree_moment {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (weight : ι → ZMod p) :
    (moment s weight).totalDegree ≤ p - 1 := by
  unfold moment
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_smul_le ..).trans (totalDegree_X_pow ..).le

section Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pointSupport {p : ℕ} (x : ι → ZMod p) : Finset ι :=
  Finset.univ.filter fun i => x i ≠ 0

omit [DecidableEq ι] in
theorem mem_pointSupport {p : ℕ} {x : ι → ZMod p} {i : ι} :
    i ∈ pointSupport x ↔ x i ≠ 0 := by simp only [pointSupport, Finset.mem_filter, Finset.mem_univ, true_and]

private def fixedSupportEquiv {p : ℕ} (T : Finset ι) :
    {x : ι → ZMod p // pointSupport x = T} ≃ (T → {z : ZMod p // z ≠ 0}) where
  toFun x i := ⟨x.val i, mem_pointSupport.mp (by rw [x.property]; exact i.property)⟩
  invFun y := ⟨fun i => if h : i ∈ T then (y ⟨i,h⟩).val else 0, by
    ext i
    rw [mem_pointSupport]
    by_cases h : i ∈ T
    · rw [dite_eq_left h]
      exact iff_of_true (y ⟨i,h⟩).property h
    · rw [dite_eq_right h]
      exact iff_of_false (not_not_intro rfl) h⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    change (if h : i ∈ T then x.val i else 0) = x.val i
    by_cases h : i ∈ T
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      by_contra he
      exact h (x.property ▸ mem_pointSupport.mpr (Ne.symm he))
  right_inv := by
    intro y
    funext i
    apply Subtype.ext
    change (if h : (i : ι) ∈ T then (y ⟨i,h⟩).val else 0) = (y i).val
    rw [dite_eq_left i.property]

theorem card_fixed_support {p : ℕ} [NeZero p] (T : Finset ι) :
    Fintype.card {x : ι → ZMod p // pointSupport x = T} = (p - 1) ^ T.card := by
  rw [Fintype.card_congr (fixedSupportEquiv T), Fintype.card_fun, Fintype.card_coe]
  rw [Fintype.card_subtype_compl (fun z : ZMod p => z = 0), Fintype.card_subtype_eq, ZMod.card]

private def supportFibers {p : ℕ} (P : Finset ι → Prop) :
    {x : ι → ZMod p // P (pointSupport x)} ≃
      Σ T : {T : Finset ι // P T}, {x : ι → ZMod p // pointSupport x = T.val} where
  toFun x := ⟨⟨pointSupport x.val,x.property⟩,⟨x.val,rfl⟩⟩
  invFun item := ⟨item.2.val, item.2.property.symm ▸ item.1.property⟩
  left_inv x := rfl
  right_inv item := by
    obtain ⟨⟨T,hT⟩,x,hx⟩ := item
    dsimp at hx
    subst T
    rfl

theorem card_support_fibers {p : ℕ} [NeZero p]
    (P : Finset ι → Prop) [DecidablePred P] :
    Fintype.card {x : ι → ZMod p // P (pointSupport x)} =
      ∑ T : {T : Finset ι // P T}, (p - 1) ^ T.val.card := by
  rw [Fintype.card_congr (supportFibers P), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun T _ => card_fixed_support T.val

end Support


private theorem eval_moment_eq_sum {ι : Type*} {p : ℕ} [Fact p.Prime] [DecidableEq ι]
    {s : Finset ι} (x : s → ZMod p) (weight : ι → ZMod p) :
    eval x (moment s weight) = ∑ i ∈ pointSupport x, weight i.val := by
  simp [moment, pointSupport, Finset.sum_filter, ZMod.pow_card_sub_one]

theorem signed_zero_sum_supports {ι : Type*} {s : Finset ι} {p d : ℕ}
    (hp : p.Prime) (hsize : (d + 1) * (p - 1) < s.card)
    (a : ι → Fin d → ZMod p) :
    (∑ T : {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0},
      (-1 : ZMod p) ^ T.val.card) = 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let weight : Option (Fin d) → ι → ZMod p
    | none => fun _ => 1
    | some j => fun i => a i j
  let family := fun j => moment s (weight j)
  let P (T : Finset s) := (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0
  let Solutions := {x : s → ZMod p // ∀ j, eval x (family j) = 0}
  have hpred (x : s → ZMod p) : (∀ j, eval x (family j) = 0) ↔ P (pointSupport x) := by
    constructor
    · intro hx
      constructor
      · have hz := hx none
        change eval x (moment s (fun _ => 1)) = 0 at hz
        rw [eval_moment_eq_sum] at hz
        simpa only [Finset.sum_const, nsmul_one] using hz
      · ext j
        have hz := hx (some j)
        change eval x (moment s (fun i => a i j)) = 0 at hz
        rw [eval_moment_eq_sum] at hz
        simpa only [Finset.sum_apply, Pi.zero_apply] using hz
    · rintro ⟨hc,hs⟩ (_ | j)
      · change eval x (moment s (fun _ => 1)) = 0
        rw [eval_moment_eq_sum]
        simpa only [Finset.sum_const, nsmul_one] using hc
      · change eval x (moment s (fun i => a i j)) = 0
        rw [eval_moment_eq_sum]
        simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hs j
  have hd : (∑ j, (family j).totalDegree) < Fintype.card s := by
    calc
      _ ≤ ∑ _j : Option (Fin d), (p - 1) :=
        Finset.sum_le_sum fun j _ => degree_moment _ _
      _ = (d + 1) * (p - 1) := by simp
      _ < _ := by simpa using hsize
  have hdiv : p ∣ Fintype.card Solutions := char_dvd_card_solutions_of_fintype_sum_lt p hd
  have hcast : (Fintype.card Solutions : ZMod p) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdiv
  have hsupp : Solutions ≃ {x : s → ZMod p // P (pointSupport x)} :=
    Equiv.subtypeEquivRight hpred
  rw [Fintype.card_congr hsupp, card_support_fibers (p := p) P, Nat.cast_sum] at hcast
  simpa only [P, Nat.cast_pow, Nat.cast_sub (show 1 ≤ p from hp.pos), ZMod.natCast_self,
    Nat.cast_one, zero_sub] using hcast


noncomputable def zeroCount {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) (k : ℕ) : ℕ :=
  ((s.powersetCard k).filter fun t => ∑ i ∈ t, a i = 0).card

theorem zeroCount_zero {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) : zeroCount s a 0 = 1 := by
  classical
  unfold zeroCount
  rw [show ((s.powersetCard 0).filter fun t => ∑ i ∈ t, a i = 0) = {∅} by ext t; simp; rintro rfl; exact Finset.sum_empty]
  exact Finset.card_singleton _

theorem zeroCount_eq_zero_iff {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) (k : ℕ) :
    zeroCount s a k = 0 ↔ ¬ ∃ t ⊆ s, t.card = k ∧ ∑ i ∈ t, a i = 0 := by
  classical
  simp only [zeroCount, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, Finset.Nonempty,
    Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

private theorem count_support_by_size {ι : Type*} {s : Finset ι} {p d : ℕ}
    [NeZero p] (a : ι → Fin d → ZMod p) (k : ℕ) :
    (∑ T ∈ (Finset.univ : Finset {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0}).filter
        (fun T => T.val.card = k), (-1 : ZMod p) ^ T.val.card) =
      if p ∣ k then (-1 : ZMod p)^k * (zeroCount s a k : ZMod p) else 0 := by
  classical
  let Fs := (Finset.univ : Finset {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0}).filter
    (fun T => T.val.card = k)
  change (∑ T ∈ Fs, (-1 : ZMod p)^T.val.card) = _
  have hval : ∀ T ∈ Fs, T.val.card = k := fun T hT => (Finset.mem_filter.mp hT).2
  by_cases hk : p ∣ k
  · rw [ite_eq_left hk]
    have hc : Fs.card = zeroCount s a k := by
      unfold zeroCount
      apply Finset.card_bij (fun T _ => T.val.map ⟨Subtype.val, Subtype.val_injective⟩)
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_map, hval T hT]
        refine ⟨⟨?_,rfl⟩,?_⟩
        · intro i hi
          obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
          exact j.property
        · rw [Finset.sum_map]
          exact T.property.2
      · intro T _ U _ h
        exact Subtype.ext (Finset.map_injective _ h)
      · intro T hT
        obtain ⟨hmem,hz⟩ := Finset.mem_filter.mp hT
        obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hmem
        have hr : ∃ U : Finset s, U.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
          refine ⟨s.attach.filter (fun i => i.val ∈ T), ?_⟩
          ext i
          constructor
          · intro hi
            obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
            exact (Finset.mem_filter.mp hj).2
          · intro hi
            exact Finset.mem_map.mpr ⟨⟨i,hsub hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hi⟩,rfl⟩
        obtain ⟨U,hU⟩ := hr
        have hUk : U.card = k := by rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,hU,hcard]
        have hUz : ∑ i ∈ U, a i.val = 0 := by
          have he := Finset.sum_map U (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ ι) a
          rw [hU] at he
          exact he.symm.trans hz
        let val : {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0} :=
          ⟨U, ⟨by rw [hUk]; exact (CharP.cast_eq_zero_iff (ZMod p) p k).mpr hk, hUz⟩⟩
        exact ⟨val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUk⟩,hU⟩
    rw [← hc, Finset.sum_congr rfl (g := fun _ => (-1 : ZMod p)^k)
        (fun T hT => by rw [hval T hT]), Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [ite_eq_right hk]
    have hFs : Fs = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun T hT =>
      hk ((CharP.cast_eq_zero_iff (ZMod p) p k).mp (hval T hT ▸ T.property.1))
    rw [hFs, Finset.sum_empty]

/-- Chevalley–Warning grouped by the cardinalities of the zero-sum subsets. -/
theorem signed_zero_counts {ι : Type*} {s : Finset ι} {p d : ℕ}
    (hp : p.Prime) (hsize : (d + 1) * (p - 1) < s.card) (a : ι → Fin d → ZMod p) :
    (∑ k ∈ Finset.range (s.card+1),
      if p ∣ k then (-1 : ZMod p) ^ k * (zeroCount s a k : ZMod p) else 0) = 0 := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hsv := signed_zero_sum_supports hp hsize a
  have hmap : ∀ T ∈ (Finset.univ : Finset {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0}),
      T.val.card ∈ Finset.range (s.card+1) := by
    intro T _
    have hT := Finset.card_le_univ T.val
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa only [Fintype.card_coe] using hT))
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun T => (-1 : ZMod p)^T.val.card)] at hsv
  refine Eq.trans ?_ hsv
  apply Finset.sum_congr rfl
  intro k _
  exact (count_support_by_size (s := s) a k).symm


theorem signed_zero_count_multiples {ι : Type*} {s : Finset ι} {p d : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hsize : (d + 1) * (p - 1) < s.card) (a : ι → Fin d → ZMod p) :
    (∑ j ∈ Finset.range (s.card / p + 1), (-1 : ZMod p) ^ j * (zeroCount s a (j*p) : ZMod p)) = 0 := by
  classical
  let multiply : ℕ ↪ ℕ := ⟨fun j => j*p, fun i j h => Nat.eq_of_mul_eq_mul_right hp.pos h⟩
  have hset : ((Finset.range (s.card / p + 1)).map multiply) =
      (Finset.range (s.card + 1)).filter (fun n => p ∣ n) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(Nat.le_div_iff_mul_le hp.pos).mp hj, ⟨j, Nat.mul_comm j p⟩⟩
    · rintro ⟨hk,j,rfl⟩
      exact ⟨j, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [Nat.mul_comm j p] using hk),
        Nat.mul_comm j p⟩
  have h := signed_zero_counts hp hsize a
  rw [← Finset.sum_filter, ← hset, Finset.sum_map] at h
  change (∑ j ∈ Finset.range (s.card / p + 1),
    (-1 : ZMod p) ^ (j*p) * (zeroCount s a (j*p) : ZMod p)) = 0 at h
  simpa only [Nat.mul_comm _ p, pow_mul, hodd.neg_one_pow] using h

theorem count_relation_near_three {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hlow : 3*p-2 ≤ s.card) (hhigh : s.card < 3*p)
    (a : ι → Fin 2 → ZMod p) :
    (1 : ZMod p) - (zeroCount s a p : ZMod p) + (zeroCount s a (2*p) : ZMod p) = 0 := by
  have hp2 := hp.two_le
  have h := signed_zero_count_multiples hp ho (show (2+1)*(p-1) < s.card by omega) a
  have hd : s.card / p = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hd] at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, one_mul,
    zeroCount_zero, Nat.cast_one, pow_zero, pow_one, neg_one_sq, zero_add, neg_mul, sub_eq_add_neg] using h

theorem count_relation_four {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3)
    (a : ι → Fin 2 → ZMod p) :
    (1 : ZMod p) - (zeroCount s a p : ZMod p) + (zeroCount s a (2*p) : ZMod p)
      - (zeroCount s a (3*p) : ZMod p) = 0 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases ho with ⟨k,hk⟩; omega
  have h := signed_zero_count_multiples hp ho (show (2+1)*(p-1) < s.card by omega) a
  have hd : s.card / p = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hd] at h
  have hneg : (-1 : ZMod p)^3 = -1 := (show Odd (3 : ℕ) by decide).neg_one_pow
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, one_mul,
    zeroCount_zero, Nat.cast_one, pow_zero, pow_one, neg_one_sq, hneg, zero_add, neg_mul, sub_eq_add_neg] using h


theorem zeroCount_map {ι κ G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (e : ι ↪ κ) (a : κ → G) (k : ℕ) :
    zeroCount (s.map e) a k = zeroCount s (fun i => a (e i)) k := by
  classical
  unfold zeroCount
  rw [Finset.powersetCard_map]
  have hmap : (((s.powersetCard k).map (Finset.mapEmbedding e).toEmbedding).filter fun T => ∑ i ∈ T, a i = 0) =
      (((s.powersetCard k).filter fun T => ∑ i ∈ T, a (e i) = 0).map (Finset.mapEmbedding e).toEmbedding) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨U,hU,rfl⟩,h⟩
      exact ⟨U,⟨hU,(Finset.sum_map U e a).symm.trans h⟩,rfl⟩
    · rintro ⟨U,⟨hU,h⟩,rfl⟩
      exact ⟨⟨U,hU,rfl⟩,(Finset.sum_map U e a).trans h⟩
  rw [hmap, Finset.card_map]

theorem zeroCount_insert_zero {ι G : Type*} [AddCommMonoid G] [DecidableEq G] [DecidableEq ι]
    {s : Finset ι} {x : ι} (hx : x ∉ s) (a : ι → G) (ha : a x = 0) (k : ℕ) :
    zeroCount (insert x s) a (k+1) = zeroCount s a (k+1) + zeroCount s a k := by
  classical
  unfold zeroCount
  let U := (s.powersetCard (k+1)).filter fun t => ∑ i ∈ t, a i = 0
  let V := (s.powersetCard k).filter fun t => ∑ i ∈ t, a i = 0
  have hfresh : ∀ t ∈ s.powersetCard k, x ∉ t :=
    fun t ht hxt => hx ((Finset.mem_powersetCard.mp ht).1 hxt)
  have he : ((insert x s).powersetCard (k+1)).filter (fun t => ∑ i ∈ t, a i = 0) =
      U ∪ V.image (insert x) := by
    rw [Finset.powersetCard_succ_insert hx, Finset.filter_union]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_image, V]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,h⟩
      exact ⟨v,⟨hv,by simpa only [Finset.sum_insert (hfresh v hv),ha,zero_add] using h⟩,rfl⟩
    · rintro ⟨v, ⟨hv,h⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,by simpa only [Finset.sum_insert (hfresh v hv),ha,zero_add] using h⟩
  have hdis : Disjoint U (V.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro t ht hvt
    have htx : x ∉ t := fun hxt => hx ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1 hxt)
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hvt
    exact htx (Finset.mem_insert_self _ _)
  rw [he, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn]
  intro t ht u hu h
  have hxt := hfresh t (Finset.mem_filter.mp ht).1
  have hxu := hfresh u (Finset.mem_filter.mp hu).1
  simpa only [Finset.erase_insert hxt, Finset.erase_insert hxu] using congrArg (fun v => v.erase x) h


private def optionPoint {ι G : Type*} [Zero G] (a : ι → G) : Option ι → G
  | none => 0
  | some i => a i

private theorem zeroCount_pad {ι G : Type*} [AddCommMonoid G] [DecidableEq G] [DecidableEq ι]
    (s : Finset ι) (a : ι → G) (k : ℕ) (hk : 0 < k) :
    zeroCount (insert none (s.map Function.Embedding.some)) (optionPoint a) k =
      zeroCount s a k + zeroCount s a (k-1) := by
  classical
  have hn : none ∉ s.map Function.Embedding.some := by simp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [zeroCount_insert_zero hn _ rfl, zeroCount_map, zeroCount_map]
  rfl

theorem count_relation_at_three_sub_three {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 3*p-3)
    (a : ι → Fin 2 → ZMod p) :
    (1 : ZMod p) - (zeroCount s a (p-1) : ZMod p) - (zeroCount s a p : ZMod p) +
      (zeroCount s a (2*p-1) : ZMod p) + (zeroCount s a (2*p) : ZMod p) = 0 := by
  classical
  let S := insert none (s.map Function.Embedding.some)
  have hS : S.card = 3*p-2 := by
    rw [Finset.card_insert_of_notMem (by simp : none ∉ s.map Function.Embedding.some),
      Finset.card_map, hs]
    have := hp.two_le
    omega
  have hp2 := hp.two_le
  have h := count_relation_near_three hp ho (show 3*p-2 ≤ S.card by omega)
    (show S.card < 3*p by omega) (optionPoint a)
  dsimp only [S] at h
  rw [zeroCount_pad _ _ p hp.pos, zeroCount_pad _ _ (2*p) (Nat.mul_pos (by decide) hp.pos),
    Nat.cast_add, Nat.cast_add] at h
  linear_combination h

theorem count_relation_shifted_four {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3)
    (a : ι → Fin 2 → ZMod p) :
    (zeroCount s a (p-1) : ZMod p) - (zeroCount s a (2*p-1) : ZMod p) +
      (zeroCount s a (3*p-1) : ZMod p) = 0 := by
  classical
  let S := insert none (s.map Function.Embedding.some)
  have hS : S.card = 4*p-2 := by
    rw [Finset.card_insert_of_notMem (by simp : none ∉ s.map Function.Embedding.some),
      Finset.card_map, hs]
    have := hp.two_le
    omega
  have hn : 3 ≤ p := by have := hp.two_le; obtain ⟨k,hk⟩ := ho; omega
  have h := signed_zero_count_multiples hp ho (show (2+1)*(p-1) < S.card by omega) (optionPoint a)
  have hd : S.card / p = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hd] at h
  have hneg : (-1 : ZMod p)^3 = -1 := (show Odd (3 : ℕ) by decide).neg_one_pow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, one_mul, zeroCount_zero,
    Nat.cast_one, pow_zero, pow_one, neg_one_sq, hneg, zero_add, neg_mul] at h
  dsimp only [S] at h
  rw [zeroCount_pad _ _ p hp.pos, zeroCount_pad _ _ (2*p) (by omega),
    zeroCount_pad _ _ (3*p) (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_add] at h
  have h0 := count_relation_four hp ho hs a
  linear_combination h0 - h


theorem sum_zero_counts_over_subsets {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) {k m : ℕ} (hkm : k ≤ m) :
    (∑ u ∈ s.powersetCard m, zeroCount u a k) =
      zeroCount s a k * (s.card-k).choose (m-k) := by
  classical
  let Z := (s.powersetCard k).filter fun t => ∑ i ∈ t, a i = 0
  have hcard (u : Finset ι) (hu : u ⊆ s) : zeroCount u a k = (Z.filter (· ⊆ u)).card := by
    unfold zeroCount
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Z]
    exact ⟨fun ⟨⟨htu,htk⟩,hzero⟩ => ⟨⟨⟨htu.trans hu,htk⟩,hzero⟩,htu⟩,
      fun ⟨⟨⟨_,htk⟩,hzero⟩,htu⟩ => ⟨⟨htu,htk⟩,hzero⟩⟩
  calc
    _ = ∑ u ∈ s.powersetCard m, ∑ t ∈ Z, if t ⊆ u then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hcard u (Finset.mem_powersetCard.mp hu).1, Finset.sum_boole]
      rfl
    _ = ∑ t ∈ Z, ∑ u ∈ s.powersetCard m, if t ⊆ u then 1 else 0 := Finset.sum_comm
    _ = _ := by
      change _ = Z.card * _
      apply Finset.sum_const_nat
      intro t ht
      obtain ⟨hts,htk⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
      rw [Finset.sum_boole, Finset.card_filter_powersetCard_subset t s m hts (by omega), htk]
      rfl


private theorem choose_two_digits {p r t : ℕ} (hp : p.Prime) (hr : r < p) (ht : t < p) (a b : ℕ) :
    ((p*a+r).choose (p*b+t) : ZMod p) = (r.choose t : ZMod p) * (a.choose b : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*a+r) (k:=p*b+t))
  simpa only [Nat.mul_add_mod, Nat.mul_add_div hp.pos, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht,
    Nat.div_eq_of_lt hr, Nat.div_eq_of_lt ht, Nat.add_zero, Nat.cast_mul] using h

theorem averaged_count_relation {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3) (a : ι → Fin 2 → ZMod p) :
    (3 : ZMod p) - 2 * (zeroCount s a (p-1) : ZMod p) - 2 * (zeroCount s a p : ZMod p) +
      (zeroCount s a (2*p-1) : ZMod p) + (zeroCount s a (2*p) : ZMod p) = 0 := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases ho with ⟨c,hc⟩; omega
  let m := 3*p-3
  have hsum : (∑ u ∈ s.powersetCard m,
      ((1 : ZMod p) - (zeroCount u a (p-1) : ZMod p) - (zeroCount u a p : ZMod p) +
      (zeroCount u a (2*p-1) : ZMod p) + (zeroCount u a (2*p) : ZMod p))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact count_relation_at_three_sub_three hp ho (Finset.mem_powersetCard.mp hu).2 a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Finset.card_powersetCard] at hsum
  simp only [← Nat.cast_sum] at hsum
  rw [sum_zero_counts_over_subsets s a (k := p-1) (by dsimp [m]; omega),
    sum_zero_counts_over_subsets s a (k := p) (by dsimp [m]; omega),
    sum_zero_counts_over_subsets s a (k := 2*p-1) (by dsimp [m]; omega),
    sum_zero_counts_over_subsets s a (k := 2*p) (by dsimp [m]; omega)] at hsum
  have hr2 : p - 2 < p := by omega
  have hr3 : p - 3 < p := by omega
  have ha0 : (s.card.choose m : ZMod p) = 3 := by
    have h := choose_two_digits hp hr3 hr3 3 2
    have h1 : p*3+(p-3) = s.card := by omega
    have h2 : p*2+(p-3) = m := by dsimp [m]; omega
    rw [h1,h2,Nat.choose_self,Nat.cast_one,one_mul] at h
    simpa only [show (3 : ℕ).choose 2 = 3 by decide, Nat.cast_ofNat] using h
  have ha1 : ((s.card-(p-1)).choose (m-(p-1)) : ZMod p) = 2 := by
    have h := choose_two_digits hp hr2 hr2 2 1
    have h1 : p*2+(p-2) = s.card-(p-1) := by omega
    have h2 : p+(p-2) = m-(p-1) := by dsimp [m]; omega
    rw [h1,mul_one,h2,Nat.choose_self,Nat.cast_one,one_mul,Nat.choose_one_right,Nat.cast_ofNat] at h
    exact h
  have ha2 : ((s.card-p).choose (m-p) : ZMod p) = 2 := by
    have h := choose_two_digits hp hr3 hr3 2 1
    have h1 : p*2+(p-3) = s.card-p := by omega
    have h2 : p+(p-3) = m-p := by dsimp [m]; omega
    rw [h1,mul_one,h2,Nat.choose_self,Nat.cast_one,one_mul,Nat.choose_one_right,Nat.cast_ofNat] at h
    exact h
  have ha3 : ((s.card-(2*p-1)).choose (m-(2*p-1)) : ZMod p) = 1 := by
    have h := choose_two_digits hp hr2 hr2 1 0
    have h1 : p+(p-2) = s.card-(2*p-1) := by omega
    have h2 : p-2 = m-(2*p-1) := by dsimp [m]; omega
    rw [mul_one,mul_zero,zero_add,h1,h2,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,mul_one] at h
    exact h
  have ha4 : ((s.card-2*p).choose (m-2*p) : ZMod p) = 1 := by
    have h := choose_two_digits hp hr3 hr3 1 0
    have h1 : p+(p-3) = s.card-2*p := by omega
    have h2 : p-3 = m-2*p := by dsimp [m]; omega
    rw [mul_one,mul_zero,zero_add,h1,h2,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,mul_one] at h
    exact h
  simp only [Nat.cast_mul,ha0,ha1,ha2,ha3,ha4,mul_one] at hsum
  linear_combination hsum


private theorem count_partitions {ι G : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
    (s : Finset ι) (a : ι → G) (k l : ℕ) :
    (∑ A ∈ (s.powersetCard k).filter (fun t => ∑ i ∈ t, a i = 0),
      zeroCount (s \ A) a l) =
    ∑ D ∈ (s.powersetCard (k+l)).filter (fun t => ∑ i ∈ t, a i = 0),
      zeroCount D a l := by
  classical
  let Z := fun (U : Finset ι) (m : ℕ) => (U.powersetCard m).filter (fun t => ∑ i ∈ t, a i = 0)
  have hZ {U t : Finset ι} {m : ℕ} : t ∈ Z U m ↔ t ⊆ U ∧ t.card = m ∧ ∑ i ∈ t, a i = 0 := by
    simp only [Z, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]
  change (∑ A ∈ Z s k, (Z (s \ A) l).card) = ∑ D ∈ Z s (k+l), (Z D l).card
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  apply Finset.card_bij (fun item _ => ⟨item.1 ∪ item.2, item.2⟩)
  · intro item hi
    obtain ⟨hA,hC⟩ := Finset.mem_sigma.mp hi
    obtain ⟨hAs,hAk,hA0⟩ := hZ.mp hA
    obtain ⟨hCs,hCl,hC0⟩ := hZ.mp hC
    have hd : Disjoint item.1 item.2 :=
      Finset.disjoint_left.mpr fun _ ha hc => (Finset.mem_sdiff.mp (hCs hc)).2 ha
    refine Finset.mem_sigma.mpr ⟨hZ.mpr ⟨Finset.union_subset hAs (hCs.trans Finset.sdiff_subset), ?_, ?_⟩,
      hZ.mpr ⟨Finset.subset_union_right,hCl,hC0⟩⟩
    · rw [Finset.card_union_of_disjoint hd,hAk,hCl]
    · rw [Finset.sum_union hd,hA0,hC0,add_zero]
  · intro i hi j hj h
    have hProjection := congrArg (fun t : Σ _ : Finset ι, Finset ι => t.2) h
    have hC : i.2 = j.2 := hProjection
    have hD : i.1 ∪ i.2 = j.1 ∪ j.2 := congrArg Sigma.fst h
    have hiC := (hZ.mp (Finset.mem_sigma.mp hi).2).1
    have hjC := (hZ.mp (Finset.mem_sigma.mp hj).2).1
    have hiDis : Disjoint i.1 i.2 :=
      Finset.disjoint_left.mpr fun _ ha hc => (Finset.mem_sdiff.mp (hiC hc)).2 ha
    have hjDis : Disjoint j.1 j.2 :=
      Finset.disjoint_left.mpr fun _ ha hc => (Finset.mem_sdiff.mp (hjC hc)).2 ha
    have hA : i.1 = j.1 := calc
      _ = (i.1 ∪ i.2) \ i.2 := (Finset.union_sdiff_cancel_right hiDis).symm
      _ = (j.1 ∪ j.2) \ j.2 := by rw [hD,hC]
      _ = _ := Finset.union_sdiff_cancel_right hjDis
    exact Sigma.ext hA (heq_of_eq hC)
  · intro item hi
    obtain ⟨hD,hC⟩ := Finset.mem_sigma.mp hi
    obtain ⟨hDs,hDm,hD0⟩ := hZ.mp hD
    obtain ⟨hCd,hCl,hC0⟩ := hZ.mp hC
    refine ⟨⟨item.1 \ item.2,item.2⟩, Finset.mem_sigma.mpr ⟨hZ.mpr ⟨Finset.sdiff_subset.trans hDs,?_,?_⟩,
      hZ.mpr ⟨?_,hCl,hC0⟩⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hCd,hDm,hCl]
      omega
    · simpa only [hD0,hC0,add_zero] using Finset.sum_sdiff (f := a) hCd
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hDs (hCd hx),fun hn => (Finset.mem_sdiff.mp hn).2 hx⟩
    · exact Sigma.ext (Finset.sdiff_union_of_subset hCd) (heq_of_eq rfl)

theorem equal_counts_of_no_p {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3) (a : ι → Fin 2 → ZMod p)
    (hnos : ¬ ∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, a i = 0) :
    (zeroCount s a (p-1) : ZMod p) = (zeroCount s a (3*p-1) : ZMod p) := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨m,hm⟩ := ho; omega
  have hsmall (U : Finset ι) (hU : U ⊆ s) (hlo : 3*p-2 ≤ U.card) (hhi : U.card < 3*p) :
      (zeroCount U a (2*p) : ZMod p) = -1 := by
    have h := count_relation_near_three hp ho hlo hhi a
    have hz : zeroCount U a p = 0 := (zeroCount_eq_zero_iff ..).mpr fun ⟨T,hT,ht,hz⟩ =>
      hnos ⟨T,hT.trans hU,ht,hz⟩
    rw [hz,Nat.cast_zero,sub_zero] at h
    linear_combination h
  have hcast := congrArg (fun n : ℕ => (n : ZMod p)) (count_partitions s a (p-1) (2*p))
  have harith : p-1+2*p = 3*p-1 := by omega
  rw [harith,Nat.cast_sum,Nat.cast_sum] at hcast
  have hleft : (∑ A ∈ (s.powersetCard (p-1)).filter (fun t => ∑ i ∈ t, a i = 0),
      (zeroCount (s \ A) a (2*p) : ZMod p)) = -(zeroCount s a (p-1) : ZMod p) := by
    trans ∑ _A ∈ (s.powersetCard (p-1)).filter (fun t => ∑ i ∈ t, a i = 0), (-1 : ZMod p)
    · apply Finset.sum_congr rfl
      intro A hA
      obtain ⟨hAs,hAc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
      apply hsmall _ Finset.sdiff_subset
      · rw [Finset.card_sdiff_of_subset hAs,hs,hAc]; omega
      · rw [Finset.card_sdiff_of_subset hAs,hs,hAc]; omega
    · rw [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
      rfl
  have hright : (∑ D ∈ (s.powersetCard (3*p-1)).filter (fun t => ∑ i ∈ t, a i = 0),
      (zeroCount D a (2*p) : ZMod p)) = -(zeroCount s a (3*p-1) : ZMod p) := by
    trans ∑ _D ∈ (s.powersetCard (3*p-1)).filter (fun t => ∑ i ∈ t, a i = 0), (-1 : ZMod p)
    · apply Finset.sum_congr rfl
      intro D hD
      obtain ⟨hDs,hDc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1
      exact hsmall _ hDs (by omega) (by omega)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
      rfl
  exact neg_injective (hleft.symm.trans (hcast.trans hright))

theorem zero_sum_card_dvd {ι : Type*} {s : Finset ι} {p d : ℕ}
    (hp : p.Prime) (short : (d + 1) * (p - 1) < s.card)
    (a : ι → Fin d → ZMod p) :
    ∃ t ⊆ s, t.Nonempty ∧ p ∣ t.card ∧ ∑ i ∈ t, a i = 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let weight : Option (Fin d) → ι → ZMod p
    | none => fun _ => 1
    | some j => fun i => a i j
  let family := fun j => moment s (weight j)
  let Solutions := {x : s → ZMod p // ∀ j, eval x (family j) = 0}
  let zero : Solutions := ⟨0, fun j => by
    simp [family, moment, map_sum, hp.one_lt, tsub_eq_zero_iff_le]⟩
  have hd : (∑ j, (family j).totalDegree) < Fintype.card s := by
    calc
      _ ≤ ∑ _j : Option (Fin d), (p - 1) :=
        Finset.sum_le_sum fun j _ => degree_moment _ _
      _ = (d + 1) * (p - 1) := by simp
      _ < _ := by simpa using short
  have hc : p ∣ Fintype.card Solutions :=
    char_dvd_card_solutions_of_fintype_sum_lt p hd
  have hpos : 0 < Fintype.card Solutions :=
    Fintype.card_pos_iff.mpr ⟨zero⟩
  obtain ⟨x,hx⟩ := Fintype.exists_ne_of_one_lt_card (hp.one_lt.trans_le (Nat.le_of_dvd hpos hc)) zero
  let T : Finset s := univ.filter (fun j => x.val j ≠ 0)
  let t := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have ht : t ⊆ s := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hT : T.Nonempty := by
    have hf : x.val ≠ 0 := by
      intro he
      exact hx (Subtype.ext he)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine ⟨t, ht, hT.map, ?_, ?_⟩
  · have hz := x.property none
    change eval x.val (moment s (fun _ => 1)) = 0 at hz
    rw [Finset.card_map, ← CharP.cast_eq_zero_iff (ZMod p), ← Finset.sum_boole]
    simpa only [moment, map_sum, map_smul, one_smul, map_pow, ZMod.pow_card_sub_one, eval_X] using hz
  · ext j
    have hz := x.property (some j)
    change eval x.val (moment s (fun i => a i j)) = 0 at hz
    change (∑ i ∈ t, a i) j = 0
    rw [Finset.sum_apply, Finset.sum_map]
    simpa [T, moment, ZMod.pow_card_sub_one, Finset.sum_filter] using hz

theorem two_dimensional_subset_of_zero_sum_3p {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (hs : s.card = 3 * p) (a : ι → Fin 2 → ZMod p)
    (hzero : ∑ i ∈ s, a i = 0) :
    ∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have hsnon : s.Nonempty := Finset.card_pos.mp (by have := hp.pos; omega)
  obtain ⟨j,hj⟩ := hsnon
  have hsize : (s.erase j).card = 3 * p - 1 := by rw [Finset.card_erase_of_mem hj, hs]
  have hshort : (2 + 1) * (p - 1) < (s.erase j).card := by
    have := hp.pos
    omega
  obtain ⟨t,ht,htnon,⟨k,hk⟩,hzero'⟩ := zero_sum_card_dvd hp hshort a
  have hts : t ⊆ s := ht.trans (Finset.erase_subset _ _)
  have hlt : t.card < 3 * p := (Finset.card_le_card ht).trans_lt (by have := hp.pos; omega)
  have hkp : 0 < k := by
    by_contra! h
    have := Finset.card_pos.mpr htnon
    have hz : k = 0 := by omega
    rw [hz, mul_zero] at hk
    omega
  have hk3 : k < 3 := by
    by_contra! hn
    have := Nat.mul_le_mul_left p hn
    rw [Nat.mul_comm p 3] at this
    omega
  by_cases h1 : k = 1
  · exact ⟨t, hts, by simpa [h1] using hk, hzero'⟩
  · have h2 : k = 2 := by omega
    refine ⟨s \ t, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hts, hs, hk, h2]
      omega
    · simpa only [hzero',add_zero,hzero] using Finset.sum_sdiff (f := a) hts

universe u

/-- Linear EGZ estimate for integer vectors, tested by divisibility in each coordinate. -/
def VectorEGZ (d coefficient n : ℕ) : Prop :=
  ∀ {ι : Type u} (s : Finset ι) (a : ι → Fin d → ℤ),
    coefficient * (n - 1) + 1 ≤ s.card →
    ∃ t ⊆ s, t.card = n ∧ ∀ j, (n : ℤ) ∣ ∑ i ∈ t, a i j

/-- The same coefficient works at a product of two positive moduli. -/
theorem vectorEGZ_mul {d coefficient m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmEGZ : VectorEGZ.{u} d coefficient m) (hnEGZ : VectorEGZ.{u} d coefficient n) :
    VectorEGZ.{u} d coefficient (m * n) := by
  classical
  intro ι s a hs
  have hsplit : m * n - 1 = (m - 1) * n + (n - 1) := by
    have h : (m - 1) * n + (n - 1) + 1 = m * n := calc
      _ = (m - 1) * n + n := by omega
      _ = ((m - 1) + 1) * n := by rw [Nat.add_mul, one_mul]
      _ = m * n := by rw [Nat.sub_add_cancel hm]
    omega
  rw [hsplit, Nat.mul_add, ← Nat.mul_assoc] at hs
  suffices ∀ k ≤ coefficient * (m - 1) + 1, ∃ A : Finset (Finset ι), A.card = k ∧
      (A : Set (Finset ι)).Pairwise _root_.Disjoint ∧
        ∀ t ∈ A, t ⊆ s ∧ t.card = n ∧ ∀ j, (n : ℤ) ∣ ∑ i ∈ t, a i j by
    obtain ⟨A,hA,hdis,hsub⟩ := this _ le_rfl
    let a' (t : Finset ι) (j : Fin d) : ℤ := (∑ i ∈ t, a i j) / n
    obtain ⟨B,hBA,hB,hzero⟩ := hmEGZ A a' hA.ge
    refine ⟨B.biUnion id, Finset.biUnion_subset.mpr (fun t ht => (hsub t (hBA ht)).1), ?_, ?_⟩
    · change (B.biUnion fun t => t).card = m * n
      rw [Finset.card_biUnion (hdis.mono hBA),
        Finset.sum_const_nat (fun t ht => (hsub t (hBA ht)).2.1), hB]
    · intro j
      change (↑(m * n) : ℤ) ∣ ∑ i ∈ (B.biUnion fun t => t), a i j
      rw [Finset.sum_biUnion (hdis.mono hBA), Int.natCast_mul, mul_comm,
        ← Int.dvd_div_iff_mul_dvd, Int.sum_div]
      · exact hzero j
      · exact fun t ht => (hsub t (hBA ht)).2.2 j
      · exact dvd_sum fun t ht => (hsub t (hBA ht)).2.2 j
  intro k hk
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨A,hA,hdis,hsub⟩ := ih (Nat.le_of_succ_le hk)
    have hused : (A.biUnion id).card ≤ k * n :=
      Finset.card_biUnion_le.trans_eq (by
        change (∑ t ∈ A, t.card) = k * n
        rw [Finset.sum_const_nat (fun t ht => (hsub t ht).2.1), hA])
    have hkN : k * n ≤ (coefficient * (m - 1)) * n :=
      Nat.mul_le_mul_right n (by omega)
    have hremain : coefficient * (n - 1) + 1 ≤ (s \ A.biUnion id).card :=
      (show coefficient * (n - 1) + 1 ≤ s.card - (A.biUnion id).card by omega).trans
        (Finset.le_card_sdiff ..)
    obtain ⟨t,ht,htn,htzero⟩ := hnEGZ (s \ A.biUnion id) a hremain
    have htA : t ∉ A := by
      intro htA
      have hempty := Finset.sdiff_disjoint.mono ht (Finset.subset_biUnion_of_mem id htA)
      have : t.card = 0 := Finset.card_eq_zero.mpr (disjoint_self.mp hempty)
      omega
    refine ⟨A.cons t htA, by rw [Finset.card_cons,hA], ?_, ?_⟩
    · simp only [Finset.cons_eq_insert, Finset.coe_insert, Set.pairwise_insert_of_symm, Finset.mem_coe, ne_eq]
      exact ⟨hdis, fun b hb _ => Finset.sdiff_disjoint.mono ht (Finset.subset_biUnion_of_mem id hb)⟩
    · simp only [Finset.cons_eq_insert, Finset.mem_insert, forall_eq_or_imp, and_assoc]
      exact ⟨ht.trans Finset.sdiff_subset, htn, htzero, hsub⟩

theorem vectorEGZ_of_prime {d coefficient : ℕ}
    (prime_case : ∀ p, p.Prime → VectorEGZ.{u} d coefficient p) :
    ∀ n, 1 ≤ n → VectorEGZ.{u} d coefficient n := by
  intro n
  induction n using Nat.prime_composite_induction with
  | zero => omega
  | one =>
    intro _ ι s a hs
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by simpa using hs)
    exact ⟨{i}, Finset.singleton_subset_iff.mpr hi, Finset.card_singleton _, fun j => by simp⟩
  | prime p hp => exact fun _ => prime_case p hp
  | composite m hm ihm n hn ihn =>
    exact fun _ => vectorEGZ_mul (by omega) (by omega) (ihm (by omega)) (ihn (by omega))


theorem vectorEGZ_of_zmod {d coefficient n : ℕ}
    (h : ∀ {ι : Type u} (s : Finset ι) (a : ι → Fin d → ZMod n),
      coefficient * (n - 1) + 1 ≤ s.card →
      ∃ t ⊆ s, t.card = n ∧ ∑ i ∈ t, a i = 0) :
    VectorEGZ.{u} d coefficient n := by
  intro ι s a hs
  obtain ⟨t,ht,hcard,hzero⟩ := h s (fun i j => (a i j : ZMod n)) hs
  refine ⟨t, ht, hcard, fun j => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hj := congrFun hzero j
  simpa only [Finset.sum_apply, Int.cast_sum, Pi.zero_apply] using hj

theorem vectorEGZ_to_zmod {d coefficient n : ℕ}
    (h : VectorEGZ.{u} d coefficient n) {ι : Type u}
    (s : Finset ι) (a : ι → Fin d → ZMod n) (hs : coefficient * (n - 1) + 1 ≤ s.card) :
    ∃ t ⊆ s, t.card = n ∧ ∑ i ∈ t, a i = 0 := by
  obtain ⟨t,ht,hcard,hzero⟩ := h s (fun i j => (a i j).cast) hs
  refine ⟨t, ht, hcard, ?_⟩
  ext j
  have hj := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i ∈ t, (a i j).cast) n).mpr (hzero j)
  simpa only [Finset.sum_apply, Int.cast_sum, ZMod.intCast_cast, ZMod.cast_id, Pi.zero_apply] using hj


/-- Reiher's odd-prime argument, using counts of indexed zero-sum subsets.
    Reference: https://arxiv.org/abs/1603.06161 -/
theorem kemnitz_odd_prime {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3) (a : ι → Fin 2 → ZMod p) :
    ∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  by_contra hn
  have h0 := count_relation_four hp ho hs a
  have h1 := count_relation_shifted_four hp ho hs a
  have h2 := averaged_count_relation hp ho hs a
  have he := equal_counts_of_no_p hp ho hs a hn
  have hlast : (2 : ZMod p) - (zeroCount s a p : ZMod p) + (zeroCount s a (3*p) : ZMod p) = 0 := by
    linear_combination h2 + h1 - h0 + he
  have hNp : zeroCount s a p = 0 := (zeroCount_eq_zero_iff ..).mpr hn
  have hN3p : zeroCount s a (3*p) = 0 := (zeroCount_eq_zero_iff ..).mpr fun ⟨t,ht,hc,hz⟩ => by
    obtain ⟨u,hu,hcard,hu0⟩ := two_dimensional_subset_of_zero_sum_3p hp hc a hz
    exact hn ⟨u,hu.trans ht,hcard,hu0⟩
  rw [hNp,hN3p,Nat.cast_zero,sub_zero,add_zero] at hlast
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨m,hm⟩ := ho; omega
  have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hlast
  have := Nat.le_of_dvd (show 0 < 2 by decide) hdiv
  omega

private theorem kemnitz_two {ι : Type*} {s : Finset ι}
    (hs : 5 ≤ s.card) (a : ι → Fin 2 → ZMod 2) :
    ∃ t ⊆ s, t.card = 2 ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have hi : ¬ Function.Injective (fun i : s => a i.val) := by
    intro he
    have h := Fintype.card_le_of_injective (fun i : s => a i.val) he
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
    omega
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hi
  have huv : u.val ≠ v.val := fun h => hne (Subtype.ext h)
  have hu : u.val ∉ ({v.val} : Finset ι) := by simpa only [Finset.mem_singleton] using huv
  refine ⟨{u.val,v.val}, Finset.insert_subset_iff.mpr ⟨u.property,Finset.singleton_subset_iff.mpr v.property⟩,
    by rw [Finset.card_insert_of_notMem hu, Finset.card_singleton], ?_⟩
  rw [Finset.sum_insert hu, Finset.sum_singleton, he]
  ext j
  change a v.val j + a v.val j = 0
  have hzero : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul,hzero,zero_mul]

theorem kemnitz_vector_prime (p : ℕ) (hp : p.Prime) : VectorEGZ.{u} 2 4 p := by
  apply vectorEGZ_of_zmod
  intro ι s a hs
  rcases hp.eq_two_or_odd with (rfl | ho)
  · exact kemnitz_two hs a
  · have hle : 4*p-3 ≤ s.card := by have := hp.two_le; omega
    obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq hle
    obtain ⟨t,ht,htc,hz⟩ := kemnitz_odd_prime hp (Nat.odd_iff.mpr ho) hc a
    exact ⟨t,ht.trans hU,htc,hz⟩

theorem kemnitz {n : ℕ} (hn : 1 ≤ n) {ι : Type*} {s : Finset ι}
    (hs : 4*(n-1)+1 ≤ s.card) (a : ι → Fin 2 → ZMod n) :
    ∃ t ⊆ s, t.card = n ∧ ∑ i ∈ t, a i = 0 :=
  vectorEGZ_to_zmod (vectorEGZ_of_prime kemnitz_vector_prime n hn) s a hs


theorem kemnitz_pair {n m : ℕ} (hn : 1 ≤ n) (hm : 4*(n-1)+1 ≤ m)
    (a : Fin m → ZMod n × ZMod n) :
    ∃ t : Finset (Fin m), t.card = n ∧ ∑ i ∈ t, a i = 0 := by
  let v (i : Fin m) (j : Fin 2) := if j = 0 then (a i).1 else (a i).2
  obtain ⟨t,_,ht,hv⟩ := kemnitz (s := Finset.univ) hn (by simpa only [Finset.card_univ,Fintype.card_fin] using hm) v
  refine ⟨t,ht,?_⟩
  apply Prod.ext
  · change AddMonoidHom.fst (ZMod n) (ZMod n) (∑ i ∈ t, a i) = 0
    rw [map_sum]
    simpa [v, Finset.sum_apply] using congrFun hv (0 : Fin 2)
  · change AddMonoidHom.snd (ZMod n) (ZMod n) (∑ i ∈ t, a i) = 0
    rw [map_sum]
    simpa [v, Finset.sum_apply] using congrFun hv (1 : Fin 2)

end ClassicalEgzDonor

namespace ErdosGinzburgZivDag.DimensionOneClassicalEgzWitness

open Specs

theorem dim_one_classical_egz_ok : DimensionOneClassicalEgzWitnessSpec := by
  intro n hn f
  let a (i : Fin (4 ^ 1 * (n - 1) + 1)) : ZMod n × ZMod n := (f i 0, 0)
  have hlen : 4 * (n - 1) + 1 ≤ 4 ^ 1 * (n - 1) + 1 := by norm_num
  obtain ⟨t, ht, hx⟩ := ClassicalEgzDonor.kemnitz_pair (by omega : 1 ≤ n) hlen a
  refine ⟨t, ht, fun j => ?_⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  have hs := congrArg (AddMonoidHom.fst (ZMod n) (ZMod n)) hx
  have hz : ((∑ i ∈ t, f i 0 : ℕ) : ZMod n) = 0 := by
    rw [map_sum, map_zero] at hs
    rw [Nat.cast_sum]
    exact hs
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)


end ErdosGinzburgZivDag.DimensionOneClassicalEgzWitness


open scoped Classical

namespace ErdosGinzburgZivDag.MultiplicativeModulusLiftAdapter

private theorem packBlocks {α : Type} [DecidableEq α] (a t : ℕ) (good : Finset α → Prop)
    (select : ∀ W : Finset α, t ≤ W.card → ∃ S ⊆ W, S.card = a ∧ good S) :
    ∀ k (W : Finset α), a*k+t ≤ W.card →
      ∃ B : Fin (k+1) → Finset α,
        (∀ i, B i ⊆ W ∧ (B i).card = a ∧ good (B i)) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  intro k
  induction k with
  | zero =>
    intro W hW
    obtain ⟨S,hS,hcard,hgood⟩ := select W (by simpa using hW)
    exact ⟨fun _ => S, fun _ => ⟨hS,hcard,hgood⟩,
      fun i j h => (h (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))).elim⟩
  | succ k ih =>
    intro W hW
    obtain ⟨S,hS,hcard,hgood⟩ := select W (by omega)
    have hremaining : a*k+t ≤ (W \ S).card := by
      rw [Finset.card_sdiff_of_subset hS, hcard]
      rw [Nat.mul_succ] at hW
      omega
    obtain ⟨B,hB,hdisj⟩ := ih (W \ S) hremaining
    have firstDisjoint (i : Fin (k+1)) : Disjoint S (B i) := by
      rw [Finset.disjoint_left]
      intro x hxs hxb
      exact (Finset.mem_sdiff.mp ((hB i).1 hxb)).2 hxs
    refine ⟨Fin.cons S B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (show S ⊆ W ∧ S.card = a ∧ good S from ⟨hS,hcard,hgood⟩)
      · have hj := hB j
        simp only [Fin.cons_succ]
        exact ⟨hj.1.trans Finset.sdiff_subset,hj.2⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j _ => ?_) j
        · exact fun h => (h rfl).elim
        · simpa using firstDisjoint j
      · intro j
        refine Fin.cases ?_ (fun j h => ?_) j
        · intro _
          simpa using (firstDisjoint i).symm
        · simpa using hdisj i j (fun e => h (congrArg Fin.succ e))
theorem multiplicative_modulus_egz_lift_ok : ErdosGinzburgZivDag.Specs.MultiplicativeModulusLiftAdapterSpec := by
  intro d a b _haDim ha hb hA hB f
  classical
  let α := Fin (4^d*(a*b-1)+1)
  let t := 4^d*(a-1)+1
  let k := 4^d*(b-1)
  let good (S : Finset α) := ∀ j : Fin d, (S.sum fun i => f i j) % a = 0
  have select (W : Finset α) (hW : t ≤ W.card) :
      ∃ S ⊆ W, S.card = a ∧ good S := by
    obtain ⟨T,hTW,hT⟩ := Finset.exists_subset_card_eq hW
    let e := (T.equivFinOfCardEq hT).symm
    let e' : Fin t ↪ α := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨S,hS,hzero⟩ := hA fun i => f (e' i)
    refine ⟨S.map e', ?_, by simpa, ?_⟩
    · intro i hi
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
      exact hTW (e u).property
    · intro j
      rw [Finset.sum_map]
      exact hzero j
  have hm : a*(b-1)+(a-1) = a*b-1 := by
    have eh : a*(b-1)+a = a*b := by
      calc
        _ = a*((b-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
    omega
  have hcap : a*k+t ≤ (Finset.univ : Finset α).card := by
    apply le_of_eq
    change a*(4^d*(b-1))+(4^d*(a-1)+1) = (Finset.univ : Finset α).card
    rw [Finset.card_univ]
    simp only [α,Fintype.card_fin]
    rw [← hm]
    ring
  obtain ⟨B,hGood,hSeparate⟩ := packBlocks a t good select k Finset.univ hcap
  let divided (i : Fin (k+1)) (j : Fin d) := ((B i).sum fun x => f x j) / a
  obtain ⟨S,hS,hDiv⟩ := hB divided
  have hdisj : (S : Set (Fin (k+1))).PairwiseDisjoint B :=
    fun i _ j _ h => hSeparate i j h
  refine ⟨S.biUnion B, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj]
    simp only [show ∀ i, (B i).card = a from fun i => (hGood i).2.1]
    simp [hS, Nat.mul_comm]
  · intro j
    have haD (i : Fin (k+1)) : (B i).sum (fun x => f x j) = a * divided i j := by
      have hz : a ∣ (B i).sum (fun x => f x j) :=
        Nat.dvd_of_mod_eq_zero ((hGood i).2.2 j)
      simpa [divided, Nat.mul_comm] using (Nat.div_mul_cancel hz).symm
    have hbD : b ∣ S.sum (fun i => divided i j) := Nat.dvd_of_mod_eq_zero (hDiv j)
    rw [Finset.sum_biUnion hdisj]
    simp_rw [haD]
    rw [← Finset.mul_sum]
    exact Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_left a hbD)

end ErdosGinzburgZivDag.MultiplicativeModulusLiftAdapter


open scoped Classical

namespace ErdosGinzburgZivDag.OddPrimeModulusHighDimEgzGate


theorem odd_prime_high_dim_egz_gate_ok : ErdosGinzburgZivDag.Specs.OddPrimeModulusHighDimEgzGateSpec := by
  intro htwo hone hmul hprime d n hd hn
  change Specs.HasZeroSumNSubset d n
  by_cases hdim : d = 1
  · subst d
    exact hone n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases htwo' : n = 2
    · subst n
      exact htwo d hd
    by_cases hp : n.Prime
    · exact hprime d n (by omega) hp (by omega)
    obtain ⟨a,⟨b,hab⟩,ha,halt⟩ := Nat.exists_dvd_of_not_prime2 hn hp
    have hb : 2 ≤ b := by
      by_contra! h
      have hh : b = 0 ∨ b = 1 := by omega
      rcases hh with rfl|rfl <;> simp_all
    have hblt : b < n := by
      have hh := Nat.mul_le_mul_right b ha
      omega
    rw [hab]
    exact hmul d a b hd ha hb (ih a halt ha) (ih b hblt hb)

end ErdosGinzburgZivDag.OddPrimeModulusHighDimEgzGate


namespace SharpBounds

theorem target_theorem : target_conjecture := by
  exact ErdosGinzburgZivDag.OddPrimeModulusHighDimEgzGate.odd_prime_high_dim_egz_gate_ok
    ErdosGinzburgZivDag.ModTwoAllDimensionsPigeonholeEliminator.mod_two_all_dim_egz_ok
    ErdosGinzburgZivDag.DimensionOneClassicalEgzWitness.dim_one_classical_egz_ok
    ErdosGinzburgZivDag.MultiplicativeModulusLiftAdapter.multiplicative_modulus_egz_lift_ok
    (fun d p hd hp _ => Mode5EGZ.odd_prime_for_locked_egz d p (by omega) hp)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

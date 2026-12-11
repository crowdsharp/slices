/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.HadamardVerifiedConsecutive4kPrefixBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : HadamardVerifiedConsecutive4kPrefixBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/hadamard-verified-consecutive-4k-prefix/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Consecutive Verified Hadamard Orders Prefix K (∀ 1 ≤ k ≤ C, Had(4k) Exists) (`hadamard-verified-consecutive-4k-prefix`):
    Largest consecutive prefix C such that 4k × 4k Hadamard matrices exist for all 1 ≤ k ≤ C. -/
def HadamardVerifiedConsecutive4kPrefixBound (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ C →
    ∃ H : Fin (4 * k) → Fin (4 * k) → ℤ,
      (∀ i j : Fin (4 * k), H i j = 1 ∨ H i j = -1) ∧
      (∀ i₁ i₂ : Fin (4 * k),
        (∑ j : Fin (4 * k), H i₁ j * H i₂ j) = (if i₁ = i₂ then (4 * k : ℤ) else 0))

private theorem tensorHad (m n : ℕ) (H1 : Fin m → Fin m → ℤ) (H2 : Fin n → Fin n → ℤ)
    (s1 : ∀ i j, H1 i j = 1 ∨ H1 i j = -1)
    (h1 : ∀ i₁ i₂, (∑ j, H1 i₁ j * H1 i₂ j) = (if i₁ = i₂ then (m:ℤ) else 0))
    (s2 : ∀ u v, H2 u v = 1 ∨ H2 u v = -1)
    (h2 : ∀ u₁ u₂, (∑ v, H2 u₁ v * H2 u₂ v) = (if u₁ = u₂ then (n:ℤ) else 0)) :
    ∃ H : Fin (m*n) → Fin (m*n) → ℤ,
      (∀ a b, H a b = 1 ∨ H a b = -1) ∧
      (∀ a₁ a₂, (∑ b, H a₁ b * H a₂ b) = (if a₁ = a₂ then ((m*n:ℕ):ℤ) else 0)) := by
  let e : Fin (m*n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let H (a b : Fin (m*n)) := H1 (e a).1 (e b).1 * H2 (e a).2 (e b).2
  refine ⟨H,?_,?_⟩
  · intro a b
    rcases s1 (e a).1 (e b).1 with ha | ha <;>
      rcases s2 (e a).2 (e b).2 with hb | hb <;> simp [H,ha,hb]
  · intro a b
    let f (i : Fin m) := H1 (e a).1 i * H1 (e b).1 i
    let g (i : Fin n) := H2 (e a).2 i * H2 (e b).2 i
    have hf : (∑ i, f i) = if (e a).1 = (e b).1 then (m:ℤ) else 0 := h1 _ _
    have hg : (∑ i, g i) = if (e a).2 = (e b).2 then (n:ℤ) else 0 := h2 _ _
    calc
      (∑ i, H a i * H b i) = ∑ i, f (e i).1 * g (e i).2 :=
        Finset.sum_congr rfl (fun i _ => by dsimp [H,f,g]; ring)
      _ = ∑ p : Fin m × Fin n, f p.1 * g p.2 := e.sum_comp (fun p => f p.1 * g p.2)
      _ = (∑ i, f i) * (∑ i, g i) := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by
        rw [hf,hg]
        by_cases ha : a=b
        · subst b
          simp
        · rw [ite_eq_right ha]
          by_cases hfst : (e a).1=(e b).1
          · have hsnd : (e a).2 ≠ (e b).2 := fun hs => ha (e.injective (Prod.ext hfst hs))
            simp [hfst,hsnd]
          · simp [hfst]


section FieldConstruction
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem char_translate (a : F) (hchar : ringChar F ≠ 2) :
    (∑ x : F, quadraticChar F (x-a)) = 0 := by
  calc
    _ = ∑ x : F, quadraticChar F x :=
      (Equiv.subRight a).sum_comp (quadraticChar F)
    _ = _ := quadraticChar_sum_zero hchar

private theorem char_corr_shift (a : F) (ha : a ≠ 0) (hchar : ringChar F ≠ 2) :
    (∑ x : F, quadraticChar F x * quadraticChar F (x+a)) = -1 := by
  let f (x : F) := if x=0 then 1 else 1+a/x
  have fn (x : F) (hx : x ≠ 0) : f x ≠ 1 := by
    dsimp [f]
    rw [ite_eq_right hx]
    intro h
    exact div_ne_zero ha hx (by simpa using add_left_cancel (h.trans (add_zero (1:F)).symm))
  have hf : Function.Injective f := by
    intro x y h
    by_cases hx : x=0
    · subst x
      have he : f y = 1 := h.symm.trans (by simp [f])
      by_contra hy
      exact fn y (Ne.symm hy) he
    · by_cases hy : y=0
      · subst y
        exact (fn x hx (h.trans (by simp [f]))).elim
      · have h' : a/x = a/y := by
          apply add_left_cancel (a := (1:F))
          simpa [f,hx,hy] using h
        apply (mul_right_inj' ha).mp
        have hc : a*y = a*x := (div_eq_div_iff hx hy).mp h'
        exact hc.symm
  let e : F ≃ F := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have point (x : F) :
      quadraticChar F x * quadraticChar F (x+a) = quadraticChar F (e x) -
        (if x=0 then 1 else 0) := by
    change _ = quadraticChar F (f x) - _
    by_cases hx : x=0
    · subst x
      simp [f]
    · have he : x*(x+a) = x^2 * f x := by
        dsimp [f]
        rw [ite_eq_right hx]
        field_simp
      rw [← map_mul, he, map_mul, quadraticChar_sq_one' hx, one_mul]
      simp [hx]
  simp_rw [point]
  rw [Finset.sum_sub_distrib,e.sum_comp (quadraticChar F),quadraticChar_sum_zero hchar]
  simp

private theorem char_corr (i k : F) (hik : i ≠ k) (hchar : ringChar F ≠ 2) :
    (∑ j : F, quadraticChar F (j-i) * quadraticChar F (j-k)) = -1 := by
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun j => quadraticChar F (j-i) * quadraticChar F (j-k))]
  change (∑ x : F, quadraticChar F (x+i-i) * quadraticChar F (x+i-k)) = -1
  simpa only [add_sub_cancel_right, add_sub_assoc, sub_self, add_zero] using
    char_corr_shift (i-k) (sub_ne_zero.mpr hik) hchar

private theorem char_sq_sum (i : F) :
    (∑ j : F, quadraticChar F (j-i) * quadraticChar F (j-i)) =
      (Fintype.card F:ℤ)-1 := by
  have point (j : F) : quadraticChar F (j-i) * quadraticChar F (j-i) =
      1-(if j=i then 1 else 0) := by
    by_cases h : j=i
    · simp [h]
    · rw [← pow_two,quadraticChar_sq_one (sub_ne_zero.mpr h)]
      simp [h]
  simp_rw [point]
  simp [Finset.sum_sub_distrib]

private def conference (η : ℤ) : Option F → Option F → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => η
  | some i, some j => quadraticChar F (j-i)

private theorem conf_diag (η : ℤ) (i : Option F) : conference η i i = 0 := by
  cases i <;> simp [conference]

private theorem conf_sign (η : ℤ) (hη : η=1 ∨ η = -1) (i j : Option F)
    (h : i ≠ j) : conference η i j=1 ∨ conference η i j = -1 := by
  cases i with
  | none => cases j <;> simp_all [conference]
  | some i =>
    cases j with
    | none => exact hη
    | some j =>
      have hij : j ≠ i := fun he => h (congrArg some he.symm)
      exact quadraticChar_dichotomy (sub_ne_zero.mpr hij)

private theorem conf_symmetry (η : ℤ) (hη : η*η=1)
    (hχ : quadraticChar F (-1)=η) (i j : Option F) :
    conference η j i = η * conference η i j := by
  cases i <;> cases j
  · simp [conference]
  · simp [conference]
  · exact hη.symm
  · rename_i i j
    simp only [conference]
    rw [show i-j = (-1:F) * (j-i) by ring,map_mul,hχ]

private theorem conf_dot (η : ℤ) (hη : η*η=1) (hχ : ringChar F ≠ 2)
    (i k : Option F) :
    (∑ j : Option F, conference η i j * conference η k j) =
      (if i=k then (Fintype.card F:ℤ) else 0) := by
  rw [Fintype.sum_option]
  cases i with
  | none =>
    cases k with
    | none => simp [conference]
    | some k => simpa [conference] using char_translate k hχ
  | some i =>
    cases k with
    | none => simpa [conference] using char_translate i hχ
    | some k =>
      simp only [conference,hη,Option.some.injEq]
      by_cases h : i=k
      · subst k
        rw [ite_eq_left rfl,char_sq_sum]
        ring
      · rw [ite_eq_right h,char_corr _ _ h hχ]
        norm_num

end FieldConstruction

private def diagEntry {ι : Type*} [DecidableEq ι] (i j : ι) : ℤ :=
  if i=j then 1 else 0

private def shiftDiag {ι : Type*} [DecidableEq ι] (A : ι → ι → ℤ) (s : ℤ) (i j : ι) :
    ℤ := A i j + s*diagEntry i j

private theorem sum_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (f : ι → ℤ) :
    (∑ j, diagEntry i j * f j) = f i := by
  simp [diagEntry,ite_mul]

private theorem dot_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℤ)
    (s t : ℤ) (i k : ι) :
    (∑ j, shiftDiag A s i j * shiftDiag A t k j) =
      (∑ j, A i j * A k j) + t*A i k + s*A k i + s*t*diagEntry i k := by
  calc
    _ = ∑ j, (A i j * A k j + t*(diagEntry k j * A i j) +
        s*(diagEntry i j * A k j) + (s*t)*(diagEntry i j*diagEntry k j)) :=
      Finset.sum_congr rfl (fun j _ => by unfold shiftDiag; ring)
    _ = _ := by
      have hdiag : diagEntry k i = diagEntry i k := by simp [diagEntry,eq_comm]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_diag, hdiag]

private def HasHadamard (n : ℕ) : Prop :=
  ∃ H : Fin n → Fin n → ℤ,
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    (∀ i k, (∑ j, H i j * H k j) = if i=k then (n:ℤ) else 0)

private theorem packHad {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (A : ι → ι → ℤ)
    (hsign : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hdot : ∀ i k, (∑ j, A i j * A k j) = if i=k then (n:ℤ) else 0) :
    HasHadamard n := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i j => A (e i) (e j),fun i j => hsign _ _,?_⟩
  intro i k
  calc
    _ = ∑ j, A (e i) j * A (e k) j := e.sum_comp (fun j => A (e i) j * A (e k) j)
    _ = _ := by rw [hdot]; simp only [e.injective.eq_iff]

section PaleyConstruction
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem shift_sign (η s : ℤ) (hη : η=1 ∨ η = -1) (hs : s=1 ∨ s = -1)
    (i j : Option F) :
    shiftDiag (conference η) s i j = 1 ∨ shiftDiag (conference η) s i j = -1 := by
  by_cases h : i=j
  · subst j
    simpa [shiftDiag,diagEntry,conf_diag] using hs
  · simpa [shiftDiag,diagEntry,h] using conf_sign η hη i j h

private theorem paleyTypeOne (hc : ringChar F ≠ 2) (hχ : quadraticChar F (-1) = -1) :
    HasHadamard (Fintype.card F+1) := by
  refine packHad (Fintype.card_option) (shiftDiag (conference (-1)) 1)
    (shift_sign (-1) 1 (Or.inr rfl) (Or.inl rfl)) ?_
  intro i k
  rw [dot_shift,conf_dot (-1) (by norm_num) hc,conf_symmetry (-1) (by norm_num) hχ i k]
  by_cases h : i=k <;> simp [diagEntry,h]

private theorem paleyTypeTwo (hc : ringChar F ≠ 2) (hχ : quadraticChar F (-1) = 1) :
    HasHadamard (2*(Fintype.card F+1)) := by
  let C : Option F → Option F → ℤ := conference 1
  let P := shiftDiag C 1
  let N := shiftDiag C (-1)
  let block : Fin 2 → Fin 2 → Option F → Option F → ℤ := ![![P,N],![N,fun i k => -P i k]]
  let H (a b : Fin 2 × Option F) := block a.1 b.1 a.2 b.2
  have hsym (i k : Option F) : C k i = C i k := by
    simpa [C] using conf_symmetry 1 (by norm_num) hχ i k
  have hD (i k : Option F) : (∑ j, C i j*C k j) = (Fintype.card F:ℤ)*diagEntry i k := by
    change (∑ j, conference 1 i j * conference 1 k j) = _
    rw [conf_dot 1 (by norm_num) hc]
    by_cases h : i=k <;> simp [diagEntry,h]
  have hPP (i k : Option F) : (∑ j, P i j*P k j) =
      ((Fintype.card F:ℤ)+1)*diagEntry i k+2*C i k := by
    dsimp [P]
    rw [dot_shift,hD,hsym i k]
    ring
  have hNN (i k : Option F) : (∑ j, N i j*N k j) =
      ((Fintype.card F:ℤ)+1)*diagEntry i k-2*C i k := by
    dsimp [N]
    rw [dot_shift,hD,hsym i k]
    ring
  have hPN (i k : Option F) : (∑ j, P i j*N k j) =
      ((Fintype.card F:ℤ)-1)*diagEntry i k := by
    dsimp [P,N]
    rw [dot_shift,hD,hsym i k]
    ring
  have hNP (i k : Option F) : (∑ j, N i j*P k j) =
      ((Fintype.card F:ℤ)-1)*diagEntry i k := by
    dsimp [P,N]
    rw [dot_shift,hD,hsym i k]
    ring
  have hP : ∀ i k, P i k=1 ∨ P i k = -1 := shift_sign 1 1 (Or.inl rfl) (Or.inl rfl)
  have hN : ∀ i k, N i k=1 ∨ N i k = -1 := shift_sign 1 (-1) (Or.inl rfl) (Or.inr rfl)
  refine packHad (by simp : Fintype.card (Fin 2 × Option F)=2*(Fintype.card F+1)) H ?_ ?_
  · rintro ⟨a,i⟩ ⟨b,k⟩
    fin_cases a <;> fin_cases b
    · exact hP i k
    · exact hN i k
    · exact hN i k
    · change -P i k = 1 ∨ -P i k = -1
      rcases hP i k with h | h <;> simp [h]
  · rintro ⟨a,i⟩ ⟨b,k⟩
    rw [Fintype.sum_prod_type,Fin.sum_univ_two]
    fin_cases a <;> fin_cases b
    · change (∑ j, P i j*P k j)+(∑ j, N i j*N k j) = _
      rw [hPP,hNN]
      by_cases hik : i=k <;> simp [diagEntry,hik] <;> ring
    · change (∑ j, P i j*N k j)+(∑ j, N i j*(-P k j)) = _
      simp [mul_neg,Finset.sum_neg_distrib,hPN,hNP]
    · change (∑ j, N i j*P k j)+(∑ j, (-P i j)*N k j) = _
      simp [neg_mul,Finset.sum_neg_distrib,hNP,hPN]
    · change (∑ j, N i j*N k j)+(∑ j, (-P i j)*(-P k j)) = _
      simp only [neg_mul_neg,hPP,hNN]
      by_cases hik : i=k <;> simp [diagEntry,hik] <;> ring

end PaleyConstruction

private theorem field_card (p r : ℕ) [Fact (Nat.Prime p)]
    [Fintype (GaloisField p r)] (hr : r ≠ 0) :
    Fintype.card (GaloisField p r) = p^r := by
  rw [← Nat.card_eq_fintype_card,GaloisField.card p r hr]

private theorem paleyOne (p r : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hr : r ≠ 0)
    (hmod : p^r%4=3) : HasHadamard (p^r+1) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let F := GaloisField p r
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hcard : Fintype.card F = p^r := field_card p r hr
  have hc : ringChar F ≠ 2 := by change ringChar (GaloisField p r) ≠ 2; rwa [ringChar.eq _ p]
  have he : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hc,hcard,ZMod.χ₄_nat_eq_if_mod_four]
    have ho : p^r%2=1 := by omega
    simp [hmod,ho]
  rw [← hcard]
  exact paleyTypeOne hc he

private theorem paleyTwo (p r : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hr : r ≠ 0)
    (hmod : p^r%4=1) : HasHadamard (2*(p^r+1)) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let F := GaloisField p r
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hcard : Fintype.card F = p^r := field_card p r hr
  have hc : ringChar F ≠ 2 := by change ringChar (GaloisField p r) ≠ 2; rwa [ringChar.eq _ p]
  have he : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one hc,hcard,ZMod.χ₄_nat_eq_if_mod_four]
    have ho : p^r%2=1 := by omega
    simp [hmod,ho]
  rw [← hcard]
  exact paleyTypeTwo hc he

private theorem hadTwo : HasHadamard 2 := by
  let H : Fin 2 → Fin 2 → ℤ := ![![1,1],![1,-1]]
  refine ⟨H,?_,?_⟩ <;> decide +kernel

private theorem doubleHad {n : ℕ} (h : HasHadamard n) : HasHadamard (2*n) := by
  obtain ⟨H1,s1,h1⟩ := hadTwo
  obtain ⟨H2,s2,h2⟩ := h
  exact tensorHad 2 n H1 H2 s1 h1 s2 h2


private theorem initialOrders (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 22) :
    HasHadamard (4*k) := by
  interval_cases k
  · exact paleyOne 3 1 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 3 1 (by decide +kernel) (by decide) (by decide) (by decide))
  · exact paleyOne 11 1 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (paleyOne 3 1 (by decide +kernel) (by decide) (by decide) (by decide)))
  · exact paleyOne 19 1 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 11 1 (by decide +kernel) (by decide) (by decide) (by decide))
  · exact paleyOne 3 3 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (doubleHad (paleyOne 3 1 (by decide +kernel) (by decide) (by decide) (by decide))))
  · exact paleyTwo 17 1 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 19 1 (by decide +kernel) (by decide) (by decide) (by decide))
  · exact paleyOne 43 1 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (paleyOne 11 1 (by decide +kernel) (by decide) (by decide) (by decide)))
  · exact paleyTwo 5 2 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 3 3 (by decide +kernel) (by decide) (by decide) (by decide))
  · exact paleyOne 59 1 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (doubleHad (doubleHad (paleyOne 3 1 (by decide +kernel) (by decide) (by decide) (by decide)))))
  · exact paleyOne 67 1 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyTwo 17 1 (by decide +kernel) (by decide) (by decide) (by decide))
  · exact paleyTwo 37 1 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (paleyOne 19 1 (by decide +kernel) (by decide) (by decide) (by decide)))
  · exact paleyOne 83 1 (by decide +kernel) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 43 1 (by decide +kernel) (by decide) (by decide) (by decide))

theorem target_bound : HadamardVerifiedConsecutive4kPrefixBound 22 := by
  refine ⟨by norm_num,?_⟩
  intro k hk hk'
  have hNat : k ≤ 22 := by exact_mod_cast hk'
  obtain ⟨H,hS,hO⟩ := initialOrders k hk hNat
  refine ⟨H,hS,?_⟩
  intro i j
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hO i j

#print axioms target_bound

end SharpBounds

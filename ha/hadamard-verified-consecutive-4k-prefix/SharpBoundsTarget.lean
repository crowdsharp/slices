/- CrowdSharp Record #56613 | hadamard-verified-consecutive-4k-prefix = 64 (exact: 64)
   Contributor: ChubbyChaCha (solver)
   Offsite credit: N. J. A. Sloane, Hadamard matrix library | Source: https://neilsloane.com/hadamard/
   Reference: https://github.com/crowdsharp/slices/tree/main/ha/hadamard-verified-consecutive-4k-prefix
   SHA-256: b95758a807b0d7805cf7551e7699012e738db4020b8a88954b270dd9df8d4a83
-/

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.HadamardVerifiedConsecutive4kPrefixBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : HadamardVerifiedConsecutive4kPrefixBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/hadamard-verified-consecutive-4k-prefix/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

/- @donor: hadamard-block-shift-correlation | Reduce Gram entries of circulant and reflected 4 by 4 block sign matrices over ZMod m to one or two cyclic shifts. -/
section CrowdSharpDonor

namespace CrowdSharpCyclicHadamard

def entry (w i : ℕ) : ℤ := if w.testBit i then 1 else -1

def cyclicMatrix {m : ℕ} [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (i j : Fin 4 × ZMod m) : ℤ :=
  entry (S i.1 j.1) (j.2-i.2).val

def cyclicDot (m : ℕ) [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (p q : Fin 4) (d : ZMod m) : ℤ :=
  ∑ c : Fin 4, ∑ j : ZMod m, entry (S p c) j.val * entry (S q c) (j+d).val

theorem cyclic_sign {m : ℕ} [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (i j : Fin 4 × ZMod m) :
    cyclicMatrix S i j = 1 ∨ cyclicMatrix S i j = -1 := by
  unfold cyclicMatrix entry
  split <;> simp

theorem cyclic_inner_product {m : ℕ} [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (i k : Fin 4 × ZMod m) :
    (∑ j, cyclicMatrix S i j * cyclicMatrix S k j) = cyclicDot m S i.1 k.1 (i.2-k.2) := by
  unfold cyclicDot
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Equiv.sum_comp (Equiv.addRight i.2) (fun j : ZMod m =>
    cyclicMatrix S i (c,j) * cyclicMatrix S k (c,j))]
  apply Finset.sum_congr rfl
  intro z _
  simp [cyclicMatrix, Equiv.coe_addRight, add_sub_assoc]

theorem cyclic_orthogonal {m : ℕ} [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (h : ∀ (p q : Fin 4) (d : ZMod m),
      cyclicDot m S p q d = if p=q ∧ d=0 then ((4*m : ℕ) : ℤ) else 0)
    (i k : Fin 4 × ZMod m) :
    (∑ j, cyclicMatrix S i j * cyclicMatrix S k j) =
      if i=k then ((4*m : ℕ) : ℤ) else 0 := by
  rw [cyclic_inner_product, h]
  simp [Prod.ext_iff, sub_eq_zero]

private def mixedShift {m : ℕ} (p c : Fin 4) (x : ZMod m) : ZMod m :=
  if p = c then x else -x

def mixedMatrix {m : ℕ} [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (i j : Fin 4 × ZMod m) : ℤ :=
  entry (S i.1 j.1) (j.2 - mixedShift i.1 j.1 i.2).val

def mixedCorrelation (m : ℕ) [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (p q c : Fin 4) (d : ZMod m) : ℤ :=
  ∑ j : ZMod m, entry (S p c) j.val * entry (S q c) (j + d).val

def mixedSame (m : ℕ) [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (p q : Fin 4) (d : ZMod m) : ℤ :=
  ∑ c : Fin 4, if (p = c ↔ q = c) then
    mixedCorrelation m S p q c (mixedShift p c d) else 0

def mixedOpposite (m : ℕ) [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (p q : Fin 4) (d : ZMod m) : ℤ :=
  ∑ c : Fin 4, if (p = c ↔ q = c) then 0 else
    mixedCorrelation m S p q c (mixedShift p c d)

theorem mixed_sign {m : ℕ} [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (i j : Fin 4 × ZMod m) :
    mixedMatrix S i j = 1 ∨ mixedMatrix S i j = -1 := by
  unfold mixedMatrix entry
  split <;> simp

theorem mixed_inner_product {m : ℕ} [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (i k : Fin 4 × ZMod m) :
    (∑ j, mixedMatrix S i j * mixedMatrix S k j) =
      mixedSame m S i.1 k.1 (i.2 - k.2) + mixedOpposite m S i.1 k.1 (i.2 + k.2) := by
  unfold mixedSame mixedOpposite
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Equiv.sum_comp (Equiv.addRight (mixedShift i.1 c i.2)) (fun j : ZMod m =>
    mixedMatrix S i (c,j) * mixedMatrix S k (c,j))]
  have hcorr : (∑ j : ZMod m,
      mixedMatrix S i (c, j + mixedShift i.1 c i.2) *
      mixedMatrix S k (c, j + mixedShift i.1 c i.2)) =
      mixedCorrelation m S i.1 k.1 c (mixedShift i.1 c i.2 - mixedShift k.1 c k.2) := by
    unfold mixedCorrelation
    apply Finset.sum_congr rfl
    intro j _
    simp [mixedMatrix, add_sub_assoc]
  rw [show (⇑(Equiv.addRight (mixedShift i.1 c i.2))) =
    (fun j : ZMod m => j + mixedShift i.1 c i.2) by rfl, hcorr]
  by_cases hi : i.1 = c <;> by_cases hk : k.1 = c <;>
    simp [mixedShift, hi, hk, sub_eq_add_neg, add_comm]

theorem mixed_orthogonal {m : ℕ} [NeZero m] (S : Fin 4 → Fin 4 → ℕ)
    (hSame : ∀ (p q : Fin 4) (d : ZMod m),
      mixedSame m S p q d = if p = q ∧ d = 0 then ((4*m : ℕ) : ℤ) else 0)
    (hOpposite : ∀ (p q : Fin 4) (d : ZMod m), mixedOpposite m S p q d = 0)
    (i k : Fin 4 × ZMod m) :
    (∑ j, mixedMatrix S i j * mixedMatrix S k j) =
      if i = k then ((4*m : ℕ) : ℤ) else 0 := by
  rw [mixed_inner_product, hSame, hOpposite]
  simp [Prod.ext_iff, sub_eq_zero]

example : ∃ H : Fin 4 × ZMod 1 → Fin 4 × ZMod 1 → ℤ,
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    (∀ i k, (∑ j, H i j * H k j) = if i = k then 4 else 0) := by
  let S : Fin 4 → Fin 4 → ℕ :=
    ![![1, 1, 1, 1], ![0, 1, 1, 0], ![0, 0, 1, 1], ![0, 1, 0, 1]]
  refine ⟨mixedMatrix S, mixed_sign S, mixed_orthogonal S ?_ ?_⟩ <;> decide +kernel

end CrowdSharpCyclicHadamard

end CrowdSharpDonor
/- @end_donor -/


open scoped Classical

namespace SharpBounds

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
  · exact paleyOne 3 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 3 1 (by norm_num) (by decide) (by decide) (by decide))
  · exact paleyOne 11 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (paleyOne 3 1 (by norm_num) (by decide) (by decide) (by decide)))
  · exact paleyOne 19 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 11 1 (by norm_num) (by decide) (by decide) (by decide))
  · exact paleyOne 3 3 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (doubleHad (paleyOne 3 1 (by norm_num) (by decide) (by decide) (by decide))))
  · exact paleyTwo 17 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 19 1 (by norm_num) (by decide) (by decide) (by decide))
  · exact paleyOne 43 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (paleyOne 11 1 (by norm_num) (by decide) (by decide) (by decide)))
  · exact paleyTwo 5 2 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 3 3 (by norm_num) (by decide) (by decide) (by decide))
  · exact paleyOne 59 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (doubleHad (doubleHad (paleyOne 3 1 (by norm_num) (by decide) (by decide) (by decide)))))
  · exact paleyOne 67 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyTwo 17 1 (by norm_num) (by decide) (by decide) (by decide))
  · exact paleyTwo 37 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (doubleHad (paleyOne 19 1 (by norm_num) (by decide) (by decide) (by decide)))
  · exact paleyOne 83 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 43 1 (by norm_num) (by decide) (by decide) (by decide))

open CrowdSharpCyclicHadamard

/- First block rows from the published Sloane library, had.92.will.txt. -/
private def seeds92 : Fin 4 → Fin 4 → ℕ := ![
  ![7242103, 6511303, 3571309, 4479523],
  ![1877304, 7242103, 3909084, 3571309],
  ![4817298, 4479523, 7242103, 1877304],
  ![3909084, 4817298, 6511303, 7242103]]


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder92_0 : ∀ (q : Fin 4) (d : ZMod 23),
    cyclicDot 23 seeds92 0 q d = if (0 : Fin 4)=q ∧ d=0 then (92 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder92_1 : ∀ (q : Fin 4) (d : ZMod 23),
    cyclicDot 23 seeds92 1 q d = if (1 : Fin 4)=q ∧ d=0 then (92 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder92_2 : ∀ (q : Fin 4) (d : ZMod 23),
    cyclicDot 23 seeds92 2 q d = if (2 : Fin 4)=q ∧ d=0 then (92 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder92_3 : ∀ (q : Fin 4) (d : ZMod 23),
    cyclicDot 23 seeds92 3 q d = if (3 : Fin 4)=q ∧ d=0 then (92 : ℤ) else 0 := by
  decide +kernel

private theorem certifiedOrder92 : HasHadamard 92 := by
  have h : ∀ (p q : Fin 4) (d : ZMod 23),
      cyclicDot 23 seeds92 p q d = if p=q ∧ d=0 then (92 : ℤ) else 0 := by
    intro p
    fin_cases p
    · exact checkedOrder92_0
    · exact checkedOrder92_1
    · exact checkedOrder92_2
    · exact checkedOrder92_3
  exact packHad (by simp : Fintype.card (Fin 4 × ZMod 23) = 92)
    (cyclicMatrix seeds92) (cyclic_sign seeds92) (cyclic_orthogonal seeds92 h)

/- First block rows from the published Sloane library, had.116.will.txt. -/
private def seeds116 : Fin 4 → Fin 4 → ℕ := ![
  ![308145811, 497283439, 147584197, 415896775],
  ![39587472, 308145811, 120974136, 147584197],
  ![389286714, 415896775, 308145811, 39587472],
  ![120974136, 389286714, 497283439, 308145811]]


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder116_0 : ∀ (q : Fin 4) (d : ZMod 29),
    cyclicDot 29 seeds116 0 q d = if (0 : Fin 4)=q ∧ d=0 then (116 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder116_1 : ∀ (q : Fin 4) (d : ZMod 29),
    cyclicDot 29 seeds116 1 q d = if (1 : Fin 4)=q ∧ d=0 then (116 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder116_2 : ∀ (q : Fin 4) (d : ZMod 29),
    cyclicDot 29 seeds116 2 q d = if (2 : Fin 4)=q ∧ d=0 then (116 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder116_3 : ∀ (q : Fin 4) (d : ZMod 29),
    cyclicDot 29 seeds116 3 q d = if (3 : Fin 4)=q ∧ d=0 then (116 : ℤ) else 0 := by
  decide +kernel

private theorem certifiedOrder116 : HasHadamard 116 := by
  have h : ∀ (p q : Fin 4) (d : ZMod 29),
      cyclicDot 29 seeds116 p q d = if p=q ∧ d=0 then (116 : ℤ) else 0 := by
    intro p
    fin_cases p
    · exact checkedOrder116_0
    · exact checkedOrder116_1
    · exact checkedOrder116_2
    · exact checkedOrder116_3
  exact packHad (by simp : Fintype.card (Fin 4 × ZMod 29) = 116)
    (cyclicMatrix seeds116) (cyclic_sign seeds116) (cyclic_orthogonal seeds116 h)

/- First block rows from the published Sloane library, had.156.will.txt. -/
private def seeds156 : Fin 4 → Fin 4 → ℕ := ![
  ![433871593639, 486147427471, 440406266215, 56939479729],
  ![63608386416, 433871593639, 492816334158, 440406266215],
  ![109349547672, 56939479729, 433871593639, 63608386416],
  ![492816334158, 109349547672, 486147427471, 433871593639]]


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder156_0 : ∀ (q : Fin 4) (d : ZMod 39),
    cyclicDot 39 seeds156 0 q d = if (0 : Fin 4)=q ∧ d=0 then (156 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder156_1 : ∀ (q : Fin 4) (d : ZMod 39),
    cyclicDot 39 seeds156 1 q d = if (1 : Fin 4)=q ∧ d=0 then (156 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder156_2 : ∀ (q : Fin 4) (d : ZMod 39),
    cyclicDot 39 seeds156 2 q d = if (2 : Fin 4)=q ∧ d=0 then (156 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder156_3 : ∀ (q : Fin 4) (d : ZMod 39),
    cyclicDot 39 seeds156 3 q d = if (3 : Fin 4)=q ∧ d=0 then (156 : ℤ) else 0 := by
  decide +kernel

private theorem certifiedOrder156 : HasHadamard 156 := by
  have h : ∀ (p q : Fin 4) (d : ZMod 39),
      cyclicDot 39 seeds156 p q d = if p=q ∧ d=0 then (156 : ℤ) else 0 := by
    intro p
    fin_cases p
    · exact checkedOrder156_0
    · exact checkedOrder156_1
    · exact checkedOrder156_2
    · exact checkedOrder156_3
  exact packHad (by simp : Fintype.card (Fin 4 × ZMod 39) = 156)
    (cyclicMatrix seeds156) (cyclic_sign seeds156) (cyclic_orthogonal seeds156 h)

/- First block rows from the published Sloane library, had.172.will.txt. -/
private def seeds172 : Fin 4 → Fin 4 → ℕ := ![
  ![890628714289, 6564109656571, 7364745614551, 4923307795939],
  ![2231983365636, 890628714289, 3872785226268, 7364745614551],
  ![1431347407656, 4923307795939, 890628714289, 2231983365636],
  ![3872785226268, 1431347407656, 6564109656571, 890628714289]]


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder172_0 : ∀ (q : Fin 4) (d : ZMod 43),
    cyclicDot 43 seeds172 0 q d = if (0 : Fin 4)=q ∧ d=0 then (172 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder172_1 : ∀ (q : Fin 4) (d : ZMod 43),
    cyclicDot 43 seeds172 1 q d = if (1 : Fin 4)=q ∧ d=0 then (172 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder172_2 : ∀ (q : Fin 4) (d : ZMod 43),
    cyclicDot 43 seeds172 2 q d = if (2 : Fin 4)=q ∧ d=0 then (172 : ℤ) else 0 := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOrder172_3 : ∀ (q : Fin 4) (d : ZMod 43),
    cyclicDot 43 seeds172 3 q d = if (3 : Fin 4)=q ∧ d=0 then (172 : ℤ) else 0 := by
  decide +kernel

private theorem certifiedOrder172 : HasHadamard 172 := by
  have h : ∀ (p q : Fin 4) (d : ZMod 43),
      cyclicDot 43 seeds172 p q d = if p=q ∧ d=0 then (172 : ℤ) else 0 := by
    intro p
    fin_cases p
    · exact checkedOrder172_0
    · exact checkedOrder172_1
    · exact checkedOrder172_2
    · exact checkedOrder172_3
  exact packHad (by simp : Fintype.card (Fin 4 × ZMod 43) = 172)
    (cyclicMatrix seeds172) (cyclic_sign seeds172) (cyclic_orthogonal seeds172 h)

/- First block rows from the published Sloane library, had.188.tur.txt. -/
private def seeds188 : Fin 4 → Fin 4 → ℕ := ![
  ![75849809364101, 52154736451473, 75517656106825, 65219817703241],
  ![88582751903854, 75849809364101, 100364224486728, 110742010518856],
  ![65219832248502, 40373263868599, 75849809364101, 102812586918466],
  ![75517670652086, 29995477836471, 37924901436861, 75849809364101]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame188_0 : ∀ (q : Fin 4) (d : ZMod 47),
    mixedSame 47 seeds188 0 q d = if (0 : Fin 4)=q ∧ d=0 then (188 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame188_1 : ∀ (q : Fin 4) (d : ZMod 47),
    mixedSame 47 seeds188 1 q d = if (1 : Fin 4)=q ∧ d=0 then (188 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame188_2 : ∀ (q : Fin 4) (d : ZMod 47),
    mixedSame 47 seeds188 2 q d = if (2 : Fin 4)=q ∧ d=0 then (188 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame188_3 : ∀ (q : Fin 4) (d : ZMod 47),
    mixedSame 47 seeds188 3 q d = if (3 : Fin 4)=q ∧ d=0 then (188 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite188_0 : ∀ (q : Fin 4) (d : ZMod 47),
    mixedOpposite 47 seeds188 0 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite188_1 : ∀ (q : Fin 4) (d : ZMod 47),
    mixedOpposite 47 seeds188 1 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite188_2 : ∀ (q : Fin 4) (d : ZMod 47),
    mixedOpposite 47 seeds188 2 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite188_3 : ∀ (q : Fin 4) (d : ZMod 47),
    mixedOpposite 47 seeds188 3 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

private theorem certifiedOrder188 : HasHadamard 188 := by
  have hSame : ∀ (p q : Fin 4) (d : ZMod 47),
      mixedSame 47 seeds188 p q d = if p=q ∧ d=0 then (188 : ℤ) else 0 := by
    intro p
    fin_cases p
    · exact checkedSame188_0
    · exact checkedSame188_1
    · exact checkedSame188_2
    · exact checkedSame188_3
  have hOpposite : ∀ (p q : Fin 4) (d : ZMod 47), mixedOpposite 47 seeds188 p q d = 0 := by
    intro p
    fin_cases p
    · exact checkedOpposite188_0
    · exact checkedOpposite188_1
    · exact checkedOpposite188_2
    · exact checkedOpposite188_3
  exact packHad (by simp : Fintype.card (Fin 4 × ZMod 47) = 188)
    (mixedMatrix seeds188) (mixed_sign seeds188) (mixed_orthogonal seeds188 hSame hOpposite)

/- First block rows from the published Sloane library, had.236.od.txt. -/
private def seeds236 : Fin 4 → Fin 4 → ℕ := ![
  ![139368896636177375, 278829451737599254, 9400924763465660, 278829451478004457],
  ![297631300565824233, 139368896636177375, 406103484432226832, 69684448171498000],
  ![567059827539957827, 170357267871196655, 139368896636177375, 458587643876317712],
  ![297631300825419030, 506776304131925487, 117873108427105775, 139368896636177375]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame236_0 : ∀ (q : Fin 4) (d : ZMod 59),
    mixedSame 59 seeds236 0 q d = if (0 : Fin 4)=q ∧ d=0 then (236 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame236_1 : ∀ (q : Fin 4) (d : ZMod 59),
    mixedSame 59 seeds236 1 q d = if (1 : Fin 4)=q ∧ d=0 then (236 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame236_2 : ∀ (q : Fin 4) (d : ZMod 59),
    mixedSame 59 seeds236 2 q d = if (2 : Fin 4)=q ∧ d=0 then (236 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame236_3 : ∀ (q : Fin 4) (d : ZMod 59),
    mixedSame 59 seeds236 3 q d = if (3 : Fin 4)=q ∧ d=0 then (236 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite236_0 : ∀ (q : Fin 4) (d : ZMod 59),
    mixedOpposite 59 seeds236 0 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite236_1 : ∀ (q : Fin 4) (d : ZMod 59),
    mixedOpposite 59 seeds236 1 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite236_2 : ∀ (q : Fin 4) (d : ZMod 59),
    mixedOpposite 59 seeds236 2 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite236_3 : ∀ (q : Fin 4) (d : ZMod 59),
    mixedOpposite 59 seeds236 3 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

private theorem certifiedOrder236 : HasHadamard 236 := by
  have hSame : ∀ (p q : Fin 4) (d : ZMod 59),
      mixedSame 59 seeds236 p q d = if p=q ∧ d=0 then (236 : ℤ) else 0 := by
    intro p
    fin_cases p
    · exact checkedSame236_0
    · exact checkedSame236_1
    · exact checkedSame236_2
    · exact checkedSame236_3
  have hOpposite : ∀ (p q : Fin 4) (d : ZMod 59), mixedOpposite 59 seeds236 p q d = 0 := by
    intro p
    fin_cases p
    · exact checkedOpposite236_0
    · exact checkedOpposite236_1
    · exact checkedOpposite236_2
    · exact checkedOpposite236_3
  exact packHad (by simp : Fintype.card (Fin 4 × ZMod 59) = 236)
    (mixedMatrix seeds236) (mixed_sign seeds236) (mixed_orthogonal seeds236 hSame hOpposite)

/- mixed-circulant coefficients from the Djokovic difference-family data encoded in SageMath. -/
private def seeds260 : Fin 4 → Fin 4 → ℕ := ![
  ![4518598946787248655, 27442334544888970213, 28937266258656686431, 36534080068575268491],
  ![9451153602530133018, 4518598946787248655, 3354661835893325600, 36501398354320402825],
  ![7956221888762416800, 33538826311525777631, 4518598946787248655, 6350759581353546945],
  ![359408078843834740, 392089793098700406, 30542728566065556286, 4518598946787248655]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame260_0 : ∀ (q : Fin 4) (d : ZMod 65),
    mixedSame 65 seeds260 0 q d = if (0 : Fin 4)=q ∧ d=0 then (260 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame260_1 : ∀ (q : Fin 4) (d : ZMod 65),
    mixedSame 65 seeds260 1 q d = if (1 : Fin 4)=q ∧ d=0 then (260 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame260_2 : ∀ (q : Fin 4) (d : ZMod 65),
    mixedSame 65 seeds260 2 q d = if (2 : Fin 4)=q ∧ d=0 then (260 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame260_3 : ∀ (q : Fin 4) (d : ZMod 65),
    mixedSame 65 seeds260 3 q d = if (3 : Fin 4)=q ∧ d=0 then (260 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite260_0 : ∀ (q : Fin 4) (d : ZMod 65),
    mixedOpposite 65 seeds260 0 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite260_1 : ∀ (q : Fin 4) (d : ZMod 65),
    mixedOpposite 65 seeds260 1 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite260_2 : ∀ (q : Fin 4) (d : ZMod 65),
    mixedOpposite 65 seeds260 2 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite260_3 : ∀ (q : Fin 4) (d : ZMod 65),
    mixedOpposite 65 seeds260 3 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

private theorem certifiedOrder260 : HasHadamard 260 := by
  have hSame : ∀ (p q : Fin 4) (d : ZMod 65),
      mixedSame 65 seeds260 p q d = if p=q ∧ d=0 then (260 : ℤ) else 0 := by
    intro p
    fin_cases p
    · exact checkedSame260_0
    · exact checkedSame260_1
    · exact checkedSame260_2
    · exact checkedSame260_3
  have hOpposite : ∀ (p q : Fin 4) (d : ZMod 65), mixedOpposite 65 seeds260 p q d = 0 := by
    intro p
    fin_cases p
    · exact checkedOpposite260_0
    · exact checkedOpposite260_1
    · exact checkedOpposite260_2
    · exact checkedOpposite260_3
  exact packHad (by simp : Fintype.card (Fin 4 × ZMod 65) = 260)
    (mixedMatrix seeds260) (mixed_sign seeds260) (mixed_orthogonal seeds260 hSame hOpposite)

/- mixed-circulant coefficients from the Djokovic difference-family data encoded in SageMath. -/
private def seeds268 : Fin 4 → Fin 4 → ℕ := ![
  ![85765845717156641197, 82117438334286084687, 141561025240840863516, 112296040092419039951],
  ![65456514255390328240, 85765845717156641197, 3669774015186642526, 90215219415340729559],
  ![6012927348835549411, 143904178574489770401, 85765845717156641197, 3930146427460163783],
  ![35277912497257372976, 57358733174335683368, 143643806162216249144, 85765845717156641197]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame268_0 : ∀ (q : Fin 4) (d : ZMod 67),
    mixedSame 67 seeds268 0 q d = if (0 : Fin 4)=q ∧ d=0 then (268 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame268_1 : ∀ (q : Fin 4) (d : ZMod 67),
    mixedSame 67 seeds268 1 q d = if (1 : Fin 4)=q ∧ d=0 then (268 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame268_2 : ∀ (q : Fin 4) (d : ZMod 67),
    mixedSame 67 seeds268 2 q d = if (2 : Fin 4)=q ∧ d=0 then (268 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedSame268_3 : ∀ (q : Fin 4) (d : ZMod 67),
    mixedSame 67 seeds268 3 q d = if (3 : Fin 4)=q ∧ d=0 then (268 : ℤ) else 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite268_0 : ∀ (q : Fin 4) (d : ZMod 67),
    mixedOpposite 67 seeds268 0 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite268_1 : ∀ (q : Fin 4) (d : ZMod 67),
    mixedOpposite 67 seeds268 1 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite268_2 : ∀ (q : Fin 4) (d : ZMod 67),
    mixedOpposite 67 seeds268 2 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem checkedOpposite268_3 : ∀ (q : Fin 4) (d : ZMod 67),
    mixedOpposite 67 seeds268 3 q d = 0 := by
  intro q
  fin_cases q <;> decide +kernel

private theorem certifiedOrder268 : HasHadamard 268 := by
  have hSame : ∀ (p q : Fin 4) (d : ZMod 67),
      mixedSame 67 seeds268 p q d = if p=q ∧ d=0 then (268 : ℤ) else 0 := by
    intro p
    fin_cases p
    · exact checkedSame268_0
    · exact checkedSame268_1
    · exact checkedSame268_2
    · exact checkedSame268_3
  have hOpposite : ∀ (p q : Fin 4) (d : ZMod 67), mixedOpposite 67 seeds268 p q d = 0 := by
    intro p
    fin_cases p
    · exact checkedOpposite268_0
    · exact checkedOpposite268_1
    · exact checkedOpposite268_2
    · exact checkedOpposite268_3
  exact packHad (by simp : Fintype.card (Fin 4 × ZMod 67) = 268)
    (mixedMatrix seeds268) (mixed_sign seeds268) (mixed_orthogonal seeds268 hSame hOpposite)

private theorem verifiedOrders (k : ℕ) (hk : 1 ≤ k) (hcap : k ≤ 67) :
    HasHadamard (4*k) := by
  by_cases h : k ≤ 22
  · exact initialOrders k hk h
  have hlo : 23 ≤ k := by omega
  interval_cases k
  · exact certifiedOrder92
  · exact doubleHad (initialOrders 12 (by decide) (by decide))
  · exact paleyTwo 7 2 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 103 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 107 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (initialOrders 14 (by decide) (by decide))
  · exact certifiedOrder116
  · exact doubleHad (initialOrders 15 (by decide) (by decide))
  · exact paleyTwo 61 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 127 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 131 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (initialOrders 17 (by decide) (by decide))
  · exact paleyOne 139 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (initialOrders 18 (by decide) (by decide))
  · exact paleyTwo 73 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 151 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact certifiedOrder156
  · exact doubleHad (initialOrders 20 (by decide) (by decide))
  · exact paleyOne 163 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 167 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact certifiedOrder172
  · exact doubleHad (initialOrders 22 (by decide) (by decide))
  · exact paleyOne 179 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (certifiedOrder92)
  · exact certifiedOrder188
  · exact paleyOne 191 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyTwo 97 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 199 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyTwo 101 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 103 1 (by norm_num) (by decide) (by decide) (by decide))
  · exact paleyOne 211 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 107 1 (by norm_num) (by decide) (by decide) (by decide))
  · exact paleyTwo 109 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 223 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 227 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (certifiedOrder116)
  · exact certifiedOrder236
  · exact paleyOne 239 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact paleyOne 3 5 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyTwo 61 1 (by norm_num) (by decide) (by decide) (by decide))
  · exact paleyOne 251 1 (by norm_num) (by decide) (by decide) (by decide)
  · exact doubleHad (paleyOne 127 1 (by norm_num) (by decide) (by decide) (by decide))
  · exact certifiedOrder260
  · exact doubleHad (paleyOne 131 1 (by norm_num) (by decide) (by decide) (by decide))
  · exact certifiedOrder268

end SharpBounds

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

end SharpBounds

namespace SharpBounds

theorem target_bound : HadamardVerifiedConsecutive4kPrefixBound 67 := by
  refine ⟨by norm_num, ?_⟩
  intro k hk hk'
  have hNat : k ≤ 67 := by exact_mod_cast hk'
  obtain ⟨H, hS, hO⟩ := verifiedOrders k hk hNat
  refine ⟨H, hS, ?_⟩
  intro i j
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hO i j

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

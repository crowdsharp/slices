/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_hadamard_sylvester_kronecker_doubling/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sylvester Kronecker-Product Hadamard Multiplication & Necessary Mod-4 Divisibility (`lemma-hadamard-sylvester-kronecker-doubling`): Proves both Kronecker closure of Hadamard matrices and Hadamard's 1893 necessary condition that every Hadamard order n ≥ 3 is divisible by 4. -/
def lemma_hadamard_sylvester_kronecker_doubling_spec : Prop :=
  (∀ (m n : ℕ) (H1 : Fin m → Fin m → ℤ) (H2 : Fin n → Fin n → ℤ),
    (∀ i j, H1 i j = 1 ∨ H1 i j = -1) →
    (∀ i₁ i₂, (∑ j : Fin m, H1 i₁ j * H1 i₂ j) = (if i₁ = i₂ then (m : ℤ) else 0)) →
    (∀ u v, H2 u v = 1 ∨ H2 u v = -1) →
    (∀ u₁ u₂, (∑ v : Fin n, H2 u₁ v * H2 u₂ v) = (if u₁ = u₂ then (n : ℤ) else 0)) →
    ∃ H : Fin (m * n) → Fin (m * n) → ℤ,
      (∀ a b, H a b = 1 ∨ H a b = -1) ∧
      (∀ a₁ a₂, (∑ b : Fin (m * n), H a₁ b * H a₂ b) = (if a₁ = a₂ then ((m * n : ℕ) : ℤ) else 0))) ∧
  (∀ (n : ℕ) (H : Fin n → Fin n → ℤ),
    3 ≤ n →
    (∀ i j, H i j = 1 ∨ H i j = -1) →
    (∀ i₁ i₂, (∑ j : Fin n, H i₁ j * H i₂ j) = (if i₁ = i₂ then (n : ℤ) else 0)) →
    4 ∣ n)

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

theorem target_lemma : lemma_hadamard_sylvester_kronecker_doubling_spec := by
  refine ⟨tensorHad,?_⟩
  intro n H hn hsign horth
  let r₀ : Fin n := ⟨0,by omega⟩
  let r₁ : Fin n := ⟨1,by omega⟩
  let r₂ : Fin n := ⟨2,by omega⟩
  have hn01 : r₀ ≠ r₁ := fun h => by have := congrArg Fin.val h; simp [r₀,r₁] at this
  have hn02 : r₀ ≠ r₂ := fun h => by have := congrArg Fin.val h; simp [r₀,r₂] at this
  have hn12 : r₁ ≠ r₂ := fun h => by have := congrArg Fin.val h; simp [r₁,r₂] at this
  let f (j : Fin n) := H r₀ j * H r₁ j
  let g (j : Fin n) := H r₀ j * H r₂ j
  have hs (j : Fin n) : H r₀ j * H r₀ j = 1 := by
    rcases hsign r₀ j with h | h <;> rw [h] <;> norm_num
  have hf : (∑ j, f j) = 0 := by simpa only [f, ite_eq_right hn01] using horth r₀ r₁
  have hg : (∑ j, g j) = 0 := by simpa only [g, ite_eq_right hn02] using horth r₀ r₂
  have hfg : (∑ j, f j * g j) = 0 := by
    calc
      _ = ∑ j, H r₁ j * H r₂ j := by
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = (H r₀ j * H r₀ j) * (H r₁ j * H r₂ j) := by dsimp [f,g]; ring
          _ = _ := by rw [hs,one_mul]
      _ = _ := by simpa only [ite_eq_right hn12] using horth r₁ r₂
  let p (j : Fin n) : ℤ := if f j = 1 ∧ g j = 1 then 1 else 0
  have sf (j : Fin n) : f j = 1 ∨ f j = -1 := by
    rcases hsign r₀ j with h | h <;> rcases hsign r₁ j with h' | h' <;> simp [f,h,h']
  have sg (j : Fin n) : g j = 1 ∨ g j = -1 := by
    rcases hsign r₀ j with h | h <;> rcases hsign r₂ j with h' | h' <;> simp [g,h,h']
  have term (j : Fin n) : 4 * p j = 1 + f j + g j + f j * g j := by
    rcases sf j with hp | hp <;> rcases sg j with hq | hq <;> norm_num [p,hp,hq]
  have hm : 4 * (∑ j, p j) = (n:ℤ) := by
    rw [Finset.mul_sum]
    simp only [term,Finset.sum_add_distrib,hf,hg,hfg,add_zero,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Int.mul_one]
  exact_mod_cast (show (4:ℤ) ∣ (n:ℤ) from ⟨_,hm.symm⟩)

#print axioms target_lemma

end CrowdSharp.Lemmas

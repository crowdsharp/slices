import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.DelsarteN8D4ExtendedHammingCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : DelsarteN8D4ExtendedHammingCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/delsarte-n8-d4-extended-hamming-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Maximum Size A(8, 4) of a Length-8 Minimum-Distance-4 Binary Code via Delsarte LP (|C| ≤ C = 16) (`delsarte-n8-d4-extended-hamming-cap`):
    Exact maximum number of codewords C = 16 in any binary code of length 8 and minimum distance 4. -/
def DelsarteN8D4ExtendedHammingCapBound (C : ℝ) : Prop :=
  ∀ Code : Finset (Fin 8 → Bool),
    (∀ u ∈ Code, ∀ v ∈ Code, u ≠ v →
      4 ≤ (Finset.univ.filter (fun i : Fin 8 => u i ≠ v i)).card) →
    (Code.card : ℝ) ≤ C

private def Hamming {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

private def character (b : Bool) : ℤ := if b then -1 else 1

private theorem pair_moment {n : ℕ} (u v : Fin n → Bool) :
    (n : ℤ) - 2 * (Hamming u v : ℤ) = ∑ i : Fin n, character (u i) * character (v i) := by
  have h (i : Fin n) : character (u i) * character (v i) =
      1 - 2 * (if u i ≠ v i then 1 else 0) := by
    cases u i <;> cases v i <;> decide
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Hamming]

private theorem square_moment {n : ℕ} (Code : Finset (Fin n → Bool)) :
    (∑ u ∈ Code, ∑ v ∈ Code, ((n : ℤ) - 2 * (Hamming u v : ℤ))) =
      ∑ i : Fin n, (∑ u ∈ Code, character (u i)) ^ 2 := by
  simp only [pair_moment]
  calc
    _ = ∑ u ∈ Code, ∑ i : Fin n, ∑ v ∈ Code, character (u i) * character (v i) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i : Fin n, ∑ u ∈ Code, ∑ v ∈ Code, character (u i) * character (v i) :=
      Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

private theorem lengthSevenBound (Code : Finset (Fin 7 → Bool))
    (h : ∀ u ∈ Code, ∀ v ∈ Code, u ≠ v → 4 ≤ Hamming u v) : Code.card ≤ 8 := by
  have hnonneg : 0 ≤ (∑ u ∈ Code, ∑ v ∈ Code, (7 - 2 * (Hamming u v : ℤ))) := by
    change 0 ≤ (∑ u ∈ Code, ∑ v ∈ Code, (((7 : ℕ) : ℤ) - 2 * (Hamming u v : ℤ)))
    rw [square_moment Code]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (u : Fin 7 → Bool) (hu : u ∈ Code) :
      (∑ v ∈ Code, (7 - 2 * (Hamming u v : ℤ))) ≤ 8 - (Code.card : ℤ) := by
    calc
      _ ≤ ∑ v ∈ Code, ((if v = u then 8 else 0 : ℤ) - 1) := by
        apply Finset.sum_le_sum
        intro v hv
        split
        · rename_i e
          subst v
          simp only [Hamming, ne_self_iff_false, Finset.filter_false, Finset.card_empty]
          norm_num
        · rename_i hn
          have hvd := h u hu v hv (Ne.symm hn)
          omega
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', hu, ite_true,
        Finset.sum_const, nsmul_eq_mul, mul_one]
  have htotal := hnonneg.trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const, nsmul_eq_mul] at htotal
  by_contra hn
  have hp : (0 : ℤ) < Code.card := by omega
  have := nonneg_of_mul_nonneg_right htotal hp
  omega


private def puncture (u : Fin 8 → Bool) : Fin 7 → Bool := fun i => u i.succ

private theorem puncture_dist {u v : Fin 8 → Bool} (h : u 0 = v 0) :
    Hamming (puncture u) (puncture v) = Hamming u v := by
  have hu (k : ℕ) (a b : Fin k → Bool) :
      Hamming a b = ∑ i : Fin k, (if a i ≠ b i then 1 else 0 : ℕ) := by
    rw [Finset.sum_boole]
    rfl
  rw [hu 7, hu 8, Fin.sum_univ_succ (n := 7)]
  simp only [h, ne_self_iff_false, ite_false, zero_add, puncture]
  rfl

private theorem puncture_bound (Code : Finset (Fin 8 → Bool))
    (h : ∀ u ∈ Code, ∀ v ∈ Code, u ≠ v → 4 ≤ Hamming u v)
    (p : Bool → Prop) [DecidablePred p]
    (hp : ∀ a b, p a → p b → a = b) :
    (Code.filter (fun u => p (u 0))).card ≤ 8 := by
  let F := Code.filter (fun u => p (u 0))
  have hinj : Set.InjOn puncture (F : Set (Fin 8 → Bool)) := by
    intro u hu v hv huv
    apply funext
    intro i
    refine Fin.cases ?_ (fun j => congrFun huv j) i
    exact hp _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hcap := lengthSevenBound (F.image puncture) (by
    intro a ha b hb hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hu', hu0⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv', hv0⟩ := Finset.mem_filter.mp hv
    rw [puncture_dist (hp _ _ hu0 hv0)]
    exact h u hu' v hv' (fun huv => hne (congrArg puncture huv)))
  rwa [Finset.card_image_of_injOn hinj] at hcap

theorem target_bound : DelsarteN8D4ExtendedHammingCapBound (16) := by
  intro Code h
  have hfalse := puncture_bound Code h (fun b => b = false) (by intro a b ha hb; exact ha.trans hb.symm)
  have htrue := puncture_bound Code h (fun b => ¬ b = false) (by decide)
  have hsum := Finset.card_filter_add_card_filter_not (s := Code) (p := fun u => u 0 = false)
  exact_mod_cast (show Code.card ≤ 16 by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

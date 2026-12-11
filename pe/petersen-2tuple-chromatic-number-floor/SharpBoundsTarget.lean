/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Petersen2tupleChromaticNumberFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Petersen2tupleChromaticNumberFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/petersen-2tuple-chromatic-number-floor/ (exclude .lake/) -/

import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Petersen Graph KG(5, 2) Exact 2-Tuple Multichromatic Number χ₂(KG(5, 2)) (m_min = C = 5) (`petersen-2tuple-chromatic-number-floor`):
    Exact minimum number of colors C = 5 in any 2-tuple coloring of the Petersen graph KG(5, 2). -/
def Petersen2tupleChromaticNumberFloorBound (C : ℝ) : Prop :=
  C ≤ 5 ∧
  ∀ (m : ℕ) (φ : Finset (Fin 5) → Finset (Fin m)),
    (∀ A : Finset (Fin 5), A.card = 2 → (φ A).card = 2) →
    (∀ A B : Finset (Fin 5), A.card = 2 → B.card = 2 → Disjoint A B → Disjoint (φ A) (φ B)) →
    C ≤ (m : ℝ)

private theorem color_bound (n k s m : ℕ) (φ : Finset (Fin n) → Finset (Fin m))
    (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hφ : ∀ A : Finset (Fin n), A.card = k → (φ A).card = s)
    (hcap : ∀ c : Fin m, (((Finset.univ.powersetCard k).filter (fun A => c ∈ φ A)).card)
      ≤ Nat.choose (n-1) (k-1)) :
    s * n ≤ k * m := by
  let K : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let D := (n-1).choose (k-1)
  have hcount : n.choose k * s ≤ m * D := by
    calc
      n.choose k * s = ∑ A ∈ K, (φ A).card := by
        calc
          _ = K.card * s := by simp [K, Finset.card_powersetCard]
          _ = _ := (Finset.sum_const_nat (fun A hA => hφ A (Finset.mem_powersetCard.1 hA).2)).symm
      _ = ∑ A ∈ K, ∑ c : Fin m, if c ∈ φ A then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.sum_boole]
        congr 1
        ext c
        simp
      _ = ∑ c : Fin m, (K.filter (fun A => c ∈ φ A)).card := by
        rw [Finset.sum_comm]
        simp
      _ ≤ ∑ _c : Fin m, D := Finset.sum_le_sum (fun c _ => hcap c)
      _ = m * D := by simp
  have hid : n * D = n.choose k * k := by
    have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rwa [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_add_cancel hk] at h
  have hpos : 0 < D := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    (s*n)*D = (n.choose k*s)*k := by rw [Nat.mul_assoc s, hid]; ac_rfl
    _ ≤ (m*D)*k := Nat.mul_le_mul_right _ hcount
    _ = (k*m)*D := by ac_rfl

theorem coefficient_ceiling {C : ℝ} (h : Petersen2tupleChromaticNumberFloorBound C) :
    C ≤ 5 := h.1

theorem petersen_coloring_five :
    ∃ φ : Finset (Fin 5) → Finset (Fin 5),
      (∀ A, A.card = 2 → (φ A).card = 2) ∧
      (∀ A B, A.card = 2 → B.card = 2 → Disjoint A B → Disjoint (φ A) (φ B)) :=
  ⟨id, fun _ h => h, fun _ _ _ _ h => h⟩

theorem target_bound : Petersen2tupleChromaticNumberFloorBound 5 := by
  refine ⟨le_rfl, ?_⟩
  intro m φ hφ hd
  have hcap (c : Fin m) :
      ((Finset.univ.powersetCard 2).filter (fun A : Finset (Fin 5) => c ∈ φ A)).card
        ≤ Nat.choose (5-1) (2-1) := by
    apply Finset.erdos_ko_rado
    · intro A hA B hB hab
      have hA' := Finset.mem_filter.1 hA
      have hB' := Finset.mem_filter.1 hB
      exact (Finset.disjoint_left.1 (hd A B (Finset.mem_powersetCard.1 hA'.1).2
        (Finset.mem_powersetCard.1 hB'.1).2 hab)) hA'.2 hB'.2
    · intro A hA
      exact (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1).2
    · decide
  have h := color_bound 5 2 2 m φ (by decide) (by decide) hφ hcap
  have hm : 5 ≤ m := by omega
  exact_mod_cast hm

#print axioms coefficient_ceiling
#print axioms petersen_coloring_five

#print axioms target_bound

end SharpBounds

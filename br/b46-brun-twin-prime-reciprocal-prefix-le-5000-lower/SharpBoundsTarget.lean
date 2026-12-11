/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `set_option maxRecDepth 4096

namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under br/b46-brun-twin-prime-reciprocal-prefix-le-5000-lower/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

set_option maxRecDepth 4096

namespace SharpBounds

/-- Monotone Rational Lower Prefix of Brun's Constant ∑_{p≤5000, p & p+2 Prime} (1/p + 1/(p + 2)) ≥ C (`sum_{2 <= p <= 5000 : p prime and p+2 prime} (1/p + 1/(p+2)) >= C  (3/2 -> sharp 1.5947356...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 2 5000).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).sum (fun p => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)))

private noncomputable def weight (p : ℕ) : ℝ := (1 : ℝ) / (p : ℝ) + 1 / ((p + 2 : ℕ) : ℝ)

private def block0 : Finset ℕ := {3, 5, 11, 17, 29, 41, 59}

private theorem block0_eligible : block0 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block0_weight : (13032072284 / 10000000000 : ℝ) ≤ ∑ p ∈ block0, weight p := by
  unfold block0 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block1 : Finset ℕ := {71, 101, 107, 137, 149, 179, 191}

private theorem block1_eligible : block1 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block1, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block1_weight : (1152688152 / 10000000000 : ℝ) ≤ ∑ p ∈ block1, weight p := by
  unfold block1 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block2 : Finset ℕ := {197, 227, 239, 269, 281, 311, 347}

private theorem block2_eligible : block2 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block2, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block2_weight : (538641371 / 10000000000 : ℝ) ≤ ∑ p ∈ block2, weight p := by
  unfold block2 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block3 : Finset ℕ := {419, 431, 461, 521, 569, 599, 617}

private theorem block3_eligible : block3 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block3, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block3_weight : (276304221 / 10000000000 : ℝ) ≤ ∑ p ∈ block3, weight p := by
  unfold block3 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block4 : Finset ℕ := {641, 659, 809, 821, 827, 857, 881}

private theorem block4_eligible : block4 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block4, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block4_weight : (180618600 / 10000000000 : ℝ) ≤ ∑ p ∈ block4, weight p := by
  unfold block4 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block5 : Finset ℕ := {1019, 1031, 1049, 1061, 1091, 1151, 1229}

private theorem block5_eligible : block5 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block5, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block5_weight : (128804100 / 10000000000 : ℝ) ≤ ∑ p ∈ block5, weight p := by
  unfold block5 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block6 : Finset ℕ := {1277, 1289, 1301, 1319, 1427, 1451, 1481}

private theorem block6_eligible : block6 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block6, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block6_weight : (102940865 / 10000000000 : ℝ) ≤ ∑ p ∈ block6, weight p := by
  unfold block6 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block7 : Finset ℕ := {1487, 1607, 1619, 1667, 1697, 1721, 1787}

private theorem block7_eligible : block7 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block7, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block7_weight : (84793435 / 10000000000 : ℝ) ≤ ∑ p ∈ block7, weight p := by
  unfold block7 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block8 : Finset ℕ := {1871, 1877, 1931, 1949, 1997, 2027, 2081}

private theorem block8_eligible : block8 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block8, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block8_weight : (71419873 / 10000000000 : ℝ) ≤ ∑ p ∈ block8, weight p := by
  unfold block8 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block9 : Finset ℕ := {2087, 2111, 2129, 2141, 2237, 2267, 2309}

private theorem block9_eligible : block9 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block9, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block9_weight : (64187894 / 10000000000 : ℝ) ≤ ∑ p ∈ block9, weight p := by
  unfold block9 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block10 : Finset ℕ := {2339, 2381, 2549, 2591, 2657, 2687, 2711}

private theorem block10_eligible : block10 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block10, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block10_weight : (54842070 / 10000000000 : ℝ) ≤ ∑ p ∈ block10, weight p := by
  unfold block10 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block11 : Finset ℕ := {2729, 2789, 2801, 2969, 2999, 3119, 3167}

private theorem block11_eligible : block11 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block11, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block11_weight : (47756290 / 10000000000 : ℝ) ≤ ∑ p ∈ block11, weight p := by
  unfold block11 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block12 : Finset ℕ := {3251, 3257, 3299, 3329, 3359, 3371, 3389}

private theorem block12_eligible : block12 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block12, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block12_weight : (42138695 / 10000000000 : ℝ) ≤ ∑ p ∈ block12, weight p := by
  unfold block12 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block13 : Finset ℕ := {3461, 3467, 3527, 3539, 3557, 3581, 3671}

private theorem block13_eligible : block13 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block13, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block13_weight : (39513905 / 10000000000 : ℝ) ≤ ∑ p ∈ block13, weight p := by
  unfold block13 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block14 : Finset ℕ := {3767, 3821, 3851, 3917, 3929, 4001, 4019}

private theorem block14_eligible : block14 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block14, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block14_weight : (35899156 / 10000000000 : ℝ) ≤ ∑ p ∈ block14, weight p := by
  unfold block14 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block15 : Finset ℕ := {4049, 4091, 4127, 4157, 4217, 4229, 4241}

private theorem block15_eligible : block15 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block15, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block15_weight : (33665297 / 10000000000 : ℝ) ≤ ∑ p ∈ block15, weight p := by
  unfold block15 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block16 : Finset ℕ := {4259, 4271, 4337, 4421, 4481, 4517, 4547}

private theorem block16_eligible : block16 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block16, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block16_weight : (31796312 / 10000000000 : ℝ) ≤ ∑ p ∈ block16, weight p := by
  unfold block16 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private def block17 : Finset ℕ := {4637, 4649, 4721, 4787, 4799, 4931, 4967}

private theorem block17_eligible : block17 ⊆
    ((Finset.Icc 2 5000).filter (fun p => p.Prime ∧ (p + 2).Prime)) := by
  intro p hp
  simp only [block17, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem block17_weight : (29273463 / 10000000000 : ℝ) ≤ ∑ p ∈ block17, weight p := by
  unfold block17 weight
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private theorem prefix1_weight : (14184760436 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0) block1)]
  exact le_trans (by norm_num : (14184760436 / 10000000000 : ℝ) ≤ 13032072284 / 10000000000 + 1152688152 / 10000000000)
    (add_le_add block0_weight block1_weight)

private theorem prefix2_weight : (14723401807 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1) block2)]
  exact le_trans (by norm_num : (14723401807 / 10000000000 : ℝ) ≤ 14184760436 / 10000000000 + 538641371 / 10000000000)
    (add_le_add prefix1_weight block2_weight)

private theorem prefix3_weight : (14999706028 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2) block3)]
  exact le_trans (by norm_num : (14999706028 / 10000000000 : ℝ) ≤ 14723401807 / 10000000000 + 276304221 / 10000000000)
    (add_le_add prefix2_weight block3_weight)

private theorem prefix4_weight : (15180324628 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3) block4)]
  exact le_trans (by norm_num : (15180324628 / 10000000000 : ℝ) ≤ 14999706028 / 10000000000 + 180618600 / 10000000000)
    (add_le_add prefix3_weight block4_weight)

private theorem prefix5_weight : (15309128728 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4) block5)]
  exact le_trans (by norm_num : (15309128728 / 10000000000 : ℝ) ≤ 15180324628 / 10000000000 + 128804100 / 10000000000)
    (add_le_add prefix4_weight block5_weight)

private theorem prefix6_weight : (15412069593 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5) block6)]
  exact le_trans (by norm_num : (15412069593 / 10000000000 : ℝ) ≤ 15309128728 / 10000000000 + 102940865 / 10000000000)
    (add_le_add prefix5_weight block6_weight)

private theorem prefix7_weight : (15496863028 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6) block7)]
  exact le_trans (by norm_num : (15496863028 / 10000000000 : ℝ) ≤ 15412069593 / 10000000000 + 84793435 / 10000000000)
    (add_le_add prefix6_weight block7_weight)

private theorem prefix8_weight : (15568282901 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7) block8)]
  exact le_trans (by norm_num : (15568282901 / 10000000000 : ℝ) ≤ 15496863028 / 10000000000 + 71419873 / 10000000000)
    (add_le_add prefix7_weight block8_weight)

private theorem prefix9_weight : (15632470795 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8) block9)]
  exact le_trans (by norm_num : (15632470795 / 10000000000 : ℝ) ≤ 15568282901 / 10000000000 + 64187894 / 10000000000)
    (add_le_add prefix8_weight block9_weight)

private theorem prefix10_weight : (15687312865 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9) block10)]
  exact le_trans (by norm_num : (15687312865 / 10000000000 : ℝ) ≤ 15632470795 / 10000000000 + 54842070 / 10000000000)
    (add_le_add prefix9_weight block10_weight)

private theorem prefix11_weight : (15735069155 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10) block11)]
  exact le_trans (by norm_num : (15735069155 / 10000000000 : ℝ) ≤ 15687312865 / 10000000000 + 47756290 / 10000000000)
    (add_le_add prefix10_weight block11_weight)

private theorem prefix12_weight : (15777207850 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11) block12)]
  exact le_trans (by norm_num : (15777207850 / 10000000000 : ℝ) ≤ 15735069155 / 10000000000 + 42138695 / 10000000000)
    (add_le_add prefix11_weight block12_weight)

private theorem prefix13_weight : (15816721755 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12 ∪ block13), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12) block13)]
  exact le_trans (by norm_num : (15816721755 / 10000000000 : ℝ) ≤ 15777207850 / 10000000000 + 39513905 / 10000000000)
    (add_le_add prefix12_weight block13_weight)

private theorem prefix14_weight : (15852620911 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12 ∪ block13 ∪ block14), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12 ∪ block13) block14)]
  exact le_trans (by norm_num : (15852620911 / 10000000000 : ℝ) ≤ 15816721755 / 10000000000 + 35899156 / 10000000000)
    (add_le_add prefix13_weight block14_weight)

private theorem prefix15_weight : (15886286208 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12 ∪ block13 ∪ block14 ∪ block15), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12 ∪ block13 ∪ block14) block15)]
  exact le_trans (by norm_num : (15886286208 / 10000000000 : ℝ) ≤ 15852620911 / 10000000000 + 33665297 / 10000000000)
    (add_le_add prefix14_weight block15_weight)

private theorem prefix16_weight : (15918082520 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12 ∪ block13 ∪ block14 ∪ block15 ∪ block16), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12 ∪ block13 ∪ block14 ∪ block15) block16)]
  exact le_trans (by norm_num : (15918082520 / 10000000000 : ℝ) ≤ 15886286208 / 10000000000 + 31796312 / 10000000000)
    (add_le_add prefix15_weight block16_weight)

private theorem prefix17_weight : (15947355983 / 10000000000 : ℝ) ≤
    ∑ p ∈ (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12 ∪ block13 ∪ block14 ∪ block15 ∪ block16 ∪ block17), weight p := by
  rw [Finset.sum_union (by decide : Disjoint (block0 ∪ block1 ∪ block2 ∪ block3 ∪ block4 ∪ block5 ∪ block6 ∪ block7 ∪ block8 ∪ block9 ∪ block10 ∪ block11 ∪ block12 ∪ block13 ∪ block14 ∪ block15 ∪ block16) block17)]
  exact le_trans (by norm_num : (15947355983 / 10000000000 : ℝ) ≤ 15918082520 / 10000000000 + 29273463 / 10000000000)
    (add_le_add prefix16_weight block17_weight)

theorem target_bound : target_pred (15947355983 / 10000000000) := by
  apply le_trans prefix17_weight
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset block0_eligible block1_eligible) block2_eligible) block3_eligible) block4_eligible) block5_eligible) block6_eligible) block7_eligible) block8_eligible) block9_eligible) block10_eligible) block11_eligible) block12_eligible) block13_eligible) block14_eligible) block15_eligible) block16_eligible) block17_eligible) (by intro p _ _; unfold weight; positivity)

end SharpBounds

#print axioms SharpBounds.target_bound

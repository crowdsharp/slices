import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ZarankiewiczK44LowerExponentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ZarankiewiczK44LowerExponentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/za/zarankiewicz-k44-lower-exponent/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Zarankiewicz K_{4,4}-Free Balanced Bipartite Lower Growth Exponent (z(n, n; 4, 4) ≥ c · n^C for All n ≥ 4) (`zarankiewicz-k44-lower-exponent`):
    Universal lower exponent C in z(n, n; 4, 4) >= (1/16) * n^C across all n >= 4. -/
def ZarankiewiczK44LowerExponentBound (C : ℝ) : Prop :=
  C ≤ (7 / 4 : ℝ) ∧
  ∀ n : ℕ, 4 ≤ n →
    ∃ M : Fin n → Fin n → Bool,
      (¬ ∃ (A B : Finset (Fin n)),
          A.card = 4 ∧ B.card = 4 ∧ ∀ u ∈ A, ∀ v ∈ B, M u v = true) ∧
      ((1 / 16 : ℝ) * ((n : ℝ) ^ C)) ≤
        (((Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true)).card : ℕ) : ℝ)

theorem target_bound : ZarankiewiczK44LowerExponentBound (3/2) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt'.2 hn
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (n.sqrt / 2) (by omega)
  have hp₂ : p ^ 2 ≤ n := Nat.le_sqrt'.1 (by omega)
  have hn₂ : n ≤ (2*p)^2 := (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left (by omega) _)
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let V := ZMod p × ZMod p
  have hV : Fintype.card V = p ^ 2 := by simp only [V, Fintype.card_prod, ZMod.card, pow_two]
  let e : V ↪ Fin n := (Fintype.equivFinOfCardEq hV).toEmbedding.trans (Fin.castLEEmb hp₂)
  let f : V × ZMod p ↪ Fin n × Fin n :=
    ⟨fun a => (e a.1, e (a.2, a.1.1*a.2 + a.1.2)), by
      intro a b h
      have h₁ : a.1 = b.1 := e.injective (congrArg Prod.fst h)
      have h₂ : a.2 = b.2 := congrArg Prod.fst (e.injective (congrArg Prod.snd h))
      exact Prod.ext h₁ h₂⟩
  let edges : Finset (Fin n × Fin n) := Finset.univ.map f
  let M := fun (u v : Fin n) => decide ((u,v) ∈ edges)
  have edgeWitness (u v : Fin n) (h : M u v = true) :
      ∃ l w : V, e l = u ∧ e w = v ∧ l.1*w.1 + l.2 = w.2 := by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (of_decide_eq_true h)
    exact ⟨a.1, (a.2, a.1.1*a.2 + a.1.2), congrArg Prod.fst ha, congrArg Prod.snd ha, rfl⟩
  refine ⟨M, ?_, ?_⟩
  · rintro ⟨A, B, hA, hB, h⟩
    obtain ⟨u₁, u₂, hu₁, hu₂, hue⟩ := Finset.one_lt_card_iff.mp (show 1 < A.card by omega)
    obtain ⟨v₁, v₂, hv₁, hv₂, hve⟩ := Finset.one_lt_card_iff.mp (show 1 < B.card by omega)
    obtain ⟨l₁,w₁,el₁,ew₁,h₁₁⟩ := edgeWitness _ _ (h u₁ hu₁ v₁ hv₁)
    obtain ⟨l₁',w₂,el₁',ew₂,h₁₂⟩ := edgeWitness _ _ (h u₁ hu₁ v₂ hv₂)
    obtain ⟨l₂,w₁',el₂,ew₁',h₂₁⟩ := edgeWitness _ _ (h u₂ hu₂ v₁ hv₁)
    obtain ⟨l₂',w₂',el₂',ew₂',h₂₂⟩ := edgeWitness _ _ (h u₂ hu₂ v₂ hv₂)
    have h₁ : l₁' = l₁ := e.injective (el₁'.trans el₁.symm)
    have h₂ : l₂' = l₂ := e.injective (el₂'.trans el₂.symm)
    have h₃ : w₁' = w₁ := e.injective (ew₁'.trans ew₁.symm)
    have h₄ : w₂' = w₂ := e.injective (ew₂'.trans ew₂.symm)
    rw [h₁] at h₁₂
    rw [h₃] at h₂₁
    rw [h₂, h₄] at h₂₂
    have hx : w₁.1 ≠ w₂.1 := by
      intro he
      have hy : w₁.2 = w₂.2 := by rw [←h₁₁, ←h₁₂, he]
      exact hve (ew₁.symm.trans ((congrArg e (Prod.ext he hy)).trans ew₂))
    have hprod : (l₁.1-l₂.1)*(w₁.1-w₂.1) = 0 := by
      linear_combination h₁₁ - h₁₂ - h₂₁ + h₂₂
    have ha : l₁.1 = l₂.1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hx))
    have hb : l₁.2 = l₂.2 := by
      rw [ha] at h₁₁
      exact add_left_cancel (h₁₁.trans h₂₁.symm)
    exact hue (el₁.symm.trans ((congrArg e (Prod.ext ha hb)).trans el₂))
  · have hfilter : (Finset.univ.filter (fun q : Fin n × Fin n => M q.1 q.2 = true)) = edges := by
      ext q
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Prod.eta]
    have hcard : edges.card = p ^ 3 := by
      rw [show edges = Finset.univ.map f from rfl, Finset.card_map, Finset.card_univ,
        Fintype.card_prod, hV, ZMod.card]
      exact (pow_succ p 2).symm
    rw [hfilter, hcard, Nat.cast_pow]
    have hp₀ : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hr : (n : ℝ) ≤ (2*(p:ℝ))^2 := by exact_mod_cast hn₂
    have hrp := Real.rpow_le_rpow (Nat.cast_nonneg n) hr (show (0:ℝ) ≤ 3/2 by norm_num)
    have hpow : (((2*(p : ℝ))^2)^((3:ℝ)/2)) = (2*(p:ℝ))^3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_nonneg (by norm_num) hp₀)]
      norm_num [Real.rpow_natCast]
    rw [hpow] at hrp
    nlinarith [pow_nonneg hp₀ 3]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

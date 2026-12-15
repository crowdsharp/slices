import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eu/b43-euler-fourth-powers-mod5-nonzero-max-1/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Count of Non-5-Divisible Terms Among (a, b, c) When a⁴ + b⁴ + c⁴ ≡ d⁴ (mod 5) and 5 ∤ d (≤ C) (`max{|{x in [a,b,c] : 5 nmid x}| : (a^4+b^4+c^4) mod 5 = d^4 mod 5, 5 nmid d} <= C  (3 -> sharp 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 0 4, ∀ b ∈ Finset.Icc 0 4, ∀ c ∈ Finset.Icc 0 4, ∀ d ∈ Finset.Icc 1 4, (a ^ 4 + b ^ 4 + c ^ 4) % 5 = (d ^ 4) % 5 → (((if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if c = 0 then 0 else 1) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (1) := by
  intro a ha b hb c hc d hd h
  simp only [Finset.mem_Icc] at ha hb hc hd
  have hsmall : ∀ a b c d : Fin 5, 0 < (d : ℕ) →
      ((a:ℕ)^4 + (b:ℕ)^4 + (c:ℕ)^4) % 5 = (d:ℕ)^4 % 5 →
      (if (a:ℕ)=0 then 0 else 1)+(if (b:ℕ)=0 then 0 else 1)+(if (c:ℕ)=0 then 0 else 1) ≤ (1:ℕ) := by
    decide +kernel
  have hquant := hsmall ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ hd.1 h
  have hNat : ((if a=0 then 0 else 1)+(if b=0 then 0 else 1)+(if c=0 then 0 else 1):ℕ) ≤ 1 := hquant
  exact_mod_cast hNat

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

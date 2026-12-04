import Pass108.PrimeCheck

namespace Subcubic.Pass108
open Oppermann

def factored (l r : ℕ) (w : ℕ × ℕ) := (w.1 = 1 ∨ checkPrime w.1 = true) ∧ checkPrime w.2 = true ∧ l < w.1*w.2 ∧ w.1*w.2 < r
instance (l r : ℕ) (w : ℕ × ℕ) : Decidable (factored l r w) := by unfold factored; infer_instance
private theorem factor_count {l r : ℕ} {w : ℕ × ℕ} (h : factored l r w) :
    ∃ m, l < m ∧ m < r ∧ Oppermann.omega m ≤ 2 := by
  refine ⟨_,h.2.2.1,h.2.2.2,?_⟩
  rcases h.1 with ha|ha
  · rw [ha,one_mul,omega_prime (checkPrime_sound h.2.1)]; decide
  · exact (omega_mul_primes (checkPrime_sound ha) (checkPrime_sound h.2.1)).le

def halves (n : ℕ) (w : (ℕ × ℕ) × (ℕ × ℕ)) :=
  decide (factored (n^2) (n*(n+1)) w.1) && decide (factored (n*(n+1)) ((n+1)^2) w.2)

theorem half_table {a : ℕ} {ws : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : ws.zipIdx.all (fun (w,i) => halves (a+i) w) = true)
    {n : ℕ} (ha : a ≤ n) (hb : n < a+ws.length) : BothAlmostPrime 2 n := by
  let i := n-a
  have hi : i < ws.length := by dsimp [i]; omega
  let w := ws[i]
  have hw : (w,i) ∈ ws.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [w,hi])
  have ht := (List.all_eq_true.mp h) _ hw
  change halves (a+i) w = true at ht
  rw [show a+i=n by dsimp [i]; omega] at ht
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨u,hu,hv,hω⟩ := factor_count (of_decide_eq_true hl)
  obtain ⟨v,hv₁,hv₂,hω'⟩ := factor_count (of_decide_eq_true hr)
  exact ⟨⟨u,⟨hu,hv⟩,hω⟩,⟨v,⟨hv₁,hv₂⟩,hω'⟩⟩
end Subcubic.Pass108

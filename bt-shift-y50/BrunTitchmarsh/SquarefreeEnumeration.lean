import BrunTitchmarsh.SieveWeights
import Mathlib.Data.List.Nodup

/-! A bounded include/exclude traversal of distinct primes. The membership
theorem proves completeness and soundness; the separate Nodup theorem
ensures that summing the traversal does not count any integer twice. -/
namespace BrunTitchmarsh

def squarefreeProducts (W : ℕ) : List ℕ → List ℕ
  | [] => if 1 ≤ W then [1] else []
  | p :: ps => squarefreeProducts W ps ++
      (squarefreeProducts (W / p) ps).map (p * ·)

theorem squarefree_eq_one_of_no_primeFactors {n : ℕ} (hn : Squarefree n)
    (hp : ∀ p ∈ n.primeFactors, False) : n = 1 := by
  have he : n.primeFactors = ∅ := by ext p; simp only [Finset.notMem_empty, iff_false]; exact hp p
  have h := Nat.prod_primeFactors_of_squarefree hn
  simpa [he] using h.symm

theorem squarefree_div_prime_coprime {n p : ℕ} (hn : Squarefree n) (hd : p ∣ n) :
    p.Coprime (n / p) := by
  apply Nat.coprime_of_squarefree_mul
  simpa [Nat.mul_div_cancel' hd] using hn

theorem mem_squarefreeProducts {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hnd : ps.Nodup) (W n : ℕ) :
    n ∈ squarefreeProducts W ps ↔
      n ≤ W ∧ Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∈ ps := by
  induction ps generalizing W n with
  | nil =>
    constructor
    · intro hn
      simp only [squarefreeProducts] at hn
      split_ifs at hn with hW
      · simp only [List.mem_singleton] at hn
        subst n
        exact ⟨hW, squarefree_one, by simp⟩
      · simp at hn
    · rintro ⟨hW, hsq, hp⟩
      have hn : n = 1 := squarefree_eq_one_of_no_primeFactors hsq (by simpa using hp)
      subst n
      simp [squarefreeProducts, hW]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    have hn : p ∉ ps := (List.nodup_cons.mp hnd).1
    have htail := (List.nodup_cons.mp hnd).2
    simp only [squarefreeProducts, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨m, hm, rfl⟩)
      · obtain ⟨hW, hsq, hf⟩ := (ih ht htail W n).mp h
        exact ⟨hW, hsq, fun q hq => List.mem_cons_of_mem p (hf q hq)⟩
      · obtain ⟨hW, hsq, hf⟩ := (ih ht htail (W / p) m).mp hm
        have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr (by
          intro hd
          exact hn (hf p (Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩)))
        refine ⟨?_, (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩, ?_⟩
        · have h := (Nat.le_div_iff_mul_le hp.pos).mp hW
          simpa [Nat.mul_comm] using h
        · intro q hq
          rw [Nat.primeFactors_mul hp.ne_zero hsq.ne_zero] at hq
          rcases Finset.mem_union.mp hq with hq | hq
          · have he : q = p := by simpa [hp.primeFactors] using hq
            simp [he]
          · exact List.mem_cons_of_mem p (hf q hq)
    · rintro ⟨hW, hsq, hf⟩
      by_cases hd : p ∣ n
      · right
        have he : p * (n / p) = n := Nat.mul_div_cancel' hd
        have hcop := squarefree_div_prime_coprime hsq hd
        refine ⟨n / p, (ih ht htail (W / p) (n / p)).mpr ⟨?_, ?_, ?_⟩, he⟩
        · exact Nat.div_le_div_right hW
        · exact hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
        · intro q hq
          have hqn := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hd)
          have hh := hf q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
            hqn, hsq.ne_zero⟩)
          rcases List.mem_cons.mp hh with heq | hmem
          · subst q
            exact False.elim ((hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hq))
          · exact hmem
      · left
        apply (ih ht htail W n).mpr
        refine ⟨hW, hsq, ?_⟩
        intro q hq
        rcases List.mem_cons.mp (hf q hq) with heq | hmem
        · subst q
          exact False.elim (hd (Nat.dvd_of_mem_primeFactors hq))
        · exact hmem

theorem squarefreeProducts_nodup {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hnd : ps.Nodup) (W : ℕ) : (squarefreeProducts W ps).Nodup := by
  induction ps generalizing W with
  | nil => simp only [squarefreeProducts]; split_ifs <;> simp
  | cons p ps ih =>
    have hp := hps p (by simp)
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    obtain ⟨hn, htail⟩ := List.nodup_cons.mp hnd
    rw [squarefreeProducts, List.nodup_append]
    refine ⟨ih ht htail W, (ih ht htail (W / p)).map (mul_right_injective₀ hp.ne_zero), ?_⟩
    intro n hn1 j hj hnj
    subst j
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
    obtain ⟨_, hsq, hf⟩ := (mem_squarefreeProducts ht htail W (p * m)).mp hn1
    exact hn (hf p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p m, hsq.ne_zero⟩))

end BrunTitchmarsh

import BrunTitchmarsh.WheelPrimeEnvelope
import BrunTitchmarsh.MobiusDeletion

/-! All-origin prime envelopes after iterated deletion from the certified wheel. -/
namespace BrunTitchmarsh

theorem prime_factors_chain_le {Q r : ℕ} {ps : List ℕ}
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r)
    (hchain : PrimeDeletionChain Q ps) (hps : ∀ p ∈ ps, p ≤ r) :
    ∀ q : ℕ, q.Prime → q ∣ Q * ps.prod → q ≤ r := by
  induction ps generalizing Q with
  | nil => simpa using hfactors
  | cons p ps ih =>
    obtain ⟨hp, _, htail⟩ := hchain
    have hf : ∀ q : ℕ, q.Prime → q ∣ Q * p → q ≤ r := by
      intro q hq hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact hfactors q hq hd
      · exact (Nat.le_of_dvd hp.pos hd).trans (hps p (by simp))
    have h := ih hf htail (fun q hq => hps q (by simp [hq]))
    simpa only [List.prod_cons, Nat.mul_assoc] using h

theorem primeCounting_deletion_envelope {Q r : ℕ} {ps : List ℕ} {B x y : ℝ}
    (hQ : 0 < Q) (herror : WheelErrorBound Q B)
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r)
    (hchain : PrimeDeletionChain Q ps) (hps : ∀ p ∈ ps, p ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤
      (density Q * (ps.map (fun p : ℕ => 1 - 1 / (p : ℝ))).prod) * y +
        (2 : ℝ)^ps.length * B + Nat.primeCounting r := by
  have hb := iterated_deletion_bound hQ hchain herror
  have h := primeCounting_wheel_linear (prime_factors_chain_le hfactors hchain hps)
    (fun _ _ ha hb' => (hb _ _ ha hb').le) hx hy
  rwa [iterated_deletion_density hQ hchain] at h

theorem primeCounting_deletion19_all_origins {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ (55296 / 323323 : ℝ) * y + (36416 / 1001 : ℝ) := by
  have hchain : PrimeDeletionChain 30030 [17, 19] := by
    norm_num [PrimeDeletionChain]
    decide
  have hps : ∀ p ∈ ([17, 19] : List ℕ), p ≤ 19 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  have h := primeCounting_deletion_envelope (B := (7102 / 1001 : ℝ))
    (by norm_num : 0 < 30030)
    (fun _ _ ha hb => interval_discrepancy_30030 ha hb)
    (fun q hq hd => (prime_factors_30030_le q hq hd).trans (by norm_num : 13 ≤ 19))
    hchain hps hx hy
  have hpi : Nat.primeCounting 19 = 8 := by decide
  norm_num [density_30030, hpi] at h
  convert h using 1
  ring

theorem primeCounting_deletion23_all_origins {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ (110592 / 676039 : ℝ) * y + (65825 / 1001 : ℝ) := by
  have hchain : PrimeDeletionChain 30030 [17, 19, 23] := by
    norm_num [PrimeDeletionChain]
    decide
  have hps : ∀ p ∈ ([17, 19, 23] : List ℕ), p ≤ 23 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have h := primeCounting_deletion_envelope (B := (7102 / 1001 : ℝ))
    (by norm_num : 0 < 30030)
    (fun _ _ ha hb => interval_discrepancy_30030 ha hb)
    (fun q hq hd => (prime_factors_30030_le q hq hd).trans (by norm_num : 13 ≤ 23))
    hchain hps hx hy
  have hpi : Nat.primeCounting 23 = 9 := by decide
  norm_num [density_30030, hpi] at h
  convert h using 1
  ring

theorem primeCounting_deletion29_all_origins {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ (442368 / 2800733 : ℝ) * y + (123642 / 1001 : ℝ) := by
  have hchain : PrimeDeletionChain 30030 [17, 19, 23, 29] := by
    norm_num [PrimeDeletionChain]
    decide
  have hps : ∀ p ∈ ([17, 19, 23, 29] : List ℕ), p ≤ 29 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have h := primeCounting_deletion_envelope (B := (7102 / 1001 : ℝ))
    (by norm_num : 0 < 30030)
    (fun _ _ ha hb => interval_discrepancy_30030 ha hb)
    (fun q hq hd => (prime_factors_30030_le q hq hd).trans (by norm_num : 13 ≤ 29))
    hchain hps hx hy
  have hpi : Nat.primeCounting 29 = 10 := by decide
  norm_num [density_30030, hpi] at h
  convert h using 1
  ring

end BrunTitchmarsh

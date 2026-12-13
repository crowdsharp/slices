import TwoFifthPowersDag.Specs
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases

namespace TwoFifthPowersDag.SmallBoxUpTo30TwoFifthPowersShard

open Specs

private def pairs : List (ℕ × ℕ) :=
  (List.range 30).flatMap fun i => (List.range (30 - i)).map fun j => (i + 1, i + j + 1)

private def powerSum (p : ℕ × ℕ) : ℕ := p.1 ^ 5 + p.2 ^ 5

private theorem mem_pairs {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 30) :
    (a, b) ∈ pairs := by
  apply List.mem_flatMap.mpr
  refine ⟨a - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  exact ⟨b - a, List.mem_range.mpr (by omega), by congr 1 <;> omega⟩

private def noDuplicates : List ℕ → Bool
  | [] => true
  | x :: xs => (xs.all fun y => decide (x ≠ y)) && noDuplicates xs

private theorem nodup_of_check {L : List ℕ} (h : noDuplicates L = true) : L.Nodup := by
  induction L with
  | nil => exact .nil
  | cons x xs ih =>
      simp only [noDuplicates, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact List.nodup_cons.mpr ⟨fun hm => h.1 x hm rfl, ih h.2⟩

private def bucket (r : ℕ) : List (ℕ × ℕ) :=
  pairs.filter fun p => decide (powerSum p % 31 = r)

set_option maxRecDepth 2048 in
private theorem bucket_checked (r : ℕ) (hr : r < 31) :
    noDuplicates ((bucket r).map powerSum) = true := by
  interval_cases r <;> rfl

theorem box30_two_5th_powers_ok : SmallBoxUpTo30TwoFifthPowersShardSpec := by
  rintro ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, hne, hsum⟩
  change powerSum (a, b) = powerSum (c, d) at hsum
  let r := powerSum (a, b) % 31
  have hnodup := nodup_of_check (bucket_checked r (Nat.mod_lt _ (by decide)))
  have haBucket : (a, b) ∈ bucket r :=
    List.mem_filter.mpr ⟨mem_pairs ha hab hb, by simp [r]⟩
  have hcBucket : (c, d) ∈ bucket r :=
    List.mem_filter.mpr ⟨mem_pairs hc hcd hd, by simp [r, hsum]⟩
  have hij : (a, b) = (c, d) :=
    (List.nodup_map_iff_inj_on (List.Nodup.of_map powerSum hnodup)).mp hnodup
      _ haBucket _ hcBucket hsum
  exact hne.elim (fun h => h (congrArg Prod.fst hij)) (fun h => h (congrArg Prod.snd hij))

#print axioms box30_two_5th_powers_ok

end TwoFifthPowersDag.SmallBoxUpTo30TwoFifthPowersShard

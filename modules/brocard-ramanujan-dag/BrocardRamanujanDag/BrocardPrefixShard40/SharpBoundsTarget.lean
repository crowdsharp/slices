import BrocardRamanujanDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace BrocardRamanujanDag.BrocardPrefixShard40

private theorem between_squares {s m t : ℕ} (hlo : s^2 < t) (hhi : t < (s+1)^2)
    (h : t = m^2) : False := by
  by_cases hm : m ≤ s
  · have hle : m^2 ≤ s^2 := Nat.pow_le_pow_left hm 2
    omega
  · have hle : (s+1)^2 ≤ m^2 := Nat.pow_le_pow_left (by omega) 2
    omega

theorem brocard_prefix_40_ok : BrocardRamanujanDag.Specs.BrocardPrefixShard40Spec := by
  intro n m hn hn' h
  interval_cases n
  · exact (between_squares (s := 1) (m := m) (by decide +kernel : 1^2 < (1 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 1) (m := m) (by decide +kernel : 1^2 < (2 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 2) (m := m) (by decide +kernel : 2^2 < (3 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact (between_squares (s := 26) (m := m) (by decide +kernel : 26^2 < (6 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact Or.inr (Or.inr rfl)
  · exact (between_squares (s := 200) (m := m) (by decide +kernel : 200^2 < (8 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 602) (m := m) (by decide +kernel : 602^2 < (9 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 1904) (m := m) (by decide +kernel : 1904^2 < (10 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 6317) (m := m) (by decide +kernel : 6317^2 < (11 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 21886) (m := m) (by decide +kernel : 21886^2 < (12 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 78911) (m := m) (by decide +kernel : 78911^2 < (13 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 295259) (m := m) (by decide +kernel : 295259^2 < (14 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 1143535) (m := m) (by decide +kernel : 1143535^2 < (15 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 4574143) (m := m) (by decide +kernel : 4574143^2 < (16 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 18859677) (m := m) (by decide +kernel : 18859677^2 < (17 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 80014834) (m := m) (by decide +kernel : 80014834^2 < (18 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 348776576) (m := m) (by decide +kernel : 348776576^2 < (19 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 1559776268) (m := m) (by decide +kernel : 1559776268^2 < (20 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 7147792818) (m := m) (by decide +kernel : 7147792818^2 < (21 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 33526120082) (m := m) (by decide +kernel : 33526120082^2 < (22 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 160785623545) (m := m) (by decide +kernel : 160785623545^2 < (23 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 787685471322) (m := m) (by decide +kernel : 787685471322^2 < (24 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 3938427356614) (m := m) (by decide +kernel : 3938427356614^2 < (25 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 20082117944245) (m := m) (by decide +kernel : 20082117944245^2 < (26 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 104349745809073) (m := m) (by decide +kernel : 104349745809073^2 < (27 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 552166953567228) (m := m) (by decide +kernel : 552166953567228^2 < (28 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 2973510046012910) (m := m) (by decide +kernel : 2973510046012910^2 < (29 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 16286585271694955) (m := m) (by decide +kernel : 16286585271694955^2 < (30 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 90679869067935485) (m := m) (by decide +kernel : 90679869067935485^2 < (31 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 512962802680363491) (m := m) (by decide +kernel : 512962802680363491^2 < (32 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 2946746955341073478) (m := m) (by decide +kernel : 2946746955341073478^2 < (33 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 17182339742875652406) (m := m) (by decide +kernel : 17182339742875652406^2 < (34 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 101652092779175702171) (m := m) (by decide +kernel : 101652092779175702171^2 < (35 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 609912556675054213027) (m := m) (by decide +kernel : 609912556675054213027^2 < (36 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 3709953246501409085690) (m := m) (by decide +kernel : 3709953246501409085690^2 < (37 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 22869687743093501007951) (m := m) (by decide +kernel : 22869687743093501007951^2 < (38 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 142821154179615294686593) (m := m) (by decide +kernel : 142821154179615294686593^2 < (39 : ℕ).factorial+1) (by decide +kernel) h).elim
  · exact (between_squares (s := 903280290523322408635610) (m := m) (by decide +kernel : 903280290523322408635610^2 < (40 : ℕ).factorial+1) (by decide +kernel) h).elim


end BrocardRamanujanDag.BrocardPrefixShard40

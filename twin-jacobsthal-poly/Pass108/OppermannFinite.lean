import Pass108.Halves0
import Pass108.Halves1
import Pass108.Halves2
import Pass108.Halves3
import Pass108.Halves4
import Pass108.Halves5
import Pass108.Halves6
import Oppermann.Ladder
import Oppermann.Backup

namespace Subcubic.Pass108
open Oppermann

theorem halves_small {n : ℕ} (hn : 2 ≤ n) (hh : n ≤ 1724) : BothAlmostPrime 2 n := by
  by_cases h258 : n < 258
  · exact halves2 (by omega) h258
  by_cases h514 : n < 514
  · exact halves258 (by omega) h514
  by_cases h770 : n < 770
  · exact halves514 (by omega) h770
  by_cases h1026 : n < 1026
  · exact halves770 (by omega) h1026
  by_cases h1282 : n < 1282
  · exact halves1026 (by omega) h1282
  by_cases h1538 : n < 1538
  · exact halves1282 (by omega) h1538
  exact halves1538 (by omega) (by omega)

theorem halves_before_ladder (hg : GapBound 1724 (68*10^18)) {n : ℕ}
    (hn : 2 ≤ n) (hh : n ≤ 70000000000000) : BothAlmostPrime 2 n := by
  by_cases ha : n ≤ 1724
  · exact halves_small hn ha
  by_cases hb : n ≤ 1000000000
  · have hsq : (n+1)^2 < 68*10^18 :=
      (Nat.pow_le_pow_left (show n+1 ≤ 1000000001 by omega) 2).trans_lt (by decide)
    have hm : n*(n+1) = n^2+n := by ring
    have he : (n+1)^2 = n*(n+1)+n+1 := by ring
    have hn2 : 2 ≤ n^2 := by nlinarith
    obtain ⟨p,hp,hlo,hhi⟩ := prime_after_integer hg hn2 (by omega : n^2 < 68*10^18)
    obtain ⟨q,hq,hlo',hhi'⟩ := prime_after_integer hg (by omega : 2 ≤ n*(n+1))
      (by omega : n*(n+1) < 68*10^18)
    exact ⟨⟨p,⟨hlo,by omega⟩,by rw [omega_prime hp]; decide⟩,
      ⟨q,⟨hlo',by omega⟩,by rw [omega_prime hq]; decide⟩⟩
  by_cases hc : n ≤ 2000000000000
  · exact block_bothAlmostPrime (p:=500009) (lo:=1000000000) (hi:=2000000000000)
      hg (by decide) (by norm_num) (by decide) (by decide) (by omega) hc
  exact block_bothAlmostPrime (p:=1000000007) (lo:=2000000000000) (hi:=70000000000000)
    hg (by decide) (by norm_num) (by decide) (by decide) (by omega) hh

theorem primary_finite (hg : GapBound 1724 (10^20)) {n : ℕ}
    (hn : 2 ≤ n) (hh : n ≤ 57248328040473809) : BothAlmostPrime 2 n := by
  by_cases h : n ≤ 70000000000000
  · apply halves_before_ladder _ hn h
    intro q r hq hr hqr hc hQ
    exact hg q r hq hr hqr hc (hQ.trans_le (by decide))
  · exact nine_prime_bridge hg (by omega) hh

theorem backup_finite (hg : GapBound 1724 (68*10^18)) {n : ℕ}
    (hn : 2 ≤ n) (hh : n ≤ 37538805677171082) : BothAlmostPrime 2 n := by
  by_cases h : n ≤ 70000000000000
  · exact halves_before_ladder hg hn h
  · exact Backup.seven_prime_bridge hg (by omega) hh

end Subcubic.Pass108

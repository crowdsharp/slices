import Pass83Tally

namespace TwinBrunSieve.Certificate83
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private def ok (p : ℕ) := !(Certificate80.primeCheck p) || decide (p ∣ trialProduct)
private def covered (n : ℕ) := ∀ p < n, ok p = true
private theorem extend {a n : ℕ} (h : covered a)
    (hc : (List.range n).all (fun i => ok (a+i)) = true) : covered (a+n) := by
  intro p hp
  by_cases hh : p < a
  · exact h p hh
  · have ht := List.all_eq_true.mp hc (p-a) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le (by omega : a ≤ p)] using ht
private theorem table : covered 3116 := by
  have h0 : covered 0 := by intro p hp; omega
  have h64 : covered 64 := extend (a:=0) (n:=64) h0 (by decide +kernel)
  have h128 : covered 128 := extend (a:=64) (n:=64) h64 (by decide +kernel)
  have h192 : covered 192 := extend (a:=128) (n:=64) h128 (by decide +kernel)
  have h256 : covered 256 := extend (a:=192) (n:=64) h192 (by decide +kernel)
  have h320 : covered 320 := extend (a:=256) (n:=64) h256 (by decide +kernel)
  have h384 : covered 384 := extend (a:=320) (n:=64) h320 (by decide +kernel)
  have h448 : covered 448 := extend (a:=384) (n:=64) h384 (by decide +kernel)
  have h512 : covered 512 := extend (a:=448) (n:=64) h448 (by decide +kernel)
  have h576 : covered 576 := extend (a:=512) (n:=64) h512 (by decide +kernel)
  have h640 : covered 640 := extend (a:=576) (n:=64) h576 (by decide +kernel)
  have h704 : covered 704 := extend (a:=640) (n:=64) h640 (by decide +kernel)
  have h768 : covered 768 := extend (a:=704) (n:=64) h704 (by decide +kernel)
  have h832 : covered 832 := extend (a:=768) (n:=64) h768 (by decide +kernel)
  have h896 : covered 896 := extend (a:=832) (n:=64) h832 (by decide +kernel)
  have h960 : covered 960 := extend (a:=896) (n:=64) h896 (by decide +kernel)
  have h1024 : covered 1024 := extend (a:=960) (n:=64) h960 (by decide +kernel)
  have h1088 : covered 1088 := extend (a:=1024) (n:=64) h1024 (by decide +kernel)
  have h1152 : covered 1152 := extend (a:=1088) (n:=64) h1088 (by decide +kernel)
  have h1216 : covered 1216 := extend (a:=1152) (n:=64) h1152 (by decide +kernel)
  have h1280 : covered 1280 := extend (a:=1216) (n:=64) h1216 (by decide +kernel)
  have h1344 : covered 1344 := extend (a:=1280) (n:=64) h1280 (by decide +kernel)
  have h1408 : covered 1408 := extend (a:=1344) (n:=64) h1344 (by decide +kernel)
  have h1472 : covered 1472 := extend (a:=1408) (n:=64) h1408 (by decide +kernel)
  have h1536 : covered 1536 := extend (a:=1472) (n:=64) h1472 (by decide +kernel)
  have h1600 : covered 1600 := extend (a:=1536) (n:=64) h1536 (by decide +kernel)
  have h1664 : covered 1664 := extend (a:=1600) (n:=64) h1600 (by decide +kernel)
  have h1728 : covered 1728 := extend (a:=1664) (n:=64) h1664 (by decide +kernel)
  have h1792 : covered 1792 := extend (a:=1728) (n:=64) h1728 (by decide +kernel)
  have h1856 : covered 1856 := extend (a:=1792) (n:=64) h1792 (by decide +kernel)
  have h1920 : covered 1920 := extend (a:=1856) (n:=64) h1856 (by decide +kernel)
  have h1984 : covered 1984 := extend (a:=1920) (n:=64) h1920 (by decide +kernel)
  have h2048 : covered 2048 := extend (a:=1984) (n:=64) h1984 (by decide +kernel)
  have h2112 : covered 2112 := extend (a:=2048) (n:=64) h2048 (by decide +kernel)
  have h2176 : covered 2176 := extend (a:=2112) (n:=64) h2112 (by decide +kernel)
  have h2240 : covered 2240 := extend (a:=2176) (n:=64) h2176 (by decide +kernel)
  have h2304 : covered 2304 := extend (a:=2240) (n:=64) h2240 (by decide +kernel)
  have h2368 : covered 2368 := extend (a:=2304) (n:=64) h2304 (by decide +kernel)
  have h2432 : covered 2432 := extend (a:=2368) (n:=64) h2368 (by decide +kernel)
  have h2496 : covered 2496 := extend (a:=2432) (n:=64) h2432 (by decide +kernel)
  have h2560 : covered 2560 := extend (a:=2496) (n:=64) h2496 (by decide +kernel)
  have h2624 : covered 2624 := extend (a:=2560) (n:=64) h2560 (by decide +kernel)
  have h2688 : covered 2688 := extend (a:=2624) (n:=64) h2624 (by decide +kernel)
  have h2752 : covered 2752 := extend (a:=2688) (n:=64) h2688 (by decide +kernel)
  have h2816 : covered 2816 := extend (a:=2752) (n:=64) h2752 (by decide +kernel)
  have h2880 : covered 2880 := extend (a:=2816) (n:=64) h2816 (by decide +kernel)
  have h2944 : covered 2944 := extend (a:=2880) (n:=64) h2880 (by decide +kernel)
  have h3008 : covered 3008 := extend (a:=2944) (n:=64) h2944 (by decide +kernel)
  have h3072 : covered 3072 := extend (a:=3008) (n:=64) h3008 (by decide +kernel)
  have h3116 : covered 3116 := extend (a:=3072) (n:=44) h3072 (by decide +kernel)
  exact h3116
theorem small_divides (d : Fin 3116) (hd : Certificate80.primeCheck d = true) : d.val ∣ trialProduct := by
  have h := table d.val d.isLt
  simpa [ok,hd] using h
end TwinBrunSieve.Certificate83

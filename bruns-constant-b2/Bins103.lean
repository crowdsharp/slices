import Bins103_000
import Bins103_016
import Bins103_032
import Bins103_048
import Bins103_064
import Bins103_080
import Bins103_096
import Bins103_112
import Bins103_128
import Bins103_144
import Bins103_160
import Bins103_176
import Bins103_192
import Bins103_208
import Bins103_224
import Bins103_240
import Bins103_256
import Bins103_272
import Bins103_288
import Bins103_304
import Bins103_320
import Bins103_336
import Bins103_352
import Bins103_368
import Bins103_384
import Bins103_400
import Bins103_416
import Bins103_432
import Bins103_448
import Bins103_464
import Bins103_480
import Bins103_496

namespace TwinBrunSieve.Certificate103
open scoped BigOperators
theorem codes_total : (∑ i ∈ Finset.range 511, code103 (i+2)) = 836446975 := by
  have split (a n : ℕ) : (∑ i ∈ Finset.range (a+n), code103 (i+2)) =
      (∑ i ∈ Finset.range a, code103 (i+2)) + ∑ i ∈ Finset.range n, code103 (a+i+2) := by
    rw [Finset.sum_range_add]
  rw [show 511=496+15 from rfl,split 496 15,block496]
  rw [show 496=480+16 from rfl,split 480 16,block480]
  rw [show 480=464+16 from rfl,split 464 16,block464]
  rw [show 464=448+16 from rfl,split 448 16,block448]
  rw [show 448=432+16 from rfl,split 432 16,block432]
  rw [show 432=416+16 from rfl,split 416 16,block416]
  rw [show 416=400+16 from rfl,split 400 16,block400]
  rw [show 400=384+16 from rfl,split 384 16,block384]
  rw [show 384=368+16 from rfl,split 368 16,block368]
  rw [show 368=352+16 from rfl,split 352 16,block352]
  rw [show 352=336+16 from rfl,split 336 16,block336]
  rw [show 336=320+16 from rfl,split 320 16,block320]
  rw [show 320=304+16 from rfl,split 304 16,block304]
  rw [show 304=288+16 from rfl,split 288 16,block288]
  rw [show 288=272+16 from rfl,split 272 16,block272]
  rw [show 272=256+16 from rfl,split 256 16,block256]
  rw [show 256=240+16 from rfl,split 240 16,block240]
  rw [show 240=224+16 from rfl,split 224 16,block224]
  rw [show 224=208+16 from rfl,split 208 16,block208]
  rw [show 208=192+16 from rfl,split 192 16,block192]
  rw [show 192=176+16 from rfl,split 176 16,block176]
  rw [show 176=160+16 from rfl,split 160 16,block160]
  rw [show 160=144+16 from rfl,split 144 16,block144]
  rw [show 144=128+16 from rfl,split 128 16,block128]
  rw [show 128=112+16 from rfl,split 112 16,block112]
  rw [show 112=96+16 from rfl,split 96 16,block96]
  rw [show 96=80+16 from rfl,split 80 16,block80]
  rw [show 80=64+16 from rfl,split 64 16,block64]
  rw [show 64=48+16 from rfl,split 48 16,block48]
  rw [show 48=32+16 from rfl,split 32 16,block32]
  rw [show 32=16+16 from rfl,split 16 16,block16]
  have h := block0
  norm_num only [Nat.zero_add] at h
  rw [h]
end TwinBrunSieve.Certificate103

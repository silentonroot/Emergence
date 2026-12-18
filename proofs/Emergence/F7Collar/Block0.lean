module
public import Emergence.F7Collar.Range

@[expose] public section
namespace Emergence.F7.Collar

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem rows0 : InRange 0 32 := by decide +kernel
private theorem rows32 : InRange 32 32 := by decide +kernel
private theorem rows64 : InRange 64 32 := by decide +kernel
private theorem rows96 : InRange 96 32 := by decide +kernel
private theorem rows128 : InRange 128 32 := by decide +kernel
private theorem rows160 : InRange 160 32 := by decide +kernel
private theorem rows192 : InRange 192 32 := by decide +kernel
private theorem rows224 : InRange 224 32 := by decide +kernel
private theorem rows256 : InRange 256 32 := by decide +kernel
private theorem rows288 : InRange 288 32 := by decide +kernel
private theorem rows320 : InRange 320 32 := by decide +kernel
private theorem rows352 : InRange 352 32 := by decide +kernel
private theorem rows384 : InRange 384 32 := by decide +kernel
private theorem rows416 : InRange 416 32 := by decide +kernel
private theorem rows448 : InRange 448 32 := by decide +kernel
private theorem rows480 : InRange 480 32 := by decide +kernel
private theorem rows512 : InRange 512 32 := by decide +kernel
private theorem rows544 : InRange 544 32 := by decide +kernel
private theorem rows576 : InRange 576 32 := by decide +kernel
private theorem rows608 : InRange 608 32 := by decide +kernel
private theorem rows640 : InRange 640 32 := by decide +kernel
private theorem rows672 : InRange 672 32 := by decide +kernel
private theorem rows704 : InRange 704 32 := by decide +kernel
private theorem rows736 : InRange 736 32 := by decide +kernel
private theorem rows768 : InRange 768 32 := by decide +kernel
private theorem rows800 : InRange 800 32 := by decide +kernel
private theorem rows832 : InRange 832 32 := by decide +kernel
private theorem rows864 : InRange 864 32 := by decide +kernel
private theorem rows896 : InRange 896 32 := by decide +kernel
private theorem rows928 : InRange 928 32 := by decide +kernel
private theorem rows960 : InRange 960 32 := by decide +kernel
private theorem rows992 : InRange 992 32 := by decide +kernel
private theorem rows1024 : InRange 1024 32 := by decide +kernel
private theorem rows1056 : InRange 1056 32 := by decide +kernel
private theorem rows1088 : InRange 1088 32 := by decide +kernel
private theorem rows1120 : InRange 1120 32 := by decide +kernel
private theorem rows1152 : InRange 1152 32 := by decide +kernel
private theorem rows1184 : InRange 1184 32 := by decide +kernel
private theorem rows1216 : InRange 1216 32 := by decide +kernel
private theorem rows1248 : InRange 1248 32 := by decide +kernel
private theorem rows1280 : InRange 1280 32 := by decide +kernel
private theorem rows1312 : InRange 1312 32 := by decide +kernel
private theorem rows1344 : InRange 1344 32 := by decide +kernel
private theorem rows1376 : InRange 1376 32 := by decide +kernel
private theorem rows1408 : InRange 1408 32 := by decide +kernel
private theorem rows1440 : InRange 1440 32 := by decide +kernel
private theorem rows1472 : InRange 1472 32 := by decide +kernel
private theorem rows1504 : InRange 1504 32 := by decide +kernel
private theorem rows1536 : InRange 1536 32 := by decide +kernel
private theorem rows1568 : InRange 1568 32 := by decide +kernel
private theorem rows1600 : InRange 1600 32 := by decide +kernel
private theorem rows1632 : InRange 1632 32 := by decide +kernel
private theorem rows1664 : InRange 1664 32 := by decide +kernel
private theorem rows1696 : InRange 1696 32 := by decide +kernel
private theorem rows1728 : InRange 1728 32 := by decide +kernel
private theorem rows1760 : InRange 1760 32 := by decide +kernel
private theorem rows1792 : InRange 1792 32 := by decide +kernel
private theorem rows1824 : InRange 1824 32 := by decide +kernel
private theorem rows1856 : InRange 1856 32 := by decide +kernel
private theorem rows1888 : InRange 1888 32 := by decide +kernel
private theorem rows1920 : InRange 1920 32 := by decide +kernel
private theorem rows1952 : InRange 1952 32 := by decide +kernel
private theorem rows1984 : InRange 1984 32 := by decide +kernel
private theorem rows2016 : InRange 2016 32 := by decide +kernel
private theorem rows2048 : InRange 2048 32 := by decide +kernel
private theorem rows2080 : InRange 2080 32 := by decide +kernel
private theorem rows2112 : InRange 2112 32 := by decide +kernel
private theorem rows2144 : InRange 2144 32 := by decide +kernel
private theorem rows2176 : InRange 2176 32 := by decide +kernel
private theorem rows2208 : InRange 2208 32 := by decide +kernel
private theorem rows2240 : InRange 2240 32 := by decide +kernel
private theorem rows2272 : InRange 2272 32 := by decide +kernel
private theorem rows2304 : InRange 2304 32 := by decide +kernel
private theorem rows2336 : InRange 2336 32 := by decide +kernel
private theorem rows2368 : InRange 2368 32 := by decide +kernel
private theorem rows2400 : InRange 2400 32 := by decide +kernel
private theorem rows2432 : InRange 2432 32 := by decide +kernel
private theorem rows2464 : InRange 2464 32 := by decide +kernel
private theorem rows2496 : InRange 2496 32 := by decide +kernel
private theorem rows2528 : InRange 2528 32 := by decide +kernel

theorem block0 : InRange 0 2560 :=
  (combine (combine (combine (combine (combine (combine rows0
            rows32)
          (combine rows64
            (combine rows96
              rows128)))
        (combine (combine rows160
            rows192)
          (combine rows224
            (combine rows256
              rows288))))
      (combine (combine (combine rows320
            rows352)
          (combine rows384
            (combine rows416
              rows448)))
        (combine (combine rows480
            rows512)
          (combine rows544
            (combine rows576
              rows608)))))
    (combine (combine (combine (combine rows640
            rows672)
          (combine rows704
            (combine rows736
              rows768)))
        (combine (combine rows800
            rows832)
          (combine rows864
            (combine rows896
              rows928))))
      (combine (combine (combine rows960
            rows992)
          (combine rows1024
            (combine rows1056
              rows1088)))
        (combine (combine rows1120
            rows1152)
          (combine rows1184
            (combine rows1216
              rows1248))))))
  (combine (combine (combine (combine (combine rows1280
            rows1312)
          (combine rows1344
            (combine rows1376
              rows1408)))
        (combine (combine rows1440
            rows1472)
          (combine rows1504
            (combine rows1536
              rows1568))))
      (combine (combine (combine rows1600
            rows1632)
          (combine rows1664
            (combine rows1696
              rows1728)))
        (combine (combine rows1760
            rows1792)
          (combine rows1824
            (combine rows1856
              rows1888)))))
    (combine (combine (combine (combine rows1920
            rows1952)
          (combine rows1984
            (combine rows2016
              rows2048)))
        (combine (combine rows2080
            rows2112)
          (combine rows2144
            (combine rows2176
              rows2208))))
      (combine (combine (combine rows2240
            rows2272)
          (combine rows2304
            (combine rows2336
              rows2368)))
        (combine (combine rows2400
            rows2432)
          (combine rows2464
            (combine rows2496
              rows2528)))))))

end Emergence.F7.Collar

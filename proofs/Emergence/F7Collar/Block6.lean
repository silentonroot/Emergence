module
public import Emergence.F7Collar.Range

@[expose] public section
namespace Emergence.F7.Collar

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem rows15360 : InRange 15360 32 := by decide +kernel
private theorem rows15392 : InRange 15392 32 := by decide +kernel
private theorem rows15424 : InRange 15424 32 := by decide +kernel
private theorem rows15456 : InRange 15456 32 := by decide +kernel
private theorem rows15488 : InRange 15488 32 := by decide +kernel
private theorem rows15520 : InRange 15520 32 := by decide +kernel
private theorem rows15552 : InRange 15552 32 := by decide +kernel
private theorem rows15584 : InRange 15584 32 := by decide +kernel
private theorem rows15616 : InRange 15616 32 := by decide +kernel
private theorem rows15648 : InRange 15648 32 := by decide +kernel
private theorem rows15680 : InRange 15680 32 := by decide +kernel
private theorem rows15712 : InRange 15712 32 := by decide +kernel
private theorem rows15744 : InRange 15744 32 := by decide +kernel
private theorem rows15776 : InRange 15776 32 := by decide +kernel
private theorem rows15808 : InRange 15808 32 := by decide +kernel
private theorem rows15840 : InRange 15840 32 := by decide +kernel
private theorem rows15872 : InRange 15872 32 := by decide +kernel
private theorem rows15904 : InRange 15904 32 := by decide +kernel
private theorem rows15936 : InRange 15936 32 := by decide +kernel
private theorem rows15968 : InRange 15968 32 := by decide +kernel
private theorem rows16000 : InRange 16000 32 := by decide +kernel
private theorem rows16032 : InRange 16032 32 := by decide +kernel
private theorem rows16064 : InRange 16064 32 := by decide +kernel
private theorem rows16096 : InRange 16096 32 := by decide +kernel
private theorem rows16128 : InRange 16128 32 := by decide +kernel
private theorem rows16160 : InRange 16160 32 := by decide +kernel
private theorem rows16192 : InRange 16192 32 := by decide +kernel
private theorem rows16224 : InRange 16224 32 := by decide +kernel
private theorem rows16256 : InRange 16256 32 := by decide +kernel
private theorem rows16288 : InRange 16288 32 := by decide +kernel
private theorem rows16320 : InRange 16320 32 := by decide +kernel
private theorem rows16352 : InRange 16352 32 := by decide +kernel
private theorem rows16384 : InRange 16384 32 := by decide +kernel
private theorem rows16416 : InRange 16416 32 := by decide +kernel
private theorem rows16448 : InRange 16448 32 := by decide +kernel
private theorem rows16480 : InRange 16480 32 := by decide +kernel
private theorem rows16512 : InRange 16512 32 := by decide +kernel
private theorem rows16544 : InRange 16544 32 := by decide +kernel
private theorem rows16576 : InRange 16576 32 := by decide +kernel
private theorem rows16608 : InRange 16608 32 := by decide +kernel
private theorem rows16640 : InRange 16640 32 := by decide +kernel
private theorem rows16672 : InRange 16672 32 := by decide +kernel
private theorem rows16704 : InRange 16704 32 := by decide +kernel
private theorem rows16736 : InRange 16736 32 := by decide +kernel
private theorem rows16768 : InRange 16768 32 := by decide +kernel
private theorem rows16800 : InRange 16800 32 := by decide +kernel
private theorem rows16832 : InRange 16832 32 := by decide +kernel
private theorem rows16864 : InRange 16864 32 := by decide +kernel
private theorem rows16896 : InRange 16896 32 := by decide +kernel
private theorem rows16928 : InRange 16928 32 := by decide +kernel
private theorem rows16960 : InRange 16960 32 := by decide +kernel
private theorem rows16992 : InRange 16992 32 := by decide +kernel
private theorem rows17024 : InRange 17024 32 := by decide +kernel
private theorem rows17056 : InRange 17056 32 := by decide +kernel
private theorem rows17088 : InRange 17088 32 := by decide +kernel
private theorem rows17120 : InRange 17120 32 := by decide +kernel
private theorem rows17152 : InRange 17152 32 := by decide +kernel
private theorem rows17184 : InRange 17184 32 := by decide +kernel
private theorem rows17216 : InRange 17216 32 := by decide +kernel
private theorem rows17248 : InRange 17248 32 := by decide +kernel
private theorem rows17280 : InRange 17280 32 := by decide +kernel
private theorem rows17312 : InRange 17312 32 := by decide +kernel
private theorem rows17344 : InRange 17344 32 := by decide +kernel
private theorem rows17376 : InRange 17376 32 := by decide +kernel
private theorem rows17408 : InRange 17408 32 := by decide +kernel
private theorem rows17440 : InRange 17440 32 := by decide +kernel
private theorem rows17472 : InRange 17472 32 := by decide +kernel
private theorem rows17504 : InRange 17504 32 := by decide +kernel
private theorem rows17536 : InRange 17536 32 := by decide +kernel
private theorem rows17568 : InRange 17568 32 := by decide +kernel
private theorem rows17600 : InRange 17600 32 := by decide +kernel
private theorem rows17632 : InRange 17632 32 := by decide +kernel
private theorem rows17664 : InRange 17664 32 := by decide +kernel
private theorem rows17696 : InRange 17696 32 := by decide +kernel
private theorem rows17728 : InRange 17728 32 := by decide +kernel
private theorem rows17760 : InRange 17760 32 := by decide +kernel
private theorem rows17792 : InRange 17792 32 := by decide +kernel
private theorem rows17824 : InRange 17824 32 := by decide +kernel
private theorem rows17856 : InRange 17856 32 := by decide +kernel
private theorem rows17888 : InRange 17888 32 := by decide +kernel

theorem block6 : InRange 15360 2560 :=
  (combine (combine (combine (combine (combine (combine rows15360
            rows15392)
          (combine rows15424
            (combine rows15456
              rows15488)))
        (combine (combine rows15520
            rows15552)
          (combine rows15584
            (combine rows15616
              rows15648))))
      (combine (combine (combine rows15680
            rows15712)
          (combine rows15744
            (combine rows15776
              rows15808)))
        (combine (combine rows15840
            rows15872)
          (combine rows15904
            (combine rows15936
              rows15968)))))
    (combine (combine (combine (combine rows16000
            rows16032)
          (combine rows16064
            (combine rows16096
              rows16128)))
        (combine (combine rows16160
            rows16192)
          (combine rows16224
            (combine rows16256
              rows16288))))
      (combine (combine (combine rows16320
            rows16352)
          (combine rows16384
            (combine rows16416
              rows16448)))
        (combine (combine rows16480
            rows16512)
          (combine rows16544
            (combine rows16576
              rows16608))))))
  (combine (combine (combine (combine (combine rows16640
            rows16672)
          (combine rows16704
            (combine rows16736
              rows16768)))
        (combine (combine rows16800
            rows16832)
          (combine rows16864
            (combine rows16896
              rows16928))))
      (combine (combine (combine rows16960
            rows16992)
          (combine rows17024
            (combine rows17056
              rows17088)))
        (combine (combine rows17120
            rows17152)
          (combine rows17184
            (combine rows17216
              rows17248)))))
    (combine (combine (combine (combine rows17280
            rows17312)
          (combine rows17344
            (combine rows17376
              rows17408)))
        (combine (combine rows17440
            rows17472)
          (combine rows17504
            (combine rows17536
              rows17568))))
      (combine (combine (combine rows17600
            rows17632)
          (combine rows17664
            (combine rows17696
              rows17728)))
        (combine (combine rows17760
            rows17792)
          (combine rows17824
            (combine rows17856
              rows17888)))))))

end Emergence.F7.Collar

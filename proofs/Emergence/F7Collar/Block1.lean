module
public import Emergence.F7Collar.Range

@[expose] public section
namespace Emergence.F7.Collar

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem rows2560 : InRange 2560 32 := by decide +kernel
private theorem rows2592 : InRange 2592 32 := by decide +kernel
private theorem rows2624 : InRange 2624 32 := by decide +kernel
private theorem rows2656 : InRange 2656 32 := by decide +kernel
private theorem rows2688 : InRange 2688 32 := by decide +kernel
private theorem rows2720 : InRange 2720 32 := by decide +kernel
private theorem rows2752 : InRange 2752 32 := by decide +kernel
private theorem rows2784 : InRange 2784 32 := by decide +kernel
private theorem rows2816 : InRange 2816 32 := by decide +kernel
private theorem rows2848 : InRange 2848 32 := by decide +kernel
private theorem rows2880 : InRange 2880 32 := by decide +kernel
private theorem rows2912 : InRange 2912 32 := by decide +kernel
private theorem rows2944 : InRange 2944 32 := by decide +kernel
private theorem rows2976 : InRange 2976 32 := by decide +kernel
private theorem rows3008 : InRange 3008 32 := by decide +kernel
private theorem rows3040 : InRange 3040 32 := by decide +kernel
private theorem rows3072 : InRange 3072 32 := by decide +kernel
private theorem rows3104 : InRange 3104 32 := by decide +kernel
private theorem rows3136 : InRange 3136 32 := by decide +kernel
private theorem rows3168 : InRange 3168 32 := by decide +kernel
private theorem rows3200 : InRange 3200 32 := by decide +kernel
private theorem rows3232 : InRange 3232 32 := by decide +kernel
private theorem rows3264 : InRange 3264 32 := by decide +kernel
private theorem rows3296 : InRange 3296 32 := by decide +kernel
private theorem rows3328 : InRange 3328 32 := by decide +kernel
private theorem rows3360 : InRange 3360 32 := by decide +kernel
private theorem rows3392 : InRange 3392 32 := by decide +kernel
private theorem rows3424 : InRange 3424 32 := by decide +kernel
private theorem rows3456 : InRange 3456 32 := by decide +kernel
private theorem rows3488 : InRange 3488 32 := by decide +kernel
private theorem rows3520 : InRange 3520 32 := by decide +kernel
private theorem rows3552 : InRange 3552 32 := by decide +kernel
private theorem rows3584 : InRange 3584 32 := by decide +kernel
private theorem rows3616 : InRange 3616 32 := by decide +kernel
private theorem rows3648 : InRange 3648 32 := by decide +kernel
private theorem rows3680 : InRange 3680 32 := by decide +kernel
private theorem rows3712 : InRange 3712 32 := by decide +kernel
private theorem rows3744 : InRange 3744 32 := by decide +kernel
private theorem rows3776 : InRange 3776 32 := by decide +kernel
private theorem rows3808 : InRange 3808 32 := by decide +kernel
private theorem rows3840 : InRange 3840 32 := by decide +kernel
private theorem rows3872 : InRange 3872 32 := by decide +kernel
private theorem rows3904 : InRange 3904 32 := by decide +kernel
private theorem rows3936 : InRange 3936 32 := by decide +kernel
private theorem rows3968 : InRange 3968 32 := by decide +kernel
private theorem rows4000 : InRange 4000 32 := by decide +kernel
private theorem rows4032 : InRange 4032 32 := by decide +kernel
private theorem rows4064 : InRange 4064 32 := by decide +kernel
private theorem rows4096 : InRange 4096 32 := by decide +kernel
private theorem rows4128 : InRange 4128 32 := by decide +kernel
private theorem rows4160 : InRange 4160 32 := by decide +kernel
private theorem rows4192 : InRange 4192 32 := by decide +kernel
private theorem rows4224 : InRange 4224 32 := by decide +kernel
private theorem rows4256 : InRange 4256 32 := by decide +kernel
private theorem rows4288 : InRange 4288 32 := by decide +kernel
private theorem rows4320 : InRange 4320 32 := by decide +kernel
private theorem rows4352 : InRange 4352 32 := by decide +kernel
private theorem rows4384 : InRange 4384 32 := by decide +kernel
private theorem rows4416 : InRange 4416 32 := by decide +kernel
private theorem rows4448 : InRange 4448 32 := by decide +kernel
private theorem rows4480 : InRange 4480 32 := by decide +kernel
private theorem rows4512 : InRange 4512 32 := by decide +kernel
private theorem rows4544 : InRange 4544 32 := by decide +kernel
private theorem rows4576 : InRange 4576 32 := by decide +kernel
private theorem rows4608 : InRange 4608 32 := by decide +kernel
private theorem rows4640 : InRange 4640 32 := by decide +kernel
private theorem rows4672 : InRange 4672 32 := by decide +kernel
private theorem rows4704 : InRange 4704 32 := by decide +kernel
private theorem rows4736 : InRange 4736 32 := by decide +kernel
private theorem rows4768 : InRange 4768 32 := by decide +kernel
private theorem rows4800 : InRange 4800 32 := by decide +kernel
private theorem rows4832 : InRange 4832 32 := by decide +kernel
private theorem rows4864 : InRange 4864 32 := by decide +kernel
private theorem rows4896 : InRange 4896 32 := by decide +kernel
private theorem rows4928 : InRange 4928 32 := by decide +kernel
private theorem rows4960 : InRange 4960 32 := by decide +kernel
private theorem rows4992 : InRange 4992 32 := by decide +kernel
private theorem rows5024 : InRange 5024 32 := by decide +kernel
private theorem rows5056 : InRange 5056 32 := by decide +kernel
private theorem rows5088 : InRange 5088 32 := by decide +kernel

theorem block1 : InRange 2560 2560 :=
  (combine (combine (combine (combine (combine (combine rows2560
            rows2592)
          (combine rows2624
            (combine rows2656
              rows2688)))
        (combine (combine rows2720
            rows2752)
          (combine rows2784
            (combine rows2816
              rows2848))))
      (combine (combine (combine rows2880
            rows2912)
          (combine rows2944
            (combine rows2976
              rows3008)))
        (combine (combine rows3040
            rows3072)
          (combine rows3104
            (combine rows3136
              rows3168)))))
    (combine (combine (combine (combine rows3200
            rows3232)
          (combine rows3264
            (combine rows3296
              rows3328)))
        (combine (combine rows3360
            rows3392)
          (combine rows3424
            (combine rows3456
              rows3488))))
      (combine (combine (combine rows3520
            rows3552)
          (combine rows3584
            (combine rows3616
              rows3648)))
        (combine (combine rows3680
            rows3712)
          (combine rows3744
            (combine rows3776
              rows3808))))))
  (combine (combine (combine (combine (combine rows3840
            rows3872)
          (combine rows3904
            (combine rows3936
              rows3968)))
        (combine (combine rows4000
            rows4032)
          (combine rows4064
            (combine rows4096
              rows4128))))
      (combine (combine (combine rows4160
            rows4192)
          (combine rows4224
            (combine rows4256
              rows4288)))
        (combine (combine rows4320
            rows4352)
          (combine rows4384
            (combine rows4416
              rows4448)))))
    (combine (combine (combine (combine rows4480
            rows4512)
          (combine rows4544
            (combine rows4576
              rows4608)))
        (combine (combine rows4640
            rows4672)
          (combine rows4704
            (combine rows4736
              rows4768))))
      (combine (combine (combine rows4800
            rows4832)
          (combine rows4864
            (combine rows4896
              rows4928)))
        (combine (combine rows4960
            rows4992)
          (combine rows5024
            (combine rows5056
              rows5088)))))))

end Emergence.F7.Collar

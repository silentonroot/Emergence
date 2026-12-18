module
public import Emergence.F7Collar.Range

@[expose] public section
namespace Emergence.F7.Collar

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem rows17920 : InRange 17920 32 := by decide +kernel
private theorem rows17952 : InRange 17952 32 := by decide +kernel
private theorem rows17984 : InRange 17984 32 := by decide +kernel
private theorem rows18016 : InRange 18016 32 := by decide +kernel
private theorem rows18048 : InRange 18048 32 := by decide +kernel
private theorem rows18080 : InRange 18080 32 := by decide +kernel
private theorem rows18112 : InRange 18112 32 := by decide +kernel
private theorem rows18144 : InRange 18144 32 := by decide +kernel
private theorem rows18176 : InRange 18176 32 := by decide +kernel
private theorem rows18208 : InRange 18208 32 := by decide +kernel
private theorem rows18240 : InRange 18240 32 := by decide +kernel
private theorem rows18272 : InRange 18272 32 := by decide +kernel
private theorem rows18304 : InRange 18304 32 := by decide +kernel
private theorem rows18336 : InRange 18336 32 := by decide +kernel
private theorem rows18368 : InRange 18368 32 := by decide +kernel
private theorem rows18400 : InRange 18400 32 := by decide +kernel
private theorem rows18432 : InRange 18432 32 := by decide +kernel
private theorem rows18464 : InRange 18464 32 := by decide +kernel
private theorem rows18496 : InRange 18496 32 := by decide +kernel
private theorem rows18528 : InRange 18528 32 := by decide +kernel
private theorem rows18560 : InRange 18560 32 := by decide +kernel
private theorem rows18592 : InRange 18592 32 := by decide +kernel
private theorem rows18624 : InRange 18624 32 := by decide +kernel
private theorem rows18656 : InRange 18656 32 := by decide +kernel
private theorem rows18688 : InRange 18688 32 := by decide +kernel
private theorem rows18720 : InRange 18720 32 := by decide +kernel
private theorem rows18752 : InRange 18752 32 := by decide +kernel
private theorem rows18784 : InRange 18784 32 := by decide +kernel
private theorem rows18816 : InRange 18816 32 := by decide +kernel
private theorem rows18848 : InRange 18848 32 := by decide +kernel
private theorem rows18880 : InRange 18880 32 := by decide +kernel
private theorem rows18912 : InRange 18912 32 := by decide +kernel
private theorem rows18944 : InRange 18944 32 := by decide +kernel
private theorem rows18976 : InRange 18976 32 := by decide +kernel
private theorem rows19008 : InRange 19008 32 := by decide +kernel
private theorem rows19040 : InRange 19040 32 := by decide +kernel
private theorem rows19072 : InRange 19072 32 := by decide +kernel
private theorem rows19104 : InRange 19104 32 := by decide +kernel
private theorem rows19136 : InRange 19136 32 := by decide +kernel
private theorem rows19168 : InRange 19168 32 := by decide +kernel
private theorem rows19200 : InRange 19200 32 := by decide +kernel
private theorem rows19232 : InRange 19232 32 := by decide +kernel
private theorem rows19264 : InRange 19264 32 := by decide +kernel
private theorem rows19296 : InRange 19296 32 := by decide +kernel
private theorem rows19328 : InRange 19328 32 := by decide +kernel
private theorem rows19360 : InRange 19360 32 := by decide +kernel
private theorem rows19392 : InRange 19392 25 := by decide +kernel

theorem block7 : InRange 17920 1497 :=
  (combine (combine (combine (combine (combine rows17920
          rows17952)
        (combine rows17984
          (combine rows18016
            rows18048)))
      (combine (combine rows18080
          (combine rows18112
            rows18144))
        (combine rows18176
          (combine rows18208
            rows18240))))
    (combine (combine (combine rows18272
          (combine rows18304
            rows18336))
        (combine rows18368
          (combine rows18400
            rows18432)))
      (combine (combine rows18464
          (combine rows18496
            rows18528))
        (combine rows18560
          (combine rows18592
            rows18624)))))
  (combine (combine (combine (combine rows18656
          (combine rows18688
            rows18720))
        (combine rows18752
          (combine rows18784
            rows18816)))
      (combine (combine rows18848
          (combine rows18880
            rows18912))
        (combine rows18944
          (combine rows18976
            rows19008))))
    (combine (combine (combine rows19040
          (combine rows19072
            rows19104))
        (combine rows19136
          (combine rows19168
            rows19200)))
      (combine (combine rows19232
          (combine rows19264
            rows19296))
        (combine rows19328
          (combine rows19360
            rows19392))))))

end Emergence.F7.Collar

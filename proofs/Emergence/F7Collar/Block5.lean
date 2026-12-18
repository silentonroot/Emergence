module
public import Emergence.F7Collar.Range

@[expose] public section
namespace Emergence.F7.Collar

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem rows12800 : InRange 12800 32 := by decide +kernel
private theorem rows12832 : InRange 12832 32 := by decide +kernel
private theorem rows12864 : InRange 12864 32 := by decide +kernel
private theorem rows12896 : InRange 12896 32 := by decide +kernel
private theorem rows12928 : InRange 12928 32 := by decide +kernel
private theorem rows12960 : InRange 12960 32 := by decide +kernel
private theorem rows12992 : InRange 12992 32 := by decide +kernel
private theorem rows13024 : InRange 13024 32 := by decide +kernel
private theorem rows13056 : InRange 13056 32 := by decide +kernel
private theorem rows13088 : InRange 13088 32 := by decide +kernel
private theorem rows13120 : InRange 13120 32 := by decide +kernel
private theorem rows13152 : InRange 13152 32 := by decide +kernel
private theorem rows13184 : InRange 13184 32 := by decide +kernel
private theorem rows13216 : InRange 13216 32 := by decide +kernel
private theorem rows13248 : InRange 13248 32 := by decide +kernel
private theorem rows13280 : InRange 13280 32 := by decide +kernel
private theorem rows13312 : InRange 13312 32 := by decide +kernel
private theorem rows13344 : InRange 13344 32 := by decide +kernel
private theorem rows13376 : InRange 13376 32 := by decide +kernel
private theorem rows13408 : InRange 13408 32 := by decide +kernel
private theorem rows13440 : InRange 13440 32 := by decide +kernel
private theorem rows13472 : InRange 13472 32 := by decide +kernel
private theorem rows13504 : InRange 13504 32 := by decide +kernel
private theorem rows13536 : InRange 13536 32 := by decide +kernel
private theorem rows13568 : InRange 13568 32 := by decide +kernel
private theorem rows13600 : InRange 13600 32 := by decide +kernel
private theorem rows13632 : InRange 13632 32 := by decide +kernel
private theorem rows13664 : InRange 13664 32 := by decide +kernel
private theorem rows13696 : InRange 13696 32 := by decide +kernel
private theorem rows13728 : InRange 13728 32 := by decide +kernel
private theorem rows13760 : InRange 13760 32 := by decide +kernel
private theorem rows13792 : InRange 13792 32 := by decide +kernel
private theorem rows13824 : InRange 13824 32 := by decide +kernel
private theorem rows13856 : InRange 13856 32 := by decide +kernel
private theorem rows13888 : InRange 13888 32 := by decide +kernel
private theorem rows13920 : InRange 13920 32 := by decide +kernel
private theorem rows13952 : InRange 13952 32 := by decide +kernel
private theorem rows13984 : InRange 13984 32 := by decide +kernel
private theorem rows14016 : InRange 14016 32 := by decide +kernel
private theorem rows14048 : InRange 14048 32 := by decide +kernel
private theorem rows14080 : InRange 14080 32 := by decide +kernel
private theorem rows14112 : InRange 14112 32 := by decide +kernel
private theorem rows14144 : InRange 14144 32 := by decide +kernel
private theorem rows14176 : InRange 14176 32 := by decide +kernel
private theorem rows14208 : InRange 14208 32 := by decide +kernel
private theorem rows14240 : InRange 14240 32 := by decide +kernel
private theorem rows14272 : InRange 14272 32 := by decide +kernel
private theorem rows14304 : InRange 14304 32 := by decide +kernel
private theorem rows14336 : InRange 14336 32 := by decide +kernel
private theorem rows14368 : InRange 14368 32 := by decide +kernel
private theorem rows14400 : InRange 14400 32 := by decide +kernel
private theorem rows14432 : InRange 14432 32 := by decide +kernel
private theorem rows14464 : InRange 14464 32 := by decide +kernel
private theorem rows14496 : InRange 14496 32 := by decide +kernel
private theorem rows14528 : InRange 14528 32 := by decide +kernel
private theorem rows14560 : InRange 14560 32 := by decide +kernel
private theorem rows14592 : InRange 14592 32 := by decide +kernel
private theorem rows14624 : InRange 14624 32 := by decide +kernel
private theorem rows14656 : InRange 14656 32 := by decide +kernel
private theorem rows14688 : InRange 14688 32 := by decide +kernel
private theorem rows14720 : InRange 14720 32 := by decide +kernel
private theorem rows14752 : InRange 14752 32 := by decide +kernel
private theorem rows14784 : InRange 14784 32 := by decide +kernel
private theorem rows14816 : InRange 14816 32 := by decide +kernel
private theorem rows14848 : InRange 14848 32 := by decide +kernel
private theorem rows14880 : InRange 14880 32 := by decide +kernel
private theorem rows14912 : InRange 14912 32 := by decide +kernel
private theorem rows14944 : InRange 14944 32 := by decide +kernel
private theorem rows14976 : InRange 14976 32 := by decide +kernel
private theorem rows15008 : InRange 15008 32 := by decide +kernel
private theorem rows15040 : InRange 15040 32 := by decide +kernel
private theorem rows15072 : InRange 15072 32 := by decide +kernel
private theorem rows15104 : InRange 15104 32 := by decide +kernel
private theorem rows15136 : InRange 15136 32 := by decide +kernel
private theorem rows15168 : InRange 15168 32 := by decide +kernel
private theorem rows15200 : InRange 15200 32 := by decide +kernel
private theorem rows15232 : InRange 15232 32 := by decide +kernel
private theorem rows15264 : InRange 15264 32 := by decide +kernel
private theorem rows15296 : InRange 15296 32 := by decide +kernel
private theorem rows15328 : InRange 15328 32 := by decide +kernel

theorem block5 : InRange 12800 2560 :=
  (combine (combine (combine (combine (combine (combine rows12800
            rows12832)
          (combine rows12864
            (combine rows12896
              rows12928)))
        (combine (combine rows12960
            rows12992)
          (combine rows13024
            (combine rows13056
              rows13088))))
      (combine (combine (combine rows13120
            rows13152)
          (combine rows13184
            (combine rows13216
              rows13248)))
        (combine (combine rows13280
            rows13312)
          (combine rows13344
            (combine rows13376
              rows13408)))))
    (combine (combine (combine (combine rows13440
            rows13472)
          (combine rows13504
            (combine rows13536
              rows13568)))
        (combine (combine rows13600
            rows13632)
          (combine rows13664
            (combine rows13696
              rows13728))))
      (combine (combine (combine rows13760
            rows13792)
          (combine rows13824
            (combine rows13856
              rows13888)))
        (combine (combine rows13920
            rows13952)
          (combine rows13984
            (combine rows14016
              rows14048))))))
  (combine (combine (combine (combine (combine rows14080
            rows14112)
          (combine rows14144
            (combine rows14176
              rows14208)))
        (combine (combine rows14240
            rows14272)
          (combine rows14304
            (combine rows14336
              rows14368))))
      (combine (combine (combine rows14400
            rows14432)
          (combine rows14464
            (combine rows14496
              rows14528)))
        (combine (combine rows14560
            rows14592)
          (combine rows14624
            (combine rows14656
              rows14688)))))
    (combine (combine (combine (combine rows14720
            rows14752)
          (combine rows14784
            (combine rows14816
              rows14848)))
        (combine (combine rows14880
            rows14912)
          (combine rows14944
            (combine rows14976
              rows15008))))
      (combine (combine (combine rows15040
            rows15072)
          (combine rows15104
            (combine rows15136
              rows15168)))
        (combine (combine rows15200
            rows15232)
          (combine rows15264
            (combine rows15296
              rows15328)))))))

end Emergence.F7.Collar

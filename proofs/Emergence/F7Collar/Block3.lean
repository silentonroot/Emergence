module
public import Emergence.F7Collar.Range

@[expose] public section
namespace Emergence.F7.Collar

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem rows7680 : InRange 7680 32 := by decide +kernel
private theorem rows7712 : InRange 7712 32 := by decide +kernel
private theorem rows7744 : InRange 7744 32 := by decide +kernel
private theorem rows7776 : InRange 7776 32 := by decide +kernel
private theorem rows7808 : InRange 7808 32 := by decide +kernel
private theorem rows7840 : InRange 7840 32 := by decide +kernel
private theorem rows7872 : InRange 7872 32 := by decide +kernel
private theorem rows7904 : InRange 7904 32 := by decide +kernel
private theorem rows7936 : InRange 7936 32 := by decide +kernel
private theorem rows7968 : InRange 7968 32 := by decide +kernel
private theorem rows8000 : InRange 8000 32 := by decide +kernel
private theorem rows8032 : InRange 8032 32 := by decide +kernel
private theorem rows8064 : InRange 8064 32 := by decide +kernel
private theorem rows8096 : InRange 8096 32 := by decide +kernel
private theorem rows8128 : InRange 8128 32 := by decide +kernel
private theorem rows8160 : InRange 8160 32 := by decide +kernel
private theorem rows8192 : InRange 8192 32 := by decide +kernel
private theorem rows8224 : InRange 8224 32 := by decide +kernel
private theorem rows8256 : InRange 8256 32 := by decide +kernel
private theorem rows8288 : InRange 8288 32 := by decide +kernel
private theorem rows8320 : InRange 8320 32 := by decide +kernel
private theorem rows8352 : InRange 8352 32 := by decide +kernel
private theorem rows8384 : InRange 8384 32 := by decide +kernel
private theorem rows8416 : InRange 8416 32 := by decide +kernel
private theorem rows8448 : InRange 8448 32 := by decide +kernel
private theorem rows8480 : InRange 8480 32 := by decide +kernel
private theorem rows8512 : InRange 8512 32 := by decide +kernel
private theorem rows8544 : InRange 8544 32 := by decide +kernel
private theorem rows8576 : InRange 8576 32 := by decide +kernel
private theorem rows8608 : InRange 8608 32 := by decide +kernel
private theorem rows8640 : InRange 8640 32 := by decide +kernel
private theorem rows8672 : InRange 8672 32 := by decide +kernel
private theorem rows8704 : InRange 8704 32 := by decide +kernel
private theorem rows8736 : InRange 8736 32 := by decide +kernel
private theorem rows8768 : InRange 8768 32 := by decide +kernel
private theorem rows8800 : InRange 8800 32 := by decide +kernel
private theorem rows8832 : InRange 8832 32 := by decide +kernel
private theorem rows8864 : InRange 8864 32 := by decide +kernel
private theorem rows8896 : InRange 8896 32 := by decide +kernel
private theorem rows8928 : InRange 8928 32 := by decide +kernel
private theorem rows8960 : InRange 8960 32 := by decide +kernel
private theorem rows8992 : InRange 8992 32 := by decide +kernel
private theorem rows9024 : InRange 9024 32 := by decide +kernel
private theorem rows9056 : InRange 9056 32 := by decide +kernel
private theorem rows9088 : InRange 9088 32 := by decide +kernel
private theorem rows9120 : InRange 9120 32 := by decide +kernel
private theorem rows9152 : InRange 9152 32 := by decide +kernel
private theorem rows9184 : InRange 9184 32 := by decide +kernel
private theorem rows9216 : InRange 9216 32 := by decide +kernel
private theorem rows9248 : InRange 9248 32 := by decide +kernel
private theorem rows9280 : InRange 9280 32 := by decide +kernel
private theorem rows9312 : InRange 9312 32 := by decide +kernel
private theorem rows9344 : InRange 9344 32 := by decide +kernel
private theorem rows9376 : InRange 9376 32 := by decide +kernel
private theorem rows9408 : InRange 9408 32 := by decide +kernel
private theorem rows9440 : InRange 9440 32 := by decide +kernel
private theorem rows9472 : InRange 9472 32 := by decide +kernel
private theorem rows9504 : InRange 9504 32 := by decide +kernel
private theorem rows9536 : InRange 9536 32 := by decide +kernel
private theorem rows9568 : InRange 9568 32 := by decide +kernel
private theorem rows9600 : InRange 9600 32 := by decide +kernel
private theorem rows9632 : InRange 9632 32 := by decide +kernel
private theorem rows9664 : InRange 9664 32 := by decide +kernel
private theorem rows9696 : InRange 9696 32 := by decide +kernel
private theorem rows9728 : InRange 9728 32 := by decide +kernel
private theorem rows9760 : InRange 9760 32 := by decide +kernel
private theorem rows9792 : InRange 9792 32 := by decide +kernel
private theorem rows9824 : InRange 9824 32 := by decide +kernel
private theorem rows9856 : InRange 9856 32 := by decide +kernel
private theorem rows9888 : InRange 9888 32 := by decide +kernel
private theorem rows9920 : InRange 9920 32 := by decide +kernel
private theorem rows9952 : InRange 9952 32 := by decide +kernel
private theorem rows9984 : InRange 9984 32 := by decide +kernel
private theorem rows10016 : InRange 10016 32 := by decide +kernel
private theorem rows10048 : InRange 10048 32 := by decide +kernel
private theorem rows10080 : InRange 10080 32 := by decide +kernel
private theorem rows10112 : InRange 10112 32 := by decide +kernel
private theorem rows10144 : InRange 10144 32 := by decide +kernel
private theorem rows10176 : InRange 10176 32 := by decide +kernel
private theorem rows10208 : InRange 10208 32 := by decide +kernel

theorem block3 : InRange 7680 2560 :=
  (combine (combine (combine (combine (combine (combine rows7680
            rows7712)
          (combine rows7744
            (combine rows7776
              rows7808)))
        (combine (combine rows7840
            rows7872)
          (combine rows7904
            (combine rows7936
              rows7968))))
      (combine (combine (combine rows8000
            rows8032)
          (combine rows8064
            (combine rows8096
              rows8128)))
        (combine (combine rows8160
            rows8192)
          (combine rows8224
            (combine rows8256
              rows8288)))))
    (combine (combine (combine (combine rows8320
            rows8352)
          (combine rows8384
            (combine rows8416
              rows8448)))
        (combine (combine rows8480
            rows8512)
          (combine rows8544
            (combine rows8576
              rows8608))))
      (combine (combine (combine rows8640
            rows8672)
          (combine rows8704
            (combine rows8736
              rows8768)))
        (combine (combine rows8800
            rows8832)
          (combine rows8864
            (combine rows8896
              rows8928))))))
  (combine (combine (combine (combine (combine rows8960
            rows8992)
          (combine rows9024
            (combine rows9056
              rows9088)))
        (combine (combine rows9120
            rows9152)
          (combine rows9184
            (combine rows9216
              rows9248))))
      (combine (combine (combine rows9280
            rows9312)
          (combine rows9344
            (combine rows9376
              rows9408)))
        (combine (combine rows9440
            rows9472)
          (combine rows9504
            (combine rows9536
              rows9568)))))
    (combine (combine (combine (combine rows9600
            rows9632)
          (combine rows9664
            (combine rows9696
              rows9728)))
        (combine (combine rows9760
            rows9792)
          (combine rows9824
            (combine rows9856
              rows9888))))
      (combine (combine (combine rows9920
            rows9952)
          (combine rows9984
            (combine rows10016
              rows10048)))
        (combine (combine rows10080
            rows10112)
          (combine rows10144
            (combine rows10176
              rows10208)))))))

end Emergence.F7.Collar

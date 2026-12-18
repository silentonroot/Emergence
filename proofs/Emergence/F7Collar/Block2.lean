module
public import Emergence.F7Collar.Range

@[expose] public section
namespace Emergence.F7.Collar

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem rows5120 : InRange 5120 32 := by decide +kernel
private theorem rows5152 : InRange 5152 32 := by decide +kernel
private theorem rows5184 : InRange 5184 32 := by decide +kernel
private theorem rows5216 : InRange 5216 32 := by decide +kernel
private theorem rows5248 : InRange 5248 32 := by decide +kernel
private theorem rows5280 : InRange 5280 32 := by decide +kernel
private theorem rows5312 : InRange 5312 32 := by decide +kernel
private theorem rows5344 : InRange 5344 32 := by decide +kernel
private theorem rows5376 : InRange 5376 32 := by decide +kernel
private theorem rows5408 : InRange 5408 32 := by decide +kernel
private theorem rows5440 : InRange 5440 32 := by decide +kernel
private theorem rows5472 : InRange 5472 32 := by decide +kernel
private theorem rows5504 : InRange 5504 32 := by decide +kernel
private theorem rows5536 : InRange 5536 32 := by decide +kernel
private theorem rows5568 : InRange 5568 32 := by decide +kernel
private theorem rows5600 : InRange 5600 32 := by decide +kernel
private theorem rows5632 : InRange 5632 32 := by decide +kernel
private theorem rows5664 : InRange 5664 32 := by decide +kernel
private theorem rows5696 : InRange 5696 32 := by decide +kernel
private theorem rows5728 : InRange 5728 32 := by decide +kernel
private theorem rows5760 : InRange 5760 32 := by decide +kernel
private theorem rows5792 : InRange 5792 32 := by decide +kernel
private theorem rows5824 : InRange 5824 32 := by decide +kernel
private theorem rows5856 : InRange 5856 32 := by decide +kernel
private theorem rows5888 : InRange 5888 32 := by decide +kernel
private theorem rows5920 : InRange 5920 32 := by decide +kernel
private theorem rows5952 : InRange 5952 32 := by decide +kernel
private theorem rows5984 : InRange 5984 32 := by decide +kernel
private theorem rows6016 : InRange 6016 32 := by decide +kernel
private theorem rows6048 : InRange 6048 32 := by decide +kernel
private theorem rows6080 : InRange 6080 32 := by decide +kernel
private theorem rows6112 : InRange 6112 32 := by decide +kernel
private theorem rows6144 : InRange 6144 32 := by decide +kernel
private theorem rows6176 : InRange 6176 32 := by decide +kernel
private theorem rows6208 : InRange 6208 32 := by decide +kernel
private theorem rows6240 : InRange 6240 32 := by decide +kernel
private theorem rows6272 : InRange 6272 32 := by decide +kernel
private theorem rows6304 : InRange 6304 32 := by decide +kernel
private theorem rows6336 : InRange 6336 32 := by decide +kernel
private theorem rows6368 : InRange 6368 32 := by decide +kernel
private theorem rows6400 : InRange 6400 32 := by decide +kernel
private theorem rows6432 : InRange 6432 32 := by decide +kernel
private theorem rows6464 : InRange 6464 32 := by decide +kernel
private theorem rows6496 : InRange 6496 32 := by decide +kernel
private theorem rows6528 : InRange 6528 32 := by decide +kernel
private theorem rows6560 : InRange 6560 32 := by decide +kernel
private theorem rows6592 : InRange 6592 32 := by decide +kernel
private theorem rows6624 : InRange 6624 32 := by decide +kernel
private theorem rows6656 : InRange 6656 32 := by decide +kernel
private theorem rows6688 : InRange 6688 32 := by decide +kernel
private theorem rows6720 : InRange 6720 32 := by decide +kernel
private theorem rows6752 : InRange 6752 32 := by decide +kernel
private theorem rows6784 : InRange 6784 32 := by decide +kernel
private theorem rows6816 : InRange 6816 32 := by decide +kernel
private theorem rows6848 : InRange 6848 32 := by decide +kernel
private theorem rows6880 : InRange 6880 32 := by decide +kernel
private theorem rows6912 : InRange 6912 32 := by decide +kernel
private theorem rows6944 : InRange 6944 32 := by decide +kernel
private theorem rows6976 : InRange 6976 32 := by decide +kernel
private theorem rows7008 : InRange 7008 32 := by decide +kernel
private theorem rows7040 : InRange 7040 32 := by decide +kernel
private theorem rows7072 : InRange 7072 32 := by decide +kernel
private theorem rows7104 : InRange 7104 32 := by decide +kernel
private theorem rows7136 : InRange 7136 32 := by decide +kernel
private theorem rows7168 : InRange 7168 32 := by decide +kernel
private theorem rows7200 : InRange 7200 32 := by decide +kernel
private theorem rows7232 : InRange 7232 32 := by decide +kernel
private theorem rows7264 : InRange 7264 32 := by decide +kernel
private theorem rows7296 : InRange 7296 32 := by decide +kernel
private theorem rows7328 : InRange 7328 32 := by decide +kernel
private theorem rows7360 : InRange 7360 32 := by decide +kernel
private theorem rows7392 : InRange 7392 32 := by decide +kernel
private theorem rows7424 : InRange 7424 32 := by decide +kernel
private theorem rows7456 : InRange 7456 32 := by decide +kernel
private theorem rows7488 : InRange 7488 32 := by decide +kernel
private theorem rows7520 : InRange 7520 32 := by decide +kernel
private theorem rows7552 : InRange 7552 32 := by decide +kernel
private theorem rows7584 : InRange 7584 32 := by decide +kernel
private theorem rows7616 : InRange 7616 32 := by decide +kernel
private theorem rows7648 : InRange 7648 32 := by decide +kernel

theorem block2 : InRange 5120 2560 :=
  (combine (combine (combine (combine (combine (combine rows5120
            rows5152)
          (combine rows5184
            (combine rows5216
              rows5248)))
        (combine (combine rows5280
            rows5312)
          (combine rows5344
            (combine rows5376
              rows5408))))
      (combine (combine (combine rows5440
            rows5472)
          (combine rows5504
            (combine rows5536
              rows5568)))
        (combine (combine rows5600
            rows5632)
          (combine rows5664
            (combine rows5696
              rows5728)))))
    (combine (combine (combine (combine rows5760
            rows5792)
          (combine rows5824
            (combine rows5856
              rows5888)))
        (combine (combine rows5920
            rows5952)
          (combine rows5984
            (combine rows6016
              rows6048))))
      (combine (combine (combine rows6080
            rows6112)
          (combine rows6144
            (combine rows6176
              rows6208)))
        (combine (combine rows6240
            rows6272)
          (combine rows6304
            (combine rows6336
              rows6368))))))
  (combine (combine (combine (combine (combine rows6400
            rows6432)
          (combine rows6464
            (combine rows6496
              rows6528)))
        (combine (combine rows6560
            rows6592)
          (combine rows6624
            (combine rows6656
              rows6688))))
      (combine (combine (combine rows6720
            rows6752)
          (combine rows6784
            (combine rows6816
              rows6848)))
        (combine (combine rows6880
            rows6912)
          (combine rows6944
            (combine rows6976
              rows7008)))))
    (combine (combine (combine (combine rows7040
            rows7072)
          (combine rows7104
            (combine rows7136
              rows7168)))
        (combine (combine rows7200
            rows7232)
          (combine rows7264
            (combine rows7296
              rows7328))))
      (combine (combine (combine rows7360
            rows7392)
          (combine rows7424
            (combine rows7456
              rows7488)))
        (combine (combine rows7520
            rows7552)
          (combine rows7584
            (combine rows7616
              rows7648)))))))

end Emergence.F7.Collar

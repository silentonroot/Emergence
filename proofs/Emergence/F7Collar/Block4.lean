module
public import Emergence.F7Collar.Range

@[expose] public section
namespace Emergence.F7.Collar

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem rows10240 : InRange 10240 32 := by decide +kernel
private theorem rows10272 : InRange 10272 32 := by decide +kernel
private theorem rows10304 : InRange 10304 32 := by decide +kernel
private theorem rows10336 : InRange 10336 32 := by decide +kernel
private theorem rows10368 : InRange 10368 32 := by decide +kernel
private theorem rows10400 : InRange 10400 32 := by decide +kernel
private theorem rows10432 : InRange 10432 32 := by decide +kernel
private theorem rows10464 : InRange 10464 32 := by decide +kernel
private theorem rows10496 : InRange 10496 32 := by decide +kernel
private theorem rows10528 : InRange 10528 32 := by decide +kernel
private theorem rows10560 : InRange 10560 32 := by decide +kernel
private theorem rows10592 : InRange 10592 32 := by decide +kernel
private theorem rows10624 : InRange 10624 32 := by decide +kernel
private theorem rows10656 : InRange 10656 32 := by decide +kernel
private theorem rows10688 : InRange 10688 32 := by decide +kernel
private theorem rows10720 : InRange 10720 32 := by decide +kernel
private theorem rows10752 : InRange 10752 32 := by decide +kernel
private theorem rows10784 : InRange 10784 32 := by decide +kernel
private theorem rows10816 : InRange 10816 32 := by decide +kernel
private theorem rows10848 : InRange 10848 32 := by decide +kernel
private theorem rows10880 : InRange 10880 32 := by decide +kernel
private theorem rows10912 : InRange 10912 32 := by decide +kernel
private theorem rows10944 : InRange 10944 32 := by decide +kernel
private theorem rows10976 : InRange 10976 32 := by decide +kernel
private theorem rows11008 : InRange 11008 32 := by decide +kernel
private theorem rows11040 : InRange 11040 32 := by decide +kernel
private theorem rows11072 : InRange 11072 32 := by decide +kernel
private theorem rows11104 : InRange 11104 32 := by decide +kernel
private theorem rows11136 : InRange 11136 32 := by decide +kernel
private theorem rows11168 : InRange 11168 32 := by decide +kernel
private theorem rows11200 : InRange 11200 32 := by decide +kernel
private theorem rows11232 : InRange 11232 32 := by decide +kernel
private theorem rows11264 : InRange 11264 32 := by decide +kernel
private theorem rows11296 : InRange 11296 32 := by decide +kernel
private theorem rows11328 : InRange 11328 32 := by decide +kernel
private theorem rows11360 : InRange 11360 32 := by decide +kernel
private theorem rows11392 : InRange 11392 32 := by decide +kernel
private theorem rows11424 : InRange 11424 32 := by decide +kernel
private theorem rows11456 : InRange 11456 32 := by decide +kernel
private theorem rows11488 : InRange 11488 32 := by decide +kernel
private theorem rows11520 : InRange 11520 32 := by decide +kernel
private theorem rows11552 : InRange 11552 32 := by decide +kernel
private theorem rows11584 : InRange 11584 32 := by decide +kernel
private theorem rows11616 : InRange 11616 32 := by decide +kernel
private theorem rows11648 : InRange 11648 32 := by decide +kernel
private theorem rows11680 : InRange 11680 32 := by decide +kernel
private theorem rows11712 : InRange 11712 32 := by decide +kernel
private theorem rows11744 : InRange 11744 32 := by decide +kernel
private theorem rows11776 : InRange 11776 32 := by decide +kernel
private theorem rows11808 : InRange 11808 32 := by decide +kernel
private theorem rows11840 : InRange 11840 32 := by decide +kernel
private theorem rows11872 : InRange 11872 32 := by decide +kernel
private theorem rows11904 : InRange 11904 32 := by decide +kernel
private theorem rows11936 : InRange 11936 32 := by decide +kernel
private theorem rows11968 : InRange 11968 32 := by decide +kernel
private theorem rows12000 : InRange 12000 32 := by decide +kernel
private theorem rows12032 : InRange 12032 32 := by decide +kernel
private theorem rows12064 : InRange 12064 32 := by decide +kernel
private theorem rows12096 : InRange 12096 32 := by decide +kernel
private theorem rows12128 : InRange 12128 32 := by decide +kernel
private theorem rows12160 : InRange 12160 32 := by decide +kernel
private theorem rows12192 : InRange 12192 32 := by decide +kernel
private theorem rows12224 : InRange 12224 32 := by decide +kernel
private theorem rows12256 : InRange 12256 32 := by decide +kernel
private theorem rows12288 : InRange 12288 32 := by decide +kernel
private theorem rows12320 : InRange 12320 32 := by decide +kernel
private theorem rows12352 : InRange 12352 32 := by decide +kernel
private theorem rows12384 : InRange 12384 32 := by decide +kernel
private theorem rows12416 : InRange 12416 32 := by decide +kernel
private theorem rows12448 : InRange 12448 32 := by decide +kernel
private theorem rows12480 : InRange 12480 32 := by decide +kernel
private theorem rows12512 : InRange 12512 32 := by decide +kernel
private theorem rows12544 : InRange 12544 32 := by decide +kernel
private theorem rows12576 : InRange 12576 32 := by decide +kernel
private theorem rows12608 : InRange 12608 32 := by decide +kernel
private theorem rows12640 : InRange 12640 32 := by decide +kernel
private theorem rows12672 : InRange 12672 32 := by decide +kernel
private theorem rows12704 : InRange 12704 32 := by decide +kernel
private theorem rows12736 : InRange 12736 32 := by decide +kernel
private theorem rows12768 : InRange 12768 32 := by decide +kernel

theorem block4 : InRange 10240 2560 :=
  (combine (combine (combine (combine (combine (combine rows10240
            rows10272)
          (combine rows10304
            (combine rows10336
              rows10368)))
        (combine (combine rows10400
            rows10432)
          (combine rows10464
            (combine rows10496
              rows10528))))
      (combine (combine (combine rows10560
            rows10592)
          (combine rows10624
            (combine rows10656
              rows10688)))
        (combine (combine rows10720
            rows10752)
          (combine rows10784
            (combine rows10816
              rows10848)))))
    (combine (combine (combine (combine rows10880
            rows10912)
          (combine rows10944
            (combine rows10976
              rows11008)))
        (combine (combine rows11040
            rows11072)
          (combine rows11104
            (combine rows11136
              rows11168))))
      (combine (combine (combine rows11200
            rows11232)
          (combine rows11264
            (combine rows11296
              rows11328)))
        (combine (combine rows11360
            rows11392)
          (combine rows11424
            (combine rows11456
              rows11488))))))
  (combine (combine (combine (combine (combine rows11520
            rows11552)
          (combine rows11584
            (combine rows11616
              rows11648)))
        (combine (combine rows11680
            rows11712)
          (combine rows11744
            (combine rows11776
              rows11808))))
      (combine (combine (combine rows11840
            rows11872)
          (combine rows11904
            (combine rows11936
              rows11968)))
        (combine (combine rows12000
            rows12032)
          (combine rows12064
            (combine rows12096
              rows12128)))))
    (combine (combine (combine (combine rows12160
            rows12192)
          (combine rows12224
            (combine rows12256
              rows12288)))
        (combine (combine rows12320
            rows12352)
          (combine rows12384
            (combine rows12416
              rows12448))))
      (combine (combine (combine rows12480
            rows12512)
          (combine rows12544
            (combine rows12576
              rows12608)))
        (combine (combine rows12640
            rows12672)
          (combine rows12704
            (combine rows12736
              rows12768)))))))

end Emergence.F7.Collar

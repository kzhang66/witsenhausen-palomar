/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof009
public import WitsBenchmark.V14CP98Pure041_F

@[expose] public section

/- V14ChainPolarBundle168 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed168_0 : manifest 168 0x5f5d5b5a59585755534f 10 0 2100 0x480e4d985e7e094b3ece00000000000000000000000000000046707a7cab0245fe234200000000000000000000000000000044d2a72a305fc2f476370000000000000000000000000000004403be75c5c2ee1b6d9a0000000000000000000000000000004334d6f85ee20d4057610000000000000000000000000000004265f124f44d8fa8243500000000000000000000000000000041970d71f0738f01685c0000000000000000000000000000003ff94e58c985e3534fec0000000000000000000000000000003e5b9daa3faeaf3cda530000000000000000000000000000003b2078c870f2e3748b28 :=
  (join (join (join (join (certify payment254) (certify payment255)) (join (certify payment256) (certify payment257))) (join (join (certify payment258) (certify payment259)) (join (certify payment260) (certify payment261)))) (join (join (join (certify payment262) (certify payment263)) (join (certify payment264) (certify payment265))) (join (join (certify payment266) (certify payment267)) (certify payment268))))

theorem point168_80 : priced 168 80 804503 :=
  sampled (by decide) (by decide) sealed168_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_84 : priced 168 84 848747 :=
  sampled (by decide) (by decide) sealed168_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_86 : priced 168 86 870804 :=
  sampled (by decide) (by decide) sealed168_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_88 : priced 168 88 892804 :=
  sampled (by decide) (by decide) sealed168_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_89 : priced 168 89 903825 :=
  sampled (by decide) (by decide) sealed168_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_90 : priced 168 90 914826 :=
  sampled (by decide) (by decide) sealed168_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_91 : priced 168 91 925828 :=
  sampled (by decide) (by decide) sealed168_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_92 : priced 168 92 936830 :=
  sampled (by decide) (by decide) sealed168_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_94 : priced 168 94 958834 :=
  sampled (by decide) (by decide) sealed168_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_96 : priced 168 96 980641 :=
  sampled (by decide) (by decide) sealed168_0 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed168_1 : manifest 168 0xffbf7f6f67473f2f1f 9 0 2100 0xc73b47bb5bad9fabf90400000000000000000000000000000094f4516a0a69dff983fd00000000000000000000000000000061cdbbe73d77d417900f00000000000000000000000000000054e90a8b266772ecaa8d0000000000000000000000000000004e744f4b6aaca87e382900000000000000000000000000000034a05baa88765823b1830000000000000000000000000000002e302f36eac3bf11cda50000000000000000000000000000002161c3b79dc647f515a200000000000000000000000000000014c3af773fc0e87c3cbd :=
  (join (certify payment269) (certify payment270))

theorem point168_32 : priced 168 32 274318 :=
  sampled (by decide) (by decide) sealed168_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_48 : priced 168 48 450449 :=
  sampled (by decide) (by decide) sealed168_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_64 : priced 168 64 626126 :=
  sampled (by decide) (by decide) sealed168_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_72 : priced 168 72 715981 :=
  sampled (by decide) (by decide) sealed168_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_104 : priced 168 104 1067936 :=
  sampled (by decide) (by decide) sealed168_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_112 : priced 168 112 1153764 :=
  sampled (by decide) (by decide) sealed168_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_128 : priced 168 128 1328945 :=
  sampled (by decide) (by decide) sealed168_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_192 : priced 168 192 2023930 :=
  sampled (by decide) (by decide) sealed168_1 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point168_256 : priced 168 256 2661461 :=
  sampled (by decide) (by decide) sealed168_1 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath168 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee168x0 : Segment 168 0 32 :=
  secured (by decide) (by decide) (start_price 168) point168_32 (by decide)
    (Pocket.settled band168x0x0) (Pocket.settled band168x0x1)

theorem guarantee168x32 : Segment 168 32 48 :=
  secured (by decide) (by decide) point168_32 (point168_48.smaller (by decide)) (by decide)
    (Pocket.settled band168x32x0) (Pocket.settled band168x32x1)

theorem guarantee168x48 : Segment 168 48 64 :=
  secured (by decide) (by decide) point168_48 (point168_64.smaller (by decide)) (by decide)
    (Pocket.settled band168x48x0) (Pocket.settled band168x48x1)

theorem guarantee168x64 : Segment 168 64 72 :=
  secured (by decide) (by decide) point168_64 (point168_72.smaller (by decide)) (by decide)
    (Pocket.settled band168x64x0) (Pocket.settled band168x64x1)

theorem guarantee168x72 : Segment 168 72 80 :=
  secured (by decide) (by decide) point168_72 (point168_80.smaller (by decide)) (by decide)
    (Pocket.settled band168x72x0) (Pocket.settled band168x72x1)

theorem guarantee168x80 : Segment 168 80 84 :=
  secured (by decide) (by decide) point168_80 (point168_84.smaller (by decide)) (by decide)
    (Pocket.settled band168x80x0) (Pocket.settled band168x80x1)

theorem guarantee168x84 : Segment 168 84 86 :=
  secured (by decide) (by decide) point168_84 (point168_86.smaller (by decide)) (by decide)
    (Pocket.settled band168x84x0) (Pocket.settled band168x84x1)

theorem guarantee168x86 : Segment 168 86 88 :=
  secured (by decide) (by decide) point168_86 point168_88 (by decide)
    (Pocket.settled band168x86x0) (Pocket.settled band168x86x1)

theorem guarantee168x88 : Segment 168 88 89 :=
  secured (by decide) (by decide) point168_88 (point168_89.smaller (by decide)) (by decide)
    (Pocket.settled band168x88x0) (Pocket.settled band168x88x1)

theorem guarantee168x89 : Segment 168 89 90 :=
  secured (by decide) (by decide) point168_89 point168_90 (by decide)
    (Pocket.settled band168x89x0) (Pocket.settled band168x89x1)

theorem guarantee168x90 : Segment 168 90 91 :=
  secured (by decide) (by decide) point168_90 point168_91 (by decide)
    (Pocket.settled band168x90x0) (Pocket.settled band168x90x1)

theorem guarantee168x91 : Segment 168 91 92 :=
  secured (by decide) (by decide) point168_91 point168_92 (by decide)
    (Pocket.settled band168x91x0) (Pocket.settled band168x91x1)

theorem guarantee168x92 : Segment 168 92 94 :=
  secured (by decide) (by decide) point168_92 point168_94 (by decide)
    (Pocket.settled band168x92x0) (Pocket.settled band168x92x1)

theorem guarantee168x94 : Segment 168 94 96 :=
  secured (by decide) (by decide) (point168_94.smaller (by decide)) point168_96 (by decide)
    (Pocket.settled band168x94x0) (Pocket.settled band168x94x1)

theorem guarantee168x96 : Segment 168 96 104 :=
  secured (by decide) (by decide) (point168_96.smaller (by decide)) point168_104 (by decide)
    (Pocket.settled band168x96x0) (Pocket.settled band168x96x1)

theorem guarantee168x104 : Segment 168 104 112 :=
  secured (by decide) (by decide) (point168_104.smaller (by decide)) point168_112 (by decide)
    (Pocket.settled band168x104x0) (Pocket.settled band168x104x1)

theorem guarantee168x112 : Segment 168 112 128 :=
  secured (by decide) (by decide) (point168_112.smaller (by decide)) (point168_128.smaller (by decide)) (by decide)
    (Pocket.settled band168x112x0) (Pocket.settled band168x112x1)

theorem guarantee168x128 : Segment 168 128 192 :=
  secured (by decide) (by decide) point168_128 point168_192 (by decide)
    (Pocket.settled band168x128x0) (Pocket.settled band168x128x1)

theorem guarantee168x192 : Segment 168 192 256 :=
  secured (by decide) (by decide) (point168_192.smaller (by decide)) point168_256 (by decide)
    (Pocket.settled band168x192x0) (Pocket.settled band168x192x1)

theorem sweep168 : Segment 168 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee168x0 guarantee168x32) (Segment.join guarantee168x48 guarantee168x64)) (Segment.join (Segment.join guarantee168x72 guarantee168x80) (Segment.join guarantee168x84 guarantee168x86))) (Segment.join (Segment.join (Segment.join guarantee168x88 guarantee168x89) (Segment.join guarantee168x90 guarantee168x91)) (Segment.join (Segment.join guarantee168x92 guarantee168x94) (Segment.join guarantee168x96 guarantee168x104)))) (Segment.join (Segment.join guarantee168x112 guarantee168x128) guarantee168x192))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle169 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed169_0 : manifest 169 0x7f5f57534f4b473f2f 9 0 2100 0x5a87c9d26d54304acdc400000000000000000000000000000042a9ba677ea94f5bf7660000000000000000000000000000003cb09005c55c5eafc8c500000000000000000000000000000039b4340664de79e9815600000000000000000000000000000036b826a708b37717302e00000000000000000000000000000033bc8b48ed7ab0c84b2200000000000000000000000000000030c18a254851096c20a70000000000000000000000000000002ace154d051cb546056e0000000000000000000000000000001ef87b35b2c9ec0e8ea6 :=
  (join (join (join (certify payment271) (certify payment272)) (join (certify payment273) (certify payment274))) (join (certify payment275) (certify payment276)))

theorem point169_48 : priced 169 48 428002 :=
  sampled (by decide) (by decide) sealed169_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_64 : priced 169 64 592680 :=
  sampled (by decide) (by decide) sealed169_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_72 : priced 169 72 675369 :=
  sampled (by decide) (by decide) sealed169_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_76 : priced 169 76 716898 :=
  sampled (by decide) (by decide) sealed169_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_80 : priced 169 80 758230 :=
  sampled (by decide) (by decide) sealed169_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_84 : priced 169 84 799587 :=
  sampled (by decide) (by decide) sealed169_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_88 : priced 169 88 840672 :=
  sampled (by decide) (by decide) sealed169_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_96 : priced 169 96 922528 :=
  sampled (by decide) (by decide) sealed169_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_128 : priced 169 128 1252809 :=
  sampled (by decide) (by decide) sealed169_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed169_1 : manifest 169 0xffbf1f 3 0 2100 0xb655bf6b1f600d834474000000000000000000000000000000885488755cf71a42342f000000000000000000000000000000131f21919c0d60d5a132 :=
  (certify payment277)

theorem point169_32 : priced 169 32 258701 :=
  sampled (by decide) (by decide) sealed169_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_192 : priced 169 192 1889089 :=
  sampled (by decide) (by decide) sealed169_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point169_256 : priced 169 256 2458409 :=
  sampled (by decide) (by decide) sealed169_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath169 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee169x0 : Segment 169 0 32 :=
  secured (by decide) (by decide) (start_price 169) point169_32 (by decide)
    (Pocket.settled band169x0x0) (Pocket.settled band169x0x1)

theorem guarantee169x32 : Segment 169 32 48 :=
  secured (by decide) (by decide) point169_32 (point169_48.smaller (by decide)) (by decide)
    (Pocket.settled band169x32x0) (Pocket.settled band169x32x1)

theorem guarantee169x48 : Segment 169 48 64 :=
  secured (by decide) (by decide) point169_48 (point169_64.smaller (by decide)) (by decide)
    (Pocket.settled band169x48x0) (Pocket.settled band169x48x1)

theorem guarantee169x64 : Segment 169 64 72 :=
  secured (by decide) (by decide) point169_64 (point169_72.smaller (by decide)) (by decide)
    (Pocket.settled band169x64x0) (Pocket.settled band169x64x1)

theorem guarantee169x72 : Segment 169 72 76 :=
  secured (by decide) (by decide) point169_72 (point169_76.smaller (by decide)) (by decide)
    (Pocket.settled band169x72x0) (Pocket.settled band169x72x1)

theorem guarantee169x76 : Segment 169 76 80 :=
  secured (by decide) (by decide) point169_76 point169_80 (by decide)
    (Pocket.settled band169x76x0) (Pocket.settled band169x76x1)

theorem guarantee169x80 : Segment 169 80 84 :=
  secured (by decide) (by decide) point169_80 point169_84 (by decide)
    (Pocket.settled band169x80x0) (Pocket.settled band169x80x1)

theorem guarantee169x84 : Segment 169 84 88 :=
  secured (by decide) (by decide) (point169_84.smaller (by decide)) point169_88 (by decide)
    (Pocket.settled band169x84x0) (Pocket.settled band169x84x1)

theorem guarantee169x88 : Segment 169 88 96 :=
  secured (by decide) (by decide) (point169_88.smaller (by decide)) point169_96 (by decide)
    (Pocket.settled band169x88x0) (Pocket.settled band169x88x1)

theorem guarantee169x96 : Segment 169 96 128 :=
  secured (by decide) (by decide) point169_96 point169_128 (by decide)
    (Pocket.settled band169x96x0) (Pocket.settled band169x96x1)

theorem guarantee169x128 : Segment 169 128 192 :=
  secured (by decide) (by decide) (point169_128.smaller (by decide)) point169_192 (by decide)
    (Pocket.settled band169x128x0) (Pocket.settled band169x128x1)

theorem guarantee169x192 : Segment 169 192 256 :=
  secured (by decide) (by decide) (point169_192.smaller (by decide)) point169_256 (by decide)
    (Pocket.settled band169x192x0) (Pocket.settled band169x192x1)

theorem sweep169 : Segment 169 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee169x0 guarantee169x32) (Segment.join guarantee169x48 guarantee169x64)) (Segment.join (Segment.join guarantee169x72 guarantee169x76) (Segment.join guarantee169x80 guarantee169x84))) (Segment.join (Segment.join guarantee169x88 guarantee169x96) (Segment.join guarantee169x128 guarantee169x192)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle170 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed170_0 : manifest 170 0x5f4f4b4745433f37 8 0 2100 0x3da812c5a7e0393a8686000000000000000000000000000000329fc68332f711a903e10000000000000000000000000000002fde7f258ba4727870c50000000000000000000000000000002d1dcebb0853d5d393410000000000000000000000000000002bbdbc726fe5f196dc6d0000000000000000000000000000002a5de0a5439c9d9a0106000000000000000000000000000000279ee6bc6d285e96f74b0000000000000000000000000000002224bfa34811e8d02657 :=
  (join (join (join (certify payment278) (certify payment279)) (join (certify payment280) (certify payment281))) (join (join (certify payment282) (certify payment283)) (certify payment284)))

theorem point170_56 : priced 170 56 480913 :=
  sampled (by decide) (by decide) sealed170_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_64 : priced 170 64 558600 :=
  sampled (by decide) (by decide) sealed170_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_68 : priced 170 68 597546 :=
  sampled (by decide) (by decide) sealed170_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_70 : priced 170 70 616932 :=
  sampled (by decide) (by decide) sealed170_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_72 : priced 170 72 636302 :=
  sampled (by decide) (by decide) sealed170_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_76 : priced 170 76 675125 :=
  sampled (by decide) (by decide) sealed170_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_80 : priced 170 80 713731 :=
  sampled (by decide) (by decide) sealed170_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_96 : priced 170 96 869272 :=
  sampled (by decide) (by decide) sealed170_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed170_1 : manifest 170 0xff7f2f1f 4 0 2100 0xa88f13bdc431ecab0b5800000000000000000000000000000052cda211fd417e70fbe20000000000000000000000000000001c66efe301e8baaa0fbb00000000000000000000000000000011c2400fb697d142998d :=
  (certify payment285)

theorem point170_32 : priced 170 32 248178 :=
  sampled (by decide) (by decide) sealed170_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_48 : priced 170 48 400587 :=
  sampled (by decide) (by decide) sealed170_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_128 : priced 170 128 1167870 :=
  sampled (by decide) (by decide) sealed170_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point170_256 : priced 170 256 2377381 :=
  sampled (by decide) (by decide) sealed170_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath170 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee170x0 : Segment 170 0 32 :=
  secured (by decide) (by decide) (start_price 170) (point170_32.smaller (by decide)) (by decide)
    (Pocket.settled band170x0x0) (Pocket.settled band170x0x1)

theorem guarantee170x32 : Segment 170 32 48 :=
  secured (by decide) (by decide) point170_32 (point170_48.smaller (by decide)) (by decide)
    (Pocket.settled band170x32x0) (Pocket.settled band170x32x1)

theorem guarantee170x48 : Segment 170 48 56 :=
  secured (by decide) (by decide) point170_48 (point170_56.smaller (by decide)) (by decide)
    (Pocket.settled band170x48x0) (Pocket.settled band170x48x1)

theorem guarantee170x56 : Segment 170 56 64 :=
  secured (by decide) (by decide) point170_56 (point170_64.smaller (by decide)) (by decide)
    (Pocket.settled band170x56x0) (Pocket.settled band170x56x1)

theorem guarantee170x64 : Segment 170 64 68 :=
  secured (by decide) (by decide) point170_64 (point170_68.smaller (by decide)) (by decide)
    (Pocket.settled band170x64x0) (Pocket.settled band170x64x1)

theorem guarantee170x68 : Segment 170 68 70 :=
  secured (by decide) (by decide) point170_68 point170_70 (by decide)
    (Pocket.settled band170x68x0) (Pocket.settled band170x68x1)

theorem guarantee170x70 : Segment 170 70 72 :=
  secured (by decide) (by decide) (point170_70.smaller (by decide)) point170_72 (by decide)
    (Pocket.settled band170x70x0) (Pocket.settled band170x70x1)

theorem guarantee170x72 : Segment 170 72 76 :=
  secured (by decide) (by decide) point170_72 point170_76 (by decide)
    (Pocket.settled band170x72x0) (Pocket.settled band170x72x1)

theorem guarantee170x76 : Segment 170 76 80 :=
  secured (by decide) (by decide) (point170_76.smaller (by decide)) point170_80 (by decide)
    (Pocket.settled band170x76x0) (Pocket.settled band170x76x1)

theorem guarantee170x80 : Segment 170 80 96 :=
  secured (by decide) (by decide) point170_80 point170_96 (by decide)
    (Pocket.settled band170x80x0) (Pocket.settled band170x80x1)

theorem guarantee170x96 : Segment 170 96 128 :=
  secured (by decide) (by decide) (point170_96.smaller (by decide)) point170_128 (by decide)
    (Pocket.settled band170x96x0) (Pocket.settled band170x96x1)

theorem guarantee170x128 : Segment 170 128 256 :=
  secured (by decide) (by decide) point170_128 point170_256 (by decide)
    (Pocket.settled band170x128x0) (Pocket.settled band170x128x1)

theorem sweep170 : Segment 170 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee170x0 guarantee170x32) (Segment.join guarantee170x48 guarantee170x56)) (Segment.join (Segment.join guarantee170x64 guarantee170x68) (Segment.join guarantee170x70 guarantee170x72))) (Segment.join (Segment.join guarantee170x76 guarantee170x80) (Segment.join guarantee170x96 guarantee170x128)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle171 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed171_0 : manifest 171 0x4745434241403d 7 0 2100 0x29bb606bec054695c99c00000000000000000000000000000028764cb561f1709e89ea00000000000000000000000000000027316d5ec2109efd18fd000000000000000000000000000000268f1338d49e8fdfb77e00000000000000000000000000000025ecc87ac1e4b9fb32ad000000000000000000000000000000254a8df935135d6c5691000000000000000000000000000000236448a95ca2713aadf5 :=
  (join (join (join (join (join (certify payment286) (certify payment287)) (join (certify payment288) (certify payment289))) (join (join (certify payment290) (certify payment291)) (join (certify payment292) (certify payment293)))) (join (join (join (certify payment294) (certify payment295)) (join (certify payment296) (certify payment297))) (join (join (certify payment298) (certify payment299)) (join (certify payment300) (certify payment301))))) (join (join (join (join (certify payment302) (certify payment303)) (join (certify payment304) (certify payment305))) (join (join (certify payment306) (certify payment307)) (join (certify payment308) (certify payment309)))) (certify payment310)))

theorem point171_62 : priced 171 62 507994 :=
  sampled (by decide) (by decide) sealed171_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_65 : priced 171 65 535297 :=
  sampled (by decide) (by decide) sealed171_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_66 : priced 171 66 544373 :=
  sampled (by decide) (by decide) sealed171_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_67 : priced 171 67 553472 :=
  sampled (by decide) (by decide) sealed171_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_68 : priced 171 68 562589 :=
  sampled (by decide) (by decide) sealed171_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_70 : priced 171 70 580805 :=
  sampled (by decide) (by decide) sealed171_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_72 : priced 171 72 598904 :=
  sampled (by decide) (by decide) sealed171_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed171_1 : manifest 171 0x7f5f4f3b372f1f 7 0 2100 0x4d55a03bc7b7f32b36d900000000000000000000000000000038fa8bd48e5467d798f00000000000000000000000000000002ecba386697e6436cecb000000000000000000000000000000221c63667476ce4d9e120000000000000000000000000000001f962b49deb619d8e90d0000000000000000000000000000001a8f11b6ef8efe1b420b00000000000000000000000000000010a2eb3940d7ce298949 :=
  (join (join (certify payment311) (certify payment312)) (certify payment313))

theorem point171_32 : priced 171 32 236527 :=
  sampled (by decide) (by decide) sealed171_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_48 : priced 171 48 380360 :=
  sampled (by decide) (by decide) sealed171_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_56 : priced 171 56 452957 :=
  sampled (by decide) (by decide) sealed171_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_60 : priced 171 60 489645 :=
  sampled (by decide) (by decide) sealed171_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_80 : priced 171 80 671046 :=
  sampled (by decide) (by decide) sealed171_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_96 : priced 171 96 813811 :=
  sampled (by decide) (by decide) sealed171_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point171_128 : priced 171 128 1087054 :=
  sampled (by decide) (by decide) sealed171_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath171 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem point171_63 : priced 171 63 517116 := by
  rw [priced,Curve.point171_63]
  norm_num

theorem point171_64 : priced 171 64 526205 := by
  rw [priced,Curve.point171_64]
  norm_num

theorem point171_256 : priced 171 256 2167114 := by
  rw [priced,Curve.point171_256]
  norm_num

theorem guarantee171x0 : Segment 171 0 32 :=
  secured (by decide) (by decide) (start_price 171) (point171_32.smaller (by decide)) (by decide)
    (Pocket.settled band171x0x0) (Pocket.settled band171x0x1)

theorem guarantee171x32 : Segment 171 32 48 :=
  secured (by decide) (by decide) point171_32 (point171_48.smaller (by decide)) (by decide)
    (Pocket.settled band171x32x0) (Pocket.settled band171x32x1)

theorem guarantee171x48 : Segment 171 48 56 :=
  secured (by decide) (by decide) point171_48 (point171_56.smaller (by decide)) (by decide)
    (Pocket.settled band171x48x0) (Pocket.settled band171x48x1)

theorem guarantee171x56 : Segment 171 56 60 :=
  secured (by decide) (by decide) point171_56 (point171_60.smaller (by decide)) (by decide)
    (Pocket.settled band171x56x0) (Pocket.settled band171x56x1)

theorem guarantee171x60 : Segment 171 60 62 :=
  secured (by decide) (by decide) point171_60 (point171_62.smaller (by decide)) (by decide)
    (Pocket.settled band171x60x0) (Pocket.settled band171x60x1)

theorem guarantee171x62 : Segment 171 62 63 :=
  secured (by decide) (by decide) point171_62 (point171_63.smaller (by decide)) (by decide)
    (Pocket.settled band171x62x0) (Pocket.settled band171x62x1)

theorem guarantee171x63 : Segment 171 63 64 :=
  secured (by decide) (by decide) point171_63 point171_64 (by decide)
    (Pocket.settled band171x63x0) (Pocket.settled band171x63x1)

theorem guarantee171x64 : Segment 171 64 65 :=
  secured (by decide) (by decide) point171_64 point171_65 (by decide)
    (Pocket.settled band171x64x0) (Pocket.settled band171x64x1)

theorem guarantee171x65 : Segment 171 65 66 :=
  secured (by decide) (by decide) (point171_65.smaller (by decide)) point171_66 (by decide)
    (Pocket.settled band171x65x0) (Pocket.settled band171x65x1)

theorem guarantee171x66 : Segment 171 66 67 :=
  secured (by decide) (by decide) (point171_66.smaller (by decide)) (point171_67.smaller (by decide)) (by decide)
    (Pocket.settled band171x66x0) (Pocket.settled band171x66x1)

theorem guarantee171x67 : Segment 171 67 68 :=
  secured (by decide) (by decide) point171_67 (point171_68.smaller (by decide)) (by decide)
    (Pocket.settled band171x67x0) (Pocket.settled band171x67x1)

theorem guarantee171x68 : Segment 171 68 70 :=
  secured (by decide) (by decide) point171_68 point171_70 (by decide)
    (Pocket.settled band171x68x0) (Pocket.settled band171x68x1)

theorem guarantee171x70 : Segment 171 70 72 :=
  secured (by decide) (by decide) (point171_70.smaller (by decide)) point171_72 (by decide)
    (Pocket.settled band171x70x0) (Pocket.settled band171x70x1)

theorem guarantee171x72 : Segment 171 72 80 :=
  secured (by decide) (by decide) (point171_72.smaller (by decide)) point171_80 (by decide)
    (Pocket.settled band171x72x0) (Pocket.settled band171x72x1)

theorem guarantee171x80 : Segment 171 80 96 :=
  secured (by decide) (by decide) (point171_80.smaller (by decide)) point171_96 (by decide)
    (Pocket.settled band171x80x0) (Pocket.settled band171x80x1)

theorem guarantee171x96 : Segment 171 96 128 :=
  secured (by decide) (by decide) (point171_96.smaller (by decide)) point171_128 (by decide)
    (Pocket.settled band171x96x0) (Pocket.settled band171x96x1)

theorem guarantee171x128 : Segment 171 128 256 :=
  secured (by decide) (by decide) (point171_128.smaller (by decide)) point171_256 (by decide)
    (Pocket.settled band171x128x0) (Pocket.settled band171x128x1)

theorem sweep171 : Segment 171 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee171x0 guarantee171x32) (Segment.join guarantee171x48 guarantee171x56)) (Segment.join (Segment.join guarantee171x60 guarantee171x62) (Segment.join guarantee171x63 guarantee171x64))) (Segment.join (Segment.join (Segment.join guarantee171x65 guarantee171x66) (Segment.join guarantee171x67 guarantee171x68)) (Segment.join (Segment.join guarantee171x70 guarantee171x72) (Segment.join guarantee171x80 guarantee171x96)))) guarantee171x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof010Part01

@[expose] public section

/- V14ChainPolarBundle176 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed176_0 : manifest 176 0xff7f3f372f271f 7 0 2100 0x695cb504ee3a0a52f01c00000000000000000000000000000033d061f3a7da993b6c9a00000000000000000000000000000018a42db5b616a69c66b600000000000000000000000000000015450ba9324c5fbabe1200000000000000000000000000000011eac4c4d8a820549c4e0000000000000000000000000000000e978a6f5b108d97b34c0000000000000000000000000000000b4e9e49c05c6ca8dece :=
  (join (certify payment336) (certify payment337))

theorem point176_32 : priced 176 32 173352 :=
  sampled (by decide) (by decide) sealed176_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point176_40 : priced 176 40 228376 :=
  sampled (by decide) (by decide) sealed176_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point176_48 : priced 176 48 280417 :=
  sampled (by decide) (by decide) sealed176_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point176_56 : priced 176 56 332382 :=
  sampled (by decide) (by decide) sealed176_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point176_64 : priced 176 64 381634 :=
  sampled (by decide) (by decide) sealed176_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point176_128 : priced 176 128 792262 :=
  sampled (by decide) (by decide) sealed176_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point176_256 : priced 176 256 1573822 :=
  sampled (by decide) (by decide) sealed176_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath176 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee176x0 : Segment 176 0 32 :=
  secured (by decide) (by decide) (start_price 176) (point176_32.smaller (by decide)) (by decide)
    (Pocket.settled band176x0x0) (Pocket.settled band176x0x1)

theorem guarantee176x32 : Segment 176 32 40 :=
  secured (by decide) (by decide) point176_32 (point176_40.smaller (by decide)) (by decide)
    (Pocket.settled band176x32x0) (Pocket.settled band176x32x1)

theorem guarantee176x40 : Segment 176 40 48 :=
  secured (by decide) (by decide) point176_40 point176_48 (by decide)
    (Pocket.settled band176x40x0) (Pocket.settled band176x40x1)

theorem guarantee176x48 : Segment 176 48 56 :=
  secured (by decide) (by decide) (point176_48.smaller (by decide)) point176_56 (by decide)
    (Pocket.settled band176x48x0) (Pocket.settled band176x48x1)

theorem guarantee176x56 : Segment 176 56 64 :=
  secured (by decide) (by decide) (point176_56.smaller (by decide)) point176_64 (by decide)
    (Pocket.settled band176x56x0) (Pocket.settled band176x56x1)

theorem guarantee176x64 : Segment 176 64 128 :=
  secured (by decide) (by decide) (point176_64.smaller (by decide)) point176_128 (by decide)
    (Pocket.settled band176x64x0) (Pocket.settled band176x64x1)

theorem guarantee176x128 : Segment 176 128 256 :=
  secured (by decide) (by decide) (point176_128.smaller (by decide)) point176_256 (by decide)
    (Pocket.settled band176x128x0) (Pocket.settled band176x128x1)

theorem sweep176 : Segment 176 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee176x0 guarantee176x32) (Segment.join guarantee176x40 guarantee176x48)) (Segment.join (Segment.join guarantee176x56 guarantee176x64) guarantee176x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle177 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed177_0 : manifest 177 0xff7f3f2f1f 5 0 2100 0x61268b0b10ce81938d360000000000000000000000000000002fc8b912493517a6352100000000000000000000000000000016bcfd20c09f8debc858000000000000000000000000000000108a6c87f85cafbf27c40000000000000000000000000000000a72fe95437c54088547 :=
  (join (certify payment338) (certify payment339))

theorem point177_32 : priced 177 32 166342 :=
  sampled (by decide) (by decide) sealed177_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point177_48 : priced 177 48 263314 :=
  sampled (by decide) (by decide) sealed177_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point177_64 : priced 177 64 360317 :=
  sampled (by decide) (by decide) sealed177_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point177_128 : priced 177 128 726483 :=
  sampled (by decide) (by decide) sealed177_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point177_256 : priced 177 256 1475141 :=
  sampled (by decide) (by decide) sealed177_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath177 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee177x0 : Segment 177 0 32 :=
  secured (by decide) (by decide) (start_price 177) (point177_32.smaller (by decide)) (by decide)
    (Pocket.settled band177x0x0) (Pocket.settled band177x0x1)

theorem guarantee177x32 : Segment 177 32 48 :=
  secured (by decide) (by decide) point177_32 point177_48 (by decide)
    (Pocket.settled band177x32x0) (Pocket.settled band177x32x1)

theorem guarantee177x48 : Segment 177 48 64 :=
  secured (by decide) (by decide) (point177_48.smaller (by decide)) point177_64 (by decide)
    (Pocket.settled band177x48x0) (Pocket.settled band177x48x1)

theorem guarantee177x64 : Segment 177 64 128 :=
  secured (by decide) (by decide) (point177_64.smaller (by decide)) point177_128 (by decide)
    (Pocket.settled band177x64x0) (Pocket.settled band177x64x1)

theorem guarantee177x128 : Segment 177 128 256 :=
  secured (by decide) (by decide) point177_128 point177_256 (by decide)
    (Pocket.settled band177x128x0) (Pocket.settled band177x128x1)

theorem sweep177 : Segment 177 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee177x0 guarantee177x32) (Segment.join guarantee177x48 guarantee177x64)) guarantee177x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle178 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed178_0 : manifest 178 0xff7f3f2f1f 5 0 2100 0x591c559b4ccdb6cd52c40000000000000000000000000000002bd6c75d29c4c8a9c2c200000000000000000000000000000014e035a80657f8dfee410000000000000000000000000000000f3189f6d89ec2953a6a000000000000000000000000000000099bb37525008a3b6739 :=
  (certify payment340)

theorem point178_32 : priced 178 32 155561 :=
  sampled (by decide) (by decide) sealed178_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point178_48 : priced 178 48 245990 :=
  sampled (by decide) (by decide) sealed178_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point178_64 : priced 178 64 331832 :=
  sampled (by decide) (by decide) sealed178_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point178_128 : priced 178 128 680515 :=
  sampled (by decide) (by decide) sealed178_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point178_256 : priced 178 256 1381535 :=
  sampled (by decide) (by decide) sealed178_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath178 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee178x0 : Segment 178 0 32 :=
  secured (by decide) (by decide) (start_price 178) (point178_32.smaller (by decide)) (by decide)
    (Pocket.settled band178x0x0) (Pocket.settled band178x0x1)

theorem guarantee178x32 : Segment 178 32 48 :=
  secured (by decide) (by decide) point178_32 point178_48 (by decide)
    (Pocket.settled band178x32x0) (Pocket.settled band178x32x1)

theorem guarantee178x48 : Segment 178 48 64 :=
  secured (by decide) (by decide) (point178_48.smaller (by decide)) point178_64 (by decide)
    (Pocket.settled band178x48x0) (Pocket.settled band178x48x1)

theorem guarantee178x64 : Segment 178 64 128 :=
  secured (by decide) (by decide) (point178_64.smaller (by decide)) point178_128 (by decide)
    (Pocket.settled band178x64x0) (Pocket.settled band178x64x1)

theorem guarantee178x128 : Segment 178 128 256 :=
  secured (by decide) (by decide) point178_128 point178_256 (by decide)
    (Pocket.settled band178x128x0) (Pocket.settled band178x128x1)

theorem sweep178 : Segment 178 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee178x0 guarantee178x32) (Segment.join guarantee178x48 guarantee178x64)) guarantee178x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle179 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed179_0 : manifest 179 0xff7f3f2f1f 5 0 2100 0x5184e31efde60d00c1b4000000000000000000000000000000281cdd14c8b61415b0c4000000000000000000000000000000131d79a67810d147ef380000000000000000000000000000000deb608e7716f39936c200000000000000000000000000000008d00c03bd7ee46029ce :=
  (certify payment341)

theorem point179_32 : priced 179 32 145100 :=
  sampled (by decide) (by decide) sealed179_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point179_48 : priced 179 48 229182 :=
  sampled (by decide) (by decide) sealed179_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point179_64 : priced 179 64 311084 :=
  sampled (by decide) (by decide) sealed179_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point179_128 : priced 179 128 636903 :=
  sampled (by decide) (by decide) sealed179_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point179_256 : priced 179 256 1292854 :=
  sampled (by decide) (by decide) sealed179_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath179 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee179x0 : Segment 179 0 32 :=
  secured (by decide) (by decide) (start_price 179) (point179_32.smaller (by decide)) (by decide)
    (Pocket.settled band179x0x0) (Pocket.settled band179x0x1)

theorem guarantee179x32 : Segment 179 32 48 :=
  secured (by decide) (by decide) point179_32 point179_48 (by decide)
    (Pocket.settled band179x32x0) (Pocket.settled band179x32x1)

theorem guarantee179x48 : Segment 179 48 64 :=
  secured (by decide) (by decide) (point179_48.smaller (by decide)) point179_64 (by decide)
    (Pocket.settled band179x48x0) (Pocket.settled band179x48x1)

theorem guarantee179x64 : Segment 179 64 128 :=
  secured (by decide) (by decide) (point179_64.smaller (by decide)) point179_128 (by decide)
    (Pocket.settled band179x64x0) (Pocket.settled band179x64x1)

theorem guarantee179x128 : Segment 179 128 256 :=
  secured (by decide) (by decide) point179_128 point179_256 (by decide)
    (Pocket.settled band179x128x0) (Pocket.settled band179x128x1)

theorem sweep179 : Segment 179 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee179x0 guarantee179x32) (Segment.join guarantee179x48 guarantee179x64)) guarantee179x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle180 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed180_0 : manifest 180 0x7f6f67635f3f 6 0 2100 0x25726719463b13bff201000000000000000000000000000000208bce0e480e212bfecd0000000000000000000000000000001e17df465d93cf48dc860000000000000000000000000000001cddd63f3778eee69a880000000000000000000000000000001ba3cc5d966aa1a6d3d400000000000000000000000000000011d90bf1f74b1d166c43 :=
  (join (join (certify payment342) (certify payment343)) (certify payment344))

theorem point180_64 : priced 180 64 296944 :=
  sampled (by decide) (by decide) sealed180_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point180_96 : priced 180 96 462757 :=
  sampled (by decide) (by decide) sealed180_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point180_100 : priced 180 100 483295 :=
  sampled (by decide) (by decide) sealed180_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point180_104 : priced 180 104 503833 :=
  sampled (by decide) (by decide) sealed180_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point180_112 : priced 180 112 544222 :=
  sampled (by decide) (by decide) sealed180_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point180_128 : priced 180 128 618596 :=
  sampled (by decide) (by decide) sealed180_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed180_1 : manifest 180 0xff2f1f 3 0 2100 0x4a1d56bf9954333551ae0000000000000000000000000000000cb0283e791d3e475aa7000000000000000000000000000000080b43f6bd51af9b0069 :=
  (certify payment345)

theorem point180_32 : priced 180 32 134676 :=
  sampled (by decide) (by decide) sealed180_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point180_48 : priced 180 48 212429 :=
  sampled (by decide) (by decide) sealed180_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point180_256 : priced 180 256 1208944 :=
  sampled (by decide) (by decide) sealed180_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath180 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee180x0 : Segment 180 0 32 :=
  secured (by decide) (by decide) (start_price 180) (point180_32.smaller (by decide)) (by decide)
    (Pocket.settled band180x0x0) (Pocket.settled band180x0x1)

theorem guarantee180x32 : Segment 180 32 48 :=
  secured (by decide) (by decide) point180_32 point180_48 (by decide)
    (Pocket.settled band180x32x0) (Pocket.settled band180x32x1)

theorem guarantee180x48 : Segment 180 48 64 :=
  secured (by decide) (by decide) (point180_48.smaller (by decide)) (point180_64.smaller (by decide)) (by decide)
    (Pocket.settled band180x48x0) (Pocket.settled band180x48x1)

theorem guarantee180x64 : Segment 180 64 96 :=
  secured (by decide) (by decide) point180_64 (point180_96.smaller (by decide)) (by decide)
    (Pocket.settled band180x64x0) (Pocket.settled band180x64x1)

theorem guarantee180x96 : Segment 180 96 100 :=
  secured (by decide) (by decide) point180_96 point180_100 (by decide)
    (Pocket.settled band180x96x0) (Pocket.settled band180x96x1)

theorem guarantee180x100 : Segment 180 100 104 :=
  secured (by decide) (by decide) point180_100 point180_104 (by decide)
    (Pocket.settled band180x100x0) (Pocket.settled band180x100x1)

theorem guarantee180x104 : Segment 180 104 112 :=
  secured (by decide) (by decide) (point180_104.smaller (by decide)) point180_112 (by decide)
    (Pocket.settled band180x104x0) (Pocket.settled band180x104x1)

theorem guarantee180x112 : Segment 180 112 128 :=
  secured (by decide) (by decide) (point180_112.smaller (by decide)) point180_128 (by decide)
    (Pocket.settled band180x112x0) (Pocket.settled band180x112x1)

theorem guarantee180x128 : Segment 180 128 256 :=
  secured (by decide) (by decide) (point180_128.smaller (by decide)) point180_256 (by decide)
    (Pocket.settled band180x128x0) (Pocket.settled band180x128x1)

theorem sweep180 : Segment 180 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee180x0 guarantee180x32) (Segment.join guarantee180x48 guarantee180x64)) (Segment.join (Segment.join guarantee180x96 guarantee180x100) (Segment.join guarantee180x104 guarantee180x112))) guarantee180x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle181 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed181_0 : manifest 181 0x6f67635f3f 5 0 2100 0x1dfbf53c08ca1987093b0000000000000000000000000000001bb9c15c6466853e70d80000000000000000000000000000001a98976b4ad22cb8425300000000000000000000000000000019776cc64825fbb044300000000000000000000000000000001073302efab23d26e566 :=
  (join (join (certify payment346) (certify payment347)) (join (certify payment348) (certify payment349)))

theorem point181_64 : priced 181 64 278180 :=
  sampled (by decide) (by decide) sealed181_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point181_96 : priced 181 96 433516 :=
  sampled (by decide) (by decide) sealed181_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point181_100 : priced 181 100 452744 :=
  sampled (by decide) (by decide) sealed181_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point181_104 : priced 181 104 471973 :=
  sampled (by decide) (by decide) sealed181_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point181_112 : priced 181 112 509617 :=
  sampled (by decide) (by decide) sealed181_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed181_1 : manifest 181 0xff7f1f 3 0 2100 0x451ca360c43bc92a0df40000000000000000000000000000002204f7ed06b97e0ee857000000000000000000000000000000077fb51e36e5b7099241 :=
  (certify payment350)

theorem point181_32 : priced 181 32 127653 :=
  sampled (by decide) (by decide) sealed181_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point181_128 : priced 181 128 579112 :=
  sampled (by decide) (by decide) sealed181_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point181_256 : priced 181 256 1129640 :=
  sampled (by decide) (by decide) sealed181_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath181 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee181x0 : Segment 181 0 32 :=
  secured (by decide) (by decide) (start_price 181) (point181_32.smaller (by decide)) (by decide)
    (Pocket.settled band181x0x0) (Pocket.settled band181x0x1)

theorem guarantee181x32 : Segment 181 32 64 :=
  secured (by decide) (by decide) point181_32 (point181_64.smaller (by decide)) (by decide)
    (Pocket.settled band181x32x0) (Pocket.settled band181x32x1)

theorem guarantee181x64 : Segment 181 64 96 :=
  secured (by decide) (by decide) point181_64 (point181_96.smaller (by decide)) (by decide)
    (Pocket.settled band181x64x0) (Pocket.settled band181x64x1)

theorem guarantee181x96 : Segment 181 96 100 :=
  secured (by decide) (by decide) point181_96 point181_100 (by decide)
    (Pocket.settled band181x96x0) (Pocket.settled band181x96x1)

theorem guarantee181x100 : Segment 181 100 104 :=
  secured (by decide) (by decide) point181_100 point181_104 (by decide)
    (Pocket.settled band181x100x0) (Pocket.settled band181x100x1)

theorem guarantee181x104 : Segment 181 104 112 :=
  secured (by decide) (by decide) (point181_104.smaller (by decide)) point181_112 (by decide)
    (Pocket.settled band181x104x0) (Pocket.settled band181x104x1)

theorem guarantee181x112 : Segment 181 112 128 :=
  secured (by decide) (by decide) (point181_112.smaller (by decide)) point181_128 (by decide)
    (Pocket.settled band181x112x0) (Pocket.settled band181x112x1)

theorem guarantee181x128 : Segment 181 128 256 :=
  secured (by decide) (by decide) (point181_128.smaller (by decide)) point181_256 (by decide)
    (Pocket.settled band181x128x0) (Pocket.settled band181x128x1)

theorem sweep181 : Segment 181 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee181x0 guarantee181x32) (Segment.join guarantee181x64 guarantee181x96)) (Segment.join (Segment.join guarantee181x100 guarantee181x104) (Segment.join guarantee181x112 guarantee181x128)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle182 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed182_0 : manifest 182 0x7f3f 2 0 2100 0x1fbfbc8603a758bfcbd00000000000000000000000000000000f259d439fa5407614af :=
  (join (certify payment351) (certify payment352))

theorem point182_64 : priced 182 64 262143 :=
  sampled (by decide) (by decide) sealed182_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point182_128 : priced 182 128 549470 :=
  sampled (by decide) (by decide) sealed182_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed182_1 : manifest 182 0xff1f 2 0 2100 0x3cf75ebc204b41c988c000000000000000000000000000000006a935d6c6e6b861e592 :=
  (certify payment353)

theorem point182_32 : priced 182 32 115279 :=
  sampled (by decide) (by decide) sealed182_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point182_256 : priced 182 256 1055126 :=
  sampled (by decide) (by decide) sealed182_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath182 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee182x0 : Segment 182 0 32 :=
  secured (by decide) (by decide) (start_price 182) point182_32 (by decide)
    (Pocket.settled band182x0x0) (Pocket.settled band182x0x1)

theorem guarantee182x32 : Segment 182 32 64 :=
  secured (by decide) (by decide) point182_32 (point182_64.smaller (by decide)) (by decide)
    (Pocket.settled band182x32x0) (Pocket.settled band182x32x1)

theorem guarantee182x64 : Segment 182 64 128 :=
  secured (by decide) (by decide) point182_64 point182_128 (by decide)
    (Pocket.settled band182x64x0) (Pocket.settled band182x64x1)

theorem guarantee182x128 : Segment 182 128 256 :=
  secured (by decide) (by decide) (point182_128.smaller (by decide)) point182_256 (by decide)
    (Pocket.settled band182x128x0) (Pocket.settled band182x128x1)

theorem sweep182 : Segment 182 0 256 :=
  (Segment.join (Segment.join guarantee182x0 guarantee182x32) (Segment.join guarantee182x64 guarantee182x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle183 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed183_0 : manifest 183 0xff7f3f1f 4 0 2100 0x37fa86133d41b79b87bc0000000000000000000000000000001b92c6c926ec20cdf5eb0000000000000000000000000000000d2e9c2ac9185a5346a4000000000000000000000000000000061ce14cfb3759ebde93 :=
  (certify payment354)

theorem point183_32 : priced 183 32 107546 :=
  sampled (by decide) (by decide) sealed183_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point183_64 : priced 183 64 231919 :=
  sampled (by decide) (by decide) sealed183_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point183_128 : priced 183 128 485113 :=
  sampled (by decide) (by decide) sealed183_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point183_256 : priced 183 256 984862 :=
  sampled (by decide) (by decide) sealed183_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath183 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee183x0 : Segment 183 0 32 :=
  secured (by decide) (by decide) (start_price 183) point183_32 (by decide)
    (Pocket.settled band183x0x0) (Pocket.settled band183x0x1)

theorem guarantee183x32 : Segment 183 32 64 :=
  secured (by decide) (by decide) point183_32 point183_64 (by decide)
    (Pocket.settled band183x32x0) (Pocket.settled band183x32x1)

theorem guarantee183x64 : Segment 183 64 128 :=
  secured (by decide) (by decide) point183_64 point183_128 (by decide)
    (Pocket.settled band183x64x0) (Pocket.settled band183x64x1)

theorem guarantee183x128 : Segment 183 128 256 :=
  secured (by decide) (by decide) point183_128 point183_256 (by decide)
    (Pocket.settled band183x128x0) (Pocket.settled band183x128x1)

theorem sweep183 : Segment 183 0 256 :=
  (Segment.join (Segment.join guarantee183x0 guarantee183x32) (Segment.join guarantee183x64 guarantee183x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

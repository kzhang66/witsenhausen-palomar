/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof010Part02

@[expose] public section

/- V14ChainPolarBundle184 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed184_0 : manifest 184 0xff7f3f1f 4 0 2100 0x33684437ffc753e8d5ae0000000000000000000000000000001952a73fe8645fd2465e0000000000000000000000000000000c1bbf12f6071d701278000000000000000000000000000000059ea47b4fbfd65a2a53 :=
  (certify payment355)

theorem point184_32 : priced 184 32 100500 :=
  sampled (by decide) (by decide) sealed184_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point184_64 : priced 184 64 216540 :=
  sampled (by decide) (by decide) sealed184_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point184_128 : priced 184 128 452862 :=
  sampled (by decide) (by decide) sealed184_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point184_256 : priced 184 256 919345 :=
  sampled (by decide) (by decide) sealed184_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath184 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee184x0 : Segment 184 0 32 :=
  secured (by decide) (by decide) (start_price 184) point184_32 (by decide)
    (Pocket.settled band184x0x0) (Pocket.settled band184x0x1)

theorem guarantee184x32 : Segment 184 32 64 :=
  secured (by decide) (by decide) point184_32 point184_64 (by decide)
    (Pocket.settled band184x32x0) (Pocket.settled band184x32x1)

theorem guarantee184x64 : Segment 184 64 128 :=
  secured (by decide) (by decide) point184_64 point184_128 (by decide)
    (Pocket.settled band184x64x0) (Pocket.settled band184x64x1)

theorem guarantee184x128 : Segment 184 128 256 :=
  secured (by decide) (by decide) point184_128 point184_256 (by decide)
    (Pocket.settled band184x128x0) (Pocket.settled band184x128x1)

theorem sweep184 : Segment 184 0 256 :=
  (Segment.join (Segment.join guarantee184x0 guarantee184x32) (Segment.join guarantee184x64 guarantee184x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle185 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed185_0 : manifest 185 0xff7f3f1f 4 0 2100 0x2f3299c16e2ab8af028c00000000000000000000000000000017403ce5a49d6cca42700000000000000000000000000000000b1ed24b90659ac60d0a000000000000000000000000000000052a54368ae353322fbe :=
  (certify payment356)

theorem point185_32 : priced 185 32 93889 :=
  sampled (by decide) (by decide) sealed185_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point185_64 : priced 185 64 202132 :=
  sampled (by decide) (by decide) sealed185_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point185_128 : priced 185 128 422625 :=
  sampled (by decide) (by decide) sealed185_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point185_256 : priced 185 256 857898 :=
  sampled (by decide) (by decide) sealed185_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath185 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee185x0 : Segment 185 0 32 :=
  secured (by decide) (by decide) (start_price 185) point185_32 (by decide)
    (Pocket.settled band185x0x0) (Pocket.settled band185x0x1)

theorem guarantee185x32 : Segment 185 32 64 :=
  secured (by decide) (by decide) point185_32 point185_64 (by decide)
    (Pocket.settled band185x32x0) (Pocket.settled band185x32x1)

theorem guarantee185x64 : Segment 185 64 128 :=
  secured (by decide) (by decide) point185_64 point185_128 (by decide)
    (Pocket.settled band185x64x0) (Pocket.settled band185x64x1)

theorem guarantee185x128 : Segment 185 128 256 :=
  secured (by decide) (by decide) point185_128 point185_256 (by decide)
    (Pocket.settled band185x128x0) (Pocket.settled band185x128x1)

theorem sweep185 : Segment 185 0 256 :=
  (Segment.join (Segment.join guarantee185x0 guarantee185x32) (Segment.join guarantee185x64 guarantee185x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle186 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed186_0 : manifest 186 0x574f 2 0 2100 0xf50678660140768caba0000000000000000000000000000000dd45d40d45700d648ec :=
  (join (join (join (join (certify payment357) (certify payment358)) (join (certify payment359) (certify payment360))) (join (join (certify payment361) (certify payment362)) (join (certify payment363) (certify payment364)))) (certify payment365))

theorem point186_80 : priced 186 80 255474 :=
  sampled (by decide) (by decide) sealed186_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point186_88 : priced 186 88 282898 :=
  sampled (by decide) (by decide) sealed186_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed186_1 : manifest 186 0xff7f5f3f1f 5 0 2100 0x2e12e74184b45caac70200000000000000000000000000000016b17afe3e6a8c1672f000000000000000000000000000000010c3f3682f1d4341ba630000000000000000000000000000000ad8a420cb2a1fbedbf50000000000000000000000000000000507a336964f0bffb30a :=
  (join (certify payment366) (certify payment367))

theorem point186_32 : priced 186 32 87914 :=
  sampled (by decide) (by decide) sealed186_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point186_64 : priced 186 64 200363 :=
  sampled (by decide) (by decide) sealed186_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point186_96 : priced 186 96 309099 :=
  sampled (by decide) (by decide) sealed186_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point186_128 : priced 186 128 407307 :=
  sampled (by decide) (by decide) sealed186_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point186_256 : priced 186 256 800874 :=
  sampled (by decide) (by decide) sealed186_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath186 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee186x0 : Segment 186 0 32 :=
  secured (by decide) (by decide) (start_price 186) point186_32 (by decide)
    (Pocket.settled band186x0x0) (Pocket.settled band186x0x1)

theorem guarantee186x32 : Segment 186 32 64 :=
  secured (by decide) (by decide) point186_32 (point186_64.smaller (by decide)) (by decide)
    (Pocket.settled band186x32x0) (Pocket.settled band186x32x1)

theorem guarantee186x64 : Segment 186 64 80 :=
  secured (by decide) (by decide) point186_64 (point186_80.smaller (by decide)) (by decide)
    (Pocket.settled band186x64x0) (Pocket.settled band186x64x1)

theorem guarantee186x80 : Segment 186 80 88 :=
  secured (by decide) (by decide) point186_80 point186_88 (by decide)
    (Pocket.settled band186x80x0) (Pocket.settled band186x80x1)

theorem guarantee186x88 : Segment 186 88 96 :=
  secured (by decide) (by decide) (point186_88.smaller (by decide)) point186_96 (by decide)
    (Pocket.settled band186x88x0) (Pocket.settled band186x88x1)

theorem guarantee186x96 : Segment 186 96 128 :=
  secured (by decide) (by decide) (point186_96.smaller (by decide)) point186_128 (by decide)
    (Pocket.settled band186x96x0) (Pocket.settled band186x96x1)

theorem guarantee186x128 : Segment 186 128 256 :=
  secured (by decide) (by decide) (point186_128.smaller (by decide)) point186_256 (by decide)
    (Pocket.settled band186x128x0) (Pocket.settled band186x128x1)

theorem sweep186 : Segment 186 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee186x0 guarantee186x32) (Segment.join guarantee186x64 guarantee186x80)) (Segment.join (Segment.join guarantee186x88 guarantee186x96) guarantee186x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle187 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed187_0 : manifest 187 0x5f574f3f 4 0 2100 0xf6fbfc09c0e7ea0b3d60000000000000000000000000000000e12798a8934ff5175d90000000000000000000000000000000cb5760727031a7588da00000000000000000000000000000009fd45190d8077d5ee90 :=
  (join (join (certify payment368) (certify payment369)) (certify payment370))

theorem point187_64 : priced 187 64 187193 :=
  sampled (by decide) (by decide) sealed187_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point187_80 : priced 187 80 238578 :=
  sampled (by decide) (by decide) sealed187_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point187_88 : priced 187 88 264171 :=
  sampled (by decide) (by decide) sealed187_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point187_96 : priced 187 96 288686 :=
  sampled (by decide) (by decide) sealed187_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed187_1 : manifest 187 0xff7f 2 0 2100 0x2918d8461db330788800000000000000000000000000000000143fd4399b3d5f3ac637 :=
  (certify payment371)

theorem point187_128 : priced 187 128 380133 :=
  sampled (by decide) (by decide) sealed187_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point187_256 : priced 187 256 747210 :=
  sampled (by decide) (by decide) sealed187_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath187 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee187x0 : Segment 187 0 64 :=
  secured (by decide) (by decide) (start_price 187) (point187_64.smaller (by decide)) (by decide)
    (Pocket.settled band187x0x0) (Pocket.settled band187x0x1)

theorem guarantee187x64 : Segment 187 64 80 :=
  secured (by decide) (by decide) point187_64 (point187_80.smaller (by decide)) (by decide)
    (Pocket.settled band187x64x0) (Pocket.settled band187x64x1)

theorem guarantee187x80 : Segment 187 80 88 :=
  secured (by decide) (by decide) point187_80 point187_88 (by decide)
    (Pocket.settled band187x80x0) (Pocket.settled band187x80x1)

theorem guarantee187x88 : Segment 187 88 96 :=
  secured (by decide) (by decide) (point187_88.smaller (by decide)) point187_96 (by decide)
    (Pocket.settled band187x88x0) (Pocket.settled band187x88x1)

theorem guarantee187x96 : Segment 187 96 128 :=
  secured (by decide) (by decide) (point187_96.smaller (by decide)) point187_128 (by decide)
    (Pocket.settled band187x96x0) (Pocket.settled band187x96x1)

theorem guarantee187x128 : Segment 187 128 256 :=
  secured (by decide) (by decide) (point187_128.smaller (by decide)) point187_256 (by decide)
    (Pocket.settled band187x128x0) (Pocket.settled band187x128x1)

theorem sweep187 : Segment 187 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee187x0 guarantee187x64) (Segment.join guarantee187x80 guarantee187x88)) (Segment.join guarantee187x96 guarantee187x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle188 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed188_0 : manifest 188 0xff7f3f 3 0 2100 0x2485e0933d7dd10baf04000000000000000000000000000000120167d1d5b1f04f8e5a00000000000000000000000000000008a1d81f7ae690021c2a :=
  (certify payment372)

theorem point188_64 : priced 188 64 164662 :=
  sampled (by decide) (by decide) sealed188_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point188_128 : priced 188 128 343462 :=
  sampled (by decide) (by decide) sealed188_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point188_256 : priced 188 256 696690 :=
  sampled (by decide) (by decide) sealed188_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath188 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee188x0 : Segment 188 0 64 :=
  secured (by decide) (by decide) (start_price 188) point188_64 (by decide)
    (Pocket.settled band188x0x0) (Pocket.settled band188x0x1)

theorem guarantee188x64 : Segment 188 64 128 :=
  secured (by decide) (by decide) point188_64 point188_128 (by decide)
    (Pocket.settled band188x64x0) (Pocket.settled band188x64x1)

theorem guarantee188x128 : Segment 188 128 256 :=
  secured (by decide) (by decide) point188_128 point188_256 (by decide)
    (Pocket.settled band188x128x0) (Pocket.settled band188x128x1)

theorem sweep188 : Segment 188 0 256 :=
  (Segment.join (Segment.join guarantee188x0 guarantee188x64) guarantee188x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle189 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed189_0 : manifest 189 0xff7f3f 3 0 2100 0x217f2813907aeac150be00000000000000000000000000000010842da622dad160f99f00000000000000000000000000000007ec2123867a4a984668 :=
  (certify payment373)

theorem point189_64 : priced 189 64 153547 :=
  sampled (by decide) (by decide) sealed189_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point189_128 : priced 189 128 320109 :=
  sampled (by decide) (by decide) sealed189_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point189_256 : priced 189 256 649214 :=
  sampled (by decide) (by decide) sealed189_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath189 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee189x0 : Segment 189 0 64 :=
  secured (by decide) (by decide) (start_price 189) point189_64 (by decide)
    (Pocket.settled band189x0x0) (Pocket.settled band189x0x1)

theorem guarantee189x64 : Segment 189 64 128 :=
  secured (by decide) (by decide) point189_64 point189_128 (by decide)
    (Pocket.settled band189x64x0) (Pocket.settled band189x64x1)

theorem guarantee189x128 : Segment 189 128 256 :=
  secured (by decide) (by decide) point189_128 point189_256 (by decide)
    (Pocket.settled band189x128x0) (Pocket.settled band189x128x1)

theorem sweep189 : Segment 189 0 256 :=
  (Segment.join (Segment.join guarantee189x0 guarantee189x64) guarantee189x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle190 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed190_0 : manifest 190 0xff7f 2 0 2100 0x1eb49ece598eb74036b20000000000000000000000000000000f245b1f405c9285aebe :=
  (certify payment374)

theorem point190_128 : priced 190 128 298156 :=
  sampled (by decide) (by decide) sealed190_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point190_256 : priced 190 256 604613 :=
  sampled (by decide) (by decide) sealed190_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath190 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee190x0 : Segment 190 0 128 :=
  secured (by decide) (by decide) (start_price 190) point190_128 (by decide)
    (Pocket.settled band190x0x0) (Pocket.settled band190x0x1)

theorem guarantee190x128 : Segment 190 128 256 :=
  secured (by decide) (by decide) point190_128 point190_256 (by decide)
    (Pocket.settled band190x128x0) (Pocket.settled band190x128x1)

theorem sweep190 : Segment 190 0 256 :=
  (Segment.join guarantee190x0 guarantee190x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle191 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed191_0 : manifest 191 0xff 1 0 2100 0x1d1c2e543055ea598e90 :=
  (certify payment375)

theorem point191_256 : priced 191 256 582296 :=
  sampled (by decide) (by decide) sealed191_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath191 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee191x0 : Segment 191 0 256 :=
  secured (by decide) (by decide) (start_price 191) point191_256 (by decide)
    (Pocket.settled band191x0x0) (Pocket.settled band191x0x1)

theorem sweep191 : Segment 191 0 256 :=
  guarantee191x0

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

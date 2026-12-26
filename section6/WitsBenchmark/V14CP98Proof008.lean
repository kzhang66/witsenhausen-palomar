/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof007
public import WitsBenchmark.V14CP98Pure020_F

@[expose] public section

/- V14ChainPolarBundle121 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed121_0 : manifest 121 0xff7f3f1f 4 0 2100 0xddfaf6a5508215eb42372000000000000000000000000000005f114c0f96c77b0bea77200000000000000000000000000000214b8451988671fce82c5000000000000000000000000000000af6f639e7d8fed38cc92 :=
  (certify payment72)

theorem point121_32 : priced 121 32 892222 :=
  sampled (by decide) (by decide) sealed121_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point121_64 : priced 121 64 2709289 :=
  sampled (by decide) (by decide) sealed121_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point121_128 : priced 121 128 7735865 :=
  sampled (by decide) (by decide) sealed121_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point121_256 : priced 121 256 18063047 :=
  sampled (by decide) (by decide) sealed121_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath121 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee121x0 : Segment 121 0 32 :=
  secured (by decide) (by decide) (start_price 121) point121_32 (by decide)
    (Pocket.settled band121x0x0) (Pocket.settled band121x0x1)

theorem guarantee121x32 : Segment 121 32 64 :=
  secured (by decide) (by decide) point121_32 point121_64 (by decide)
    (Pocket.settled band121x32x0) (Pocket.settled band121x32x1)

theorem guarantee121x64 : Segment 121 64 128 :=
  secured (by decide) (by decide) point121_64 point121_128 (by decide)
    (Pocket.settled band121x64x0) (Pocket.settled band121x64x1)

theorem guarantee121x128 : Segment 121 128 256 :=
  secured (by decide) (by decide) point121_128 point121_256 (by decide)
    (Pocket.settled band121x128x0) (Pocket.settled band121x128x1)

theorem sweep121 : Segment 121 0 256 :=
  (Segment.join (Segment.join guarantee121x0 guarantee121x32) (Segment.join guarantee121x64 guarantee121x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle122 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed122_0 : manifest 122 0xff7f3f1f 4 0 2100 0xd701c6a9cc758654d6c78000000000000000000000000000005c0eab0b53132cee9baf200000000000000000000000000000202d9de29cc1d7d4fa590000000000000000000000000000000a923510336c4d64f1507 :=
  (certify payment73)

theorem point122_32 : priced 122 32 881700 :=
  sampled (by decide) (by decide) sealed122_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point122_64 : priced 122 64 2683870 :=
  sampled (by decide) (by decide) sealed122_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point122_128 : priced 122 128 7678177 :=
  sampled (by decide) (by decide) sealed122_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point122_256 : priced 122 256 17932976 :=
  sampled (by decide) (by decide) sealed122_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath122 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee122x0 : Segment 122 0 32 :=
  secured (by decide) (by decide) (start_price 122) point122_32 (by decide)
    (Pocket.settled band122x0x0) (Pocket.settled band122x0x1)

theorem guarantee122x32 : Segment 122 32 64 :=
  secured (by decide) (by decide) point122_32 point122_64 (by decide)
    (Pocket.settled band122x32x0) (Pocket.settled band122x32x1)

theorem guarantee122x64 : Segment 122 64 128 :=
  secured (by decide) (by decide) point122_64 point122_128 (by decide)
    (Pocket.settled band122x64x0) (Pocket.settled band122x64x1)

theorem guarantee122x128 : Segment 122 128 256 :=
  secured (by decide) (by decide) point122_128 point122_256 (by decide)
    (Pocket.settled band122x128x0) (Pocket.settled band122x128x1)

theorem sweep122 : Segment 122 0 256 :=
  (Segment.join (Segment.join guarantee122x0 guarantee122x32) (Segment.join guarantee122x64 guarantee122x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle123 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed123_0 : manifest 123 0xff7f3f1f 4 0 2100 0xd05a10cce48ee3f5c1a2800000000000000000000000000000592d82978df69bb8a1448000000000000000000000000000001f1b9923a2213c0abb657000000000000000000000000000000a31612257e9608511ba6 :=
  (certify payment74)

theorem point123_32 : priced 123 32 871230 :=
  sampled (by decide) (by decide) sealed123_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point123_64 : priced 123 64 2658919 :=
  sampled (by decide) (by decide) sealed123_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point123_128 : priced 123 128 7622411 :=
  sampled (by decide) (by decide) sealed123_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point123_256 : priced 123 256 17808734 :=
  sampled (by decide) (by decide) sealed123_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath123 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee123x0 : Segment 123 0 32 :=
  secured (by decide) (by decide) (start_price 123) point123_32 (by decide)
    (Pocket.settled band123x0x0) (Pocket.settled band123x0x1)

theorem guarantee123x32 : Segment 123 32 64 :=
  secured (by decide) (by decide) point123_32 point123_64 (by decide)
    (Pocket.settled band123x32x0) (Pocket.settled band123x32x1)

theorem guarantee123x64 : Segment 123 64 128 :=
  secured (by decide) (by decide) point123_64 point123_128 (by decide)
    (Pocket.settled band123x64x0) (Pocket.settled band123x64x1)

theorem guarantee123x128 : Segment 123 128 256 :=
  secured (by decide) (by decide) point123_128 point123_256 (by decide)
    (Pocket.settled band123x128x0) (Pocket.settled band123x128x1)

theorem sweep123 : Segment 123 0 256 :=
  (Segment.join (Segment.join guarantee123x0 guarantee123x32) (Segment.join guarantee123x64 guarantee123x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle124 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed124_0 : manifest 124 0xff7f3f1f 4 0 2100 0xc97cc85a7982158b695aa000000000000000000000000000005645ab0941de4a676edb2000000000000000000000000000001e0ecb3f35c67481d0f280000000000000000000000000000009d34d5e052222eb05c0b :=
  (certify payment75)

theorem point124_32 : priced 124 32 860469 :=
  sampled (by decide) (by decide) sealed124_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point124_64 : priced 124 64 2632343 :=
  sampled (by decide) (by decide) sealed124_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point124_128 : priced 124 128 7555375 :=
  sampled (by decide) (by decide) sealed124_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point124_256 : priced 124 256 17645478 :=
  sampled (by decide) (by decide) sealed124_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath124 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee124x0 : Segment 124 0 32 :=
  secured (by decide) (by decide) (start_price 124) point124_32 (by decide)
    (Pocket.settled band124x0x0) (Pocket.settled band124x0x1)

theorem guarantee124x32 : Segment 124 32 64 :=
  secured (by decide) (by decide) point124_32 point124_64 (by decide)
    (Pocket.settled band124x32x0) (Pocket.settled band124x32x1)

theorem guarantee124x64 : Segment 124 64 128 :=
  secured (by decide) (by decide) point124_64 point124_128 (by decide)
    (Pocket.settled band124x64x0) (Pocket.settled band124x64x1)

theorem guarantee124x128 : Segment 124 128 256 :=
  secured (by decide) (by decide) point124_128 point124_256 (by decide)
    (Pocket.settled band124x128x0) (Pocket.settled band124x128x1)

theorem sweep124 : Segment 124 0 256 :=
  (Segment.join (Segment.join guarantee124x0 guarantee124x32) (Segment.join guarantee124x64 guarantee124x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle125 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed125_0 : manifest 125 0xff7f3f 3 0 2100 0xc38fa88667551c31c56ca0000000000000000000000000000053e62d5e35114bae499d3000000000000000000000000000001d427c5f0a97a2f6b9f28 :=
  (certify payment76)

theorem point125_64 : priced 125 64 2624946 :=
  sampled (by decide) (by decide) sealed125_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point125_128 : priced 125 128 7467758 :=
  sampled (by decide) (by decide) sealed125_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point125_256 : priced 125 256 17416290 :=
  sampled (by decide) (by decide) sealed125_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath125 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee125x0 : Segment 125 0 64 :=
  secured (by decide) (by decide) (start_price 125) point125_64 (by decide)
    (Pocket.settled band125x0x0) (Pocket.settled band125x0x1)

theorem guarantee125x64 : Segment 125 64 128 :=
  secured (by decide) (by decide) (point125_64.smaller (by decide)) point125_128 (by decide)
    (Pocket.settled band125x64x0) (Pocket.settled band125x64x1)

theorem guarantee125x128 : Segment 125 128 256 :=
  secured (by decide) (by decide) point125_128 point125_256 (by decide)
    (Pocket.settled band125x128x0) (Pocket.settled band125x128x1)

theorem sweep125 : Segment 125 0 256 :=
  (Segment.join (Segment.join guarantee125x0 guarantee125x64) guarantee125x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle126 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed126_0 : manifest 126 0xff7f3f 3 0 2100 0xbc4a4c11df4df00a561240000000000000000000000000000050fe5485e5b4b3669544c000000000000000000000000000001c4a178ad9d6beca09202 :=
  (certify payment77)

theorem point126_64 : priced 126 64 2599298 :=
  sampled (by decide) (by decide) sealed126_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point126_128 : priced 126 128 7380611 :=
  sampled (by decide) (by decide) sealed126_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point126_256 : priced 126 256 17168556 :=
  sampled (by decide) (by decide) sealed126_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath126 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee126x0 : Segment 126 0 64 :=
  secured (by decide) (by decide) (start_price 126) point126_64 (by decide)
    (Pocket.settled band126x0x0) (Pocket.settled band126x0x1)

theorem guarantee126x64 : Segment 126 64 128 :=
  secured (by decide) (by decide) (point126_64.smaller (by decide)) point126_128 (by decide)
    (Pocket.settled band126x64x0) (Pocket.settled band126x64x1)

theorem guarantee126x128 : Segment 126 128 256 :=
  secured (by decide) (by decide) point126_128 point126_256 (by decide)
    (Pocket.settled band126x128x0) (Pocket.settled band126x128x1)

theorem sweep126 : Segment 126 0 256 :=
  (Segment.join (Segment.join guarantee126x0 guarantee126x64) guarantee126x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle127 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed127_0 : manifest 127 0xff7f3f 3 0 2100 0xb3df93e7017d08021cb62000000000000000000000000000004d86368d29a09096587d6000000000000000000000000000001b1918c388457f2fa8dc5 :=
  (certify payment78)

theorem point127_64 : priced 127 64 2549584 :=
  sampled (by decide) (by decide) sealed127_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point127_128 : priced 127 128 7294058 :=
  sampled (by decide) (by decide) sealed127_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point127_256 : priced 127 256 16923820 :=
  sampled (by decide) (by decide) sealed127_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath127 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee127x0 : Segment 127 0 64 :=
  secured (by decide) (by decide) (start_price 127) point127_64 (by decide)
    (Pocket.settled band127x0x0) (Pocket.settled band127x0x1)

theorem guarantee127x64 : Segment 127 64 128 :=
  secured (by decide) (by decide) point127_64 point127_128 (by decide)
    (Pocket.settled band127x64x0) (Pocket.settled band127x64x1)

theorem guarantee127x128 : Segment 127 128 256 :=
  secured (by decide) (by decide) point127_128 point127_256 (by decide)
    (Pocket.settled band127x128x0) (Pocket.settled band127x128x1)

theorem sweep127 : Segment 127 0 256 :=
  (Segment.join (Segment.join guarantee127x0 guarantee127x64) guarantee127x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle128 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed128_0 : manifest 128 0xff7f3f 3 0 2100 0xacd835814c263ac50c140000000000000000000000000000004abe2aa5fce129b4377ca000000000000000000000000000001a326cdec323120613786 :=
  (certify payment79)

theorem point128_64 : priced 128 64 2523489 :=
  sampled (by decide) (by decide) sealed128_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point128_128 : priced 128 128 7199791 :=
  sampled (by decide) (by decide) sealed128_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point128_256 : priced 128 256 16649686 :=
  sampled (by decide) (by decide) sealed128_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath128 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee128x0 : Segment 128 0 64 :=
  secured (by decide) (by decide) (start_price 128) point128_64 (by decide)
    (Pocket.settled band128x0x0) (Pocket.settled band128x0x1)

theorem guarantee128x64 : Segment 128 64 128 :=
  secured (by decide) (by decide) point128_64 point128_128 (by decide)
    (Pocket.settled band128x64x0) (Pocket.settled band128x64x1)

theorem guarantee128x128 : Segment 128 128 256 :=
  secured (by decide) (by decide) point128_128 point128_256 (by decide)
    (Pocket.settled band128x128x0) (Pocket.settled band128x128x1)

theorem sweep128 : Segment 128 0 256 :=
  (Segment.join (Segment.join guarantee128x0 guarantee128x64) guarantee128x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle129 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed129_0 : manifest 129 0xff7f3f 3 0 2100 0xa5bd51e57b53dd56f6a900000000000000000000000000000047f76b5ec1f997f398f3e000000000000000000000000000001952c1b12cb4b02ff6232 :=
  (certify payment80)

theorem point129_64 : priced 129 64 2496946 :=
  sampled (by decide) (by decide) sealed129_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point129_128 : priced 129 128 7096101 :=
  sampled (by decide) (by decide) sealed129_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point129_256 : priced 129 256 16342393 :=
  sampled (by decide) (by decide) sealed129_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath129 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee129x0 : Segment 129 0 64 :=
  secured (by decide) (by decide) (start_price 129) point129_64 (by decide)
    (Pocket.settled band129x0x0) (Pocket.settled band129x0x1)

theorem guarantee129x64 : Segment 129 64 128 :=
  secured (by decide) (by decide) point129_64 point129_128 (by decide)
    (Pocket.settled band129x64x0) (Pocket.settled band129x64x1)

theorem guarantee129x128 : Segment 129 128 256 :=
  secured (by decide) (by decide) point129_128 point129_256 (by decide)
    (Pocket.settled band129x128x0) (Pocket.settled band129x128x1)

theorem sweep129 : Segment 129 0 256 :=
  (Segment.join (Segment.join guarantee129x0 guarantee129x64) guarantee129x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle130 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed130_0 : manifest 130 0xff7f3f 3 0 2100 0x9e4821350ebbc5e7eac2e00000000000000000000000000000450df0034e3e582d2e16300000000000000000000000000000186cfd5c78c02156e1842 :=
  (certify payment81)

theorem point130_64 : priced 130 64 2464893 :=
  sampled (by decide) (by decide) sealed130_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point130_128 : priced 130 128 6968544 :=
  sampled (by decide) (by decide) sealed130_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point130_256 : priced 130 256 15972810 :=
  sampled (by decide) (by decide) sealed130_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath130 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee130x0 : Segment 130 0 64 :=
  secured (by decide) (by decide) (start_price 130) point130_64 (by decide)
    (Pocket.settled band130x0x0) (Pocket.settled band130x0x1)

theorem guarantee130x64 : Segment 130 64 128 :=
  secured (by decide) (by decide) point130_64 point130_128 (by decide)
    (Pocket.settled band130x64x0) (Pocket.settled band130x64x1)

theorem guarantee130x128 : Segment 130 128 256 :=
  secured (by decide) (by decide) point130_128 point130_256 (by decide)
    (Pocket.settled band130x128x0) (Pocket.settled band130x128x1)

theorem sweep130 : Segment 130 0 256 :=
  (Segment.join (Segment.join guarantee130x0 guarantee130x64) guarantee130x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle131 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed131_0 : manifest 131 0xff7f3f 3 0 2100 0x96a4075d3c5ed92775dfc00000000000000000000000000000420f1c16b51ea53879f17000000000000000000000000000001782e05a88e95402391da :=
  (certify payment82)

theorem point131_64 : priced 131 64 2427782 :=
  sampled (by decide) (by decide) sealed131_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point131_128 : priced 131 128 6821288 :=
  sampled (by decide) (by decide) sealed131_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point131_256 : priced 131 256 15555240 :=
  sampled (by decide) (by decide) sealed131_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath131 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee131x0 : Segment 131 0 64 :=
  secured (by decide) (by decide) (start_price 131) point131_64 (by decide)
    (Pocket.settled band131x0x0) (Pocket.settled band131x0x1)

theorem guarantee131x64 : Segment 131 64 128 :=
  secured (by decide) (by decide) point131_64 point131_128 (by decide)
    (Pocket.settled band131x64x0) (Pocket.settled band131x64x1)

theorem guarantee131x128 : Segment 131 128 256 :=
  secured (by decide) (by decide) point131_128 point131_256 (by decide)
    (Pocket.settled band131x128x0) (Pocket.settled band131x128x1)

theorem sweep131 : Segment 131 0 256 :=
  (Segment.join (Segment.join guarantee131x0 guarantee131x64) guarantee131x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle132 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed132_0 : manifest 132 0xff7f3f 3 0 2100 0x8f96149e071d232297806000000000000000000000000000003f52fbd2c709aa16a11950000000000000000000000000000016b24f3c2d8953dcc1b5c :=
  (certify payment83)

theorem point132_64 : priced 132 64 2397736 :=
  sampled (by decide) (by decide) sealed132_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point132_128 : priced 132 128 6689776 :=
  sampled (by decide) (by decide) sealed132_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point132_256 : priced 132 256 15168934 :=
  sampled (by decide) (by decide) sealed132_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath132 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee132x0 : Segment 132 0 64 :=
  secured (by decide) (by decide) (start_price 132) point132_64 (by decide)
    (Pocket.settled band132x0x0) (Pocket.settled band132x0x1)

theorem guarantee132x64 : Segment 132 64 128 :=
  secured (by decide) (by decide) point132_64 point132_128 (by decide)
    (Pocket.settled band132x64x0) (Pocket.settled band132x64x1)

theorem guarantee132x128 : Segment 132 128 256 :=
  secured (by decide) (by decide) point132_128 point132_256 (by decide)
    (Pocket.settled band132x128x0) (Pocket.settled band132x128x1)

theorem sweep132 : Segment 132 0 256 :=
  (Segment.join (Segment.join guarantee132x0 guarantee132x64) guarantee132x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle133 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed133_0 : manifest 133 0xff7f3f 3 0 2100 0x889d6a5c2023a0f494448000000000000000000000000000003c9bfb7e1f03d03e8f02f0000000000000000000000000000015e73fe1a280575ecf265 :=
  (certify payment84)

theorem point133_64 : priced 133 64 2366929 :=
  sampled (by decide) (by decide) sealed133_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point133_128 : priced 133 128 6549598 :=
  sampled (by decide) (by decide) sealed133_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point133_256 : priced 133 256 14762959 :=
  sampled (by decide) (by decide) sealed133_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath133 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee133x0 : Segment 133 0 64 :=
  secured (by decide) (by decide) (start_price 133) point133_64 (by decide)
    (Pocket.settled band133x0x0) (Pocket.settled band133x0x1)

theorem guarantee133x64 : Segment 133 64 128 :=
  secured (by decide) (by decide) point133_64 point133_128 (by decide)
    (Pocket.settled band133x64x0) (Pocket.settled band133x64x1)

theorem guarantee133x128 : Segment 133 128 256 :=
  secured (by decide) (by decide) point133_128 point133_256 (by decide)
    (Pocket.settled band133x128x0) (Pocket.settled band133x128x1)

theorem sweep133 : Segment 133 0 256 :=
  (Segment.join (Segment.join guarantee133x0 guarantee133x64) guarantee133x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle134 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed134_0 : manifest 134 0xff7f3f 3 0 2100 0x81b7d4aad1b9f22ccf8580000000000000000000000000000039e468eb0e9d8d6db366000000000000000000000000000000151baa95a247665a430de :=
  (certify payment85)

theorem point134_64 : priced 134 64 2332831 :=
  sampled (by decide) (by decide) sealed134_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point134_128 : priced 134 128 6398159 :=
  sampled (by decide) (by decide) sealed134_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point134_256 : priced 134 256 14336243 :=
  sampled (by decide) (by decide) sealed134_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath134 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee134x0 : Segment 134 0 64 :=
  secured (by decide) (by decide) (start_price 134) point134_64 (by decide)
    (Pocket.settled band134x0x0) (Pocket.settled band134x0x1)

theorem guarantee134x64 : Segment 134 64 128 :=
  secured (by decide) (by decide) point134_64 point134_128 (by decide)
    (Pocket.settled band134x64x0) (Pocket.settled band134x64x1)

theorem guarantee134x128 : Segment 134 128 256 :=
  secured (by decide) (by decide) point134_128 point134_256 (by decide)
    (Pocket.settled band134x128x0) (Pocket.settled band134x128x1)

theorem sweep134 : Segment 134 0 256 :=
  (Segment.join (Segment.join guarantee134x0 guarantee134x64) guarantee134x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle135 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed135_0 : manifest 135 0xff7f3f 3 0 2100 0x7b90b7f0d1358075b97a800000000000000000000000000000377a1c511329fd40bbefc00000000000000000000000000000146e6fcd471cca3981e46 :=
  (certify payment86)

theorem point135_64 : priced 135 64 2308977 :=
  sampled (by decide) (by decide) sealed135_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point135_128 : priced 135 128 6269525 :=
  sampled (by decide) (by decide) sealed135_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point135_256 : priced 135 256 13891012 :=
  sampled (by decide) (by decide) sealed135_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath135 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee135x0 : Segment 135 0 64 :=
  secured (by decide) (by decide) (start_price 135) (point135_64.smaller (by decide)) (by decide)
    (Pocket.settled band135x0x0) (Pocket.settled band135x0x1)

theorem guarantee135x64 : Segment 135 64 128 :=
  secured (by decide) (by decide) point135_64 point135_128 (by decide)
    (Pocket.settled band135x64x0) (Pocket.settled band135x64x1)

theorem guarantee135x128 : Segment 135 128 256 :=
  secured (by decide) (by decide) (point135_128.smaller (by decide)) point135_256 (by decide)
    (Pocket.settled band135x128x0) (Pocket.settled band135x128x1)

theorem sweep135 : Segment 135 0 256 :=
  (Segment.join (Segment.join guarantee135x0 guarantee135x64) guarantee135x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle136 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed136_0 : manifest 136 0xff7f5f3f 4 0 2100 0x744a93010cccac96ca406000000000000000000000000000003489f146791983b95ee1700000000000000000000000000000239cb54219a850480444f00000000000000000000000000000138ded9893e2eb5c10e87 :=
  (certify payment87)

theorem point136_64 : priced 136 64 2259341 :=
  sampled (by decide) (by decide) sealed136_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point136_96 : priced 136 96 4114672 :=
  sampled (by decide) (by decide) sealed136_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point136_128 : priced 136 128 6070404 :=
  sampled (by decide) (by decide) sealed136_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point136_256 : priced 136 256 13436445 :=
  sampled (by decide) (by decide) sealed136_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath136 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee136x0 : Segment 136 0 64 :=
  secured (by decide) (by decide) (start_price 136) point136_64 (by decide)
    (Pocket.settled band136x0x0) (Pocket.settled band136x0x1)

theorem guarantee136x64 : Segment 136 64 96 :=
  secured (by decide) (by decide) point136_64 point136_96 (by decide)
    (Pocket.settled band136x64x0) (Pocket.settled band136x64x1)

theorem guarantee136x96 : Segment 136 96 128 :=
  secured (by decide) (by decide) point136_96 point136_128 (by decide)
    (Pocket.settled band136x96x0) (Pocket.settled band136x96x1)

theorem guarantee136x128 : Segment 136 128 256 :=
  secured (by decide) (by decide) point136_128 point136_256 (by decide)
    (Pocket.settled band136x128x0) (Pocket.settled band136x128x1)

theorem sweep136 : Segment 136 0 256 :=
  (Segment.join (Segment.join guarantee136x0 guarantee136x64) (Segment.join guarantee136x96 guarantee136x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle137 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed137_0 : manifest 137 0xff7f5f3f 4 0 2100 0x6dea0aebad3d9ff8552e20000000000000000000000000000031f65487fd655ed89731700000000000000000000000000000220737a34d5b5f843dec10000000000000000000000000000012cd13dbce90905c0c357 :=
  (certify payment88)

theorem point137_64 : priced 137 64 2220572 :=
  sampled (by decide) (by decide) sealed137_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point137_96 : priced 137 96 4019027 :=
  sampled (by decide) (by decide) sealed137_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point137_128 : priced 137 128 5900976 :=
  sampled (by decide) (by decide) sealed137_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point137_256 : priced 137 256 12981833 :=
  sampled (by decide) (by decide) sealed137_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath137 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee137x0 : Segment 137 0 64 :=
  secured (by decide) (by decide) (start_price 137) point137_64 (by decide)
    (Pocket.settled band137x0x0) (Pocket.settled band137x0x1)

theorem guarantee137x64 : Segment 137 64 96 :=
  secured (by decide) (by decide) point137_64 point137_96 (by decide)
    (Pocket.settled band137x64x0) (Pocket.settled band137x64x1)

theorem guarantee137x96 : Segment 137 96 128 :=
  secured (by decide) (by decide) point137_96 point137_128 (by decide)
    (Pocket.settled band137x96x0) (Pocket.settled band137x96x1)

theorem guarantee137x128 : Segment 137 128 256 :=
  secured (by decide) (by decide) point137_128 point137_256 (by decide)
    (Pocket.settled band137x128x0) (Pocket.settled band137x128x1)

theorem sweep137 : Segment 137 0 256 :=
  (Segment.join (Segment.join guarantee137x0 guarantee137x64) (Segment.join guarantee137x96 guarantee137x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle138 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed138_0 : manifest 138 0xff7f5f3f 4 0 2100 0x6835c04fb31add72432e4000000000000000000000000000002faab27cb06743a32acb50000000000000000000000000000020a1f867931cacd695bf8000000000000000000000000000001228e55a9f2cccf769f7b :=
  (certify payment89)

theorem point138_64 : priced 138 64 2192136 :=
  sampled (by decide) (by decide) sealed138_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point138_96 : priced 138 96 3939223 :=
  sampled (by decide) (by decide) sealed138_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point138_128 : priced 138 128 5723994 :=
  sampled (by decide) (by decide) sealed138_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point138_256 : priced 138 256 12514112 :=
  sampled (by decide) (by decide) sealed138_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath138 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee138x0 : Segment 138 0 64 :=
  secured (by decide) (by decide) (start_price 138) (point138_64.smaller (by decide)) (by decide)
    (Pocket.settled band138x0x0) (Pocket.settled band138x0x1)

theorem guarantee138x64 : Segment 138 64 96 :=
  secured (by decide) (by decide) point138_64 point138_96 (by decide)
    (Pocket.settled band138x64x0) (Pocket.settled band138x64x1)

theorem guarantee138x96 : Segment 138 96 128 :=
  secured (by decide) (by decide) (point138_96.smaller (by decide)) point138_128 (by decide)
    (Pocket.settled band138x96x0) (Pocket.settled band138x96x1)

theorem guarantee138x128 : Segment 138 128 256 :=
  secured (by decide) (by decide) point138_128 point138_256 (by decide)
    (Pocket.settled band138x128x0) (Pocket.settled band138x128x1)

theorem sweep138 : Segment 138 0 256 :=
  (Segment.join (Segment.join guarantee138x0 guarantee138x64) (Segment.join guarantee138x96 guarantee138x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle139 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed139_0 : manifest 139 0xff7f5f4f3f 5 0 2100 0x621a250fcc3045d840aee000000000000000000000000000002d245aa1781f586117fc1000000000000000000000000000001f0f55f96b62edc46face00000000000000000000000000000181d2a62c324a71798d57000000000000000000000000000001168c095a67df4c9755b7 :=
  (certify payment90)

theorem point139_64 : priced 139 64 2147550 :=
  sampled (by decide) (by decide) sealed139_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point139_80 : priced 139 80 2974628 :=
  sampled (by decide) (by decide) sealed139_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point139_96 : priced 139 96 3809986 :=
  sampled (by decide) (by decide) sealed139_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point139_128 : priced 139 128 5537119 :=
  sampled (by decide) (by decide) sealed139_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point139_256 : priced 139 256 12032275 :=
  sampled (by decide) (by decide) sealed139_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath139 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee139x0 : Segment 139 0 64 :=
  secured (by decide) (by decide) (start_price 139) (point139_64.smaller (by decide)) (by decide)
    (Pocket.settled band139x0x0) (Pocket.settled band139x0x1)

theorem guarantee139x64 : Segment 139 64 80 :=
  secured (by decide) (by decide) point139_64 point139_80 (by decide)
    (Pocket.settled band139x64x0) (Pocket.settled band139x64x1)

theorem guarantee139x80 : Segment 139 80 96 :=
  secured (by decide) (by decide) (point139_80.smaller (by decide)) point139_96 (by decide)
    (Pocket.settled band139x80x0) (Pocket.settled band139x80x1)

theorem guarantee139x96 : Segment 139 96 128 :=
  secured (by decide) (by decide) point139_96 point139_128 (by decide)
    (Pocket.settled band139x96x0) (Pocket.settled band139x96x1)

theorem guarantee139x128 : Segment 139 128 256 :=
  secured (by decide) (by decide) point139_128 point139_256 (by decide)
    (Pocket.settled band139x128x0) (Pocket.settled band139x128x1)

theorem sweep139 : Segment 139 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee139x0 guarantee139x64) (Segment.join guarantee139x80 guarantee139x96)) guarantee139x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle140 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed140_0 : manifest 140 0xff7f5f4f473f 6 0 2100 0x5c8f57022ac6dde8a094a000000000000000000000000000002ad4e08bd6bc80fcfb2d7000000000000000000000000000001d9e1409bf72d7bb342b5000000000000000000000000000001712ef0909aefce4c1ce50000000000000000000000000000013dd6398c60eb4e1b84240000000000000000000000000000010ba170dd061d523051d8 :=
  (certify payment91)

theorem point140_64 : priced 140 64 2108241 :=
  sampled (by decide) (by decide) sealed140_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_72 : priced 140 72 2503737 :=
  sampled (by decide) (by decide) sealed140_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_80 : priced 140 80 2908216 :=
  sampled (by decide) (by decide) sealed140_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_96 : priced 140 96 3718686 :=
  sampled (by decide) (by decide) sealed140_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_128 : priced 140 128 5339077 :=
  sampled (by decide) (by decide) sealed140_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point140_256 : priced 140 256 11533378 :=
  sampled (by decide) (by decide) sealed140_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath140 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee140x0 : Segment 140 0 64 :=
  secured (by decide) (by decide) (start_price 140) (point140_64.smaller (by decide)) (by decide)
    (Pocket.settled band140x0x0) (Pocket.settled band140x0x1)

theorem guarantee140x64 : Segment 140 64 72 :=
  secured (by decide) (by decide) point140_64 point140_72 (by decide)
    (Pocket.settled band140x64x0) (Pocket.settled band140x64x1)

theorem guarantee140x72 : Segment 140 72 80 :=
  secured (by decide) (by decide) point140_72 point140_80 (by decide)
    (Pocket.settled band140x72x0) (Pocket.settled band140x72x1)

theorem guarantee140x80 : Segment 140 80 96 :=
  secured (by decide) (by decide) (point140_80.smaller (by decide)) point140_96 (by decide)
    (Pocket.settled band140x80x0) (Pocket.settled band140x80x1)

theorem guarantee140x96 : Segment 140 96 128 :=
  secured (by decide) (by decide) (point140_96.smaller (by decide)) point140_128 (by decide)
    (Pocket.settled band140x96x0) (Pocket.settled band140x96x1)

theorem guarantee140x128 : Segment 140 128 256 :=
  secured (by decide) (by decide) point140_128 point140_256 (by decide)
    (Pocket.settled band140x128x0) (Pocket.settled band140x128x1)

theorem sweep140 : Segment 140 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee140x0 guarantee140x64) (Segment.join guarantee140x72 guarantee140x80)) (Segment.join guarantee140x96 guarantee140x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle141 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed141_0 : manifest 141 0xff7f3f 3 0 2100 0x55c3c2b79e3dfc512b9c40000000000000000000000000000027eb34c0865b93512d100000000000000000000000000000000fcbb0c89916f792f038a :=
  (certify payment92)

theorem point141_64 : priced 141 64 2033834 :=
  sampled (by decide) (by decide) sealed141_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point141_128 : priced 141 128 5139903 :=
  sampled (by decide) (by decide) sealed141_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point141_256 : priced 141 256 11042979 :=
  sampled (by decide) (by decide) sealed141_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath141 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee141x0 : Segment 141 0 64 :=
  secured (by decide) (by decide) (start_price 141) point141_64 (by decide)
    (Pocket.settled band141x0x0) (Pocket.settled band141x0x1)

theorem guarantee141x64 : Segment 141 64 128 :=
  secured (by decide) (by decide) point141_64 point141_128 (by decide)
    (Pocket.settled band141x64x0) (Pocket.settled band141x64x1)

theorem guarantee141x128 : Segment 141 128 256 :=
  secured (by decide) (by decide) point141_128 point141_256 (by decide)
    (Pocket.settled band141x128x0) (Pocket.settled band141x128x1)

theorem sweep141 : Segment 141 0 256 :=
  (Segment.join (Segment.join guarantee141x0 guarantee141x64) guarantee141x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle142 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed142_0 : manifest 142 0xff7f3f 3 0 2100 0x514d81652fc163c0afd4c000000000000000000000000000002605c597dca8c683545ba000000000000000000000000000000f3988246380fc84548e9 :=
  (certify payment93)

theorem point142_64 : priced 142 64 2002327 :=
  sampled (by decide) (by decide) sealed142_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point142_128 : priced 142 128 5000652 :=
  sampled (by decide) (by decide) sealed142_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point142_256 : priced 142 256 10612158 :=
  sampled (by decide) (by decide) sealed142_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath142 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee142x0 : Segment 142 0 64 :=
  secured (by decide) (by decide) (start_price 142) (point142_64.smaller (by decide)) (by decide)
    (Pocket.settled band142x0x0) (Pocket.settled band142x0x1)

theorem guarantee142x64 : Segment 142 64 128 :=
  secured (by decide) (by decide) point142_64 point142_128 (by decide)
    (Pocket.settled band142x64x0) (Pocket.settled band142x64x1)

theorem guarantee142x128 : Segment 142 128 256 :=
  secured (by decide) (by decide) (point142_128.smaller (by decide)) point142_256 (by decide)
    (Pocket.settled band142x128x0) (Pocket.settled band142x128x1)

theorem sweep142 : Segment 142 0 256 :=
  (Segment.join (Segment.join guarantee142x0 guarantee142x64) guarantee142x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle143 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed143_0 : manifest 143 0xff7f3f 3 0 2100 0x4c87540415de3b1da1a9c0000000000000000000000000000023f6e60950d9cc6e0b56e000000000000000000000000000000e953ff8c720ffc5e67b1 :=
  (certify payment94)

theorem point143_64 : priced 143 64 1958734 :=
  sampled (by decide) (by decide) sealed143_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point143_128 : priced 143 128 4830609 :=
  sampled (by decide) (by decide) sealed143_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point143_256 : priced 143 256 10175935 :=
  sampled (by decide) (by decide) sealed143_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath143 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee143x0 : Segment 143 0 64 :=
  secured (by decide) (by decide) (start_price 143) (point143_64.smaller (by decide)) (by decide)
    (Pocket.settled band143x0x0) (Pocket.settled band143x0x1)

theorem guarantee143x64 : Segment 143 64 128 :=
  secured (by decide) (by decide) point143_64 point143_128 (by decide)
    (Pocket.settled band143x64x0) (Pocket.settled band143x64x1)

theorem guarantee143x128 : Segment 143 128 256 :=
  secured (by decide) (by decide) (point143_128.smaller (by decide)) point143_256 (by decide)
    (Pocket.settled band143x128x0) (Pocket.settled band143x128x1)

theorem sweep143 : Segment 143 0 256 :=
  (Segment.join (Segment.join guarantee143x0 guarantee143x64) guarantee143x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle144 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed144_0 : manifest 144 0xff7f5f3f 4 0 2100 0x46eea86cafee11f0386c400000000000000000000000000000217fc5796b078cf974a7500000000000000000000000000000179a4ebc4de6fbfc171ae000000000000000000000000000000dbf3fd0579f1ce7fe8a3 :=
  (certify payment95)

theorem point144_64 : priced 144 64 1885462 :=
  sampled (by decide) (by decide) sealed144_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point144_96 : priced 144 96 3237209 :=
  sampled (by decide) (by decide) sealed144_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point144_128 : priced 144 128 4594530 :=
  sampled (by decide) (by decide) sealed144_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point144_256 : priced 144 256 9728629 :=
  sampled (by decide) (by decide) sealed144_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath144 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee144x0 : Segment 144 0 64 :=
  secured (by decide) (by decide) (start_price 144) point144_64 (by decide)
    (Pocket.settled band144x0x0) (Pocket.settled band144x0x1)

theorem guarantee144x64 : Segment 144 64 96 :=
  secured (by decide) (by decide) point144_64 point144_96 (by decide)
    (Pocket.settled band144x64x0) (Pocket.settled band144x64x1)

theorem guarantee144x96 : Segment 144 96 128 :=
  secured (by decide) (by decide) point144_96 point144_128 (by decide)
    (Pocket.settled band144x96x0) (Pocket.settled band144x96x1)

theorem guarantee144x128 : Segment 144 128 256 :=
  secured (by decide) (by decide) point144_128 point144_256 (by decide)
    (Pocket.settled band144x128x0) (Pocket.settled band144x128x1)

theorem sweep144 : Segment 144 0 256 :=
  (Segment.join (Segment.join guarantee144x0 guarantee144x64) (Segment.join guarantee144x96 guarantee144x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle145 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed145_0 : manifest 145 0xff7f5f3f 4 0 2100 0x424fae5dcc61e31cb4388000000000000000000000000000001f74d76e17582b8f4c101000000000000000000000000000001642c2b462cbfbb65a414000000000000000000000000000000d11a545109b799ba5678 :=
  (certify payment96)

theorem point145_64 : priced 145 64 1830056 :=
  sampled (by decide) (by decide) sealed145_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point145_96 : priced 145 96 3117201 :=
  sampled (by decide) (by decide) sealed145_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point145_128 : priced 145 128 4404875 :=
  sampled (by decide) (by decide) sealed145_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point145_256 : priced 145 256 9285636 :=
  sampled (by decide) (by decide) sealed145_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath145 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee145x0 : Segment 145 0 64 :=
  secured (by decide) (by decide) (start_price 145) point145_64 (by decide)
    (Pocket.settled band145x0x0) (Pocket.settled band145x0x1)

theorem guarantee145x64 : Segment 145 64 96 :=
  secured (by decide) (by decide) point145_64 point145_96 (by decide)
    (Pocket.settled band145x64x0) (Pocket.settled band145x64x1)

theorem guarantee145x96 : Segment 145 96 128 :=
  secured (by decide) (by decide) point145_96 point145_128 (by decide)
    (Pocket.settled band145x96x0) (Pocket.settled band145x96x1)

theorem guarantee145x128 : Segment 145 128 256 :=
  secured (by decide) (by decide) point145_128 point145_256 (by decide)
    (Pocket.settled band145x128x0) (Pocket.settled band145x128x1)

theorem sweep145 : Segment 145 0 256 :=
  (Segment.join (Segment.join guarantee145x0 guarantee145x64) (Segment.join guarantee145x96 guarantee145x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle146 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed146_0 : manifest 146 0xff7f3f 3 0 2100 0x3dfe6d155f112e52fac72000000000000000000000000000001d83d402a6dd84f07ba3c000000000000000000000000000000c6757bb16b26cb93f5ae :=
  (certify payment97)

theorem point146_64 : priced 146 64 1773085 :=
  sampled (by decide) (by decide) sealed146_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point146_128 : priced 146 128 4219112 :=
  sampled (by decide) (by decide) sealed146_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point146_256 : priced 146 256 8861915 :=
  sampled (by decide) (by decide) sealed146_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath146 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee146x0 : Segment 146 0 64 :=
  secured (by decide) (by decide) (start_price 146) point146_64 (by decide)
    (Pocket.settled band146x0x0) (Pocket.settled band146x0x1)

theorem guarantee146x64 : Segment 146 64 128 :=
  secured (by decide) (by decide) point146_64 point146_128 (by decide)
    (Pocket.settled band146x64x0) (Pocket.settled band146x64x1)

theorem guarantee146x128 : Segment 146 128 256 :=
  secured (by decide) (by decide) point146_128 point146_256 (by decide)
    (Pocket.settled band146x128x0) (Pocket.settled band146x128x1)

theorem sweep146 : Segment 146 0 256 :=
  (Segment.join (Segment.join guarantee146x0 guarantee146x64) guarantee146x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle147 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed147_0 : manifest 147 0xff7f3f 3 0 2100 0x3a8972786a2da207af424000000000000000000000000000001bf52122d952d13b8ec93000000000000000000000000000000be031316f33217b66179 :=
  (certify payment98)

theorem point147_64 : priced 147 64 1732740 :=
  sampled (by decide) (by decide) sealed147_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point147_128 : priced 147 128 4079165 :=
  sampled (by decide) (by decide) sealed147_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point147_256 : priced 147 256 8436257 :=
  sampled (by decide) (by decide) sealed147_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath147 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee147x0 : Segment 147 0 64 :=
  secured (by decide) (by decide) (start_price 147) (point147_64.smaller (by decide)) (by decide)
    (Pocket.settled band147x0x0) (Pocket.settled band147x0x1)

theorem guarantee147x64 : Segment 147 64 128 :=
  secured (by decide) (by decide) point147_64 point147_128 (by decide)
    (Pocket.settled band147x64x0) (Pocket.settled band147x64x1)

theorem guarantee147x128 : Segment 147 128 256 :=
  secured (by decide) (by decide) (point147_128.smaller (by decide)) point147_256 (by decide)
    (Pocket.settled band147x128x0) (Pocket.settled band147x128x1)

theorem sweep147 : Segment 147 0 256 :=
  (Segment.join (Segment.join guarantee147x0 guarantee147x64) guarantee147x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle148 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed148_0 : manifest 148 0xff7f5f3f 4 0 2100 0x35c9bd410c7b63dc6202a0000000000000000000000000000019c63ead222cc41f43c7e000000000000000000000000000001271921785bfd25c3150a000000000000000000000000000000b12865319eb241ef4adc :=
  (certify payment99)

theorem point148_64 : priced 148 64 1648715 :=
  sampled (by decide) (by decide) sealed148_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point148_96 : priced 148 96 2746326 :=
  sampled (by decide) (by decide) sealed148_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point148_128 : priced 148 128 3837903 :=
  sampled (by decide) (by decide) sealed148_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point148_256 : priced 148 256 8009240 :=
  sampled (by decide) (by decide) sealed148_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath148 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee148x0 : Segment 148 0 64 :=
  secured (by decide) (by decide) (start_price 148) point148_64 (by decide)
    (Pocket.settled band148x0x0) (Pocket.settled band148x0x1)

theorem guarantee148x64 : Segment 148 64 96 :=
  secured (by decide) (by decide) point148_64 point148_96 (by decide)
    (Pocket.settled band148x64x0) (Pocket.settled band148x64x1)

theorem guarantee148x96 : Segment 148 96 128 :=
  secured (by decide) (by decide) point148_96 point148_128 (by decide)
    (Pocket.settled band148x96x0) (Pocket.settled band148x96x1)

theorem guarantee148x128 : Segment 148 128 256 :=
  secured (by decide) (by decide) point148_128 point148_256 (by decide)
    (Pocket.settled band148x128x0) (Pocket.settled band148x128x1)

theorem sweep148 : Segment 148 0 256 :=
  (Segment.join (Segment.join guarantee148x0 guarantee148x64) (Segment.join guarantee148x96 guarantee148x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle149 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed149_0 : manifest 149 0xff7f5f3f 4 0 2100 0x32bc828b177c001b660d80000000000000000000000000000018624e4ef48ccb3de7b8f000000000000000000000000000001180f22d680ea75262b73000000000000000000000000000000a9327637eb08092967da :=
  (certify payment100)

theorem point149_64 : priced 149 64 1606764 :=
  sampled (by decide) (by decide) sealed149_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point149_96 : priced 149 96 2628879 :=
  sampled (by decide) (by decide) sealed149_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point149_128 : priced 149 128 3704966 :=
  sampled (by decide) (by decide) sealed149_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point149_256 : priced 149 256 7709009 :=
  sampled (by decide) (by decide) sealed149_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath149 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee149x0 : Segment 149 0 64 :=
  secured (by decide) (by decide) (start_price 149) point149_64 (by decide)
    (Pocket.settled band149x0x0) (Pocket.settled band149x0x1)

theorem guarantee149x64 : Segment 149 64 96 :=
  secured (by decide) (by decide) (point149_64.smaller (by decide)) point149_96 (by decide)
    (Pocket.settled band149x64x0) (Pocket.settled band149x64x1)

theorem guarantee149x96 : Segment 149 96 128 :=
  secured (by decide) (by decide) point149_96 (point149_128.smaller (by decide)) (by decide)
    (Pocket.settled band149x96x0) (Pocket.settled band149x96x1)

theorem guarantee149x128 : Segment 149 128 256 :=
  secured (by decide) (by decide) point149_128 point149_256 (by decide)
    (Pocket.settled band149x128x0) (Pocket.settled band149x128x1)

theorem sweep149 : Segment 149 0 256 :=
  (Segment.join (Segment.join guarantee149x0 guarantee149x64) (Segment.join guarantee149x96 guarantee149x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle150 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed150_0 : manifest 150 0xff7f5f3f 4 0 2100 0x2f9ff33cab17213e25d440000000000000000000000000000016f29a45f2a5e08295338000000000000000000000000000001084db3b66cbd40d0fcd8000000000000000000000000000000a0a402b4b1aadc345e7d :=
  (certify payment101)

theorem point150_64 : priced 150 64 1556430 :=
  sampled (by decide) (by decide) sealed150_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point150_96 : priced 150 96 2516617 :=
  sampled (by decide) (by decide) sealed150_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point150_128 : priced 150 128 3528484 :=
  sampled (by decide) (by decide) sealed150_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point150_256 : priced 150 256 7321768 :=
  sampled (by decide) (by decide) sealed150_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath150 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee150x0 : Segment 150 0 64 :=
  secured (by decide) (by decide) (start_price 150) point150_64 (by decide)
    (Pocket.settled band150x0x0) (Pocket.settled band150x0x1)

theorem guarantee150x64 : Segment 150 64 96 :=
  secured (by decide) (by decide) (point150_64.smaller (by decide)) point150_96 (by decide)
    (Pocket.settled band150x64x0) (Pocket.settled band150x64x1)

theorem guarantee150x96 : Segment 150 96 128 :=
  secured (by decide) (by decide) point150_96 (point150_128.smaller (by decide)) (by decide)
    (Pocket.settled band150x96x0) (Pocket.settled band150x96x1)

theorem guarantee150x128 : Segment 150 128 256 :=
  secured (by decide) (by decide) point150_128 point150_256 (by decide)
    (Pocket.settled band150x128x0) (Pocket.settled band150x128x1)

theorem sweep150 : Segment 150 0 256 :=
  (Segment.join (Segment.join guarantee150x0 guarantee150x64) (Segment.join guarantee150x96 guarantee150x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle151 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed151_0 : manifest 151 0xff7f5f3f1f 5 0 2100 0x2c586eb98c54fc8d8185400000000000000000000000000000156bebd488a2bd2a7f12b000000000000000000000000000000f76c4b7d8dd0b60a0f4a000000000000000000000000000000974e95d603e3e6ebec930000000000000000000000000000003a4bdd039a3c750d380d :=
  (certify payment102)

theorem point151_32 : priced 151 32 567368 :=
  sampled (by decide) (by decide) sealed151_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point151_64 : priced 151 64 1471744 :=
  sampled (by decide) (by decide) sealed151_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point151_96 : priced 151 96 2405370 :=
  sampled (by decide) (by decide) sealed151_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point151_128 : priced 151 128 3387680 :=
  sampled (by decide) (by decide) sealed151_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point151_256 : priced 151 256 7012941 :=
  sampled (by decide) (by decide) sealed151_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath151 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee151x0 : Segment 151 0 32 :=
  secured (by decide) (by decide) (start_price 151) point151_32 (by decide)
    (Pocket.settled band151x0x0) (Pocket.settled band151x0x1)

theorem guarantee151x32 : Segment 151 32 64 :=
  secured (by decide) (by decide) point151_32 point151_64 (by decide)
    (Pocket.settled band151x32x0) (Pocket.settled band151x32x1)

theorem guarantee151x64 : Segment 151 64 96 :=
  secured (by decide) (by decide) point151_64 point151_96 (by decide)
    (Pocket.settled band151x64x0) (Pocket.settled band151x64x1)

theorem guarantee151x96 : Segment 151 96 128 :=
  secured (by decide) (by decide) point151_96 (point151_128.smaller (by decide)) (by decide)
    (Pocket.settled band151x96x0) (Pocket.settled band151x96x1)

theorem guarantee151x128 : Segment 151 128 256 :=
  secured (by decide) (by decide) point151_128 point151_256 (by decide)
    (Pocket.settled band151x128x0) (Pocket.settled band151x128x1)

theorem sweep151 : Segment 151 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee151x0 guarantee151x32) (Segment.join guarantee151x64 guarantee151x96)) guarantee151x128)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle152 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed152_0 : manifest 152 0xffbf7f5f3f1f 6 0 2100 0x28eea5957850ee1cbd252000000000000000000000000000001e8954bcb4ce01f933be20000000000000000000000000000013d13140889b40ae2248f000000000000000000000000000000e57c3e5e8b6b5cd18dda0000000000000000000000000000008d25c94873a60805ed6b00000000000000000000000000000037267d8a3bd616ad5e09 :=
  (certify payment103)

theorem point152_32 : priced 152 32 551498 :=
  sampled (by decide) (by decide) sealed152_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_64 : priced 152 64 1422999 :=
  sampled (by decide) (by decide) sealed152_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_96 : priced 152 96 2313588 :=
  sampled (by decide) (by decide) sealed152_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_128 : priced 152 128 3196631 :=
  sampled (by decide) (by decide) sealed152_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_192 : priced 152 192 4882979 :=
  sampled (by decide) (by decide) sealed152_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point152_256 : priced 152 256 6545725 :=
  sampled (by decide) (by decide) sealed152_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath152 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee152x0 : Segment 152 0 32 :=
  secured (by decide) (by decide) (start_price 152) point152_32 (by decide)
    (Pocket.settled band152x0x0) (Pocket.settled band152x0x1)

theorem guarantee152x32 : Segment 152 32 64 :=
  secured (by decide) (by decide) point152_32 (point152_64.smaller (by decide)) (by decide)
    (Pocket.settled band152x32x0) (Pocket.settled band152x32x1)

theorem guarantee152x64 : Segment 152 64 96 :=
  secured (by decide) (by decide) point152_64 point152_96 (by decide)
    (Pocket.settled band152x64x0) (Pocket.settled band152x64x1)

theorem guarantee152x96 : Segment 152 96 128 :=
  secured (by decide) (by decide) point152_96 point152_128 (by decide)
    (Pocket.settled band152x96x0) (Pocket.settled band152x96x1)

theorem guarantee152x128 : Segment 152 128 192 :=
  secured (by decide) (by decide) (point152_128.smaller (by decide)) point152_192 (by decide)
    (Pocket.settled band152x128x0) (Pocket.settled band152x128x1)

theorem guarantee152x192 : Segment 152 192 256 :=
  secured (by decide) (by decide) point152_192 point152_256 (by decide)
    (Pocket.settled band152x192x0) (Pocket.settled band152x192x1)

theorem sweep152 : Segment 152 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee152x0 guarantee152x32) (Segment.join guarantee152x64 guarantee152x96)) (Segment.join guarantee152x128 guarantee152x192))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle153 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed153_0 : manifest 153 0x6f6763615f 5 0 2100 0x1023eddfb42d9e859dadd000000000000000000000000000000eda68a7ab053450d6a38000000000000000000000000000000e354d7e9b9d2c6601cd2000000000000000000000000000000de2ab3bffd4e57d0e837000000000000000000000000000000d8ffbde5db79c9b7f7d5 :=
  (join (join (join (certify payment104) (certify payment105)) (join (certify payment106) (certify payment107))) (certify payment108))

theorem point153_96 : priced 153 96 2230672 :=
  sampled (by decide) (by decide) sealed153_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_98 : priced 153 98 2284303 :=
  sampled (by decide) (by decide) sealed153_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_100 : priced 153 100 2337406 :=
  sampled (by decide) (by decide) sealed153_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_104 : priced 153 104 2443506 :=
  sampled (by decide) (by decide) sealed153_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_112 : priced 153 112 2652964 :=
  sampled (by decide) (by decide) sealed153_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed153_1 : manifest 153 0xffbf7f3f1f 5 0 2100 0x26705c812632342ad9dee000000000000000000000000000001caf331e243dfb9b9e9550000000000000000000000000000012a46353871ca8cca907d00000000000000000000000000000085a8ebd5751cd0511fb000000000000000000000000000000034e4de1b6f116085cc89 :=
  (certify payment109)

theorem point153_32 : priced 153 32 534928 :=
  sampled (by decide) (by decide) sealed153_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_64 : priced 153 64 1374281 :=
  sampled (by decide) (by decide) sealed153_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_128 : priced 153 128 3055831 :=
  sampled (by decide) (by decide) sealed153_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_192 : priced 153 192 4701802 :=
  sampled (by decide) (by decide) sealed153_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point153_256 : priced 153 256 6204365 :=
  sampled (by decide) (by decide) sealed153_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath153 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee153x0 : Segment 153 0 32 :=
  secured (by decide) (by decide) (start_price 153) point153_32 (by decide)
    (Pocket.settled band153x0x0) (Pocket.settled band153x0x1)

theorem guarantee153x32 : Segment 153 32 64 :=
  secured (by decide) (by decide) point153_32 (point153_64.smaller (by decide)) (by decide)
    (Pocket.settled band153x32x0) (Pocket.settled band153x32x1)

theorem guarantee153x64 : Segment 153 64 96 :=
  secured (by decide) (by decide) point153_64 (point153_96.smaller (by decide)) (by decide)
    (Pocket.settled band153x64x0) (Pocket.settled band153x64x1)

theorem guarantee153x96 : Segment 153 96 98 :=
  secured (by decide) (by decide) point153_96 (point153_98.smaller (by decide)) (by decide)
    (Pocket.settled band153x96x0) (Pocket.settled band153x96x1)

theorem guarantee153x98 : Segment 153 98 100 :=
  secured (by decide) (by decide) point153_98 point153_100 (by decide)
    (Pocket.settled band153x98x0) (Pocket.settled band153x98x1)

theorem guarantee153x100 : Segment 153 100 104 :=
  secured (by decide) (by decide) point153_100 point153_104 (by decide)
    (Pocket.settled band153x100x0) (Pocket.settled band153x100x1)

theorem guarantee153x104 : Segment 153 104 112 :=
  secured (by decide) (by decide) (point153_104.smaller (by decide)) point153_112 (by decide)
    (Pocket.settled band153x104x0) (Pocket.settled band153x104x1)

theorem guarantee153x112 : Segment 153 112 128 :=
  secured (by decide) (by decide) (point153_112.smaller (by decide)) point153_128 (by decide)
    (Pocket.settled band153x112x0) (Pocket.settled band153x112x1)

theorem guarantee153x128 : Segment 153 128 192 :=
  secured (by decide) (by decide) point153_128 point153_192 (by decide)
    (Pocket.settled band153x128x0) (Pocket.settled band153x128x1)

theorem guarantee153x192 : Segment 153 192 256 :=
  secured (by decide) (by decide) (point153_192.smaller (by decide)) point153_256 (by decide)
    (Pocket.settled band153x192x0) (Pocket.settled band153x192x1)

theorem sweep153 : Segment 153 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee153x0 guarantee153x32) (Segment.join guarantee153x64 guarantee153x96)) (Segment.join (Segment.join guarantee153x98 guarantee153x100) (Segment.join guarantee153x104 guarantee153x112))) (Segment.join guarantee153x128 guarantee153x192))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle154 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed154_0 : manifest 154 0x7f776f676563615f3f 9 0 2100 0x116d61ac153744a39edb700000000000000000000000000000103dc1ec09fb0d76ef574000000000000000000000000000000f0d3945a0fccde797a0e000000000000000000000000000000ddbd3e9b0361aec6aaea000000000000000000000000000000d8f5a0497452793a84e6000000000000000000000000000000d42d3c0e5e109b975521000000000000000000000000000000cf64181be9027c92a517000000000000000000000000000000ca9a3b4eadbb24945f440000000000000000000000000000007dc1984adf41fd2c1ae3 :=
  (join (join (join (certify payment110) (certify payment111)) (join (certify payment112) (certify payment113))) (join (join (certify payment114) (certify payment115)) (certify payment116)))

theorem point154_64 : priced 154 64 1316231 :=
  sampled (by decide) (by decide) sealed154_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_96 : priced 154 96 2124197 :=
  sampled (by decide) (by decide) sealed154_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_98 : priced 154 98 2174465 :=
  sampled (by decide) (by decide) sealed154_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_100 : priced 154 100 2224642 :=
  sampled (by decide) (by decide) sealed154_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_102 : priced 154 102 2274724 :=
  sampled (by decide) (by decide) sealed154_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_104 : priced 154 104 2324837 :=
  sampled (by decide) (by decide) sealed154_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_112 : priced 154 112 2525031 :=
  sampled (by decide) (by decide) sealed154_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_120 : priced 154 120 2724593 :=
  sampled (by decide) (by decide) sealed154_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_128 : priced 154 128 2920844 :=
  sampled (by decide) (by decide) sealed154_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed154_1 : manifest 154 0xffbf9f1f 4 0 2100 0x23bcee15dbbd59daba0f6000000000000000000000000000001aad1bf161ded2803779300000000000000000000000000000160cdbc5a65ebfb10a8ea000000000000000000000000000000323c152747931c6ba5d9 :=
  (certify payment117)

theorem point154_32 : priced 154 32 518306 :=
  sampled (by decide) (by decide) sealed154_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_160 : priced 154 160 3699096 :=
  sampled (by decide) (by decide) sealed154_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_192 : priced 154 192 4461354 :=
  sampled (by decide) (by decide) sealed154_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point154_256 : priced 154 256 5976919 :=
  sampled (by decide) (by decide) sealed154_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath154 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee154x0 : Segment 154 0 32 :=
  secured (by decide) (by decide) (start_price 154) point154_32 (by decide)
    (Pocket.settled band154x0x0) (Pocket.settled band154x0x1)

theorem guarantee154x32 : Segment 154 32 64 :=
  secured (by decide) (by decide) point154_32 (point154_64.smaller (by decide)) (by decide)
    (Pocket.settled band154x32x0) (Pocket.settled band154x32x1)

theorem guarantee154x64 : Segment 154 64 96 :=
  secured (by decide) (by decide) point154_64 (point154_96.smaller (by decide)) (by decide)
    (Pocket.settled band154x64x0) (Pocket.settled band154x64x1)

theorem guarantee154x96 : Segment 154 96 98 :=
  secured (by decide) (by decide) point154_96 (point154_98.smaller (by decide)) (by decide)
    (Pocket.settled band154x96x0) (Pocket.settled band154x96x1)

theorem guarantee154x98 : Segment 154 98 100 :=
  secured (by decide) (by decide) point154_98 point154_100 (by decide)
    (Pocket.settled band154x98x0) (Pocket.settled band154x98x1)

theorem guarantee154x100 : Segment 154 100 102 :=
  secured (by decide) (by decide) (point154_100.smaller (by decide)) point154_102 (by decide)
    (Pocket.settled band154x100x0) (Pocket.settled band154x100x1)

theorem guarantee154x102 : Segment 154 102 104 :=
  secured (by decide) (by decide) point154_102 point154_104 (by decide)
    (Pocket.settled band154x102x0) (Pocket.settled band154x102x1)

theorem guarantee154x104 : Segment 154 104 112 :=
  secured (by decide) (by decide) (point154_104.smaller (by decide)) (point154_112.smaller (by decide)) (by decide)
    (Pocket.settled band154x104x0) (Pocket.settled band154x104x1)

theorem guarantee154x112 : Segment 154 112 120 :=
  secured (by decide) (by decide) point154_112 point154_120 (by decide)
    (Pocket.settled band154x112x0) (Pocket.settled band154x112x1)

theorem guarantee154x120 : Segment 154 120 128 :=
  secured (by decide) (by decide) (point154_120.smaller (by decide)) point154_128 (by decide)
    (Pocket.settled band154x120x0) (Pocket.settled band154x120x1)

theorem guarantee154x128 : Segment 154 128 160 :=
  secured (by decide) (by decide) (point154_128.smaller (by decide)) point154_160 (by decide)
    (Pocket.settled band154x128x0) (Pocket.settled band154x128x1)

theorem guarantee154x160 : Segment 154 160 192 :=
  secured (by decide) (by decide) (point154_160.smaller (by decide)) (point154_192.smaller (by decide)) (by decide)
    (Pocket.settled band154x160x0) (Pocket.settled band154x160x1)

theorem guarantee154x192 : Segment 154 192 256 :=
  secured (by decide) (by decide) point154_192 point154_256 (by decide)
    (Pocket.settled band154x192x0) (Pocket.settled band154x192x1)

theorem sweep154 : Segment 154 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee154x0 guarantee154x32) (Segment.join guarantee154x64 guarantee154x96)) (Segment.join (Segment.join guarantee154x98 guarantee154x100) (Segment.join guarantee154x102 guarantee154x104))) (Segment.join (Segment.join (Segment.join guarantee154x112 guarantee154x120) (Segment.join guarantee154x128 guarantee154x160)) guarantee154x192))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle155 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed155_0 : manifest 155 0xffbf9f8f7f77736f5f 9 0 2100 0x215980c946e03038522f00000000000000000000000000000018e62cd6b4ee6e3c0bd15000000000000000000000000000001496efebde87bd6719cee00000000000000000000000000000126a0834916cbed71af19000000000000000000000000000001039b57d61c184c3238a0000000000000000000000000000000f204faf58561ba6106f4000000000000000000000000000000e9350bb91e4855d84df2000000000000000000000000000000e0620ac3295822e698fe000000000000000000000000000000bcf9769950a6323ccf22 :=
  (join (join (certify payment118) (certify payment119)) (join (certify payment120) (certify payment121)))

theorem point155_96 : priced 155 96 2019301 :=
  sampled (by decide) (by decide) sealed155_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_112 : priced 155 112 2398752 :=
  sampled (by decide) (by decide) sealed155_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_116 : priced 155 116 2493087 :=
  sampled (by decide) (by decide) sealed155_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_120 : priced 155 120 2587294 :=
  sampled (by decide) (by decide) sealed155_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_128 : priced 155 128 2775310 :=
  sampled (by decide) (by decide) sealed155_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_144 : priced 155 144 3144151 :=
  sampled (by decide) (by decide) sealed155_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_160 : priced 155 160 3509599 :=
  sampled (by decide) (by decide) sealed155_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_192 : priced 155 192 4255230 :=
  sampled (by decide) (by decide) sealed155_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_256 : priced 155 256 5699395 :=
  sampled (by decide) (by decide) sealed155_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed155_1 : manifest 155 0x3f1f 2 0 2100 0x734b147dc1960f54a8f20000000000000000000000000000002edc5793f0b5f12b89fb :=
  (certify payment122)

theorem point155_32 : priced 155 32 500961 :=
  sampled (by decide) (by decide) sealed155_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point155_64 : priced 155 64 1232535 :=
  sampled (by decide) (by decide) sealed155_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof008
public import WitsBenchmark.V14CP98Pure006_F_M
public import WitsBenchmark.V14CP98Pure025
public import WitsBenchmark.V14CP98Pure033_F

@[expose] public section

/- V14ChainPolarPath155 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee155x0 : Segment 155 0 32 :=
  secured (by decide) (by decide) (start_price 155) point155_32 (by decide)
    (Pocket.settled band155x0x0) (Pocket.settled band155x0x1)

theorem guarantee155x32 : Segment 155 32 64 :=
  secured (by decide) (by decide) point155_32 point155_64 (by decide)
    (Pocket.settled band155x32x0) (Pocket.settled band155x32x1)

theorem guarantee155x64 : Segment 155 64 96 :=
  secured (by decide) (by decide) point155_64 (point155_96.smaller (by decide)) (by decide)
    (Pocket.settled band155x64x0) (Pocket.settled band155x64x1)

theorem guarantee155x96 : Segment 155 96 112 :=
  secured (by decide) (by decide) point155_96 (point155_112.smaller (by decide)) (by decide)
    (Pocket.settled band155x96x0) (Pocket.settled band155x96x1)

theorem guarantee155x112 : Segment 155 112 116 :=
  secured (by decide) (by decide) point155_112 point155_116 (by decide)
    (Pocket.settled band155x112x0) (Pocket.settled band155x112x1)

theorem guarantee155x116 : Segment 155 116 120 :=
  secured (by decide) (by decide) (point155_116.smaller (by decide)) (point155_120.smaller (by decide)) (by decide)
    (Pocket.settled band155x116x0) (Pocket.settled band155x116x1)

theorem guarantee155x120 : Segment 155 120 128 :=
  secured (by decide) (by decide) point155_120 point155_128 (by decide)
    (Pocket.settled band155x120x0) (Pocket.settled band155x120x1)

theorem guarantee155x128 : Segment 155 128 144 :=
  secured (by decide) (by decide) (point155_128.smaller (by decide)) point155_144 (by decide)
    (Pocket.settled band155x128x0) (Pocket.settled band155x128x1)

theorem guarantee155x144 : Segment 155 144 160 :=
  secured (by decide) (by decide) (point155_144.smaller (by decide)) point155_160 (by decide)
    (Pocket.settled band155x144x0) (Pocket.settled band155x144x1)

theorem guarantee155x160 : Segment 155 160 192 :=
  secured (by decide) (by decide) (point155_160.smaller (by decide)) (point155_192.smaller (by decide)) (by decide)
    (Pocket.settled band155x160x0) (Pocket.settled band155x160x1)

theorem guarantee155x192 : Segment 155 192 256 :=
  secured (by decide) (by decide) point155_192 point155_256 (by decide)
    (Pocket.settled band155x192x0) (Pocket.settled band155x192x1)

theorem sweep155 : Segment 155 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee155x0 guarantee155x32) (Segment.join guarantee155x64 guarantee155x96)) (Segment.join (Segment.join guarantee155x112 guarantee155x116) (Segment.join guarantee155x120 guarantee155x128))) (Segment.join (Segment.join guarantee155x144 guarantee155x160) guarantee155x192))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle156 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed156_0 : manifest 156 0xffbf7f3f1f 5 0 2100 0x1e30a8a849a10c28de1da00000000000000000000000000000168c97112cbf06607c01c000000000000000000000000000000eb8e80f77fcbf1f63f490000000000000000000000000000006baca1fef87216b35d390000000000000000000000000000002c4fce396ec96e1a8d3a :=
  (certify payment123)

theorem point156_32 : priced 156 32 482939 :=
  sampled (by decide) (by decide) sealed156_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point156_64 : priced 156 64 1173509 :=
  sampled (by decide) (by decide) sealed156_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point156_128 : priced 156 128 2567258 :=
  sampled (by decide) (by decide) sealed156_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point156_192 : priced 156 192 3932103 :=
  sampled (by decide) (by decide) sealed156_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point156_256 : priced 156 256 5264515 :=
  sampled (by decide) (by decide) sealed156_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath156 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee156x0 : Segment 156 0 32 :=
  secured (by decide) (by decide) (start_price 156) point156_32 (by decide)
    (Pocket.settled band156x0x0) (Pocket.settled band156x0x1)

theorem guarantee156x32 : Segment 156 32 64 :=
  secured (by decide) (by decide) point156_32 point156_64 (by decide)
    (Pocket.settled band156x32x0) (Pocket.settled band156x32x1)

theorem guarantee156x64 : Segment 156 64 128 :=
  secured (by decide) (by decide) point156_64 point156_128 (by decide)
    (Pocket.settled band156x64x0) (Pocket.settled band156x64x1)

theorem guarantee156x128 : Segment 156 128 192 :=
  secured (by decide) (by decide) point156_128 point156_192 (by decide)
    (Pocket.settled band156x128x0) (Pocket.settled band156x128x1)

theorem guarantee156x192 : Segment 156 192 256 :=
  secured (by decide) (by decide) point156_192 point156_256 (by decide)
    (Pocket.settled band156x192x0) (Pocket.settled band156x192x1)

theorem sweep156 : Segment 156 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee156x0 guarantee156x32) (Segment.join guarantee156x64 guarantee156x128)) guarantee156x192)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle157 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed157_0 : manifest 157 0xffbf7f3f1f 5 0 2100 0x1c566f2b51f18ddb0fbec00000000000000000000000000000152a9f3afb6aa0b00860c000000000000000000000000000000dd36960df0324a74755e000000000000000000000000000000658d4d6f078bda1656e80000000000000000000000000000002a3e5a88fa26c827c644 :=
  (certify payment124)

theorem point157_32 : priced 157 32 465215 :=
  sampled (by decide) (by decide) sealed157_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point157_64 : priced 157 64 1117586 :=
  sampled (by decide) (by decide) sealed157_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point157_128 : priced 157 128 2457595 :=
  sampled (by decide) (by decide) sealed157_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point157_192 : priced 157 192 3762428 :=
  sampled (by decide) (by decide) sealed157_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point157_256 : priced 157 256 5037127 :=
  sampled (by decide) (by decide) sealed157_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath157 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee157x0 : Segment 157 0 32 :=
  secured (by decide) (by decide) (start_price 157) point157_32 (by decide)
    (Pocket.settled band157x0x0) (Pocket.settled band157x0x1)

theorem guarantee157x32 : Segment 157 32 64 :=
  secured (by decide) (by decide) point157_32 point157_64 (by decide)
    (Pocket.settled band157x32x0) (Pocket.settled band157x32x1)

theorem guarantee157x64 : Segment 157 64 128 :=
  secured (by decide) (by decide) point157_64 (point157_128.smaller (by decide)) (by decide)
    (Pocket.settled band157x64x0) (Pocket.settled band157x64x1)

theorem guarantee157x128 : Segment 157 128 192 :=
  secured (by decide) (by decide) point157_128 point157_192 (by decide)
    (Pocket.settled band157x128x0) (Pocket.settled band157x128x1)

theorem guarantee157x192 : Segment 157 192 256 :=
  secured (by decide) (by decide) point157_192 point157_256 (by decide)
    (Pocket.settled band157x192x0) (Pocket.settled band157x192x1)

theorem sweep157 : Segment 157 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee157x0 guarantee157x32) (Segment.join guarantee157x64 guarantee157x128)) guarantee157x192)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle158 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed158_0 : manifest 158 0xffbf7f3f1f 5 0 2100 0x1a86b3567bd5ca660f9e60000000000000000000000000000013d0d649ad25f4e3596dd000000000000000000000000000000cf3be49d234d435129480000000000000000000000000000005f7d83cba1c91ab17ffd000000000000000000000000000000281d923091a99a778ac3 :=
  (certify payment125)

theorem point158_32 : priced 158 32 446743 :=
  sampled (by decide) (by decide) sealed158_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point158_64 : priced 158 64 1074116 :=
  sampled (by decide) (by decide) sealed158_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point158_128 : priced 158 128 2346565 :=
  sampled (by decide) (by decide) sealed158_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point158_192 : priced 158 192 3590067 :=
  sampled (by decide) (by decide) sealed158_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point158_256 : priced 158 256 4805806 :=
  sampled (by decide) (by decide) sealed158_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath158 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee158x0 : Segment 158 0 32 :=
  secured (by decide) (by decide) (start_price 158) point158_32 (by decide)
    (Pocket.settled band158x0x0) (Pocket.settled band158x0x1)

theorem guarantee158x32 : Segment 158 32 64 :=
  secured (by decide) (by decide) point158_32 (point158_64.smaller (by decide)) (by decide)
    (Pocket.settled band158x32x0) (Pocket.settled band158x32x1)

theorem guarantee158x64 : Segment 158 64 128 :=
  secured (by decide) (by decide) point158_64 (point158_128.smaller (by decide)) (by decide)
    (Pocket.settled band158x64x0) (Pocket.settled band158x64x1)

theorem guarantee158x128 : Segment 158 128 192 :=
  secured (by decide) (by decide) point158_128 point158_192 (by decide)
    (Pocket.settled band158x128x0) (Pocket.settled band158x128x1)

theorem guarantee158x192 : Segment 158 192 256 :=
  secured (by decide) (by decide) point158_192 point158_256 (by decide)
    (Pocket.settled band158x192x0) (Pocket.settled band158x192x1)

theorem sweep158 : Segment 158 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee158x0 guarantee158x32) (Segment.join guarantee158x64 guarantee158x128)) guarantee158x192)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle159 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed159_0 : manifest 159 0xffbf7f3f1f 5 0 2100 0x18c1f35bfc482c5dcad7a00000000000000000000000000000127f41ae61b02ae2a2b1f000000000000000000000000000000c19618d9da4c5c094abc000000000000000000000000000000598afb62f93075a4735300000000000000000000000000000025f97ebf8b62b69d51eb :=
  (certify payment126)

theorem point159_32 : priced 159 32 428446 :=
  sampled (by decide) (by decide) sealed159_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point159_64 : priced 159 64 1031414 :=
  sampled (by decide) (by decide) sealed159_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point159_128 : priced 159 128 2233914 :=
  sampled (by decide) (by decide) sealed159_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point159_192 : priced 159 192 3415193 :=
  sampled (by decide) (by decide) sealed159_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point159_256 : priced 159 256 4562179 :=
  sampled (by decide) (by decide) sealed159_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath159 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee159x0 : Segment 159 0 32 :=
  secured (by decide) (by decide) (start_price 159) point159_32 (by decide)
    (Pocket.settled band159x0x0) (Pocket.settled band159x0x1)

theorem guarantee159x32 : Segment 159 32 64 :=
  secured (by decide) (by decide) point159_32 (point159_64.smaller (by decide)) (by decide)
    (Pocket.settled band159x32x0) (Pocket.settled band159x32x1)

theorem guarantee159x64 : Segment 159 64 128 :=
  secured (by decide) (by decide) point159_64 (point159_128.smaller (by decide)) (by decide)
    (Pocket.settled band159x64x0) (Pocket.settled band159x64x1)

theorem guarantee159x128 : Segment 159 128 192 :=
  secured (by decide) (by decide) point159_128 point159_192 (by decide)
    (Pocket.settled band159x128x0) (Pocket.settled band159x128x1)

theorem guarantee159x192 : Segment 159 192 256 :=
  secured (by decide) (by decide) (point159_192.smaller (by decide)) point159_256 (by decide)
    (Pocket.settled band159x192x0) (Pocket.settled band159x192x1)

theorem sweep159 : Segment 159 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee159x0 guarantee159x32) (Segment.join guarantee159x64 guarantee159x128)) guarantee159x192)

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle160 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed160_0 : manifest 160 0xffdfbf9f7f5f3f1f 8 0 2100 0x16eb0d2c085164455f2200000000000000000000000000000014099500e0408c1320f7300000000000000000000000000000111ffdbe506708df3d707000000000000000000000000000000e2e7e550e721f7173bac000000000000000000000000000000b359cd4e43df3d77cc1a00000000000000000000000000000083688b88d5cf19dd12390000000000000000000000000000005343d65d7ce7584cfa2600000000000000000000000000000023a5bd24a4c28321468a :=
  (certify payment127)

theorem point160_32 : priced 160 32 410593 :=
  sampled (by decide) (by decide) sealed160_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_64 : priced 160 64 956895 :=
  sampled (by decide) (by decide) sealed160_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_96 : priced 160 96 1530268 :=
  sampled (by decide) (by decide) sealed160_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_128 : priced 160 128 2100115 :=
  sampled (by decide) (by decide) sealed160_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_160 : priced 160 160 2668124 :=
  sampled (by decide) (by decide) sealed160_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_192 : priced 160 192 3221885 :=
  sampled (by decide) (by decide) sealed160_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_224 : priced 160 224 3769835 :=
  sampled (by decide) (by decide) sealed160_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point160_256 : priced 160 256 4311816 :=
  sampled (by decide) (by decide) sealed160_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath160 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee160x0 : Segment 160 0 32 :=
  secured (by decide) (by decide) (start_price 160) point160_32 (by decide)
    (Pocket.settled band160x0x0) (Pocket.settled band160x0x1)

theorem guarantee160x32 : Segment 160 32 64 :=
  secured (by decide) (by decide) point160_32 point160_64 (by decide)
    (Pocket.settled band160x32x0) (Pocket.settled band160x32x1)

theorem guarantee160x64 : Segment 160 64 96 :=
  secured (by decide) (by decide) point160_64 (point160_96.smaller (by decide)) (by decide)
    (Pocket.settled band160x64x0) (Pocket.settled band160x64x1)

theorem guarantee160x96 : Segment 160 96 128 :=
  secured (by decide) (by decide) point160_96 (point160_128.smaller (by decide)) (by decide)
    (Pocket.settled band160x96x0) (Pocket.settled band160x96x1)

theorem guarantee160x128 : Segment 160 128 160 :=
  secured (by decide) (by decide) point160_128 (point160_160.smaller (by decide)) (by decide)
    (Pocket.settled band160x128x0) (Pocket.settled band160x128x1)

theorem guarantee160x160 : Segment 160 160 192 :=
  secured (by decide) (by decide) point160_160 point160_192 (by decide)
    (Pocket.settled band160x160x0) (Pocket.settled band160x160x1)

theorem guarantee160x192 : Segment 160 192 224 :=
  secured (by decide) (by decide) point160_192 point160_224 (by decide)
    (Pocket.settled band160x192x0) (Pocket.settled band160x192x1)

theorem guarantee160x224 : Segment 160 224 256 :=
  secured (by decide) (by decide) point160_224 point160_256 (by decide)
    (Pocket.settled band160x224x0) (Pocket.settled band160x224x1)

theorem sweep160 : Segment 160 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee160x0 guarantee160x32) (Segment.join guarantee160x64 guarantee160x96)) (Segment.join (Segment.join guarantee160x128 guarantee160x160) (Segment.join guarantee160x192 guarantee160x224)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle161 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed161_0 : manifest 161 0xffdfbf9f7f5f3f1f 8 0 2100 0x15522023e8cc285c9f3dc0000000000000000000000000000012a427b4e99d72b74b136000000000000000000000000000000feed4c0fbd0cdb47ff7f000000000000000000000000000000d325f95e02128d5b7836000000000000000000000000000000a6f50fa9545b0ac4bdfc0000000000000000000000000000007a6da03909d4123dd2ae0000000000000000000000000000004dbde61da56a70baa747000000000000000000000000000000218cf4075b1e8e026fa3 :=
  (join (certify payment128) (certify payment129))

theorem point161_32 : priced 161 32 392313 :=
  sampled (by decide) (by decide) sealed161_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_64 : priced 161 64 906449 :=
  sampled (by decide) (by decide) sealed161_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_96 : priced 161 96 1456409 :=
  sampled (by decide) (by decide) sealed161_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_128 : priced 161 128 1994007 :=
  sampled (by decide) (by decide) sealed161_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_160 : priced 161 160 2529680 :=
  sampled (by decide) (by decide) sealed161_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_192 : priced 161 192 3054174 :=
  sampled (by decide) (by decide) sealed161_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_224 : priced 161 224 3573325 :=
  sampled (by decide) (by decide) sealed161_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point161_256 : priced 161 256 4086971 :=
  sampled (by decide) (by decide) sealed161_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath161 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee161x0 : Segment 161 0 32 :=
  secured (by decide) (by decide) (start_price 161) point161_32 (by decide)
    (Pocket.settled band161x0x0) (Pocket.settled band161x0x1)

theorem guarantee161x32 : Segment 161 32 64 :=
  secured (by decide) (by decide) point161_32 point161_64 (by decide)
    (Pocket.settled band161x32x0) (Pocket.settled band161x32x1)

theorem guarantee161x64 : Segment 161 64 96 :=
  secured (by decide) (by decide) point161_64 (point161_96.smaller (by decide)) (by decide)
    (Pocket.settled band161x64x0) (Pocket.settled band161x64x1)

theorem guarantee161x96 : Segment 161 96 128 :=
  secured (by decide) (by decide) point161_96 (point161_128.smaller (by decide)) (by decide)
    (Pocket.settled band161x96x0) (Pocket.settled band161x96x1)

theorem guarantee161x128 : Segment 161 128 160 :=
  secured (by decide) (by decide) point161_128 (point161_160.smaller (by decide)) (by decide)
    (Pocket.settled band161x128x0) (Pocket.settled band161x128x1)

theorem guarantee161x160 : Segment 161 160 192 :=
  secured (by decide) (by decide) point161_160 point161_192 (by decide)
    (Pocket.settled band161x160x0) (Pocket.settled band161x160x1)

theorem guarantee161x192 : Segment 161 192 224 :=
  secured (by decide) (by decide) (point161_192.smaller (by decide)) (point161_224.smaller (by decide)) (by decide)
    (Pocket.settled band161x192x0) (Pocket.settled band161x192x1)

theorem guarantee161x224 : Segment 161 224 256 :=
  secured (by decide) (by decide) point161_224 point161_256 (by decide)
    (Pocket.settled band161x224x0) (Pocket.settled band161x224x1)

theorem sweep161 : Segment 161 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee161x0 guarantee161x32) (Segment.join guarantee161x64 guarantee161x96)) (Segment.join (Segment.join guarantee161x128 guarantee161x160) (Segment.join guarantee161x192 guarantee161x224)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle162 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed162_0 : manifest 162 0xefdf 2 0 2100 0x128c45ddfa9ad9d30f38e00000000000000000000000000000114d2675649bee30cc22e :=
  (join (join (join (certify payment130) (certify payment131)) (join (certify payment132) (certify payment133))) (join (certify payment134) (certify payment135)))

theorem point162_224 : priced 162 224 3378671 :=
  sampled (by decide) (by decide) sealed162_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_240 : priced 162 240 3622106 :=
  sampled (by decide) (by decide) sealed162_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed162_1 : manifest 162 0xffcfbfaf9f8f7f5f3f1f 10 0 2100 0x13c611193d8d2b537f53e00000000000000000000000000000100966bdf411ac5abc0c7000000000000000000000000000000ec7339222e3aa93cd3c7000000000000000000000000000000d83640dc0f330d4b888d000000000000000000000000000000c3e05765aa5ba41570ed000000000000000000000000000000af72bb76e2f3aebf576a0000000000000000000000000000009aef4409d03e947934ff00000000000000000000000000000071b300ae7bd8c7cd07010000000000000000000000000000004858611c354e6c9275ac0000000000000000000000000000001f75d8b324310782601d :=
  (join (join (certify payment136) (certify payment137)) (certify payment138))

theorem point162_32 : priced 162 32 374181 :=
  sampled (by decide) (by decide) sealed162_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_64 : priced 162 64 869733 :=
  sampled (by decide) (by decide) sealed162_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_96 : priced 162 96 1382703 :=
  sampled (by decide) (by decide) sealed162_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_128 : priced 162 128 1884080 :=
  sampled (by decide) (by decide) sealed162_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_144 : priced 162 144 2137923 :=
  sampled (by decide) (by decide) sealed162_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_160 : priced 162 160 2389619 :=
  sampled (by decide) (by decide) sealed162_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_176 : priced 162 176 2637703 :=
  sampled (by decide) (by decide) sealed162_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_192 : priced 162 192 2885924 :=
  sampled (by decide) (by decide) sealed162_1 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_208 : priced 162 208 3131706 :=
  sampled (by decide) (by decide) sealed162_1 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point162_256 : priced 162 256 3861476 :=
  sampled (by decide) (by decide) sealed162_1 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath162 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee162x0 : Segment 162 0 32 :=
  secured (by decide) (by decide) (start_price 162) point162_32 (by decide)
    (Pocket.settled band162x0x0) (Pocket.settled band162x0x1)

theorem guarantee162x32 : Segment 162 32 64 :=
  secured (by decide) (by decide) point162_32 (point162_64.smaller (by decide)) (by decide)
    (Pocket.settled band162x32x0) (Pocket.settled band162x32x1)

theorem guarantee162x64 : Segment 162 64 96 :=
  secured (by decide) (by decide) point162_64 (point162_96.smaller (by decide)) (by decide)
    (Pocket.settled band162x64x0) (Pocket.settled band162x64x1)

theorem guarantee162x96 : Segment 162 96 128 :=
  secured (by decide) (by decide) point162_96 point162_128 (by decide)
    (Pocket.settled band162x96x0) (Pocket.settled band162x96x1)

theorem guarantee162x128 : Segment 162 128 144 :=
  secured (by decide) (by decide) point162_128 (point162_144.smaller (by decide)) (by decide)
    (Pocket.settled band162x128x0) (Pocket.settled band162x128x1)

theorem guarantee162x144 : Segment 162 144 160 :=
  secured (by decide) (by decide) point162_144 (point162_160.smaller (by decide)) (by decide)
    (Pocket.settled band162x144x0) (Pocket.settled band162x144x1)

theorem guarantee162x160 : Segment 162 160 176 :=
  secured (by decide) (by decide) point162_160 point162_176 (by decide)
    (Pocket.settled band162x160x0) (Pocket.settled band162x160x1)

theorem guarantee162x176 : Segment 162 176 192 :=
  secured (by decide) (by decide) point162_176 (point162_192.smaller (by decide)) (by decide)
    (Pocket.settled band162x176x0) (Pocket.settled band162x176x1)

theorem guarantee162x192 : Segment 162 192 208 :=
  secured (by decide) (by decide) point162_192 point162_208 (by decide)
    (Pocket.settled band162x192x0) (Pocket.settled band162x192x1)

theorem guarantee162x208 : Segment 162 208 224 :=
  secured (by decide) (by decide) point162_208 (point162_224.smaller (by decide)) (by decide)
    (Pocket.settled band162x208x0) (Pocket.settled band162x208x1)

theorem guarantee162x224 : Segment 162 224 240 :=
  secured (by decide) (by decide) point162_224 point162_240 (by decide)
    (Pocket.settled band162x224x0) (Pocket.settled band162x224x1)

theorem guarantee162x240 : Segment 162 240 256 :=
  secured (by decide) (by decide) (point162_240.smaller (by decide)) point162_256 (by decide)
    (Pocket.settled band162x240x0) (Pocket.settled band162x240x1)

theorem sweep162 : Segment 162 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee162x0 guarantee162x32) (Segment.join guarantee162x64 guarantee162x96)) (Segment.join (Segment.join guarantee162x128 guarantee162x144) (Segment.join guarantee162x160 guarantee162x176))) (Segment.join (Segment.join guarantee162x192 guarantee162x208) (Segment.join guarantee162x224 guarantee162x240)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle163 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed163_0 : manifest 163 0xefebe7dfdbd9d7d5d4d3d2d1cecdcccbcac9c8c7c6c5c4c3c1bfbdbbafad 30 0 2100 0x113045e872d21bb5c8dd90000000000000000000000000000010e67ec3c50342946d48500000000000000000000000000000109c9f5d4081e0c53f82c00000000000000000000000000000100897f0a0a4055586ddf000000000000000000000000000000fbe7002da6b939ece5f9000000000000000000000000000000f995304932f79dca7d07000000000000000000000000000000f74300441daf0b179ac4000000000000000000000000000000f4f0704472cd1159eead000000000000000000000000000000f3c704534f413b23f2ed000000000000000000000000000000f29d8073163dc071bd0a000000000000000000000000000000f173e4a95acfb6742d56000000000000000000000000000000f04a30fbe1401a5e8c90000000000000000000000000000000eccc86d9a1ffb05b950c000000000000000000000000000000eba273dad667ce4cd889000000000000000000000000000000ea78491827e14eda72b8000000000000000000000000000000e94e06989793a903610e000000000000000000000000000000e823ac635f3f7ebe3565000000000000000000000000000000e6f93a7ff263c69760ff000000000000000000000000000000e5ceb0f5ff69603f37df000000000000000000000000000000e4a40fcd70d53e194db4000000000000000000000000000000e379570e6e814f2b3293000000000000000000000000000000e24e86c15edc562182f7000000000000000000000000000000e1239eeee830db883ae5000000000000000000000000000000dff89f9ff1f36ac6fb41000000000000000000000000000000dda25ab17270e6212e0f000000000000000000000000000000db4bb84266bc79ae3c36000000000000000000000000000000d8f4b8a3c07d58b98c86000000000000000000000000000000d69d5c2b0bdce5e365a1000000000000000000000000000000c889a8a0fc5c6e920828000000000000000000000000000000c62fcd3ae01540c1df24 :=
  (join (join (join (join (join (join (certify payment1) (certify payment2)) (join (certify payment3) (certify payment4))) (join (join (certify payment5) (certify payment6)) (join (certify payment7) (certify payment8)))) (join (join (join (certify payment9) (certify payment10)) (join (certify payment11) (certify payment12))) (join (join (certify payment13) (certify payment14)) (join (certify payment15) (certify payment16))))) (join (join (join (join (certify payment17) (certify payment18)) (join (certify payment19) (certify payment20))) (join (join (certify payment21) (certify payment22)) (join (certify payment23) (certify payment24)))) (join (join (join (certify payment25) (certify payment26)) (join (certify payment27) (certify payment28))) (join (join (certify payment29) (certify payment30)) (join (certify payment31) (certify payment32)))))) (join (join (join (join (join (certify payment33) (certify payment34)) (join (certify payment35) (certify payment36))) (join (join (certify payment37) (certify payment38)) (join (certify payment39) (certify payment40)))) (join (join (join (certify payment41) (certify payment42)) (join (certify payment43) (certify payment44))) (join (join (certify payment45) (certify payment46)) (join (certify payment47) (certify payment48))))) (join (join (join (certify payment49) (certify payment50)) (join (certify payment51) (certify payment52))) (join (join (certify payment53) (certify payment54)) (join (certify payment55) (certify payment56))))))

theorem point163_174 : priced 163 174 2463952 :=
  sampled (by decide) (by decide) sealed163_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_176 : priced 163 176 2493181 :=
  sampled (by decide) (by decide) sealed163_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_188 : priced 163 188 2668192 :=
  sampled (by decide) (by decide) sealed163_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_190 : priced 163 190 2697334 :=
  sampled (by decide) (by decide) sealed163_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_192 : priced 163 192 2726424 :=
  sampled (by decide) (by decide) sealed163_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_194 : priced 163 194 2755497 :=
  sampled (by decide) (by decide) sealed163_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_196 : priced 163 196 2784552 :=
  sampled (by decide) (by decide) sealed163_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_197 : priced 163 197 2799073 :=
  sampled (by decide) (by decide) sealed163_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_198 : priced 163 198 2813589 :=
  sampled (by decide) (by decide) sealed163_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_199 : priced 163 199 2828101 :=
  sampled (by decide) (by decide) sealed163_0 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_200 : priced 163 200 2842608 :=
  sampled (by decide) (by decide) sealed163_0 (i:=10) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_201 : priced 163 201 2857111 :=
  sampled (by decide) (by decide) sealed163_0 (i:=11) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_202 : priced 163 202 2871610 :=
  sampled (by decide) (by decide) sealed163_0 (i:=12) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_203 : priced 163 203 2886104 :=
  sampled (by decide) (by decide) sealed163_0 (i:=13) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_204 : priced 163 204 2900593 :=
  sampled (by decide) (by decide) sealed163_0 (i:=14) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_205 : priced 163 205 2915078 :=
  sampled (by decide) (by decide) sealed163_0 (i:=15) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_206 : priced 163 206 2929559 :=
  sampled (by decide) (by decide) sealed163_0 (i:=16) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_207 : priced 163 207 2944035 :=
  sampled (by decide) (by decide) sealed163_0 (i:=17) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_210 : priced 163 210 2987435 :=
  sampled (by decide) (by decide) sealed163_0 (i:=18) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_211 : priced 163 211 3001893 :=
  sampled (by decide) (by decide) sealed163_0 (i:=19) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_212 : priced 163 212 3016347 :=
  sampled (by decide) (by decide) sealed163_0 (i:=20) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_213 : priced 163 213 3030796 :=
  sampled (by decide) (by decide) sealed163_0 (i:=21) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_214 : priced 163 214 3045240 :=
  sampled (by decide) (by decide) sealed163_0 (i:=22) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_216 : priced 163 216 3074115 :=
  sampled (by decide) (by decide) sealed163_0 (i:=23) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_218 : priced 163 218 3102971 :=
  sampled (by decide) (by decide) sealed163_0 (i:=24) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_220 : priced 163 220 3131810 :=
  sampled (by decide) (by decide) sealed163_0 (i:=25) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_224 : priced 163 224 3189432 :=
  sampled (by decide) (by decide) sealed163_0 (i:=26) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_232 : priced 163 232 3304456 :=
  sampled (by decide) (by decide) sealed163_0 (i:=27) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_236 : priced 163 236 3361858 :=
  sampled (by decide) (by decide) sealed163_0 (i:=28) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_240 : priced 163 240 3419144 :=
  sampled (by decide) (by decide) sealed163_0 (i:=29) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed163_1 : manifest 163 0xf7f3e3b9b7b3aba79f8f7f6f 12 0 2100 0x11c36478b9f9e53f7a5fb000000000000000000000000000001179ce8c1c71374bdc544000000000000000000000000000001052840c7dc8cb89f58c2000000000000000000000000000000d443d36fd9de5e17d7f4000000000000000000000000000000d1ebc37e8f6268fc2c7f000000000000000000000000000000cd3a90d58aaaed9110bf000000000000000000000000000000c3d3ecccd593da8a9214000000000000000000000000000000bf1e835f827ac9e943e1000000000000000000000000000000b5af98ce417be92cfb3c000000000000000000000000000000a2c206c80ec042cdd1370000000000000000000000000000008fc10e3023d4d9bc22260000000000000000000000000000007caf5d345e65aa227590 :=
  (join (join (join (join (certify payment57) (certify payment58)) (join (certify payment59) (certify payment60))) (join (join (certify payment61) (certify payment62)) (join (certify payment63) (certify payment64)))) (join (join (certify payment65) (certify payment66)) (certify payment67)))

theorem point163_112 : priced 163 112 1546607 :=
  sampled (by decide) (by decide) sealed163_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_128 : priced 163 128 1785089 :=
  sampled (by decide) (by decide) sealed163_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_144 : priced 163 144 2023452 :=
  sampled (by decide) (by decide) sealed163_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_160 : priced 163 160 2258771 :=
  sampled (by decide) (by decide) sealed163_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_168 : priced 163 168 2375733 :=
  sampled (by decide) (by decide) sealed163_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_172 : priced 163 172 2434656 :=
  sampled (by decide) (by decide) sealed163_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_180 : priced 163 180 2551534 :=
  sampled (by decide) (by decide) sealed163_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_184 : priced 163 184 2609870 :=
  sampled (by decide) (by decide) sealed163_1 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_186 : priced 163 186 2639012 :=
  sampled (by decide) (by decide) sealed163_1 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_228 : priced 163 228 3246873 :=
  sampled (by decide) (by decide) sealed163_1 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_244 : priced 163 244 3476325 :=
  sampled (by decide) (by decide) sealed163_1 (i:=10) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_248 : priced 163 248 3533504 :=
  sampled (by decide) (by decide) sealed163_1 (i:=11) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed163_2 : manifest 163 0x5f3f1f 3 0 2100 0x68a4f248b1f339d3612000000000000000000000000000000042b780540ade52e7761e0000000000000000000000000000001d3b71f17d4a030f235c :=
  (certify payment68)

theorem point163_32 : priced 163 32 356651 :=
  sampled (by decide) (by decide) sealed163_2 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_64 : priced 163 64 829465 :=
  sampled (by decide) (by decide) sealed163_2 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point163_96 : priced 163 96 1301004 :=
  sampled (by decide) (by decide) sealed163_2 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14FitPathCurveActive -/
section

namespace Wits.Gaussian.V14.FitPath.Curve
open Local Local.Table Local.Route
set_option maxHeartbeats 1100000
set_option Elab.async false

private theorem c98_1065_sum171 : Hot.block 171 63 0 2100 = 0x9d7d944cad8c52a81ed600000000000000000000000000000024a86490e1a7ae8d0d7500000000000000000000000000000024064d26ec8d2f114f63 :=
  Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.block171_0) Hot.block171_1) Hot.block171_2) Hot.block171_3) Hot.block171_4) Hot.block171_5) Hot.block171_6) Hot.block171_7) Hot.block171_8) Hot.block171_9) Hot.block171_10) Hot.block171_11) Hot.block171_12) Hot.block171_13

private def c98_1065_tri171 := Hot.exact_points (x:=517116) (y:=526205) (z:=2260701) (by decide) (by decide) (by decide) c98_1065_sum171 (by decide +kernel)

theorem point171_63 : ordinateRow (tableList 171) 63 = 517116 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri171.1

theorem point171_64 : ordinateRow (tableList 171) 64 = 526205 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri171.2.1

theorem point171_256 : ordinateRow (tableList 171) 256 = 2260701 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri171.2.2

private theorem c98_1065_sum164 : Hot.block 164 149 0 2100 = 0x10fc9d5ca2d1a45541cd60000000000000000000000000000009d6624dcc16473ca8dd20000000000000000000000000000009c4d9fc2448ea33ee2cb :=
  Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.block164_0) Hot.block164_1) Hot.block164_2) Hot.block164_3) Hot.block164_4) Hot.block164_5) Hot.block164_6) Hot.block164_7) Hot.block164_8) Hot.block164_9) Hot.block164_10) Hot.block164_11) Hot.block164_12) Hot.block164_13

private def c98_1065_tri164 := Hot.exact_points (x:=1979246) (y:=1993122) (z:=3441620) (by decide) (by decide) (by decide) c98_1065_sum164 (by decide +kernel)

theorem point164_149 : ordinateRow (tableList 164) 149 = 1979246 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri164.1

theorem point164_150 : ordinateRow (tableList 164) 150 = 1993122 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri164.2.1

theorem point164_256 : ordinateRow (tableList 164) 256 = 3441620 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri164.2.2

private theorem c98_1065_sum163 : Hot.block 163 208 0 2100 = 0x12566f75f15bdfbe9bf8a000000000000000000000000000000ef206570a01044ab5fd8000000000000000000000000000000edf6820dc0fbc17f7ece :=
  Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.block163_0) Hot.block163_1) Hot.block163_2) Hot.block163_3) Hot.block163_4) Hot.block163_5) Hot.block163_6) Hot.block163_7) Hot.block163_8) Hot.block163_9) Hot.block163_10) Hot.block163_11) Hot.block163_12) Hot.block163_13

private def c98_1065_tri163 := Hot.exact_points (x:=2958506) (y:=2972973) (z:=3647763) (by decide) (by decide) (by decide) c98_1065_sum163 (by decide +kernel)

theorem point163_208 : ordinateRow (tableList 163) 208 = 2958506 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri163.1

theorem point163_209 : ordinateRow (tableList 163) 209 = 2972973 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri163.2.1

theorem point163_256 : ordinateRow (tableList 163) 256 = 3647763 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri163.2.2

private theorem c98_1065_sum167 : Hot.block 167 95 0 2100 = 0xd79255debe827a67143a0000000000000000000000000000004dd87db535e6023b34190000000000000000000000000000004cf899db1b9741a35614 :=
  Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.merge (Hot.block167_0) Hot.block167_1) Hot.block167_2) Hot.block167_3) Hot.block167_4) Hot.block167_5) Hot.block167_6) Hot.block167_7) Hot.block167_8) Hot.block167_9) Hot.block167_10) Hot.block167_11) Hot.block167_12) Hot.block167_13

private def c98_1065_tri167 := Hot.exact_points (x:=1029147) (y:=1040840) (z:=2882314) (by decide) (by decide) (by decide) c98_1065_sum167 (by decide +kernel)

theorem point167_95 : ordinateRow (tableList 167) 95 = 1029147 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri167.1

theorem point167_96 : ordinateRow (tableList 167) 96 = 1040840 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri167.2.1

theorem point167_256 : ordinateRow (tableList 167) 256 = 2882314 := by
  simpa only [Nat.cast_ofNat] using c98_1065_tri167.2.2

end Wits.Gaussian.V14.FitPath.Curve
end

/- V14ChainPolarPath163 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem point163_208 : priced 163 208 2958506 := by
  rw [priced,Curve.point163_208]
  norm_num

theorem point163_209 : priced 163 209 2972973 := by
  rw [priced,Curve.point163_209]
  norm_num

theorem point163_256 : priced 163 256 3647641 := by
  rw [priced,Curve.point163_256]
  norm_num

theorem guarantee163x0 : Segment 163 0 32 :=
  secured (by decide) (by decide) (start_price 163) point163_32 (by decide)
    (Pocket.settled band163x0x0) (Pocket.settled band163x0x1)

theorem guarantee163x32 : Segment 163 32 64 :=
  secured (by decide) (by decide) point163_32 (point163_64.smaller (by decide)) (by decide)
    (Pocket.settled band163x32x0) (Pocket.settled band163x32x1)

theorem guarantee163x64 : Segment 163 64 96 :=
  secured (by decide) (by decide) point163_64 point163_96 (by decide)
    (Pocket.settled band163x64x0) (Pocket.settled band163x64x1)

theorem guarantee163x96 : Segment 163 96 112 :=
  secured (by decide) (by decide) point163_96 (point163_112.smaller (by decide)) (by decide)
    (Pocket.settled band163x96x0) (Pocket.settled band163x96x1)

theorem guarantee163x112 : Segment 163 112 128 :=
  secured (by decide) (by decide) point163_112 (point163_128.smaller (by decide)) (by decide)
    (Pocket.settled band163x112x0) (Pocket.settled band163x112x1)

theorem guarantee163x128 : Segment 163 128 144 :=
  secured (by decide) (by decide) point163_128 (point163_144.smaller (by decide)) (by decide)
    (Pocket.settled band163x128x0) (Pocket.settled band163x128x1)

theorem guarantee163x144 : Segment 163 144 160 :=
  secured (by decide) (by decide) point163_144 point163_160 (by decide)
    (Pocket.settled band163x144x0) (Pocket.settled band163x144x1)

theorem guarantee163x160 : Segment 163 160 168 :=
  secured (by decide) (by decide) (point163_160.smaller (by decide)) (point163_168.smaller (by decide)) (by decide)
    (Pocket.settled band163x160x0) (Pocket.settled band163x160x1)

theorem guarantee163x168 : Segment 163 168 172 :=
  secured (by decide) (by decide) point163_168 (point163_172.smaller (by decide)) (by decide)
    (Pocket.settled band163x168x0) (Pocket.settled band163x168x1)

theorem guarantee163x172 : Segment 163 172 174 :=
  secured (by decide) (by decide) point163_172 (point163_174.smaller (by decide)) (by decide)
    (Pocket.settled band163x172x0) (Pocket.settled band163x172x1)

theorem guarantee163x174 : Segment 163 174 176 :=
  secured (by decide) (by decide) point163_174 point163_176 (by decide)
    (Pocket.settled band163x174x0) (Pocket.settled band163x174x1)

theorem guarantee163x176 : Segment 163 176 180 :=
  secured (by decide) (by decide) (point163_176.smaller (by decide)) (point163_180.smaller (by decide)) (by decide)
    (Pocket.settled band163x176x0) (Pocket.settled band163x176x1)

theorem guarantee163x180 : Segment 163 180 184 :=
  secured (by decide) (by decide) point163_180 point163_184 (by decide)
    (Pocket.settled band163x180x0) (Pocket.settled band163x180x1)

theorem guarantee163x184 : Segment 163 184 186 :=
  secured (by decide) (by decide) point163_184 point163_186 (by decide)
    (Pocket.settled band163x184x0) (Pocket.settled band163x184x1)

theorem guarantee163x186 : Segment 163 186 188 :=
  secured (by decide) (by decide) point163_186 (point163_188.smaller (by decide)) (by decide)
    (Pocket.settled band163x186x0) (Pocket.settled band163x186x1)

theorem guarantee163x188 : Segment 163 188 190 :=
  secured (by decide) (by decide) point163_188 (point163_190.smaller (by decide)) (by decide)
    (Pocket.settled band163x188x0) (Pocket.settled band163x188x1)

theorem guarantee163x190 : Segment 163 190 192 :=
  secured (by decide) (by decide) point163_190 point163_192 (by decide)
    (Pocket.settled band163x190x0) (Pocket.settled band163x190x1)

theorem guarantee163x192 : Segment 163 192 194 :=
  secured (by decide) (by decide) point163_192 point163_194 (by decide)
    (Pocket.settled band163x192x0) (Pocket.settled band163x192x1)

theorem guarantee163x194 : Segment 163 194 196 :=
  secured (by decide) (by decide) point163_194 point163_196 (by decide)
    (Pocket.settled band163x194x0) (Pocket.settled band163x194x1)

theorem guarantee163x196 : Segment 163 196 197 :=
  secured (by decide) (by decide) point163_196 point163_197 (by decide)
    (Pocket.settled band163x196x0) (Pocket.settled band163x196x1)

theorem guarantee163x197 : Segment 163 197 198 :=
  secured (by decide) (by decide) point163_197 point163_198 (by decide)
    (Pocket.settled band163x197x0) (Pocket.settled band163x197x1)

theorem guarantee163x198 : Segment 163 198 199 :=
  secured (by decide) (by decide) point163_198 point163_199 (by decide)
    (Pocket.settled band163x198x0) (Pocket.settled band163x198x1)

theorem guarantee163x199 : Segment 163 199 200 :=
  secured (by decide) (by decide) point163_199 point163_200 (by decide)
    (Pocket.settled band163x199x0) (Pocket.settled band163x199x1)

theorem guarantee163x200 : Segment 163 200 201 :=
  secured (by decide) (by decide) point163_200 point163_201 (by decide)
    (Pocket.settled band163x200x0) (Pocket.settled band163x200x1)

theorem guarantee163x201 : Segment 163 201 202 :=
  secured (by decide) (by decide) point163_201 point163_202 (by decide)
    (Pocket.settled band163x201x0) (Pocket.settled band163x201x1)

theorem guarantee163x202 : Segment 163 202 203 :=
  secured (by decide) (by decide) point163_202 point163_203 (by decide)
    (Pocket.settled band163x202x0) (Pocket.settled band163x202x1)

theorem guarantee163x203 : Segment 163 203 204 :=
  secured (by decide) (by decide) point163_203 point163_204 (by decide)
    (Pocket.settled band163x203x0) (Pocket.settled band163x203x1)

theorem guarantee163x204 : Segment 163 204 205 :=
  secured (by decide) (by decide) point163_204 point163_205 (by decide)
    (Pocket.settled band163x204x0) (Pocket.settled band163x204x1)

theorem guarantee163x205 : Segment 163 205 206 :=
  secured (by decide) (by decide) point163_205 point163_206 (by decide)
    (Pocket.settled band163x205x0) (Pocket.settled band163x205x1)

theorem guarantee163x206 : Segment 163 206 207 :=
  secured (by decide) (by decide) point163_206 point163_207 (by decide)
    (Pocket.settled band163x206x0) (Pocket.settled band163x206x1)

theorem guarantee163x207 : Segment 163 207 208 :=
  secured (by decide) (by decide) point163_207 point163_208 (by decide)
    (Pocket.settled band163x207x0) (Pocket.settled band163x207x1)

theorem guarantee163x208 : Segment 163 208 209 :=
  secured (by decide) (by decide) point163_208 point163_209 (by decide)
    (Pocket.settled band163x208x0) (Pocket.settled band163x208x1)

theorem guarantee163x209 : Segment 163 209 210 :=
  secured (by decide) (by decide) point163_209 point163_210 (by decide)
    (Pocket.settled band163x209x0) (Pocket.settled band163x209x1)

theorem guarantee163x210 : Segment 163 210 211 :=
  secured (by decide) (by decide) point163_210 point163_211 (by decide)
    (Pocket.settled band163x210x0) (Pocket.settled band163x210x1)

theorem guarantee163x211 : Segment 163 211 212 :=
  secured (by decide) (by decide) point163_211 point163_212 (by decide)
    (Pocket.settled band163x211x0) (Pocket.settled band163x211x1)

theorem guarantee163x212 : Segment 163 212 213 :=
  secured (by decide) (by decide) point163_212 point163_213 (by decide)
    (Pocket.settled band163x212x0) (Pocket.settled band163x212x1)

theorem guarantee163x213 : Segment 163 213 214 :=
  secured (by decide) (by decide) point163_213 point163_214 (by decide)
    (Pocket.settled band163x213x0) (Pocket.settled band163x213x1)

theorem guarantee163x214 : Segment 163 214 216 :=
  secured (by decide) (by decide) point163_214 point163_216 (by decide)
    (Pocket.settled band163x214x0) (Pocket.settled band163x214x1)

theorem guarantee163x216 : Segment 163 216 218 :=
  secured (by decide) (by decide) point163_216 point163_218 (by decide)
    (Pocket.settled band163x216x0) (Pocket.settled band163x216x1)

theorem guarantee163x218 : Segment 163 218 220 :=
  secured (by decide) (by decide) (point163_218.smaller (by decide)) (point163_220.smaller (by decide)) (by decide)
    (Pocket.settled band163x218x0) (Pocket.settled band163x218x1)

theorem guarantee163x220 : Segment 163 220 224 :=
  secured (by decide) (by decide) point163_220 point163_224 (by decide)
    (Pocket.settled band163x220x0) (Pocket.settled band163x220x1)

theorem guarantee163x224 : Segment 163 224 228 :=
  secured (by decide) (by decide) (point163_224.smaller (by decide)) point163_228 (by decide)
    (Pocket.settled band163x224x0) (Pocket.settled band163x224x1)

theorem guarantee163x228 : Segment 163 228 232 :=
  secured (by decide) (by decide) point163_228 (point163_232.smaller (by decide)) (by decide)
    (Pocket.settled band163x228x0) (Pocket.settled band163x228x1)

theorem guarantee163x232 : Segment 163 232 236 :=
  secured (by decide) (by decide) point163_232 point163_236 (by decide)
    (Pocket.settled band163x232x0) (Pocket.settled band163x232x1)

theorem guarantee163x236 : Segment 163 236 240 :=
  secured (by decide) (by decide) (point163_236.smaller (by decide)) point163_240 (by decide)
    (Pocket.settled band163x236x0) (Pocket.settled band163x236x1)

theorem guarantee163x240 : Segment 163 240 244 :=
  secured (by decide) (by decide) (point163_240.smaller (by decide)) point163_244 (by decide)
    (Pocket.settled band163x240x0) (Pocket.settled band163x240x1)

theorem guarantee163x244 : Segment 163 244 248 :=
  secured (by decide) (by decide) (point163_244.smaller (by decide)) (point163_248.smaller (by decide)) (by decide)
    (Pocket.settled band163x244x0) (Pocket.settled band163x244x1)

theorem guarantee163x248 : Segment 163 248 256 :=
  secured (by decide) (by decide) point163_248 point163_256 (by decide)
    (Pocket.settled band163x248x0) (Pocket.settled band163x248x1)

theorem sweep163 : Segment 163 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee163x0 guarantee163x32) (Segment.join guarantee163x64 guarantee163x96)) (Segment.join (Segment.join guarantee163x112 guarantee163x128) (Segment.join guarantee163x144 guarantee163x160))) (Segment.join (Segment.join (Segment.join guarantee163x168 guarantee163x172) (Segment.join guarantee163x174 guarantee163x176)) (Segment.join (Segment.join guarantee163x180 guarantee163x184) (Segment.join guarantee163x186 guarantee163x188)))) (Segment.join (Segment.join (Segment.join (Segment.join guarantee163x190 guarantee163x192) (Segment.join guarantee163x194 guarantee163x196)) (Segment.join (Segment.join guarantee163x197 guarantee163x198) (Segment.join guarantee163x199 guarantee163x200))) (Segment.join (Segment.join (Segment.join guarantee163x201 guarantee163x202) (Segment.join guarantee163x203 guarantee163x204)) (Segment.join (Segment.join guarantee163x205 guarantee163x206) (Segment.join guarantee163x207 guarantee163x208))))) (Segment.join (Segment.join (Segment.join (Segment.join guarantee163x209 guarantee163x210) (Segment.join guarantee163x211 guarantee163x212)) (Segment.join (Segment.join guarantee163x213 guarantee163x214) (Segment.join guarantee163x216 guarantee163x218))) (Segment.join (Segment.join (Segment.join guarantee163x220 guarantee163x224) (Segment.join guarantee163x228 guarantee163x232)) (Segment.join (Segment.join guarantee163x236 guarantee163x240) (Segment.join guarantee163x244 guarantee163x248)))))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle164 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed164_0 : manifest 164 0xefdfbfb7b3b1afaba7a5a3a19f9e9d9c9b9a99989796939291908f8d8b87 30 0 2100 0xfec22fe840bba9a1bbda000000000000000000000000000000eda484c8d0980d588ee1000000000000000000000000000000cb27e5ad0199b1afba46000000000000000000000000000000c27b6b5f564fc0de3919000000000000000000000000000000be233baeedd13f94113e000000000000000000000000000000bbf6a89a37b95b3385b2000000000000000000000000000000b9c9c3f450052fdb4d82000000000000000000000000000000b56f07de99a141ea7a8a000000000000000000000000000000b1130b81dc9fdaa9b4a8000000000000000000000000000000aee4969cf60541996138000000000000000000000000000000acb5d3603f17ebee2393000000000000000000000000000000aa86c26ed6eed991095e000000000000000000000000000000a85764740f42888f7866000000000000000000000000000000a73f98cb0696b7c238c2000000000000000000000000000000a627ba23ccc14c847d3b000000000000000000000000000000a50fc89645f734884859000000000000000000000000000000a3f7c43aec9b7d0981dd000000000000000000000000000000a2dfad2ad4bb2eca396a000000000000000000000000000000a1c7837fafa1c4a4474a000000000000000000000000000000a0af4753cf87160dc1610000000000000000000000000000009f96f8c22b579868f50d0000000000000000000000000000009e7e97e66297e3f6a5300000000000000000000000000000009b3508b49dd7f71fa6120000000000000000000000000000009a1c5fd2384ccd2778ea0000000000000000000000000000009903a53a3cbf997e063400000000000000000000000000000097ead90c9665e7bd447c00000000000000000000000000000096d1fb69f79863a08f7a00000000000000000000000000000094a00c4c9b344aeeea36000000000000000000000000000000926dd8f806b9710289230000000000000000000000000000008e08aa460d35b002433c :=
  (join (join (join (join (join (join (certify payment139) (certify payment140)) (join (certify payment141) (certify payment142))) (join (join (certify payment143) (certify payment144)) (join (certify payment145) (certify payment146)))) (join (join (join (certify payment147) (certify payment148)) (join (certify payment149) (certify payment150))) (join (join (certify payment151) (certify payment152)) (join (certify payment153) (certify payment154))))) (join (join (join (join (certify payment155) (certify payment156)) (join (certify payment157) (certify payment158))) (join (join (certify payment159) (certify payment160)) (join (certify payment161) (certify payment162)))) (join (join (join (certify payment163) (certify payment164)) (join (certify payment165) (certify payment166))) (join (join (certify payment167) (certify payment168)) (join (certify payment169) (certify payment170)))))) (join (join (join (join (join (certify payment171) (certify payment172)) (join (certify payment173) (certify payment174))) (join (join (certify payment175) (certify payment176)) (join (certify payment177) (certify payment178)))) (join (join (join (certify payment179) (certify payment180)) (join (certify payment181) (certify payment182))) (join (join (certify payment183) (certify payment184)) (join (certify payment185) (certify payment186))))) (join (join (join (certify payment187) (certify payment188)) (join (certify payment189) (certify payment190))) (join (join (certify payment191) (certify payment192)) (join (certify payment193) (certify payment194))))))

theorem point164_136 : priced 164 136 1798532 :=
  sampled (by decide) (by decide) sealed164_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_140 : priced 164 140 1854187 :=
  sampled (by decide) (by decide) sealed164_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_142 : priced 164 142 1882020 :=
  sampled (by decide) (by decide) sealed164_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_144 : priced 164 144 1909816 :=
  sampled (by decide) (by decide) sealed164_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_145 : priced 164 145 1923709 :=
  sampled (by decide) (by decide) sealed164_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_146 : priced 164 146 1937598 :=
  sampled (by decide) (by decide) sealed164_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_147 : priced 164 147 1951484 :=
  sampled (by decide) (by decide) sealed164_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_148 : priced 164 148 1965367 :=
  sampled (by decide) (by decide) sealed164_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_151 : priced 164 151 2006994 :=
  sampled (by decide) (by decide) sealed164_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_152 : priced 164 152 2020863 :=
  sampled (by decide) (by decide) sealed164_0 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_153 : priced 164 153 2034728 :=
  sampled (by decide) (by decide) sealed164_0 (i:=10) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_154 : priced 164 154 2048590 :=
  sampled (by decide) (by decide) sealed164_0 (i:=11) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_155 : priced 164 155 2062448 :=
  sampled (by decide) (by decide) sealed164_0 (i:=12) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_156 : priced 164 156 2076302 :=
  sampled (by decide) (by decide) sealed164_0 (i:=13) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_157 : priced 164 157 2090153 :=
  sampled (by decide) (by decide) sealed164_0 (i:=14) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_158 : priced 164 158 2104000 :=
  sampled (by decide) (by decide) sealed164_0 (i:=15) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_159 : priced 164 159 2117844 :=
  sampled (by decide) (by decide) sealed164_0 (i:=16) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_160 : priced 164 160 2131684 :=
  sampled (by decide) (by decide) sealed164_0 (i:=17) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_162 : priced 164 162 2159352 :=
  sampled (by decide) (by decide) sealed164_0 (i:=18) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_164 : priced 164 164 2186978 :=
  sampled (by decide) (by decide) sealed164_0 (i:=19) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_166 : priced 164 166 2214616 :=
  sampled (by decide) (by decide) sealed164_0 (i:=20) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_168 : priced 164 168 2242269 :=
  sampled (by decide) (by decide) sealed164_0 (i:=21) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_172 : priced 164 172 2297470 :=
  sampled (by decide) (by decide) sealed164_0 (i:=22) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_176 : priced 164 176 2352610 :=
  sampled (by decide) (by decide) sealed164_0 (i:=23) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_178 : priced 164 178 2380125 :=
  sampled (by decide) (by decide) sealed164_0 (i:=24) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_180 : priced 164 180 2407687 :=
  sampled (by decide) (by decide) sealed164_0 (i:=25) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_184 : priced 164 184 2462700 :=
  sampled (by decide) (by decide) sealed164_0 (i:=26) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_192 : priced 164 192 2572535 :=
  sampled (by decide) (by decide) sealed164_0 (i:=27) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_224 : priced 164 224 3009236 :=
  sampled (by decide) (by decide) sealed164_0 (i:=28) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_240 : priced 164 240 3225973 :=
  sampled (by decide) (by decide) sealed164_0 (i:=29) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed164_1 : manifest 164 0xcfc7837f6f5f3f 7 0 2100 0xdc6d68f38d26e2a93cd5000000000000000000000000000000d3cbac96f83348d0f55800000000000000000000000000000089a0400cbef2a71846ca000000000000000000000000000000853929c40abf62828f6b00000000000000000000000000000073942639e3772c0d43f300000000000000000000000000000061e46862a5505b8c7c930000000000000000000000000000003e8065a2be520659d27c :=
  (join (join (join (certify payment195) (certify payment196)) (join (certify payment197) (certify payment198))) (join (join (certify payment199) (certify payment200)) (certify payment201)))

theorem point164_64 : priced 164 64 789556 :=
  sampled (by decide) (by decide) sealed164_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_96 : priced 164 96 1236580 :=
  sampled (by decide) (by decide) sealed164_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_112 : priced 164 112 1463557 :=
  sampled (by decide) (by decide) sealed164_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_128 : priced 164 128 1686988 :=
  sampled (by decide) (by decide) sealed164_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_132 : priced 164 132 1742674 :=
  sampled (by decide) (by decide) sealed164_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_200 : priced 164 200 2681838 :=
  sampled (by decide) (by decide) sealed164_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point164_208 : priced 164 208 2790290 :=
  sampled (by decide) (by decide) sealed164_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed164_2 : manifest 164 0x1f 1 0 2100 0x1acc3653ec9340d2c782 :=
  (certify payment202)

theorem point164_32 : priced 164 32 339335 :=
  sampled (by decide) (by decide) sealed164_2 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath164 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem point164_149 : priced 164 149 1979246 := by
  rw [priced,Curve.point164_149]
  norm_num

theorem point164_150 : priced 164 150 1993122 := by
  rw [priced,Curve.point164_150]
  norm_num

theorem point164_256 : priced 164 256 3438894 := by
  rw [priced,Curve.point164_256]
  norm_num

theorem guarantee164x0 : Segment 164 0 32 :=
  secured (by decide) (by decide) (start_price 164) point164_32 (by decide)
    (Pocket.settled band164x0x0) (Pocket.settled band164x0x1)

theorem guarantee164x32 : Segment 164 32 64 :=
  secured (by decide) (by decide) point164_32 (point164_64.smaller (by decide)) (by decide)
    (Pocket.settled band164x32x0) (Pocket.settled band164x32x1)

theorem guarantee164x64 : Segment 164 64 96 :=
  secured (by decide) (by decide) point164_64 point164_96 (by decide)
    (Pocket.settled band164x64x0) (Pocket.settled band164x64x1)

theorem guarantee164x96 : Segment 164 96 112 :=
  secured (by decide) (by decide) (point164_96.smaller (by decide)) (point164_112.smaller (by decide)) (by decide)
    (Pocket.settled band164x96x0) (Pocket.settled band164x96x1)

theorem guarantee164x112 : Segment 164 112 128 :=
  secured (by decide) (by decide) point164_112 point164_128 (by decide)
    (Pocket.settled band164x112x0) (Pocket.settled band164x112x1)

theorem guarantee164x128 : Segment 164 128 132 :=
  secured (by decide) (by decide) (point164_128.smaller (by decide)) (point164_132.smaller (by decide)) (by decide)
    (Pocket.settled band164x128x0) (Pocket.settled band164x128x1)

theorem guarantee164x132 : Segment 164 132 136 :=
  secured (by decide) (by decide) point164_132 (point164_136.smaller (by decide)) (by decide)
    (Pocket.settled band164x132x0) (Pocket.settled band164x132x1)

theorem guarantee164x136 : Segment 164 136 140 :=
  secured (by decide) (by decide) point164_136 point164_140 (by decide)
    (Pocket.settled band164x136x0) (Pocket.settled band164x136x1)

theorem guarantee164x140 : Segment 164 140 142 :=
  secured (by decide) (by decide) (point164_140.smaller (by decide)) (point164_142.smaller (by decide)) (by decide)
    (Pocket.settled band164x140x0) (Pocket.settled band164x140x1)

theorem guarantee164x142 : Segment 164 142 144 :=
  secured (by decide) (by decide) point164_142 point164_144 (by decide)
    (Pocket.settled band164x142x0) (Pocket.settled band164x142x1)

theorem guarantee164x144 : Segment 164 144 145 :=
  secured (by decide) (by decide) (point164_144.smaller (by decide)) (point164_145.smaller (by decide)) (by decide)
    (Pocket.settled band164x144x0) (Pocket.settled band164x144x1)

theorem guarantee164x145 : Segment 164 145 146 :=
  secured (by decide) (by decide) point164_145 point164_146 (by decide)
    (Pocket.settled band164x145x0) (Pocket.settled band164x145x1)

theorem guarantee164x146 : Segment 164 146 147 :=
  secured (by decide) (by decide) point164_146 point164_147 (by decide)
    (Pocket.settled band164x146x0) (Pocket.settled band164x146x1)

theorem guarantee164x147 : Segment 164 147 148 :=
  secured (by decide) (by decide) point164_147 point164_148 (by decide)
    (Pocket.settled band164x147x0) (Pocket.settled band164x147x1)

theorem guarantee164x148 : Segment 164 148 149 :=
  secured (by decide) (by decide) point164_148 point164_149 (by decide)
    (Pocket.settled band164x148x0) (Pocket.settled band164x148x1)

theorem guarantee164x149 : Segment 164 149 150 :=
  secured (by decide) (by decide) point164_149 point164_150 (by decide)
    (Pocket.settled band164x149x0) (Pocket.settled band164x149x1)

theorem guarantee164x150 : Segment 164 150 151 :=
  secured (by decide) (by decide) point164_150 point164_151 (by decide)
    (Pocket.settled band164x150x0) (Pocket.settled band164x150x1)

theorem guarantee164x151 : Segment 164 151 152 :=
  secured (by decide) (by decide) point164_151 point164_152 (by decide)
    (Pocket.settled band164x151x0) (Pocket.settled band164x151x1)

theorem guarantee164x152 : Segment 164 152 153 :=
  secured (by decide) (by decide) point164_152 point164_153 (by decide)
    (Pocket.settled band164x152x0) (Pocket.settled band164x152x1)

theorem guarantee164x153 : Segment 164 153 154 :=
  secured (by decide) (by decide) point164_153 point164_154 (by decide)
    (Pocket.settled band164x153x0) (Pocket.settled band164x153x1)

theorem guarantee164x154 : Segment 164 154 155 :=
  secured (by decide) (by decide) point164_154 point164_155 (by decide)
    (Pocket.settled band164x154x0) (Pocket.settled band164x154x1)

theorem guarantee164x155 : Segment 164 155 156 :=
  secured (by decide) (by decide) point164_155 point164_156 (by decide)
    (Pocket.settled band164x155x0) (Pocket.settled band164x155x1)

theorem guarantee164x156 : Segment 164 156 157 :=
  secured (by decide) (by decide) point164_156 point164_157 (by decide)
    (Pocket.settled band164x156x0) (Pocket.settled band164x156x1)

theorem guarantee164x157 : Segment 164 157 158 :=
  secured (by decide) (by decide) point164_157 point164_158 (by decide)
    (Pocket.settled band164x157x0) (Pocket.settled band164x157x1)

theorem guarantee164x158 : Segment 164 158 159 :=
  secured (by decide) (by decide) point164_158 point164_159 (by decide)
    (Pocket.settled band164x158x0) (Pocket.settled band164x158x1)

theorem guarantee164x159 : Segment 164 159 160 :=
  secured (by decide) (by decide) (point164_159.smaller (by decide)) (point164_160.smaller (by decide)) (by decide)
    (Pocket.settled band164x159x0) (Pocket.settled band164x159x1)

theorem guarantee164x160 : Segment 164 160 162 :=
  secured (by decide) (by decide) point164_160 point164_162 (by decide)
    (Pocket.settled band164x160x0) (Pocket.settled band164x160x1)

theorem guarantee164x162 : Segment 164 162 164 :=
  secured (by decide) (by decide) (point164_162.smaller (by decide)) point164_164 (by decide)
    (Pocket.settled band164x162x0) (Pocket.settled band164x162x1)

theorem guarantee164x164 : Segment 164 164 166 :=
  secured (by decide) (by decide) point164_164 point164_166 (by decide)
    (Pocket.settled band164x164x0) (Pocket.settled band164x164x1)

theorem guarantee164x166 : Segment 164 166 168 :=
  secured (by decide) (by decide) (point164_166.smaller (by decide)) (point164_168.smaller (by decide)) (by decide)
    (Pocket.settled band164x166x0) (Pocket.settled band164x166x1)

theorem guarantee164x168 : Segment 164 168 172 :=
  secured (by decide) (by decide) point164_168 point164_172 (by decide)
    (Pocket.settled band164x168x0) (Pocket.settled band164x168x1)

theorem guarantee164x172 : Segment 164 172 176 :=
  secured (by decide) (by decide) point164_172 point164_176 (by decide)
    (Pocket.settled band164x172x0) (Pocket.settled band164x172x1)

theorem guarantee164x176 : Segment 164 176 178 :=
  secured (by decide) (by decide) (point164_176.smaller (by decide)) point164_178 (by decide)
    (Pocket.settled band164x176x0) (Pocket.settled band164x176x1)

theorem guarantee164x178 : Segment 164 178 180 :=
  secured (by decide) (by decide) (point164_178.smaller (by decide)) (point164_180.smaller (by decide)) (by decide)
    (Pocket.settled band164x178x0) (Pocket.settled band164x178x1)

theorem guarantee164x180 : Segment 164 180 184 :=
  secured (by decide) (by decide) point164_180 point164_184 (by decide)
    (Pocket.settled band164x180x0) (Pocket.settled band164x180x1)

theorem guarantee164x184 : Segment 164 184 192 :=
  secured (by decide) (by decide) point164_184 point164_192 (by decide)
    (Pocket.settled band164x184x0) (Pocket.settled band164x184x1)

theorem guarantee164x192 : Segment 164 192 200 :=
  secured (by decide) (by decide) (point164_192.smaller (by decide)) point164_200 (by decide)
    (Pocket.settled band164x192x0) (Pocket.settled band164x192x1)

theorem guarantee164x200 : Segment 164 200 208 :=
  secured (by decide) (by decide) (point164_200.smaller (by decide)) point164_208 (by decide)
    (Pocket.settled band164x200x0) (Pocket.settled band164x200x1)

theorem guarantee164x208 : Segment 164 208 224 :=
  secured (by decide) (by decide) point164_208 (point164_224.smaller (by decide)) (by decide)
    (Pocket.settled band164x208x0) (Pocket.settled band164x208x1)

theorem guarantee164x224 : Segment 164 224 240 :=
  secured (by decide) (by decide) point164_224 point164_240 (by decide)
    (Pocket.settled band164x224x0) (Pocket.settled band164x224x1)

theorem guarantee164x240 : Segment 164 240 256 :=
  secured (by decide) (by decide) (point164_240.smaller (by decide)) point164_256 (by decide)
    (Pocket.settled band164x240x0) (Pocket.settled band164x240x1)

theorem sweep164 : Segment 164 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee164x0 guarantee164x32) (Segment.join guarantee164x64 guarantee164x96)) (Segment.join (Segment.join guarantee164x112 guarantee164x128) (Segment.join guarantee164x132 guarantee164x136))) (Segment.join (Segment.join (Segment.join guarantee164x140 guarantee164x142) (Segment.join guarantee164x144 guarantee164x145)) (Segment.join (Segment.join guarantee164x146 guarantee164x147) (Segment.join guarantee164x148 guarantee164x149)))) (Segment.join (Segment.join (Segment.join (Segment.join guarantee164x150 guarantee164x151) (Segment.join guarantee164x152 guarantee164x153)) (Segment.join (Segment.join guarantee164x154 guarantee164x155) (Segment.join guarantee164x156 guarantee164x157))) (Segment.join (Segment.join (Segment.join guarantee164x158 guarantee164x159) (Segment.join guarantee164x160 guarantee164x162)) (Segment.join (Segment.join guarantee164x164 guarantee164x166) (Segment.join guarantee164x168 guarantee164x172))))) (Segment.join (Segment.join (Segment.join (Segment.join guarantee164x176 guarantee164x178) (Segment.join guarantee164x180 guarantee164x184)) (Segment.join (Segment.join guarantee164x192 guarantee164x200) (Segment.join guarantee164x208 guarantee164x224))) guarantee164x240))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle165 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed165_0 : manifest 165 0x978f8783817f7b77736f 10 0 2100 0x93ceabfc2c62b35545c50000000000000000000000000000008bb1533e5ce1c1e0850700000000000000000000000000000083901d3fd3ef5b4e5e970000000000000000000000000000007f7e256a2fbee01753880000000000000000000000000000007d74d6b4e4403e2db9330000000000000000000000000000007b6b52a8775ca78663170000000000000000000000000000007757b086a4526152b19500000000000000000000000000000073434bc3486a777c9f510000000000000000000000000000006f2e3272ecec5f2fe5180000000000000000000000000000006b187428cc02094dfd4d :=
  (join (join (join (join (certify payment203) (certify payment204)) (join (certify payment205) (certify payment206))) (join (join (certify payment207) (certify payment208)) (join (certify payment209) (certify payment210)))) (join (certify payment211) (certify payment212)))

theorem point165_112 : priced 165 112 1380862 :=
  sampled (by decide) (by decide) sealed165_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_116 : priced 165 116 1433532 :=
  sampled (by decide) (by decide) sealed165_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_120 : priced 165 120 1486170 :=
  sampled (by decide) (by decide) sealed165_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_124 : priced 165 124 1538927 :=
  sampled (by decide) (by decide) sealed165_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_128 : priced 165 128 1591496 :=
  sampled (by decide) (by decide) sealed165_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_130 : priced 165 130 1617875 :=
  sampled (by decide) (by decide) sealed165_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_132 : priced 165 132 1644136 :=
  sampled (by decide) (by decide) sealed165_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_136 : priced 165 136 1696624 :=
  sampled (by decide) (by decide) sealed165_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_144 : priced 165 144 1801465 :=
  sampled (by decide) (by decide) sealed165_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_152 : priced 165 152 1905389 :=
  sampled (by decide) (by decide) sealed165_0 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed165_1 : manifest 165 0xffdfbfaf9f675f4f3f1f 10 0 2100 0xfb77e64f3417a7d15936000000000000000000000000000000dbe0e59c7484406e4091000000000000000000000000000000bbfab2f65a4efdc4910c000000000000000000000000000000abeac924870063879a6e0000000000000000000000000000009bc89997e5a64318592900000000000000000000000000000062d79bc17534358853250000000000000000000000000000005aaa78d2df71bb292df90000000000000000000000000000004a4e90792689990e2ade00000000000000000000000000000039f89f8f529708f61bca00000000000000000000000000000019b2fb34e3002cbf02ab :=
  (join (join (certify payment213) (certify payment214)) (certify payment215))

theorem point165_32 : priced 165 32 326541 :=
  sampled (by decide) (by decide) sealed165_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_64 : priced 165 64 735736 :=
  sampled (by decide) (by decide) sealed165_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_80 : priced 165 80 954536 :=
  sampled (by decide) (by decide) sealed165_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_96 : priced 165 96 1167313 :=
  sampled (by decide) (by decide) sealed165_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_104 : priced 165 104 1274661 :=
  sampled (by decide) (by decide) sealed165_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_160 : priced 165 160 2008972 :=
  sampled (by decide) (by decide) sealed165_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_176 : priced 165 176 2215978 :=
  sampled (by decide) (by decide) sealed165_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_192 : priced 165 192 2423013 :=
  sampled (by decide) (by decide) sealed165_1 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_224 : priced 165 224 2834182 :=
  sampled (by decide) (by decide) sealed165_1 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point165_256 : priced 165 256 3241367 :=
  sampled (by decide) (by decide) sealed165_1 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath165 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee165x0 : Segment 165 0 32 :=
  secured (by decide) (by decide) (start_price 165) (point165_32.smaller (by decide)) (by decide)
    (Pocket.settled band165x0x0) (Pocket.settled band165x0x1)

theorem guarantee165x32 : Segment 165 32 64 :=
  secured (by decide) (by decide) point165_32 point165_64 (by decide)
    (Pocket.settled band165x32x0) (Pocket.settled band165x32x1)

theorem guarantee165x64 : Segment 165 64 80 :=
  secured (by decide) (by decide) point165_64 (point165_80.smaller (by decide)) (by decide)
    (Pocket.settled band165x64x0) (Pocket.settled band165x64x1)

theorem guarantee165x80 : Segment 165 80 96 :=
  secured (by decide) (by decide) point165_80 (point165_96.smaller (by decide)) (by decide)
    (Pocket.settled band165x80x0) (Pocket.settled band165x80x1)

theorem guarantee165x96 : Segment 165 96 104 :=
  secured (by decide) (by decide) point165_96 (point165_104.smaller (by decide)) (by decide)
    (Pocket.settled band165x96x0) (Pocket.settled band165x96x1)

theorem guarantee165x104 : Segment 165 104 112 :=
  secured (by decide) (by decide) point165_104 (point165_112.smaller (by decide)) (by decide)
    (Pocket.settled band165x104x0) (Pocket.settled band165x104x1)

theorem guarantee165x112 : Segment 165 112 116 :=
  secured (by decide) (by decide) point165_112 point165_116 (by decide)
    (Pocket.settled band165x112x0) (Pocket.settled band165x112x1)

theorem guarantee165x116 : Segment 165 116 120 :=
  secured (by decide) (by decide) point165_116 point165_120 (by decide)
    (Pocket.settled band165x116x0) (Pocket.settled band165x116x1)

theorem guarantee165x120 : Segment 165 120 124 :=
  secured (by decide) (by decide) point165_120 (point165_124.smaller (by decide)) (by decide)
    (Pocket.settled band165x120x0) (Pocket.settled band165x120x1)

theorem guarantee165x124 : Segment 165 124 128 :=
  secured (by decide) (by decide) point165_124 point165_128 (by decide)
    (Pocket.settled band165x124x0) (Pocket.settled band165x124x1)

theorem guarantee165x128 : Segment 165 128 130 :=
  secured (by decide) (by decide) point165_128 (point165_130.smaller (by decide)) (by decide)
    (Pocket.settled band165x128x0) (Pocket.settled band165x128x1)

theorem guarantee165x130 : Segment 165 130 132 :=
  secured (by decide) (by decide) point165_130 point165_132 (by decide)
    (Pocket.settled band165x130x0) (Pocket.settled band165x130x1)

theorem guarantee165x132 : Segment 165 132 136 :=
  secured (by decide) (by decide) (point165_132.smaller (by decide)) (point165_136.smaller (by decide)) (by decide)
    (Pocket.settled band165x132x0) (Pocket.settled band165x132x1)

theorem guarantee165x136 : Segment 165 136 144 :=
  secured (by decide) (by decide) point165_136 point165_144 (by decide)
    (Pocket.settled band165x136x0) (Pocket.settled band165x136x1)

theorem guarantee165x144 : Segment 165 144 152 :=
  secured (by decide) (by decide) (point165_144.smaller (by decide)) point165_152 (by decide)
    (Pocket.settled band165x144x0) (Pocket.settled band165x144x1)

theorem guarantee165x152 : Segment 165 152 160 :=
  secured (by decide) (by decide) (point165_152.smaller (by decide)) point165_160 (by decide)
    (Pocket.settled band165x152x0) (Pocket.settled band165x152x1)

theorem guarantee165x160 : Segment 165 160 176 :=
  secured (by decide) (by decide) (point165_160.smaller (by decide)) point165_176 (by decide)
    (Pocket.settled band165x160x0) (Pocket.settled band165x160x1)

theorem guarantee165x176 : Segment 165 176 192 :=
  secured (by decide) (by decide) point165_176 point165_192 (by decide)
    (Pocket.settled band165x176x0) (Pocket.settled band165x176x1)

theorem guarantee165x192 : Segment 165 192 224 :=
  secured (by decide) (by decide) point165_192 point165_224 (by decide)
    (Pocket.settled band165x192x0) (Pocket.settled band165x192x1)

theorem guarantee165x224 : Segment 165 224 256 :=
  secured (by decide) (by decide) point165_224 point165_256 (by decide)
    (Pocket.settled band165x224x0) (Pocket.settled band165x224x1)

theorem sweep165 : Segment 165 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee165x0 guarantee165x32) (Segment.join guarantee165x64 guarantee165x80)) (Segment.join (Segment.join guarantee165x96 guarantee165x104) (Segment.join guarantee165x112 guarantee165x116))) (Segment.join (Segment.join (Segment.join guarantee165x120 guarantee165x124) (Segment.join guarantee165x128 guarantee165x130)) (Segment.join (Segment.join guarantee165x132 guarantee165x136) (Segment.join guarantee165x144 guarantee165x152)))) (Segment.join (Segment.join guarantee165x160 guarantee165x176) (Segment.join guarantee165x192 guarantee165x224)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle166 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed166_0 : manifest 166 0xffbf9f8f7f77736f6b67635f4f3f1f 15 0 2100 0xe8f130f51df03a53b830000000000000000000000000000000ae23efb9da18f8d344b6000000000000000000000000000000905455821ed1afa313a50000000000000000000000000000008154cd94fb232910214d0000000000000000000000000000007247794597a970207eaf0000000000000000000000000000006abc5b4c97268bae33ed00000000000000000000000000000066f5d972438751ec2d72000000000000000000000000000000632ec92cec5be05fe6670000000000000000000000000000005f673b150d1f9013cf0c0000000000000000000000000000005b9f4194fd7db5f9470d00000000000000000000000000000057d6f125f6526f05ceb5000000000000000000000000000000540e6097f15a5e18cdb400000000000000000000000000000044ebcbf70aa18a66c25f00000000000000000000000000000035cfe522d9969a82ca6100000000000000000000000000000017fa657f58bb13b6d130 :=
  (join (join (join (certify payment216) (certify payment217)) (join (certify payment218) (certify payment219))) (join (join (certify payment220) (certify payment221)) (join (certify payment222) (certify payment223))))

theorem point166_32 : priced 166 32 313487 :=
  sampled (by decide) (by decide) sealed166_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_64 : priced 166 64 703327 :=
  sampled (by decide) (by decide) sealed166_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_80 : priced 166 80 904968 :=
  sampled (by decide) (by decide) sealed166_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_96 : priced 166 96 1103698 :=
  sampled (by decide) (by decide) sealed166_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_100 : priced 166 100 1153493 :=
  sampled (by decide) (by decide) sealed166_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_104 : priced 166 104 1203164 :=
  sampled (by decide) (by decide) sealed166_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_108 : priced 166 108 1252817 :=
  sampled (by decide) (by decide) sealed166_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_112 : priced 166 112 1302449 :=
  sampled (by decide) (by decide) sealed166_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_116 : priced 166 116 1352056 :=
  sampled (by decide) (by decide) sealed166_0 (i:=8) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_120 : priced 166 120 1401189 :=
  sampled (by decide) (by decide) sealed166_0 (i:=9) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_128 : priced 166 128 1499614 :=
  sampled (by decide) (by decide) sealed166_0 (i:=10) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_144 : priced 166 144 1697130 :=
  sampled (by decide) (by decide) sealed166_0 (i:=11) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_160 : priced 166 160 1890615 :=
  sampled (by decide) (by decide) sealed166_0 (i:=12) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_192 : priced 166 192 2283883 :=
  sampled (by decide) (by decide) sealed166_0 (i:=13) (by decide) (by decide +kernel) (by decide +kernel)

theorem point166_256 : priced 166 256 3055073 :=
  sampled (by decide) (by decide) sealed166_0 (i:=14) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath166 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee166x0 : Segment 166 0 32 :=
  secured (by decide) (by decide) (start_price 166) (point166_32.smaller (by decide)) (by decide)
    (Pocket.settled band166x0x0) (Pocket.settled band166x0x1)

theorem guarantee166x32 : Segment 166 32 64 :=
  secured (by decide) (by decide) point166_32 point166_64 (by decide)
    (Pocket.settled band166x32x0) (Pocket.settled band166x32x1)

theorem guarantee166x64 : Segment 166 64 80 :=
  secured (by decide) (by decide) (point166_64.smaller (by decide)) (point166_80.smaller (by decide)) (by decide)
    (Pocket.settled band166x64x0) (Pocket.settled band166x64x1)

theorem guarantee166x80 : Segment 166 80 96 :=
  secured (by decide) (by decide) point166_80 point166_96 (by decide)
    (Pocket.settled band166x80x0) (Pocket.settled band166x80x1)

theorem guarantee166x96 : Segment 166 96 100 :=
  secured (by decide) (by decide) (point166_96.smaller (by decide)) (point166_100.smaller (by decide)) (by decide)
    (Pocket.settled band166x96x0) (Pocket.settled band166x96x1)

theorem guarantee166x100 : Segment 166 100 104 :=
  secured (by decide) (by decide) point166_100 point166_104 (by decide)
    (Pocket.settled band166x100x0) (Pocket.settled band166x100x1)

theorem guarantee166x104 : Segment 166 104 108 :=
  secured (by decide) (by decide) point166_104 point166_108 (by decide)
    (Pocket.settled band166x104x0) (Pocket.settled band166x104x1)

theorem guarantee166x108 : Segment 166 108 112 :=
  secured (by decide) (by decide) (point166_108.smaller (by decide)) (point166_112.smaller (by decide)) (by decide)
    (Pocket.settled band166x108x0) (Pocket.settled band166x108x1)

theorem guarantee166x112 : Segment 166 112 116 :=
  secured (by decide) (by decide) point166_112 point166_116 (by decide)
    (Pocket.settled band166x112x0) (Pocket.settled band166x112x1)

theorem guarantee166x116 : Segment 166 116 120 :=
  secured (by decide) (by decide) (point166_116.smaller (by decide)) point166_120 (by decide)
    (Pocket.settled band166x116x0) (Pocket.settled band166x116x1)

theorem guarantee166x120 : Segment 166 120 128 :=
  secured (by decide) (by decide) (point166_120.smaller (by decide)) point166_128 (by decide)
    (Pocket.settled band166x120x0) (Pocket.settled band166x120x1)

theorem guarantee166x128 : Segment 166 128 144 :=
  secured (by decide) (by decide) point166_128 point166_144 (by decide)
    (Pocket.settled band166x128x0) (Pocket.settled band166x128x1)

theorem guarantee166x144 : Segment 166 144 160 :=
  secured (by decide) (by decide) (point166_144.smaller (by decide)) point166_160 (by decide)
    (Pocket.settled band166x144x0) (Pocket.settled band166x144x1)

theorem guarantee166x160 : Segment 166 160 192 :=
  secured (by decide) (by decide) (point166_160.smaller (by decide)) (point166_192.smaller (by decide)) (by decide)
    (Pocket.settled band166x160x0) (Pocket.settled band166x160x1)

theorem guarantee166x192 : Segment 166 192 256 :=
  secured (by decide) (by decide) point166_192 point166_256 (by decide)
    (Pocket.settled band166x192x0) (Pocket.settled band166x192x1)

theorem sweep166 : Segment 166 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee166x0 guarantee166x32) (Segment.join guarantee166x64 guarantee166x80)) (Segment.join (Segment.join guarantee166x96 guarantee166x100) (Segment.join guarantee166x104 guarantee166x108))) (Segment.join (Segment.join (Segment.join guarantee166x112 guarantee166x116) (Segment.join guarantee166x120 guarantee166x128)) (Segment.join (Segment.join guarantee166x144 guarantee166x160) guarantee166x192)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle167 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed167_0 : manifest 167 0x656361605d5c5b 7 0 2100 0x5317a6dab0cddddd23590000000000000000000000000000005157f9bec32a8f39d6830000000000000000000000000000004f984060877281be55fc0000000000000000000000000000004eb86003831d5f5c14390000000000000000000000000000004c18b4dd9a821797a8000000000000000000000000000000004b38cf281e2cc1fb66b40000000000000000000000000000004a58e9293349573da3fe :=
  (join (join (join (join (join (certify payment224) (certify payment225)) (join (certify payment226) (certify payment227))) (join (join (certify payment228) (certify payment229)) (join (certify payment230) (certify payment231)))) (join (join (join (certify payment232) (certify payment233)) (join (certify payment234) (certify payment235))) (join (join (certify payment236) (certify payment237)) (join (certify payment238) (certify payment239))))) (join (join (join (join (certify payment240) (certify payment241)) (join (certify payment242) (certify payment243))) (join (join (certify payment244) (certify payment245)) (join (certify payment246) (certify payment247)))) (certify payment248)))

theorem point167_92 : priced 167 92 994030 :=
  sampled (by decide) (by decide) sealed167_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_93 : priced 167 93 1005745 :=
  sampled (by decide) (by decide) sealed167_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_94 : priced 167 94 1017453 :=
  sampled (by decide) (by decide) sealed167_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_97 : priced 167 97 1052533 :=
  sampled (by decide) (by decide) sealed167_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_98 : priced 167 98 1064226 :=
  sampled (by decide) (by decide) sealed167_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_100 : priced 167 100 1087610 :=
  sampled (by decide) (by decide) sealed167_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_102 : priced 167 102 1110917 :=
  sampled (by decide) (by decide) sealed167_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed167_1 : manifest 167 0x9f7f6f67574f3f 7 0 2100 0x858ea3866c84a02cdab900000000000000000000000000000069c5060204647072fdd10000000000000000000000000000005bcff0b7d6d13b65516a00000000000000000000000000000054d2a531dedb45a2b98600000000000000000000000000000046d57e5445f2cf4bd22a0000000000000000000000000000003fd745350908d830974200000000000000000000000000000031e16c5f0b8660b510a6 :=
  (join (join (certify payment249) (certify payment250)) (join (certify payment251) (certify payment252)))

theorem point167_64 : priced 167 64 665341 :=
  sampled (by decide) (by decide) sealed167_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_80 : priced 167 80 852636 :=
  sampled (by decide) (by decide) sealed167_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_88 : priced 167 88 947090 :=
  sampled (by decide) (by decide) sealed167_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_104 : priced 167 104 1134129 :=
  sampled (by decide) (by decide) sealed167_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_112 : priced 167 112 1227582 :=
  sampled (by decide) (by decide) sealed167_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_128 : priced 167 128 1412597 :=
  sampled (by decide) (by decide) sealed167_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_160 : priced 167 160 1777015 :=
  sampled (by decide) (by decide) sealed167_1 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed167_2 : manifest 167 0xbf2f1f 3 0 2100 0x9f8f812b7b739f26925100000000000000000000000000000023ae8dbb94e2285f82bf000000000000000000000000000000162362abcff03334686b :=
  (certify payment253)

theorem point167_32 : priced 167 32 290230 :=
  sampled (by decide) (by decide) sealed167_2 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_48 : priced 167 48 473677 :=
  sampled (by decide) (by decide) sealed167_2 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point167_192 : priced 167 192 2133415 :=
  sampled (by decide) (by decide) sealed167_2 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath167 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem point167_95 : priced 167 95 1029147 := by
  rw [priced,Curve.point167_95]
  norm_num

theorem point167_96 : priced 167 96 1040840 := by
  rw [priced,Curve.point167_96]
  norm_num

theorem point167_256 : priced 167 256 2853562 := by
  rw [priced,Curve.point167_256]
  norm_num

theorem guarantee167x0 : Segment 167 0 32 :=
  secured (by decide) (by decide) (start_price 167) point167_32 (by decide)
    (Pocket.settled band167x0x0) (Pocket.settled band167x0x1)

theorem guarantee167x32 : Segment 167 32 48 :=
  secured (by decide) (by decide) point167_32 (point167_48.smaller (by decide)) (by decide)
    (Pocket.settled band167x32x0) (Pocket.settled band167x32x1)

theorem guarantee167x48 : Segment 167 48 64 :=
  secured (by decide) (by decide) point167_48 (point167_64.smaller (by decide)) (by decide)
    (Pocket.settled band167x48x0) (Pocket.settled band167x48x1)

theorem guarantee167x64 : Segment 167 64 80 :=
  secured (by decide) (by decide) point167_64 (point167_80.smaller (by decide)) (by decide)
    (Pocket.settled band167x64x0) (Pocket.settled band167x64x1)

theorem guarantee167x80 : Segment 167 80 88 :=
  secured (by decide) (by decide) point167_80 (point167_88.smaller (by decide)) (by decide)
    (Pocket.settled band167x80x0) (Pocket.settled band167x80x1)

theorem guarantee167x88 : Segment 167 88 92 :=
  secured (by decide) (by decide) point167_88 (point167_92.smaller (by decide)) (by decide)
    (Pocket.settled band167x88x0) (Pocket.settled band167x88x1)

theorem guarantee167x92 : Segment 167 92 93 :=
  secured (by decide) (by decide) point167_92 (point167_93.smaller (by decide)) (by decide)
    (Pocket.settled band167x92x0) (Pocket.settled band167x92x1)

theorem guarantee167x93 : Segment 167 93 94 :=
  secured (by decide) (by decide) point167_93 (point167_94.smaller (by decide)) (by decide)
    (Pocket.settled band167x93x0) (Pocket.settled band167x93x1)

theorem guarantee167x94 : Segment 167 94 95 :=
  secured (by decide) (by decide) point167_94 point167_95 (by decide)
    (Pocket.settled band167x94x0) (Pocket.settled band167x94x1)

theorem guarantee167x95 : Segment 167 95 96 :=
  secured (by decide) (by decide) point167_95 point167_96 (by decide)
    (Pocket.settled band167x95x0) (Pocket.settled Pocket.sprint)

theorem guarantee167x96 : Segment 167 96 97 :=
  secured (by decide) (by decide) point167_96 point167_97 (by decide)
    (Pocket.settled band167x96x0) (Pocket.settled band167x96x1)

theorem guarantee167x97 : Segment 167 97 98 :=
  secured (by decide) (by decide) (point167_97.smaller (by decide)) (point167_98.smaller (by decide)) (by decide)
    (Pocket.settled band167x97x0) (Pocket.settled band167x97x1)

theorem guarantee167x98 : Segment 167 98 100 :=
  secured (by decide) (by decide) point167_98 point167_100 (by decide)
    (Pocket.settled band167x98x0) (Pocket.settled band167x98x1)

theorem guarantee167x100 : Segment 167 100 102 :=
  secured (by decide) (by decide) (point167_100.smaller (by decide)) point167_102 (by decide)
    (Pocket.settled band167x100x0) (Pocket.settled band167x100x1)

theorem guarantee167x102 : Segment 167 102 104 :=
  secured (by decide) (by decide) (point167_102.smaller (by decide)) point167_104 (by decide)
    (Pocket.settled band167x102x0) (Pocket.settled band167x102x1)

theorem guarantee167x104 : Segment 167 104 112 :=
  secured (by decide) (by decide) point167_104 point167_112 (by decide)
    (Pocket.settled band167x104x0) (Pocket.settled band167x104x1)

theorem guarantee167x112 : Segment 167 112 128 :=
  secured (by decide) (by decide) (point167_112.smaller (by decide)) point167_128 (by decide)
    (Pocket.settled band167x112x0) (Pocket.settled band167x112x1)

theorem guarantee167x128 : Segment 167 128 160 :=
  secured (by decide) (by decide) (point167_128.smaller (by decide)) point167_160 (by decide)
    (Pocket.settled band167x128x0) (Pocket.settled band167x128x1)

theorem guarantee167x160 : Segment 167 160 192 :=
  secured (by decide) (by decide) (point167_160.smaller (by decide)) point167_192 (by decide)
    (Pocket.settled band167x160x0) (Pocket.settled band167x160x1)

theorem guarantee167x192 : Segment 167 192 256 :=
  secured (by decide) (by decide) point167_192 point167_256 (by decide)
    (Pocket.settled band167x192x0) (Pocket.settled band167x192x1)

theorem sweep167 : Segment 167 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join (Segment.join guarantee167x0 guarantee167x32) (Segment.join guarantee167x48 guarantee167x64)) (Segment.join (Segment.join guarantee167x80 guarantee167x88) (Segment.join guarantee167x92 guarantee167x93))) (Segment.join (Segment.join (Segment.join guarantee167x94 guarantee167x95) (Segment.join guarantee167x96 guarantee167x97)) (Segment.join (Segment.join guarantee167x98 guarantee167x100) (Segment.join guarantee167x102 guarantee167x104)))) (Segment.join (Segment.join guarantee167x112 guarantee167x128) (Segment.join guarantee167x160 guarantee167x192)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

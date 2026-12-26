/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof010Part00

@[expose] public section

/- V14ChainPolarBundle172 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed172_0 : manifest 172 0x433f3e3d3b372f 7 0 2100 0x243ca19588a82fd5902900000000000000000000000000000021e599f46c18000dfe6f000000000000000000000000000000215000a753b5449a978900000000000000000000000000000020ba794b38f67c60888e0000000000000000000000000000001f8fa4109eb62acc41ab0000000000000000000000000000001d3afb5e2aa62f745be30000000000000000000000000000001896b5d97dff550f24e4 :=
  (join (join (join (join (certify payment314) (certify payment315)) (join (certify payment316) (certify payment317))) (join (join (certify payment318) (certify payment319)) (join (certify payment320) (certify payment321)))) (certify payment322))

theorem point172_48 : priced 172 48 358869 :=
  sampled (by decide) (by decide) sealed172_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_56 : priced 172 56 426910 :=
  sampled (by decide) (by decide) sealed172_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_60 : priced 172 60 461003 :=
  sampled (by decide) (by decide) sealed172_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_62 : priced 172 62 478091 :=
  sampled (by decide) (by decide) sealed172_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_63 : priced 172 63 486623 :=
  sampled (by decide) (by decide) sealed172_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_64 : priced 172 64 495159 :=
  sampled (by decide) (by decide) sealed172_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_68 : priced 172 68 529238 :=
  sampled (by decide) (by decide) sealed172_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed172_1 : manifest 172 0xff7f5f4f471f 6 0 2100 0x91096b6863126dbc24ea00000000000000000000000000000047452ec9029112d43759000000000000000000000000000000348658daa3057b64cd850000000000000000000000000000002b25efd493e1305700af0000000000000000000000000000002677ce3f4b9e3fe33a120000000000000000000000000000000f6326b74453e5c46925 :=
  (certify payment323)

theorem point172_32 : priced 172 32 224218 :=
  sampled (by decide) (by decide) sealed172_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_72 : priced 172 72 561933 :=
  sampled (by decide) (by decide) sealed172_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_80 : priced 172 80 628606 :=
  sampled (by decide) (by decide) sealed172_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_96 : priced 172 96 760999 :=
  sampled (by decide) (by decide) sealed172_1 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_128 : priced 172 128 999757 :=
  sampled (by decide) (by decide) sealed172_1 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point172_256 : priced 172 256 2032802 :=
  sampled (by decide) (by decide) sealed172_1 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath172 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee172x0 : Segment 172 0 32 :=
  secured (by decide) (by decide) (start_price 172) (point172_32.smaller (by decide)) (by decide)
    (Pocket.settled band172x0x0) (Pocket.settled band172x0x1)

theorem guarantee172x32 : Segment 172 32 48 :=
  secured (by decide) (by decide) point172_32 (point172_48.smaller (by decide)) (by decide)
    (Pocket.settled band172x32x0) (Pocket.settled band172x32x1)

theorem guarantee172x48 : Segment 172 48 56 :=
  secured (by decide) (by decide) point172_48 (point172_56.smaller (by decide)) (by decide)
    (Pocket.settled band172x48x0) (Pocket.settled band172x48x1)

theorem guarantee172x56 : Segment 172 56 60 :=
  secured (by decide) (by decide) point172_56 (point172_60.smaller (by decide)) (by decide)
    (Pocket.settled band172x56x0) (Pocket.settled band172x56x1)

theorem guarantee172x60 : Segment 172 60 62 :=
  secured (by decide) (by decide) point172_60 (point172_62.smaller (by decide)) (by decide)
    (Pocket.settled band172x60x0) (Pocket.settled band172x60x1)

theorem guarantee172x62 : Segment 172 62 63 :=
  secured (by decide) (by decide) point172_62 point172_63 (by decide)
    (Pocket.settled band172x62x0) (Pocket.settled band172x62x1)

theorem guarantee172x63 : Segment 172 63 64 :=
  secured (by decide) (by decide) point172_63 point172_64 (by decide)
    (Pocket.settled band172x63x0) (Pocket.settled band172x63x1)

theorem guarantee172x64 : Segment 172 64 68 :=
  secured (by decide) (by decide) (point172_64.smaller (by decide)) point172_68 (by decide)
    (Pocket.settled band172x64x0) (Pocket.settled band172x64x1)

theorem guarantee172x68 : Segment 172 68 72 :=
  secured (by decide) (by decide) (point172_68.smaller (by decide)) point172_72 (by decide)
    (Pocket.settled band172x68x0) (Pocket.settled band172x68x1)

theorem guarantee172x72 : Segment 172 72 80 :=
  secured (by decide) (by decide) (point172_72.smaller (by decide)) point172_80 (by decide)
    (Pocket.settled band172x72x0) (Pocket.settled band172x72x1)

theorem guarantee172x80 : Segment 172 80 96 :=
  secured (by decide) (by decide) (point172_80.smaller (by decide)) point172_96 (by decide)
    (Pocket.settled band172x80x0) (Pocket.settled band172x80x1)

theorem guarantee172x96 : Segment 172 96 128 :=
  secured (by decide) (by decide) (point172_96.smaller (by decide)) point172_128 (by decide)
    (Pocket.settled band172x96x0) (Pocket.settled band172x96x1)

theorem guarantee172x128 : Segment 172 128 256 :=
  secured (by decide) (by decide) point172_128 point172_256 (by decide)
    (Pocket.settled band172x128x0) (Pocket.settled band172x128x1)

theorem sweep172 : Segment 172 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee172x0 guarantee172x32) (Segment.join guarantee172x48 guarantee172x56)) (Segment.join (Segment.join guarantee172x60 guarantee172x62) (Segment.join guarantee172x63 guarantee172x64))) (Segment.join (Segment.join (Segment.join guarantee172x68 guarantee172x72) (Segment.join guarantee172x80 guarantee172x96)) guarantee172x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle173 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed173_0 : manifest 173 0x4f3f3b37332f1f 7 0 2100 0x27f78a7927f0899204f20000000000000000000000000000001f5138befbe95efbf7a30000000000000000000000000000001d29b9ad626133401b930000000000000000000000000000001b03745158e51b2ca78400000000000000000000000000000018deaa0ddc05efe06f8900000000000000000000000000000016bba864b3c1c12f45160000000000000000000000000000000e4a16242c6971427f1e :=
  (join (join (certify payment324) (certify payment325)) (certify payment326))

theorem point173_32 : priced 173 32 212180 :=
  sampled (by decide) (by decide) sealed173_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point173_48 : priced 173 48 337549 :=
  sampled (by decide) (by decide) sealed173_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point173_52 : priced 173 52 369667 :=
  sampled (by decide) (by decide) sealed173_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point173_56 : priced 173 56 401531 :=
  sampled (by decide) (by decide) sealed173_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point173_60 : priced 173 60 433282 :=
  sampled (by decide) (by decide) sealed173_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point173_64 : priced 173 64 465006 :=
  sampled (by decide) (by decide) sealed173_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point173_80 : priced 173 80 592608 :=
  sampled (by decide) (by decide) sealed173_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed173_1 : manifest 173 0xff7f5f 3 0 2100 0x835c75a46837404d8ab800000000000000000000000000000040982ae649bb3046e9c80000000000000000000000000000002fa32f76ec5f73a4a128 :=
  (certify payment327)

theorem point173_96 : priced 173 96 708087 :=
  sampled (by decide) (by decide) sealed173_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point173_128 : priced 173 128 937909 :=
  sampled (by decide) (by decide) sealed173_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point173_256 : priced 173 256 1906699 :=
  sampled (by decide) (by decide) sealed173_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath173 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee173x0 : Segment 173 0 32 :=
  secured (by decide) (by decide) (start_price 173) (point173_32.smaller (by decide)) (by decide)
    (Pocket.settled band173x0x0) (Pocket.settled band173x0x1)

theorem guarantee173x32 : Segment 173 32 48 :=
  secured (by decide) (by decide) point173_32 point173_48 (by decide)
    (Pocket.settled band173x32x0) (Pocket.settled band173x32x1)

theorem guarantee173x48 : Segment 173 48 52 :=
  secured (by decide) (by decide) point173_48 (point173_52.smaller (by decide)) (by decide)
    (Pocket.settled band173x48x0) (Pocket.settled band173x48x1)

theorem guarantee173x52 : Segment 173 52 56 :=
  secured (by decide) (by decide) point173_52 point173_56 (by decide)
    (Pocket.settled band173x52x0) (Pocket.settled band173x52x1)

theorem guarantee173x56 : Segment 173 56 60 :=
  secured (by decide) (by decide) (point173_56.smaller (by decide)) point173_60 (by decide)
    (Pocket.settled band173x56x0) (Pocket.settled band173x56x1)

theorem guarantee173x60 : Segment 173 60 64 :=
  secured (by decide) (by decide) (point173_60.smaller (by decide)) point173_64 (by decide)
    (Pocket.settled band173x60x0) (Pocket.settled band173x60x1)

theorem guarantee173x64 : Segment 173 64 80 :=
  secured (by decide) (by decide) (point173_64.smaller (by decide)) point173_80 (by decide)
    (Pocket.settled band173x64x0) (Pocket.settled band173x64x1)

theorem guarantee173x80 : Segment 173 80 96 :=
  secured (by decide) (by decide) (point173_80.smaller (by decide)) point173_96 (by decide)
    (Pocket.settled band173x80x0) (Pocket.settled band173x80x1)

theorem guarantee173x96 : Segment 173 96 128 :=
  secured (by decide) (by decide) (point173_96.smaller (by decide)) point173_128 (by decide)
    (Pocket.settled band173x96x0) (Pocket.settled band173x96x1)

theorem guarantee173x128 : Segment 173 128 256 :=
  secured (by decide) (by decide) point173_128 point173_256 (by decide)
    (Pocket.settled band173x128x0) (Pocket.settled band173x128x1)

theorem sweep173 : Segment 173 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee173x0 guarantee173x32) (Segment.join guarantee173x48 guarantee173x52)) (Segment.join (Segment.join guarantee173x56 guarantee173x60) (Segment.join guarantee173x64 guarantee173x80))) (Segment.join guarantee173x96 guarantee173x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle174 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed174_0 : manifest 174 0x5f3f3733312f27 7 0 2100 0x2cee1f948dc5ab9e09580000000000000000000000000000001cf12aa4da29f1d2f37e00000000000000000000000000000018f890646040ac8ec6e000000000000000000000000000000016fe39e426dc1bc0f2c90000000000000000000000000000001601aa19fe6a56527e7000000000000000000000000000000015058f6e141f663d9656000000000000000000000000000000111aad1b615a0164dd3b :=
  (join (join (certify payment328) (certify payment329)) (join (certify payment330) (certify payment331)))

theorem point174_40 : priced 174 40 258335 :=
  sampled (by decide) (by decide) sealed174_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point174_48 : priced 174 48 317690 :=
  sampled (by decide) (by decide) sealed174_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point174_50 : priced 174 50 332812 :=
  sampled (by decide) (by decide) sealed174_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point174_52 : priced 174 52 347732 :=
  sampled (by decide) (by decide) sealed174_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point174_56 : priced 174 56 377371 :=
  sampled (by decide) (by decide) sealed174_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point174_64 : priced 174 64 436449 :=
  sampled (by decide) (by decide) sealed174_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point174_96 : priced 174 96 675637 :=
  sampled (by decide) (by decide) sealed174_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem sealed174_1 : manifest 174 0xff7f1f 3 0 2100 0x792e9bd942d7351ed1b20000000000000000000000000000003b99dd75793112470be10000000000000000000000000000000cfb5182d77a591e7f15 :=
  (certify payment332)

theorem point174_32 : priced 174 32 196327 :=
  sampled (by decide) (by decide) sealed174_1 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point174_128 : priced 174 128 878903 :=
  sampled (by decide) (by decide) sealed174_1 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point174_256 : priced 174 256 1786658 :=
  sampled (by decide) (by decide) sealed174_1 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath174 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee174x0 : Segment 174 0 32 :=
  secured (by decide) (by decide) (start_price 174) (point174_32.smaller (by decide)) (by decide)
    (Pocket.settled band174x0x0) (Pocket.settled band174x0x1)

theorem guarantee174x32 : Segment 174 32 40 :=
  secured (by decide) (by decide) point174_32 (point174_40.smaller (by decide)) (by decide)
    (Pocket.settled band174x32x0) (Pocket.settled band174x32x1)

theorem guarantee174x40 : Segment 174 40 48 :=
  secured (by decide) (by decide) point174_40 (point174_48.smaller (by decide)) (by decide)
    (Pocket.settled band174x40x0) (Pocket.settled band174x40x1)

theorem guarantee174x48 : Segment 174 48 50 :=
  secured (by decide) (by decide) point174_48 (point174_50.smaller (by decide)) (by decide)
    (Pocket.settled band174x48x0) (Pocket.settled band174x48x1)

theorem guarantee174x50 : Segment 174 50 52 :=
  secured (by decide) (by decide) point174_50 point174_52 (by decide)
    (Pocket.settled band174x50x0) (Pocket.settled band174x50x1)

theorem guarantee174x52 : Segment 174 52 56 :=
  secured (by decide) (by decide) (point174_52.smaller (by decide)) point174_56 (by decide)
    (Pocket.settled band174x52x0) (Pocket.settled band174x52x1)

theorem guarantee174x56 : Segment 174 56 64 :=
  secured (by decide) (by decide) (point174_56.smaller (by decide)) point174_64 (by decide)
    (Pocket.settled band174x56x0) (Pocket.settled band174x56x1)

theorem guarantee174x64 : Segment 174 64 96 :=
  secured (by decide) (by decide) (point174_64.smaller (by decide)) point174_96 (by decide)
    (Pocket.settled band174x64x0) (Pocket.settled band174x64x1)

theorem guarantee174x96 : Segment 174 96 128 :=
  secured (by decide) (by decide) (point174_96.smaller (by decide)) point174_128 (by decide)
    (Pocket.settled band174x96x0) (Pocket.settled band174x96x1)

theorem guarantee174x128 : Segment 174 128 256 :=
  secured (by decide) (by decide) point174_128 point174_256 (by decide)
    (Pocket.settled band174x128x0) (Pocket.settled band174x128x1)

theorem sweep174 : Segment 174 0 256 :=
  (Segment.join (Segment.join (Segment.join (Segment.join guarantee174x0 guarantee174x32) (Segment.join guarantee174x40 guarantee174x48)) (Segment.join (Segment.join guarantee174x50 guarantee174x52) (Segment.join guarantee174x56 guarantee174x64))) (Segment.join guarantee174x96 guarantee174x128))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarBundle175 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem sealed175_0 : manifest 175 0xff7f3f37332f271f 8 0 2100 0x725b2a4e2c4057a712ee0000000000000000000000000000003839e8954e8df4e9e08a0000000000000000000000000000001ab8e044ca9ece550a60000000000000000000000000000000170f9b7c03b9336892f0000000000000000000000000000000153cce8c72735cf1771c000000000000000000000000000000136b91730fbe487edb690000000000000000000000000000000fcf1d370c8509c1c0920000000000000000000000000000000c3dbe5f231ecb3f3709 :=
  (join (join (certify payment333) (certify payment334)) (certify payment335))

theorem point175_32 : priced 175 32 184625 :=
  sampled (by decide) (by decide) sealed175_0 (i:=0) (by decide) (by decide +kernel) (by decide +kernel)

theorem point175_40 : priced 175 40 243231 :=
  sampled (by decide) (by decide) sealed175_0 (i:=1) (by decide) (by decide +kernel) (by decide +kernel)

theorem point175_48 : priced 175 48 298791 :=
  sampled (by decide) (by decide) sealed175_0 (i:=2) (by decide) (by decide +kernel) (by decide +kernel)

theorem point175_52 : priced 175 52 326752 :=
  sampled (by decide) (by decide) sealed175_0 (i:=3) (by decide) (by decide +kernel) (by decide +kernel)

theorem point175_56 : priced 175 56 353896 :=
  sampled (by decide) (by decide) sealed175_0 (i:=4) (by decide) (by decide +kernel) (by decide +kernel)

theorem point175_64 : priced 175 64 408902 :=
  sampled (by decide) (by decide) sealed175_0 (i:=5) (by decide) (by decide +kernel) (by decide +kernel)

theorem point175_128 : priced 175 128 854845 :=
  sampled (by decide) (by decide) sealed175_0 (i:=6) (by decide) (by decide +kernel) (by decide +kernel)

theorem point175_256 : priced 175 256 1677661 :=
  sampled (by decide) (by decide) sealed175_0 (i:=7) (by decide) (by decide +kernel) (by decide +kernel)


end Wits.Gaussian.V14.FitPath.Affine.Polar
end

/- V14ChainPolarPath175 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Polar
set_option maxHeartbeats 24000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem guarantee175x0 : Segment 175 0 32 :=
  secured (by decide) (by decide) (start_price 175) (point175_32.smaller (by decide)) (by decide)
    (Pocket.settled band175x0x0) (Pocket.settled band175x0x1)

theorem guarantee175x32 : Segment 175 32 40 :=
  secured (by decide) (by decide) point175_32 (point175_40.smaller (by decide)) (by decide)
    (Pocket.settled band175x32x0) (Pocket.settled band175x32x1)

theorem guarantee175x40 : Segment 175 40 48 :=
  secured (by decide) (by decide) point175_40 point175_48 (by decide)
    (Pocket.settled band175x40x0) (Pocket.settled band175x40x1)

theorem guarantee175x48 : Segment 175 48 52 :=
  secured (by decide) (by decide) point175_48 point175_52 (by decide)
    (Pocket.settled band175x48x0) (Pocket.settled band175x48x1)

theorem guarantee175x52 : Segment 175 52 56 :=
  secured (by decide) (by decide) (point175_52.smaller (by decide)) point175_56 (by decide)
    (Pocket.settled band175x52x0) (Pocket.settled band175x52x1)

theorem guarantee175x56 : Segment 175 56 64 :=
  secured (by decide) (by decide) (point175_56.smaller (by decide)) point175_64 (by decide)
    (Pocket.settled band175x56x0) (Pocket.settled band175x56x1)

theorem guarantee175x64 : Segment 175 64 128 :=
  secured (by decide) (by decide) (point175_64.smaller (by decide)) point175_128 (by decide)
    (Pocket.settled band175x64x0) (Pocket.settled band175x64x1)

theorem guarantee175x128 : Segment 175 128 256 :=
  secured (by decide) (by decide) (point175_128.smaller (by decide)) point175_256 (by decide)
    (Pocket.settled band175x128x0) (Pocket.settled band175x128x1)

theorem sweep175 : Segment 175 0 256 :=
  (Segment.join (Segment.join (Segment.join guarantee175x0 guarantee175x32) (Segment.join guarantee175x40 guarantee175x48)) (Segment.join (Segment.join guarantee175x52 guarantee175x56) (Segment.join guarantee175x64 guarantee175x128)))

end Wits.Gaussian.V14.FitPath.Affine.Polar
end

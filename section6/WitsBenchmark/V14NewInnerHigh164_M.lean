/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RayFastObs005_M

@[expose] public section

/-! ### V14NewInnerHigh164 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1604_192 : chunk (highCheck true 6) 192 4 = true := by decide +kernel
theorem ask1604_196 : chunk (highCheck true 6) 196 4 = true := by decide +kernel
theorem ask1604_200 : chunk (highCheck true 6) 200 1 = true := by decide +kernel
theorem ask1604 : Span (highCheck true 6) 192 201 :=
  (join (paid ask1604_192) (join (paid ask1604_196) (paid ask1604_200)))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh170 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1700_0 : chunk (highCheck true 7) 0 4 = true := by decide +kernel
theorem ask1700_4 : chunk (highCheck true 7) 4 4 = true := by decide +kernel
theorem ask1700_8 : chunk (highCheck true 7) 8 4 = true := by decide +kernel
theorem ask1700_12 : chunk (highCheck true 7) 12 4 = true := by decide +kernel
theorem ask1700_16 : chunk (highCheck true 7) 16 4 = true := by decide +kernel
theorem ask1700_20 : chunk (highCheck true 7) 20 4 = true := by decide +kernel
theorem ask1700_24 : chunk (highCheck true 7) 24 4 = true := by decide +kernel
theorem ask1700_28 : chunk (highCheck true 7) 28 4 = true := by decide +kernel
theorem ask1700_32 : chunk (highCheck true 7) 32 4 = true := by decide +kernel
theorem ask1700_36 : chunk (highCheck true 7) 36 4 = true := by decide +kernel
theorem ask1700_40 : chunk (highCheck true 7) 40 4 = true := by decide +kernel
theorem ask1700_44 : chunk (highCheck true 7) 44 4 = true := by decide +kernel
theorem ask1700 : Span (highCheck true 7) 0 48 :=
  (join (join (join (paid ask1700_0) (join (paid ask1700_4) (paid ask1700_8))) (join (paid ask1700_12) (join (paid ask1700_16) (paid ask1700_20)))) (join (join (paid ask1700_24) (join (paid ask1700_28) (paid ask1700_32))) (join (paid ask1700_36) (join (paid ask1700_40) (paid ask1700_44)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh171 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1701_48 : chunk (highCheck true 7) 48 4 = true := by decide +kernel
theorem ask1701_52 : chunk (highCheck true 7) 52 4 = true := by decide +kernel
theorem ask1701_56 : chunk (highCheck true 7) 56 4 = true := by decide +kernel
theorem ask1701_60 : chunk (highCheck true 7) 60 4 = true := by decide +kernel
theorem ask1701_64 : chunk (highCheck true 7) 64 4 = true := by decide +kernel
theorem ask1701_68 : chunk (highCheck true 7) 68 4 = true := by decide +kernel
theorem ask1701_72 : chunk (highCheck true 7) 72 4 = true := by decide +kernel
theorem ask1701_76 : chunk (highCheck true 7) 76 4 = true := by decide +kernel
theorem ask1701_80 : chunk (highCheck true 7) 80 4 = true := by decide +kernel
theorem ask1701_84 : chunk (highCheck true 7) 84 4 = true := by decide +kernel
theorem ask1701_88 : chunk (highCheck true 7) 88 4 = true := by decide +kernel
theorem ask1701_92 : chunk (highCheck true 7) 92 4 = true := by decide +kernel
theorem ask1701 : Span (highCheck true 7) 48 96 :=
  (join (join (join (paid ask1701_48) (join (paid ask1701_52) (paid ask1701_56))) (join (paid ask1701_60) (join (paid ask1701_64) (paid ask1701_68)))) (join (join (paid ask1701_72) (join (paid ask1701_76) (paid ask1701_80))) (join (paid ask1701_84) (join (paid ask1701_88) (paid ask1701_92)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh172 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1702_96 : chunk (highCheck true 7) 96 4 = true := by decide +kernel
theorem ask1702_100 : chunk (highCheck true 7) 100 4 = true := by decide +kernel
theorem ask1702_104 : chunk (highCheck true 7) 104 4 = true := by decide +kernel
theorem ask1702_108 : chunk (highCheck true 7) 108 4 = true := by decide +kernel
theorem ask1702_112 : chunk (highCheck true 7) 112 4 = true := by decide +kernel
theorem ask1702_116 : chunk (highCheck true 7) 116 4 = true := by decide +kernel
theorem ask1702_120 : chunk (highCheck true 7) 120 4 = true := by decide +kernel
theorem ask1702_124 : chunk (highCheck true 7) 124 4 = true := by decide +kernel
theorem ask1702_128 : chunk (highCheck true 7) 128 4 = true := by decide +kernel
theorem ask1702_132 : chunk (highCheck true 7) 132 4 = true := by decide +kernel
theorem ask1702_136 : chunk (highCheck true 7) 136 4 = true := by decide +kernel
theorem ask1702_140 : chunk (highCheck true 7) 140 4 = true := by decide +kernel
theorem ask1702 : Span (highCheck true 7) 96 144 :=
  (join (join (join (paid ask1702_96) (join (paid ask1702_100) (paid ask1702_104))) (join (paid ask1702_108) (join (paid ask1702_112) (paid ask1702_116)))) (join (join (paid ask1702_120) (join (paid ask1702_124) (paid ask1702_128))) (join (paid ask1702_132) (join (paid ask1702_136) (paid ask1702_140)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh173 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1703_144 : chunk (highCheck true 7) 144 4 = true := by decide +kernel
theorem ask1703_148 : chunk (highCheck true 7) 148 4 = true := by decide +kernel
theorem ask1703_152 : chunk (highCheck true 7) 152 4 = true := by decide +kernel
theorem ask1703_156 : chunk (highCheck true 7) 156 4 = true := by decide +kernel
theorem ask1703_160 : chunk (highCheck true 7) 160 4 = true := by decide +kernel
theorem ask1703_164 : chunk (highCheck true 7) 164 4 = true := by decide +kernel
theorem ask1703_168 : chunk (highCheck true 7) 168 4 = true := by decide +kernel
theorem ask1703_172 : chunk (highCheck true 7) 172 4 = true := by decide +kernel
theorem ask1703_176 : chunk (highCheck true 7) 176 4 = true := by decide +kernel
theorem ask1703_180 : chunk (highCheck true 7) 180 4 = true := by decide +kernel
theorem ask1703_184 : chunk (highCheck true 7) 184 4 = true := by decide +kernel
theorem ask1703_188 : chunk (highCheck true 7) 188 4 = true := by decide +kernel
theorem ask1703 : Span (highCheck true 7) 144 192 :=
  (join (join (join (paid ask1703_144) (join (paid ask1703_148) (paid ask1703_152))) (join (paid ask1703_156) (join (paid ask1703_160) (paid ask1703_164)))) (join (join (paid ask1703_168) (join (paid ask1703_172) (paid ask1703_176))) (join (paid ask1703_180) (join (paid ask1703_184) (paid ask1703_188)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh174 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1704_192 : chunk (highCheck true 7) 192 4 = true := by decide +kernel
theorem ask1704_196 : chunk (highCheck true 7) 196 4 = true := by decide +kernel
theorem ask1704_200 : chunk (highCheck true 7) 200 1 = true := by decide +kernel
theorem ask1704 : Span (highCheck true 7) 192 201 :=
  (join (paid ask1704_192) (join (paid ask1704_196) (paid ask1704_200)))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh180 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1800_0 : chunk (highCheck true 8) 0 4 = true := by decide +kernel
theorem ask1800_4 : chunk (highCheck true 8) 4 4 = true := by decide +kernel
theorem ask1800_8 : chunk (highCheck true 8) 8 4 = true := by decide +kernel
theorem ask1800_12 : chunk (highCheck true 8) 12 4 = true := by decide +kernel
theorem ask1800_16 : chunk (highCheck true 8) 16 4 = true := by decide +kernel
theorem ask1800_20 : chunk (highCheck true 8) 20 4 = true := by decide +kernel
theorem ask1800_24 : chunk (highCheck true 8) 24 4 = true := by decide +kernel
theorem ask1800_28 : chunk (highCheck true 8) 28 4 = true := by decide +kernel
theorem ask1800_32 : chunk (highCheck true 8) 32 4 = true := by decide +kernel
theorem ask1800_36 : chunk (highCheck true 8) 36 4 = true := by decide +kernel
theorem ask1800_40 : chunk (highCheck true 8) 40 4 = true := by decide +kernel
theorem ask1800_44 : chunk (highCheck true 8) 44 4 = true := by decide +kernel
theorem ask1800 : Span (highCheck true 8) 0 48 :=
  (join (join (join (paid ask1800_0) (join (paid ask1800_4) (paid ask1800_8))) (join (paid ask1800_12) (join (paid ask1800_16) (paid ask1800_20)))) (join (join (paid ask1800_24) (join (paid ask1800_28) (paid ask1800_32))) (join (paid ask1800_36) (join (paid ask1800_40) (paid ask1800_44)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh181 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1801_48 : chunk (highCheck true 8) 48 4 = true := by decide +kernel
theorem ask1801_52 : chunk (highCheck true 8) 52 4 = true := by decide +kernel
theorem ask1801_56 : chunk (highCheck true 8) 56 4 = true := by decide +kernel
theorem ask1801_60 : chunk (highCheck true 8) 60 4 = true := by decide +kernel
theorem ask1801_64 : chunk (highCheck true 8) 64 4 = true := by decide +kernel
theorem ask1801_68 : chunk (highCheck true 8) 68 4 = true := by decide +kernel
theorem ask1801_72 : chunk (highCheck true 8) 72 4 = true := by decide +kernel
theorem ask1801_76 : chunk (highCheck true 8) 76 4 = true := by decide +kernel
theorem ask1801_80 : chunk (highCheck true 8) 80 4 = true := by decide +kernel
theorem ask1801_84 : chunk (highCheck true 8) 84 4 = true := by decide +kernel
theorem ask1801_88 : chunk (highCheck true 8) 88 4 = true := by decide +kernel
theorem ask1801_92 : chunk (highCheck true 8) 92 4 = true := by decide +kernel
theorem ask1801 : Span (highCheck true 8) 48 96 :=
  (join (join (join (paid ask1801_48) (join (paid ask1801_52) (paid ask1801_56))) (join (paid ask1801_60) (join (paid ask1801_64) (paid ask1801_68)))) (join (join (paid ask1801_72) (join (paid ask1801_76) (paid ask1801_80))) (join (paid ask1801_84) (join (paid ask1801_88) (paid ask1801_92)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh182 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1802_96 : chunk (highCheck true 8) 96 4 = true := by decide +kernel
theorem ask1802_100 : chunk (highCheck true 8) 100 4 = true := by decide +kernel
theorem ask1802_104 : chunk (highCheck true 8) 104 4 = true := by decide +kernel
theorem ask1802_108 : chunk (highCheck true 8) 108 4 = true := by decide +kernel
theorem ask1802_112 : chunk (highCheck true 8) 112 4 = true := by decide +kernel
theorem ask1802_116 : chunk (highCheck true 8) 116 4 = true := by decide +kernel
theorem ask1802_120 : chunk (highCheck true 8) 120 4 = true := by decide +kernel
theorem ask1802_124 : chunk (highCheck true 8) 124 4 = true := by decide +kernel
theorem ask1802_128 : chunk (highCheck true 8) 128 4 = true := by decide +kernel
theorem ask1802_132 : chunk (highCheck true 8) 132 4 = true := by decide +kernel
theorem ask1802_136 : chunk (highCheck true 8) 136 4 = true := by decide +kernel
theorem ask1802_140 : chunk (highCheck true 8) 140 4 = true := by decide +kernel
theorem ask1802 : Span (highCheck true 8) 96 144 :=
  (join (join (join (paid ask1802_96) (join (paid ask1802_100) (paid ask1802_104))) (join (paid ask1802_108) (join (paid ask1802_112) (paid ask1802_116)))) (join (join (paid ask1802_120) (join (paid ask1802_124) (paid ask1802_128))) (join (paid ask1802_132) (join (paid ask1802_136) (paid ask1802_140)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh183 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1803_144 : chunk (highCheck true 8) 144 4 = true := by decide +kernel
theorem ask1803_148 : chunk (highCheck true 8) 148 4 = true := by decide +kernel
theorem ask1803_152 : chunk (highCheck true 8) 152 4 = true := by decide +kernel
theorem ask1803_156 : chunk (highCheck true 8) 156 4 = true := by decide +kernel
theorem ask1803_160 : chunk (highCheck true 8) 160 4 = true := by decide +kernel
theorem ask1803_164 : chunk (highCheck true 8) 164 4 = true := by decide +kernel
theorem ask1803_168 : chunk (highCheck true 8) 168 4 = true := by decide +kernel
theorem ask1803_172 : chunk (highCheck true 8) 172 4 = true := by decide +kernel
theorem ask1803_176 : chunk (highCheck true 8) 176 4 = true := by decide +kernel
theorem ask1803_180 : chunk (highCheck true 8) 180 4 = true := by decide +kernel
theorem ask1803_184 : chunk (highCheck true 8) 184 4 = true := by decide +kernel
theorem ask1803_188 : chunk (highCheck true 8) 188 4 = true := by decide +kernel
theorem ask1803 : Span (highCheck true 8) 144 192 :=
  (join (join (join (paid ask1803_144) (join (paid ask1803_148) (paid ask1803_152))) (join (paid ask1803_156) (join (paid ask1803_160) (paid ask1803_164)))) (join (join (paid ask1803_168) (join (paid ask1803_172) (paid ask1803_176))) (join (paid ask1803_180) (join (paid ask1803_184) (paid ask1803_188)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh184 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1804_192 : chunk (highCheck true 8) 192 4 = true := by decide +kernel
theorem ask1804_196 : chunk (highCheck true 8) 196 4 = true := by decide +kernel
theorem ask1804_200 : chunk (highCheck true 8) 200 1 = true := by decide +kernel
theorem ask1804 : Span (highCheck true 8) 192 201 :=
  (join (paid ask1804_192) (join (paid ask1804_196) (paid ask1804_200)))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh190 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1900_0 : chunk (highCheck true 9) 0 4 = true := by decide +kernel
theorem ask1900_4 : chunk (highCheck true 9) 4 4 = true := by decide +kernel
theorem ask1900_8 : chunk (highCheck true 9) 8 4 = true := by decide +kernel
theorem ask1900_12 : chunk (highCheck true 9) 12 4 = true := by decide +kernel
theorem ask1900_16 : chunk (highCheck true 9) 16 4 = true := by decide +kernel
theorem ask1900_20 : chunk (highCheck true 9) 20 4 = true := by decide +kernel
theorem ask1900_24 : chunk (highCheck true 9) 24 4 = true := by decide +kernel
theorem ask1900_28 : chunk (highCheck true 9) 28 4 = true := by decide +kernel
theorem ask1900_32 : chunk (highCheck true 9) 32 4 = true := by decide +kernel
theorem ask1900_36 : chunk (highCheck true 9) 36 4 = true := by decide +kernel
theorem ask1900_40 : chunk (highCheck true 9) 40 4 = true := by decide +kernel
theorem ask1900_44 : chunk (highCheck true 9) 44 4 = true := by decide +kernel
theorem ask1900 : Span (highCheck true 9) 0 48 :=
  (join (join (join (paid ask1900_0) (join (paid ask1900_4) (paid ask1900_8))) (join (paid ask1900_12) (join (paid ask1900_16) (paid ask1900_20)))) (join (join (paid ask1900_24) (join (paid ask1900_28) (paid ask1900_32))) (join (paid ask1900_36) (join (paid ask1900_40) (paid ask1900_44)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh191 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1901_48 : chunk (highCheck true 9) 48 4 = true := by decide +kernel
theorem ask1901_52 : chunk (highCheck true 9) 52 4 = true := by decide +kernel
theorem ask1901_56 : chunk (highCheck true 9) 56 4 = true := by decide +kernel
theorem ask1901_60 : chunk (highCheck true 9) 60 4 = true := by decide +kernel
theorem ask1901_64 : chunk (highCheck true 9) 64 4 = true := by decide +kernel
theorem ask1901_68 : chunk (highCheck true 9) 68 4 = true := by decide +kernel
theorem ask1901_72 : chunk (highCheck true 9) 72 4 = true := by decide +kernel
theorem ask1901_76 : chunk (highCheck true 9) 76 4 = true := by decide +kernel
theorem ask1901_80 : chunk (highCheck true 9) 80 4 = true := by decide +kernel
theorem ask1901_84 : chunk (highCheck true 9) 84 4 = true := by decide +kernel
theorem ask1901_88 : chunk (highCheck true 9) 88 4 = true := by decide +kernel
theorem ask1901_92 : chunk (highCheck true 9) 92 4 = true := by decide +kernel
theorem ask1901 : Span (highCheck true 9) 48 96 :=
  (join (join (join (paid ask1901_48) (join (paid ask1901_52) (paid ask1901_56))) (join (paid ask1901_60) (join (paid ask1901_64) (paid ask1901_68)))) (join (join (paid ask1901_72) (join (paid ask1901_76) (paid ask1901_80))) (join (paid ask1901_84) (join (paid ask1901_88) (paid ask1901_92)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh192 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1902_96 : chunk (highCheck true 9) 96 4 = true := by decide +kernel
theorem ask1902_100 : chunk (highCheck true 9) 100 4 = true := by decide +kernel
theorem ask1902_104 : chunk (highCheck true 9) 104 4 = true := by decide +kernel
theorem ask1902_108 : chunk (highCheck true 9) 108 4 = true := by decide +kernel
theorem ask1902_112 : chunk (highCheck true 9) 112 4 = true := by decide +kernel
theorem ask1902_116 : chunk (highCheck true 9) 116 4 = true := by decide +kernel
theorem ask1902_120 : chunk (highCheck true 9) 120 4 = true := by decide +kernel
theorem ask1902_124 : chunk (highCheck true 9) 124 4 = true := by decide +kernel
theorem ask1902_128 : chunk (highCheck true 9) 128 4 = true := by decide +kernel
theorem ask1902_132 : chunk (highCheck true 9) 132 4 = true := by decide +kernel
theorem ask1902_136 : chunk (highCheck true 9) 136 4 = true := by decide +kernel
theorem ask1902_140 : chunk (highCheck true 9) 140 4 = true := by decide +kernel
theorem ask1902 : Span (highCheck true 9) 96 144 :=
  (join (join (join (paid ask1902_96) (join (paid ask1902_100) (paid ask1902_104))) (join (paid ask1902_108) (join (paid ask1902_112) (paid ask1902_116)))) (join (join (paid ask1902_120) (join (paid ask1902_124) (paid ask1902_128))) (join (paid ask1902_132) (join (paid ask1902_136) (paid ask1902_140)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh193 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1903_144 : chunk (highCheck true 9) 144 4 = true := by decide +kernel
theorem ask1903_148 : chunk (highCheck true 9) 148 4 = true := by decide +kernel
theorem ask1903_152 : chunk (highCheck true 9) 152 4 = true := by decide +kernel
theorem ask1903_156 : chunk (highCheck true 9) 156 4 = true := by decide +kernel
theorem ask1903_160 : chunk (highCheck true 9) 160 4 = true := by decide +kernel
theorem ask1903_164 : chunk (highCheck true 9) 164 4 = true := by decide +kernel
theorem ask1903_168 : chunk (highCheck true 9) 168 4 = true := by decide +kernel
theorem ask1903_172 : chunk (highCheck true 9) 172 4 = true := by decide +kernel
theorem ask1903_176 : chunk (highCheck true 9) 176 4 = true := by decide +kernel
theorem ask1903_180 : chunk (highCheck true 9) 180 4 = true := by decide +kernel
theorem ask1903_184 : chunk (highCheck true 9) 184 4 = true := by decide +kernel
theorem ask1903_188 : chunk (highCheck true 9) 188 4 = true := by decide +kernel
theorem ask1903 : Span (highCheck true 9) 144 192 :=
  (join (join (join (paid ask1903_144) (join (paid ask1903_148) (paid ask1903_152))) (join (paid ask1903_156) (join (paid ask1903_160) (paid ask1903_164)))) (join (join (paid ask1903_168) (join (paid ask1903_172) (paid ask1903_176))) (join (paid ask1903_180) (join (paid ask1903_184) (paid ask1903_188)))))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

/-! ### V14NewInnerHigh194 -/
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ask1904_192 : chunk (highCheck true 9) 192 4 = true := by decide +kernel
theorem ask1904_196 : chunk (highCheck true 9) 196 4 = true := by decide +kernel
theorem ask1904_200 : chunk (highCheck true 9) 200 1 = true := by decide +kernel
theorem ask1904 : Span (highCheck true 9) 192 201 :=
  (join (paid ask1904_192) (join (paid ask1904_196) (paid ask1904_200)))

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
end

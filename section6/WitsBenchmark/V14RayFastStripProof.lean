/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastStripEq

@[expose] public section

set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem strip0_0 : chunk (stripTest 0) 0 167 = true := by decide +kernel
theorem strip0_167 : chunk (stripTest 0) 167 167 = true := by decide +kernel
theorem strip0_334 : chunk (stripTest 0) 334 167 = true := by decide +kernel
theorem strip0_501 : chunk (stripTest 0) 501 167 = true := by decide +kernel
theorem strip0_668 : chunk (stripTest 0) 668 167 = true := by decide +kernel
theorem strip0_835 : chunk (stripTest 0) 835 167 = true := by decide +kernel
theorem strip0_1002 : chunk (stripTest 0) 1002 167 = true := by decide +kernel
theorem strip0_1169 : chunk (stripTest 0) 1169 167 = true := by decide +kernel
theorem strip0_1336 : chunk (stripTest 0) 1336 167 = true := by decide +kernel
theorem strip0_1503 : chunk (stripTest 0) 1503 167 = true := by decide +kernel
theorem strip0_1670 : chunk (stripTest 0) 1670 167 = true := by decide +kernel
theorem strip0_1837 : chunk (stripTest 0) 1837 167 = true := by decide +kernel
theorem strip0_2004 : chunk (stripTest 0) 2004 167 = true := by decide +kernel
theorem strip0_2171 : chunk (stripTest 0) 2171 167 = true := by decide +kernel
theorem strip0_2338 : chunk (stripTest 0) 2338 167 = true := by decide +kernel
theorem strip0_2505 : chunk (stripTest 0) 2505 167 = true := by decide +kernel
theorem strip0_2672 : chunk (stripTest 0) 2672 167 = true := by decide +kernel
theorem strip0_2839 : chunk (stripTest 0) 2839 167 = true := by decide +kernel
theorem strip0_3006 : chunk (stripTest 0) 3006 167 = true := by decide +kernel
theorem strip0_3173 : chunk (stripTest 0) 3173 167 = true := by decide +kernel
theorem strip0_3340 : chunk (stripTest 0) 3340 167 = true := by decide +kernel
theorem strip0_3507 : chunk (stripTest 0) 3507 167 = true := by decide +kernel
theorem strip0_3674 : chunk (stripTest 0) 3674 167 = true := by decide +kernel
theorem strip0_3841 : chunk (stripTest 0) 3841 167 = true := by decide +kernel
theorem strip0_4008 : chunk (stripTest 0) 4008 167 = true := by decide +kernel
theorem strip0_4175 : chunk (stripTest 0) 4175 167 = true := by decide +kernel
theorem strip0_4342 : chunk (stripTest 0) 4342 167 = true := by decide +kernel
theorem strip0_4509 : chunk (stripTest 0) 4509 167 = true := by decide +kernel
theorem strip0_4676 : chunk (stripTest 0) 4676 167 = true := by decide +kernel
theorem strip0_4843 : chunk (stripTest 0) 4843 167 = true := by decide +kernel
theorem strip0_5010 : chunk (stripTest 0) 5010 167 = true := by decide +kernel
theorem strip0_5177 : chunk (stripTest 0) 5177 167 = true := by decide +kernel
theorem strip0_5344 : chunk (stripTest 0) 5344 167 = true := by decide +kernel
theorem strip0_5511 : chunk (stripTest 0) 5511 167 = true := by decide +kernel
theorem strip0_5678 : chunk (stripTest 0) 5678 167 = true := by decide +kernel
theorem strip0_5845 : chunk (stripTest 0) 5845 167 = true := by decide +kernel
theorem strip0_6012 : chunk (stripTest 0) 6012 167 = true := by decide +kernel
theorem strip0_6179 : chunk (stripTest 0) 6179 167 = true := by decide +kernel
theorem strip0_6346 : chunk (stripTest 0) 6346 167 = true := by decide +kernel
theorem strip0_6513 : chunk (stripTest 0) 6513 167 = true := by decide +kernel
theorem strip0_6680 : chunk (stripTest 0) 6680 167 = true := by decide +kernel
theorem strip0_6847 : chunk (stripTest 0) 6847 167 = true := by decide +kernel
theorem strip0_7014 : chunk (stripTest 0) 7014 167 = true := by decide +kernel
theorem strip0_7181 : chunk (stripTest 0) 7181 167 = true := by decide +kernel
theorem strip0_7348 : chunk (stripTest 0) 7348 167 = true := by decide +kernel
theorem strip0_7515 : chunk (stripTest 0) 7515 167 = true := by decide +kernel
theorem strip0_7682 : chunk (stripTest 0) 7682 167 = true := by decide +kernel
theorem strip0_7849 : chunk (stripTest 0) 7849 167 = true := by decide +kernel
theorem strip0_8016 : chunk (stripTest 0) 8016 167 = true := by decide +kernel
theorem strip0_8183 : chunk (stripTest 0) 8183 167 = true := by decide +kernel
theorem strip0_8350 : chunk (stripTest 0) 8350 167 = true := by decide +kernel
theorem strip0_8517 : chunk (stripTest 0) 8517 167 = true := by decide +kernel
theorem strip0_8684 : chunk (stripTest 0) 8684 167 = true := by decide +kernel
theorem strip0_8851 : chunk (stripTest 0) 8851 167 = true := by decide +kernel
theorem strip0_9018 : chunk (stripTest 0) 9018 167 = true := by decide +kernel
theorem strip0_9185 : chunk (stripTest 0) 9185 167 = true := by decide +kernel
theorem strip0_9352 : chunk (stripTest 0) 9352 167 = true := by decide +kernel
theorem strip0_9519 : chunk (stripTest 0) 9519 167 = true := by decide +kernel
theorem strip0_9686 : chunk (stripTest 0) 9686 167 = true := by decide +kernel
theorem strip0_9853 : chunk (stripTest 0) 9853 167 = true := by decide +kernel
theorem stripe0 : Span (stripTest 0) 0 10020 :=
  (join (join (join (join (join (paid strip0_0) (join (paid strip0_167) (paid strip0_334))) (join (join (paid strip0_501) (paid strip0_668)) (join (paid strip0_835) (paid strip0_1002)))) (join (join (join (paid strip0_1169) (paid strip0_1336)) (join (paid strip0_1503) (paid strip0_1670))) (join (join (paid strip0_1837) (paid strip0_2004)) (join (paid strip0_2171) (paid strip0_2338))))) (join (join (join (paid strip0_2505) (join (paid strip0_2672) (paid strip0_2839))) (join (join (paid strip0_3006) (paid strip0_3173)) (join (paid strip0_3340) (paid strip0_3507)))) (join (join (join (paid strip0_3674) (paid strip0_3841)) (join (paid strip0_4008) (paid strip0_4175))) (join (join (paid strip0_4342) (paid strip0_4509)) (join (paid strip0_4676) (paid strip0_4843)))))) (join (join (join (join (paid strip0_5010) (join (paid strip0_5177) (paid strip0_5344))) (join (join (paid strip0_5511) (paid strip0_5678)) (join (paid strip0_5845) (paid strip0_6012)))) (join (join (join (paid strip0_6179) (paid strip0_6346)) (join (paid strip0_6513) (paid strip0_6680))) (join (join (paid strip0_6847) (paid strip0_7014)) (join (paid strip0_7181) (paid strip0_7348))))) (join (join (join (paid strip0_7515) (join (paid strip0_7682) (paid strip0_7849))) (join (join (paid strip0_8016) (paid strip0_8183)) (join (paid strip0_8350) (paid strip0_8517)))) (join (join (join (paid strip0_8684) (paid strip0_8851)) (join (paid strip0_9018) (paid strip0_9185))) (join (join (paid strip0_9352) (paid strip0_9519)) (join (paid strip0_9686) (paid strip0_9853)))))))
theorem strip1_0 : chunk (stripTest 1) 0 167 = true := by decide +kernel
theorem strip1_167 : chunk (stripTest 1) 167 167 = true := by decide +kernel
theorem strip1_334 : chunk (stripTest 1) 334 167 = true := by decide +kernel
theorem strip1_501 : chunk (stripTest 1) 501 167 = true := by decide +kernel
theorem strip1_668 : chunk (stripTest 1) 668 167 = true := by decide +kernel
theorem strip1_835 : chunk (stripTest 1) 835 167 = true := by decide +kernel
theorem strip1_1002 : chunk (stripTest 1) 1002 167 = true := by decide +kernel
theorem strip1_1169 : chunk (stripTest 1) 1169 167 = true := by decide +kernel
theorem strip1_1336 : chunk (stripTest 1) 1336 167 = true := by decide +kernel
theorem strip1_1503 : chunk (stripTest 1) 1503 167 = true := by decide +kernel
theorem strip1_1670 : chunk (stripTest 1) 1670 167 = true := by decide +kernel
theorem strip1_1837 : chunk (stripTest 1) 1837 167 = true := by decide +kernel
theorem strip1_2004 : chunk (stripTest 1) 2004 167 = true := by decide +kernel
theorem strip1_2171 : chunk (stripTest 1) 2171 167 = true := by decide +kernel
theorem strip1_2338 : chunk (stripTest 1) 2338 167 = true := by decide +kernel
theorem strip1_2505 : chunk (stripTest 1) 2505 167 = true := by decide +kernel
theorem strip1_2672 : chunk (stripTest 1) 2672 167 = true := by decide +kernel
theorem strip1_2839 : chunk (stripTest 1) 2839 167 = true := by decide +kernel
theorem strip1_3006 : chunk (stripTest 1) 3006 167 = true := by decide +kernel
theorem strip1_3173 : chunk (stripTest 1) 3173 167 = true := by decide +kernel
theorem strip1_3340 : chunk (stripTest 1) 3340 167 = true := by decide +kernel
theorem strip1_3507 : chunk (stripTest 1) 3507 167 = true := by decide +kernel
theorem strip1_3674 : chunk (stripTest 1) 3674 167 = true := by decide +kernel
theorem strip1_3841 : chunk (stripTest 1) 3841 167 = true := by decide +kernel
theorem strip1_4008 : chunk (stripTest 1) 4008 167 = true := by decide +kernel
theorem strip1_4175 : chunk (stripTest 1) 4175 167 = true := by decide +kernel
theorem strip1_4342 : chunk (stripTest 1) 4342 167 = true := by decide +kernel
theorem strip1_4509 : chunk (stripTest 1) 4509 167 = true := by decide +kernel
theorem strip1_4676 : chunk (stripTest 1) 4676 167 = true := by decide +kernel
theorem strip1_4843 : chunk (stripTest 1) 4843 167 = true := by decide +kernel
theorem strip1_5010 : chunk (stripTest 1) 5010 167 = true := by decide +kernel
theorem strip1_5177 : chunk (stripTest 1) 5177 167 = true := by decide +kernel
theorem strip1_5344 : chunk (stripTest 1) 5344 167 = true := by decide +kernel
theorem strip1_5511 : chunk (stripTest 1) 5511 167 = true := by decide +kernel
theorem strip1_5678 : chunk (stripTest 1) 5678 167 = true := by decide +kernel
theorem strip1_5845 : chunk (stripTest 1) 5845 167 = true := by decide +kernel
theorem strip1_6012 : chunk (stripTest 1) 6012 167 = true := by decide +kernel
theorem strip1_6179 : chunk (stripTest 1) 6179 167 = true := by decide +kernel
theorem strip1_6346 : chunk (stripTest 1) 6346 167 = true := by decide +kernel
theorem strip1_6513 : chunk (stripTest 1) 6513 167 = true := by decide +kernel
theorem strip1_6680 : chunk (stripTest 1) 6680 167 = true := by decide +kernel
theorem strip1_6847 : chunk (stripTest 1) 6847 167 = true := by decide +kernel
theorem strip1_7014 : chunk (stripTest 1) 7014 167 = true := by decide +kernel
theorem strip1_7181 : chunk (stripTest 1) 7181 167 = true := by decide +kernel
theorem strip1_7348 : chunk (stripTest 1) 7348 167 = true := by decide +kernel
theorem strip1_7515 : chunk (stripTest 1) 7515 167 = true := by decide +kernel
theorem strip1_7682 : chunk (stripTest 1) 7682 167 = true := by decide +kernel
theorem strip1_7849 : chunk (stripTest 1) 7849 167 = true := by decide +kernel
theorem strip1_8016 : chunk (stripTest 1) 8016 167 = true := by decide +kernel
theorem strip1_8183 : chunk (stripTest 1) 8183 167 = true := by decide +kernel
theorem strip1_8350 : chunk (stripTest 1) 8350 167 = true := by decide +kernel
theorem strip1_8517 : chunk (stripTest 1) 8517 167 = true := by decide +kernel
theorem strip1_8684 : chunk (stripTest 1) 8684 167 = true := by decide +kernel
theorem strip1_8851 : chunk (stripTest 1) 8851 167 = true := by decide +kernel
theorem strip1_9018 : chunk (stripTest 1) 9018 167 = true := by decide +kernel
theorem strip1_9185 : chunk (stripTest 1) 9185 167 = true := by decide +kernel
theorem strip1_9352 : chunk (stripTest 1) 9352 167 = true := by decide +kernel
theorem strip1_9519 : chunk (stripTest 1) 9519 167 = true := by decide +kernel
theorem strip1_9686 : chunk (stripTest 1) 9686 167 = true := by decide +kernel
theorem strip1_9853 : chunk (stripTest 1) 9853 167 = true := by decide +kernel
theorem stripe1 : Span (stripTest 1) 0 10020 :=
  (join (join (join (join (join (paid strip1_0) (join (paid strip1_167) (paid strip1_334))) (join (join (paid strip1_501) (paid strip1_668)) (join (paid strip1_835) (paid strip1_1002)))) (join (join (join (paid strip1_1169) (paid strip1_1336)) (join (paid strip1_1503) (paid strip1_1670))) (join (join (paid strip1_1837) (paid strip1_2004)) (join (paid strip1_2171) (paid strip1_2338))))) (join (join (join (paid strip1_2505) (join (paid strip1_2672) (paid strip1_2839))) (join (join (paid strip1_3006) (paid strip1_3173)) (join (paid strip1_3340) (paid strip1_3507)))) (join (join (join (paid strip1_3674) (paid strip1_3841)) (join (paid strip1_4008) (paid strip1_4175))) (join (join (paid strip1_4342) (paid strip1_4509)) (join (paid strip1_4676) (paid strip1_4843)))))) (join (join (join (join (paid strip1_5010) (join (paid strip1_5177) (paid strip1_5344))) (join (join (paid strip1_5511) (paid strip1_5678)) (join (paid strip1_5845) (paid strip1_6012)))) (join (join (join (paid strip1_6179) (paid strip1_6346)) (join (paid strip1_6513) (paid strip1_6680))) (join (join (paid strip1_6847) (paid strip1_7014)) (join (paid strip1_7181) (paid strip1_7348))))) (join (join (join (paid strip1_7515) (join (paid strip1_7682) (paid strip1_7849))) (join (join (paid strip1_8016) (paid strip1_8183)) (join (paid strip1_8350) (paid strip1_8517)))) (join (join (join (paid strip1_8684) (paid strip1_8851)) (join (paid strip1_9018) (paid strip1_9185))) (join (join (paid strip1_9352) (paid strip1_9519)) (join (paid strip1_9686) (paid strip1_9853)))))))
theorem covered : Covers := by
  intro p hp
  match p with
  | 0 => exact stripe0
  | 1 => exact stripe1
  | _+2 => omega
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast

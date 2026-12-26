/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate31_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg32_0 : portion (spread 56 1171627163687833600 26 609 pick7) 0 = 1527703997116068563001188149951218220699940794396154987229744220 := (Fast.portion_eq 56 1171627163687833600 26 609 pick7 0).trans (by decide +kernel)
theorem seg32_1 : portion (spread 56 1171627163687833600 26 609 pick7) 500 = 45828078496272329882395960986992537883817517259144895662740779144 := (Fast.portion_eq 56 1171627163687833600 26 609 pick7 500).trans (by decide +kernel)
theorem seg32_2 : portion (spread 56 1171627163687833600 26 609 pick7) 1000 = 2255158735347814891484462826243041012033776791593320962018950 := (Fast.portion_eq 56 1171627163687833600 26 609 pick7 1000).trans (by decide +kernel)
theorem seg32_3 : portion (spread 56 1171627163687833600 26 609 pick7) 1500 = 58174267731194732305479569436065444685490383649601839 := (Fast.portion_eq 56 1171627163687833600 26 609 pick7 1500).trans (by decide +kernel)
theorem bill32 : Priced 56 1171627163687833600 109203197647724528 26 609 pick7 :=
  priced_join (by decide +kernel) seg32_0 seg32_1 seg32_2 seg32_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

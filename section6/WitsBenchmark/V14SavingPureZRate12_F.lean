/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate11_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg12_0 : portion (spread 55 1456947539635316992 22 604 pick4) 0 = 1785406393218900086936377697107740343720739644896564654144275680 := (Fast.portion_eq 55 1456947539635316992 22 604 pick4 0).trans (by decide +kernel)
theorem seg12_1 : portion (spread 55 1456947539635316992 22 604 pick4) 500 = 48228386418194600064968386977504613626929707834322685668665262421 := (Fast.portion_eq 55 1456947539635316992 22 604 pick4 500).trans (by decide +kernel)
theorem seg12_2 : portion (spread 55 1456947539635316992 22 604 pick4) 1000 = 2598118097756071027831998022184358046865192067318792202463597 := (Fast.portion_eq 55 1456947539635316992 22 604 pick4 1000).trans (by decide +kernel)
theorem seg12_3 : portion (spread 55 1456947539635316992 22 604 pick4) 1500 = 85632728820619080656264122101122531530202616480284586 := (Fast.portion_eq 55 1456947539635316992 22 604 pick4 1500).trans (by decide +kernel)
theorem bill12 : Priced 55 1456947539635316992 115332481799499744 22 604 pick4 :=
  priced_join (by decide +kernel) seg12_0 seg12_1 seg12_2 seg12_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate05_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg6_0 : portion (spread 54 1073789006295762304 28 620 pick1) 0 = 1363153681122083121602723981599045239413816149540984800908135174 := (Fast.portion_eq 54 1073789006295762304 28 620 pick1 0).trans (by decide +kernel)
theorem seg6_1 : portion (spread 54 1073789006295762304 28 620 pick1) 500 = 51675357041367766122258409451668097204336031331050175352853429972 := (Fast.portion_eq 54 1073789006295762304 28 620 pick1 500).trans (by decide +kernel)
theorem seg6_2 : portion (spread 54 1073789006295762304 28 620 pick1) 1000 = 4531980431134555327755406706595043160472128887836577493584462 := (Fast.portion_eq 54 1073789006295762304 28 620 pick1 1000).trans (by decide +kernel)
theorem seg6_3 : portion (spread 54 1073789006295762304 28 620 pick1) 1500 = 190824752474689143502997049489757226632574546073584045 := (Fast.portion_eq 54 1073789006295762304 28 620 pick1 1500).trans (by decide +kernel)
theorem bill6 : Priced 54 1073789006295762304 122312157385971264 28 620 pick1 :=
  priced_join (by decide +kernel) seg6_0 seg6_1 seg6_2 seg6_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

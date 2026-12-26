/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate08_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem seg9_0 : portion (spread 54 1073789006295762304 28 621 pick2) 0 = 1363153681122083121602723981599045239413816149540984800908135174 := (Fast.portion_eq 54 1073789006295762304 28 621 pick2 0).trans (by decide +kernel)
theorem seg9_1 : portion (spread 54 1073789006295762304 28 621 pick2) 500 = 54679791392182382329687243931503838929345661576515695275340271830 := (Fast.portion_eq 54 1073789006295762304 28 621 pick2 500).trans (by decide +kernel)
theorem seg9_2 : portion (spread 54 1073789006295762304 28 621 pick2) 1000 = 4958786976494800249453252558116401269781115375414191541528833 := (Fast.portion_eq 54 1073789006295762304 28 621 pick2 1000).trans (by decide +kernel)
theorem seg9_3 : portion (spread 54 1073789006295762304 28 621 pick2) 1500 = 208795536853029720621301631872734653090356145925837808 := (Fast.portion_eq 54 1073789006295762304 28 621 pick2 1500).trans (by decide +kernel)
theorem bill9 : Priced 54 1073789006295762304 129240895479478112 28 621 pick2 :=
  priced_join (by decide +kernel) seg9_0 seg9_1 seg9_2 seg9_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

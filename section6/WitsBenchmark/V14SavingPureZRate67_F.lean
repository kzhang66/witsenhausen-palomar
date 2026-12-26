/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate66_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick14 (i : Nat) : Nat × Nat := if 810 ≤ i then (810, 58570542540153120) else if 595 ≤ i then (595, 37057716556412862464) else (585, 51289015384148770816)

theorem seg67_0 : portion (spread 60 1566107937537272832 20 587 pick14) 0 = 2044200193352906051558729551206324964830313453332141526351299774 := (Fast.portion_eq 60 1566107937537272832 20 587 pick14 0).trans (by decide +kernel)
theorem seg67_1 : portion (spread 60 1566107937537272832 20 587 pick14) 500 = 37937073821368571707379751494909364897233382264751307777154141875 := (Fast.portion_eq 60 1566107937537272832 20 587 pick14 500).trans (by decide +kernel)
theorem seg67_2 : portion (spread 60 1566107937537272832 20 587 pick14) 1000 = 545980845745518093910123719559836136258145149899964906026800 := (Fast.portion_eq 60 1566107937537272832 20 587 pick14 1000).trans (by decide +kernel)
theorem seg67_3 : portion (spread 60 1566107937537272832 20 587 pick14) 1500 = 5278097888762796265775665584845732946285872718658652 := (Fast.portion_eq 60 1566107937537272832 20 587 pick14 1500).trans (by decide +kernel)
theorem bill67 : Priced 60 1566107937537272832 92194105976162240 20 587 pick14 :=
  priced_join (by decide +kernel) seg67_0 seg67_1 seg67_2 seg67_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

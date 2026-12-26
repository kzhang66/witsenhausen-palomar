/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureZRate45_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick10 (i : Nat) : Nat × Nat := if 675 ≤ i then (675, 4106112036146022400) else if 625 ≤ i then (625, 17504825822210015232) else if 620 ≤ i then (620, 20337706053236371456) else if 615 ≤ i then (615, 23629043311192395776) else if 610 ≤ i then (610, 27453031641859588096) else if 605 ≤ i then (605, 31895872228214026240) else if 600 ≤ i then (600, 37057716556412862464) else if 595 ≤ i then (595, 43054924052578582528) else if 590 ≤ i then (590, 50022685082328965120) else (585, 58118068441884729344)

theorem seg46_0 : portion (spread 58 1673543978743014656 19 588 pick10) 0 = 2055274136442861277647261013577980629586438348691529510447309899 := (Fast.portion_eq 58 1673543978743014656 19 588 pick10 0).trans (by decide +kernel)
theorem seg46_1 : portion (spread 58 1673543978743014656 19 588 pick10) 500 = 39371306272872531756176426455442600915532641300365345456063098924 := (Fast.portion_eq 58 1673543978743014656 19 588 pick10 500).trans (by decide +kernel)
theorem seg46_2 : portion (spread 58 1673543978743014656 19 588 pick10) 1000 = 874280935970629733541857596774949096179823576276521526120726 := (Fast.portion_eq 58 1673543978743014656 19 588 pick10 1000).trans (by decide +kernel)
theorem seg46_3 : portion (spread 58 1673543978743014656 19 588 pick10) 1500 = 13809684181123671660613803791155836453299289536736310 := (Fast.portion_eq 58 1673543978743014656 19 588 pick10 1500).trans (by decide +kernel)
theorem bill46 : Priced 58 1673543978743014656 95527397338915472 19 588 pick10 :=
  priced_join (by decide +kernel) seg46_0 seg46_1 seg46_2 seg46_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc

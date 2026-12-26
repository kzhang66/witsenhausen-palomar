/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWGeoExtra08

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

def extraBook : ℕ → ℕ
  | 121 => bandPlus121
  | 122 => bandPlus122
  | 123 => bandPlus123
  | 125 => bandPlus125
  | 126 => bandPlus126
  | 127 => bandPlus127
  | 129 => bandPlus129
  | 130 => bandPlus130
  | 131 => bandPlus131
  | n => cutBook n


def stretch (j : ℕ) := if 120 ≤ j ∧ j ≤ 131 then j else widen j

theorem stretch_box (j : ℕ) (hj : j ≤ 167) : j ≤ stretch j ∧ stretch j ≤ 167 := by
  unfold stretch widen
  split <;> omega

theorem extra_whole (n : ℕ) (h : n ≤ 42) :
    extraBook (4*n) = stripe (bandPrice (upperInv (4*n))) 1250 := by
  have h1 : extraBook (4*n) = cutBook (4*n) := by
    unfold extraBook
    split <;> first | rfl | omega
  rw [h1,cutBook,show 4*n/4=n by omega]
  exact completeBands _ h

theorem extra_partial (n : ℕ) (hl : 121 ≤ n) (hu : n ≤ 132) :
    extraBook n = stripe (bandPrice (upperInv n)) 1250 := by
  interval_cases n
  · exact plus121_ok.symm
  · exact plus122_ok.symm
  · exact plus123_ok.symm
  · exact extra_whole 31 (by decide)
  · exact plus125_ok.symm
  · exact plus126_ok.symm
  · exact plus127_ok.symm
  · exact extra_whole 32 (by decide)
  · exact plus129_ok.symm
  · exact plus130_ok.symm
  · exact plus131_ok.symm
  · exact extra_whole 33 (by decide)

theorem extra_ready (j : ℕ) : Ready extraBook (stretch j) := by
  refine ⟨band0_ok.symm,?_⟩
  intro k hk
  unfold q40
  rcases le_total (4*(k+1)) (stretch j+1) with h|h
  · rw [min_eq_left h]
    exact extra_whole _ hk
  rw [min_eq_right h]
  unfold stretch at *
  split <;> rename_i h1
  · exact extra_partial _ (by omega) (by omega)
  simp only [if_neg h1,widen] at h
  rw [show widen j+1=4*(j/4+1) by unfold widen;omega]
  exact extra_whole _ (by omega)

end Wits.Gaussian.V14.Geo

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10WinC
public import WitsBenchmark.W10XcS300
public import WitsBenchmark.W10XcS301
public import WitsBenchmark.W10XcS302
public import WitsBenchmark.W10XcS303
public import WitsBenchmark.W10XcS304
public import WitsBenchmark.W10XcS305
public import WitsBenchmark.W10XcS30
public import WitsBenchmark.W10XcS31
public import WitsBenchmark.W10XcW100
public import WitsBenchmark.W10XcZ0

@[expose] public section

/-! **The four E.19 premises of `theorem61_ten`**, closed by the ten windows with the packed segment tests. No module of the first proof's windows is imported. -/
open Wits.Gaussian.V14
namespace W10
set_option maxRecDepth 60000
/-- The four E.19 premises of `theorem61_ten`. -/
theorem premises (h₀ : ∃ W Ts, WeakRun 0 47 2 W Ts) (h₁ : ∃ W Ts, WeakRun 47 43 8 W Ts) (h₂ : ∃ W Ts, WeakRun 90 41 13 W Ts)
    (h₃ : ∃ W Ts, WeakRun 131 40 18 W Ts) (h₄ : ∃ W Ts, WeakRun 171 38 23 W Ts) (h₅ : ∃ W Ts, WeakRun 209 34 28 W Ts)
    (h₃₀ : ∃ W Ts, ArcRun 30 W Ts) (h₃₁ : ∃ W Ts, ArcRun 31 W Ts) (hN : ∃ W Ts, NearRun W Ts) (hM : ∃ W Ts, MotionRun W Ts) :
    (∀ g : Fin 6, ∃ rows, Merge.WeakWindow (Merge.weak g).1 (Merge.weak g).2.1 (Merge.weak g).2.2 rows) ∧ Need.LateArc ∧
      (∃ rows, Merge.NearWindow rows) ∧ ∃ rows, Outer.Debit.Common.Shell.MotionWindow rows := by
  refine ⟨weak_all fun g => ?_,late_arc h₃₀ h₃₁,?_,?_⟩
  · fin_cases g
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
  · obtain ⟨W,Ts,h⟩ := hN; exact ⟨_,h.near⟩
  · obtain ⟨W,Ts,h⟩ := hM; exact ⟨_,h.motion⟩
/-- `hE`: the six weak windows. -/
theorem hE : ∀ g : Fin 6, ∃ rows, Merge.WeakWindow (Merge.weak g).1 (Merge.weak g).2.1 (Merge.weak g).2.2 rows :=
  weak_all fun g => by
    fin_cases g
    · exact S300.closed
    · exact S301.closed
    · exact S302.closed
    · exact S303.closed
    · exact S304.closed
    · exact S305.closed
/-- `hL`: the old windows 30 and 31. -/
theorem hL : Need.LateArc := late_arc S30.closed S31.closed
/-- `hw`: the wide window. -/
theorem hw : ∃ rows, Merge.NearWindow rows := ⟨_,W100.window⟩
/-- `hz`: the motion window. -/
theorem hz : ∃ rows, Outer.Debit.Common.Shell.MotionWindow rows := ⟨_,Z0.window⟩
/-- **All four together.** -/
theorem e19 : (∀ g : Fin 6, ∃ rows, Merge.WeakWindow (Merge.weak g).1 (Merge.weak g).2.1 (Merge.weak g).2.2 rows) ∧ Need.LateArc ∧
    (∃ rows, Merge.NearWindow rows) ∧ ∃ rows, Outer.Debit.Common.Shell.MotionWindow rows := ⟨hE,hL,hw,hz⟩
end W10

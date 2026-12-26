/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightDens
public import WitsBenchmark.E17SrcFast

@[expose] public section

/-! E.17, light route: the table of E17SrcFast in the form of E17LightDens (`DT.OK`) and of `Tabs.OK.q`. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Src
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound

def srcDT : DT := ⟨flo,fhi,qTot⟩

theorem srcDT_ok {t : Tabs} (h₁ : t.qlo = qlo) (h₂ : t.qhi = qhi) : DT.OK t srcDT := by
  constructor
  rw [h₁,h₂]
  exact src_fast
theorem src_q {t : Tabs} (h₁ : t.qlo = qlo) (h₂ : t.qhi = qhi) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℤ, (t.qlo k:ℝ) ≤ κ*Q₀ ((k:ℝ)/2000) ∧ κ*Q₀ ((k:ℝ)/2000) ≤ t.qhi k := by
  obtain ⟨κ,h,_,hk⟩ := src_fast
  rw [h₁,h₂]
  exact ⟨κ,h,fun k => (hk k).1⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end

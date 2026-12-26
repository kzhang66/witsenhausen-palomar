/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightPack
public import WitsBenchmark.E17SrcDT

@[expose] public section

/-! E.17, light route: the tables of the four producers as one `Box`, for ANY tables with the stated properties. The module E17CertBox is
this statement for the final tables of `columns` and `risks`. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open MeasureTheory

def boxWith (t : Tabs) (r : RTabs) (a : ℤ → ℤ) : Box := ⟨t,srcDT,r,⟨a⟩⟩

theorem boxWith_ok {t : Tabs} {r : RTabs} {a : ℤ → ℤ} (ht : t.OK) (h₁ : t.qlo = Src.qlo) (h₂ : t.qhi = Src.qhi) (hr : r.OK)
    (ha : ∀ (k : ℤ) (w : ℕ), w ≤ 512 → ∀ (Φ : Measure ℝ) (r : ℝ), absentPacket Φ r → r ≤ Real.exp (xr k w) →
      halfPaid Φ ≤ rd (chordUp w (a k) (a (k+1)))) : (boxWith t r a).OK :=
  ⟨ht,srcDT_ok h₁ h₂,hr,⟨ha⟩⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end

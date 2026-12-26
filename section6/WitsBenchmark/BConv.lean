/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RefPrice_T

@[expose] public section

set_option autoImplicit false
/-! The only consequence of the V14Conv family used later is the upper bound below. It follows from
the closed benchmark price, so the whole family (series, packed products and bills) is not needed. -/
noncomputable section
namespace Wits.Gaussian.V14.Red
open Parameters Reference
theorem optimum_eq {p : Parameters} (hk : p.k = 0.2) (hs : p.σ = 5) : p.optimum = classical.optimum := by
  obtain ⟨k,σ,h₁,h₂,x⟩ := p
  have hk' : k = 1/5 := by rw [show k = 0.2 from hk]; norm_num
  have hs' : σ = 5 := hs
  subst hk'; subst hs'
  rfl
/-- takes the place of Packed.classical_upper -/
theorem classical_upper {p : Parameters} (hk : p.k = 0.2) (hs : p.σ = 5) : p.optimum ≤ 0.166922311 := by
  rw [optimum_eq hk hs]
  exact Reference.Rule.Block.Half.eq_6_6_right.le.trans (by norm_num)
end Wits.Gaussian.V14.Red

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketPattern

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {S : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem sharpen (hh : Pattern μ S a) (hw : Radius S a w)
    (hc : Estimate w t k) (hx : x ∈ S) (hd : |x-a| ≤ t) :
    k ≤ deriv (deriv (R (post μ))) x/2 := by
  obtain ⟨ν,σ,τ,hν,hσ,hτ,A,m,n,hm,hs,hp⟩ := hh
  obtain ⟨h0,h1,o,i,od,om,ob,id',im,ib,kt,kt'⟩ := hc
  have hu : 1*(x-a) ≤ t := by linarith only [(abs_le.mp hd).2]
  have hv : -1*(x-a) ≤ t := by linarith only [(abs_le.mp hd).1]
  have method (p q : Side) (hp : Far (rebase σ x) 1 p ∧ m ≤ p.ratio*A)
      (hq : Far (rebase τ x) (-1) q ∧ n ≤ q.ratio*A)
      (ep : p.back=w+t) (eq : q.back=w+t)
      (hk : k ≤ 1-2*w^2-(budget p w+budget q w)) :
      k ≤ deriv (deriv (R (post μ))) x/2 := by
    have hy : Population (rebase μ x) (rebase ν x) (rebase σ x) (rebase τ x)
        A m n w (w+(x-a)) p q :=
      ⟨shift_mass hm x,shift_band hs h0 h1 hw hx,hp.1,hq.1,hp.2,hq.2,
      by linarith only [hu,ep],by linarith only [hv,eq]⟩
    exact hk.trans (lemma_S4_2 hy).2.2
  rcases hp with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
  · exact method o i (exposed_side h hx hu od om) (protected_side j hv id' im) ob ib kt
  · exact method i o (protected_side h hu id' im) (exposed_side j hx hv od om) ib ob
      (by rw [add_comm (budget i w)]; exact kt)
  exact method i i (protected_side h hu id' im) (protected_side j hv id' im) ib ib kt'

end Wits.Gaussian.Local.Scatter.Narrow

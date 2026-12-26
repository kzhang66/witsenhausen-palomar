/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingAverage
public import WitsBenchmark.V14SavingWSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

open Central

def gainCell (p : Parameters) (a b v V D t g l : ℝ) (B P U : ℕ → ℝ) :=
  (1-l)*v-(Wsum g l t P U+1/10^6*t)-0.08*t*(D-(25*dens p b/Geo.tail p b-b))-
    0.04*t^2-Aupper p a V B

theorem rounded_gain (hT : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (hgap : g ≤ u-leftSignal T r) (hg : 3.5 ≤ g)
    (ha : a ≤ r) (hb : r ≤ b) (hd : 0 ≤ u-r) (hD : u-r ≤ D) (hD' : D ≤ 32)
    (hv : v ≤ R (p.fit T) u) (hV : R (p.fit T) u ≤ V)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (h₅ : Trace.U p.source (Iic r) T u 5 ≤ 10.4*3.01*exp (-3.5*5.8))
    (B P U : ℕ → ℝ)
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hU : ∀ i < 2000, Trace.U p.source (Iic r) T u (node i) ≤ U i)
    (hB : ∀ i ≤ 320, A (R (p.fit T)) T r u (knot i) ≤ B i) :
    gainCell p a b v V D t g l B P U ≤ 0 := by
  have hx := pair hT
  have ht₀ : 0 < t := by linarith
  have hl₀ : 0 < l := by linarith
  have hg₀ : 0 < g := by linarith
  have h₁ := gain_necessary hx hk hgap ho ht₀ hl₀ hg₀
  obtain ⟨hpos,hanti⟩ := U_anti (p:=p) hx.1.sig (switch_order hx ho hgap).1 hg₀
  have h₂ := sum_payment hanti hpos hg ht ht' hl h₀ hl₁ h₅ P U hP hU
  have h₃ := lower_mean hp hb
  have hq := (Remote.canonical_policy hT).opt
  rw [hk] at hq ho
  have hm : Measurable (R (p.fit T)) := (actual hT).diff.continuous.measurable
  have h₄ := saved hp (R_nn _) hm hx.1.sig hq ho ha hd (hD.trans hD') hV B hB
  exact (endpoints hl₁ ht₀.le hv hD h₃ h₂.le h₄).trans h₁

end Wits.Gaussian.V14.Saving

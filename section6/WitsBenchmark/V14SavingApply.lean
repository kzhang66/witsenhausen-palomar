/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingWitness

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
theorem finite_gain (hT : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (hgap : g ≤ u-leftSignal T r) (hg : 3.5 ≤ g) (hg' : g ≤ 10.4)
    (ha : a ≤ r) (hb : r ≤ b) (hd : 0 ≤ u-r) (hD : u-r ≤ D) (hD' : D ≤ 32)
    (hv : v ≤ R (p.fit T) u) (hV : R (p.fit T) u ≤ V)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (B P W : ℕ → ℝ)
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hW : ∀ i < 2000, WCell g V l t i (W i))
    (hB : ∀ i ≤ 320, A (R (p.fit T)) T r u (knot i) ≤ B i) :
    (1-l)*v-(upperMass P W+1/10^6*t)-0.08*t*(D-(25*dens p b/Geo.tail p b-b))-
      0.04*t^2-Aupper p a V B ≤ 0 := by

  have h₁ := must_propagate (pair hT) ho hg hg' hgap hV (by linarith) ht' hl₁
    (hW 1999 (by decide))
  have h₂ := finite_price (pair hT) ho (by linarith) hgap hV (by linarith) hP hW
  have h₃ := rounded_gain hT hp hk ho hgap hg ha hb hd hD hD' hv hV ht ht'
    hl h₀ hl₁ h₁ B P (fun i => Trace.U p.source (Iic r) T u (node i)) hP
    (fun _ _ => le_rfl) hB
  unfold gainCell at h₃
  linarith only [h₂,h₃]

end Wits.Gaussian.V14.Saving

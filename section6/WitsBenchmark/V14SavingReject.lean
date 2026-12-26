/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingRowBridge
public import WitsBenchmark.V14SavingMillsExact
public import WitsBenchmark.V14SavingValidity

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

open PacketEstimate Hard.Price

theorem reject {n : ℕ} (hn : n < 11963)
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (he : Geo.Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hl : l ≤ a)
    (hc : Matches n a (r-a) (T r-r) (R (p.fit T) (T r)))
    (h₁ : TraceCap n) (h₂ : KnotCap p n) : False := by
  have hs := through11963 n hn
  obtain ⟨C,U,H,W,hC,hU,hH,hW,hg⟩ := charges n hs h₁ (means_proven hp n hn) h₂
  obtain ⟨_,hl₁,hl₂,hl₃⟩ := selected_valid n hs
  obtain ⟨h₃,h₄,h₅,ha,hb,hd,hD,hD',hD'',hv,hV,ht₁,ht₂⟩ := bounds hn he hr hl hc
  have ho := (Remote.canonical_policy ht).opt r
  have ho' := ho
  rw [hk] at ho'
  have hu := finite_gain ht hp hk ho h₃ h₄ h₅ ha hb he.positive.le hD' hD'' hv hV
    ht₁ ht₂ hl₁ hl₃ hl₂.le U H W hH hW
    (fun i hi => (integer_lower ht hk ho' hV hd hD C hC hi).trans (hU i hi))
  exact (not_lt.mpr hu) (lt_trans (by norm_num : (0:ℝ)<0.0012439) hg)

end Wits.Gaussian.V14.Saving

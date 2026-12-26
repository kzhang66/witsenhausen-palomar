/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSharp

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q v₀ : ℝ}

theorem branch_mix (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ≤ 4.2) (h0 : a ∈ Icc (4:ℝ) 11.4) (h1 : 1.5 ≤ q)
    (hw : Windows T a q) (hs : Split T a) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hv : 6.19 ≤ v) (hB : φ (a+v) (a+z) ≤ B) :
    let P := Packet.P p.source (Iic (a+q)) T (a+z)
    let H := Packet.H p.source (Iic (a+q)) T (a+z)
    let U := envelope p A Q y
    let θ := v*B/(U+B)
    let F := harm P (φ (a+v) (a+z))*(a+v-H)^2
    F ≤ (v+0.621)^2*harm U B ∧ (max (2/y) 0.5 ≤ θ → F ≤ v^2*harm U B) := by
  have h2 : Q ∈ Icc (0:ℝ) 4.2 := ⟨by linarith,hQ⟩
  have hu := prefix_bound ht.1.sig hp ha hq h2 hw hy hc
  have hP := (density_data ht (a+q)).2 (a+z)
  have hφ := phi_pos (a+v) (a+z)
  have hl := posterior_lower ht hp h0 ⟨h1,hq.trans hQ⟩ hw hs (hc.trans hy)
  have hT (x) (h : x<a+q) : T x ≤ a+0.72 := by
    rcases le_total x a with hx|hx
    · linarith [hw.prior x hx]
    have hg := gamma_spec (show x-a ∈ Icc (0:ℝ) 4.2 by constructor <;> linarith)
    linarith [(hw.active x ⟨hx,h⟩).2,hg.1.2]
  have hh := kept_upper (source_halves p (a+q)).1 ht.1.sig hT (a+z)
  dsimp only
  constructor
  · rw [show a+v-Packet.H p.source (Iic (a+q)) T (a+z) =
      v-(Packet.H p.source (Iic (a+q)) T (a+z)-a) by ring]
    exact crude_mix hP hφ hu hB hl (by linarith)
  intro h
  have h3 := (le_max_right _ _).trans h
  have h4 := (div_le_iff₀ (by linarith : 0 < y)).mp ((le_max_left _ _).trans h)
  exact sharp_mix hP hφ (hP.trans_le hu) hB rfl (retained_cost ht hp ha hq h2 hw hy hc h3 h4)

theorem displaced_pdf (hd : 0 ≤ d) (hv : d ≤ |z-v|) :
    φ (a+v) (a+z) ≤ bell d := by
  have he : φ (a+v) (a+z) = bell |z-v| := by
    rw [φ,bell,normalize,normalize]
    unfold W
    rw [zero_sub,neg_sq,sq_abs]
    ring_nf
  rw [he]
  exact bell_order hd hv

theorem observation_box (hz : z ∈ Icc y (y+0.01)) :
    φ (a+v) (a+z) ≤ bell (max 0 (max (y-v) (v-(y+0.01)))) := by
  apply displaced_pdf (le_max_left _ _)
  exact max_le (abs_nonneg _) (max_le (by linarith [hz.1,le_abs_self (z-v)])
    (by linarith [hz.2,neg_le_abs (z-v)]))

end Wits.Gaussian.V14.Geo

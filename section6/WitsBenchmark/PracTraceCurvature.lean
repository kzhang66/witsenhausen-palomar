/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceSpan

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

open Trace
def Columns (c α β : ℝ) := 0.04 ≤ α*(0.04+c) ∧ 0 ≤ c ∧ α < 1 ∧ α ≤ β*(1-α)

theorem trace_rows : Columns 0.39438 0.093 0.103 ∧ Columns 0.50850 0.074 0.080 ∧
    Columns 0.42089 0.087 0.096 := by norm_num [Columns]

theorem advance_by_curvature (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ho : Opt 0.04 (R h) r u) (hr : r < u) (hu : R h u < 0.35)
    (hq : u ≤ q) (he : 0 < deriv (R h) q)
    (hcurv : ∀ w ∈ Icc u q, c < deriv (deriv (R h)) w/2) (ha : Columns c α β) :
    ∃ b, b < q ∧ TraceProfile (R h) r u b α β := by
  obtain ⟨b,h1,h2,h3,h4,h5,_,h7,h8⟩ := trace_advance hc hm hb hg ho hr hu
  have hf := forced hc hm hb hg
  have h9 := center_before hf h1 h2 hq he
  have hub := sub_pos.mp h3.1
  have hk : (0:ℝ)<0.04 := by norm_num
  obtain ⟨w,hw⟩ := (h5 b ⟨hr.trans hub,le_rfl⟩).1.exists
  have hopt : Opt 0.04 (R h) b b := wins_every hc hm hb hg h1 hw ▸ hw
  have hbound (y : ℝ) (hy : y ∈ Icc r b) : AnalyticAt ℝ (inverseBranch (R h) b) y ∧
      0 < deriv (inverseBranch (R h) b) y ∧ deriv (inverseBranch (R h) b) y < α := by
    have hex : ∃ v, Opt 0.04 (R h) y v ∧ v ∈ basin (R h) b ∧ u ≤ v ∧ v ≤ b := by
      rcases hy.1.eq_or_lt with he'|he'
      · subst y; exact ⟨u,ho,h2,le_rfl,hub.le⟩
      obtain ⟨v,hv⟩ := (h5 y ⟨he',hy.2⟩).1.exists
      refine ⟨v,hv,(h5 y ⟨he',hy.2⟩).2 v hv,ordered hk he' ho hv,?_⟩
      rcases hy.2.eq_or_lt with hey|hey
      · subst y; exact (wins_every hc hm hb hg h1 hv).le
      exact ordered hk hey hv hopt
    obtain ⟨v,hv,hi,hl,hh⟩ := hex
    obtain ⟨_,ha',hp,hmul⟩ := active_inverse hc hm hb hg hi hv
    refine ⟨ha',hp,?_⟩
    apply lt_of_mul_lt_mul_left _ (add_nonneg hk.le ha.2.1)
    linarith only [hmul,ha.1,mul_pos (sub_pos.mpr (hcurv v ⟨hl,hh.trans h9.le⟩)) hp]
  exact ⟨b,h9,h1,h2,hub,h4,h7,h8,h5,hbound,ratio_by_slope hr hub h7 h8 hbound ha.2.2.1 ha.2.2.2⟩

end Wits.Gaussian.Local.Low

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTracePersist
public import WitsBenchmark.PracTracePrice_M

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

variable {t θ ρ μ ℓ : ℝ}

theorem start_price (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hx : x ∈ Icc (0:ℝ) 1.21)
    (hu : Opt 0.04 (R (p.fit T)) (a+x) u) :
    R (p.fit T) a + 0.032*x^2 ≤ row 0.04 (R (p.fit T)) (a+x) u := by
  apply near_price _ hx.1 (basic_center ht ha) hu
  intro y hy
  have h1 := start_analytic ht ha hr (x:=y) ⟨hy.1,hy.2.trans hx.2⟩
  obtain ⟨w,hw⟩ := h1.1.1.exists
  exact ⟨w,hw,(h1.2.2.2.2.2 w hw).2⟩

def rowWindow (f : ℝ → ℝ) (a L l r : ℝ) :=
  {x | x ∈ Icc 0 L ∧ ∃ u ∈ Icc (a+l) (a+r), Opt 0.04 f (a+x) u}

theorem window_closed (hf : Continuous f) (a L l r : ℝ) : IsClosed (rowWindow f a L l r) := by
  let S := (Icc (0:ℝ) L) ×ˢ Icc (a+l) (a+r)
  let U := {p : ℝ × ℝ | Opt 0.04 f (a+p.1) p.2}
  have hu : IsClosed U := by
    have he : U = ⋂ w : ℝ, {p : ℝ × ℝ | row 0.04 f (a+p.1) p.2 ≤ row 0.04 f (a+p.1) w} := by
      ext
      simp [U,Opt]
    rw [he]
    apply isClosed_iInter
    intro w
    unfold row
    exact isClosed_le (by fun_prop) (by fun_prop)
  have he : rowWindow f a L l r = Prod.fst '' (S ∩ U) := by
    ext y
    constructor
    · rintro ⟨hy,u,hu,ho⟩
      exact ⟨(y,u),⟨⟨hy,hu⟩,ho⟩,rfl⟩
    rintro ⟨⟨z,u⟩,⟨⟨hz,hu⟩,ho⟩,rfl⟩
    exact ⟨hz,u,hu,ho⟩
  rw [he]
  exact (((isCompact_Icc.prod isCompact_Icc).inter_right hu).image continuous_fst).isClosed

theorem near_coords (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hx : x ∈ Icc (0:ℝ) 5.75)
    (hu : Opt 0.04 (R (p.fit T)) (a+x) u) :
    0 ≤ u-a ∧ u-a ≤ 12 := by
  constructor
  · letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
    rcases hx.1.eq_or_lt with he|he
    · rw [← he,add_zero] at hu
      have hh := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
        (Remote.canonical_policy ht).recv ha hu
      exact sub_nonneg.mpr hh.ge
    exact sub_nonneg.mpr (ordered (by norm_num) (lt_add_of_pos_right _ he) (basic_center ht ha) hu)
  by_contra! h
  have hv := hu a
  unfold row at hv
  have h0 : 6.25 ≤ u-(a+x) := by linarith only [h,hx.2]
  linarith only [hv,hr,R_nn (p.fit T) u,pow_le_pow_left₀ (by norm_num) h0 2,
    pow_le_pow_left₀ hx.1 hx.2 2]

end Wits.Gaussian.Local.Low

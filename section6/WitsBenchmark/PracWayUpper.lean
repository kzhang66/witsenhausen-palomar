/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayTransport
public import WitsBenchmark.PracWayAverage
public import WitsBenchmark.PracWayPhysical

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

open Trace
theorem envelope_zero (p : Parameters) (hy : 0 ≤ y) :
    (∫ x, signEnvelope (upperFar p y) y x ∂p.source) = 0 := by
  rw [(env_int p hy _).2]
  have h1 := rightQ_pos p 25
  have h2 := rightQ_drop p
  have h3 : 0 < beforePart y := Real.exp_pos _
  unfold upperFar
  rw [div_sub_one h1.ne']
  field_simp
  ring

theorem far_score (ht : T ∈ p.canonical) (hs : p.σ=5) (hb : 25 ≤ a)
    (hf : FarSignals T a) (hy : 0 ≤ y) :
    p.fit T (a+y)-a ≤ upperFar p y := by
  have hc := far_pos p hy
  have hi := score_int (ν:=p.source) ht.1.sig a y (upperFar p y)
  have hj := (env_int p hy (upperFar p y)).1
  have he := sign_envelope hy hc
  have hq := signed_shift hs (sub_nonneg.mpr hb) hi hj
    (score_envelope hf hy hc) he.1 he.2 (envelope_zero p hy).le
  simp_rw [height_score] at hq
  rw [integral_neg,neg_nonpos,(term_formula ht.1.sig _ _ _).2,le_div_iff₀ (Wpos _ _),zero_mul] at hq
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hm := nonneg_of_mul_nonneg_left hq (Zpos _ _)
  change post (p.source.map T) (a+y)-a ≤ _
  linarith only [hm]

theorem eq_S4_19 (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hb : 25 ≤ a) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hl : r ≤ a-2.5) (hw : a-T r ≤ 0.46) (hx : Reaches (R (p.fit T)) a) (y : ℝ) :
    p.fit T (a+y)-a ≤ upperFar p (max 0 y) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  apply le_trans _ (far_score ht hs hb (known_signals ht hk ha hr hl hw hx) (le_max_left 0 y))
  exact sub_le_sub (post_mono _ (add_le_add le_rfl (le_max_right 0 y))) le_rfl

end Wits.Gaussian.Local.Low

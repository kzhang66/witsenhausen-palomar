/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracStationary
public import WitsBenchmark.PracSides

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

def scalar (d W : ℝ) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ (∀ z, 0 < penalty d q z) ∧ Integrable (quotient d q) noise ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 3.45/d →
      0.08*t-0.04-(0.04-0.038425-0.003*W)*t^2-0.000004*d^2*t^4 ≤ cq d q+q*W

theorem tilt_of_scalar (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : deriv (R h) a=0) (hs : scalar |u-a| (balance h a)) :
    TiltCertificate h a u := by
  obtain ⟨e,he,he'⟩ : ∃ e : ℝ, |e| = 1 ∧ a+e*|u-a|=u := by
    rcases le_total a u with h|h
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg (sub_nonneg.mpr h)];ring⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos (sub_nonpos.mpr h)];ring⟩
  obtain ⟨q,_,hp,hi,hq⟩ := hs
  obtain ⟨hv,hb',hg'⟩ := turn_growth hc hb hg he a
  have hh := tilt_lower hv hb' hg' (turn_score hc hb hg he ha) hp hi
  rw [turn_balance hc he,turn_risk hc he,he'] at hh
  exact ⟨_,q,hh,hq⟩

theorem actual_rows (ht : T ∈ p.canonical)
    (hs : ∀ d W : ℝ, 0 < d → d < 0.96 → 0 ≤ W → W ≤ 0.16 → scalar d W) (a : ℝ)
    (ha : Center (R (p.fit T)) a) (ha' : R (p.fit T) a < 0.16) :
    let h := p.fit T
    (∀ u x, u ∈ basin (R h) a ∨ 0.35 ≤ R h u ∧ |u-a| ≤ 4 →
      target (balance h a) |x-a| ≤ R h u + 0.04*(x-u)^2) ∧
    (rightPart h a < 0.0145 → ∀ u ∈ Icc (a+4) (a+5.2), 0.45 ≤ R h u) ∧
    (leftPart h a < 0.0145 → ∀ u ∈ Icc (a-5.2) (a-4), 0.45 ≤ R h u) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hm : Monotone (p.fit T) := post_mono _
  obtain ⟨B,hb,hg⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |p.fit T y| ≤ 2*|y|+B :=
    ⟨_,by have := p.hs;positivity,(Remote.canonical_policy ht).recv⟩
  refine ⟨fun u x hu => all_rows_of_tilt hc hm hb hg ha ha' ?_ hu x,guard hc hb hg a⟩
  intro z _ h0 h1
  have hh := accounted hc hb hg a
  exact tilt_of_scalar hc hb hg ha.2 (hs _ _ h0 h1 hh.1 (hh.2.1.trans ha'.le))

end Wits.Gaussian.Local.Low

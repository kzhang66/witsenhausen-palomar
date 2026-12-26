/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracSpanAll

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

theorem all_scalar (d W : ℝ) (hd : 0 < d) (hb : d ≤ 0.96)
    (hw : 0 ≤ W) (hu : W ≤ 0.16) : scalar d W := by
  apply GridBound.all_windows d W hd
  · simpa using hd.le
  · norm_num [GridBound.mesh]
    linarith
  · simpa using hw
  · norm_num
    linarith

theorem lemma_S1_1 (ht : T ∈ p.canonical) (a : ℝ)
    (ha : Center (R (p.fit T)) a) (ha' : R (p.fit T) a < 0.16) :
    let h := p.fit T
    (∀ u x, u ∈ basin (R h) a ∨ 0.35 ≤ R h u ∧ |u-a| ≤ 4 →
      target (balance h a) |x-a| ≤ R h u + 0.04*(x-u)^2) ∧
    (rightPart h a < 0.0145 → ∀ u ∈ Icc (a+4) (a+5.2), 0.45 ≤ R h u) ∧
    (leftPart h a < 0.0145 → ∀ u ∈ Icc (a-5.2) (a-4), 0.45 ≤ R h u) :=
  actual_rows ht (fun d W hd hb => all_scalar d W hd hb.le) a ha ha'

theorem general_rows (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : Center (R h) a) (ha' : R h a < 0.16) :
    (∀ u x, u ∈ basin (R h) a ∨ 0.35 ≤ R h u ∧ |u-a| ≤ 4 →
      target (balance h a) |x-a| ≤ R h u + 0.04*(x-u)^2) ∧
    (rightPart h a < 0.0145 → ∀ u ∈ Icc (a+4) (a+5.2), 0.45 ≤ R h u) ∧
    (leftPart h a < 0.0145 → ∀ u ∈ Icc (a-5.2) (a-4), 0.45 ≤ R h u) := by
  refine ⟨fun u x hu => all_rows_of_tilt hc hm hb hg ha ha' ?_ hu x,guard hc hb hg a⟩
  intro z _ h0 h1
  have hh := accounted hc hb hg a
  exact tilt_of_scalar hc hb hg ha.2 (all_scalar _ _ h0 h1.le hh.1 (hh.2.1.trans ha'.le))

end Wits.Gaussian.Local.Low

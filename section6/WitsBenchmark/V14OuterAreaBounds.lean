/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterIntegralBracket

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

def coord (x : ℤ) : ℝ := (x:ℝ)/1000

def positiveCheck (x a b : ℤ) : Prop := 0 ≤ x ∧ 0 ≤ a ∧ 0 ≤ b ∧
  tested x.toNat x.toNat a.toNat b.toNat

def areaCheck (x a b : ℤ) : Prop :=
  if x < 0 then positiveCheck (-x) (-b) (-a) else positiveCheck x a b

instance (x a b : ℤ) : Decidable (areaCheck x a b) := by
  unfold areaCheck positiveCheck tested
  infer_instance

def scaled (x : ℝ) := (unitsH:ℝ) * Harea x

theorem scaled_mono : Monotone scaled :=
  fun _ _ h => mul_le_mul_of_nonneg_left (area_mono h) units_positive.le

theorem positive_bound {x a b : ℤ} (h : positiveCheck x a b) :
    (a:ℝ) ≤ scaled (coord x) ∧ scaled (coord x) ≤ b := by
  obtain ⟨hx,ha,hb,ht⟩ := h
  have he {u : ℤ} (hu : 0 ≤ u) : (u.toNat:ℝ) = (u:ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hu]
  have hh := bracketing ht le_rfl le_rfl
  unfold boundedH valH at hh
  rw [he ha,he hx,he hb] at hh
  simpa only [gridH,Nat.cast_pow,Nat.cast_ofNat,show (10:ℝ)^3=1000 by norm_num]
    using! hh

theorem area_bound {x a b : ℤ} (h : areaCheck x a b) :
    (a:ℝ) ≤ scaled (coord x) ∧ scaled (coord x) ≤ b := by
  unfold areaCheck at h
  split at h
  · have he := positive_bound h
    rw [show coord (-x) = -coord x by unfold coord;push_cast;ring,scaled,area_reflect,
      mul_neg,Int.cast_neg,Int.cast_neg] at he
    exact ⟨le_of_neg_le_neg he.2,le_of_neg_le_neg he.1⟩
  · exact positive_bound h

theorem chord {x : ℝ} {l h y₁ y₂ y₃ y₄ : ℤ} (hl : coord l ≤ x) (hh : x ≤ coord h)
    (ha : areaCheck l y₁ y₂) (hb : areaCheck h y₃ y₄) :
    (y₁:ℝ) ≤ scaled x ∧ scaled x ≤ y₄ :=
  ⟨(area_bound ha).1.trans (scaled_mono hl),(scaled_mono hh).trans (area_bound hb).2⟩

end Rows

end Wits.Gaussian.V14.Outer

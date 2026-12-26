/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterReflect12
public import WitsBenchmark.V14OuterCellLaw
public import WitsBenchmark.V14OuterEndpoints

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve
variable {c : Cut → ℝ} {f : Frame} {p : Parameters}

def laws (p : Parameters) (c : Cut → ℝ) (i : Cell) := cellLaw p (c i.castSucc) (c i.succ)
instance (p : Parameters) (c : Cut → ℝ) (i : Cell) : IsFiniteMeasure (laws p c i) := by
  unfold laws;infer_instance

theorem positive (hc : Cuts f c) (p : Parameters) (i : Cell) : laws p c i ≠ 0 := by
  intro he
  have hz : p.source (Ioc (c i.castSucc) (c i.succ)) = 0 := by
    have hh := congrArg (fun m : Measure ℝ => m univ) he
    simpa [laws,cellLaw] using hh
  have hn := gaussianReal_absolutelyContinuous' 0 p.Vpos hz
  rw [Real.volume_Ioc,ENNReal.ofReal_eq_zero] at hn
  exact not_lt_of_ge hn (sub_pos.mpr (hc.sep i))

theorem mass_eq (hp : p.σ = 5) (hc : Cuts f c) (i : Cell) :
    weights (laws p c) i = massUnit p * length c i :=
  cell_mass hp (hc.sep i).le

theorem chain_up (hp : p.σ = 5) (hc : Cuts f c) (h : Assessed f) :
    Monotone (fun i => weights (laws p c) i * (f.prefixUp i:ℝ)) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro k
  simp only [mass_eq hp hc,←h.geometry.2.1 k,Nat.cast_mul]
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (left_step hc (h.upper k)) (massUnit_pos p).le)
    (Nat.cast_nonneg (α:=ℝ) (f.prefixUp k.castSucc))
  exact he.trans_eq (by ring)

theorem chain_down (hp : p.σ = 5) (hc : Cuts f c) (h : Assessed f) :
    Monotone (fun i => -(weights (laws p c) i / (f.prefixDown i:ℝ))) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro k
  have hm (i : Cell) : 0 < (f.prefixDown i:ℝ) := by exact_mod_cast (h.geometry.2.2.2.1 i).2
  rw [neg_le_neg_iff,div_le_div_iff₀ (hm _) (hm _)]
  simp only [mass_eq hp hc,←h.geometry.2.2.1 k,Nat.cast_mul]
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (right_step hc (h.lower k)) (massUnit_pos p).le)
    (Nat.cast_nonneg (α:=ℝ) (f.prefixDown k.castSucc))
  exact he.trans_eq (by ring)

theorem covered (hp : p.σ = 5) (hc : Cuts f c) (h : Assessed f) (i : Cell) :
    Covers (frameInput f) (weights (laws p c)) i := by
  intro j _
  have hi : 0 < weights (laws p c) i :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (positive hc p i)) (measure_ne_top _ _)
  simp only [frameInput]
  split
  · next hj =>
    have hp' : 0 < (f.prefixUp j:ℝ) := by exact_mod_cast (h.geometry.2.2.2.1 j).1
    rw [div_le_div_iff₀ hi hp',mul_comm (f.prefixUp i:ℝ)]
    exact chain_up hp hc h hj.le
  · next hj =>
    have hp' : 0 < (f.prefixDown i:ℝ) := by exact_mod_cast (h.geometry.2.2.2.1 i).2
    rw [div_le_div_iff₀ hi hp',mul_comm (f.prefixDown j:ℝ)]
    have hq : 0 < (f.prefixDown j:ℝ) := by exact_mod_cast (h.geometry.2.2.2.1 j).2
    exact (div_le_div_iff₀ hq hp').mp (neg_le_neg_iff.mp (chain_down hp hc h (le_of_not_gt hj)))

theorem all_tables (hp : p.σ = 5) (hc : Cuts f c) (h : Assessed f) (i : Cell) :
    Table (weights (laws p c)) (frameInput f).D (frameInput f).W i :=
  to_table (covered hp hc h i) (h.rows i)

end Rows.Twelve

end Wits.Gaussian.V14.Outer

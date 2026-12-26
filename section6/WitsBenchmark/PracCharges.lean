/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEnvelope
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low

theorem Nice.cases {s : ℝ → Prop} [DecidablePred s] (hs : MeasurableSet {x | s x})
    (hf : Nice f) (hh : Nice h) : Nice (fun z => if s z then f z else h z) := by
  apply (hf.abs.add hh.abs).le (Measurable.ite hs hf.1 hh.1)
  intro z
  split
  · exact le_add_of_nonneg_right (abs_nonneg _)
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem Nice.positive (hf : Nice f) : Nice (fun z => max (f z) 0) := by
  apply hf.abs.le (hf.1.max measurable_const)
  intro z
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem forward_nice (s : Side) (hw : 0 < w) : Nice (fun z => L s w |z|) := by
  have h0 : 0 < s.dist := by linarith [s.far]
  have h1 := s.mass
  apply (((nice_const 2).mul nice_id.abs).add (nice_const 6)).le
  · unfold L;fun_prop
  intro z
  unfold L
  rw [abs_of_nonneg (by positivity)]
  exact min_le_left _ _

theorem backward_nice (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    Nice (fun z => N s w |z|) := by
  have h0 : 0 < s.dist := by linarith [s.far]
  have h1 := s.mass
  apply (nice_const ((s.dist+2*w)*s.ratio)).le
  · unfold N;fun_prop
  intro z
  unfold N
  rw [abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ |z|+2*w)
    (by linarith [s.far] : |z|+2*w ≤ s.dist+|z|) 2
  linarith

theorem abs_C_nice : Nice (fun z => C |z|) :=
  (nice_id.abs.sq.sub (nice_const _)).half

theorem fee_nice (w : ℝ) (hf : Nice f) : Nice (fun z => fee w |z| (f z)) := by
  exact ((((nice_const 2).mul nice_id.abs).add (((nice_const 2).mul
    abs_C_nice.abs).mul (nice_const (2*w)))).mul hf).add (abs_C_nice.abs.mul hf.sq)

theorem charge_nice (p q : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    Nice (fun z => sideLoss p q w |z|) := by
  have hl := forward_nice p hw
  have hn := backward_nice q hw hc
  have hd := nice_const (p.dist-p.back-w^2/(p.dist-2*w))
  exact Nice.cases (s := fun z => |z| < 1)
    (measurableSet_lt measurable_id.abs measurable_const)
    ((fee_nice w hl).add (fee_nice w hn))
    ((nice_id.abs.sub (abs_C_nice.mul (hd.sub nice_id.abs))).positive.mul hl)

theorem debit_nice (p q : Side) (hw : 0 < w) (hc : w ≤ 0.52) : Nice (debit p q w) :=
  Nice.cases (s := fun z => 0 ≤ z) measurableSet_Ici (charge_nice p q hw hc) (charge_nice q p hw hc)

end Wits.Gaussian.Local.Scatter

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterDebit
public import WitsBenchmark.V14OuterRestricted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit

variable {p : Parameters} {T h U : ℝ → ℝ} {L A j I u v dc ζ η δ ε : ℝ}

theorem restricted (p : Parameters) (hL : 0 < L) :
    p.source (Icc (-L) L) ≠ 0 := by
  intro hn
  have hh := gaussianReal_absolutelyContinuous' 0 p.Vpos hn
  rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at hh
  linarith only [hh,hL]

structure Costs (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) (j u v dc ζ η δ : ℝ) : Prop where
  lift : ∃ A, A^2 = η^2+2.3*(5e-11)^2*Real.sqrt (u^2+v^2) ∧
    Gram p L U T j u v (Real.sqrt (u^2+v^2)) A dc ζ
  receiver : ∃ h, Admissible (p.source.restrict (Icc (-L) L)) T h ∧
    J (p.source.restrict (Icc (-L) L)) 0.04 T h ≤ p.optimum+δ

theorem Costs.bound (hh : Costs p L U T j u v dc ζ η δ) (hL : 0 < L) (hc : Curved p L U T)
    (hε : 4920*η^2+(11316*(5e-11)^2+dc*ζ)^2/0.004 ≤ ε) :
    I-p.optimum+Switches.energy u v (norm p L U T) ≤ I-j+ε+δ := by
  obtain ⟨_,ha,hg⟩ := hh.lift
  obtain ⟨_,ht,hu⟩ := hh.receiver
  exact energy hc hg (Real.sq_sqrt (by positivity)) ha hε
    ((finite_refit (restricted p hL) ht _).trans hu)

theorem Costs.twelve (hh : Costs p 44 U T j u v 1.35 1e-11 1e-12 δ)
    (hc : Rows.Twelve.Curvature p U T) :
    I-p.optimum+Switches.energy u v (norm p 44 U T) ≤ I-j+6e-20+δ :=
  hh.bound (by norm_num) (Debit.twelve hc) Switches.phase_budget.1

theorem Costs.wide (hh : Costs p 49.4 U T j u v 1.5 3e-12 3e-12 δ)
    (hc : Rows.Thirteen.Curvature p U T) :
    I-p.optimum+Switches.energy u v (norm p 49.4 U T) ≤ I-j+6e-20+δ :=
  hh.bound (by norm_num) (Debit.thirteen hc) Switches.phase_budget.2.1

theorem Costs.local_family (hh : Costs p 49.4 U T j u v 1.5 1e-14 1e-14 δ)
    (hc : Rows.Thirteen.Curvature p U T) :
    I-p.optimum+Switches.energy u v (norm p 49.4 U T) ≤ I-j+7e-25+δ :=
  hh.bound (by norm_num) (Debit.thirteen hc) Switches.phase_budget.2.2

end Debit

end Wits.Gaussian.V14.Outer

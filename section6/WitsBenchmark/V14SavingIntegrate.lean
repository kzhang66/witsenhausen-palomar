/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCompare
public import WitsBenchmark.V14SavingCone_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem compare_integral (hT : Trace.pair p T)
    (hlft : ∀ x < r, T x ≤ u-g) (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) :
    (∫ y, harm (Packet.P p.source (Iic r) T y) (φ (u+t) y)*(u+t-H p.source (Iic r) T y)^2) ≤
    L p.source (Iic r) T (p.fit T) + l*R (p.fit T) u +
      (∫ z, φ 0 z * charge (U p.source (Iic r) T u) g l t z) := by
  obtain ⟨ha,hb⟩ := split_mass p r
  have hs := hT.1.sig
  have hx := p.source_moment.1
  have hi := signal_moment hx hT.1
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hp := post_growth hi.2.1
  have h₁ := (trial_int ha hb hs hx hi.1 (u+t)).comp_add_left u
  have h₂ := (translated_int u hc.measurable (R_integrable hc (Real.sqrt_nonneg _) hp u)).comp_add_left u
  letI := cond_isProbabilityMeasure ha
  have hd := moment_policy (cond_integrable ha hx) hs (cond_integrable ha hi.1)
    hc (Real.sqrt_nonneg _) hp
  have h₃ := (excess_int ha hd).comp_add_left u
  obtain ⟨hu,hm⟩ := U_anti (p:=p) hs hlft hg
  have h₄ := charge_int hu hm ht hl hg
  have he := integral_mono h₁ ((h₃.add (h₂.const_mul l)).add h₄)
    (fun z => comparison_point ha hb hs ((left_input hs hlft).1 (u+z)) ht hl hg (p.fit T))
  simp only [Pi.add_apply] at he
  have h₅ : Integrable (fun z => Packet.excess p.source (Iic r) T (p.fit T) (u+z)
      + l*((u-p.fit T (u+z))^2*gaussianPDFReal u 1 (u+z))) :=
    h₃.add (h₂.const_mul l)
  rw [integral_add h₅ h₄,integral_add h₃ (h₂.const_mul _),integral_const_mul] at he
  rw [L,translated u hc.measurable]
  rw [← integral_add_left_eq_self _ u,
      ← integral_add_left_eq_self (Packet.excess p.source (Iic r) T (p.fit T)) u,
      ← integral_add_left_eq_self (fun y => (u-p.fit T y)^2*gaussianPDFReal u 1 y) u]
  exact he

theorem gain_necessary (hT : Trace.pair p T) (hk : p.k^2=0.04)
    (hgap : g ≤ u-leftSignal T r) (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) :
    let ν := ProbabilityTheory.cond p.source (Ioi r)
    (1-l)*R (p.fit T) u-(∫ z, φ 0 z * charge (U p.source (Iic r) T u) g l t z) -
      0.08*t*(u-r-(∫ x, x-r ∂ν))-0.04*t^2-
      (∫ x, A (R (p.fit T)) T r u (x-r) ∂ν) ≤ 0 := by
  have hh := (switch_order hT ho hgap).1
  have hb : p.source (Ioi r) ≠ 0 := by simpa only [compl_Iic] using (split_mass p r).2
  letI := cond_isProbabilityMeasure hb
  have hj := cond_integrable hb (row_int hT.1 0.04)
  have hc := (lemma_S3_6 p hT.1 hT.2.1 hh).1 (u+t)
  rw [hk] at hc
  have h₅ := compare_integral hT hh ht hl hg
  apply cancellation (cond_integrable hb p.source_moment.1) hj
  unfold Parameters.fit at *
  linarith only [hc,h₅]

end Wits.Gaussian.V14.Saving

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterRays12_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows
variable {p : Parameters} {T : ℝ → ℝ} {θ I j u v δ : ℝ}

namespace Twelve
variable {c : Cut → ℝ}

def Eligible (p : Parameters) (c : Cut → ℝ) (x : ℝ) (T : ℝ → ℝ) : Prop :=
  Measurable T ∧
  (∀ i : Cell, 3 ≤ i.val → i.val ≤ 8 → Core (laws p c i) T (Arc.value i x)) ∧
  ∃ q : Ray p (leftward T) (-c 3) (-c 2) (-c 1) (-Arc.value 2 x),
  ∃ t : Ray p T (c 9) (c 10) (c 11) (Arc.value 9 x),
    q.Last12 (-Arc.value 0 x) (-c 0) ∧ t.Last12 (Arc.value 11 x) (c 12)

theorem Eligible.arc (hp : p.σ = 5) (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    (hc : Moved c (2*θ/3.29462462351828166-1))
    (hs : Eligible p c (2*θ/3.29462462351828166-1) T) (n : Panel) :
    Curvature p (piecewise n c (2*θ/3.29462462351828166-1)) T := by
  obtain ⟨ht,hm,q,t,hq,hv⟩ := hs
  obtain ⟨_,_,hr⟩ := rays (phase_ellipse hθ he) hc q t hq hv ht hm
  exact arc_traces hp hθ he hc hr n

theorem compare_arc (hp : p.σ = 5) (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    (hc : Moved c (2*θ/3.29462462351828166-1))
    (hs : Eligible p c (2*θ/3.29462462351828166-1) T) (n : Panel) :
    let P := piecewise n c (2*θ/3.29462462351828166-1)
    Debit.Costs p 44 P T j u v 1.35 1e-11 1e-12 δ →
    I-p.optimum+Switches.energy u v (Debit.norm p 44 P T) ≤ I-j+6e-20+δ :=
  fun hh => hh.twelve (hs.arc hp hθ he hc n)

end Twelve

namespace Thirteen
variable {c : Cut → ℝ}

def Eligible (p : Parameters) (c : Cut → ℝ) (A : Cell → ℝ) (T : ℝ → ℝ) : Prop :=
  Measurable T ∧
  (∀ i : Cell, 3 ≤ i.val → i.val ≤ 9 → Core (laws p c i) T (A i)) ∧
  ∃ q : Ray p (leftward T) (-c 3) (-c 2) (-c 1) (-A 2),
  ∃ t : Ray p T (c 10) (c 11) (c 12) (A 10),
    q.Last13 (-A 0) (-c 0) ∧ t.Last13 (A 12) (c 13)

theorem Eligible.fold {P : Cell → Polynomial} {s : ℝ} {a : Cut → ℝ}
    (hp : p.σ = 5) (hf : Family P s a) (hc : Moved c a)
    (hs : Eligible p c (centers P s) T) : Curvature p (piecewise P s a c) T := by
  obtain ⟨ht,hm,q,t,hq,hv⟩ := hs
  obtain ⟨_,_,hr⟩ := rays hp (hf.cuts _ hc) q t hq hv ht hm
  exact from_traces hp hf hc hr

theorem Eligible.wide (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.12)
    (hc : Moved c (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)))
    (hs : Eligible p c (centers Wide13.cells ((θ-3.29462462351828166)/0.16)) T) :
    Curvature p (piecewise Wide13.cells ((θ-3.29462462351828166)/0.16)
      (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)) c) T := by
  apply hs.fold hp (Wide13.family _) hc
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
  linarith

theorem Eligible.local_family (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.003)
    (hc : Moved c (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)))
    (hs : Eligible p c (centers Local13.cells ((θ-3.29462462351828166)/0.004)) T) :
    Curvature p (piecewise Local13.cells ((θ-3.29462462351828166)/0.004)
      (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)) c) T := by
  apply hs.fold hp (Local13.family _) hc
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
  linarith

theorem compare_wide (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.12)
    (hc : Moved c (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)))
    (hs : Eligible p c (centers Wide13.cells ((θ-3.29462462351828166)/0.16)) T) :
    let P := piecewise Wide13.cells ((θ-3.29462462351828166)/0.16)
      (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)) c
    Debit.Costs p 49.4 P T j u v 1.5 3e-12 3e-12 δ →
    I-p.optimum+Switches.energy u v (Debit.norm p 49.4 P T) ≤ I-j+6e-20+δ :=
  fun hh => hh.wide (hs.wide hp hθ hc)

theorem compare_local (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.002)
    (hc : Moved c (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)))
    (hs : Eligible p c (centers Local13.cells ((θ-3.29462462351828166)/0.004)) T) :
    let P := piecewise Local13.cells ((θ-3.29462462351828166)/0.004)
      (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)) c
    Debit.Costs p 49.4 P T j u v 1.5 1e-14 1e-14 δ →
    I-p.optimum+Switches.energy u v (Debit.norm p 49.4 P T) ≤ I-j+7e-25+δ :=
  fun hh => hh.local_family (hs.local_family hp (by linarith) hc)

end Thirteen
end Rows

end Wits.Gaussian.V14.Outer

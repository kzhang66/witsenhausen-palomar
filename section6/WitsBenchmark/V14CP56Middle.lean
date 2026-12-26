/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Upper32
public import WitsBenchmark.V14CP45Trace_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

/-- Even if the original candidate quantified over other minimizers,
the middle range now forces it to coincide with the selected trace. -/
theorem middle_selected (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    T (a+q) = u ∧ R (p.fit T) u < 0.32 ∧ a+q < u ∧ deriv (R (p.fit T)) u < 0 ∧
    (∀ v, Wits.Opt 0.04 (R (p.fit T)) (a+q) v → v ≤ u) ∧
    ∀ v, Candidate T (R (p.fit T)) a q v → v = u := by
  have h := Rows40.actual32 ht hp hk hi ha ho hq hu hc
  have hl := h.trans (by norm_num : (0.32:ℝ) < 0.35)
  obtain ⟨ht',hd,hv⟩ := low_is_last ht hk ho hc hl
  refine ⟨ht',h,forward_of_low ht hk ho hc hl,hd,hv,?_⟩
  intro v hc'
  have h' := Rows40.actual32 ht hp hk hi ha ho hq hu hc'
  exact (low_is_last ht hk ho hc' (h'.trans (by norm_num))).1.symm.trans ht'

theorem middle_expensive_iff (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (20:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) :
    (∃ v, Candidate T (R (p.fit T)) a q v ∧ 0.27 ≤ R (p.fit T) v) ↔
    Candidate T (R (p.fit T)) a q (T (a+q)) ∧ R (p.fit T) (T (a+q)) ∈ Ico (0.27:ℝ) 0.32 := by
  constructor
  · rintro ⟨v,hv,hr⟩
    have h := middle_selected ht hp hk hi ha ho hq hu hv
    rw [h.1]
    exact ⟨hv,hr,h.2.1⟩
  · rintro ⟨hc,hr,_⟩
    exact ⟨_,hc,hr⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

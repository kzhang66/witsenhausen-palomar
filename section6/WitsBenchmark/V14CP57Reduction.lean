/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP57Interior
public import WitsBenchmark.V14CP54Final
public import WitsBenchmark.V14CP56StripReal
public import WitsBenchmark.V14NewRapidRows40Upper28

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 6500000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {r a q u : ℝ}

theorem selected_displacement (hc : Candidate T f a q u)
    (hlt : u < T (a+q))
    (hd : 0.1 ≤ u-(a+q)) (hr : 0.35 ≤ f u) :
    let v := T (a+q)
    (f v ≤ 0.27 → 1.417 < v-(a+q)) ∧ (f v ≤ 0.22 → 1.805 < v-(a+q)) := by
  dsimp only
  have he := hc.chosen (T (a+q))
  unfold Wits.row at he
  have h := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.1) hd
  have hx : 0 ≤ T (a+q)-(a+q) := by linarith only [hd,hlt]
  constructor
  · intro hv
    by_contra! ht
    have h' := mul_self_le_mul_self hx ht
    nlinarith only [hr,hv,he,h,h']
  intro hv
  by_contra! ht
  have h' := mul_self_le_mul_self hx ht
  nlinarith only [hr,hv,he,h,h']

/-- A necessary disjunction for the expensive candidate in the first departure. -/
theorem expensive_regions (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    let f := R (p.fit T)
    let v := T (a+q)
    (a ∈ Ico (20:ℝ) 25 ∧ u=v ∧ f u ∈ Ico (0.27:ℝ) 0.28 ∧
      ∀ z, Candidate T f a q z → z = u) ∨
    (a < 20 ∧ (10.5 < a → a < 11.25 → 2.55 ≤ q) ∧
      q ∈ Ico (2.525:ℝ) 4.55 ∧ u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧
      4.025 ≤ u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008 ∧
      f u ∈ Ico (0.27:ℝ) 0.70 ∧ Candidate T f a q v ∧
      (u=v ∨ (u < v ∧ 0.35 ≤ f u ∧ f v < f u ∧
        (f v ≤ 0.27 → 0.234 < v-u ∧ 1.417 < v-(a+q)) ∧
        (f v ≤ 0.22 → 0.374 < v-u ∧ 1.805 < v-(a+q))))) := by
  dsimp only
  rcases le_or_gt 20 a with he|he
  · left
    have h := middle_selected ht hp hk hi ⟨he,ha⟩ ho hq hu hc
    have hn : a < 25 := by
      by_contra! hh
      exact not_lt_of_ge hv (Rows60.low_band ht hp hk hi ⟨hh,ha⟩ ho hq hu hc)
    exact ⟨⟨he,hn⟩,h.1.symm,⟨hv,Rows40.actual28 ht hp hk hi ⟨he,ha⟩ ho hq hu hc⟩,
      h.2.2.2.2.2⟩
  right
  obtain ⟨hQ,hD,_,hd,hV,_⟩ := early70 ht hp hk hi he ho hq hu hm hc hv
  obtain ⟨hg,hg',_⟩ := early_gap ht hp hk hi he ho hq hu hm hc hv
  have hs := selected_candidate ht hk hc
  refine ⟨he,?_,hQ,hD,hg,hg',hd,⟨hv,hV⟩,hs,?_⟩
  · exact fun hl hr => le_of_not_gt fun h =>
      not_lt_of_ge hv (first_interval ht hp hk hi hl hr ho hq hu hm hc h)
  by_cases hn : u=T (a+q)
  · exact Or.inl hn
  obtain ⟨_,_,hlt,hr,_,_,_,_,h₁,h₂,h₃⟩ := interior_window ht hp hk hi ha ho hq hu hm hc hn
  obtain ⟨hp₁,hp₂⟩ := selected_displacement hc hlt hD.1 hr.1
  exact Or.inr ⟨hlt,hr.1,h₁,fun hh => ⟨h₂ hh,hp₁ hh⟩,fun hh => ⟨h₃ hh,hp₂ hh⟩⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

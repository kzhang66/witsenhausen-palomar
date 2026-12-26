/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP45Alternatives
public import WitsBenchmark.V14CP56Middle
public import WitsBenchmark.V14CP55GapReal

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 7000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem selected_candidate (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hc : Candidate T (R (p.fit T)) a q u) :
    Candidate T (R (p.fit T)) a q (T (a+q)) := by
  have hh := (Saving.pair ht).2.2.2 (a+q)
  rw [show p.k^2=0.04 by rw [hk];norm_num] at hh
  have he := (hc.chosen (T (a+q))).antisymm (hh.1 u)
  unfold Wits.row at he
  refine ⟨hh.1,?_,?_,?_,?_⟩
  · linarith only [hc.spread,hh.2 u hc.chosen]
  · linarith only [hc.low,he]
  · linarith only [hc.high,he]
  · linarith only [hc.gap]

private theorem move_gap {R S U V X d : ℝ} (hd : 0 ≤ d) (h : U < V)
    (hu : U-X < 4.15) (hc : R-S = 0.04*(V-U)*(V+U-2*X))
    (hl : 0.04*d*(d+8.3) < R-S) : d < V-U := by
  by_contra! he
  have hx : V+U-2*X ≤ d+8.3 := by linarith only [hu,he]
  have hm := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h.le)
  have hn := mul_le_mul_of_nonneg_right he (by linarith only [hd] : 0 ≤ d+8.3)
  linarith only [hm,hn,hc,hl]

/-- Any additional first-pass minimizer has high risk, is strictly interior,
and lies on one of the original early rows. -/
theorem interior_window (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hne : u ≠ T (a+q)) :
    let f := R (p.fit T)
    let v := T (a+q)
    a < 20 ∧ Candidate T f a q v ∧ u < v ∧ f u ∈ Ico (0.35:ℝ) 0.78 ∧
    q ∈ Ico (2.525:ℝ) 4.55 ∧ u-(a+q) ∈ Ico (0.1:ℝ) 4.15 ∧
    4.025 ≤ u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ f v < f u ∧
    (f v ≤ 0.27 → 0.234 < v-u) ∧ (f v ≤ 0.22 → 0.374 < v-u) := by
  dsimp only
  obtain ⟨hlt,hr,he⟩ := interior_charge ht hk ho hc hne
  have hx : a < 20 := by
    by_contra! he'
    exact hne (middle_selected ht hp hk hi ⟨he',ha⟩ ho hq hu hc).1.symm
  have hv : 0.27 ≤ R (p.fit T) u := by linarith only [hr]
  obtain ⟨hQ,hD,_,_,hV,_⟩ := early78 ht hp hk hi hx ho hq hu hm hc hv
  obtain ⟨hg,hg',_⟩ := early_gap ht hp hk hi hx ho hq hu hm hc hv
  have he' : R (p.fit T) (T (a+q)) < R (p.fit T) u := by
    have hv' : 0 < T (a+q)+u-2*(a+q) := by linarith only [hlt,hD.1]
    exact sub_pos.mp (he.symm ▸ show 0 < 0.04*(T (a+q)-u)*(T (a+q)+u-2*(a+q))
      from mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlt)) hv')
  refine ⟨hx,selected_candidate ht hk hc,hlt,⟨hr,hV⟩,hQ,hD,hg,hg',he',?_,?_⟩
  · intro h
    exact move_gap (by norm_num) hlt hD.2 he (by linarith only [hr,h])
  intro h
  exact move_gap (by norm_num) hlt hD.2 he (by linarith only [hr,h])

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen

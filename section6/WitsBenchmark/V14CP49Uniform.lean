/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP49Margins
public import WitsBenchmark.BWCP47BackIIb
public import WitsBenchmark.BWCP49BackIIIb
public import WitsBenchmark.V14CP45Alternatives

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Calc.BackProof (certifiedBackIIb certifiedBackIIIb)
set_option maxHeartbeats 18000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}
variable {T : ℝ → ℝ} {a q r u : ℝ}

/-- All 60 incoming rows below 25. The inequality applies to all
minimizers beyond the left trace, including any third tie. -/
theorem universal_rows (hp : p.σ=5) (hs : s < 60) (hr : RowCode s m L β ξ c)
    (hn : Necessary p false s i j k m L β ξ c y w) : j < i := by
  by_cases h : s ≤ 6 ∨ m < 2.7 ∨ 40 ≤ s ∨ (3.65 ≤ m ∧ s ≤ 11)
  · exact outside_rows hp hs hr h hn
  have hi := hn.indices.2.1
  have hh := row_edges hp hs hr hn
  by_contra! hij
  have hj : 101 ≤ j := by omega
  cases hr with
  | short h' => norm_num at h
  | medium h' =>
    have he : 7 ≤ s := by omega
    apply block hp he (show s ≤ 39 by omega) hj hj (hh.1 h') hi hij certifiedBackIIb
      (k:=k) (next:=false) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | long h' =>
    have he : 12 ≤ s := by norm_num at h;omega
    apply block hp he (show s ≤ 39 by omega) hj hj (hh.1 h') hi hij certifiedBackIIIb
      (k:=k) (next:=false) (y:=y) (w:=w)
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | middle h' _ => exact h (Or.inr (Or.inr (Or.inl h')))
  | late h' => omega

theorem separation (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a < 25) (hm : Marked.ThreeBounds (R (p.fit T)) a) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    0.025 ≤ u-(a+q) ∧ q < 4.75 ∧ (a < 20 → q < 4.55) := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a)
    (by linarith only [ha])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hu hc hh (next:=false) (by simp)
  have hji : (j:ℝ)+1 ≤ i := by exact_mod_cast universal_rows hp (h₆.mpr ha) hr hn
  have htop := row_edges hp (h₆.mpr ha) hr hn
  have hd := hh.dCell.1
  have hq' := hh.qCell.2
  unfold floorD node at hd
  unfold node at hq'
  have hmax : (j:ℝ) ≤ 189 := by exact_mod_cast htop.2.2.2
  refine ⟨by linarith only [hd,hji],by linarith only [hq',hmax],?_⟩
  intro h
  have ha' : (j:ℝ) ≤ 181 := by exact_mod_cast htop.1 (h₄.mpr h)
  linarith only [hq',ha']

theorem all_candidates (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a < 25) (hm : Marked.ThreeBounds (R (p.fit T)) a) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    let f := R (p.fit T)
    let v := T (a+q)
    0.025 ≤ u-(a+q) ∧ deriv f u ≤ -0.002 ∧
    f u+0.000025 ≤ f a+0.04*q^2 ∧
    (v = u ∨ (u < v ∧ 0.35 ≤ f u ∧ f v + 0.002*(v-u) < f u)) := by
  dsimp only
  have hd := (separation ht hp hk hi ho ha hm hq hu hc).1
  have hs := Wits.stationary hc.chosen ((Local.Low.actual ht).diff u).hasDerivAt
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.025) hd 2
  refine ⟨hd,by linarith only [hd,hs],by linarith only [he,hc.high],?_⟩
  by_cases h : u = T (a+q)
  · exact Or.inl h.symm
  obtain ⟨hlt,hfloor,hcharge⟩ := Screen.interior_charge ht hk ho hc h
  have hpos := mul_pos (sub_pos.mpr hlt)
    (show 0 < T (a+q)+u-2*(a+q)-0.05 by linarith only [hd,hlt])
  exact Or.inr ⟨hlt,hfloor,by linarith only [hcharge,hpos]⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills

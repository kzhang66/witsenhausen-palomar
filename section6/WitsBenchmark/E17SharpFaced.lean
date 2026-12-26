/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightTie
public import WitsBenchmark.E17SharpPaid
public import WitsBenchmark.E17VarStairs_T

@[expose] public section

/-! E.17, light route: the sharp half-line risk in the form in which the risk tables read it.
`Faced v Φ y r` (three consecutive jumps of a canonical optimum, both cell variances at most `v`)
gives the sharp packet at the same level `v`, the trivial bounds `0` and `0.3`, and the range of the gap. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Outer (interval_mass_pos)
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {T : ℝ → ℝ} {a p q y r s t v w l h m : ℝ} {Φ : Measure ℝ} {A : Span} {x : ℕ → ℝ} {n : ℕ}

theorem Faced.mono (h : Faced v Φ y r) (hv : v ≤ w) : Faced w Φ y r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,v₁,v₂,h⟩ := h
  exact ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,v₁.trans hv,v₂.trans hv,h⟩

/-- The sharp packet of a facing law, with the same variance level. -/
theorem Faced.sharp (h : Faced v Φ y r) : sharpPacket v Φ y r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,v₁,v₂,h⟩ := h
  have ho := orientations_of_passages all_passages103
  rcases h with ⟨h₀,rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (twin_sharp ht ho canonical_main later132 ⟨h₀,hw.2⟩ ha hp hq hn hm v₁ v₂).1
  exact previous_sharp ht ho canonical_main later132 hw ha hp hq hn hm v₁ v₂

/-- The general level .0102 is no restriction. -/
theorem Faced.level (h : Faced v Φ y r) : Faced 0.0102 Φ y r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,_,_,h⟩ := h
  obtain ⟨v₁,v₂⟩ := centered_small ht (orientations_of_passages all_passages103) canonical_main later132
    hw ha hp hq hn hm
  exact ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,v₁,v₂,h⟩

/-- A facing law can always be read at a cut `p ≥ 0`. -/
theorem Faced.right (h : Faced v Φ y r) :
    ∃ T ∈ classical.canonical, ∃ a p q : ℝ, a ∈ jumps T ∧ p ∈ jumps T ∧ q ∈ jumps T ∧
      MatrixProof.Next T a p ∧ MatrixProof.Next T p q ∧ p ∈ Icc (0:ℝ) 34.5 ∧
      y = μ T p q-μ T a p ∧
      ((Φ = signal T a p ∧ r = weight p q/weight a p) ∨
        (Φ = Adjacent.turn (signal T p q) 0 ∧ r = weight a p/weight p q)) := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,hy,_,_,h⟩ := h
  rcases le_total 0 p with h₀|h₀
  · exact ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,⟨h₀,hw.2⟩,hy,h.imp (fun h => h.2) id⟩
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₂,h₃⟩
  · exact ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,⟨h₁,hw.2⟩,hy,.inl ⟨h₂,h₃⟩⟩
  obtain ⟨hu,hf⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu hf,neg_neg]
  refine ⟨_,hu,-q,-p,-a,hj q hq,hj p hp,hj a ha,mirror_next ht hu hf hm,mirror_next ht hu hf hn,
    ⟨neg_nonneg.mpr h₀,by linarith only [hw.1]⟩,?_,.inl ⟨?_,?_⟩⟩
  · rw [mirror_mean hf hn.1,mirror_mean hf hm.1,neg_sub_neg,hy]
  · rw [signal_mirror ht hu hf hm.1,h₂]
  rw [weight_mirror hn.1,weight_mirror hm.1,h₃]

theorem Faced.range (h : Faced v Φ y r) : y ∈ Icc (4.2:ℝ) 12.1 := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,_⟩ := h.right
  exact (initial_stats (orientations_of_passages all_passages103) canonical_main later132
    T ht a p q hw ha hp hq hn hm).1

theorem Faced.pos (h : Faced v Φ y r) : 0 < r := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ := h.right
  · exact div_pos (interval_mass_pos classical hm.1) (interval_mass_pos classical hn.1)
  exact div_pos (interval_mass_pos classical hn.1) (interval_mass_pos classical hm.1)

theorem half_nonneg (Φ : Measure ℝ) : 0 ≤ halfPaid Φ := integral_nonneg fun _ => sq_nonneg _

/-- No half-line risk exceeds .3: the default entry of an upper table. -/
theorem Faced.cap (h : Faced v Φ y r) : halfPaid Φ ≤ 0.3 := by
  obtain ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,_,h⟩ := h.right
  have ho := orientations_of_passages all_passages103
  have hc := canonical_main
  have he := later132
  obtain ⟨w,x⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hₐ := ray_jump ht ho hc he (hn.1.le.trans hw.2) (by linarith only [hw.1]) ha hp hn
  have h₀ := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).1
  have h₁ := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · have h₂ := (w.mean_residual ht hₐ (hn.1.le.trans hw.2) hw.1 h₀).1
    have h₃ := w.mean_risk ht h₀
    rw [shift_mean_risk ht] at h₃
    have h₄ := half_nonneg (Adjacent.turn (signal T a p) 0)
    unfold paidMean at h₂
    norm_num at h₃ ⊢
    linarith only [h₂,h₃,h₄]
  have h₂ := (x.mean_residual ht w.jump hw.2 (hw.1.trans hm.1.le) h₁).1
  have h₃ := x.mean_risk ht h₁
  rw [shift_mean_risk ht] at h₃
  have h₄ := half_nonneg (signal T p q)
  unfold paidMean at h₂
  norm_num at h₃ ⊢
  linarith only [h₂,h₃,h₄]

theorem Faced.upper (h : Faced v Φ y r) (hv : v < 2) (hx : Knots x n) (hg : A.has y)
    (hl : 1 ≤ A.lo) (hr : r ≤ t) : halfPaid Φ ≤ sharpHi x n v A t := sharp_upper h.sharp hv hx hg hl hr
theorem Faced.lower (h : Faced v Φ y r) (hv : v < 2) (hx : Knots x n) (hg : A.has y)
    (hl : 1 ≤ A.lo) (hs : 0 ≤ s) (hr : s ≤ r) : sharpLo x n v A s ≤ halfPaid Φ :=
  sharp_lower h.sharp hv hx hg hl hs hr

/-- One node of an upper table: gap cells that cover `[l,12.1]`, each with a bound `m`. -/
theorem cells_hi (hv : v < 2) (hc : ∀ y ∈ Icc l 12.1, ∃ (A : Span) (x : ℕ → ℝ) (n : ℕ),
      Knots x n ∧ A.has y ∧ 1 ≤ A.lo ∧ sharpHi x n v A t ≤ m) :
    ∀ (Φ : Measure ℝ) (y r : ℝ), Faced v Φ y r → l ≤ y → r ≤ t → halfPaid Φ ≤ m := by
  intro Φ y r h hl hr
  obtain ⟨A,x,n,hx,hA,ha,hm⟩ := hc y ⟨hl,h.range.2⟩
  exact (h.upper hv hx hA ha hr).trans hm
/-- One node of a lower table: gap cells that cover `[4.2,h]`, each with a bound `m`. -/
theorem cells_lo (hv : v < 2) (hs : 0 ≤ s) (hc : ∀ y ∈ Icc 4.2 h, ∃ (A : Span) (x : ℕ → ℝ) (n : ℕ),
      Knots x n ∧ A.has y ∧ 1 ≤ A.lo ∧ m ≤ sharpLo x n v A s) :
    ∀ (Φ : Measure ℝ) (y r : ℝ), Faced v Φ y r → y ≤ h → s ≤ r → m ≤ halfPaid Φ := by
  intro Φ y r hf hl hr
  obtain ⟨A,x,n,hx,hA,ha,hm⟩ := hc y ⟨hf.range.1,hl⟩
  exact hm.trans (hf.lower hv hx hA ha hs hr)

/-- The two middle laws of three consecutive jumps, from any bound of the two source variances. -/
theorem faced_middle (ht : T ∈ classical.canonical) (hw : p ∈ Icc (-34.5:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (v₁ : rawMoment (centered T a p) 2 ≤ v) (v₂ : rawMoment (centered T p q) 2 ≤ v) :
    (0 ≤ p → Faced v (signal T a p) (μ T p q-μ T a p) (weight p q/weight a p)) ∧
    Faced v (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) :=
  ⟨fun h₀ => ⟨T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,v₁,v₂,.inl ⟨h₀,rfl,rfl⟩⟩,
    T,ht,a,p,q,ha,hp,hq,hn,hm,hw,rfl,v₁,v₂,.inr ⟨rfl,rfl⟩⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end

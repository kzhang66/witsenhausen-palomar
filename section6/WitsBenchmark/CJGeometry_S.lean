/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CJTrace
public import WitsBenchmark.V14CP93RowTwo

@[expose] public section

/-! `PriorGeometryAndRows` gives, with one displacement vector, the six jumps per side, the exceptional strips and
the slope bounds of every canonical optimum. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Printed
open Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace Arc.Ledger
open Reach Remote MatrixProof Joint Outer.Debit
set_option maxHeartbeats 9000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {d e : Fin 12 → ℝ} {S T U V h : ℝ → ℝ} {θ r x C C' : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

/-- `t' < .074` from the sixth switch up to its right trace (Lemma cont6:incoming, row [12.4,72]). -/
theorem terminal_right (hu : U ∈ classical.canonical) (hr : r ∈ Icc (40.34:ℝ) 40.40)
    (ha : U r ∈ Icc (44.49:ℝ) 44.66) (hv : R (classical.fit U) (U r) < 0.22)
    (hj : 4.2 ≤ U r-leftSignal U r) :
    ∀ x ∈ Ioo r 44.49, DifferentiableAt ℝ U x ∧ 0 < deriv U x ∧ deriv U x < 0.074 := by
  obtain ⟨y,_,hp,_,hs⟩ := Local.Low.Incoming.continuation_row2 hu rfl
    (show classical.k^2 = 0.04 by norm_num [classical])
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
    ⟨by linarith only [hr.2,ha.1],by linarith only [hr.1,ha.2]⟩ (hv.le.trans (by norm_num)) hj
  intro x hx
  have hy : U r < y := hp.2.2.1
  obtain ⟨h₁,h₂,h₃⟩ := hs x ⟨hx.1,by linarith only [hx.2,ha.1,hy]⟩
  exact ⟨h₁.differentiableAt,h₂,h₃⟩

/-- The right trace of the sixth jump, its risk and the slope beyond it, on either side. -/
theorem terminal_side (ht : T ∈ classical.canonical) (a : LocalData T θ c u) (s : Bool)
    (hu : V ∈ classical.canonical) (he : orient s T =ᵐ[classical.source] V)
    (hj : 4.2 ≤ V (Outer.Debit.position s c)-leftSignal V (Outer.Debit.position s c)) :
    V (Outer.Debit.position s c) = u s ∧
    ∀ x ∈ Ioo (Outer.Debit.position s c) 44.49,
      DifferentiableAt ℝ V x ∧ 0 < deriv V x ∧ deriv V x < 0.074 := by
  let r := Outer.Debit.position s c
  let b := a.start.region ht
  obtain ⟨h,hd,_⟩ := b.terminal s
  have hb := outer_band ht a s
  have hc : Outer.Debit.position s c ∈ Icc (40.34:ℝ) 40.40 := by
    have h₀ := ((Joint.enter a ht).cells ht).1.endpoints
    rw [hi,lo,reroute] at h₀
    cases s
    · exact ⟨by change 40.34 ≤ -(c 1); exact le_trans (by norm_num) h₀.1.1,
        by change -(c 1) ≤ 40.40; exact le_trans h₀.1.2 (by norm_num)⟩
    exact ⟨le_trans (by norm_num) h₀.2.1,le_trans h₀.2.2 (by norm_num)⟩
  have hf : classical.fit V = orient s (classical.fit T) := by
    have hfit : classical.fit V = classical.fit (orient s T) :=
      congrArg post (Measure.map_congr he.symm)
    rw [hfit]
    cases s
    · exact reflect_fit classical ht.1.sig
    rfl
  have hv (x : ℝ) : Opt (classical.k^2) (R (orient s (classical.fit T))) x (V x) := by
    rw [←hf]
    exact (Remote.canonical_policy hu).opt x
  have hn : ∀ x ∈ Ioo r 49.4, V x = orient s T x := fun x hx => (outer_analytic ht a s hx).2.2.2 _ (hv x)
  have hw : ∀ᶠ x in 𝓝[>] r, x ∈ Ioo r (r+3.25) :=
    Ioo_mem_nhdsGT (by linarith)
  have hlim : V r = u s := by
    apply tendsto_nhds_unique (hu.2.2 r)
    have hg : Tendsto (fun x : ℝ => u s+0.074*(x-r)) (𝓝[>] r) (𝓝 (u s)) := by
      have : Tendsto (fun x : ℝ => u s+0.074*(x-r)) (𝓝 r) (𝓝 (u s+0.074*(r-r))) :=
        Continuous.tendsto (by fun_prop) r
      rw [sub_self,mul_zero,add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
    · filter_upwards [hw] with x hx
      have hx' : x ∈ Ioo r 49.4 := ⟨hx.1,by linarith only [hx.2,hc.2,show r = Outer.Debit.position s c from rfl]⟩
      rw [hn x hx']
      exact (hb.band x hx').1
    filter_upwards [hw] with x hx
    have hx' : x ∈ Ioo r 49.4 := ⟨hx.1,by linarith only [hx.2,hc.2,show r = Outer.Debit.position s c from rfl]⟩
    rw [hn x hx']
    exact h.near x ⟨hx.1,hx.2.le⟩
  refine ⟨hlim,terminal_right hu hc ?_ ?_ hj⟩
  · rw [show V (Outer.Debit.position s c) = u s from hlim]
    exact hb.anchor
  rw [show V (Outer.Debit.position s c) = u s from hlim,hf]
  exact h.trace

theorem sixth_gain (hc : ClosedSix V e) (hl : location e true 5 = r) :
    4.2 ≤ V r-leftSignal V r := by
  have h := ((hc.1.1 true).2.2 5).2.2.2.2.2
  have he : signedCut e true 5 = r := hl
  rw [gain,he] at h
  have := (abs_lt.mp h).1
  change -(0.40:ℝ) < _-8.45 at this
  linarith only [this]

theorem SlopeOff.weaken (h : SlopeOff T d C x r) (hC : C ≤ C') : SlopeOff T d C' x r :=
  fun y hy hn => ⟨(h y hy hn).1,(h y hy hn).2.trans hC⟩

/-- The strict form of `SlopeOff`. -/
def StrictOff (T : ℝ → ℝ) (d : Fin 12 → ℝ) (C : ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, (∀ s i, x ≠ signedCut d s i) → DifferentiableAt ℝ T x ∧ |deriv T x| < C

theorem StrictOff.le (h : StrictOff T d C x r) : SlopeOff T d C x r :=
  fun y hy hn => ⟨(h y hy hn).1,(h y hy hn).2.le⟩

theorem StrictOff.rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) {a b : ℝ} (h : StrictOff T d C a b) :
    StrictOff U (reversed d) C (-b) (-a) := by
  intro x hx hn
  refine flip_slopes (P:=fun r => |r| < C) ht hu he (isOpen_off d a b)
    (fun y hy => h y hy.1 hy.2) ⟨⟨by linarith only [hx.2],by linarith only [hx.1]⟩,?_⟩
  intro s i hh
  have := hn (!s) i
  rw [neg_signed,Bool.not_not] at this
  exact this (by linarith only [hh])

/-- `|t'| < .074` at every point of `(-44.49, 44.49)` that is not one of the twelve switches. -/
theorem full_slopes (ht : T ∈ classical.canonical) (a : LocalData T θ c u)
    (hc : ClosedSix T (Arc.offset θ (moves θ c))) :
    StrictOff T (Arc.offset θ (moves θ c)) 0.074 (-44.49) 44.49 := by
  let d := Arc.offset θ (moves θ c)
  intro x hx hn
  have hr := (terminal_side ht a true ht .rfl (sixth_gain hc (outer_edge θ c true))).2
  obtain ⟨U,hu,he⟩ := reflect_rep ht
  have hc' := closed_rev ht hu he hc
  have hl := (terminal_side ht a false hu he
    (sixth_gain hc' ((location_rev d true 5).trans (outer_edge θ c false)))).2
  have e₁ : signedCut d true 5 = Outer.Debit.position true c := outer_edge θ c true
  have e₂ : signedCut d false 5 = -Outer.Debit.position false c := congrArg Neg.neg (outer_edge θ c false)
  rcases lt_trichotomy x (signedCut d false 5) with h|h|h
  · exact flip_slopes (P:=fun m => |m| < 0.074) hu ht (unflip_ae he).symm
      (G:=Ioo (Outer.Debit.position false c) 44.49) isOpen_Ioo (fun y hy => ⟨(hl y hy).1,by
        change |deriv U y| < 0.074
        rw [abs_of_pos (hl y hy).2.1]
        exact (hl y hy).2.2⟩) (x:=x) ⟨by linarith only [h,e₂],by linarith only [hx.1]⟩
  · exact (hn false 5 h).elim
  rcases lt_trichotomy x (signedCut d true 5) with h'|h'|h'
  · obtain ⟨h₁,h₂⟩ := inner_slopes (Joint.enter a ht).smooth x ⟨h,h'⟩ hn
    exact ⟨h₁,h₂.trans_lt (by norm_num)⟩
  · exact (hn true 5 h').elim
  have hh := hr x ⟨by linarith only [h',e₁],hx.2⟩
  exact ⟨hh.1,by rw [abs_of_pos hh.2.1];exact hh.2.2⟩

/-- Everything needed for the table and the paragraph on the heights, for one displacement vector. -/
structure Geometry (U : ℝ → ℝ) (d : Fin 12 → ℝ) : Prop where
  closed : ClosedSix U d
  strip : StripData U d
  inner : SlopeOff U d 0.042 (signedCut d false 5) (signedCut d true 5)
  outer : StrictOff U d 0.074 (-44.49) 44.49

theorem Geometry.rev (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] U) (h : Geometry T d) : Geometry U (reversed d) := by
  refine ⟨closed_rev ht hu he h.closed,strip_data (precise_rev h.strip.1) ?_,?_,?_⟩
  · rw [rms_rev ht he h.strip.1]
    exact h.strip.2.2
  · rw [neg_signed,neg_signed]
    exact h.inner.rev ht hu he
  simpa only [neg_neg] using h.outer.rev ht hu he

theorem geometry_of_cover (ha : Bp.S.PhaseFacts)
    (hj : benchmark-Rule.centralOpt < 4.32112013e-23) (hw : Joint.Cover)
    (hu : U ∈ classical.canonical) : ∃ d, Geometry U d := by
  obtain ⟨T,ht,he,θ,c,u,a⟩ := hw U hu
  obtain ⟨_,_,hθ,hr,_⟩ := p_single_v14 ha hj ht (Joint.witness a ht)
  have hc := Packet.exact_six ht a.localData hθ hr
  have hn := Joint.enter a.localData ht
  have hh : Geometry T (Arc.offset θ (moves θ c)) :=
    ⟨hc,strip_of_radius ht (box_of_budget hn.price hn.zero hn.pin hn.last) hθ hr,
      inner_slopes hn.smooth,full_slopes ht a.localData hc⟩
  rcases he with h'|h'
  · rw [canonical_identical hu ht h']
    exact ⟨_,hh⟩
  exact ⟨_,hh.rev ht hu h'.symm⟩

/-- The only premise is `PriorGeometryAndRows`. -/
theorem geometry_of_prior (hg : PriorGeometryAndRows) (hu : U ∈ classical.canonical) :
    ∃ d, Geometry U d :=
  geometry_of_cover sharp_facts sharp_anchor.2
    (prior_to_cover (Wits.Gaussian.V14.Red.EP.prior_from_rows hg)) hu

end Wits.Gaussian.V14.Inward.Jumps.Printed


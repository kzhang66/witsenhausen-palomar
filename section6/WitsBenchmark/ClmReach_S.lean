/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.ClmSharp_S
public import WitsBenchmark.Main132Cover_T
public import WitsBenchmark.CP57AllMotion_T

@[expose] public section

/-! Proposition E.22 (ph6:reach) for every optimal pair.
`AllComparisons` is the statement proved inside `geometry_from_tables`: for every canonical optimum and every nearest switch
`θ ≥ 0`, the numerical comparisons hold on the grid of its CONSECUTIVE switches with number seven equal to `θ`.
`geometry_of_all` recovers `PriorGeometryAndRows`, so `AllComparisons` is the only fact that remains to be supplied. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Claims
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 V13.FixedPath SplitTotals
open InnerPaper.Near Phase.Hessian Phase.Hessian.Tight
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option autoImplicit false
set_option Elab.async false
variable {S h T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

def AllComparisons : Prop := ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
  InnerPaper.Near.Comparisons T θ (grid ht θ)

def turns := Wits.Gaussian.V14.Inward.Reach.Joint.CutData.orientations_of_passages
  Wits.Gaussian.V14.Staircase.Central77.all_passages103

theorem geometry_of_all (d : AllComparisons) : PriorGeometryAndRows :=
  geometry_no_ray_tests turns Wits.Gaussian.V14.Staircase.Central77.canonical_main
    Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93.later132 sharp_anchor.2 sharp_panel d

theorem entry_of_all (d : AllComparisons) (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Earlier T θ (grid ht θ) (rayEnd T (grid ht θ)) ∧ Middle T (grid ht θ) :=
  earlier_middle turns Wits.Gaussian.V14.Staircase.Central77.canonical_main
    Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93.later132 sharp_anchor.2 sharp_panel ht ho (d T ht θ ho)

/-- The nominal polynomial of the local thirteen-cell family on cell `i`, at the same physical source value `x`. -/
def nominalPoly (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  Outer.Rows.Thirteen.localPoly Outer.Local13.cells (Outer.Local13.argument θ) (refcut θ) i x

/-- Every clause of proposition E.22 for the signal `T`, the switch `θ` and the cuts `c`.
`c 1, …, c 12` are the switches in source order, `c 0` and `c 13` the ends of the interval. -/
structure Reached (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  phase : |θ-3.29462462351828166| < 3.45e-8
  ends : c 0 = -49.4 ∧ c 13 = 49.4
  anchor : c 7 = θ
  increasing : StrictMono c
  switches : ∀ x ∈ Icc (-49.4:ℝ) 49.4, x ∈ Gain.jumps T ↔ ∃ i : Fin 14, 0 < i.val ∧ i.val < 13 ∧ x = c i
  shifts : ∀ i, |c i-refcut θ i| < 0.00189
  sixth : c 12 ∈ Ioo (40.369:ℝ) 40.382 ∧ -c 1 ∈ Ioo (40.369:ℝ) 40.382
  rightTrace : Tendsto T (𝓝[>] (c 12)) (𝓝 (T (c 12))) ∧ T (c 12) ∈ Ioo (44.49:ℝ) 44.66
  leftTrace : Tendsto T (𝓝[<] (c 1)) (𝓝 (leftSignal T (c 1))) ∧ -leftSignal T (c 1) ∈ Ioo (44.49:ℝ) 44.66
  rightRay : ∀ x ∈ Ioc (c 12) 48.5, T x ∈ Ioo (44.49:ℝ) 45.20
  leftRay : ∀ x ∈ Ico (-48.5) (c 1), -T x ∈ Ioo (44.49:ℝ) 45.20
  interior : Real.sqrt (∫ x in Ioc (c 1) (c 12), (T x-Outer.Debit.continued θ c x)^2 ∂classical.source) < 3.65e-10
  cells : ∀ i : Fin 13, ∀ x ∈ Ioc (c i.castSucc) (c i.succ), Outer.Debit.continued θ c x = nominalPoly θ i x
  rightEnd : Real.sqrt (∫ x in Ioc (c 12) 48.5, (T x-nominalPoly θ 12 x)^2 ∂classical.source) < 1.70e-10
  leftEnd : Real.sqrt (∫ x in Ico (-48.5) (c 1), (T x-nominalPoly θ 0 x)^2 ∂classical.source) < 1.70e-10

theorem cuts_of_moved (hθ : |θ-Outer.Debit.phase| ≤ 0.00026) (hc : Moved c (refcut θ)) : Cuts c :=
  (Outer.Local13.family (small_argument (hθ.trans (by norm_num)))).cuts c hc

theorem mono_of_cuts (hc : Cuts c) : StrictMono c :=
  Fin.strictMono_iff_lt_succ.mpr fun j => by linarith [cell_length hc j]

theorem cell_formula (hθ : |θ-Outer.Debit.phase| ≤ 0.00026) (hc : Moved c (refcut θ)) (i : Fin 13) {x : ℝ}
    (hx : x ∈ Ioc (c i.castSucc) (c i.succ)) : Outer.Debit.continued θ c x = nominalPoly θ i x := by
  have hh := cuts_of_moved hθ hc
  rw [Outer.Debit.continued,correction_eq hh hx,anchorSignal,piecewise_eq hh hx,add_sub_cancel_right]
  rfl

/-- The end value of the entry data is the outward right trace of the signal at the sixth switch. -/
theorem trace_value (ht : T ∈ classical.canonical) (a : Earlier T θ c u) (s : Bool) :
    u s = sideLaw s T (position s c) := by
  let b := a.region ht
  obtain ⟨hi,_⟩ := b.terminal s
  obtain ⟨hv,_⟩ := side_valid ht s
  have ho := (Remote.canonical_policy hv).opt
  rw [side_fit ht s] at ho
  have hr := (b.ray s).opt
  apply le_antisymm
  · apply ge_of_tendsto (hv.2.2 (position s c))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ordered classical.Kpos hy hi.first (ho y)
  have hl : Tendsto (fun y => u s+0.074*(y-position s c)) (𝓝[>] (position s c)) (𝓝 (u s)) := by
    have : ContinuousAt (fun y => u s+0.074*(y-position s c)) (position s c) := by fun_prop
    simpa only [sub_self,mul_zero,add_zero] using this.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT (by linarith : position s c < position s c+3.25)] with y hy
  exact (ordered classical.Kpos hy.1 (ho _) (hr y)).trans (hi.near y hy)

theorem reflected_integral (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in Ico (-b) (-a), f (-x) ∂classical.source = ∫ x in Ioc a b, f x ∂classical.source := by
  have hm : MeasurePreserving (fun x : ℝ => -x) classical.source classical.source :=
    ⟨measurable_neg,Remote.reflect_map _⟩
  have he := hm.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioc a b)
  rw [← he]
  congr 2
  ext x
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> simp only at * <;> linarith

/-- E.22 for any entry data at the actual switches. -/
theorem reached_of_entry (ht : T ∈ classical.canonical) (a : Earlier T θ c u) (m : Middle T c) :
    Reached T θ c := by
  obtain ⟨g,hp,hs,hin,hr⟩ := from_region (a.region ht) m a.bound47 a.bound485
  have d := exits_checked ht a m
  have w : Joint.Comparisons T θ c u :=
    ⟨d,Wits.Gaussian.V14.Red.EP.earlier ht a,(listed_at_entry ht d).1,(listed_at_entry ht d).2⟩
  obtain ⟨_,_,hθ,hv,_⟩ := p_single_v14 sharp_facts sharp_anchor.2 ht (Joint.witness w ht)
  have hc := Packet.exact_six ht d hθ hv
  have hj := twelve_of_closed hc
  have hm := mono_of_cuts (cuts_of_moved a.phaseBox a.layout)
  have hs' (s : Bool) (i : Fin 6) :
      signedCut (Arc.offset θ (moves θ c)) s i = c (Arc.rank (key s i)) := by
    rw [signed_exact,reroute]
  have h12 := hr true
  have h1 := hr false
  have e12 := trace_value ht a true
  have e1 := trace_value ht a false
  have hlt := mono_choice classical.Kpos (Remote.canonical_policy ht).opt
  have hed := edges (θ:=θ) (a.phaseBox.trans (by norm_num))
  refine ⟨hp,⟨a.layout.1,a.layout.2.1⟩,?_,hm,?_,hs,⟨h12.1,h1.1⟩,⟨ht.2.2 _,?_⟩,⟨hlt.tendsto_nhdsLT _,?_⟩,h12.2.2.1,
    ?_,hin,fun i x hx => cell_formula a.phaseBox a.layout i hx,?_,?_⟩
  · have h7 := a.layout.2.2 7
    rw [show displacement 7 = 0 by rfl] at h7
    have h0 : c 7-refcut θ 7 = 0 := abs_nonpos_iff.mp (h7.trans (by norm_num [Outer.Rows.coord]))
    rw [cuts_eq,(anchored_switches θ).2.2] at h0
    linarith only [h0]
  · intro x hx
    constructor
    · intro hh
      rcases lt_trichotomy x 0 with h0|h0|h0
      · obtain ⟨i,hi⟩ : x ∈ range (signedCut (Arc.offset θ (moves θ c)) false) := by
          rw [← hj.negative]
          exact ⟨hh,hx.1,h0⟩
        refine ⟨Arc.rank (key false i),?_,?_,by rw [← hi,hs']⟩
        · exact (by decide : ∀ i : Fin 6, 0 < (Arc.rank (key false i)).val) i
        exact (by decide : ∀ i : Fin 6, (Arc.rank (key false i)).val < 13) i
      · exact (hj.zero (h0 ▸ hh)).elim
      obtain ⟨i,hi⟩ : x ∈ range (signedCut (Arc.offset θ (moves θ c)) true) := by
        rw [← hj.positive]
        exact ⟨hh,h0,hx.2⟩
      refine ⟨Arc.rank (key true i),?_,?_,by rw [← hi,hs']⟩
      · exact (by decide : ∀ i : Fin 6, 0 < (Arc.rank (key true i)).val) i
      exact (by decide : ∀ i : Fin 6, (Arc.rank (key true i)).val < 13) i
    rintro ⟨i,h0,h13,rfl⟩
    obtain ⟨k,rfl⟩ := Arc.inner_rank i (by rintro rfl; exact absurd h0 (by decide))
      (by rintro rfl; exact absurd h13 (by decide))
    obtain ⟨s,j,rfl⟩ : ∃ s j, key s j = k := ⟨_,_,key_round k⟩
    rw [← hs']
    cases s
    · have : signedCut (Arc.offset θ (moves θ c)) false j ∈
          {x | x ∈ Gain.jumps T ∧ x ∈ Ico (-49.4:ℝ) 0} := by rw [hj.negative]; exact ⟨j,rfl⟩
      exact this.1
    have : signedCut (Arc.offset θ (moves θ c)) true j ∈
        {x | x ∈ Gain.jumps T ∧ x ∈ Ioc (0:ℝ) 49.4} := by rw [hj.positive]; exact ⟨j,rfl⟩
    exact this.1
  · have := h12.2.1
    rwa [e12] at this
  · have := h1.2.1
    rw [e1] at this
    change -leftSignal T (- -c 1) ∈ _ at this
    rwa [neg_neg] at this
  · intro x hx
    have := h1.2.2.1 (-x) ⟨neg_lt_neg hx.2,by linarith only [hx.1]⟩
    change -T (- -x) ∈ _ at this
    rwa [neg_neg] at this
  · have := h12.2.2.2
    unfold lastError at this
    simp only [fun x => (hed x).2] at this
    exact this
  have := h1.2.2.2
  unfold lastError at this
  rw [← reflected_integral] at this
  simp only [fun x => (hed x).1,neg_neg] at this
  have hq : ∀ x : ℝ, (orient false T (-x) - -nominalPoly θ 0 x)^2 = (T x-nominalPoly θ 0 x)^2 := by
    intro x
    change (-T (- -x) - -nominalPoly θ 0 x)^2 = _
    rw [neg_neg]
    ring
  change Real.sqrt (∫ x in Ico (-48.5) (- -c 1), (orient false T (-x) - -nominalPoly θ 0 x)^2
    ∂classical.source) < _ at this
  simp only [hq,neg_neg] at this
  exact this

/-- E.22 with the printed normalization: for every canonical optimum and every nearest switch `θ ≥ 0`. -/
theorem reached_oriented (d : AllComparisons) (ht : T ∈ classical.canonical) (ho : oriented T θ) :
    Reached T θ (grid ht θ) :=
  reached_of_entry ht (entry_of_all d ht ho).1 (entry_of_all d ht ho).2

/-- Proposition E.22 for every optimal pair, after the reflection that makes a nearest switch nonnegative. -/
theorem E22_from_all (d : AllComparisons)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
      ∃ θ, nearest T θ ∧ 0 ≤ θ ∧ ∃ c, Reached T θ c := by
  obtain ⟨⟨U,hu,he,_⟩,_⟩ := sharp_of_prior (geometry_of_all d) _ _ hs hp
  obtain ⟨T,ht,hf,θ,ho⟩ := choose_side hu
  exact ⟨T,ht,hf.imp he.trans he.trans,θ,ho.1,ho.2.1,_,reached_oriented d ht ho⟩

/-- The same clauses from `PriorGeometryAndRows` alone. `θ` is then the seventh cut `c 7`, one of the switches; that it is a
nearest one is not part of `PriorGeometryAndRows`. -/
theorem E22_from_prior (g : PriorGeometryAndRows)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
      ∃ θ c, Reached T θ c := by
  obtain ⟨⟨U,hu,he,_⟩,_⟩ := sharp_of_prior g _ _ hs hp
  obtain ⟨T,ht,hf,θ,c,u,a,m,_⟩ := g U hu
  exact ⟨T,ht,hf.imp he.trans he.trans,θ,c,reached_of_entry ht a m⟩

end Wits.Gaussian.V14.Inward.Jumps.Claims
end


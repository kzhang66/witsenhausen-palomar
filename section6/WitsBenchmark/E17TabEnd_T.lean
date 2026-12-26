/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E17TabShore
public import WitsBenchmark.CP66SourceData_T

@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP61Endcap, CP63Physical, CP63Shift, CP64TrialGrid, CP64Terminal, CP65Trials, CP66SourceData that depend on `Retained`. -/
/-! ### from CP61Endcap -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 24000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ r a q : ℝ} {c : Fin 14 → ℝ}
theorem retained_exit (ht : T ∈ classical.canonical) (k : Bool)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (hθ : |θ-phase| ≤ 0.00026)
    (h₁ : |r-Late.Fifth.nominal k θ| ≤ 0.00075)
    (h₂ : |a-Late.Fifth.stop k θ| ≤ 0.0615)
    (h₃ : Late.fifthError classical (orient k T) k r a θ ≤ (9.6e-7+2.8*6.14e-7)^2)
    (hj : r ∈ jumps (sideLaw k T)) (hk : a ∈ jumps (sideLaw k T))
    (hl : q ∈ jumps (sideLaw k T))
    (hn : Next (sideLaw k T) r a) (hm : Next (sideLaw k T) a q) : q < 40.81 := by
  let V := sideLaw k T
  have hv : V ∈ classical.canonical := (side_valid ht k).1
  have hp : Remote.Policy classical (orient k T) (classical.fit V) := by
    rw [side_fit ht k]
    cases k
    · exact Remote.reflect_policy (Remote.canonical_policy ht)
    exact Remote.canonical_policy ht
  obtain ⟨h₄,h₅⟩ := Late.Fifth.displaced k hθ h₁ h₂
  have hx : a ∈ Icc (20:ℝ) 34.5 := ⟨by linarith only [h₅.1],by linarith only [h₅.2]⟩
  have hy : r ∈ Icc (20:ℝ) 34.5 := ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩
  have hprev := (outward_arc hv (h _ hv).1 (he _ hv) hy hj hk hn).1
  obtain ⟨hnext,hrisk,hcenter,hjump,_,_⟩ := outward_arc hv (h _ hv).1 (he _ hv) hx hk hl hm
  have hd := hr _ hv r a q ⟨by linarith only [hx.1],hx.2⟩ hj hk hl hn hm
  obtain ⟨hg,hg',hlow,hhigh,_⟩ := hd.bounds.pin
    (show a ∈ Icc (31.9:ℝ) 32.04 from ⟨by linarith only [h₅.1], h₅.2⟩)
  have hgap : Outer.intervalMean classical (pieceAt V q) a q -
      Outer.intervalMean classical (pieceAt V a) r a ∈ Icc (7.99:ℝ) 8.153 := by
    rw [piece_mean,piece_mean]
    exact ⟨hg.le,hg'.le⟩
  have hoff : Outer.intervalMean classical (pieceAt V q) a q - a ∈ Icc (3.819:ℝ) 4.029 := by
    rw [piece_mean]
    exact ⟨hlow.le,hhigh.le⟩
  have ho : classical.optimum ≤ 0.167 :=
    (Wits.Gaussian.V14.Red.classical_upper (p:=classical) (by norm_num [classical]) rfl).trans (by norm_num)
  refine Late.switch_lt hp rfl (by norm_num [classical]) ho k hθ h₁ h₂ h₃
    hnext hprev ?_ ?_ rfl hgap hoff hcenter ?_ ?_
  · exact fun _ hx => (side_eq ht k (hn.2 _ hx)).trans (piece_inner hx.2).symm
  · exact fun _ hx => (side_eq ht k (hm.2 _ hx)).trans (piece_inner hx.2).symm
  · intro x hx
    have hi := ordered classical.Kpos hx ((Remote.canonical_policy hv).opt q) (hp.opt x)
    rw [piece_right]
    exact (by norm_num : (4.2:ℝ) ≤ 4.6).trans (hjump.le.trans (sub_le_sub_right hi _))
  obtain ⟨y,hy,hf⟩ := Late.realizes classical hnext hm.1
  rw [←hf]
  exact (hrisk y hy).le.trans (by norm_num)

theorem exits_of_kept (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (hθ : |θ-phase| ≤ 0.12)
    (hd : Fill.WideLift.sharedInterior c (grid ht θ)) (hc : Moved c (Fill.WideLift.refcut θ))
    (hi : credit13 θ c) (hs : preserve13 T θ c) :
    WideSetup θ (grid ht θ) ∧
    ∀ k, Outer.Debit.position k (grid ht θ) < 40.81 := by
  obtain ⟨S,hS,hh,hkeep⟩ := hs
  have hcost := wide_costs (p:=classical) (θ:=θ) rfl hθ hc hS hi hh
  refine ⟨⟨hθ,c,classical.optimum,_,S,hd,hc,le_rfl,le_rfl,hS,hcost⟩,?_⟩
  let w := Outer.Debit.norm classical 49.4 (Fill.WideLift.signal θ c) S
  have hprice := compare_wide (I:=classical.optimum) (θ:=θ) (c:=c) rfl hθ hc hS hcost
  have hed : 1e-7*(θ-phase)^2+Fill.WideLift.effort classical θ c w < 5.928e-15 := by
    change classical.optimum-classical.optimum+Fill.WideLift.effort classical θ c w ≤
      classical.optimum-(classical.optimum-4.324e-23+1e-7*(θ-phase)^2)+6e-20+
      2*Fill.wide classical at hprice
    linarith only [hprice,Fill.thirteen (p:=classical) rfl]
  obtain ⟨htight,hV,hw,hE⟩ := Fill.wide_phase hed
  have hcuts : Cuts c := (Outer.Wide13.family (Late.Fifth.arg htight.le)).cuts c hc
  obtain ⟨_,hadm,_⟩ := hcost.receiver
  intro k
  have hp : Remote.Policy classical (orient k T) (orient k (classical.fit T)) := by
    cases k
    · exact Remote.reflect_policy (Remote.canonical_policy ht)
    exact Remote.canonical_policy ht
  have h₄ : fourth k (grid ht θ) = fourth k c := by
    cases k
    · exact congrArg Neg.neg (hd 3 (by decide) (by decide))
    exact hd 10 (by decide) (by decide)
  have h₅ : previous k (grid ht θ) = previous k c := by
    cases k
    · exact congrArg Neg.neg (hd 2 (by decide) (by decide))
    exact hd 11 (by decide) (by decide)
  obtain ⟨h₁,h₂⟩ := Fill.WideLift.tight (p:=classical) rfl htight.le hE k
  obtain ⟨hu,hv⟩ := Late.Fifth.displaced k htight.le h₁ h₂
  have h₃ := Fill.WideLift.fifth_error (p:=classical) rfl htight.le hcuts hadm hp k
    (by linarith only [hu.1]) (by linarith only [hv.2]) (hkeep k) hV.le hw.le
  obtain ⟨hj,hk,hl⟩ := outward_jumps ht ho k
  obtain ⟨hn,hm⟩ := grid_out ht θ k
  rw [h₄] at hj hn
  rw [h₅] at hk hn hm
  exact retained_exit ht k h he hr htight.le h₁ h₂ h₃ hj hk hl hn hm

/-- Once the first wide comparison is available, its effort limits
the true fifth cuts. The tighter implication in the terminal test can
then be applied without hypotheses on the true sixth cuts. -/
theorem lower_of_setup (hr : actualReads) (w : TerminalFloor)
    (ht : T ∈ classical.canonical) (ho : oriented T θ) (d : WideSetup θ (grid ht θ)) :
    ∀ k, 39.93 < Outer.Debit.position k (grid ht θ) := by
  obtain ⟨c,I,j,S,hd,hc,hi,hj,hu,hh⟩ := d.trial
  obtain ⟨hθ,he⟩ := Fill.WideLift.stage_budget (p:=classical) (θ:=θ) (c:=c)
    rfl d.preliminary hc hi hj hu hh
  intro k
  let p := previous k (grid ht θ)
  let q := Outer.Debit.position k (grid ht θ)
  have hp : p ∈ Icc (31.90:ℝ) 32.04 := Fill.WideLift.previous_price rfl hθ he hd k
  have hv := (side_valid ht k).1
  obtain ⟨h₁,h₂,h₃⟩ := outward_jumps ht ho k
  obtain ⟨hn,hm⟩ := grid_out ht θ k
  have hb := (hr _ hv _ p q ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
    h₁ h₂ h₃ hn hm).bounds
  have hg : 5.8 < q-p := (hb.s6 (show p ∈ Icc (30:ℝ) 34.5 from
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩)).2.2.2.2.2.2.2
  exact (w _ hv p q ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ h₂ h₃ hm hg).2
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩

/-- Both orientations, with the real fifth cells in the same comparison
used for the center localization. No sixth-cut range or displacements
are among the inputs. -/
theorem actual_of_initial (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (w : TerminalFloor) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : Read.ActualRows T θ (grid ht θ) := by
  obtain ⟨hθ,hm⟩ := Read.Comparison12.changed hr ht ho (h12 (nearest_phase ht ho hr))
  have hs := stable_at_grid h hcore he ht ho
  have hd : Fill.WideLift.sharedInterior (template θ (grid ht θ)) (grid ht θ) :=
    fun j hj hj' => template_shared _ _ j (by omega) (by omega)
  have ha := actual_setup ht ho h he hr w hθ.le hm (template_shared _ _) hs
  obtain ⟨d,hu⟩ := exits_of_kept ht ho h he hr (hθ.le.trans (by norm_num)) hd
    (hm.moved hθ.le) (h13 hθ hm) ha
  exact Read.actual_of_wide ht ho (Read.physical_wide_rows hr ht ho d
    (fun k => ⟨lower_of_setup hr w ht ho d k,(hu k).le⟩))

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP63Physical -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {r a c k m n : ℝ}
theorem left_prior_gap (h : Reads (atCut r k a m n)) (hr : r ∈ Icc (23.55:ℝ) 32.36) :
    r-k ≤ 8.35 ∧ 7.19 ≤ n-m := by
  have hw := (h.bounds.short ⟨by change 23.5 ≤ r;linarith only [hr.1],
    by change r ≤ 32.47;linarith only [hr.2]⟩).1
  refine ⟨hw.le,?_⟩
  rcases le_or_gt r 25 with hx|hx
  · exact (h.bounds.s4 ⟨by change 20 ≤ r;linarith only [hr.1],hx⟩).1.le
  rcases le_or_gt r 30 with hy|hy
  · exact (by norm_num : (7.19:ℝ) ≤ 7.5).trans (h.bounds.s5 ⟨hx.le,hy⟩).1.le
  exact (by norm_num : (7.19:ℝ) ≤ 7.85).trans (h.bounds.s6
    ⟨hy.le,by change r ≤ 34.5;linarith only [hr.2]⟩).1.le

theorem prior_ceiling (ht : T ∈ classical.canonical)
    (h : Passage classical T) (he : LaterOnly classical T)
    (hb : actualReads) (hr : r ∈ Icc (23.55:ℝ) 32.36)
    (hj : r ∈ jumps T) (ha : a ∈ jumps T) (hn : Next T r a) :
    leftSignal T r ≤ Outer.intervalMean classical T r a-6.77 := by
  obtain ⟨hk,hk'⟩ := leftN_spec ht r
  obtain ⟨hw,hg⟩ := left_prior_gap (hb _ ht _ r a
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩ hk hj ha hk' hn) hr
  obtain ⟨_,_,b,_,v,_,_,hv,_,_,hen,hw',hi,⟨_,_,_,H,hc⟩,_⟩ := h
  have hl : 6.45 ≤ v := by linarith only [hv.start.1,hen.1.1]
  have hs := stable_late_branch ht H hi hl hc he _ r (by linarith only [hw'.2,hr.1])
    (by linarith only [hr.2]) hk hj hk'
  have hf := piece_branch ht hk' hs
  have hh := (abs_le.mp (Late.fluctuation_bound classical hk'.1 hf
    (by linarith only [hw]) (show r ∈ Icc (leftN ht r) r from ⟨hk'.1.le,le_rfl⟩))).2
  rw [Late.fluctuation,piece_right,piece_mean] at hh
  linarith only [hg,hh]

theorem actual_pair_data (ht : T ∈ classical.canonical)
    (h : Passage classical T) (he : LaterOnly classical T)
    (hb : actualReads) (hl : a ∈ Icc (31.59:ℝ) 32.36)
    (ha : a ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T a c)
    (hw : c-a ∈ Ioc (5.8:ℝ) 8.06) :
    Late.PairData classical T (pieceAt T c) (pieceAt T a) (leftN ht a) a c ∧
    leftSignal T (leftN ht a)-Outer.intervalMean classical T a c ≤ -14.70 := by
  obtain ⟨hj,hm⟩ := leftN_spec ht a
  have hh : a ∈ Icc (0:ℝ) 34.5 := ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
  obtain ⟨hu,hg⟩ := Reads.width_at (hb _ ht _ a c hh hj ha hc hm hn) hl
  have hr : leftN ht a ∈ Icc (23.55:ℝ) 32.36 :=
    ⟨by linarith only [hu,hl.1],hm.1.le.trans hl.2⟩
  have hf := (outward_arc ht h he ⟨by linarith only [hl.1],hh.2⟩ ha hc hn).1
  have hg' := (outward_arc ht h he
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩ hj ha hm).1
  refine ⟨⟨rfl,(canonical_policy ht).adm.sig,hl,hw,hm.1,hu,hf,
    fun _ hx => (piece_inner hx.2).symm,hg',fun _ hx => (piece_inner hx.2).symm,?_⟩,?_⟩
  · rwa [piece_mean,piece_mean]
  linarith only [prior_ceiling ht h he hb hr hj ha hm,hg.1]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP63Shift -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a c : ℝ}
theorem shifted_bound (ht : T ∈ classical.canonical)
    (h : Passage classical T) (he : LaterOnly classical T)
    (hb : actualReads) (hl : a ∈ Icc (31.59:ℝ) 32.36)
    (ha : a ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T a c)
    (hw : c-a ∈ Ioc (5.8:ℝ) 8.06)
    (hm : 3401*Outer.Q classical c ≤ Source.mass classical a c)
    (hu : 7.28 ≤ T c-Outer.intervalMean classical T a c) :
    R (classical.fit T) (Outer.intervalMean classical T a c+0.15) ≤ 0.13 := by
  obtain ⟨hd,hv⟩ := actual_pair_data ht h he hb hl ha hc hn hw
  rw [←piece_mean T a c]
  refine hd.query (canonical_policy ht) hm ?_ ?_
  · intro t ht'
    have hh : T t ≤ leftSignal T (leftN ht a) := le_csSup
      ((ordered_policy ht).map_bddAbove bddAbove_Iio) ⟨t,ht',rfl⟩
    rw [piece_mean]
    linarith only [hh,hv]
  intro t ht'
  rw [piece_mean]
  linarith only [hu,ordered_policy ht ht'.le]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP64TrialGrid -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 50000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {p c : ℝ}
theorem physical_trial (ht : T ∈ classical.canonical)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (hl : p ∈ Icc (31.59:ℝ) 32.36)
    (hp : p ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T p c)
    (hw : c-p ∈ Ioc (5.8:ℝ) 8.06) :
    Late.TrialData classical T (pieceAt T c) (classical.fit T) p c (T c)
      (T c-Outer.intervalMean classical T p c) := by
  obtain ⟨hj,hm⟩ := leftN_spec ht p
  have hd := (hr _ ht _ p c ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
    hj hp hc hm hn).bounds.core hl
  obtain ⟨hg,_,_,hjump,hu,_⟩ := outward_arc ht (h _ ht).1 (he _ ht)
    ⟨by linarith only [hl.1],by linarith only [hl.2]⟩ hp hc hn
  refine ⟨canonical_policy ht,rfl,by norm_num [classical],hl,hw,hg,
    fun _ hx => (piece_inner hx.2).symm,?_,?_,?_,(canonical_policy ht).opt c,hu⟩
  · rw [piece_mean]
    exact hd.2.2.1.le
  · rw [piece_mean]
  obtain ⟨x,hx,hv⟩ := Late.realizes classical hg hn.1
  have hle := (hg.difference hx.1 le_rfl hx.2).1
  rw [hv,piece_mean,piece_right] at hle
  linarith only [hle,hjump]

theorem terminal_from_trial (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (htest : ShiftedRisk) : TerminalFloor := by
  intro T ht p c hl hp hc hn hw
  have hs : 8.06 < c-p := by
    by_contra! hh
    have hd := physical_trial ht h he hr hl hp hc hn ⟨hw,hh⟩
    have hu := htest _ ht p c hl hp hc hn ⟨hw,hh⟩ (hd.ratio0 hw.le) hd.separated
    have hf := hd.price
    rw [piece_mean] at hf
    exact (not_le_of_gt hf) hu
  exact ⟨by linarith only [hl.1,hs],fun hu => by linarith only [hu.1,hs]⟩

/-- The two implications in the terminal-cut theorem (rank, Theorem
terminal100), without any prior restriction on the intervening width. -/
theorem terminal_100 (hr : actualReads) (w : TerminalFloor)
    (ht : T ∈ classical.canonical) (hp : p ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T p c) :
    (p ∈ Icc (31.59:ℝ) 32.36 → 39.65 < c) ∧
    (p ∈ Icc (31.87:ℝ) 32.08 → 39.93 < c) := by
  obtain ⟨hj,hm⟩ := leftN_spec ht p
  have aux (hl : p ∈ Icc (31.59:ℝ) 32.36) :
      39.65 < c ∧ (p ∈ Icc (31.87:ℝ) 32.08 → 39.93 < c) := by
    have hb := (hr _ ht _ p c ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
      hj hp hc hm hn).bounds
    have hg : 5.8 < c-p := (hb.s6 (show p ∈ Icc (30:ℝ) 34.5 from
      ⟨by linarith only [hl.1],by linarith only [hl.2]⟩)).2.2.2.2.2.2.2
    exact w _ ht p c hl hp hc hn hg
  exact ⟨fun hl => (aux hl).1,fun hl =>
    (aux ⟨by linarith only [hl.1],by linarith only [hl.2]⟩).2 hl⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP64Terminal -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option Elab.async false
theorem shifted_risk (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) : ShiftedRisk :=
  fun _ ht => fun _ _ => shifted_bound ht (h _ ht).1 (he _ ht) hr

theorem terminal_of_rows (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) : TerminalFloor :=
  terminal_from_trial h he hr (shifted_risk h he hr)

variable {T : ℝ → ℝ} {θ p c : ℝ}
theorem terminal_100_of_rows (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical)
    (hp : p ∈ jumps T) (hc : c ∈ jumps T) (hn : Next T p c) :
    (p ∈ Icc (31.59:ℝ) 32.36 → 39.65 < c) ∧
    (p ∈ Icc (31.87:ℝ) 32.08 → 39.93 < c) :=
  terminal_100 hr (terminal_of_rows h he hr) ht hp hc hn

theorem actual_from_credit (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∃ n, credit12 θ (initialCuts θ (grid ht θ)) n)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : Read.ActualRows T θ (grid ht θ) := by
  refine actual_of_initial h hcore he hr (terminal_of_rows h he hr) ht ho ?_ h13
  intro hθ
  obtain ⟨_,hi⟩ := h12 hθ
  exact Travel.Read.comparison_from_credit ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hi


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
/-! ### from CP65Trials -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxHeartbeats 16000000
set_option maxRecDepth 46000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ} {n : Outer.Rows.Twelve.Panel}
theorem changed_from_phase (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Travel.Continuation) (hr : actualReads)
    (hi : arc_credit θ (initialCuts θ (grid ht θ)) n) :
    |θ-phase| < 0.021 ∧ Fill.Align.Changed (template θ (grid ht θ)) θ := by
  obtain ⟨u,l,hR,hL⟩ := Travel.Read.shores ht ho g hr
  have h := Travel.Read.first_fill ht ho g hr hR hL
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have hfirst : compare12 θ (initialCuts θ (grid ht θ)) 1.064e-9 :=
    ⟨_,h.eligible,Fill.first_extension h.right h.left h.boundsR h.boundsL (canonical_policy ht) hk rfl⟩
  have hmax : θ ≤ 3.356 := (nearest_phase ht ho hr).trans (by norm_num)
  have hm := initialMoved ht (Travel.Read.short ht ho hr)
  obtain ⟨_,hw⟩ := debit_phase ho.2.1 hmax hm hi hfirst
  have hh := Fill.initial_phase ho.2.1 hmax hw
  have he := Travel.Read.from_debit ht ho g hr hR h hw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he.next hh
  have hsecond : compare12 θ (initialCuts θ (grid ht θ)) 2.125e-11 :=
    ⟨_,h₆,Fill.second_extension h₁ h₂ (canonical_policy ht) h₃ h₄ h₅ rfl⟩
  obtain ⟨w,hw'⟩ := debit_phase ho.2.1 hmax hm hi hsecond
  obtain ⟨_,hθ,hh'⟩ := Fill.next_phase hh.le hw'
  have hd := Fill.Align.centered12 (initialShared θ (grid ht θ)) (grid_anchor ht θ) classical w
  exact ⟨hθ,aligned ht ho hr hθ.le hmax hd hh'⟩

theorem actual_from_phase_bounds (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∃ n, arc_credit θ (initialCuts θ (grid ht θ)) n)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : Read.ActualRows T θ (grid ht θ) := by
  obtain ⟨_,hi⟩ := h12 (nearest_phase ht ho hr)
  obtain ⟨hθ,hm⟩ := changed_from_phase ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hi
  have w := terminal_of_rows h he hr
  have hs := stable_at_grid h hcore he ht ho
  have hd : Fill.WideLift.sharedInterior (template θ (grid ht θ)) (grid ht θ) :=
    fun j hj hj' => template_shared _ _ j (by omega) (by omega)
  have ha := actual_setup ht ho h he hr w hθ.le hm (template_shared _ _) hs
  obtain ⟨d,hu⟩ := exits_of_kept ht ho h he hr (hθ.le.trans (by norm_num)) hd
    (hm.moved hθ.le) (h13 hθ hm) ha
  exact Read.actual_of_wide ht ho (Read.physical_wide_rows hr ht ho d
    (fun k => ⟨lower_of_setup hr w ht ho d k,(hu k).le⟩))


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 16000000
set_option maxRecDepth 42000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}
theorem initial_paths (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ)
    (h12 : ∀ k : Fin 32, 3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 →
      arcTests θ (initialCuts θ (grid ht θ)) k) :
    ∃ n, arc_credit θ (initialCuts θ (grid ht θ)) n := by
  have hv := Travel.Read.short ht ho hr
  have hl := nearest_phase ht ho hr
  obtain ⟨k,ha,hb,_⟩ := cover_twelve (p:=classical) rfl ho.2.1
    (hl.trans (by norm_num [phase]))
  exact ⟨k,arcTests_credit (initialMoved ht hv) hv k ha hb (h12 k ha hb)⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
/-! ### from CP66SourceData -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 11000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}
theorem actual_from_paths (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∀ k : Fin 32,
      3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 →
      arcTests θ (initialCuts θ (grid ht θ)) k)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      ∀ k : Fin 4, phase-0.12+0.06*k.val ≤ θ → θ ≤ phase-0.12+0.06*(k.val+1) →
      wideTests θ (template θ (grid ht θ)) k) : Read.ActualRows T θ (grid ht θ) :=
  actual_from_phase_bounds h hcore he hr ht ho
    (fun hh => initial_paths hr ht ho (h12 hh))
    (fun hh hc => wide_paths hh hc (h13 hh hc))

theorem actual_from_observations (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∀ k : Fin 32,
      3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 →
      arc_observations θ (initialCuts θ (grid ht θ)) k)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      ∀ k : Fin 4, phase-0.12+0.06*k.val ≤ θ → θ ≤ phase-0.12+0.06*(k.val+1) →
      wide_observations θ (template θ (grid ht θ)) k) : Read.ActualRows T θ (grid ht θ) := by
  refine actual_from_paths h hcore he hr ht ho ?_ ?_
  · intro hh k hl hu
    exact Moving.Matrix.arc_observed (p:=classical) rfl (Travel.Read.short ht ho hr) k hl hu (h12 hh k hl hu)
  intro hh hc k hl hu
  exact Moving.Matrix.wide_observed (p:=classical) rfl (hh.le.trans (by norm_num))
    (changed_speed hc hh.le) k (h13 hh hc k hl hu)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 16000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}
theorem actual_from_source_rows (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hi : Rule.Block.Half.InteriorArc) (ha : ArcData) (hw : WideData)
    (h12 : θ ≤ 3.348 → ∀ k : Fin 32,
      3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 →
      arcRows θ (initialCuts θ (grid ht θ)) k)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      ∀ k : Fin 4, phase-0.12+0.06*k.val ≤ θ → θ ≤ phase-0.12+0.06*(k.val+1) →
      wideRows θ (template θ (grid ht θ)) k) : Read.ActualRows T θ (grid ht θ) := by
  refine actual_from_observations h hcore he hr ht ho ?_ ?_
  · intro hh k hl hu
    exact ha.observations (Travel.Read.short ht ho hr) k hl hu (h12 hh k hl hu)
  intro hh hc k hl hu
  exact hw.observations hi (changed_speed hc hh.le) (hh.le.trans (by norm_num)) k (h13 hh hc k hl hu)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end

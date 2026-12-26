/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SplitFinal_T
public import WitsBenchmark.WinNine_T

@[expose] public section

/-! E.18 split, part 4: the same premises with the nine-window form of E.19 (six weak windows, one late window, one wide window, the
motion window). The boundary between coarse and sharp rows is `3.1838`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Split
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open MovingPanels (own)
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
open Need (WideNear)
open Merge (WeakWindow LateWindow NearWindow weak weak_cover weak_pairs weak_panel late_panel scales_low late_scales lifts_controls
  lifts30_30 lifts30_31 forms12_any credit_any)
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {θ : ℝ}

theorem loose_of_weak (h : ∀ g : Fin 6, ∃ rows, WeakWindow (weak g).1 (weak g).2.1 (weak g).2.2 rows)
    (h0 : 0 ≤ θ) (h1 : θ < 3.1838) : LooseAt θ := by
  intro x hv
  have hb : θ ≤ 3.355 := h1.le.trans (by norm_num)
  let j := ⌊θ*256/3.355⌋₊
  have j₁ : (j:ℝ) ≤ θ*256/3.355 := Nat.floor_le (by positivity)
  have j₂ : θ*256/3.355 < j+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by norm_num)] at j₁
  rw [div_lt_iff₀ (by norm_num)] at j₂
  have hj : j < 243 := by
    have : (j:ℝ) < 243 := by linarith only [j₁,h1]
    exact_mod_cast this
  obtain ⟨g,g₁,g₂⟩ := weak_cover j hj
  have hk : j/8 < 32 := by omega
  let k : Fin 32 := ⟨j/8,hk⟩
  have hkv : k.val = j/8 := rfl
  have k₁ : (8:ℝ)*k.val ≤ j := by exact_mod_cast (show 8*k.val ≤ j by omega)
  have k₂ : (j:ℝ)+1 ≤ 8*(k.val+1) := by exact_mod_cast (show j+1 ≤ 8*(k.val+1) by omega)
  have hP := weak_pairs g k (by omega) (by omega)
  obtain ⟨rows,w⟩ := h g
  have hl : 3.355*k.val/32 ≤ θ := by linarith only [k₁,j₁]
  have hr' : θ ≤ 3.355*(k.val+1)/32 := by linarith only [k₂,j₂]
  have a₁ : (((weak g).1:ℕ):ℝ) ≤ j := by exact_mod_cast g₁
  have a₂ : (j:ℝ)+1 ≤ ((weak g).1:ℕ)+((weak g).2.1:ℕ) := by exact_mod_cast g₂
  have hin : |((512000:ℤ):ℝ)*θ-((3355*(2*((weak g).1:ℤ)+((weak g).2.1:ℤ)):ℤ):ℝ)| ≤ ((3355*((weak g).2.1:ℤ):ℤ):ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith only [a₁,a₂,j₁,j₂]
  have hu := scales_low (p:=classical) rfl hP.2 hl hr'
  refine ⟨_,_,own (MovingPanels.twelve (weak g).2.2) rows,lifts_controls rfl hv hP.1 hl hr',
    forms12_any rfl hv _ h0 hb rows (w.table θ hin _ hv),fun _ => ?_⟩
  have hw := (weak_panel (weak g).2.2 rows w.margin).weight (c:=shortCuts θ)
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2) (delta12 θ x)
  rwa [show (0.04:ℝ)-4/10100 = 4/101 by norm_num] at hw

theorem late_of_span {rows : List (List Int)} (h : LateWindow rows) (hP : ArcPrice) (hR : LateRows 3.1838) : LateOut 3.1838 := by
  intro θ x h0 h1 hx hv
  have hp : classical.σ = 5 := rfl
  have ha : 0 ≤ θ := by linarith only [h0]
  have hb : θ ≤ 3.355 := by linarith only [h1]
  have hin : |((10000:ℤ):ℝ)*θ-((32659:ℤ):ℝ)| ≤ ((821:ℤ):ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith only [h0,h1]
  have hm := forms12_any hp hv 30 ha hb rows (h.table θ hin _ hv)
  have g := short_grid ha hb 30 hv.cap
  obtain ⟨he,hg,hj,hs⟩ := (hR θ ⟨h0,h1⟩).initial (fun i => (hv.cap i).trans (by norm_num)) g
  have hq : PathTests classical (own (MovingPanels.twelve 30) rows) shortSel (shortCuts θ) (delta12 θ x)
      (arcLambda 30) (shortTrial 30 θ (delta12 θ x)) (price12 θ) 1.2e-10 2e-10 := by
    refine ⟨?_,hg,hj,hs,hm⟩
    refine le_trans ?_ ((hP.late (le_trans (by unfold cut; norm_num) h0) h1).trans he.ge)
    unfold TrialGrid.price12
    linarith only [eq_6_4_left]
  have hu := late_scales hp h0 h1
  have hc : Controls classical (shortCuts θ) (delta12 θ x) (shortTrial 30 θ (delta12 θ x)) := by
    rcases le_total θ (3.355*31/32) with h' | h'
    · refine lifts_controls hp hv lifts30_30 ?_ ?_
      · show 3.355*((30:ℕ):ℝ)/32 ≤ θ
        norm_num
        linarith only [h0]
      · show θ ≤ 3.355*(((30:ℕ):ℝ)+1)/32
        norm_num at h' ⊢
        linarith only [h']
    · refine lifts_controls hp hv lifts30_31 ?_ ?_
      · show 3.355*((31:ℕ):ℝ)/32 ≤ θ
        exact_mod_cast h'
      · show θ ≤ 3.355*(((31:ℕ):ℝ)+1)/32
        norm_num
        linarith only [h1]
  have hbx : Box true (shortCuts θ) (delta12 θ x) := ⟨by decide,fun i => (hu i).1,hv.cap⟩
  have H := credit_any hq (L:=44) hp (by norm_num) (by norm_num) (late_panel 30 rows h.margin) hbx
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2) g (short_ends θ).1 (short_ends θ).2 hc
  rw [short_signal hx 30,short_contribution,short_contribution] at H
  exact ⟨30,H⟩

/-- **The split with nine windows.** -/
theorem all_nine (hr : actualReads) (hP : ArcPrice) (hS : LateRows 3.1838) (hR : EarlyLoose 3.1838) (hW : WideNear)
    (hE : ∀ g : Fin 6, ∃ rows, WeakWindow (weak g).1 (weak g).2.1 (weak g).2.2 rows)
    (hL : ∃ rows, LateWindow rows) (hw : ∃ rows, NearWindow rows)
    (hn : Common.Shell.Tight.PureSamples) (hz : ∃ rows, Common.Shell.MotionWindow rows) : AllComparisons := by
  obtain ⟨rows,w⟩ := hw
  obtain ⟨rows',w'⟩ := hL
  exact comparisons_split hr (early_out le_rfl hP hR fun _ a b => loose_of_weak hE a b) (late_of_span w' hP hS)
    (fun θ c hθ hc => w.credit hW Reference.Rule.Block.interior_realized hc hθ) hn hz

end Wits.Gaussian.V14.Split
end


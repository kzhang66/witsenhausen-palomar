/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17TabReads_T

@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP51Rows, CP55Projection, CP58WideCosts that depend on `Retained`. -/
/-! ### from CP51Rows -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ a s r : ℝ}
structure FifthRow (V : ℝ → ℝ) (a s r : ℝ) : Prop where
  previous : s ∈ Icc (31.90:ℝ) 32.04
  last : r ∈ Ioc (39.93:ℝ) 40.81
  row : Reads (atCut s a r (Outer.intervalMean classical V a s)
    (Outer.intervalMean classical V s r))

theorem fifth_row_means (d : FifthRow T a s r) :
    27.566 < Outer.intervalMean classical T a s ∧
    Outer.intervalMean classical T a s < 28.079 ∧ s-a < 8.35 ∧
    7.99 < Outer.intervalMean classical T s r - Outer.intervalMean classical T a s ∧
    Outer.intervalMean classical T s r - s < 4.029 := by
  obtain ⟨hg,hg',hd,hd',hL⟩ := d.row.bounds.pin (show s ∈ Icc (31.9:ℝ) 32.04 from ⟨by linarith only [d.previous.1],d.previous.2⟩)
  simp only [atCut] at hg hg' hd hd' hL
  exact ⟨by linarith only [hd,hg',d.previous.1],by linarith only [hd',hg,d.previous.2],hL,hg,hd'⟩

theorem fifth_row_traces (ht : T ∈ classical.canonical) (d : FifthRow T a s r)
    (hn : Next T a s) (hc : stableOn T a s) :
    27.51 ≤ T a ∧ leftSignal T s ≤ 28.43 := by
  obtain ⟨hl,hu,hL,_⟩ := fifth_row_means d
  have ha : 23 ≤ a := by linarith only [hL,d.previous.1]
  have hb := piece_branch ht hn hc
  have hp : 0 < a := by linarith only [ha]
  have hlo : Outer.intervalMean classical (pieceAt T s) a s ≤
      pieceAt T s a + 0.042*(25/a) := by
    apply Outer.mean_upper rfl hp hn.1 (hb.integrable _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_le_iff_le_add'.mp (hb.difference le_rfl hx.2 hx.1.le).2
  have hhi : pieceAt T s a ≤ Outer.intervalMean classical (pieceAt T s) a s := by
    apply Outer.mean_lower hn.1 (hb.integrable _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mp (hb.difference le_rfl hx.2 hx.1.le).1
  have hS := (hb.difference le_rfl le_rfl hn.1.le).2
  rw [piece_right,piece_inner hn.1] at hS
  rw [piece_mean,piece_inner hn.1] at hlo hhi
  have hq := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) ha
  exact ⟨by linarith only [hl,hlo,hq],by linarith only [hu,hhi,hL,hS]⟩

theorem numbers_of_fifth_row (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : LaterPremise T)
    (ha : a ∈ jumps T) (hs : s ∈ jumps T) (hn : Next T a s)
    (hθ : |θ-pinned| ≤ 0.00026) (k : Bool) (d : FifthRow T a s r) :
    SideNumbers T a s r (outgoing k θ) := by
  obtain ⟨_,_,b,_,ℓ,_,_,he,_,_,hen,hb,hi,⟨_,_,_,H,hv⟩,_⟩ := h
  have hl : 6.45 ≤ ℓ := by linarith only [he.start.1,hen.1.1]
  have hbs : b < s := by linarith only [hb.2,d.previous.1]
  have h₀ : s ≤ 41 := by linarith only [d.previous.2]
  have hw := stable_late_branch ht H hi hl hv hc a s hbs h₀ ha hs hn
  obtain ⟨_,_,_,hg,ho⟩ := fifth_row_means d
  obtain ⟨hl',hu'⟩ := fifth_row_traces ht d hn hw
  obtain ⟨h₁,h₂⟩ := outgoing_window hθ k
  refine ⟨d.previous,d.last,?_,by linarith only [ho],by linarith only [hl',h₂],
    by linarith only [hu',h₁]⟩
  rw [Outer.retainedLower,if_neg (by linarith only [d.previous.1]),
    if_neg (by linarith only [d.previous.1])]
  linarith only [hg]

structure Ranked (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |c i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  tips : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    fixedCenter θ i-0.57 ≤ T (c i.castSucc) ∧
    leftSignal T (c i.succ) ≤ fixedCenter θ i+0.57
  outward : ∀ k, FifthRow (sideLaw k T) (fourth k c) (previous k c) (Outer.Debit.position k c)

theorem numerics_of_ranked (h : Orientations classical)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (ht : T ∈ classical.canonical) (ho : oriented T θ) (d : Ranked T θ (grid ht θ)) :
    Numerics T θ (grid ht θ) := by
  refine ⟨d.close,d.seven,d.tips,?_⟩
  intro k
  have hv := (side_valid ht k).1
  obtain ⟨ha,hs,_⟩ := side_positions ht ho k
  exact numbers_of_fifth_row hv (h _ hv).1 (he _ hv) ha hs (grid_out ht θ k).1 d.close k
    (d.outward k)

theorem checks_of_ranked (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hg : ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) →
      Common.required classical θ c ≤ Common.available classical θ c)
    (hr : ∀ V, ∀ ht : V ∈ classical.canonical, ∀ θ, oriented V θ →
      Ranked V θ (grid ht θ)) : ChecksAt Stable :=
  (checks_from_region h hc he hg).mpr
    (fun _ ht _ ho => numerics_of_ranked h he ht ho (hr _ ht _ ho))

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ o a b c d : ℝ}
structure ThreeRows (T : ℝ → ℝ) (o a b c d : ℝ) : Prop where
  one : Reads (atCut a o b (Outer.intervalMean classical T o a)
    (Outer.intervalMean classical T a b))
  two : Reads (atCut b a c (Outer.intervalMean classical T a b)
    (Outer.intervalMean classical T b c))
  three : Reads (atCut c b d (Outer.intervalMean classical T b c)
    (Outer.intervalMean classical T c d))

theorem three_means (w : Windows a b c d) (r : ThreeRows T o a b c d) :
    Outer.intervalMean classical T a b ∈ Icc (6.41:ℝ) 6.815 ∧
    Outer.intervalMean classical T b c ∈ Icc (12.92:ℝ) 13.533 ∧
    Outer.intervalMean classical T c d ∈ Icc (19.985:ℝ) 20.627 := by
  have h₁ := r.one.bounds.s0 (show a ∈ Icc (0:ℝ) 5 from
    ⟨by linarith only [w.first.1],by linarith only [w.first.2]⟩)
  have h₃ := r.three.bounds.s3 (show c ∈ Icc (15:ℝ) 20 from
    ⟨by linarith only [w.third.1],by linarith only [w.third.2]⟩)
  have h₄ := r.three.improved
  have h₅ := h₄.2.2 (show c ∈ Icc (10:ℝ) 24 from
    ⟨by linarith only [w.third.1],by linarith only [w.third.2]⟩)
  have h₆ := h₄.1.2
  simp only [atCut] at h₁ h₃ h₅ h₆
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h₁.1,h₁.2.2.2.1,w.first.1]
  · linarith only [h₁.2.1,h₁.2.2.1,w.first.2]
  · rcases le_total b 10 with h|h
    · have h₂ := r.two.bounds.s1 (show b ∈ Icc (5:ℝ) 10 from ⟨by linarith only [w.second.1],h⟩)
      simp only [atCut] at h₂
      linarith only [h₂.1,h₂.2.2.2.1,w.second.1]
    have h₂ := r.two.bounds.s2 (show b ∈ Icc (10:ℝ) 15 from ⟨h,by linarith only [w.second.2]⟩)
    simp only [atCut] at h₂
    linarith only [h₂.1,h₂.2.2.2.1,h]
  · linarith only [h₆,h₃.2.2.1,w.third.1,w.third.2]
  · linarith only [h₃.1,h₃.2.2.2.1,w.third.1]
  · linarith only [h₅.1,h₃.2.2.1,w.third.2,w.fourth.2]

theorem three_tips (ht : T ∈ classical.canonical) (w : Windows a b c d)
    (r : ThreeRows T o a b c d)
    (h₁ : Next T a b) (h₂ : Next T b c) (h₃ : Next T c d)
    (s₁ : stableOn T a b) (s₂ : stableOn T b c) (s₃ : stableOn T c d) :
    (6.02 ≤ T a ∧ leftSignal T b ≤ 7.12) ∧
    (12.76 ≤ T b ∧ leftSignal T c ≤ 13.87) ∧
    (19.83 ≤ T c ∧ leftSignal T d ≤ 20.95) := by
  obtain ⟨m₁,m₂,m₃⟩ := three_means w r
  obtain ⟨l₁,_,v₁,u₁⟩ := physical_mean ht h₁ s₁
  obtain ⟨l₂,_,v₂,u₂⟩ := physical_mean ht h₂ s₂
  obtain ⟨l₃,_,v₃,u₃⟩ := physical_mean ht h₃ s₃
  have d₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) w.first.1
  have d₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) w.second.1
  have d₃ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) w.third.1
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [u₁ (by linarith only [w.first.1]),m₁.1,d₁]
  · linarith only [v₁,l₁,m₁.2,w.first.1,w.second.2]
  · linarith only [u₂ (by linarith only [w.second.1]),m₂.1,d₂]
  · linarith only [v₂,l₂,m₂.2,w.second.1,w.third.2]
  · linarith only [u₃ (by linarith only [w.third.1]),m₃.1,d₃]
  · linarith only [v₃,l₃,m₃.2,w.third.1,w.fourth.2]

theorem center_tips (ht : T ∈ classical.canonical)
    (ha : a ∈ Icc (3.29:ℝ) 3.30) (ho : -3.46 ≤ o)
    (r : ThreeRows T o a b c d) (hn : Next T o a) (hs : stableOn T o a) :
    -0.54 ≤ T o ∧ leftSignal T a ≤ 0.54 := by
  have h := r.one.bounds.s0 (show a ∈ Icc (0:ℝ) 5 from
    ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
  simp only [atCut] at h
  obtain ⟨hl,hu,hv,_⟩ := physical_mean ht hn hs
  constructor
  · linarith only [h.2.1,h.2.2.2.1,ha.1,ha.2,ho,hu,hv]
  linarith only [h.1,h.2.2.1,ha.2,ho,hl,hv]

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}
structure ActualRows (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  seven : ∀ i : Fin 14, 3 ≤ i.val → i.val ≤ 10 → i ≠ 7 →
    |v i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  right : ThreeRows T (v 6) (v 7) (v 8) (v 9) (v 10)
  left : ThreeRows (sideLaw false T) (-v 7) (-v 6) (-v 5) (-v 4) (-v 3)
  outward : ∀ k, FifthRow (sideLaw k T) (fourth k v) (previous k v) (Outer.Debit.position k v)

theorem inner_windows (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (d : ActualRows T θ (grid ht θ)) :
    Windows (grid ht θ 7) (grid ht θ 8) (grid ht θ 9) (grid ht θ 10) ∧
    Windows (-grid ht θ 6) (-grid ht θ 5) (-grid ht θ 4) (-grid ht θ 3) ∧
    grid ht θ 7 ≤ 3.30 := by
  have h := small_argument (θ:=θ) (d.close.trans (by norm_num))
  have hz : Outer.curve [] (Outer.Local13.argument θ) = 0 := rfl
  have hθ : θ ∈ Icc (3.29:ℝ) 3.30 := by
    have hh := abs_le.mp d.close
    unfold pinned at hh
    constructor <;> linarith only [hh.1,hh.2]
  have hv := (neighbor_phase ht ho).1
  have l3 := Outer.lower13 (C:=Outer.Local13.cuts 3) (D:=[]) (m:=-241800) h (by decide +kernel)
  have u3 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 3) (m:=241600) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l3 u3
  have a3 := d.seven 3 (by decide) (by decide) (by decide)
  rw [show displacement 3=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a3
  change |grid ht θ 3-Outer.curve (Outer.Local13.cuts 3) (Outer.Local13.argument θ)| ≤ 0.16 at a3
  rw [abs_le] at a3
  have l4 := Outer.lower13 (C:=Outer.Local13.cuts 4) (D:=[]) (m:=-168800) h (by decide +kernel)
  have u4 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 4) (m:=168600) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l4 u4
  have a4 := d.seven 4 (by decide) (by decide) (by decide)
  rw [show displacement 4=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a4
  change |grid ht θ 4-Outer.curve (Outer.Local13.cuts 4) (Outer.Local13.argument θ)| ≤ 0.16 at a4
  rw [abs_le] at a4
  have l5 := Outer.lower13 (C:=Outer.Local13.cuts 5) (D:=[]) (m:=-99700) h (by decide +kernel)
  have u5 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 5) (m:=99500) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l5 u5
  have a5 := d.seven 5 (by decide) (by decide) (by decide)
  rw [show displacement 5=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a5
  change |grid ht θ 5-Outer.curve (Outer.Local13.cuts 5) (Outer.Local13.argument θ)| ≤ 0.16 at a5
  rw [abs_le] at a5
  have l6 := Outer.lower13 (C:=Outer.Local13.cuts 6) (D:=[]) (m:=-33000) h (by decide +kernel)
  have u6 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 6) (m:=32900) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l6 u6
  have a6 := d.seven 6 (by decide) (by decide) (by decide)
  rw [show displacement 6=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a6
  change |grid ht θ 6-Outer.curve (Outer.Local13.cuts 6) (Outer.Local13.argument θ)| ≤ 0.16 at a6
  rw [abs_le] at a6
  have l8 := Outer.lower13 (C:=Outer.Local13.cuts 8) (D:=[]) (m:=99500) h (by decide +kernel)
  have u8 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 8) (m:=-99700) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l8 u8
  have a8 := d.seven 8 (by decide) (by decide) (by decide)
  rw [show displacement 8=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a8
  change |grid ht θ 8-Outer.curve (Outer.Local13.cuts 8) (Outer.Local13.argument θ)| ≤ 0.16 at a8
  rw [abs_le] at a8
  have l9 := Outer.lower13 (C:=Outer.Local13.cuts 9) (D:=[]) (m:=168600) h (by decide +kernel)
  have u9 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 9) (m:=-168800) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l9 u9
  have a9 := d.seven 9 (by decide) (by decide) (by decide)
  rw [show displacement 9=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a9
  change |grid ht θ 9-Outer.curve (Outer.Local13.cuts 9) (Outer.Local13.argument θ)| ≤ 0.16 at a9
  rw [abs_le] at a9
  have l10 := Outer.lower13 (C:=Outer.Local13.cuts 10) (D:=[]) (m:=241600) h (by decide +kernel)
  have u10 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 10) (m:=-241800) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l10 u10
  have a10 := d.seven 10 (by decide) (by decide) (by decide)
  rw [show displacement 10=160 by decide +kernel,show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]] at a10
  change |grid ht θ 10-Outer.curve (Outer.Local13.cuts 10) (Outer.Local13.argument θ)| ≤ 0.16 at a10
  rw [abs_le] at a10
  rw [grid_anchor]
  refine ⟨⟨⟨hθ.1,by linarith only [hθ.2]⟩,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,hθ.2⟩
  · constructor <;> linarith only [l8,u8,a8.1,a8.2,hθ.1,hv]
  · constructor <;> linarith only [l9,u9,a9.1,a9.2,hθ.1,hv]
  · constructor <;> linarith only [l10,u10,a10.1,a10.2,hθ.1,hv]
  · constructor <;> linarith only [l6,u6,a6.1,a6.2,hθ.1,hv]
  · constructor <;> linarith only [l5,u5,a5.1,a5.2,hθ.1,hv]
  · constructor <;> linarith only [l4,u4,a4.1,a4.2,hθ.1,hv]
  · constructor <;> linarith only [l3,u3,a3.1,a3.2,hθ.1,hv]

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}
theorem ranked_of_rows (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (d : ActualRows T θ (grid ht θ)) : Ranked T θ (grid ht θ) := by
  obtain ⟨wr,wl,hs⟩ := inner_windows ht ho d
  have hv := stable_at_grid h hc he ht ho
  have n := consecutive ht θ
  obtain ⟨t₇,t₈,t₉⟩ := three_tips ht wr d.right
    (n 7 (by decide) (by decide)) (n 8 (by decide) (by decide)) (n 9 (by decide) (by decide))
    (hv 7 (by decide) (by decide)) (hv 8 (by decide) (by decide)) (hv 9 (by decide) (by decide))
  have t₆ := center_tips ht ⟨wr.first.1,hs⟩ (by linarith only [wl.first.2]) d.right
    (n 6 (by decide) (by decide)) (hv 6 (by decide) (by decide))
  obtain ⟨hu,hu'⟩ := side_valid ht false
  have jump (j : Fin 14) (h₁ : 0 < j.val) (h₂ : j.val < 13) :
      -grid ht θ j ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hu hu',neg_neg]
    exact grid_jump ht ho j h₁ h₂
  have n₅ := next_reflected ht (n 5 (by decide) (by decide))
  have n₄ := next_reflected ht (n 4 (by decide) (by decide))
  have n₃ := next_reflected ht (n 3 (by decide) (by decide))
  have st := fun {p q : ℝ} (hq : q ∈ Icc (0:ℝ) 41)
      (h₁ : p ∈ jumps (sideLaw false T)) (h₂ : q ∈ jumps (sideLaw false T))
      (h₃ : Next (sideLaw false T) p q) =>
    Stability.positive hu (h _ hu).1 (hc _ hu) (he _ hu) hq h₁ h₂ h₃
  have j₃ := jump 3 (by decide) (by decide)
  have j₄ := jump 4 (by decide) (by decide)
  have j₅ := jump 5 (by decide) (by decide)
  have j₆ := jump 6 (by decide) (by decide)
  obtain ⟨t₅,t₄,t₃⟩ := three_tips hu wl d.left n₅ n₄ n₃
    (st ⟨by linarith only [wl.second.1],by linarith only [wl.second.2]⟩ j₆ j₅ n₅)
    (st ⟨by linarith only [wl.third.1],by linarith only [wl.third.2]⟩ j₅ j₄ n₄)
    (st ⟨by linarith only [wl.fourth.1],by linarith only [wl.fourth.2]⟩ j₄ j₃ n₃)
  simp only [reflected_left ht hu hu',reflected_value ht hu hu',neg_neg] at t₃ t₄ t₅
  obtain ⟨a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩ := inner_centers d.close
  refine ⟨d.close,d.seven,?_,d.outward⟩
  intro i hi hi'
  have hh : i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change fixedCenter θ 3 - 0.57 ≤ T (grid ht θ 3) ∧
      leftSignal T (grid ht θ 4) ≤ fixedCenter θ 3 + 0.57
    constructor <;> linarith only [a₃.1,a₃.2,t₃.1,t₃.2]
  · change fixedCenter θ 4 - 0.57 ≤ T (grid ht θ 4) ∧
      leftSignal T (grid ht θ 5) ≤ fixedCenter θ 4 + 0.57
    constructor <;> linarith only [a₄.1,a₄.2,t₄.1,t₄.2]
  · change fixedCenter θ 5 - 0.57 ≤ T (grid ht θ 5) ∧
      leftSignal T (grid ht θ 6) ≤ fixedCenter θ 5 + 0.57
    constructor <;> linarith only [a₅.1,a₅.2,t₅.1,t₅.2]
  · change fixedCenter θ 6 - 0.57 ≤ T (grid ht θ 6) ∧
      leftSignal T (grid ht θ 7) ≤ fixedCenter θ 6 + 0.57
    constructor <;> linarith only [a₆.1,a₆.2,t₆.1,t₆.2]
  · change fixedCenter θ 7 - 0.57 ≤ T (grid ht θ 7) ∧
      leftSignal T (grid ht θ 8) ≤ fixedCenter θ 7 + 0.57
    constructor <;> linarith only [a₇.1,a₇.2,t₇.1,t₇.2]
  · change fixedCenter θ 8 - 0.57 ≤ T (grid ht θ 8) ∧
      leftSignal T (grid ht θ 9) ≤ fixedCenter θ 8 + 0.57
    constructor <;> linarith only [a₈.1,a₈.2,t₈.1,t₈.2]
  · change fixedCenter θ 9 - 0.57 ≤ T (grid ht θ 9) ∧
      leftSignal T (grid ht θ 10) ≤ fixedCenter θ 9 + 0.57
    constructor <;> linarith only [a₉.1,a₉.2,t₉.1,t₉.2]

theorem checks_of_rows (h : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hg : ∀ θ c, |θ-phase| ≤ 0.00026 → Moved c (refcut θ) →
      Common.required classical θ c ≤ Common.available classical θ c)
    (hr : ∀ V, ∀ ht : V ∈ classical.canonical, ∀ θ, oriented V θ →
      ActualRows V θ (grid ht θ)) : ChecksAt Stable :=
  checks_of_ranked h hc he hg
    (fun _ ht _ ho => ranked_of_rows h hc he ht ho (hr _ ht _ ho))

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option Elab.async false
theorem numerics_of_actual_rows (hturn : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hd : ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → ActualRows T θ (grid ht θ)) :
    ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Numerics T θ (grid ht θ) :=
  fun _ ht _ ho => numerics_of_ranked hturn he ht ho
    (ranked_of_rows hturn hcore he ht ho (hd _ ht _ ho))

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
/-! ### from CP55Projection -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 28000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}
theorem middle_displacements (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hc : |θ-pinned| ≤ 0.00026)
    (hr : ThreeRows T (grid ht θ 6) (grid ht θ 7) (grid ht θ 8) (grid ht θ 9) (grid ht θ 10)) :
    |grid ht θ 6-refcut θ 6| ≤ 0.16 ∧ |grid ht θ 8-refcut θ 8| ≤ 0.16 := by
  have hp : grid ht θ 7 ∈ Icc (3.294:ℝ) 3.295 := by
    rw [grid_anchor]
    have hθ := abs_le.mp hc
    unfold pinned at hθ
    constructor <;> linarith only [hθ.1,hθ.2]
  obtain ⟨hb,hl,hu⟩ := hr.one.span hp
  simp only [atCut] at hb hl hu
  have hv := (neighbor_phase ht ho).1
  rw [grid_anchor] at hb hl hu hp
  have h := small_argument (θ:=θ) (hc.trans (by norm_num))
  have hz : Outer.curve [] (Outer.Local13.argument θ) = 0 := rfl
  have l6 := Outer.lower13 (C:=Outer.Local13.cuts 6) (D:=[]) (m:=-33000) h (by decide +kernel)
  have u6 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 6) (m:=32900) h (by decide +kernel)
  have l8 := Outer.lower13 (C:=Outer.Local13.cuts 8) (D:=[]) (m:=99500) h (by decide +kernel)
  have u8 := Outer.lower13 (C:=[]) (D:=Outer.Local13.cuts 8) (m:=-99700) h (by decide +kernel)
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at l6 u6 l8 u8
  change |grid ht θ 6-Outer.curve (Outer.Local13.cuts 6) (Outer.Local13.argument θ)| ≤ _ ∧
    |grid ht θ 8-Outer.curve (Outer.Local13.cuts 8) (Outer.Local13.argument θ)| ≤ _
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hp.1,hb,hv,l6,u6]
  rw [abs_le]
  constructor <;> linarith only [hp.1,hp.2,hl,hu,l8,u8]

structure FiveDisplacements (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  close : |θ-pinned| ≤ 0.00026
  five : ∀ i : Fin 14, (3 ≤ i.val ∧ i.val ≤ 5) ∨ (9 ≤ i.val ∧ i.val ≤ 10) →
    |v i-refcut θ i| ≤ Outer.Rows.coord (displacement i)
  right : ThreeRows T (v 6) (v 7) (v 8) (v 9) (v 10)
  left : ThreeRows (sideLaw false T) (-v 7) (-v 6) (-v 5) (-v 4) (-v 3)
  outward : ∀ k, FifthRow (sideLaw k T) (fourth k v) (previous k v) (Outer.Debit.position k v)

theorem actual_from_five (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h : FiveDisplacements T θ (grid ht θ)) : ActualRows T θ (grid ht θ) := by
  refine ⟨h.close,?_,h.right,h.left,h.outward⟩
  intro i hi hj hk
  have hh := middle_displacements ht ho h.close h.right
  by_cases h₆ : i = 6
  · subst i
    rw [show displacement 6=160 by decide +kernel,
      show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]]
    exact hh.1
  by_cases h₈ : i = 8
  · subst i
    rw [show displacement 8=160 by decide +kernel,
      show Outer.Rows.coord 160 = 0.16 by norm_num [Outer.Rows.coord]]
    exact hh.2
  have hk' : i.val ≠ 7 := fun e => hk (Fin.ext e)
  have h₆' : i.val ≠ 6 := fun e => h₆ (Fin.ext e)
  have h₈' : i.val ≠ 8 := fun e => h₈ (Fin.ext e)
  exact h.five i (by omega)

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
open MeasureTheory ProbabilityTheory Set Filter Topology
/-! ### from CP58WideCosts -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 28000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v c : Fin 14 → ℝ}
structure WideRows (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop extends WideSetup θ v where
  right : ThreeRows T (v 6) (v 7) (v 8) (v 9) (v 10)
  left : ThreeRows (sideLaw false T) (-v 7) (-v 6) (-v 5) (-v 4) (-v 3)
  outerRows : ∀ k,
    let b := Outer.Debit.position k v
    b ∈ Ioc (39.93:ℝ) 40.81 ∧
    Reads (atCut (previous k v) (fourth k v) b
      (Outer.intervalMean classical (sideLaw k T) (fourth k v) (previous k v))
      (Outer.intervalMean classical (sideLaw k T) (previous k v) b))

theorem five_of_wide (d : WideRows T θ v) : FiveDisplacements T θ v := by
  obtain ⟨c,I,j,S,hd,hc,hi,hj,hs,hh⟩ := d.trial
  obtain ⟨hθ,he⟩ := Fill.WideLift.stage_budget (p:=classical) (θ:=θ) (c:=c)
    rfl d.preliminary hc hi hj hs hh
  refine ⟨hθ,?_,d.right,d.left,?_⟩
  · have h (i : Fin 11) (hl : 2 ≤ i.val) (hr : i.val ≤ 8) :=
      Fill.WideLift.inner_price rfl hθ he hd i hl hr
    intro i hi
    have hk : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 10 := by omega
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact (h 2 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
    · exact (h 3 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
    · exact (h 4 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
    · exact (h 7 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
    exact (h 8 (by decide) (by decide)).le.trans (by change (0.00145:ℝ) ≤ Outer.Rows.coord 160; norm_num [Outer.Rows.coord])
  intro k
  obtain ⟨hb,hr⟩ := d.outerRows k
  exact ⟨Fill.WideLift.previous_price rfl hθ he hd k,hb,hr⟩

theorem actual_of_wide (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (d : WideRows T θ (grid ht θ)) : ActualRows T θ (grid ht θ) :=
  actual_from_five ht ho (five_of_wide d)

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 14000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v c : Fin 14 → ℝ}
theorem physical_wide_rows (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (d : WideSetup θ (grid ht θ))
    (hs : ∀ k, Outer.Debit.position k (grid ht θ) ∈ Ioc (39.93:ℝ) 40.81) :
    WideRows T θ (grid ht θ) := by
  obtain ⟨c,I,j,S,hd,hc,hi,hj,hu,hh⟩ := d.trial
  obtain ⟨hθ,he⟩ := Fill.WideLift.stage_budget (p:=classical) (θ:=θ) (c:=c)
    rfl d.preliminary hc hi hj hu hh
  have hp := Fill.WideLift.previous_price rfl hθ he hd
  have hp₁ : -grid ht θ 2 ∈ Icc (31.90:ℝ) 32.04 := hp false
  have hp₂ : grid ht θ 11 ∈ Icc (31.90:ℝ) 32.04 := hp true
  have h₆ := (neighbor_phase ht ho).1
  have h₇ : 0 ≤ grid ht θ 7 := by rw [grid_anchor];exact ho.2.1
  have h₆' : 0 ≤ -grid ht θ 6 := by linarith only [h₆,ho.2.1]
  have n := consecutive ht θ
  have jump := grid_jump ht ho
  have n₁ := n 1 (by decide) (by decide)
  have n₂ := n 2 (by decide) (by decide)
  have n₃ := n 3 (by decide) (by decide)
  have n₄ := n 4 (by decide) (by decide)
  have n₅ := n 5 (by decide) (by decide)
  have n₆ := n 6 (by decide) (by decide)
  have n₇ := n 7 (by decide) (by decide)
  have n₈ := n 8 (by decide) (by decide)
  have n₉ := n 9 (by decide) (by decide)
  have n₁₀ := n 10 (by decide) (by decide)
  have n₁₁ := n 11 (by decide) (by decide)
  have le₂ : 0 ≤ -grid ht θ 2 := by linarith only [hp₁.1]
  have le₅ : 0 ≤ -grid ht θ 5 := h₆'.trans (neg_le_neg n₅.1.le)
  have le₄ : 0 ≤ -grid ht θ 4 := le₅.trans (neg_le_neg n₄.1.le)
  have le₈ : 0 ≤ grid ht θ 8 := h₇.trans n₇.1.le
  have le₉ : 0 ≤ grid ht θ 9 := le₈.trans n₈.1.le
  have hi₂ : -grid ht θ 2 ≤ 34.5 := by linarith only [hp₁.2]
  have hi₄ : -grid ht θ 4 ≤ 34.5 :=
    (neg_le_neg (n₂.1.trans n₃.1).le).trans hi₂
  have hi₅ : -grid ht θ 5 ≤ 34.5 := (neg_le_neg n₄.1.le).trans hi₄
  have hi₆ : -grid ht θ 6 ≤ 34.5 := (neg_le_neg n₅.1.le).trans hi₅
  have hi₁₁ : grid ht θ 11 ≤ 34.5 := by linarith only [hp₂.2]
  have hi₉ : grid ht θ 9 ≤ 34.5 := (n₉.1.trans n₁₀.1).le.trans hi₁₁
  have hi₈ : grid ht θ 8 ≤ 34.5 := n₈.1.le.trans hi₉
  have hi₇ : grid ht θ 7 ≤ 34.5 := n₇.1.le.trans hi₈
  obtain ⟨hv,hv'⟩ := side_valid ht false
  have rev (i : Fin 14) (hl : 0 < i.val) (hh : i.val < 13) :
      -grid ht θ i ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hv hv',neg_neg]
    exact jump i hl hh
  refine ⟨d,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · exact hr _ ht _ _ _ ⟨h₇,hi₇⟩
      (jump 6 (by decide) (by decide)) (jump 7 (by decide) (by decide)) (jump 8 (by decide) (by decide))
      n₆ n₇
  · exact hr _ ht _ _ _ ⟨le₈,hi₈⟩
      (jump 7 (by decide) (by decide)) (jump 8 (by decide) (by decide)) (jump 9 (by decide) (by decide))
      n₇ n₈
  · exact hr _ ht _ _ _ ⟨le₉,hi₉⟩
      (jump 8 (by decide) (by decide)) (jump 9 (by decide) (by decide)) (jump 10 (by decide) (by decide))
      n₈ n₉
  · exact hr _ hv _ _ _ ⟨h₆',hi₆⟩
      (rev 7 (by decide) (by decide)) (rev 6 (by decide) (by decide)) (rev 5 (by decide) (by decide))
      (next_reflected ht n₆) (next_reflected ht n₅)
  · exact hr _ hv _ _ _ ⟨le₅,hi₅⟩
      (rev 6 (by decide) (by decide)) (rev 5 (by decide) (by decide)) (rev 4 (by decide) (by decide))
      (next_reflected ht n₅) (next_reflected ht n₄)
  · exact hr _ hv _ _ _ ⟨le₄,hi₄⟩
      (rev 5 (by decide) (by decide)) (rev 4 (by decide) (by decide)) (rev 3 (by decide) (by decide))
      (next_reflected ht n₄) (next_reflected ht n₃)
  intro k
  refine ⟨hs k,?_⟩
  cases k
  · exact hr _ hv _ _ _ ⟨le₂,hi₂⟩
      (rev 3 (by decide) (by decide)) (rev 2 (by decide) (by decide)) (rev 1 (by decide) (by decide))
      (next_reflected ht n₂) (next_reflected ht n₁)
  exact hr _ ht _ _ _ ⟨(show 0 ≤ grid ht θ 11 by linarith only [hp₂.1]),hi₁₁⟩
      (jump 10 (by decide) (by decide)) (jump 11 (by decide) (by decide)) (jump 12 (by decide) (by decide))
      n₁₀ n₁₁

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17TabShifts

@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP60Travel, CP60Shore that depend on `Retained`. -/
/-! ### from CP60Travel -/
open MeasureTheory ProbabilityTheory Set Filter Topology
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
variable {A : ℝ}
theorem uniform_grid (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) (g : Continuation) (i : Fin 12)
    (hi : 2 ≤ i.val) (hj : i.val ≤ 9) :
    Uniform T (grid ht θ i.castSucc.succ) (grid ht θ i.succ.succ)
      (Outer.Arc.value i (Outer.Arc.argument θ)) := by
  let c := grid ht θ
  let a := c i.castSucc.succ
  let b := c i.succ.succ
  obtain ⟨hf,hs⟩ := moment_range ht ho hr
  have hn : Next T a b := consecutive ht θ i.succ (by simp) (by simp; omega)
  have hu : a ∈ jumps T := grid_jump ht ho i.castSucc.succ (by simp) (by simp; omega)
  have hv : b ∈ jumps T := grid_jump ht ho i.succ.succ (by simp) (by simp; omega)
  have hx := hf i hi hj
  have hm : Monotone (fun k : Fin 12 => c k.succ.castSucc) :=
    Fin.monotone_iff_le_succ.mpr fun k =>
      (consecutive ht θ k.succ.castSucc (by simp) (by simp)).1.le
  by_cases hh : i.val < 6
  · have h₁ : c 3 ≤ a := hm (show (2:Fin 12) ≤ i from hi)
    have h₂ : a ≤ c 6 := hm (show i ≤ (5:Fin 12) from Nat.le_of_lt_succ hh)
    have h₃ : c 6 ≤ -θ := (neighbor_phase ht ho).1
    have h₄ : -c 3 ≤ 28.40 := hs.incoming.2
    have ha : -a ∈ Icc (0:ℝ) 41 :=
      ⟨by linarith only [h₂,h₃,ho.2.1],by linarith only [h₁,h₄]⟩
    simp only [RangeAt,decide_eq_true hh,if_true] at hx
    exact reversed ht g ha hu hv hn hx
  let j : Fin 12 := ⟨i.val+1,by omega⟩
  have h₁ : c 7 ≤ b := hm (show (6:Fin 12) ≤ j from by change 6 ≤ i.val+1;omega)
  have h₂ : b ≤ c 11 := hm (show j ≤ (10:Fin 12) from by change i.val+1 ≤ 10;omega)
  have h₃ : c 7 = θ := grid_anchor ht θ
  have h₄ : c 11 ≤ 32.47 := hs.outgoing.2
  have hb : b ∈ Icc (0:ℝ) 41 :=
    ⟨by linarith only [h₁,h₃,ho.2.1],by linarith only [h₂,h₄]⟩
  simp only [RangeAt,decide_eq_false hh,Bool.false_eq_true,if_false] at hx
  exact control ht g hb hu hv hn hx

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Transfer Central Local Local.Low Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Adjacent Adjacent.OneSided
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q x y z r l : ℝ}
variable {s t A : ℝ}
theorem outray (ht : T ∈ classical.canonical) (g : Continuation) (hr : PhysicalRows)
    (hs : s ∈ Icc (23.5:ℝ) 32.47) (hp : p ∈ jumps T) (hj : s ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T p s) (hn' : MatrixProof.Next T s q) : Outray T p s q := by
  have hc : s ∈ Icc (23.5:ℝ) 34.5 := ⟨hs.1,by linarith only [hs.2]⟩
  have hm := (hr T ht p s q ⟨by linarith only [hs.1],hc.2⟩ hp hj hq hn hn').bounds
  have hd := hm.long hc
  have hw := hm.short hs
  have hu := outgoing ht g ⟨hs.1,by linarith only [hs.2]⟩ hp hj hq hn hn'
  have hb := completed ht g ⟨by linarith only [hs.1],by linarith only [hs.2]⟩ hp hj hn
  refine ⟨hs,hn,hn',hw.1.le,hw.2.2,hb,hu.1,?_,?_⟩
  · rw [piece_mean,piece_mean,Outer.retainedLower]
    split_ifs with ha hb'
    · exact (hm.s4 ⟨by change 20 ≤ s;linarith only [hs.1],ha.le⟩).1.le
    · rw [show (7.50:ℝ)=7.5 by norm_num]
      exact (hm.s5 ⟨le_of_not_gt ha,hb'.le⟩).1.le
    exact (hm.s6 ⟨le_of_not_gt hb',hc.2⟩).1.le
  rw [piece_mean]
  exact ⟨hd.1.le,hd.2.1.le⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
/-! ### from CP60Shore -/
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Transfer Central Local Local.Low Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Adjacent Adjacent.OneSided
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q x y z r l : ℝ}
variable {s t v m n θ : ℝ}
theorem fifth_broad (h : Usable p q m n) (hp : p ∈ Icc (29.25:ℝ) 34.5)
    (hm : 27.45 ≤ m) :
    p-m ∈ Icc (3.905:ℝ) 4.425 ∧ (33 ≤ p → 4.025 ≤ p-m) := by
  obtain ⟨a,h₀⟩ := h ⟨by linarith only [hp.1],hp.2⟩
  have hc : 30 ≤ p := by
    by_contra! hh
    obtain ⟨h₁,_,h₂,_⟩ := h₀.bounds.s5
      (show p ∈ Icc (25:ℝ) 30 from ⟨by linarith only [hp.1],hh.le⟩)
    simp only [atCut] at h₁ h₂
    linarith only [h₁,h₂,hm,hh]
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h₀.bounds.s6 (show p ∈ Icc (30:ℝ) 34.5 from ⟨hc,hp.2⟩)
  simp only [atCut] at h₁ h₂ h₃ h₄
  refine ⟨⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩,?_⟩
  intro hl
  have he := h₀.extra tail33 (by simp [extra]) (by
    norm_num [Query.support,tail33,atCut]
    constructor <;> linarith only [hl,hp.2])
  norm_num [Fit,Outer.Ranking.read,tail33,atCut] at he
  linarith only [he.1,he.2.2.1]

theorem fifth_narrow (h : Usable p q m n) (hp : p ∈ Icc (31.1:ℝ) 32.8) :
    p-m ∈ Icc (3.969:ℝ) 4.3275 := by
  obtain ⟨a,h₀⟩ := h ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have he := h₀.extra tail32 (by simp [extra]) (by
    norm_num [Query.support,tail32,atCut]
    constructor <;> linarith only [hp.1,hp.2])
  norm_num [Fit,Outer.Ranking.read,tail32,atCut] at he
  exact ⟨by linarith only [he.1,he.2.2.1],by linarith only [he.2.1,he.2.2.2.1]⟩

theorem third_narrow (h : Usable p q m n) (hp : p ∈ Icc (16.49:ℝ) 17.13) :
    n-p ∈ Icc (3.38:ℝ) 3.504 := by
  obtain ⟨a,h₀⟩ := h ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have he := h₀.extra third17 (by simp [extra]) (by
    norm_num [Query.support,third17,atCut]
    constructor <;> linarith only [hp.1,hp.2])
  norm_num [Fit,Outer.Ranking.read,third17,atCut] at he
  exact ⟨by linarith only [he.2.2.2.2.1],by linarith only [he.2.2.2.2.2.1]⟩

theorem fourth_narrow (h : Usable p q m n) (hp : p ∈ Icc (23.65:ℝ) 24.65) :
    n-m ∈ Icc (7.43:ℝ) 7.605 := by
  obtain ⟨a,h₀⟩ := h ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have he := h₀.extra fourth24 (by simp [extra]) (by
    norm_num [Query.support,fourth24,atCut]
    constructor <;> linarith only [hp.1,hp.2])
  norm_num [Fit,Outer.Ranking.read,fourth24,atCut] at he
  exact ⟨by linarith only [he.1],by linarith only [he.2.1]⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
theorem fifth_pre {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1842 - 0.9846*θ ≤ m0 ∧ m0 ≤ 3.3286 - 0.9931*θ)
    (hx : p1 ∈ Icc (3.1:ℝ) 6.74)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) (h5 : ∃ p6 m5, Usable p5 p6 m4 m5) :
    min (-Moving.Trial.short θ 1-0.67) 34.5 < p5 := by
  obtain ⟨w1,d1,g1⟩ := h1.read l1 (by simp [bands]) (by decide) (by
    norm_num [l1]
    constructor <;> linarith only [hx.1,hx.2])
  norm_num [l1] at w1 d1 g1
  obtain ⟨w2,d2,g2⟩ := h2.read l2 (by simp [bands]) (by decide) (by
    norm_num [l2]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2])
  norm_num [l2] at w2 d2 g2
  obtain ⟨w3,d3,g3⟩ := h3.read l3 (by simp [bands]) (by decide) (by
    norm_num [l3]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2])
  norm_num [l3] at w3 d3 g3
  obtain ⟨w4,d4,g4⟩ := h4.read l4 (by simp [bands]) (by decide) (by
    norm_num [l4]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2,w3.1,w3.2])
  norm_num [l4] at w4 d4 g4
  have hl : 31.46-1.197*θ ≤ m4 := by
    linarith only [ht.1,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1,g4.1]
  have hm : 27.45 ≤ m4 := by linarith only [ht.2,hl]
  have h₄ := (left_means ht h0 hx (by linarith only [hx.2,d1.2,h0.2,ht.1,ht.2]) h1 h2 h3 h4).2.2.2.2
  obtain ⟨a,h5⟩ := h5
  obtain ⟨_,h5⟩ := h5
  rcases lt_or_ge 34.5 p5 with hh|hh
  · exact lt_of_le_of_lt (min_le_right _ _) hh
  obtain ⟨a',ha'⟩ := h4 ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩
  have hw : 5.6 < p5-p4 := (ha'.bounds.short (show p4 ∈ Icc (23.5:ℝ) 32.47 from
    ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩)).2.1
  have h₅ := fifth_broad h5 ⟨by linarith only [hw,h₄.1],hh⟩ hm
  have hc := abs_le.mp (affine_cut 1 (-360818) 1251 140 ht (by decide +kernel))
  push_cast at hc
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  rcases le_or_gt 33 p5 with h|h
  · linarith only [hl,h₅.2 h,ht.1,hc.1]
  linarith only [hl,h₅.1.1,h,hc.1]

theorem fifth_post {p3 p4 p5 p6 m2 m3 m4 m5 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (hθ : |θ-phase| ≤ 0.12)
    (h3 : Usable p3 p4 m2 m3) (h4 : Usable p4 p5 m3 m4) (h5 : Usable p5 p6 m4 m5)
    (h₄ : p4 ∈ Icc (23.65:ℝ) 28.40) (hw : p5-m4 ≤ 6.21)
    (ha : |-p3-Moving.Trial.short θ 3| ≤ 0.017) :
    |p5- -Moving.Trial.short θ 1| ≤ 0.43 := by
  have h₃ := abs_le.mp (affine_cut 3 (-204564) 1090 92 ht (by decide +kernel))
  have h₁ := abs_le.mp (affine_cut 1 (-360818) 1251 140 ht (by decide +kernel))
  push_cast at h₁ h₃
  have hlo : 3.1746 ≤ θ := by unfold phase at hθ;linarith only [(abs_le.mp hθ).1]
  rw [abs_le] at ha
  have hp : p3 ∈ Icc (16.78:ℝ) 17.04 := by
    constructor <;> linarith only [hlo,ht.2,ha.1,ha.2,h₃.1,h₃.2]
  have hm := third_narrow h3 ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  obtain ⟨_,hd,_⟩ := h4.read l4 (by simp [bands]) (by decide) (by
    norm_num [l4]
    constructor <;> linarith only [h₄.1,h₄.2])
  norm_num [l4] at hd
  have hv : p4 ∈ Icc (23.65:ℝ) 24.65 := ⟨h₄.1,by linarith only [hd.2,hm.2,hp.2]⟩
  have hg := fourth_narrow h4 hv
  obtain ⟨_,hv'⟩ := h4 ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩
  have hf : 5.6 < p5-p4 := (hv'.bounds.short (show p4 ∈ Icc (23.5:ℝ) 32.47 from
    ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩)).2.1
  have hb : p5 ∈ Icc (29.25:ℝ) 34.5 := ⟨by linarith only [hf,h₄.1],
    by linarith only [hw,hg.2,hm.2,hp.2]⟩
  have he := (fifth_broad h5 hb (by linarith only [hg.1,hm.1,hp.1])).1
  have hh := fifth_narrow h5 ⟨by linarith only [he.1,hg.1,hm.1,hp.1],
    by linarith only [he.2,hg.2,hm.2,hp.2]⟩
  rw [abs_le]
  constructor <;> linarith only [hlo,ht.2,ha.1,ha.2,h₃.1,h₃.2,h₁.1,h₁.2,
    hh.1,hh.2,hg.1,hg.2,hm.1,hm.2]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
theorem fifth_actual (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) (g : Continuation) :
    min (-Moving.Trial.short θ 1-0.67) 34.5 < -grid ht θ 2 ∧
    (|θ-phase| ≤ 0.12 → |grid ht θ 4-Moving.Trial.short θ 3| ≤ 0.017 →
      |-grid ht θ 2- -Moving.Trial.short θ 1| ≤ 0.43) := by
  let c := grid ht θ
  let M := Outer.intervalMean classical T
  have en : c 7 = θ := grid_anchor ht θ
  have he : θ ∈ Icc (0:ℝ) 3.348 := ⟨ho.2.1,Read.nearest_phase ht ho hr⟩
  have hj (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : c i ∈ jumps T :=
    grid_jump ht ho i h₁ h₂
  have hn (i : Fin 13) (h₁ : 1 ≤ i.val) (h₂ : i.val ≤ 11) : Next T (c i.castSucc) (c i.succ) :=
    consecutive ht θ i h₁ h₂
  have hp : 0 ≤ -c 6 := by
    have hx : c 6 ≤ -θ := (neighbor_phase ht ho).1
    linarith only [he.1,hx]
  have h₀ : Reads (atCut θ (-(-c 6)) (c 8) (-(-M (c 6) θ)) (M θ (c 8))) := by
    rw [neg_neg,neg_neg,←en]
    have hi : c 7 ∈ Icc (0:ℝ) 34.5 := by rw [en];exact ⟨he.1,he.2.trans (by norm_num)⟩
    exact hr T ht (c 6) (c 7) (c 8) hi (hj 6 (by decide) (by decide))
      (hj 7 (by decide) (by decide)) (hj 8 (by decide) (by decide))
      (hn 6 (by decide) (by decide)) (hn 7 (by decide) (by decide))
  have hl1 : Usable (-c 6) (-c 5) (-M (c 6) (θ)) (-M (c 5) (c 6)) := by
    rw [←en]
    exact backward ht hr (hj 5 (by decide) (by decide))
      (hj 6 (by decide) (by decide)) (hj 7 (by decide) (by decide))
      (hn 5 (by decide) (by decide)) (hn 6 (by decide) (by decide))
  have hl2 : Usable (-c 5) (-c 4) (-M (c 5) (c 6)) (-M (c 4) (c 5)) := by
    exact backward ht hr (hj 4 (by decide) (by decide))
      (hj 5 (by decide) (by decide)) (hj 6 (by decide) (by decide))
      (hn 4 (by decide) (by decide)) (hn 5 (by decide) (by decide))
  have hl3 : Usable (-c 4) (-c 3) (-M (c 4) (c 5)) (-M (c 3) (c 4)) := by
    exact backward ht hr (hj 3 (by decide) (by decide))
      (hj 4 (by decide) (by decide)) (hj 5 (by decide) (by decide))
      (hn 3 (by decide) (by decide)) (hn 4 (by decide) (by decide))
  have hl4 : Usable (-c 3) (-c 2) (-M (c 3) (c 4)) (-M (c 2) (c 3)) := by
    exact backward ht hr (hj 2 (by decide) (by decide))
      (hj 3 (by decide) (by decide)) (hj 4 (by decide) (by decide))
      (hn 2 (by decide) (by decide)) (hn 3 (by decide) (by decide))
  have hl5 : Usable (-c 2) (-c 1) (-M (c 2) (c 3)) (-M (c 1) (c 2)) :=
    backward ht hr (hj 1 (by decide) (by decide)) (hj 2 (by decide) (by decide))
      (hj 3 (by decide) (by decide)) (hn 1 (by decide) (by decide)) (hn 2 (by decide) (by decide))
  obtain ⟨hl,_,hb,_⟩ := initial_rows h₀ he hp hl1
  refine ⟨fifth_pre he hb hl hl1 hl2 hl3 hl4 ⟨_,_,hl5⟩,?_⟩
  intro hθ h₃
  have h₄ : -c 3 ∈ Icc (23.65:ℝ) 28.40 := (moment_range ht ho hr).2.incoming
  obtain ⟨hv,he'⟩ := side_valid ht false
  have hg (i : Fin 14) (hi : 0 < i.val) (hj' : i.val < 13) : -c i ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hv he',neg_neg]
    exact hj i hi hj'
  have hu := (outgoing hv g ⟨by linarith only [h₄.1],by linarith only [h₄.2]⟩
    (hg 4 (by decide) (by decide)) (hg 3 (by decide) (by decide)) (hg 2 (by decide) (by decide))
    (next_reflected ht (hn 3 (by decide) (by decide)))
    (next_reflected ht (hn 2 (by decide) (by decide)))).2.2.2
  rw [mean_flip ht] at hu
  refine fifth_post he hθ hl3 hl4 hl5 h₄ hu ?_
  rw [neg_neg]
  exact h₃

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {c : Fin 14 → ℝ}
theorem shores (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows) :
    ∃ u l, EastReady T (grid ht θ) θ u ∧ WestReady T (grid ht θ) θ l := by
  let c := grid ht θ
  have he := Read.nearest_phase ht ho hr
  have hj (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : c i ∈ jumps T :=
    grid_jump ht ho i h₁ h₂
  have hn (i : Fin 13) (h₁ : 1 ≤ i.val) (h₂ : i.val ≤ 11) : Next T (c i.castSucc) (c i.succ) :=
    consecutive ht θ i h₁ h₂
  obtain ⟨hband,hside⟩ := moment_range ht ho hr
  have hw := hside.incoming
  have hy := hside.outgoing
  change -c 3 ∈ Icc (23.65:ℝ) 28.40 at hw
  change c 11 ∈ Icc (27.55:ℝ) 32.47 at hy
  obtain ⟨hv,hf⟩ := side_valid ht false
  have hj' (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : -c i ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hv hf,neg_neg]
    exact hj i h₁ h₂
  have hL := outray hv g hr ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
    (hj' 4 (by decide) (by decide)) (hj' 3 (by decide) (by decide)) (hj' 2 (by decide) (by decide))
    (next_reflected ht (hn 3 (by decide) (by decide)))
    (next_reflected ht (hn 2 (by decide) (by decide)))
  have hR : Outray (sideLaw true T) (c 10) (c 11) (c 12) :=
    outray ht g hr ⟨by linarith only [hy.1],hy.2⟩
      (hj 10 (by decide) (by decide)) (hj 11 (by decide) (by decide))
      (hj 12 (by decide) (by decide)) (hn 10 (by decide) (by decide)) (hn 11 (by decide) (by decide))
  have hM : TraceBand (-c 4) (-c 3)
      (Outer.intervalMean classical (sideLaw false T) (-c 4) (-c 3)) (-coast θ 2) := by
    rw [mean_flip ht]
    exact hband 2 (by decide) (by decide)
  have hLL := uniform_by_branch hL.left hL.prior hM
  have hRR : Uniform (sideLaw true T) (c 10) (c 11) (coast θ 9) :=
    uniform_by_branch hR.left hR.prior (hband 9 (by decide) (by decide))
  have h₀ := short ht ho hr
  have hl : |-c 3- -Moving.Trial.short θ 2| ≤ 0.43 := by
    rw [neg_sub_neg,abs_sub_comm]
    exact (h₀ 0).trans (by change ((415:ℕ):ℝ)/1000 ≤ 0.43;norm_num)
  have hu : |c 11-Moving.Trial.short θ 10| ≤ 0.43 :=
    (h₀ 7).trans (by change ((415:ℕ):ℝ)/1000 ≤ 0.43;norm_num)
  have ht' := arc_interval ho.2.1 he
  obtain ⟨_,hE,_,_,hVL,hVR⟩ := arc_terminals ht'
  obtain ⟨hSL,hSR⟩ := spacing (arc_axis ht').1
  have hmin : min (Outer.Arc.location 11 (Outer.Arc.argument θ)-0.67) 34.5 = 34.5 :=
    min_eq_right (by linarith only [hE])
  obtain ⟨u,hu'⟩ := hR.filled ht hRR (by linarith only [hy.1]) hSR hu hVR (by
    rw [hmin]
    exact far_switch ht ho hr)
  obtain ⟨l,hl'⟩ := hL.filled ht hLL hw.1 hSL hl hVL (fifth_actual ht ho hr g).1
  rw [hmin] at hu'
  exact ⟨u,l,hu',hl'⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
section
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {w : ℝ}
theorem actual_strip (ht : T ∈ classical.canonical) (g : Continuation) (hr : PhysicalRows)
    (hw : w ∈ Icc (31.46:ℝ) 32.56) (hb : 31.46 ≤ b) (hd : |w-b| ≤ 0.43)
    (hs : s ∈ jumps (sideLaw false T)) (hj : w ∈ jumps (sideLaw false T))
    (hq : q ∈ jumps (sideLaw false T))
    (hn : Next (sideLaw false T) s w) (hn' : Next (sideLaw false T) w q)
    (ha : Outer.Branch (pieceAt (sideLaw false T) w) s w) (hl : 5.6 < w-s) :
    StripData T s w q b := by
  let V := sideLaw false T
  have hv := (side_valid ht false).1
  have hc : w ∈ Icc (30:ℝ) 34.5 := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  have hm := (hr _ hv s w q ⟨by linarith only [hw.1],hc.2⟩ hs hj hq hn hn').bounds
  obtain ⟨h₁,h₂,_,_,_,h₃,h₄,h₅⟩ := hm.s6 hc
  simp only [rankFifth,atCut] at h₁ h₂ h₃ h₄ h₅
  obtain ⟨ho,ho',hrisk,_⟩ := outgoing hv g ⟨by linarith only [hw.1],hw.2⟩ hs hj hq hn hn'
  have hg : Outer.Branch (pieceAt V q) w q := ho.branch
  have hgap : 7.85 ≤ Outer.intervalMean classical (pieceAt V q) w q -
      Outer.intervalMean classical (pieceAt V w) s w := by
    rw [piece_mean,piece_mean]
    exact h₁.le
  have hoff : Outer.intervalMean classical (pieceAt V q) w q-w ≤ 4.15 := by
    rw [piece_mean]
    exact h₃.le
  have hp := (Outer.branch_incident hn.1 hn'.1 h₄.le ha hg hgap hoff).gap rfl (by
    linarith only [hw.1])
  have hlow : 7.35 ≤ pieceAt V q w-pieceAt V w w := by
    have hx := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) hw.1
    linarith only [hp.1,hx]
  have hhi : pieceAt V q w-pieceAt V w w ≤ 8.37 := by
    have hx := mean_le_end hn.1 ha
    have hy := mean_ge_start hn'.1 hg
    rw [piece_mean] at hx hy
    change Outer.intervalMean classical V w q-Outer.intervalMean classical V s w < 8.37 at h₂
    change Outer.intervalMean classical V s w ≤ pieceAt V w w at hx
    linarith only [hx,hy,h₂]
  have hw' : w+4.2 < q := by linarith only [h₅]
  have hs' : s < w-0.43 := by linarith only [hl]
  have hL : pieceAt V q w ∈ Icc (10:ℝ) 45 := by
    rw [piece_inner hn'.1]
    change V w-w ∈ Ico (1.9:ℝ) 5.85 at ho'
    constructor <;> linarith only [hw.1,hw.2,ho'.1,ho'.2]
  refine ⟨?_,h₄.le,hlow,hL⟩
  rw [show flipLaw (classical.fit T) = classical.fit V from (side_fit ht false).symm]
  have hpolicy : Remote.Policy classical (flipLaw T) (classical.fit V) := by
    rw [show classical.fit V = flipLaw (classical.fit T) from side_fit ht false]
    exact Remote.reflect_policy (Remote.canonical_policy ht)
  refine ⟨hpolicy,by norm_num [classical],hw,hb,hd,hhi,restricted ha hs'.le le_rfl,
    restricted hg le_rfl hw'.le,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (side_eq ht false (hn.2 x ⟨hs'.trans hx.1,hx.2⟩)).trans (piece_inner hx.2).symm
  · intro x hx
    have hxq := hx.2.trans hw'
    exact (side_eq ht false (hn'.2 x ⟨hx.1,hxq⟩)).trans (piece_inner hxq).symm
  · rw [piece_right]
    exact V13.Expansion.left_opt hv w
  · rw [piece_inner hn'.1]
    exact (Remote.canonical_policy hv).opt w
  · rw [piece_inner hn'.1]
    exact hrisk.le.trans (by norm_num)
  rw [piece_inner hn'.1]
  exact ⟨ho'.1,ho'.2.le⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {S : ℝ → ℝ} {u : ℝ}
theorem eligible_inner (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows) (hm : Measurable S)
    (he : EqOn S T (Ioo (grid ht θ 3) (grid ht θ 11)))
    (hl : CompleteRay (leftward S) (-grid ht θ 4) (-grid ht θ 3) (west θ) (-coast θ 2) (-coast θ 0))
    (hu : CompleteRay S (grid ht θ 10) (grid ht θ 11) (east θ) (coast θ 9) (coast θ 11)) :
    Outer.Rows.Twelve.Eligible classical (initialCuts θ (grid ht θ)) (Outer.Arc.argument θ) S := by
  let c := grid ht θ
  obtain ⟨w,hw⟩ := hl.data
  obtain ⟨v,hv⟩ := hu.data
  have h₀ : initialCuts θ c 0 = -44 := (Moving.Trial.short_ends θ).1
  have h₁ : initialCuts θ c 12 = 44 := (Moving.Trial.short_ends θ).2
  refine ⟨hm,?_,w,v,?_,?_⟩
  · intro i hi hj
    have ha : initialCuts θ c i.castSucc = c i.castSucc.succ := by
      exact if_pos (show 2 ≤ i.castSucc.val ∧ i.castSucc.val ≤ 10 by change 2 ≤ i.val ∧ i.val ≤ 10; omega)
    have hb : initialCuts θ c i.succ = c i.succ.succ := by
      exact if_pos (show 2 ≤ i.succ.val ∧ i.succ.val ≤ 10 by change 2 ≤ i.val+1 ∧ i.val+1 ≤ 10; omega)
    have hh : Monotone (fun k : Fin 12 => c k.succ.castSucc) :=
      Fin.monotone_iff_le_succ.mpr fun k =>
        (consecutive ht θ k.succ.castSucc (by simp) (by simp)).1.le
    let j : Fin 12 := ⟨i.val+1,by omega⟩
    have h₂ : c 3 ≤ c i.castSucc.succ := hh (show (2:Fin 12) ≤ i by change 2 ≤ i.val;omega)
    have h₃ : c i.succ.succ ≤ c 11 := hh (show j ≤ (10:Fin 12) by change i.val+1 ≤ 10;omega)
    rw [Outer.Rows.Twelve.laws,ha,hb]
    exact (uniform_grid ht ho hr g i (by omega) (by omega)).transfers
      (he.mono (Ioo_subset_Ioo h₂ h₃))
  · rw [h₀,neg_neg]
    exact hw
  rw [h₁]
  exact hv

theorem eligible_both (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hR : EastReady T (grid ht θ) θ u) (hL : WestReady T (grid ht θ) θ l) :
    Outer.Rows.Twelve.Eligible classical (initialCuts θ (grid ht θ)) (Outer.Arc.argument θ)
      (firstTrial T θ u l) := by
  refine eligible_inner ht ho g hr (both_measurable ht.1.sig ..) ?_
    (hL.ray _ ?_) (hR.ray _ ?_)
  · intro x hx
    rw [firstTrial,both]
    split
    · have hz := hx.2.trans hR.start
      rw [half,if_pos (hz.le.trans hR.cutoff),keptValue,if_pos hz.le]
    have hz := (neg_lt_neg hx.1).trans hL.start
    rw [half,if_pos (hz.le.trans hL.cutoff),keptValue,if_pos hz.le,flipLaw,neg_neg,neg_neg]
  · intro x hx
    have hp : 0 < x := hx
    rw [leftward,firstTrial,both,if_neg (by linarith only [hp]),neg_neg,neg_neg]
  intro x hx
  rw [firstTrial,both,if_pos (show 0 < x from hx).le]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {c : Fin 14 → ℝ} {u : ℝ}
theorem first_fill (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hR : EastReady T (grid ht θ) θ u) (hL : WestReady T (grid ht θ) θ l) :
    FirstFill T (grid ht θ) θ u l := by
  obtain ⟨hl,hu,_,_,ha,hb⟩ := arc_terminals (arc_interval ho.2.1 (Read.nearest_phase ht ho hr))
  have hm := (moment_range ht ho hr).2
  have hr' : coast θ 11 < 44.74 := hb.2
  have hl' : -coast θ 0 < 44.74 := ha.2
  refine ⟨hR.prepare l _ _ hL.level.1 ⟨hL.level.2,by linarith only [hl']⟩ le_rfl,
    hL.prepare u _ _ hR.level.1 ⟨hR.level.2,by linarith only [hr']⟩ le_rfl,
    hR.bounds le_rfl hu.le hm.outgoing.1,
    hL.bounds ?_ hl.le hm.incoming.1,eligible_both ht ho g hr hR hL⟩
  change 31.22 ≤ min (-Outer.Arc.location 1 (Outer.Arc.argument θ)-0.67) 34.5
  exact le_min (by linarith only [hl]) (by norm_num)

theorem third_cost (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) {w : ℝ}
    (h : firstEnergy θ (Fill.Align.portion classical θ (initialCuts θ (grid ht θ)) false)
      (Fill.Align.portion classical θ (initialCuts θ (grid ht θ)) true) w < 1.064e-9) :
    |θ-phase| < 0.12 ∧ |grid ht θ 4-Moving.Trial.short θ 3| < 0.017 := by
  have he : θ ≤ 3.356 := (Read.nearest_phase ht ho hr).trans (by norm_num)
  have hθ := initial_phase ho.2.1 he h
  have hx : |Moving.Trial.short θ 3| ≤ 17.1 := by
    have hh := arc_weights hθ.le he 1
    rw [if_neg (by decide)] at hh
    exact hh.le
  let d := initialCuts θ (grid ht θ)
  have hn : 0 ≤ pen θ := by
    rw [pen_abs]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hm : Switches.energy (Fill.Align.portion classical θ d false)
      (Fill.Align.portion classical θ d true) w < 1.064e-9 := by
    exact lt_of_le_of_lt (le_add_of_nonneg_left hn) h
  exact ⟨hθ,displacement (Fill.Align.single12 classical θ d w 1) hm
    (by norm_num) (by norm_num) (dens171 rfl hx) (by norm_num)⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {c : Fin 14 → ℝ}
theorem second_fill (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows) {u : ℝ}
    (hR : EastReady T (grid ht θ) θ u)
    (hθ : |θ-phase| ≤ 0.12) (hclose : |-grid ht θ 2- -Moving.Trial.short θ 1| ≤ 0.43) :
    let c := grid ht θ
    StripData T (-c 3) (-c 2) (-c 1) (west θ) ∧
    Bounds u 34.5 (east θ) (c 11) (coast θ 11) 34.5 40.18 31.37 ∧
    Outer.Rows.Twelve.Eligible classical (initialCuts θ c) (Outer.Arc.argument θ)
      (extraTrial T θ c u) := by
  intro c
  have he := Read.nearest_phase ht ho hr
  have hj (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : c i ∈ jumps T :=
    grid_jump ht ho i h₁ h₂
  have hn (i : Fin 13) (h₁ : 1 ≤ i.val) (h₂ : i.val ≤ 11) : Next T (c i.castSucc) (c i.succ) :=
    consecutive ht θ i h₁ h₂
  obtain ⟨hband,hside⟩ := moment_range ht ho hr
  have hw := hside.incoming
  change -c 3 ∈ Icc (23.65:ℝ) 28.40 at hw
  obtain ⟨hv,hf⟩ := side_valid ht false
  have hj' (i : Fin 14) (h₁ : 0 < i.val) (h₂ : i.val < 13) : -c i ∈ jumps (sideLaw false T) := by
    rw [jump_reflect ht hv hf,neg_neg]
    exact hj i h₁ h₂
  have hL := outray hv g hr ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
    (hj' 4 (by decide) (by decide)) (hj' 3 (by decide) (by decide)) (hj' 2 (by decide) (by decide))
    (next_reflected ht (hn 3 (by decide) (by decide)))
    (next_reflected ht (hn 2 (by decide) (by decide)))
  have hM : TraceBand (-c 4) (-c 3)
      (Outer.intervalMean classical (sideLaw false T) (-c 4) (-c 3)) (-coast θ 2) := by
    rw [mean_flip ht]
    exact hband 2 (by decide) (by decide)
  have hLL := control hv g
    ⟨by linarith only [hw.1],by linarith only [hw.2]⟩ (hj' 4 (by decide) (by decide))
    (hj' 3 (by decide) (by decide)) hL.left hM
  have hu : |c 11-Moving.Trial.short θ 10| ≤ 0.43 :=
    (short ht ho hr 7).trans (by change ((415:ℕ):ℝ)/1000 ≤ 0.43;norm_num)
  obtain ⟨hw',hr',he',_⟩ := secondary_placement hθ he hclose hu
  have hb : 31.46 ≤ west θ := (le_trans (by norm_num) (arc_terminals (arc_interval ho.2.1 he)).1.le)
  have hm := (hr _ hv (-c 4) (-c 3) (-c 2) ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
    (hj' 4 (by decide) (by decide)) (hj' 3 (by decide) (by decide)) (hj' 2 (by decide) (by decide))
    hL.left hL.right).bounds
  have hg : 5.6 < -c 2- -c 3 := (hm.short (show -c 3 ∈ Icc (23.5:ℝ) 32.47 from
    ⟨by linarith only [hw.1],by linarith only [hw.2]⟩)).2.1
  have hd := actual_strip ht g hr hw' hb hclose
    (hj' 3 (by decide) (by decide)) (hj' 2 (by decide) (by decide)) (hj' 1 (by decide) (by decide))
    hL.right (next_reflected ht (hn 1 (by decide) (by decide))) hL.next.branch hg
  refine ⟨hd,hR.bounds le_rfl he' hr',eligible_inner ht ho g hr (asym_meas ht.1.sig ..) ?_
    (ray_past ht hL hLL hd hw.2 ?_) (hR.ray _ ?_)⟩
  · intro x hx
    simp only [extraTrial,asym]
    split
    · have hz := hx.2.trans hR.start
      rw [half,if_pos (hz.le.trans hR.cutoff),keptValue,if_pos hz.le]
    have hwx : -x < -c 2 := (neg_lt_neg hx.1).trans hL.right.1
    have hbx : -x ≤ west θ := (neg_lt_neg hx.1).le.trans (hw.2.trans ((by norm_num : (28.40:ℝ) ≤ 31.46).trans hb))
    rw [past,if_pos hbx,keptValue,if_pos hwx.le,flipLaw,neg_neg,neg_neg]
  · intro x hx
    have hp : 0 < x := hx
    simp only [leftward,extraTrial,asym,if_neg (show ¬0 ≤ -x by linarith only [hp]),neg_neg]
  intro x hx
  simp only [extraTrial,asym,if_pos (show 0 < x from hx).le]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}
variable {u w : ℝ}
theorem from_debit (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hR : EastReady T (grid ht θ) θ u)
    (h : FirstFill T (grid ht θ) θ u l)
    (he : firstEnergy θ (Fill.Align.portion classical θ (initialCuts θ (grid ht θ)) false)
      (Fill.Align.portion classical θ (initialCuts θ (grid ht θ)) true) w < 1.064e-9) :
    EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ)) := by
  let c := grid ht θ
  let V := sideLaw false T
  let f := pieceAt V (-c 2)
  let g' := pieceAt V (-c 1)
  let L := g' (-c 2)
  refine ⟨⟨u,34.5,east θ,c 11,coast θ 11,l,u,west θ,-coast θ 0,l,stopWest θ,-c 3,
    h.right,h.left,h.boundsR,h.boundsL,h.eligible⟩,?_⟩
  intro hθ
  have hx := (third_cost ht ho hr he).2
  have hclose := (fifth_actual ht ho hr g).2 hθ.le hx.le
  obtain ⟨hd,hb,he'⟩ := second_fill ht ho g hr hR hθ.le hclose
  have hl : L ∈ Icc (10:ℝ) 45 := hd.last
  have hj : 7.35 ≤ g' (-c 2)-f (-c 2) := hd.jump
  exact ⟨u,34.5,east θ,c 11,coast θ 11,L,u,-c 2,west θ,f,g',
    hR.prepare L L 0 hl.1 ⟨le_rfl,hl.2⟩ (by norm_num),
    hd.strip,by linarith only [hj],le_rfl,hb,he'⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open PacketEstimate Geo.OuterTrial.FineGate Adjacent.OneSided
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 40000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {n : Outer.Rows.Twelve.Panel}
/-- The first extension is already eligible at the coarse cut bounds.
Its debit localizes the third cut, after which the strip can be inserted. -/
theorem sides_from_credit (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ)) := by
  obtain ⟨u,l,hR,hL⟩ := shores ht ho g hr
  have h := first_fill ht ho g hr hR hL
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have hfirst : compare12 θ (initialCuts θ (grid ht θ)) 1.064e-9 :=
    ⟨_,h.eligible,Fill.first_extension h.right h.left h.boundsR h.boundsL (canonical_policy ht) hk rfl⟩
  obtain ⟨_,hw⟩ := debit12 ho.2.1 ((Read.nearest_phase ht ho hr).trans (by norm_num))
    (initialMoved ht (short ht ho hr)) hi hfirst
  exact from_debit ht ho g hr hR h hw

theorem comparison_from_credit (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    Comparison12 θ (grid ht θ) :=
  comparison_initial ht (short ht ho hr) (sides_from_credit ht ho g hr hi) hi

theorem start_from_credit (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Continuation) (hr : PhysicalRows)
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    Start classical T (classical.fit T) θ classical.optimum (initialCuts θ (grid ht θ)) n (price12 θ) :=
  Read.initial_start ht ho hr (short ht ho hr) (sides_from_credit ht ho g hr hi) hi

/-- All comparison policies and actual fitted-receiver expenditure bounds
are constructed here. The two remaining score tests concern the nominal
trials on the indicated physical cut vectors. -/
theorem setup_from_credit (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (w : TerminalFloor) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → ∃ n, credit12 θ (initialCuts θ (grid ht θ)) n)
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : WideSetup θ (grid ht θ) := by
  refine Read.setup_of_initial h hcore he hr w ht ho ?_ h13
  intro hθ
  obtain ⟨_,hi⟩ := h12 hθ
  exact comparison_from_credit ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hi

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end

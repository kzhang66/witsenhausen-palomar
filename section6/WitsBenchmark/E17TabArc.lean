/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17TabRows

@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP58ArcAll, CP59WideExtension that depend on `Retained`. -/
/-! ### from CP58ArcAll -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}
theorem five_of_trial (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (d : WideTrial θ (grid ht θ))
    (hs : ∀ k, Outer.Debit.position k (grid ht θ) ∈ Ioc (39.93:ℝ) 40.81) :
    FiveDisplacements T θ (grid ht θ) :=
  five_of_wide (physical_wide_rows hr ht ho d.setup hs)

end Wits.Gaussian.V14.InnerPaper.Near.Read
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 34000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q u v w : ℝ} {c d : Fin 14 → ℝ}
theorem nearest_phase (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : actualReads) : θ ≤ 3.348 := by
  have hm := grid_jump ht ho 6 (by decide) (by decide)
  have hn : Next T (grid ht θ 6) (grid ht θ 7) := consecutive ht θ 6 (by decide) (by decide)
  have hp : Next T (grid ht θ 7) (grid ht θ 8) := consecutive ht θ 7 (by decide) (by decide)
  rw [grid_anchor] at hn hp
  have hh := hr T ht _ _ _ ⟨ho.2.1,by linarith only [ho.2.2]⟩ hm ho.1.1
    (grid_jump ht ho 8 (by decide) (by decide)) hn hp
  have hv := ho.1.2 _ hm
  rw [abs_of_nonneg ho.2.1] at hv
  have hx : grid ht θ 6 ≤ 0 := by
    by_contra! he
    rw [abs_of_pos he] at hv
    exact (not_lt_of_ge hv hn.1)
  rw [abs_of_nonpos hx] at hv
  exact hh.nearest ho.2.2 (show 2*θ ≤ θ-grid ht θ 6 by linarith only [hv])

theorem closer_fifth (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (r : actualReads) (hθ : |θ-phase| ≤ 0.021) (hmax : θ ≤ 3.356)
    (h : Fill.Align.arcItems classical θ (grid ht θ) u v w) (he : Switches.energy u v w < 2.125e-11)
    (s : Bool) : |previous s (grid ht θ)-priorFifth s θ| < 0.280 := by
  obtain ⟨hr,hg⟩ := prior_range hθ s
  obtain ⟨hl,hu⟩ := abs_lt.mp (closer_fourth hθ hmax h he s)
  have hx : fourth s (grid ht θ) ∈ Icc (24.06:ℝ) 24.28 :=
    ⟨by linarith only [hr.1,hl],by linarith only [hr.2,hu]⟩
  obtain ⟨b,hb,hn⟩ := before_fourth ht ho s
  obtain ⟨ha,hp,_⟩ := outward_jumps ht ho s
  have hp' := (r _ (side_valid ht s).1 _ _ _
    (show fourth s (grid ht θ) ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
    hb ha hp hn (grid_out ht θ s).1).bounds
  obtain ⟨_,_,_,h₁,h₂⟩ := hp'.narrow hx
  simp only [atCut] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,hl,hu,hg.1,hg.2]

theorem aligned (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (r : actualReads) (hθ : |θ-phase| ≤ 0.021) (hmax : θ ≤ 3.356)
    (h : Fill.Align.arcItems classical θ (grid ht θ) u v w) (he : Switches.energy u v w < 2.125e-11) :
    Fill.Align.Changed (template θ (grid ht θ)) θ := by
  have hf := closer_fifth ht ho r hθ hmax h he
  have hd := template_shared θ (grid ht θ)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←hd 0 (by decide) (by decide)]
    rfl
  · rw [←hd 13 (by decide) (by decide)]
    rfl
  · rw [template,if_pos (.inl rfl)]
    rfl
  · rw [template,if_pos (.inr rfl)]
    rfl
  · rw [←hd 2 (by decide) (by decide)]
    have hh := hf false
    change |-grid ht θ 2- -Outer.Arc.location 1 (Outer.Arc.argument θ)| < _ at hh
    rwa [neg_sub_neg,abs_sub_comm] at hh
  · rw [←hd 11 (by decide) (by decide)]
    exact (hf true).trans (by norm_num)
  · rw [←hd 7 (by decide) (by decide),grid_anchor]
  intro i
  have hk : ∀ j : Fin 8, Fill.Align.wideCut j ≠ 1 ∧ Fill.Align.wideCut j ≠ 12 := by decide +kernel
  rw [←hd _ (hk i).1 (hk i).2]
  exact Fill.Align.arc_displacements rfl hmax (hθ.trans (by norm_num)) h he i

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 34000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ} {n : Outer.Rows.Twelve.Panel}
theorem Comparison12.changed (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (h : Comparison12 θ (grid ht θ)) :
    |θ-phase| < 0.021 ∧ Fill.Align.Changed (template θ (grid ht θ)) θ := by
  have hmax : θ ≤ 3.356 := (nearest_phase ht ho hr).trans (by norm_num)
  obtain ⟨hθ,_,_,_,hd,he⟩ := h.items ho.2.1 hmax (grid_anchor ht θ)
  exact ⟨hθ,aligned ht ho hr hθ.le hmax hd he⟩

theorem Comparison12.wide (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (h : Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ)) ∧ compare13 θ (template θ (grid ht θ))) :
    WideTrial θ (grid ht θ) := by
  obtain ⟨hb,he⟩ := Read.Comparison12.changed hr ht ho h
  obtain ⟨hi,S,hs,hv⟩ := h13 hb he
  refine ⟨hb.le.trans (by norm_num),template θ (grid ht θ),S,?_,he.moved hb.le,hs,hi,hv⟩
  intro j h₁ h₂
  exact template_shared _ _ j (by omega) (by omega)

theorem five_of_initial (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ)) ∧ compare13 θ (template θ (grid ht θ)))
    (hs : ∀ k, Outer.Debit.position k (grid ht θ) ∈ Ioc (39.93:ℝ) 40.81) :
    Read.FiveDisplacements T θ (grid ht θ) :=
  Read.five_of_trial hr ht ho (Read.Comparison12.wide hr ht ho (h12 (nearest_phase ht ho hr)) h13) hs

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 34000
set_option maxHeartbeats 19000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q : ℝ} {c d : Fin 14 → ℝ}
theorem physical_left (ht : T ∈ classical.canonical) (r : actualReads)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : Next T a p) (hn' : Next T p q) (hl : -p ∈ Icc (0:ℝ) 34.5) :
    Asked (atCut (-p) (-q) (-a) (-Outer.intervalMean classical T p q)
      (-Outer.intervalMean classical T a p)) := by
  obtain ⟨hv,he⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hv he,neg_neg]
  have h := (r _ hv _ _ _ hl (hj _ hq) (hj _ hp) (hj _ ha)
    (next_reflected ht hn') (next_reflected ht hn)).bounds
  rw [mean_flip ht,mean_flip ht] at h
  exact h

theorem wide_reads (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hθ : |θ-phase| ≤ 0.021) (h : Fill.Align.Changed d θ) (hd : ∀ j : Fin 14, j ≠ 1 → j ≠ 12 → grid ht θ j = d j)
    (hr : actualReads) (i : Fin 13) (hi : 3 ≤ i.val) (hj : i.val ≤ 9) :
    |pulse T (grid ht θ) i-Outer.Wide13.value i (Outer.Wide13.argument θ)| ≤ 0.237 := by
  have hm (j : Fin 8) (hl : j ≠ 0) (hh : j ≠ 7) :
      |d (Fill.Align.wideCut j)-Outer.curve (Outer.Wide13.cuts (Fill.Align.wideCut j))
        (Outer.Wide13.argument θ)| ≤ 0.0041 := by
    exact (h.central hθ j).le.trans (by rw [Fill.Align.fee,if_neg (not_or.mpr ⟨hl,hh⟩)];norm_num)
  have key : ∀ j : Fin 13, 3 ≤ j.val → j.val ≤ 9 →
      j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by decide +kernel
  rcases key i hi hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hp := Fill.wide_between (m:=-169000) (n:=-168400) (C:=(Outer.Wide13.cuts 4)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=35100) (n:=35160) (C:=Outer.minus (Outer.Wide13.cuts 4) (Outer.Wide13.constant 3)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 4-Outer.curve (Outer.Wide13.cuts 4) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 1 (by decide) (by decide)
    rw [←hd 4 (by decide) (by decide),abs_le] at he
    have hx : -grid ht θ 4 ∈ Icc (15:ℝ) 20 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := physical_left ht hr (grid_jump ht ho 3 (by decide) (by decide)) (grid_jump ht ho 4 (by decide) (by decide)) (grid_jump ht ho 5 (by decide) (by decide))
      (consecutive ht θ 3 (by decide) (by decide)) (consecutive ht θ 4 (by decide) (by decide))
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s3 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 3) (grid ht θ 4)-
      Outer.curve (Outer.Wide13.constant 3) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=-99900) (n:=-99400) (C:=(Outer.Wide13.cuts 5)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=33400) (n:=33500) (C:=Outer.minus (Outer.Wide13.cuts 5) (Outer.Wide13.constant 4)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 5-Outer.curve (Outer.Wide13.cuts 5) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 2 (by decide) (by decide)
    rw [←hd 5 (by decide) (by decide),abs_le] at he
    have hx : -grid ht θ 5 ∈ Icc (5:ℝ) 10 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := physical_left ht hr (grid_jump ht ho 4 (by decide) (by decide)) (grid_jump ht ho 5 (by decide) (by decide)) (grid_jump ht ho 6 (by decide) (by decide))
      (consecutive ht θ 4 (by decide) (by decide)) (consecutive ht θ 5 (by decide) (by decide))
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s1 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 4) (grid ht θ 5)-
      Outer.curve (Outer.Wide13.constant 4) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=-33200) (n:=-32700) (C:=(Outer.Wide13.cuts 6)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=32700) (n:=32800) (C:=Outer.minus (Outer.Wide13.cuts 6) (Outer.Wide13.constant 5)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 6-Outer.curve (Outer.Wide13.cuts 6) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 3 (by decide) (by decide)
    rw [←hd 6 (by decide) (by decide),abs_le] at he
    have hx : -grid ht θ 6 ∈ Icc (0:ℝ) 5 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := physical_left ht hr (grid_jump ht ho 5 (by decide) (by decide)) (grid_jump ht ho 6 (by decide) (by decide)) (grid_jump ht ho 7 (by decide) (by decide))
      (consecutive ht θ 5 (by decide) (by decide)) (consecutive ht θ 6 (by decide) (by decide))
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s0 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 5) (grid ht θ 6)-
      Outer.curve (Outer.Wide13.constant 5) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=32700) (n:=33200) (C:=(Outer.Wide13.cuts 7)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=-33000) (n:=-32900) (C:=Outer.minus (Outer.Wide13.constant 6) (Outer.Wide13.cuts 7)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 7-Outer.curve (Outer.Wide13.cuts 7) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 4 (by decide) (by decide)
    rw [←hd 7 (by decide) (by decide),abs_le] at he
    have hx : grid ht θ 7 ∈ Icc (0:ℝ) 5 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := (hr _ ht _ _ _ (show grid ht θ 7 ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) (grid_jump ht ho 6 (by decide) (by decide)) (grid_jump ht ho 7 (by decide) (by decide)) (grid_jump ht ho 8 (by decide) (by decide))
      (consecutive ht θ 6 (by decide) (by decide)) (consecutive ht θ 7 (by decide) (by decide))).bounds
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s0 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 6) (grid ht θ 7)-
      Outer.curve (Outer.Wide13.constant 6) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=32700) (n:=33200) (C:=(Outer.Wide13.cuts 7)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=32700) (n:=32800) (C:=Outer.minus (Outer.Wide13.constant 7) (Outer.Wide13.cuts 7)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 7-Outer.curve (Outer.Wide13.cuts 7) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 4 (by decide) (by decide)
    rw [←hd 7 (by decide) (by decide),abs_le] at he
    have hx : grid ht θ 7 ∈ Icc (0:ℝ) 5 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := (hr _ ht _ _ _ (show grid ht θ 7 ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) (grid_jump ht ho 6 (by decide) (by decide)) (grid_jump ht ho 7 (by decide) (by decide)) (grid_jump ht ho 8 (by decide) (by decide))
      (consecutive ht θ 6 (by decide) (by decide)) (consecutive ht θ 7 (by decide) (by decide))).bounds
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s0 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 7) (grid ht θ 8)-
      Outer.curve (Outer.Wide13.constant 7) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=99400) (n:=99900) (C:=(Outer.Wide13.cuts 8)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=33400) (n:=33500) (C:=Outer.minus (Outer.Wide13.constant 8) (Outer.Wide13.cuts 8)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 8-Outer.curve (Outer.Wide13.cuts 8) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 5 (by decide) (by decide)
    rw [←hd 8 (by decide) (by decide),abs_le] at he
    have hx : grid ht θ 8 ∈ Icc (5:ℝ) 10 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := (hr _ ht _ _ _ (show grid ht θ 8 ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) (grid_jump ht ho 7 (by decide) (by decide)) (grid_jump ht ho 8 (by decide) (by decide)) (grid_jump ht ho 9 (by decide) (by decide))
      (consecutive ht θ 7 (by decide) (by decide)) (consecutive ht θ 8 (by decide) (by decide))).bounds
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s1 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 8) (grid ht θ 9)-
      Outer.curve (Outer.Wide13.constant 8) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]
  · have hp := Fill.wide_between (m:=168400) (n:=169000) (C:=(Outer.Wide13.cuts 9)) hθ (by decide +kernel)
    have hf := Fill.wide_between (m:=35100) (n:=35160) (C:=Outer.minus (Outer.Wide13.constant 9) (Outer.Wide13.cuts 9)) hθ (by decide +kernel)
    rw [Outer.curve_minus] at hf
    push_cast at hp hf
    have he : |d 9-Outer.curve (Outer.Wide13.cuts 9) (Outer.Wide13.argument θ)| ≤ 0.0041 :=
      hm 6 (by decide) (by decide)
    rw [←hd 9 (by decide) (by decide),abs_le] at he
    have hx : grid ht θ 9 ∈ Icc (15:ℝ) 20 := by
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
    have hh := (hr _ ht _ _ _ (show grid ht θ 9 ∈ Icc (0:ℝ) 34.5 from
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩) (grid_jump ht ho 8 (by decide) (by decide)) (grid_jump ht ho 9 (by decide) (by decide)) (grid_jump ht ho 10 (by decide) (by decide))
      (consecutive ht θ 8 (by decide) (by decide)) (consecutive ht θ 9 (by decide) (by decide))).bounds
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh.s3 hx
    simp only [atCut] at h₁ h₂ h₃ h₄
    change |Outer.intervalMean classical T (grid ht θ 9) (grid ht θ 10)-
      Outer.curve (Outer.Wide13.constant 9) (Outer.Wide13.argument θ)| ≤ 0.237
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hf.1,hf.2]

theorem wide_core (ht : T ∈ classical.canonical) (ho : oriented T θ) (g : Stable T (grid ht θ))
    (hθ : |θ-phase| ≤ 0.021) (h : Fill.Align.Changed d θ) (hd : ∀ j : Fin 14, j ≠ 1 → j ≠ 12 → grid ht θ j = d j)
    (hr : actualReads) (i : Fin 13) (hi : 3 ≤ i.val) (hj : i.val ≤ 9) :
    Outer.Rows.Core (laws classical d i) T (Outer.Wide13.value i (Outer.Wide13.argument θ)) := by
  have hy : |Outer.Wide13.argument θ| ≤ 0.75 := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  have hc : Cuts d := (Outer.Wide13.family hy).cuts _ (h.moved hθ)
  have hr₁ := hd i.castSucc
    (by intro e;have := congrArg Fin.val e;change i.val = 1 at this;omega)
    (by intro e;have := congrArg Fin.val e;change i.val = 12 at this;omega)
  have hr₂ := hd i.succ
    (by intro e;have := congrArg Fin.val e;change i.val+1 = 1 at this;omega)
    (by intro e;have := congrArg Fin.val e;change i.val+1 = 12 at this;omega)
  obtain ⟨hl,hu,hw,_⟩ := physical_mean ht (consecutive ht θ i (by omega) (by omega)) (g i hi hj)
  have hm := abs_le.mp (wide_reads ht ho hθ h hd hr i hi hj)
  unfold pulse at hm
  have key : ∀ j : Fin 13, 3 ≤ j.val → j.val ≤ 9 →
      top j.succ - bottom j.castSucc ≤ 7890 := by decide +kernel
  have hx : (top i.succ:ℝ) - (bottom i.castSucc:ℝ) ≤ 7890 := by exact_mod_cast key i hi hj
  have h₁ := (hc i.castSucc).1
  have h₂ := (hc i.succ).2
  unfold Outer.Rows.coord at h₁ h₂
  rw [←hr₁] at h₁
  rw [←hr₂] at h₂
  have h₃ : leftSignal T (grid ht θ i.succ)-T (grid ht θ i.castSucc) ≤ 0.332 :=
    by linarith only [hx,hw,h₁,h₂]
  rw [laws,←hr₁,←hr₂]
  exact by_traces ht (by linarith only [hm.1,hu,h₃]) (by linarith only [hm.2,hl,h₃])
    (by linarith only [h₃])

theorem compare_of_corners (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Stable T (grid ht θ)) (hr : actualReads)
    (hθ : |θ-phase| ≤ 0.021) (h : Fill.Align.Changed (template θ (grid ht θ)) θ)
    (E : corners T θ (template θ (grid ht θ))) : compare13 θ (template θ (grid ht θ)) := by
  obtain ⟨S,hm,he,hend,hv⟩ := E
  refine ⟨S,⟨hm,?_,hend⟩,hv⟩
  intro i hl hu
  have hcore := wide_core ht ho g hθ h (template_shared θ (grid ht θ)) hr i hl hu
  obtain ⟨hx,D,hd,hD⟩ := hcore
  refine ⟨?_,D,hd,?_⟩
  · filter_upwards [he i hl hu,hx] with y hy hk
    rw [hy]
    exact hk
  filter_upwards [he i hl hu,hD] with y hy hk
  rw [hy]
  exact hk

theorem five_of_corners (hr : actualReads) (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (g : Stable T (grid ht θ))
    (h12 : θ ≤ 3.348 → Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ)) ∧ corners T θ (template θ (grid ht θ)))
    (hs : ∀ k, Outer.Debit.position k (grid ht θ) ∈ Ioc (39.93:ℝ) 40.81) :
    Read.FiveDisplacements T θ (grid ht θ) := by
  refine five_of_initial hr ht ho h12 ?_ hs
  intro hθ hm
  obtain ⟨ha,hb⟩ := h13 hθ hm
  exact ⟨ha,compare_of_corners ht ho g hr hθ.le hm hb⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
end
/-! ### from CP59WideExtension -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 40000
set_option maxHeartbeats 19000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ b a p q : ℝ} {c : Fin 14 → ℝ}
theorem actual_pair (ht : T ∈ classical.canonical) (s : Bool)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (r : actualReads) (w : TerminalFloor)
    (hl : a ∈ Icc (20:ℝ) 25) (hu : p ∈ Icc (31.59:ℝ) 32.36)
    (hb : b ∈ jumps (sideLaw s T)) (ha : a ∈ jumps (sideLaw s T))
    (hp : p ∈ jumps (sideLaw s T)) (hq : q ∈ jumps (sideLaw s T))
    (hn : Next (sideLaw s T) b a) (ho : Next (sideLaw s T) a p)
    (hm : Next (sideLaw s T) p q) :
    Nonempty (Fill.WideLift.Successive classical (orient s T) (orient s (classical.fit T))
      a p q (sideLaw s T q)) := by
  let V := sideLaw s T
  have hv : V ∈ classical.canonical := (side_valid ht s).1
  have h₁ := (r _ hv b a p ⟨by linarith only [hl.1],by linarith only [hl.2]⟩ hb ha hp hn ho).bounds
  have h₂ := (r _ hv a p q ⟨by linarith only [hu.1],by linarith only [hu.2]⟩ ha hp hq ho hm).bounds
  have hh : 5.8 < q-p := (h₂.s6 (show p ∈ Icc (30:ℝ) 34.5 from
    ⟨by linarith only [hu.1],by linarith only [hu.2]⟩)).2.2.2.2.2.2.2
  have hw := w _ hv p q hu hp hq hm hh
  have hi := (outward_arc hv (h _ hv).1 (he _ hv)
    ⟨hl.1,by linarith only [hl.2]⟩ ha hp ho).1
  obtain ⟨hg,hR,hz,hj,hQ,_,hprof⟩ := outward_arc hv (h _ hv).1 (he _ hv)
    ⟨by linarith only [hu.1],by linarith only [hu.2]⟩ hp hq hm
  rw [←side_fit ht s]
  refine ⟨⟨pieceAt V p,pieceAt V q,hi,hg,?_,?_,?_,?_,?_,hw.2,hz,
    (canonical_policy hv).opt q,?_,fun _ hx => (hR _ hx).le,hQ,?_⟩⟩
  · exact fun _ hx => (side_eq ht s (ho.2 _ hx)).trans (piece_inner hx.2).symm
  · exact fun _ hx => (side_eq ht s (hm.2 _ hx)).trans (piece_inner hx.2).symm
  · intro h'
    rw [piece_mean]
    obtain ⟨_,_,_,_,h₄,h₅,_⟩ := h₁.s4 h'
    exact ⟨h₄.le,h₅.le⟩
  · intro h'
    rw [piece_mean,piece_mean]
    obtain ⟨h₄,_,h₅,h₆,h₇⟩ := h₂.core h'
    exact ⟨hw.1,h₇.le,h₄.le,h₅.le,h₆.le⟩
  · intro h'
    rw [piece_mean,piece_mean]
    obtain ⟨h₄,h₅,_,h₆,_⟩ := h₂.pin (show p ∈ Icc (31.9:ℝ) 32.04 from ⟨by linarith only [h'.1],h'.2⟩)
    exact ⟨⟨h₄.le,h₅.le⟩,h₆.le⟩
  · rw [piece_right]
    exact (by norm_num : (4.2:ℝ) ≤ 4.6).trans hj.le
  intro _ hu' x hx
  exact (side_le ht s x).trans (incoming_from_profile hv hprof
    (by linarith only [hw.1]) hu' x hx)

theorem actual_data (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (r : actualReads) (w : TerminalFloor)
    (hθ : |θ-phase| ≤ 0.021) (hc : Fill.Align.Changed c θ)
    (hd : Fill.WideLift.shared c (grid ht θ)) :
    Nonempty (Fill.WideLift.Data classical T (classical.fit T) c (grid ht θ)
      (fun s => sideLaw s T (Outer.Debit.position s (grid ht θ)))) := by
  refine ⟨fun s => Classical.choice ?_⟩
  obtain ⟨b,hb,hn⟩ := before_fourth ht ho s
  obtain ⟨ha,hp,hq⟩ := outward_jumps ht ho s
  obtain ⟨h₁,h₂⟩ := grid_out ht θ s
  obtain ⟨hl,hu,_⟩ := Fill.WideLift.secondary hθ hc s
  rw [←(hd.sides s).1] at hl
  rw [←(hd.sides s).2] at hu
  rw [←(hd.sides s).1,←(hd.sides s).2]
  exact actual_pair ht s h he r w hl hu hb ha hp hq hn h₁ h₂

theorem actual_setup (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h : Orientations classical) (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (r : actualReads) (w : TerminalFloor)
    (hθ : |θ-phase| ≤ 0.021) (hc : Fill.Align.Changed c θ)
    (hd : Fill.WideLift.shared c (grid ht θ)) (g : Stable T (grid ht θ)) :
    ∃ S, Eligible classical c (centers Outer.Wide13.cells (Outer.Wide13.argument θ)) S ∧
      Outer.fittedJ (classical.source.restrict (Icc (-49.4) 49.4)) 0.04 S ≤
        classical.optimum + 2*Fill.wide classical ∧
      ∀ k, EqOn (orient k S) (orient k T) (Ioo (fourth k c) (previous k c)) := by
  obtain ⟨s⟩ := actual_data ht ho h he r w hθ hc hd
  have hT := canonical_policy ht
  obtain ⟨hr,hr'⟩ := Fill.WideLift.prepared s rfl hT hθ hc true
  obtain ⟨hl,hl'⟩ := Fill.WideLift.prepared s rfl hT hθ hc false
  have h₀ (k : Bool) : ∃ t : Outer.Rows.Ray classical
      (orient k (Fill.WideLift.applied θ T c (Fill.WideLift.traceAt s)))
      (fourth k c) (previous k c) (Outer.Debit.position k c) (Fill.WideLift.constant k θ),
      t.Last13 (Fill.WideLift.topValue θ k) 49.4 := by
    obtain ⟨ha,hp,hh⟩ := Fill.WideLift.secondary hθ hc k
    obtain ⟨hx,hu,hv⟩ := Fill.WideLift.wide_positions hθ hc k
    exact (s k).selected rfl ha hp hx hh hu (fun _ hy => Fill.WideLift.on_side _ _ _ _ k hy)
  obtain ⟨l,h₁⟩ := h₀ false
  obtain ⟨v,h₂⟩ := h₀ true
  refine ⟨Fill.WideLift.applied θ T c (Fill.WideLift.traceAt s),
    ⟨Fill.both_measurable ht.1.sig ..,?_,l,v,?_,?_⟩,
    Fill.wide_extension hr' hl' hr hl hT (by norm_num [classical]),?_⟩
  · intro i hi hj
    obtain ⟨hx,D,hD,hd'⟩ := wide_core ht ho g hθ hc hd r i hi hj
    have hsame := Fill.WideLift.preserved (p:=classical) (T:=T) hθ hc
      (Fill.WideLift.traceAt s) hi hj
    refine ⟨?_,D,hD,?_⟩
    · filter_upwards [hsame,hx] with y hy hk
      rw [hy]
      exact hk
    filter_upwards [hsame,hd'] with y hy hk
    rw [hy]
    exact hk
  · rw [hc.first,neg_neg]
    exact h₁
  · rw [hc.last]
    exact h₂
  intro k
  obtain ⟨ha,hp,_⟩ := Fill.WideLift.secondary hθ hc k
  exact Fill.WideLift.identical hr hl T k (by linarith only [ha.1]) (by linarith only [hp.2])

theorem setup_of_initial (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (w : TerminalFloor) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (h12 : θ ≤ 3.348 → Comparison12 θ (grid ht θ))
    (h13 : |θ-phase| < 0.021 → Fill.Align.Changed (template θ (grid ht θ)) θ →
      credit13 θ (template θ (grid ht θ))) : WideSetup θ (grid ht θ) := by
  have hs := stable_at_grid h hcore he ht ho
  refine (Read.Comparison12.wide hr ht ho (h12 (nearest_phase ht ho hr)) ?_).setup
  intro hθ hm
  obtain ⟨S,hS,hv,_⟩ := actual_setup ht ho h he hr w hθ.le hm (template_shared θ (grid ht θ)) hs
  exact ⟨h13 hθ hm,S,hS,hv⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17TabArc

@[expose] public section

/-! E.17, replacement table. Versions, over the predicate `Reads`, of the declarations of
CP60Shifts that depend on `Retained`. -/
/-! ### from CP60Shifts -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 42000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ} {x : Fin 13 → ℝ}
  {n : Outer.Rows.Twelve.Panel}
theorem initial_start (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : actualReads)
    (hv : Moving.Short (Moving.Trial.delta12 θ (initialCuts θ (grid ht θ))))
    (he : EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ)))
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    Start classical T (classical.fit T) θ classical.optimum (initialCuts θ (grid ht θ)) n (price12 θ) := by
  have hg : StartGeometry classical T (classical.fit T) θ (initialCuts θ (grid ht θ)) :=
    ⟨ho.2.1,(nearest_phase ht ho hr).trans (by norm_num),initialMoved ht hv,he.first,he.next⟩
  exact hg.start hi rfl (by norm_num [classical]) (canonical_policy ht)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Read
end
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
open Parameters Reference V13.FixedPath Link Remote
open Trace Gain MatrixProof Outer.Ranking
def PhysicalRows := ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
  a ∈ jumps T → p ∈ jumps T → q ∈ jumps T → Next T a p → Next T p q →
    Reads (rankFifth T a p q)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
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
variable {u v m n : ℝ}
def Usable (p q m n : ℝ) := p ∈ Icc (0:ℝ) 34.5 → ∃ a, Reads (atCut p a q m n)

theorem Usable.read (h : Usable p q m n) (w : Band) (hw : w ∈ bands)
    (h₀ : w.hi ≤ 34500) (hp : w.lo ≤ 1000*p ∧ 1000*p ≤ w.hi) :
    (w.rl ≤ 1000*(q-p) ∧ 1000*(q-p) ≤ w.rh) ∧
    (w.da + w.db*p ≤ 1000000*(p-m) ∧ 1000000*(p-m) ≤ w.dc + w.dd*p) ∧
    (w.ga + w.gb*p ≤ 1000000*(n-m) ∧ 1000000*(n-m) ≤ w.gc + w.gd*p) := by
  have he : (w.hi:ℝ) ≤ 34500 := by exact_mod_cast h₀
  obtain ⟨a,ha⟩ := h ⟨by linarith only [hp.1,Nat.cast_nonneg (α:=ℝ) w.lo],
    by linarith only [hp.2,he]⟩
  obtain ⟨hr,hd,hg⟩ := ha.band w hw hp
  simp only [atCut] at hd
  rw [show (n-m)/2+(p-(n+m)/2)=p-m by ring] at hd
  exact ⟨hr,hd,hg⟩

theorem initial_rows (h : Reads (atCut θ (-p) q (-m) n)) (ht : θ ∈ Icc (0:ℝ) 3.348)
    (hp : 0 ≤ p) (hl : Usable p a m v) :
    p ∈ Icc (3.1:ℝ) 6.74 ∧ q ∈ Icc (6.49:ℝ) 10.12 ∧
    (3.1842 - 0.9846*θ ≤ m ∧ m ≤ 3.3286 - 0.9931*θ) ∧
    (3.1999 + θ ≤ n ∧ n ≤ 3.311 + 0.9926*θ) := by
  have hs := h.center ht.2
  obtain ⟨hr,hd,_⟩ := h.band post (by simp [bands]) (by
    change (0:ℕ) ≤ (1000:ℝ)*θ ∧ (1000:ℝ)*θ ≤ (3348:ℕ)
    norm_num
    constructor <;> linarith only [ht.1,ht.2])
  norm_num [atCut,post] at hs hr hd
  have hb : p ≤ 6.74 := by linarith only [hs.2.2,ht.1]
  obtain ⟨r,hr'⟩ := hl ⟨hp,by linarith only [hb]⟩
  have hg := (hr'.band near (by simp [bands]) (by
    norm_num [near,atCut]
    constructor <;> linarith only [hb,hp])).distance.1
  norm_num [atCut,near] at hg
  refine ⟨⟨?_,hb⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [hs.1,hs.2.1,hr.1,hr.2,hd.1,hd.2,hg,ht.1,ht.2]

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
theorem left_estimates {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1842 - 0.9846*θ ≤ m0 ∧ m0 ≤ 3.3286 - 0.9931*θ)
    (hx : p1 ∈ Icc (3.1:ℝ) 6.74)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) :
    |-p1-Moving.Trial.short θ 5| ≤ 0.151 ∧
    |-p2-Moving.Trial.short θ 4| ≤ 0.215 ∧
    |-p3-Moving.Trial.short θ 3| ≤ 0.295 ∧
    |-p4-Moving.Trial.short θ 2| ≤ 0.415 := by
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
  refine ⟨?_,?_,?_,?_⟩
  · refine compare 5 (-66066) 1006 33 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.2,d1.2]
    linarith only [ht.1,ht.2,h0.1,d1.1]
  · refine compare 4 (-133725) 1036 70 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2]
    linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1]
  · refine compare 3 (-204564) 1090 92 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2]
    linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1]
  · refine compare 2 (-279917) 1163 114 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,d4.2]
    linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1]

theorem right_estimates {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1999 + θ ≤ m0 ∧ m0 ≤ 3.311 + 0.9926*θ)
    (hx : p1 ∈ Icc (6.49:ℝ) 10.12)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) :
    |p1-Moving.Trial.short θ 7| ≤ 0.151 ∧
    |p2-Moving.Trial.short θ 8| ≤ 0.215 ∧
    |p3-Moving.Trial.short θ 9| ≤ 0.295 ∧
    |p4-Moving.Trial.short θ 10| ≤ 0.415 := by
  obtain ⟨w1,d1,g1⟩ := h1.read r1 (by simp [bands]) (by decide) (by
    norm_num [r1]
    constructor <;> linarith only [hx.1,hx.2])
  norm_num [r1] at w1 d1 g1
  obtain ⟨w2,d2,g2⟩ := h2.read r2 (by simp [bands]) (by decide) (by
    norm_num [r2]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2])
  norm_num [r2] at w2 d2 g2
  obtain ⟨w3,d3,g3⟩ := h3.read r3 (by simp [bands]) (by decide) (by
    norm_num [r3]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2])
  norm_num [r3] at w3 d3 g3
  obtain ⟨w4,d4,g4⟩ := h4.read r4 (by simp [bands]) (by decide) (by
    norm_num [r4]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2,w3.1,w3.2])
  norm_num [r4] at w4 d4 g4
  refine ⟨?_,?_,?_,?_⟩
  · refine compare 7 (66069) 1018 36 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.1,d1.1]
    linarith only [ht.1,ht.2,h0.2,d1.2]
  · refine compare 8 (133726) 1061 69 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2]
  · refine compare 9 (204563) 1125 92 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2]
  · refine compare 10 (279932) 1205 109 ht (by decide +kernel) ?_
    rw [abs_le]
    push_cast
    constructor
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,d4.2]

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
theorem forward (ht : T ∈ classical.canonical) (hr : PhysicalRows)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : Next T a p) (hn' : Next T p q) :
    Usable p q (Outer.intervalMean classical T a p) (Outer.intervalMean classical T p q) :=
  fun h => ⟨a,hr T ht a p q h ha hp hq hn hn'⟩

theorem backward (ht : T ∈ classical.canonical) (hr : PhysicalRows)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : Next T a p) (hn' : Next T p q) :
    Usable (-p) (-a) (-Outer.intervalMean classical T p q) (-Outer.intervalMean classical T a p) := by
  intro hl
  obtain ⟨hv,he⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hv he,neg_neg]
  have h := hr _ hv _ _ _ hl (hj _ hq) (hj _ hp) (hj _ ha)
    (next_reflected ht hn') (next_reflected ht hn)
  rw [rankFifth,mean_flip ht,mean_flip ht] at h
  exact ⟨-q,h⟩

theorem short (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) :
    Moving.Short (Moving.Trial.delta12 θ (initialCuts θ (grid ht θ))) := by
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
  have hr1 : Usable (c 8) (c 9) (M (θ) (c 8)) (M (c 8) (c 9)) := by
    rw [←en]
    exact forward ht hr (hj 7 (by decide) (by decide))
      (hj 8 (by decide) (by decide)) (hj 9 (by decide) (by decide))
      (hn 7 (by decide) (by decide)) (hn 8 (by decide) (by decide))
  have hr2 : Usable (c 9) (c 10) (M (c 8) (c 9)) (M (c 9) (c 10)) := by
    exact forward ht hr (hj 8 (by decide) (by decide))
      (hj 9 (by decide) (by decide)) (hj 10 (by decide) (by decide))
      (hn 8 (by decide) (by decide)) (hn 9 (by decide) (by decide))
  have hr3 : Usable (c 10) (c 11) (M (c 9) (c 10)) (M (c 10) (c 11)) := by
    exact forward ht hr (hj 9 (by decide) (by decide))
      (hj 10 (by decide) (by decide)) (hj 11 (by decide) (by decide))
      (hn 9 (by decide) (by decide)) (hn 10 (by decide) (by decide))
  have hr4 : Usable (c 11) (c 12) (M (c 10) (c 11)) (M (c 11) (c 12)) := by
    exact forward ht hr (hj 10 (by decide) (by decide))
      (hj 11 (by decide) (by decide)) (hj 12 (by decide) (by decide))
      (hn 10 (by decide) (by decide)) (hn 11 (by decide) (by decide))
  obtain ⟨hl,hu,hb,hf⟩ := initial_rows h₀ he hp hl1
  have hL := left_estimates he hb hl hl1 hl2 hl3 hl4
  have hR := right_estimates he hf hu hr1 hr2 hr3 hr4
  simp only [neg_neg] at hL
  intro i
  fin_cases i
  · exact hL.2.2.2.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hL.2.2.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hL.2.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hL.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hR.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hR.2.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hR.2.2.1.trans (by norm_num [Outer.Rows.Twelve.velocity])
  · exact hR.2.2.2.trans (by norm_num [Outer.Rows.Twelve.velocity])

theorem sides_iff (hr : PhysicalRows) : SidesOnly ↔ FirstSides := by
  constructor
  · exact fun h T ht θ ho _ => ⟨short ht ho hr,h T ht θ ho⟩
  exact fun h T ht θ ho => (h T ht θ ho (Read.nearest_phase ht ho hr)).2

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
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}
theorem left_means {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1842 - 0.9846*θ ≤ m0 ∧ m0 ≤ 3.3286 - 0.9931*θ)
    (hx : p1 ∈ Icc (3.1:ℝ) 6.74)
    (hw : p1-(-θ) ≤ 8.35)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) :
    TraceBand (-θ) p1 m0 (-Outer.Arc.value 5 (Outer.Arc.argument θ)) ∧
    TraceBand p1 p2 m1 (-Outer.Arc.value 4 (Outer.Arc.argument θ)) ∧
    TraceBand p2 p3 m2 (-Outer.Arc.value 3 (Outer.Arc.argument θ)) ∧
    TraceBand p3 p4 m3 (-Outer.Arc.value 2 (Outer.Arc.argument θ)) ∧
    p4 ∈ Icc (23.65:ℝ) 28.40 := by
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
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hc0 := abs_le.mp (nominal_mean 5 (-32708) 993 25 ht (by decide +kernel))
    push_cast at hc0
    refine ⟨hw,?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,hc0.1]
    · right;linarith only [ht.1,ht.2,h0.1,hc0.1]
    linarith only [ht.1,ht.2,h0.2,hc0.2]
  · have hc1 := abs_le.mp (nominal_mean 4 (-99044) 1014 56 ht (by decide +kernel))
    push_cast at hc1
    refine ⟨by linarith only [w1.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,hc1.1]
    · right;linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,hc1.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,hc1.2]
  · have hc2 := abs_le.mp (nominal_mean 3 (-167943) 1059 87 ht (by decide +kernel))
    push_cast at hc2
    refine ⟨by linarith only [w2.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,hc2.1]
    · left;linarith only [hx.1,w1.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,hc2.2]
  · have hc3 := abs_le.mp (nominal_mean 2 (-240817) 1124 108 ht (by decide +kernel))
    push_cast at hc3
    refine ⟨by linarith only [w3.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,hc3.1]
    · left;linarith only [hx.1,w1.1,w2.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,hc3.2]
  exact ⟨by linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1],
    by linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,d4.2]⟩

theorem right_means {p1 p2 p3 p4 p5 m0 m1 m2 m3 m4 : ℝ}
    (ht : θ ∈ Icc (0:ℝ) 3.348) (h0 : 3.1999 + θ ≤ m0 ∧ m0 ≤ 3.311 + 0.9926*θ)
    (hx : p1 ∈ Icc (6.49:ℝ) 10.12)
    (hw : p1-θ ≤ 8.35)
    (h1 : Usable p1 p2 m0 m1)
    (h2 : Usable p2 p3 m1 m2)
    (h3 : Usable p3 p4 m2 m3)
    (h4 : Usable p4 p5 m3 m4) :
    TraceBand θ p1 m0 (Outer.Arc.value 6 (Outer.Arc.argument θ)) ∧
    TraceBand p1 p2 m1 (Outer.Arc.value 7 (Outer.Arc.argument θ)) ∧
    TraceBand p2 p3 m2 (Outer.Arc.value 8 (Outer.Arc.argument θ)) ∧
    TraceBand p3 p4 m3 (Outer.Arc.value 9 (Outer.Arc.argument θ)) ∧
    p4 ∈ Icc (27.55:ℝ) 32.47 ∧ (|θ-phase| ≤ 0.12 → 31.37 ≤ p4) := by
  obtain ⟨w1,d1,g1⟩ := h1.read r1 (by simp [bands]) (by decide) (by
    norm_num [r1]
    constructor <;> linarith only [hx.1,hx.2])
  norm_num [r1] at w1 d1 g1
  obtain ⟨w2,d2,g2⟩ := h2.read r2 (by simp [bands]) (by decide) (by
    norm_num [r2]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2])
  norm_num [r2] at w2 d2 g2
  obtain ⟨w3,d3,g3⟩ := h3.read r3 (by simp [bands]) (by decide) (by
    norm_num [r3]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2])
  norm_num [r3] at w3 d3 g3
  obtain ⟨w4,d4,g4⟩ := h4.read r4 (by simp [bands]) (by decide) (by
    norm_num [r4]
    constructor <;> linarith only [hx.1,hx.2,w1.1,w1.2,w2.1,w2.2,w3.1,w3.2])
  norm_num [r4] at w4 d4 g4
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hc0 := abs_le.mp (nominal_mean 6 (32717) 1000 25 ht (by decide +kernel))
    push_cast at hc0
    refine ⟨hw,?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,hc0.2]
    · right;linarith only [ht.1,ht.2,h0.1,hc0.2]
    linarith only [ht.1,ht.2,h0.2,hc0.1]
  · have hc1 := abs_le.mp (nominal_mean 7 (99045) 1033 56 ht (by decide +kernel))
    push_cast at hc1
    refine ⟨by linarith only [w1.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,hc1.2]
    · right;linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,hc1.2]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,hc1.1]
  · have hc2 := abs_le.mp (nominal_mean 8 (167937) 1089 77 ht (by decide +kernel))
    push_cast at hc2
    refine ⟨by linarith only [w2.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,hc2.2]
    · left;linarith only [hx.1,w1.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,hc2.1]
  · have hc3 := abs_le.mp (nominal_mean 9 (240824) 1162 102 ht (by decide +kernel))
    push_cast at hc3
    refine ⟨by linarith only [w3.2],?_,?_,?_⟩
    · linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,hc3.2]
    · left;linarith only [hx.1,w1.1,w2.1]
    linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,hc3.1]
  refine ⟨⟨by linarith only [ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1],
    by linarith only [ht.1,ht.2,h0.2,d1.2,g1.2,d2.2,g2.2,d3.2,g3.2,d4.2]⟩,?_⟩
  intro hu
  have hb : 3.174 ≤ θ := by
    norm_num [phase,abs_le] at hu
    linarith only [hu.1]
  linarith only [hb,ht.1,ht.2,h0.1,d1.1,g1.1,d2.1,g2.1,d3.1,g3.1,d4.1]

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
variable {c : Fin 14 → ℝ}
theorem moment_range (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) : Means T θ (grid ht θ) ∧ Outside θ (grid ht θ) := by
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
  have hr1 : Usable (c 8) (c 9) (M (θ) (c 8)) (M (c 8) (c 9)) := by
    rw [←en]
    exact forward ht hr (hj 7 (by decide) (by decide))
      (hj 8 (by decide) (by decide)) (hj 9 (by decide) (by decide))
      (hn 7 (by decide) (by decide)) (hn 8 (by decide) (by decide))
  have hr2 : Usable (c 9) (c 10) (M (c 8) (c 9)) (M (c 9) (c 10)) := by
    exact forward ht hr (hj 8 (by decide) (by decide))
      (hj 9 (by decide) (by decide)) (hj 10 (by decide) (by decide))
      (hn 8 (by decide) (by decide)) (hn 9 (by decide) (by decide))
  have hr3 : Usable (c 10) (c 11) (M (c 9) (c 10)) (M (c 10) (c 11)) := by
    exact forward ht hr (hj 9 (by decide) (by decide))
      (hj 10 (by decide) (by decide)) (hj 11 (by decide) (by decide))
      (hn 9 (by decide) (by decide)) (hn 10 (by decide) (by decide))
  have hr4 : Usable (c 11) (c 12) (M (c 10) (c 11)) (M (c 11) (c 12)) := by
    exact forward ht hr (hj 10 (by decide) (by decide))
      (hj 11 (by decide) (by decide)) (hj 12 (by decide) (by decide))
      (hn 10 (by decide) (by decide)) (hn 11 (by decide) (by decide))
  obtain ⟨hl,hu,hb,hf⟩ := initial_rows h₀ he hp hl1
  have hlw : -c 6-(-θ) ≤ 8.35 := by
    have hv := (h₀.center he.2).2.2
    simp only [atCut,neg_neg] at hv
    linarith only [hv]
  have hrw : c 8-θ ≤ 8.35 := by
    have hv := (h₀.band post (by simp [bands]) (by
      norm_num [atCut,post]
      constructor <;> linarith only [he.1,he.2])).forward.2
    norm_num [atCut,post] at hv
    linarith only [hv]
  obtain ⟨u0,u1,u2,u3,h₁⟩ := left_means he hb hl hlw hl1 hl2 hl3 hl4
  obtain ⟨v0,v1,v2,v3,h₂,h₃⟩ := right_means he hf hu hrw hr1 hr2 hr3 hr4
  refine ⟨?_,h₁,h₂,h₃⟩
  intro i hi hj
  have heq : ∀ j : Fin 12, 2 ≤ j.val → j.val ≤ 9 →
      j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by decide +kernel
  rcases heq i hi hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact u3
  · exact u2
  · exact u1
  · change TraceBand (-c 7) (-c 6) (-M (c 6) (c 7)) _
    rw [en]
    exact u0
  · change TraceBand (c 7) (c 8) (M (c 7) (c 8)) _
    rw [en]
    exact v0
  · exact v1
  · exact v2
  exact v3

theorem far_switch (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hr : PhysicalRows) : 34.5 < grid ht θ 12 := by
  let c := grid ht θ
  have hs := (moment_range ht ho hr).2.outgoing
  change c 11 ∈ Icc (27.55:ℝ) 32.47 at hs
  have hx : Next T (c 11) (c 12) := consecutive ht θ 11 (by decide) (by decide)
  have hl : Next T (c 10) (c 11) := consecutive ht θ 10 (by decide) (by decide)
  have hp : c 11 ∈ jumps T := grid_jump ht ho 11 (by decide) (by decide)
  have hq : c 12 ∈ jumps T := grid_jump ht ho 12 (by decide) (by decide)
  have h := hr T ht (c 10) (c 11) (c 12)
    ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
    (grid_jump ht ho 10 (by decide) (by decide)) hp hq hl hx
  obtain ⟨h₁,_,_,h₂⟩ := h.bounds.long
    (show c 11 ∈ Icc (23.5:ℝ) 34.5 from ⟨by linarith only [hs.1],by linarith only [hs.2]⟩)
  have hc : 3.47 < Outer.intervalMean classical T (c 11) (c 12)-c 11 := h₁
  by_contra! hu
  change c 12 ≤ 34.5 at hu
  have hw : 5.6 < c 12-c 11 := h₂
  obtain ⟨hj,hn⟩ := rightN_spec ht (c 12)
  have h' := (hr T ht (c 11) (c 12) (rightN ht (c 12))
    ⟨by linarith only [hw,hs.1],hu⟩ hp hq hj hx hn).bounds
  obtain ⟨h₃,_,h₄,_,_,_,_,_⟩ := h'.s6 (show c 12 ∈ Icc (30:ℝ) 34.5 from
    ⟨by linarith only [hw,hs.1],hu⟩)
  simp only [rankFifth,atCut] at h₃ h₄
  linarith only [hs.1,hc,h₃,h₄,hu]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel.Read
end
end
end

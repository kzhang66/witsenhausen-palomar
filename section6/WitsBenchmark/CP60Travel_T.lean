/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP60Shifts_T
public import WitsBenchmark.CP59WideExtension_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open PacketEstimate Geo.OuterTrial.FineGate Adjacent.OneSided
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ p s q a b : ℝ}

/-- Local data on canonical policies only. -/
def Continuation := ∀ V ∈ classical.canonical, Passage classical V ∧
  MainAndOuter (R (classical.fit V)) V ∧ LaterOnly classical V

theorem completed (ht : T ∈ classical.canonical) (g : Continuation)
    (hb : b ∈ Icc (0:ℝ) 41) (hj : a ∈ jumps T) (hk : b ∈ jumps T) (hn : Next T a b) :
    Outer.Branch (pieceAt T b) a b := by
  obtain ⟨hf,hi,he⟩ := g T ht
  exact piece_branch ht hn (Stability.positive ht hf hi he hb hj hk hn)

structure Live (T : ℝ → ℝ) (s q : ℝ) : Prop where
  branch : Outer.Branch (pieceAt T q) s q
  risk : ∀ {x}, x ∈ Icc s q → R (classical.fit T) (pieceAt T q x) < 0.283

/-- The successor need not lie below 41. Its incoming center provides the
    6.21 bound, whereas the preceding step gives the true trace cost. -/
theorem outgoing (ht : T ∈ classical.canonical) (g : Continuation)
    (hs : s ∈ Icc (23.5:ℝ) 32.56) (hp : p ∈ jumps T) (hj : s ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T p s) (hn' : MatrixProof.Next T s q) :
    Live T s q ∧ T s-s ∈ Ico (1.9:ℝ) 5.85 ∧ R (classical.fit T) (T s) < 0.22 ∧
    q - Outer.intervalMean classical T s q ≤ 6.21 := by
  obtain ⟨hf,_,he⟩ := g T ht
  obtain ⟨hb,hr,_⟩ := outward_arc ht hf he
    ⟨by linarith only [hs.1],by linarith only [hs.2]⟩ hj hq hn'
  obtain ⟨_,_,b,_,r,_,_,hr',_,_,hen,hw,hi,⟨_,_,_,H,hv⟩,_⟩ := hf
  have hx : b < s := by linarith only [hw.2,hs.1]
  have hu : 6.45 ≤ r := by linarith only [hr'.start.1,hen.1.1]
  obtain ⟨u,d,y,_,_,_,hprev,hy⟩ := positioned_step ht H hi hu hv hx
    (by linarith only [hs.2]) hp hj hn
  refine ⟨⟨hb,fun hx => hr _ hx⟩,?_,?_,?_⟩
  · rw [hy];exact hprev.displacement
  · rw [hy];exact hprev.nextRisk
  obtain ⟨a,v,z,_,hi',hs'⟩ := after_position H hv ht hj hx (by linarith only [hs.2])
  have hq' := following_cut ht hi' hs' hq hn'
  have hm := mean_ge_start hn'.1 hb
  rw [piece_mean,piece_inner hn'.1] at hm
  linarith only [hq',hm,hi'.offset.2,hs'.advance.2]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
end
section
-- WarmComplete.lean
section
/-! Passing from oriented moments to the pointwise comparison on
complete cells. The quantitative tests below 19.70 are kept explicit.
Higher cells already follow from the continuation theorem. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}


def Uniform (T : ℝ → ℝ) (a b A : ℝ) :=
  (∀ x ∈ Ioo a b, |T x-A| ≤ 0.57) ∧ Outer.Rows.Diameter (T '' Ioo a b) 0.42

variable {A : ℝ}

theorem control (ht : T ∈ classical.canonical) (g : Continuation)
    (hb : b ∈ Icc (0:ℝ) 41) (hj : a ∈ jumps T) (hk : b ∈ jumps T) (hn : Next T a b)
    (hm : TraceBand a b (Outer.intervalMean classical T a b) A) :
    Uniform T a b A := by
  have hf := completed ht g hb hj hk hn
  have hm' : TraceBand a b (Outer.intervalMean classical (pieceAt T b) a b) A := by
    rw [piece_mean];exact hm
  constructor
  · intro x hx
    rw [←piece_inner (T:=T) hx.2]
    exact hm'.values hn.1 hf (Ioo_subset_Icc_self hx)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [←piece_inner (T:=T) hx.2,←piece_inner (T:=T) hy.2]
  exact hm.diameter hf (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)

theorem reversed (ht : T ∈ classical.canonical) (g : Continuation)
    (ha : -a ∈ Icc (0:ℝ) 41) (hj : a ∈ jumps T) (hk : b ∈ jumps T) (hn : Next T a b)
    (hm : TraceBand (-b) (-a) (-Outer.intervalMean classical T a b) (-A)) :
    Uniform T a b A := by
  obtain ⟨hv,he⟩ := side_valid ht false
  have hj' (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hv he,neg_neg]
  have hn' := next_reflected ht hn
  rw [←mean_flip ht] at hm
  obtain ⟨hx,hdiam⟩ := control hv g ha (hj' _ hk) (hj' _ hj) hn' hm
  have step {x : ℝ} (hz : x ∈ Ioo a b) : -x ∈ Ioo (-b) (-a) :=
    ⟨neg_lt_neg hz.2,neg_lt_neg hz.1⟩
  have eq {x : ℝ} (hz : x ∈ Ioo a b) : sideLaw false T (-x) = -T x := by
    have hs := side_eq ht false (hn'.2 _ (step hz))
    change -T (- -x) = _ at hs
    rw [neg_neg] at hs
    exact hs.symm
  constructor
  · intro x hz
    have hf := hx _ (step hz)
    rwa [eq hz,neg_sub_neg,abs_sub_comm] at hf
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hh := hdiam _ ⟨-y,step hy,eq hy⟩ _ ⟨-x,step hx,eq hx⟩
  rwa [neg_sub_neg] at hh

theorem Uniform.transfers {S : ℝ → ℝ} (hu : Uniform T a b A)
    (hs : EqOn S T (Ioo a b)) :
    Outer.Rows.Core (Outer.Rows.cellLaw classical a b) S A := by
  refine ⟨?_,T '' Ioo a b,hu.2,?_⟩
  · filter_upwards [Outer.Rows.cell_ae classical a b] with x hx
    rw [hs hx]
    exact hu.1 x hx
  filter_upwards [Outer.Rows.cell_ae classical a b] with x hx
  exact ⟨x,hx,(hs hx).symm⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end
-- WarmOutray.lean
section
/-! Construction data for the two penultimate rays. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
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

structure Outray (T : ℝ → ℝ) (p s q : ℝ) : Prop where
  place : s ∈ Icc (23.5:ℝ) 32.47
  left : MatrixProof.Next T p s
  right : MatrixProof.Next T s q
  length : s-p ≤ 8.35
  span : q-s < 10.06
  prior : Outer.Branch (pieceAt T s) p s
  next : Live T s q
  gap : Outer.retainedLower s ≤ Outer.intervalMean classical (pieceAt T q) s q -
    Outer.intervalMean classical (pieceAt T s) p s
  offset : Outer.intervalMean classical (pieceAt T q) s q-s ∈ Icc (3.47:ℝ) 4.15

theorem Outray.incident (h : Outray T p s q) :
    6.78 < T s-leftSignal T s ∧ T s ≤ s+4.15 := by
  have hg : Outer.Branch (pieceAt T q) s q := h.next.branch
  have hh := (Outer.branch_incident h.left.1 h.right.1 h.length h.prior hg
    (Outer.retained12 h.gap) h.offset.2).gap12 rfl h.place.1
  rwa [piece_right,piece_inner h.right.1] at hh

theorem Outray.trace (h : Outray T p s q) (hz : z ∈ Icc s q) (hw : z-s ≤ 9.1) :
    s+3 ≤ pieceAt T q z ∧ pieceAt T q z ≤ s+4.57 ∧
    pieceAt T q z-pieceAt T q s ≤ 0.42 ∧ R (classical.fit T) (pieceAt T q z) ≤ 0.283 := by
  have hg : Outer.Branch (pieceAt T q) s q := h.next.branch
  have hm := mean_le_end h.right.1 hg
  have hl := hg.difference hz.1 le_rfl hz.2
  have hu := hg.difference le_rfl hz.2 hz.1
  have hb := mean_ge_start h.right.1 hg
  exact ⟨by linarith only [hm,h.offset.1,hl.2,h.span,hz.1],
    by linarith only [hb,h.offset.2,hw,hu.2],
    by linarith only [hw,hu.2],(h.next.risk hz).le⟩

theorem Outray.select {S : ℝ → ℝ} (h : Outray T p s q)
    (hu : Uniform T p s A) (hz : z ∈ Icc s q) (hb : z ≤ b) (hw : b-s ≤ 9.1)
    (ho : EqOn S T (Ioo p s))
    (hf : ∀ x ∈ Ioo s b, S x = pieceAt T q (min x z)) :
    ∃ u : Outer.Rows.Ray classical S p s b A, u.g u.z=pieceAt T q z := by
  refine ⟨⟨pieceAt T s,pieceAt T q,q,z,h.left.1,h.right.1,h.length,hz,hb,
    h.prior,h.next.branch,h.gap,h.offset.2,?_,(h.trace hz (by linarith only [hb,hw])).2.2.1,
    ?_,hf⟩,rfl⟩
  · intro x hx
    rw [ho hx]
    exact hu.1 x hx
  intro x hx
  exact (ho hx).trans (piece_inner hx.2).symm

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end


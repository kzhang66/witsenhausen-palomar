/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP60Travel_T
public import WitsBenchmark.V14OuterGapCrossC8_M

@[expose] public section

-- V14OuterE22ZArc c537a6e5a819318af4c01d6099db88e9452b7ba73cd6f8b21b4cde1951fef46a
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
variable {p : Parameters} {C : List ℤ} {z m : ℤ} {θ t : ℝ}
def c₂ (C : List ℤ) := C.tail.tail.headD 0
def gradient (C : List ℤ) (z : ℤ) := c1 C+4*z*c₂ C
def affine (m z : ℤ) (C : List ℤ) : Bool :=
  C.tail.tail.tail.length+3 ≤ phaseA.depth+1 &&
  0 ≤ c₂ C &&
  m*(phaseA.scale:ℤ)*scale + 10000*(summed phaseA Int.natAbs 3 C.tail.tail.tail:ℤ) <
    (10000*(c0 C-3*c₂ C) + min (-10000*gradient C z) (10325*gradient C z))*(phaseA.scale:ℤ)

theorem arc_interval (hθ : 0 ≤ θ) (he : θ ≤ 3.348) :
    Arc.argument θ ∈ Icc (-1:ℝ) 1.0325 := by
  unfold Arc.argument
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ (by norm_num)]
  linarith

theorem arc_axis (hx : t ∈ Icc (-1:ℝ) 1.0325) :
    |t| ≤ phaseA.value ∧ |t| ≤ (10325:ℕ)/(10000:ℝ) := by
  constructor <;> rw [abs_le] <;> norm_num [phaseA,Axis.value] <;>
    constructor <;> linarith only [hx.1,hx.2]

theorem second_form (C : List ℤ) (t : ℝ) :
    curve C t = ordinate (c0 C)+t*ordinate (c1 C) + (2*t^2-1)*ordinate (c₂ C) +
      evaluate t ordinate 3 C.tail.tail.tail := by
  rw [curve_split]
  unfold c₂
  generalize C.tail.tail = L
  cases L <;> simp [evaluate,cheb,ordinate]
  ring

theorem lower_affine (hx : t ∈ Icc (-1:ℝ) 1.0325) (hz : z=1 ∨ z= -1)
    (hc : affine m z C = true) : (m:ℝ)/10000 < curve C t := by
  simp only [affine,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hn,hc⟩,hi⟩ := hc
  have hp : 0 < (phaseA.scale:ℝ) := by unfold Axis.scale phaseA;positivity
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hb := (abs_le.mp (evaluate_bound (by decide)
    (by norm_num [phaseA,Axis.value]) (arc_axis hx).1 (fun c _ => ordinate_le c) hn)).1
  have hh : (↑(min (-10000*gradient C z) (10325*gradient C z)):ℝ) ≤ 10000*t*gradient C z := by
    rcases le_total 0 (gradient C z:ℝ) with h|h
    · refine le_trans ((Int.cast_le (R:=ℝ)).mpr (min_le_left _ _)) ?_
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hx.1 h]
    refine le_trans ((Int.cast_le (R:=ℝ)).mpr (min_le_right _ _)) ?_
    push_cast
    linarith only [mul_le_mul_of_nonpos_right hx.2 h]
  have hv := (Int.cast_lt (R:=ℝ)).mpr hi
  push_cast at hv hh
  have ht : 2*(t-z)^2 * c₂ C * phaseA.scale ≥ 0 :=
    mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast hc)) hp.le
  have hm : (m:ℝ)*phaseA.scale*scale <
      10000*((c0 C:ℝ)+t*c1 C+(2*t^2-1)*c₂ C)*phaseA.scale -
      10000*(summed phaseA Int.natAbs 3 C.tail.tail.tail:ℝ) := by
    have hu := mul_le_mul_of_nonneg_right hh hp.le
    unfold gradient at hu hv
    rcases hz with rfl|rfl <;> push_cast at hu hv ht <;> linarith only [hv,hu,ht]
  rw [second_form]
  refine lt_of_lt_of_le ?_ (add_le_add le_rfl hb)
  rw [ordinate,ordinate,ordinate,Nat.cast_mul]
  apply (mul_lt_mul_iff_of_pos_right (show (0:ℝ)<10000*phaseA.scale*scale by positivity)).mp
  convert hm using 1 <;> field_simp [hs.ne',hp.ne'] <;> ring

theorem arc_terminals (hx : t ∈ Icc (-1:ℝ) 1.0325) :
    31.89 < -Arc.location 1 t ∧ 36.08 < Arc.location 11 t ∧
    -Arc.location 2 t ∈ Ioo (24.08:ℝ) 32.04 ∧
    Arc.location 10 t ∈ Ioo (27.98:ℝ) 32.04 ∧
    -Arc.value 0 t ∈ Ioo (35.97:ℝ) 44.74 ∧ Arc.value 11 t ∈ Ioo (35.97:ℝ) 44.74 := by
  have f {m : ℤ} {C : List ℤ} (hc : affine m 1 (minus [] C) = true) :
      (m:ℝ)/10000 < -curve C t := by
    have hh := lower_affine hx (.inl rfl) hc
    rw [curve_minus,show curve [] t = 0 from rfl,zero_sub] at hh
    exact hh
  have g {m : ℤ} {C : List ℤ} (hc : affine m (-1) C = true) :=
    lower_affine hx (.inr rfl) hc
  have upper {m : ℤ} {C : List ℤ} (hc : Outer.lower phaseA 10325 m C = true) :=
    lower_curve (by decide) (by norm_num [phaseA,Axis.value]) (arc_axis hx).1 (arc_axis hx).2 hc
  have lo := f (m:=318900) (C:=Arc.cuts 1) (by decide +kernel)
  have hi := g (m:=360800) (C:=Arc.cuts 11) (by decide +kernel)
  have r₁ := f (m:=240800) (C:=Arc.cuts 2) (by decide +kernel)
  have r₂ := upper (m:=-320400) (C:=Arc.cuts 2) (by decide +kernel)
  have r₃ := g (m:=279800) (C:=Arc.cuts 10) (by decide +kernel)
  have r₄ := upper (m:=-320400) (C:=minus [] (Arc.cuts 10)) (by decide +kernel)
  have u₁ := f (m:=359700) (C:=Arc.constant 0) (by decide +kernel)
  have u₂ := upper (m:=-447400) (C:=Arc.constant 0) (by decide +kernel)
  have u₃ := g (m:=359700) (C:=Arc.constant 11) (by decide +kernel)
  have u₄ := upper (m:=-447400) (C:=minus [] (Arc.constant 11)) (by decide +kernel)
  rw [curve_minus,show curve [] t = 0 from rfl] at r₄ u₄
  push_cast at lo hi r₁ r₂ r₃ r₄ u₁ u₂ u₃ u₄
  unfold Arc.location Arc.value
  refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [lo,hi,r₁,r₂,r₃,r₄,u₁,u₂,u₃,u₄]
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZLoc12 f4b8a051a1300eb0f59410bcd10aa6c1e691f11d61894798147fc580444b6d68
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
variable {p : Parameters} {C : List ℤ} {a b r r₀ z θ t U v : ℝ}

theorem conservative_capture (hθ : |θ-phase| ≤ 0.12) (he : θ ≤ 3.348) :
    40.18 < Arc.location 11 (Arc.argument θ) ∧ 31.80 < Arc.location 10 (Arc.argument θ) ∧
    -Arc.location 1 (Arc.argument θ) < 32.13 := by
  have hl : 0.927 ≤ Arc.argument θ := by
    unfold Arc.argument
    unfold phase at hθ
    rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
    linarith only [(abs_le.mp hθ).1]
  have hu : Arc.argument θ ≤ 1.0374 := by
    unfold Arc.argument
    rw [sub_le_iff_le_add,div_le_iff₀ (by norm_num)]
    linarith only [he]
  have h₁ := lower_rising hl hu (C:=Arc.cuts 11) (m:=401800) (by decide +kernel)
  have h₂ := lower_rising hl hu (C:=Arc.cuts 10) (m:=318000) (by decide +kernel)
  have h₃ := lower_rising hl hu (C:=Arc.cuts 1) (m:=-321300) (by decide +kernel)
  push_cast at h₁ h₂ h₃
  unfold Arc.location
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

structure Spacing (r₀ b U : ℝ) : Prop where
  lower : 7.73 < b-r₀
  upper : b-r₀ < 8.67
  offset : U-b ∈ Ioo (3.9:ℝ) 4.6
  long : 11.80 < U-r₀

theorem spacing (ht : |t| ≤ phaseA.value) :
    Spacing (-Arc.location 2 t) (-Arc.location 1 t) (-Arc.value 0 t) ∧
    Spacing (Arc.location 10 t) (Arc.location 11 t) (Arc.value 11 t) := by
  have l₁ := lower12 (C:=Arc.cuts 2) (D:=Arc.cuts 1) (m:=77300) ht (by decide +kernel)
  have l₂ := lower12 (C:=Arc.cuts 1) (D:=Arc.cuts 2) (m:=-86700) ht (by decide +kernel)
  have l₃ := lower12 (C:=Arc.cuts 1) (D:=Arc.constant 0) (m:=39000) ht (by decide +kernel)
  have l₄ := lower12 (C:=Arc.constant 0) (D:=Arc.cuts 1) (m:=-46000) ht (by decide +kernel)
  have l₅ := lower12 (C:=Arc.cuts 2) (D:=Arc.constant 0) (m:=118000) ht (by decide +kernel)
  have r₁ := lower12 (C:=Arc.cuts 11) (D:=Arc.cuts 10) (m:=77300) ht (by decide +kernel)
  have r₂ := lower12 (C:=Arc.cuts 10) (D:=Arc.cuts 11) (m:=-86700) ht (by decide +kernel)
  have r₃ := lower12 (C:=Arc.constant 11) (D:=Arc.cuts 11) (m:=39000) ht (by decide +kernel)
  have r₄ := lower12 (C:=Arc.cuts 11) (D:=Arc.constant 11) (m:=-46000) ht (by decide +kernel)
  have r₅ := lower12 (C:=Arc.constant 11) (D:=Arc.cuts 10) (m:=118000) ht (by decide +kernel)
  push_cast at l₁ l₂ l₃ l₄ l₅ r₁ r₂ r₃ r₄ r₅
  unfold Arc.location Arc.value
  constructor
  · refine ⟨?_,?_,⟨?_,?_⟩,?_⟩ <;> linarith only [l₁,l₂,l₃,l₄,l₅]
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩ <;> linarith only [r₁,r₂,r₃,r₄,r₅]

theorem cleared (hs : Spacing r₀ b U) (hr : |r-r₀| ≤ 0.43)
    (hv : r ≤ 32.47) (ha : a-r ∈ Icc (3:ℝ) 4.57) :
    let z := min (b-0.67) 34.5
    b-r ∈ Ioo (7.3:ℝ) 9.1 ∧ U-a ∈ Ioo (6.8:ℝ) 11 ∧
    r < z ∧ z ≤ b ∧ |z-a| ≤ b-a ∧ z ≤ min (b-0.46) 34.5 := by
  intro z
  have hh : b-r ∈ Ioo (7.3:ℝ) 9.1 :=
    ⟨by linarith only [hs.lower,(abs_le.mp hr).2],
      by linarith only [hs.upper,(abs_le.mp hr).1]⟩
  have hz : z ≤ b := (min_le_left _ _).trans (by linarith)
  refine ⟨hh,⟨?_,?_⟩,lt_min ?_ ?_,hz,abs_le.mpr ⟨?_,?_⟩,min_le_min ?_ le_rfl⟩
  · linarith only [hs.long,ha.2,(abs_le.mp hr).2]
  · linarith only [hh.2,ha.1,hs.offset.2]
  · linarith only [hh.1]
  · linarith only [hv]
  · have hm : 2*a-b ≤ z := le_min (by linarith only [ha.2,hh.1])
      (by linarith only [hv,ha.2,hh.1])
    linarith only [hm]
  · linarith only [hz]
  linarith

theorem secondary_placement (hθ : |θ-phase| ≤ 0.12) (he : θ ≤ 3.348)
    (hw : |v- -Arc.location 1 (Arc.argument θ)| ≤ 0.43)
    (hr : |r-Arc.location 10 (Arc.argument θ)| ≤ 0.43) :
    v ∈ Icc (31.46:ℝ) 32.56 ∧ 31.37 ≤ r ∧ 40.18 ≤ Arc.location 11 (Arc.argument θ) ∧
    min (Arc.location 11 (Arc.argument θ)-0.67) 34.5 = 34.5 := by
  have h₀ : 0 ≤ θ := by unfold phase at hθ;linarith only [(abs_le.mp hθ).1]
  obtain ⟨hh,hh',hu⟩ := conservative_capture hθ he
  have hl := (arc_terminals (arc_interval h₀ he)).1
  exact ⟨⟨by linarith only [hl,(abs_le.mp hw).1],by linarith only [hu,(abs_le.mp hw).2]⟩,
    by linarith only [hh',(abs_le.mp hr).1],hh.le,min_eq_right (by linarith only [hh])⟩

theorem dominance (hp : p.σ = 5) (hz : 0 ≤ z) (r : ℝ) :
    Q p (r+z)/Q p r ≤ Real.exp (-r*z/25) := by
  rw [div_le_iff₀ (Q_pos _ _)]
  apply (Gap.Cross.translation hp hz _).trans
  apply mul_le_mul_of_nonneg_right _ (Q_pos _ _).le
  apply Real.exp_le_exp.mpr
  unfold Gap.Cross.exponent
  linarith only [sq_nonneg z]
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

section
end
section
-- WarmFifthData.lean
section
/-! Bounds used for the left fifth switch. The last two query ranges
apply after the first cost comparison, with the third cut pinned down
by its own Gaussian displacement cost. -/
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

variable {s t v m n θ : ℝ}

def tail33 : Query := ⟨33000,34500,⟨8060000,8500000,995000,1250000,1,19999999,9000000,1,19999999⟩⟩
def tail32 : Query := ⟨31100,32800,⟨7940000,8215000,999000,1220000,1,19999999,9000000,1,19999999⟩⟩
def third17 : Query := ⟨16490,17130,⟨1,14999999,1,19999999,3380000,3504000,9000000,1,19999999⟩⟩
def fourth24 : Query := ⟨23650,24650,⟨7430000,7605000,1,19999999,1,19999999,9000000,1,19999999⟩⟩

def extra : List Query := [tail33,tail32,third17,fourth24]

theorem affine_cut (k : Fin 13) (i j e : ℤ) (ht : θ ∈ Icc (0:ℝ) 3.348)
    (hc : Outer.lower Outer.phaseA 10454 (-e) (Outer.minus (Outer.Arc.cuts k) (line i j)) = true ∧
      Outer.lower Outer.phaseA 10454 (-e) (Outer.minus (line i j) (Outer.Arc.cuts k)) = true) :
    |10000*Moving.Trial.short θ k-((i:ℝ)+10*j*θ)| ≤ e := by
  have he := Outer.phase_ellipse ht.1 (ht.2.trans (by norm_num))
  change |Outer.Arc.argument θ| ≤ _ at he
  have h₁ := Outer.lower12 he hc.1
  have h₂ := Outer.lower12 he hc.2
  rw [line_eq,Int.cast_neg] at h₁ h₂
  change |10000*Outer.curve (Outer.Arc.cuts k) (Outer.Arc.argument θ)-_| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmFifthCases.lean
section
/-! The first terminal cutoff and the sharper second-stage switch. -/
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

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmFifthActual.lean
section
/-! Quantitative consequence on the actual left ray. -/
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


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end

section
-- WarmHalfRay.lean
section
/-! Preparation of one filled half-line. The function defining the
receiver trial need not agree with the canonical law on a tie. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q s x y z r l θ U V A B : ℝ}


structure CompleteRay (T : ℝ → ℝ) (p s b A U : ℝ) : Prop where
  data : ∃ q : Ray classical T p s b A, q.Last12 U 44

structure Filled (T h : ℝ → ℝ) (p s b A U z a : ℝ) : Prop where
  start : s < z
  cutoff : z ≤ b
  level : a ∈ Icc (10:ℝ) U
  prepare : ∀ l V β, 10 ≤ l → V ∈ Icc l 45 → β ≤ 2.02 →
    Side T h (-l) a (-V) U a 6.8 12.5 11 91 2.02 β s z b 44
  bounds : ∀ {z₀ b₀ s₀}, z₀ ≤ z → b₀ ≤ b → s₀ ≤ s → Bounds a z b s U z₀ b₀ s₀
  ray : ∀ S, EqOn S (half T z a b U) (Ioi 0) → CompleteRay S p s b A U

theorem policy_side (ht : T ∈ classical.canonical) (k : Bool) :
    Remote.Policy classical (orient k T) (orient k (classical.fit T)) := by
  cases k
  · exact Remote.reflect_policy (Remote.canonical_policy ht)
  exact Remote.canonical_policy ht

theorem Outray.filled (ht : T ∈ classical.canonical) {k : Bool}
    (h : Outray (sideLaw k T) p s q)
    (hu : Uniform (sideLaw k T) p s A)
    (hs : 23.65 ≤ s) (hspacing : Spacing r b U) (hr : |s-r| ≤ 0.43)
    (hb : U ∈ Ioo (35.97:ℝ) 44.74)
    (he : min (b-0.67) 34.5 < q) :
    ∃ a, Filled (orient k T) (orient k (classical.fit T)) p s b A U (min (b-0.67) 34.5) a := by
  let V := sideLaw k T
  let z := min (b-0.67) 34.5
  let a := pieceAt V q z
  have hv : V ∈ classical.canonical := (side_valid ht k).1
  have hspan : b-s ≤ 9.1 := by linarith only [hspacing.upper,(abs_le.mp hr).1]
  have hstart : s < z :=
    lt_min (by linarith only [hspacing.lower,(abs_le.mp hr).2]) (by linarith only [h.place.2])
  have hcut : z ≤ b := (min_le_left _ _).trans (by linarith)
  have ha : a = V z := piece_inner he
  have hd := h.trace (show z ∈ Icc s q from ⟨hstart.le,he.le⟩) (by linarith only [hspan,hcut])
  have hl : s+3 ≤ a := hd.1
  have hh : a ≤ s+4.57 := hd.2.1
  have hm : a-s ∈ Icc (3:ℝ) 4.57 := ⟨by linarith only [hl],by linarith only [hh]⟩
  obtain ⟨_,hoff,_,_,hlen,_⟩ := cleared hspacing hr h.place.2 hm
  have hrisk : R (orient k (classical.fit T)) a ≤ 0.283 := by
    rw [←side_fit ht k]
    exact hd.2.2.2
  have hoa : Opt (classical.k^2) (R (orient k (classical.fit T))) z a := by
    rw [ha,←side_fit ht k]
    exact (Remote.canonical_policy hv).opt _
  have hor : Opt (classical.k^2) (R (orient k (classical.fit T))) s (leftSignal V s) := by
    rw [←side_fit ht k]
    exact V13.Expansion.left_opt hv s
  have hgap : 6.78 ≤ a-leftSignal V s := by
    have hw : 0 ≤ pieceAt V q z-pieceAt V q s :=
      (h.next.branch.difference le_rfl he.le hstart.le).1
    rw [piece_inner h.right.1] at hw
    have hg : 6.78 < V s-leftSignal V s := h.incident.1
    change 0 ≤ a-V s at hw
    linarith only [hw,hg]
  have hU : U ∈ Icc (35.97:ℝ) 44.74 := Ioo_subset_Icc_self hb
  refine ⟨a,hstart,hcut,⟨by linarith only [hl,hs],by linarith only [hoff.1]⟩,
    fun _ _ _ h₁ h₂ h₃ => prepare12 (policy_side ht k) rfl hoa hor hrisk hs hstart.le hcut
      h₁ h₂ hlen hgap hU (Ioo_subset_Icc_self hoff) h₃,?_,?_⟩
  · exact fun h₁ h₂ h₃ => ⟨h₁,h₂,h₃,hl,hspan,hU,Ioo_subset_Icc_self hspacing.offset⟩
  intro S hS
  have hp : 0 < p := by linarith only [hs,h.length]
  have ho : EqOn S V (Ioo p s) := by
    intro x hx
    rw [hS (hp.trans hx.1 : 0 < x),half,if_pos (hx.2.le.trans (hstart.le.trans hcut)),
      keptValue,if_pos (hx.2.le.trans hstart.le)]
    exact side_eq ht k (h.left.2 _ hx)
  have hf (x : ℝ) (hx : x ∈ Ioo s b) : S x = pieceAt V q (min x z) := by
    have hx' : 0 < x := hp.trans (h.left.1.trans hx.1)
    rw [hS hx',half,if_pos hx.2.le,keptValue]
    by_cases hxz : x ≤ z
    · have hxq : x < q := hxz.trans_lt he
      rw [if_pos hxz,min_eq_left hxz,piece_inner hxq]
      exact side_eq ht k (h.right.2 _ ⟨hx.1,hxq⟩)
    rw [if_neg hxz,min_eq_right (le_of_not_ge hxz)]
  obtain ⟨v,_⟩ := h.select hu ⟨hstart.le,he.le⟩ hcut hspan ho hf
  refine ⟨v,Or.inl ?_⟩
  intro x hx
  have hx' : 0 < x := hp.trans (h.left.1.trans (hstart.trans (hcut.trans_lt hx.1)))
  rw [hS hx',half,if_neg (not_le.mpr hx.1)]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmShores.lean
section
/-! Both actual rays meet the hypotheses for filling the two terminal
cells. No assumptions are made about symmetry of the original law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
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

def coast (θ : ℝ) (i : Fin 12) := Outer.Arc.value i (Outer.Arc.argument θ)
def east (θ : ℝ) := Moving.Trial.short θ 11
def west (θ : ℝ) := -Moving.Trial.short θ 1
def stopWest (θ : ℝ) := min (west θ-0.67) 34.5

def EastReady (T : ℝ → ℝ) (c : Fin 14 → ℝ) (θ a : ℝ) :=
  Filled T (classical.fit T) (c 10) (c 11) (east θ) (coast θ 9) (coast θ 11) 34.5 a
def WestReady (T : ℝ → ℝ) (c : Fin 14 → ℝ) (θ a : ℝ) :=
  Filled (flipLaw T) (flipLaw (classical.fit T)) (-c 4) (-c 3) (west θ)
    (-coast θ 2) (-coast θ 0) (stopWest θ) a

theorem uniform_by_branch (hn : MatrixProof.Next T a b)
    (hf : Outer.Branch (pieceAt T b) a b)
    (hm : TraceBand a b (Outer.intervalMean classical T a b) A) :
    Uniform T a b A := by
  have hm' : TraceBand a b (Outer.intervalMean classical (pieceAt T b) a b) A := by
    rw [piece_mean];exact hm
  constructor
  · intro x hx
    rw [←piece_inner (T:=T) hx.2]
    exact hm'.values hn.1 hf (Ioo_subset_Icc_self hx)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [←piece_inner (T:=T) hx.2,←piece_inner (T:=T) hy.2]
  exact hm.diameter hf (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end

section
-- WarmStripTest.lean
section
/-! The two adjacent actual policies supply both one-sided traces of
the reflected switch and the 4.2 units of regularity needed beyond it. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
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

theorem restricted {f : ℝ → ℝ} (h : Outer.Branch f p q) (hp : p ≤ a) (hq : b ≤ q) :
    Outer.Branch f a b :=
  ⟨h.continuous.mono (Icc_subset_Icc hp hq),fun i hi => h.derivs i (Ioo_subset_Ioo hp hq hi)⟩

structure StripData (T : ℝ → ℝ) (s w q b : ℝ) : Prop where
  strip : Strip classical (flipLaw T) (flipLaw (classical.fit T))
    (pieceAt (sideLaw false T) w) (pieceAt (sideLaw false T) q) w b
  span : w-s ≤ 8.35
  jump : 7.35 ≤ pieceAt (sideLaw false T) q w-pieceAt (sideLaw false T) w w
  last : pieceAt (sideLaw false T) q w ∈ Icc (10:ℝ) 45

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmPastRay.lean
section
/-! The canonical right-continuous representative after reflection
uses the opposite side of a tie. At the single cutoff itself the
original reflected trial uses precisely the left trace. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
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

theorem ray_past (ht : T ∈ classical.canonical)
    (h : Outray (sideLaw false T) p s w) (hu : Uniform (sideLaw false T) p s A)
    (hd : StripData T s w q b) (hs : s ≤ 28.40)
    {S : ℝ → ℝ}
    (hS : EqOn S (past (flipLaw T) w b (pieceAt (sideLaw false T) w w)
      (pieceAt (sideLaw false T) q w)) (Ioi 0)) :
    CompleteRay S p s b A U := by
  let V := sideLaw false T
  obtain ⟨hv,he⟩ := side_valid ht false
  have hp : 0 < p := by linarith only [h.place.1,h.length]
  have hw : s < w := h.right.1
  have hb : s < b := by linarith only [hd.strip.edge,hs]
  have hwb : b-s ≤ 9.1 := by
    linarith only [(abs_le.mp hd.strip.shift).1,hd.span]
  have hf : EqOn S V (Ioo p s) := by
    intro x hx
    rw [hS (hp.trans hx.1 : 0 < x),past,if_pos (hx.2.le.trans hb.le),
      keptValue,if_pos (hx.2.le.trans hw.le)]
    exact side_eq ht false (h.left.2 _ hx)
  have hn (x : ℝ) (hx : x ∈ Ioo s b) : S x = pieceAt V w (min x (min w b)) := by
    have hx' : 0 < x := hp.trans (h.left.1.trans hx.1)
    rw [hS hx',past,if_pos hx.2.le,keptValue,←min_assoc,min_eq_left ((min_le_left x w).trans hx.2.le)]
    rcases lt_trichotomy x w with h'|h'|h'
    · rw [if_pos h'.le,min_eq_left h'.le,piece_inner h']
      exact side_eq ht false (h.right.2 _ ⟨hx.1,h'⟩)
    · subst x
      rw [if_pos le_rfl,min_self,piece_right]
      exact (reflected_left ht hv he w).symm
    rw [if_neg (not_le.mpr h'),min_eq_right h'.le]
  obtain ⟨v,hv'⟩ := h.select hu ⟨le_min hw.le hb.le,min_le_left w b⟩ (min_le_right w b) hwb hf hn
  have hn' (x : ℝ) (hx : x ∈ Ioo b 44) : S x = pieceAt V q w := by
    have hx' := hp.trans (h.left.1.trans (hb.trans hx.1))
    rw [hS hx',past,if_neg (not_le.mpr hx.1)]
  refine ⟨v,Or.inr ⟨?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hn' x hx,hn' y hy,sub_self]
    norm_num
  intro x hx
  rw [hn' x hx,hv']
  have hg : Outer.Branch (pieceAt V w) s w := h.next.branch
  have hh := (hg.difference (le_min hw.le hb.le) le_rfl (min_le_left w b)).1
  have hgap : 7.35 ≤ pieceAt V q w-pieceAt V w w := hd.jump
  linarith only [hh,hgap]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end
-- WarmEligibility.lean
section
/-! Transfer the six central cells and the two rays to an eligible
twelve-cell signal. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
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

def firstTrial (T : ℝ → ℝ) (θ u l : ℝ) :=
  both T 34.5 u (east θ) (coast θ 11) (stopWest θ) l (west θ) (-coast θ 0)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmFirstFill.lean
section
/-! The concrete first trial supplies both the radius bounds and the
competitor cost. The latter will be used to localize the third cut
before setting up the second trial. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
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

structure FirstFill (T : ℝ → ℝ) (c : Fin 14 → ℝ) (θ u l : ℝ) : Prop where
  right : Side T (classical.fit T) (-l) u (-(-coast θ 0)) (coast θ 11)
    u 6.8 12.5 11 91 2.02 2.02 (c 11) 34.5 (east θ) 44
  left : Side (flipLaw T) (flipLaw (classical.fit T)) (-u) l (-(coast θ 11)) (-coast θ 0)
    l 6.8 12.5 11 91 2.02 2.02 (-c 3) (stopWest θ) (west θ) 44
  boundsR : Bounds u 34.5 (east θ) (c 11) (coast θ 11) 34.5 36.08 27.55
  boundsL : Bounds l (stopWest θ) (west θ) (-c 3) (-coast θ 0) 31.22 31.89 23.65
  eligible : Outer.Rows.Twelve.Eligible classical (initialCuts θ c) (Outer.Arc.argument θ)
    (firstTrial T θ u l)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmSecondFill.lean
section
/-! The near-phase strip trial on the actual reflected grid. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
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


def extraTrial (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (u : ℝ) :=
  let w := -c 2
  let V := sideLaw false T
  asym T 34.5 u (east θ) (coast θ 11) w (west θ) (pieceAt V w w) (pieceAt V (-c 1) w)

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmFromDebit.lean
section
/-! Eliminate the second trial from a single first-stage debit. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open Outer.Debit.Fill Outer.Rows Outer.Rows.Twelve
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
open PacketEstimate Geo.OuterTrial.FineGate Adjacent.OneSided
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 40000
set_option Elab.async false
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
end


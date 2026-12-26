/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterFrame12
public import WitsBenchmark.V14OuterArcGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

def omitted (C : List ℤ) := c0 C :: 0 :: C.tail.tail

theorem omitted_le {C : List ℤ} {x : ℝ} (h : 0 ≤ x*(c1 C:ℝ)) :
    curve (omitted C) x ≤ curve C x := by
  rw [curve_split,curve_split C]
  have hc : c0 (omitted C) = c0 C := rfl
  have hd : c1 (omitted C) = 0 := rfl
  have he : (omitted C).tail.tail = C.tail.tail := rfl
  have hh : 0 ≤ x*ordinate (c1 C) := by
    rw [ordinate,←mul_div_assoc]
    exact div_nonneg h (by positivity)
  rw [hc,hd,he,show ordinate 0 = 0 by simp [ordinate],mul_zero]
  exact add_le_add (add_le_add le_rfl hh) le_rfl

def signedTest (right : Bool) (m : ℤ) (C D : List ℤ) :=
  let R := minus C D
  let good := if right then decide (0 ≤ c1 R) else decide (c1 R ≤ 0)
  Outer.lower phaseA 10454 m (if good then omitted R else R)

def Side (right : Bool) (x : ℝ) := if right then 0 ≤ x else x ≤ 0

theorem signed_lower {right : Bool} {m : ℤ} {x : ℝ} {C D : List ℤ}
    (ht : |x| ≤ phaseA.value) (hs : Side right x) (h : signedTest right m C D = true) :
    (m:ℝ)/10000 < curve C x - curve D x := by
  rw [←curve_minus]
  have he : |x| ≤ ((10454:ℕ):ℝ)/10000 := ht.trans (by norm_num [phaseA,Axis.value])
  simp only [signedTest] at h
  have hh := lower_curve (by decide) (by norm_num [phaseA,Axis.value]) ht he h
  apply lt_of_lt_of_le hh
  cases right <;> simp only [Side,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq] at hs ⊢
  · split
    · next hg => exact omitted_le (mul_nonneg_of_nonpos_of_nonpos hs (by exact_mod_cast hg))
    · exact le_rfl
  · split
    · next hg => exact omitted_le (mul_nonneg hs (by exact_mod_cast hg))
    · exact le_rfl

def debit (k : Edge) : ℤ := if k = 0 ∨ k = 1 ∨ k = 9 ∨ k = 10 then 96 else 114

def PhaseTests (right : Bool) (f : Frame) : Prop :=
  (∀ k, signedTest right (10*(f.bottom k+radius (atEdge k))) (Arc.cuts (atEdge k)) [] = true ∧
    signedTest right (10*(radius (atEdge k)-f.top k)) [] (Arc.cuts (atEdge k)) = true) ∧
  (∀ k, signedTest right (100*((f.gaps k:ℤ)+debit k)) (Arc.constant k.succ)
    (Arc.constant k.castSucc) = true) ∧
  signedTest right (100*((f.gaps 0:ℤ)+500)) (Arc.cuts 2) (Arc.constant 0) = true ∧
  signedTest right (100*((f.gaps 10:ℤ)+500)) (Arc.constant 11) (Arc.cuts 10) = true

instance (s : Bool) (f : Frame) : Decidable (PhaseTests s f) := by unfold PhaseTests;infer_instance

theorem widths : ∀ i : Cell,
    Outer.lower phaseA 10454 (10*(short i+radius i.castSucc+radius i.succ))
      (minus (Arc.cuts i.succ) (Arc.cuts i.castSucc)) = true ∧
    Outer.lower phaseA 10454 (10*(radius i.castSucc+radius i.succ-long i))
      (minus (Arc.cuts i.castSucc) (Arc.cuts i.succ)) = true := by decide +kernel

def Moved (c : Cut → ℝ) (x : ℝ) : Prop :=
  c 0 = -44 ∧ c 12 = 44 ∧ ∀ i, |c i - Arc.location i x| ≤ coord (radius i)

variable {x : ℝ} {s : Bool} {c : Cut → ℝ} {f : Frame}

theorem actual_cuts (ht : |x| ≤ phaseA.value) (hs : Side s x) (hc : Moved c x)
    (hf : PhaseTests s f) : Cuts f c := by
  have hz : curve [] x = 0 := rfl
  refine ⟨hc.1,hc.2.1,?_,?_⟩
  · intro k
    have hl := signed_lower ht hs (hf.1 k).1
    have hu := signed_lower ht hs (hf.1 k).2
    have he := abs_le.mp (hc.2.2 (atEdge k))
    rw [hz] at hl hu
    push_cast at hl hu
    unfold Arc.location coord at he
    unfold coord
    constructor <;> linarith only [hl,hu,he.1,he.2]
  · intro i
    have hl := lower12 ht (widths i).1
    have hu := lower12 ht (widths i).2
    have hi := abs_le.mp (hc.2.2 i.castSucc)
    have hj := abs_le.mp (hc.2.2 i.succ)
    push_cast at hl hu
    unfold Arc.location coord at hi hj
    unfold coord
    constructor <;> linarith only [hl,hu,hi.1,hi.2,hj.1,hj.2]

end Rows.Twelve

end Wits.Gaussian.V14.Outer

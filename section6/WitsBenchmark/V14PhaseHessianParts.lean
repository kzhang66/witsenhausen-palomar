/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP85TallyTrialBins_M
public import WitsBenchmark.V14PhaseEllipseStripCost_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Hessian

def below (a : Parts) : ℝ := (a.lp:ℝ)-a.ln
def above (a : Parts) : ℝ := (a.hp:ℝ)-a.hn
def bounds (a : Parts) (x : ℝ) := below a ≤ x ∧ x ≤ above a

structure captures (a : Parts) (x : ℝ) : Prop where
  lowP : (a.lp:ℝ) ≤ max x 0
  highP : max x 0 ≤ a.hp
  lowN : (a.hn:ℝ) ≤ max (-x) 0
  highN : max (-x) 0 ≤ a.ln

variable {a b : Parts} {x y : ℝ}

theorem captures.bounds (h : captures a x) : bounds a x := by
  have he : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
    rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]
  exact ⟨(sub_le_sub h.lowP h.highN).trans_eq he,he.symm.trans_le (sub_le_sub h.highP h.lowN)⟩

theorem cast_sub (m n : Nat) : ((m-n:Nat):ℝ) = max ((m:ℝ)-n) 0 := by
  rcases le_total m n with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
  rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]

theorem normalize_bounds (h : bounds a x) : captures (normalized a) x := by
  have h₁ : (a.lp:ℝ)-a.ln ≤ x := h.1
  have h₂ : x ≤ (a.hp:ℝ)-a.hn := h.2
  constructor
  · exact (cast_sub _ _).trans_le (max_le_max h₁ le_rfl)
  · exact (max_le_max h₂ le_rfl).trans_eq (cast_sub _ _).symm
  · exact (cast_sub _ _).trans_le (max_le_max (by linarith only [h₂]) le_rfl)
  · exact (max_le_max (by linarith only [h₁]) le_rfl).trans_eq (cast_sub _ _).symm

private theorem rawPlus (m n : Nat) : Nat.add m n = m+n := rfl
private theorem rawTimes (m n : Nat) : Nat.mul m n = m*n := rfl

theorem bounds_add (ha : bounds a x) (hb : bounds b y) : bounds (addRaw a b) (x+y) := by
  unfold bounds below above at *
  simp only [addRaw,rawPlus,Nat.cast_add]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem multiply_raw (ha : captures a x) (hb : captures b y) :
    bounds (partsProduct a b) (x*y) := by
  have he (z : ℝ) : max z 0 - max (-z) 0 = z := by
    rcases le_total 0 z with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have hh : x*y = (max x 0-max (-x) 0)*(max y 0-max (-y) 0) := by rw [he,he]
  have pos (z : ℝ) : 0 ≤ max z 0 := le_max_right _ _
  unfold bounds below above
  simp only [partsProduct,rawPlus,rawTimes,Nat.cast_add,Nat.cast_mul]
  constructor
  · linarith only [hh,
      mul_le_mul ha.lowP hb.lowP (Nat.cast_nonneg _) (pos _),
      mul_le_mul ha.lowN hb.lowN (Nat.cast_nonneg _) (pos _),
      mul_le_mul ha.highP hb.highN (pos _) (Nat.cast_nonneg _),
      mul_le_mul ha.highN hb.highP (pos _) (Nat.cast_nonneg _)]
  linarith only [hh,
    mul_le_mul ha.highP hb.highP (pos _) (Nat.cast_nonneg _),
    mul_le_mul ha.highN hb.highN (pos _) (Nat.cast_nonneg _),
    mul_le_mul ha.lowP hb.lowN (Nat.cast_nonneg _) (pos _),
    mul_le_mul ha.lowN hb.lowP (Nat.cast_nonneg _) (pos _)]

end Hessian

end Wits.Gaussian.V14.Phase

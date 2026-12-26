/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterFrame12
public import WitsBenchmark.V14OuterTranslate
public import WitsBenchmark.V14OuterMassLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

theorem compared {x y z : ℤ} {m : ℤ × ℤ × ℤ} {N : ℕ} (h : compare x y z m N) :
    balance (coord x) (coord y) ≤ (N:ℝ) * balance (coord y) (coord z) := by
  obtain ⟨hx,hy,hz,he⟩ := h
  have ht := (Int.cast_le (R:=ℝ)).mpr he
  have hmid := (area_bound hy).2
  push_cast at ht hmid
  unfold balance
  exact (sub_le_sub hmid (area_bound hx).1).trans
    (ht.trans (mul_le_mul_of_nonneg_left (sub_le_sub (area_bound hz).1 hmid) (Nat.cast_nonneg N)))

theorem positive_length : ∀ i, 3000 < short i := by decide +kernel

variable {c : Cut → ℝ} {f : Frame}

theorem Cuts.sep (hc : Cuts f c) (i : Cell) : c i.castSucc < c i.succ := by
  have h := (hc.lengths i).1
  have hp := (Int.cast_lt (R:=ℝ)).mpr (positive_length i)
  push_cast at hp
  unfold coord at h
  linarith only [h,hp]

def length (c : Cut → ℝ) (i : Cell) := balance (c i.castSucc) (c i.succ)

theorem left_step (hc : Cuts f c) {k : Edge} (h : upperTest f k) :
    length c k.castSucc ≤ (f.up k:ℝ) * length c k.succ := by
  apply mass_shift (hc.sep k.castSucc).le (hc.sep k.succ).le _ (hc.bounds k).2 _ (compared h)
  · apply (hc.lengths k.castSucc).2.trans
    unfold coord
    rw [Int.cast_sub]
    exact le_of_eq (by ring)
  · apply le_trans _ (hc.lengths k.succ).1
    unfold coord
    rw [Int.cast_add]
    exact le_of_eq (by ring)

theorem right_step (hc : Cuts f c) {k : Edge} (h : lowerTest f k) :
    length c k.succ ≤ (f.down k:ℝ) * length c k.castSucc := by
  unfold length
  rw [←balance_reflect,←balance_reflect (c k.castSucc.castSucc) (c k.castSucc.succ)]
  apply mass_shift (neg_le_neg (hc.sep k.succ).le) (neg_le_neg (hc.sep k.castSucc).le)
    _ _ _ (compared h)
  · have hh := (hc.lengths k.succ).2
    unfold coord at hh ⊢
    rw [Int.cast_sub,Int.cast_neg]
    linarith only [hh]
  · have hh := (hc.bounds k).1
    unfold coord at hh ⊢
    rw [Int.cast_neg]
    exact (neg_le_neg hh).trans_eq (by ring)
  · have hh : coord (short k.castSucc) ≤ c k.succ.castSucc - c k.castSucc.castSucc :=
      (hc.lengths k.castSucc).1
    unfold coord at hh ⊢
    rw [Int.cast_add,Int.cast_neg]
    linarith only [hh]

end Rows.Twelve

end Wits.Gaussian.V14.Outer

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterStart
public import WitsBenchmark.V14OuterWide13Rates
public import WitsBenchmark.V14OuterArcRates

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
variable {θ t : ℝ} {m : ℤ} {C : List ℤ}
def rising (m : ℤ) (C : List ℤ) : Bool :=
  C.tail.tail.length + 2 ≤ phaseA.depth+1 &&
    m * (phaseA.scale:ℤ) * scale + 10000*(summed phaseA Int.natAbs 2 C.tail.tail:ℤ) <
      (10000*c0 C + min (9270*c1 C) (10374*c1 C))*(phaseA.scale:ℤ)

theorem lower_rising (hx : 0.927 ≤ t) (hy : t ≤ 1.0374) (hc : rising m C = true) :
    (m:ℝ)/10000 < curve C t := by
  simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hn,hi⟩ := hc
  have hp : 0 < (phaseA.scale:ℝ) := by unfold Axis.scale phaseA;positivity
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have ht : |t| ≤ phaseA.value := by
    rw [abs_le];norm_num [phaseA,Axis.value];constructor <;> linarith only [hx,hy]
  have hb := (abs_le.mp (evaluate_bound (by decide)
    (by norm_num [phaseA,Axis.value]) ht (fun c _ => ordinate_le c) hn)).1
  have hh : (↑(min (9270*c1 C) (10374*c1 C)):ℝ) ≤ 10000*t*c1 C := by
    rcases le_total 0 (c1 C:ℝ) with h|h
    · refine le_trans ((Int.cast_le (R:=ℝ)).mpr (min_le_left _ _)) ?_
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hx h]
    refine le_trans ((Int.cast_le (R:=ℝ)).mpr (min_le_right _ _)) ?_
    push_cast
    linarith only [mul_le_mul_of_nonpos_right hy h]
  have hv := (Int.cast_lt (R:=ℝ)).mpr hi
  push_cast at hv hh
  rw [curve_split]
  refine lt_of_lt_of_le ?_ (add_le_add le_rfl hb)
  rw [ordinate,ordinate,Nat.cast_mul]
  have hm : (m:ℝ)*phaseA.scale*scale < 10000*(c0 C:ℝ)*phaseA.scale +
      10000*t*c1 C*phaseA.scale - 10000*(summed phaseA Int.natAbs 2 C.tail.tail:ℝ) := by
    linarith only [hv,mul_le_mul_of_nonneg_right hh hp.le]
  apply (mul_lt_mul_iff_of_pos_right (show (0:ℝ)<10000*phaseA.scale*scale by positivity)).mp
  convert hm using 1 <;> field_simp [hs.ne',hp.ne'] <;> ring

def radiusA (i : Fin 8) : ℤ := if i=0 ∨ i=7 then 243200 else 171000
def slot (i : Fin 8) : Fin 13 := ⟨i.val+2,by omega⟩

theorem arc_weights (hθ : |θ-phase| ≤ 0.12) (he : θ ≤ 3.356) (i : Fin 8) :
    |Arc.location (slot i) (Arc.argument θ)| <
      if i=0 ∨ i=7 then 24.32 else 17.1 := by
  have hc : ∀ i : Fin 8, rising (-radiusA i) (Arc.cuts (slot i)) = true ∧
      rising (-radiusA i) (minus [] (Arc.cuts (slot i))) = true := by decide +kernel
  have hl : 0.927 ≤ Arc.argument θ := by
    unfold Arc.argument
    unfold phase at hθ
    rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
    linarith only [(abs_le.mp hθ).1]
  have hu : Arc.argument θ ≤ 1.0374 := by
    unfold Arc.argument
    rw [sub_le_iff_le_add,div_le_iff₀ (by norm_num)]
    linarith only [he]
  have h₁ := lower_rising hl hu (hc i).1
  have h₂ := lower_rising hl hu (hc i).2
  rw [curve_minus,show curve [] (Arc.argument θ) = 0 from rfl] at h₂
  unfold Arc.location
  unfold radiusA at h₁ h₂
  split <;> rename_i hh <;> simp [hh] at h₁ h₂ <;> apply abs_lt.mpr <;>
    constructor <;> linarith only [h₁,h₂]

theorem wide_guard (hθ : |θ-phase| ≤ 0.021) (hc : lower phaseB 1313 m C = true) :
    (m:ℝ)/10000 < curve C (Wide13.argument θ) := by
  have he : |Wide13.argument θ| ≤ (1313:ℕ)/(10000:ℝ) := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [hθ]
  exact lower_curve (by decide) (by norm_num [phaseB,Axis.value])
    (he.trans (by norm_num [phaseB,Axis.value])) he hc

theorem wide_between (hθ : |θ-phase| ≤ 0.021) {n : ℤ}
    (hc : lower phaseB 1313 m C = true ∧ lower phaseB 1313 (-n) (minus [] C) = true) :
    (m:ℝ)/10000 < curve C (Wide13.argument θ) ∧ curve C (Wide13.argument θ) < (n:ℝ)/10000 := by
  have h₂ := wide_guard hθ hc.2
  rw [curve_minus,show curve [] (Wide13.argument θ) = 0 from rfl,Int.cast_neg] at h₂
  exact ⟨wide_guard hθ hc.1,by linarith only [h₂]⟩

theorem wide_dispersion (hθ : |θ-phase| ≤ 0.021) (alt : Bool) :
    let y := Wide13.argument θ
    let r := if alt then Wide13.location 10 y else -Wide13.location 3 y
    let a := if alt then Wide13.location 11 y else -Wide13.location 2 y
    let b := if alt then Wide13.location 12 y else -Wide13.location 1 y
    let A := if alt then Wide13.value 10 y else -Wide13.value 2 y
    let U := if alt then Wide13.value 12 y else -Wide13.value 0 y
    r ∈ Ioo (24.14:ℝ) 24.25 ∧ a ∈ Ioo (31.94:ℝ) 32 ∧
    b ∈ Ioo (40.34:ℝ) 40.40 ∧ A-r ∈ Ioo (3.73:ℝ) 3.78 ∧ U ∈ Ioo (44.68:ℝ) 44.77 := by
  cases alt
  · have h₁ := wide_between (m:=-242500) (n:=-241400) (C:=Wide13.cuts 3) hθ (by decide +kernel)
    have h₂ := wide_between (m:=-320000) (n:=-319400) (C:=Wide13.cuts 2) hθ (by decide +kernel)
    have h₃ := wide_between (m:=-404000) (n:=-403400) (C:=Wide13.cuts 1) hθ (by decide +kernel)
    have h₄ := wide_between (m:=37300) (n:=37800)
      (C:=minus (Wide13.cuts 3) (Wide13.constant 2)) hθ (by decide +kernel)
    have h₅ := wide_between (m:=-447700) (n:=-446800) (C:=Wide13.constant 0) hθ (by decide +kernel)
    rw [curve_minus] at h₄
    push_cast at h₁ h₂ h₃ h₄ h₅
    simp only [Bool.false_eq_true,if_false,Wide13.location,Wide13.value,mem_Ioo]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]
  have h₁ := wide_between (m:=241400) (n:=242500) (C:=Wide13.cuts 10) hθ (by decide +kernel)
  have h₂ := wide_between (m:=319400) (n:=320000) (C:=Wide13.cuts 11) hθ (by decide +kernel)
  have h₃ := wide_between (m:=403400) (n:=404000) (C:=Wide13.cuts 12) hθ (by decide +kernel)
  have h₄ := wide_between (m:=37300) (n:=37800)
    (C:=minus (Wide13.constant 10) (Wide13.cuts 10)) hθ (by decide +kernel)
  have h₅ := wide_between (m:=446800) (n:=447700) (C:=Wide13.constant 12) hθ (by decide +kernel)
  rw [curve_minus] at h₄
  push_cast at h₁ h₂ h₃ h₄ h₅
  simp only [if_true,Wide13.location,Wide13.value,mem_Ioo]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]
end Debit.Fill

end Wits.Gaussian.V14.Outer

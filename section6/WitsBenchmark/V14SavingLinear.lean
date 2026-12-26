/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCharge
public import WitsBenchmark.V14SavingTrialLower
public import WitsBenchmark.V14SavingWitness
public import WitsBenchmark.V14SavingPayment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem read_scale (w : ℕ) : asDyadic w = (w:ℝ)/scale := by norm_num [asDyadic,scale]

theorem lift_high (m w i h : ℕ) (hi : h ≤ i) :
    (m:ℝ)/10*((w:ℝ)/two68)*exp (-((m:ℝ)/10)*(node i - zGrid h)) ≤ readQ (upU m w h i) := by
  have hh := (exp_bounds (1000*m*(i-h))).2
  have he : -((m:ℝ)/10)*(node i - zGrid h) = -((1000*m*(i-h):ℕ):ℝ)/2000000 := by
    rw [Nat.cast_mul, Nat.cast_sub hi]
    unfold node zGrid
    push_cast
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hh (by unfold two68;positivity)).trans ?_
  unfold upU
  apply le_trans _ (floor_up _ _ (by decide : 0<10*two68))
  unfold readQ
  push_cast
  exact le_of_eq (by ring)

theorem fee_linear (u m l b j : ℕ) (hm : 0 < m) (hl : 0 < l) (hb : 0 < b) :
    linearBill (readQ u) ((m:ℝ)/10) (asDyadic l) (readQ b) ((j:ℝ)/40) ≤
      readQ (upperLinear u m l b j) := by
  have hq := qpos
  have hp : 0 < (scale:ℝ) := by norm_num [scale]
  have h₁ := (Nat.cast_pos (α:=ℝ)).mpr hm
  have h₂ := (Nat.cast_pos (α:=ℝ)).mpr hl
  have h₃ := (Nat.cast_pos (α:=ℝ)).mpr hb
  rw [upperLinear,read_add,linearBill,read_scale]
  apply add_le_add
  · apply le_trans _ (floor_up _ _ (by positivity))
    push_cast
    unfold readQ
    apply le_of_eq
    field_simp
    ring
  apply le_trans _ (floor_up _ _ (by unfold Q;positivity))
  rw [show max (1/((l:ℝ)/scale)-1/readQ b) 0 = ((b*scale-l*Q:ℕ):ℝ)/((l:ℝ)*b) by
        rw [trunc,← max_div_div_right (by positivity : (0:ℝ)≤l*b),zero_div]
        push_cast
        unfold readQ
        congr 1
        (ring_nf; field_simp; ring)]
  simp only [Nat.cast_mul]
  unfold readQ
  apply le_of_eq
  field_simp

theorem fee_quad (l b j : ℕ) (h : b*scale<l*Q) :
    readQ b < asDyadic l ∧
    quadraticBill (asDyadic l) (readQ b) ((j:ℝ)/40) ≤ readQ (upperQuad l b j) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hq := qpos
  have hh : (b:ℝ)*scale < (l:ℝ)*Q := by exact_mod_cast h
  have hd : 0 < l*Q-b*scale := Nat.sub_pos_of_lt h
  rw [read_scale]
  have hx : readQ b < (l:ℝ)/scale := (div_lt_div_iff₀ hq hs).mpr hh
  refine ⟨hx,?_⟩
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr hh
  unfold upperQuad quadraticBill
  apply le_trans _ (floor_up _ _ (by positivity))
  rw [Nat.cast_mul (m:=1600),Nat.cast_sub h.le]
  push_cast
  unfold readQ at *
  apply le_of_eq
  rw [div_div,div_eq_div_iff h₁.ne' (by positivity)]
  field_simp
  ring

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving

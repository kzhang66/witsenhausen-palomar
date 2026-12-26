/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPdfTight
public import WitsBenchmark.V14SavingMillsExact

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

open Central
set_option exponentiation.threshold 512

theorem tail_faces {i : ℕ} (hp : p.σ=5) :
    let a := coef (100*i) 260
    let b := coef (100*i) 261
    25*(a.2:ℝ)*dens p (location i) ≤ (a.1:ℝ)*Geo.tail p (location i) ∧
    (b.1:ℝ)*Geo.tail p (location i) ≤ 25*(b.2:ℝ)*dens p (location i) := by
  have hx : location i = ((100*i:ℕ):ℝ)/2000 := by unfold location;push_cast;ring
  have h₁ := mul_nonneg (show 0 ≤ (-2000:ℝ)^260 by norm_num)
    (positive_moment hp 260 (location i))
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (show (-2000:ℝ)^261 ≤ 0 by norm_num)
    (positive_moment hp 261 (location i))
  rw [coef_identity p (100*i) 260 hx] at h₁
  rw [coef_identity p (100*i) 261 hx] at h₂
  exact ⟨sub_nonneg.mp h₁,sub_nonpos.mp h₂⟩

theorem tail_true {i : ℕ} (hp : p.σ=5) (hi : i ≤ 615) (h : cdfOK i) :
    readQ (qLow i) ≤ Geo.tail p (location i) ∧ Geo.tail p (location i) ≤ readQ (qHigh i) := by
  obtain ⟨hd,hd'⟩ := pdf_true hp hi h
  let a := coef (100*i) 260
  let b := coef (100*i) 261
  obtain ⟨_,_,ha,hb,h₁,h₂⟩ := h
  have h₃ : 0 < (a.1:ℝ) := by exact_mod_cast (show 0 < a.1 from ha)
  have h₄ : 0 < (b.1:ℝ) := by exact_mod_cast (show 0 < b.1 from hb)
  have h₅ : (qLow i:ℝ)*a.1 ≤ 25*(a.2:ℝ)*fLow i := by
    exact_mod_cast (show qLow i*a.1 ≤ 25*a.2*fLow i from h₁)
  have h₆ : 25*(b.2:ℝ)*fHigh i ≤ (qHigh i:ℝ)*b.1 := by
    exact_mod_cast (show 25*b.2*fHigh i ≤ qHigh i*b.1 from h₂)
  have he : 25*(a.2:ℝ)*dens p (location i) ≤ (a.1:ℝ)*Geo.tail p (location i) ∧
      (b.1:ℝ)*Geo.tail p (location i) ≤ 25*(b.2:ℝ)*dens p (location i) := tail_faces hp
  unfold readQ at *
  rw [div_le_iff₀ qpos] at hd
  rw [le_div_iff₀ qpos] at hd'
  rw [div_le_iff₀ qpos,le_div_iff₀ qpos]
  constructor
  · apply le_of_mul_le_mul_right _ h₃
    linarith only [h₅,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) a.2),
      mul_le_mul_of_nonneg_right he.1 qpos.le]
  · apply le_of_mul_le_mul_right _ h₄
    linarith only [h₆,mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) b.2),
      mul_le_mul_of_nonneg_right he.2 qpos.le]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving

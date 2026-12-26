/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZZCenters
public import WitsBenchmark.V14InlineTransferRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Debit Rows.Thirteen Rebase
namespace LiftCost
variable {c : Fin 14 → ℝ} {θ b : ℝ} {T : ℝ → ℝ}

def Located (θ : ℝ) (c : Fin 14 → ℝ) (T : ℝ → ℝ) (k : Fin 4) :=
  ∀ᵐ x ∂law c k, if k = 0 ∨ k = 3 then
    oriented k (T x) ∈ Icc 44.49 45.20 else |T x-center θ k| ≤ 0.45

theorem offset_bound (hθ : |θ-phase| ≤ 3.45e-8)
    {k : Fin 4} (hT : Located θ c T k) :
    ∀ᵐ x ∂law c k, offset k T x ∈ Icc (l k) (u k) := by
  have hm := center_range hθ k
  filter_upwards [hT] with x hx
  by_cases h : k = 0 ∨ k = 3
  · rw [if_pos h] at hx
    norm_num [offset,l,u,α,h,mem_Icc]
    constructor <;> linarith only [hx.1,hx.2]
  rw [if_neg h,←distance k] at hx
  norm_num [offset,l,u,α,h,mem_Icc,lo,hi,mem_Ioo] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2,(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem packet_data (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002)
    (hT : Measurable T) (ht : MemLp T 2 classical.source) (hb : 0 ≤ b)
    (hr : Fine.size (V classical θ c) (Transport.W θ c T) ≤ Fine.rad b)
    (k : Fin 4) (hs : Located θ c T k) :
    PacketData (law c k) (offset k T) (offset k (continuationAt k))
      (l k) (u k) (packetError b (F k) (M k)) := by
  have hu := (polynomial_continuous k).measurable
  refine ⟨by unfold offset oriented;fun_prop,by unfold offset oriented;fun_prop,
    (offset_bound hθ hs).and (range_reference hθ hc hd k),?_⟩
  have he (x : ℝ) : (offset k T x-offset k (continuationAt k) x)^2 =
      (T x-continuationAt k x)^2 := by
    rw [offset,offset,sub_sub_sub_cancel_right,←sq_abs,distance,sq_abs]
  simp_rw [he]
  exact (classical_packet_error hθ hc hd ht hb hr k).2
end LiftCost
end Wits.Gaussian.V14.InlineTransfer

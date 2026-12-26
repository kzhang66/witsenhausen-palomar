/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZEnvReflex
public import WitsBenchmark.V14InlineTransferZZRange

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
open Reference Outer Local13 Debit Rows.Thirteen Rebase LiftCost
variable {θ b : ℝ} {c : Fin 14 → ℝ} {T : ℝ → ℝ}

def arc5 (t : ℝ) := continued94 (ref 5) t - 35.9
def arc6 (t : ℝ) := continued94 (ref 6) t - 44.609

structure Control (θ : ℝ) (c : Fin 14 → ℝ) (T : ℝ → ℝ) (b : ℝ) : Prop where
  phase_near : |θ-phase| ≤ 3.45e-8
  moved : Moved c (refcut θ)
  narrow : ∀ j, |c j-refcut θ j| ≤ 0.002
  meas : Measurable T
  square : MemLp T 2 classical.source
  pass : 0 ≤ b
  size : Fine.size (V classical θ c) (Transport.W θ c T) ≤ Fine.rad b
  located : ∀ k, Located θ c T k

theorem Control.packet (h : Control θ c T b) (k : Fin 4) :
    PacketData (LiftCost.law c k) (offset k T) (offset k (continuationAt k))
      (l k) (u k) (packetError b (F k) (LiftCost.M k)) :=
  packet_data h.phase_near h.moved h.narrow h.meas h.square h.pass h.size k (h.located k)

theorem Control.first (h : Control θ c T b) (k : Fin 4) :
    PacketData (LiftCost.law c k) (offset k T) (offset k (continuationAt k))
      (l k) (u k) (packetError 0 (F k) (LiftCost.M k)) := by
  have hr : Fine.size (V classical θ c) (Transport.W θ c T) ≤ Fine.rad 0 := h.size.trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (by norm_num;linarith only [h.pass])))
  exact packet_data h.phase_near h.moved h.narrow h.meas h.square le_rfl hr k (h.located k)

theorem raw0 (h : Control θ c T b) :
    PacketData (group (Ioc (c 0) (c 1))) (fun t => -T t-44.609) (fun t => arc6 (-t))
      (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16) := by
  have hp := h.packet 0
  have he : F 0 = 5.55e-16 := by
    change ((555:ℤ):ℝ)/10^18 = _
    norm_num
  rw [he] at hp
  have hs : offset 0 T = fun t => -T t-44.609 := by
    funext t
    change ((-1:ℤ):ℝ)*T t-44.609 = _
    simp
  have hr : offset 0 (continuationAt 0) = fun t => arc6 (-t) := by
    funext t
    change ((-1:ℤ):ℝ)*(((-1:ℤ):ℝ)*continued94 (ref 6) (((-1:ℤ):ℝ)*t)) - 44.609 = _
    simp [arc6]
  rw [hs,hr] at hp
  exact hp

theorem raw1 (h : Control θ c T b) :
    PacketData (group (Ioc (c 1) (c 2))) (fun t => -T t-35.9) (fun t => arc5 (-t))
      (-0.6) 0.6 (packetError 0 1.05e-10 8.05e-11) := by
  have hp := h.first 1
  have he : F 1 = 1.05e-10 := by
    change ((105000000:ℤ):ℝ)/10^18 = _
    norm_num
  rw [he] at hp
  have hs : offset 1 T = fun t => -T t-35.9 := by
    funext t
    change ((-1:ℤ):ℝ)*T t-35.9 = _
    simp
  have hr : offset 1 (continuationAt 1) = fun t => arc5 (-t) := by
    funext t
    change ((-1:ℤ):ℝ)*(((-1:ℤ):ℝ)*continued94 (ref 5) (((-1:ℤ):ℝ)*t)) - 35.9 = _
    simp [arc5]
  rw [hs,hr] at hp
  exact hp

theorem raw2 (h : Control θ c T b) :
    PacketData (group (Ioc (c 11) (c 12))) (fun t => T t-35.9) (fun t => arc5 t)
      (-0.6) 0.6 (packetError 0 1.05e-10 8.05e-11) := by
  have hp := h.first 2
  have he : F 2 = 1.05e-10 := by
    change ((105000000:ℤ):ℝ)/10^18 = _
    norm_num
  rw [he] at hp
  have hs : offset 2 T = fun t => T t-35.9 := by
    funext t
    change ((1:ℤ):ℝ)*T t-35.9 = _
    simp
  have hr : offset 2 (continuationAt 2) = fun t => arc5 t := by
    funext t
    change ((1:ℤ):ℝ)*(((1:ℤ):ℝ)*continued94 (ref 5) (((1:ℤ):ℝ)*t)) - 35.9 = _
    simp [arc5]
  rw [hs,hr] at hp
  exact hp

theorem raw3 (h : Control θ c T b) :
    PacketData (group (Ioc (c 12) (c 13))) (fun t => T t-44.609) (fun t => arc6 t)
      (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16) := by
  have hp := h.packet 3
  have he : F 3 = 5.55e-16 := by
    change ((555:ℤ):ℝ)/10^18 = _
    norm_num
  rw [he] at hp
  have hs : offset 3 T = fun t => T t-44.609 := by
    funext t
    change ((1:ℤ):ℝ)*T t-44.609 = _
    simp
  have hr : offset 3 (continuationAt 3) = fun t => arc6 t := by
    funext t
    change ((1:ℤ):ℝ)*(((1:ℤ):ℝ)*continued94 (ref 6) (((1:ℤ):ℝ)*t)) - 44.609 = _
    simp [arc6]
  rw [hs,hr] at hp
  exact hp

end Envelope
end Wits.Gaussian.V14.InlineTransfer

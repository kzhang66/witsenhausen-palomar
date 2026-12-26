/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayStrips

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
open Finset

theorem locate (h : 53.7 ≤ x) (hp : 0 < n) (hn : x ≤ coord (A n)) :
    ∃ k < n, x ∈ Icc (coord (A k)) (coord (A (k+1))) := by
  cases n with
  | zero => exact by omega
  | succ n =>
    induction n with
    | zero => exact ⟨0,by decide,⟨by norm_num [coord,A];linarith only [h],hn⟩⟩
    | succ n ih =>
      rcases le_total x (coord (A (n+1))) with hx|hx
      · obtain ⟨k,hk,hv⟩ := ih (by omega) hx
        exact ⟨k,by omega,hv⟩
      exact ⟨n+1,by omega,⟨hx,hn⟩⟩

def obs (j : ℕ) := mesh 47 0.01 (j+1) - 0.005
def term (i : Bool) (m : ℕ) (x : ℝ) (j : ℕ) :=
  signal (x-obs j) (φ x (obs j)) (q (density i (obs j)) (amount (10*m)) (obs j) x)

theorem block (hn : n < 15) (hs : x ∈ Icc (coord (A n)) (coord (A (n+1))))
    (i : Bool) (hm : m ≤ 9) {j : ℕ} (hj : j < 150) (hk : k < 4) :
    (income n j : ℝ) - outgo n j ≤ Kden * term i m x (0+j*4+k) := by
  rw [zero_add]
  have he : Panel (A n) (A (n+1)) (Lz j) (Rz j) x (obs (j*4+k)) :=
    ⟨by unfold Lz;omega, by unfold Rz A;omega,hs, Box.yhigh (j*4) hk⟩
  exact rect_bound he i hm

theorem strip_sum (i : Bool) (hm : m ≤ 9) (hx : x ∈ Icc (53.7:ℝ) 55.2) :
    0 ≤ ∑ j ∈ range 600, term i m x j := by
  obtain ⟨n,hn,hs⟩ := locate hx.1 (by decide : 0 < 15) (hx.2.trans (by norm_num [coord,A]))
  have he : (fold (outgo n) 150:ℝ) ≤ fold (income n) 150 :=
    Nat.cast_le.mpr (of_decide_eq_true (strips n hn))
  rw [fold_eq,fold_eq,Nat.cast_sum,Nat.cast_sum] at he
  have hh := sub_nonneg.mpr he
  rw [←sum_sub_distrib] at hh
  have hg := Box.group_rows (fun k => Kden * term i m x k) 0 4 150
  simp only [zero_add,show 150*4 = (600:ℕ) by decide] at hg
  rw [← mul_nonneg_iff_of_pos_left den_pos,mul_sum,hg]
  refine le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hh) ?_
  rw [mul_sum]
  refine sum_le_sum ?_
  intro j hj
  have hw := sum_le_sum (s:=range 4)
    (fun k hk => block hn hs i hm (mem_range.mp hj) (mem_range.mp hk))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,zero_add] at hw
  exact hw
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer

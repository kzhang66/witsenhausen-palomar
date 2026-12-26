/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTelescoping

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {A L Q : ℝ}

def firstMass (p : Parameters) (A Q L : ℝ) := 1.001 * tail p (A-L)/tail p (A+Q)
def secondMass (p : Parameters) (A Q : ℝ) := tail p A/tail p (A+Q)

theorem tail_antitone (p : Parameters) : Antitone (tail p) :=
  fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)

theorem envelope_pos (p : Parameters) (A y : ℝ)
    (hQ : Q ∈ Icc (0:ℝ) 5.75) (hl : 0 ≤ L) : 0 < envelope p A Q L y := by
  have hh := tail_antitone p (sub_le_self A hl)
  refine div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hh,tpos p A]) (positive_bell _))
    ?_) (tpos p _)
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (tail_antitone p (add_le_add le_rfl (joint_le hQ i).2)))
      (positive_bell _).le

theorem two_masses (p : Parameters) (A L : ℝ) (hQ : Q ∈ Icc (0:ℝ) 5.75)
    (hy : 1.5 ≤ y) :
    envelope p A Q L y ≤ firstMass p A Q L * bell y + secondMass p A Q * bell (y-0.20*Q) := by
  let g (i : ℕ) := tail p (A+joint Q i)
  have h₁ : ∑ i ∈ Finset.range 23, (g i - g (i+1))*bell (y-0.20*joint Q (i+1)) ≤
      tail p A * bell (y-0.20*Q) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 23, (g i-g (i+1))*bell (y-0.20*Q) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left
        · apply bell_order
          · linarith only [hy,hQ.2]
          linarith only [(joint_le hQ (i+1)).1.2]
        exact sub_nonneg.mpr (tail_antitone p (add_le_add le_rfl (joint_le hQ i).2))
      _ = (g 0 - g 23)*bell (y-0.20*Q) := by
        rw [←Finset.sum_mul,Finset.sum_range_sub']
      _ ≤ _ := by
        have h0 : g 0 = tail p A := by simp [g,joint,min_eq_left hQ.1]
        rw [h0]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le) (positive_bell _).le
  unfold envelope firstMass secondMass
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le) (positive_bell _).le) h₁


end Wits.Gaussian.V14.Geo.OuterTrial

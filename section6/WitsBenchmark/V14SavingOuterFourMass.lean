/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 2000000

/-- Group the 23 outgoing cells at 1.5 and 3. On each group the largest
    displaced density multiplies at most the source tail at the left endpoint. -/
theorem four_masses (p : Parameters) (A L : ℝ) {Q y : ℝ}
    (hQ : Q ∈ Icc (3:ℝ) 5.75) (hy : 1.5 ≤ y) :
    envelope p A Q L y ≤ firstMass p A Q L * bell y +
      secondMass p A Q * bell (y-0.30) +
      (tail p (A+1.5) / tail p (A+Q)) * bell (y-0.60) +
      (tail p (A+3) / tail p (A+Q)) * bell (y-0.20*Q) := by
  have hq : Q ∈ Icc (0:ℝ) 5.75 := ⟨by linarith only [hQ.1],hQ.2⟩
  let g (i : ℕ) := tail p (A+joint Q i)
  let f (i : ℕ) := (g i-g (i+1))*bell (y-0.20*joint Q (i+1))
  have segment (s n : ℕ) (x : ℝ) (hx : x ≤ y)
      (hd : ∀ i < n, 0.20*joint Q (s+i+1) ≤ x) :
      ∑ i ∈ Finset.range n, f (s+i) ≤ g s * bell (y-x) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, (g (s+i)-g (s+i+1))*bell (y-x) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left
        · exact bell_order (sub_nonneg.mpr hx)
            (sub_le_sub_left (hd i (Finset.mem_range.mp hi)) y)
        exact sub_nonneg.mpr (tail_antitone p (add_le_add le_rfl (joint_le hq (s+i)).2))
      _ = (g s-g (s+n))*bell (y-x) := by
        rw [←Finset.sum_mul]
        have he := Finset.sum_range_sub' (fun i => g (s+i)) n
        simp only [Nat.add_zero, ← Nat.add_assoc] at he
        rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le) (positive_bell _).le
  have clipped (s i : ℕ) :
      0.20 * joint Q (s+i+1) ≤ 0.20 * (((s:ℝ)+i+1)/4) := by
    unfold joint
    push_cast
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have h₁ := segment 0 6 0.30 (by linarith only [hy]) (by
    intro i hi
    have h : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
    apply (clipped 0 i).trans
    push_cast
    linarith only [h])
  have h₂ := segment 6 6 0.60 (by linarith only [hy]) (by
    intro i hi
    have h : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
    apply (clipped 6 i).trans
    push_cast
    linarith only [h])
  have h₃ := segment 12 11 (0.20*Q) (by linarith only [hy,hQ.2]) (by
    intro i _
    exact mul_le_mul_of_nonneg_left (joint_le hq _).1.2 (by norm_num))
  have g₀ : g 0 = tail p A := by simp [g,joint,min_eq_left hq.1]
  have g₆ : g 6 = tail p (A+1.5) := by
    have h : joint Q 6 = 1.5 := by
      unfold joint
      rw [min_eq_left (by push_cast;linarith only [hQ.1])]
      norm_num
    simp only [g,h]
  have g₁₂ : g 12 = tail p (A+3) := by
    have h : joint Q 12 = 3 := by
      unfold joint
      rw [min_eq_left (by push_cast;linarith only [hQ.1])]
      norm_num
    simp only [g,h]
  simp only [Nat.zero_add,g₀] at h₁
  rw [g₆] at h₂
  rw [g₁₂] at h₃
  have hh : ∑ i ∈ Finset.range 23, f i ≤ tail p A * bell (y-0.30) +
      tail p (A+1.5)*bell (y-0.60) + tail p (A+3)*bell (y-0.20*Q) := by
    rw [show 23 = 12+11 by decide,Finset.sum_range_add,show 12 = 6+6 by decide,
      Finset.sum_range_add]
    exact add_le_add (add_le_add h₁ h₂) h₃
  unfold envelope firstMass secondMass
  simp only [div_mul_eq_mul_div,←add_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  rw [add_assoc,add_assoc]
  rw [add_assoc] at hh
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le)
    (positive_bell _).le) hh

end Wits.Gaussian.V14.Geo.OuterTrial

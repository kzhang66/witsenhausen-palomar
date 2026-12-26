/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSeriesWeights

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ x y u v : ℝ}
theorem cheb_mirror (n : ℕ) (x : ℝ) : cheb n (-x) = (-1:ℝ)^n*cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih ik =>
    rw [recur,recur,ih,ik,pow_succ,pow_succ];ring



theorem cheb_bounded (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |cheb n x| ≤ 1 := by
  rw [basis (abs_le.mp hx)]
  exact Real.abs_cos_le_one _
theorem small_extension {x : ℝ} (hl : 1 ≤ x) (hu : x ≤ 1.001) (n : ℕ) (hn : n ≤ 10) :
    |cheb n x| ≤ 1+0.0012*(n:ℝ)^2 ∧
    |cheb (n+1) x-cheb n x| ≤ 0.0012*(2*(n:ℝ)+1) := by
  induction n with
  | zero =>
    simp only [cheb,abs_one,Nat.cast_zero]
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have h₃ : |cheb (n+1) x| ≤ 1+0.0012*((n:ℝ)+1)^2 := by
      linarith only [(abs_sub_abs_le_abs_sub (cheb (n+1) x) (cheb n x)),h₁,h₂]
    have he : |cheb (n+1) x| ≤ 1.2 := by
      have ht : (n:ℝ)+1 ≤ 10 := by exact_mod_cast hn
      nlinarith [(show (0:ℝ) ≤ n by positivity)]
    rw [Nat.cast_succ]
    refine ⟨h₃,?_⟩
    rw [recur,show 2*x*cheb (n+1) x-cheb n x-cheb (n+1) x =
      2*(x-1)*cheb (n+1) x+(cheb (n+1) x-cheb n x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*(x-1))]
    nlinarith


def auxT : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n+2, z => 2*z*auxT (n+1) z-auxT n z

theorem aux_step (n : ℕ) (z : ℝ) :
    auxT (n+2) z = 2*z*auxT (n+1) z-auxT n z := by rw [auxT]

theorem aux_link (n : ℕ) (z : ℝ) :
    auxT (n+2) z = 2*cheb (n+1) z+auxT n z := by
  induction n using Nat.twoStepInduction with
  | zero => simp [auxT,cheb]
  | one => simp [auxT,cheb];ring
  | more n ih ik =>
    rw [aux_step (n+2),recur (n+1),ik,ih]
    linarith only [aux_step n z,ih]

theorem derivative_cheb (n : ℕ) (z : ℝ) :
    HasDerivAt (cheb n) ((n:ℝ)*auxT n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [auxT] using (show HasDerivAt (cheb 0) 0 z from hasDerivAt_const z 1)
  | one => simpa [auxT] using (show HasDerivAt (cheb 1) 1 z from hasDerivAt_id' z)
  | more n ih ik =>
    convert ((((hasDerivAt_id' z).const_mul 2).mul ik).sub ih) using 1
    · rfl
    push_cast
    linear_combination ((n:ℝ)+1)*aux_step n z + aux_link n z

theorem aux_bound (n : ℕ) {z R : ℝ} (hr : 1 ≤ R)
    (hb : ∀ k, k ≤ n → |cheb k z| ≤ R) :
    |auxT n z| ≤ (n:ℝ)*R := by
  induction n using Nat.twoStepInduction with
  | zero => simp [auxT]
  | one => simpa [auxT] using hr
  | more n ih _ =>
    rw [aux_link]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    linarith only [ih (fun k hk => hb k (by omega)),hb (n+1) (by omega)]


theorem extension {x : ℝ} (hx : |x| ≤ 1.001) (n : ℕ) (hn : n ≤ 10) :
    |cheb n x| ≤ 1.12 := by
  rcases le_total |x| 1 with hi|hi
  · exact (cheb_bounded _ hi).trans (by norm_num)
  have hh := (small_extension hi hx n hn).1
  have he : |cheb n (|x|)| = |cheb n x| := by
    rcases le_total 0 x with hs|hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs,cheb_mirror,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [he] at hh
  nlinarith [(show (n:ℝ) ≤ 10 by exact_mod_cast hn), (show 0 ≤ (n:ℝ) by positivity)]

theorem weighted (h : |x| ≤ 1.001) (k : Fin 11) :
    |cheb k.val x| ≤ (gate k.val:ℝ)/25 := by
  rw [gate];split
  · rename_i he;rw [he];norm_num [cheb]
  · exact (extension h _ (by omega)).trans (by norm_num)

theorem differentiable_bound (h : |x| ≤ 1.001) (k : Fin 11) :
    ‖(k.val:ℝ)*auxT k.val x‖ ≤ (k.val:ℝ)^2*((derivativeGate k.val:ℝ)/25) := by
  rw [Real.norm_eq_abs,derivativeGate];split
  · rename_i he;rw [he];norm_num [auxT]
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have ha := aux_bound k.val (by norm_num : (1:ℝ) ≤ 1.12) (fun _ hk => extension h _ (by omega))
    exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans_eq (by push_cast;ring)

theorem weighted_difference (hx : |x| ≤ 1.001) (hy : |y| ≤ 1.001) (k : Fin 11) :
    |cheb k.val x-cheb k.val y| ≤
      (k.val:ℝ)^2*((derivativeGate k.val:ℝ)/25)*|x-y| := by
  have h := (convex_Icc (-1.001:ℝ) 1.001).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (derivative_cheb k.val z).hasDerivWithinAt)
    (fun z hz => differentiable_bound (abs_le.mpr hz) k)
    (abs_le.mp hy) (abs_le.mp hx)
  simpa only [Real.norm_eq_abs] using h


end Wits.Gaussian.V14.Inward.Arc

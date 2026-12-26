/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleBinary

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

theorem fixed_start (hx : -200 ≤ x) (hu : x ≤ 0) :
    let a := cents (eval43 (round (x/1024)))
    0 ≤ a ∧ a ≤ exp (x/1024) ∧ exp (x/1024)-a ≤ 3*unitErr := by
  let z := snapped (x/1024)
  obtain ⟨h1,h2⟩ := fixed_base hx hu
  have h3 : exp z ≤ exp (x/1024) := Real.exp_le_exp.mpr h2
  have h4 := exp_move h2 (by linarith)
  have h5 := (round_interval (x/1024)).2
  have hl : partialSum z 44 ≤ exp z := exp_43_lo (h1.trans (by norm_num))
  have hh : exp z < partialSum z 44+unitErr := exp_43_hi h1
  have hq : 0 ≤ partialSum z 44 := by
    have hb : -0.2 ≤ z := (abs_le.mp h1).1
    linarith only [Real.add_one_le_exp z,hb,hh,unit_small]
  obtain ⟨hs,hs'⟩ := round_interval (partialSum z 44)
  rw [eval_exact]
  change 0 ≤ snapped (partialSum z 44) ∧ snapped (partialSum z 44) ≤ exp (x/1024) ∧
    exp (x/1024)-snapped (partialSum z 44) ≤ 3*unitErr
  refine ⟨round_pos hq,hs.trans (hl.trans h3),?_⟩
  change exp (x/1024) - exp z ≤ x/1024-z at h4
  change x/1024 < z+unitErr at h5
  linarith only [h4,h5,hh,hs']

theorem square_loss (h1 : 0 ≤ x) (h2 : x ≤ y) (h3 : y ≤ 1) :
    0 ≤ snapped (x^2) ∧ snapped (x^2) ≤ y^2 ∧
    y^2-snapped (x^2) ≤ 2*(y-x)+unitErr := by
  obtain ⟨h4,h5⟩ := round_interval (x^2)
  refine ⟨round_pos (sq_nonneg _),h4.trans (pow_le_pow_left₀ h1 h2 _),?_⟩
  nlinarith only [h5,mul_le_mul_of_nonneg_right (show y+x ≤ 2 by linarith) (sub_nonneg.mpr h2)]

theorem square_iter {a : ℤ} (h1 : 0 ≤ cents a) (h2 : cents a ≤ y) (h3 : y ≤ 1)
    (h4 : y-cents a ≤ 3*unitErr) (n : ℕ) :
    0 ≤ cents (iterateSq a n) ∧ cents (iterateSq a n) ≤ y^(2^n) ∧
    y^(2^n)-cents (iterateSq a n) ≤ (4*(2:ℝ)^n-1)*unitErr := by
  induction n with
  | zero => simp only [iterateSq,pow_zero,pow_one];exact ⟨h1,h2,by linarith⟩
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := square_loss ih.1 ih.2.1 (pow_le_one₀ (h1.trans h2) h3)
    rw [square_formula,pow_succ (2:ℕ),pow_mul,pow_succ (2:ℝ)]
    exact ⟨ha,hb,by linarith only [hc,ih.2.2]⟩

theorem lower_exponential (hx : -200 ≤ x) (hu : x ≤ 0) :
    0 ≤ cents (expLo x) ∧ cents (expLo x) ≤ exp x ∧
    exp x - cents (expLo x) < 10000*unitErr := by
  obtain ⟨h1,h2,h3⟩ := fixed_start hx hu
  have hh := square_iter h1 h2 (Real.exp_le_one_iff.mpr (by linarith)) h3 10
  rw [← Real.exp_nat_mul,show ((↑(2^10:ℕ)):ℝ)*(x/1024) = x by norm_num;ring] at hh
  exact ⟨hh.1,hh.2.1,lt_of_le_of_lt hh.2.2
    (mul_lt_mul_of_pos_right (by norm_num) unit_positive)⟩

end Wits.Gaussian.Reference.Rule

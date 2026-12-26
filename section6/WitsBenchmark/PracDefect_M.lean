/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracOuterMass

@[expose] public section

/-! ### PracDefect -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

variable {p q : Side}

structure Population (μ ν σ τ : Measure ℝ) (a m n w b : ℝ) (p q : Side) : Prop where
  mix : Mix μ ν σ τ a m n
  inside : Band ν w b
  forward : Far σ 1 p
  reverse : Far τ (-1) q
  massPos : m ≤ p.ratio*a
  massNeg : n ≤ q.ratio*a
  backPos : b ≤ p.back
  backNeg : 2*w-b ≤ q.back

def extCoeff (s : Side) (w t : ℝ) := s.dist-t-w^2/(s.dist-2*w)

theorem Mix.delta (hs : Mix μ ν σ τ a m n) (z : ℝ) :
    post μ z-post ν z = pull μ ν σ m 1 z-pull μ ν τ n (-1) z := by
  have hz := Zpos μ z
  have hn := Zpos ν z
  have he : post μ z * Z μ z = M μ z := div_mul_cancel₀ _ hz.ne'
  have he' : post ν z * Z ν z = M ν z := div_mul_cancel₀ _ hn.ne'
  apply (mul_right_cancel₀ hz.ne')
  rw [sub_mul,sub_mul,he,pull,pull,div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne',
    hs.first,hs.normal,← he',distance,distance]
  ring

theorem post_mismatch (μ : Measure ℝ) [IsProbabilityMeasure μ] (z t : ℝ) :
    (deriv (post μ) z+(post μ z-t)^2)*Z μ z = loss μ z t := by
  rw [(posterior_variance μ z).deriv,add_mul,div_mul_cancel₀ _ (Zpos _ _).ne',projection μ z t,
    sub_sq_comm]

theorem Population.variance (h : Population μ ν σ τ a m n w b p q) (z : ℝ) :
    extCoeff p w (post ν z)*pull μ ν σ m 1 z +
    extCoeff q w (-post ν z)*pull μ ν τ n (-1) z ≤
    (post μ z-post ν z)^2 + (deriv (post μ) z-deriv (post ν) z) := by
  have h1 := h.forward.debit (by norm_num) h.inside z
  have h2 := h.reverse.debit (by norm_num) h.inside z
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  have hz := Zpos μ z
  have hv : deriv (post ν) z*Z ν z = loss ν z (post ν z) := by
    rw [(posterior_variance ν z).deriv,div_mul_cancel₀ _ (Zpos _ _).ne']
  have hd := post_mismatch μ z (post ν z)
  rw [h.mix.error,← hv] at hd
  have he := congrArg (fun y => deriv (post ν) z*y) (h.mix.normal z)
  apply le_of_mul_le_mul_right _ hz
  unfold pull extCoeff
  rw [add_mul,mul_assoc _ (_ / _),mul_assoc _ (_ / _),
    div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  linarith only [hd,he,mul_le_mul_of_nonneg_left h1 h.mix.pos,
    mul_le_mul_of_nonneg_left h2 h.mix.neg]

theorem Population.growth (h : Population μ ν σ τ a m n w b p q) (z : ℝ) :
    |post μ z| ≤ 2*|z|+4 ∧ 0 ≤ deriv (post μ) z ∧ deriv (post μ) z ≤ (|z|+4)^2 := by
  have hh := local_loss h.inside h.mix.mass (h.mix.major z).1
  rw [projection μ z z] at hh
  have hz := Zpos μ z
  have hl : (post μ z-z)^2 ≤ (|z|+4)^2 := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hh,loss_nonneg μ z (post μ z)]
  have ht : |post μ z-z| ≤ |z|+4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs]
  rw [(posterior_variance μ z).deriv]
  refine ⟨?_,div_nonneg (loss_nonneg _ _ _) hz.le,(div_le_iff₀ hz).mpr ?_⟩
  · linarith only [ht,
      show |post μ z| ≤ |post μ z-z|+|z| from by simpa using abs_add_le (post μ z-z) z]
  linarith only [hh,mul_nonneg (sq_nonneg (z-post μ z)) hz.le]

end Wits.Gaussian.Local.Scatter
end
end

/-! ### PracLinear -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

theorem lin_dist (σ : Measure ℝ) [IsProbabilityMeasure σ] (z t : ℝ)
    (he : |e|=1) : 2*(|z|+4)*distance σ e z t ≤
      loss σ z z + ((|z|+4)^2+2*(|z|+4)*e*(z-t))*Z σ z := by
  rw [distance_id,← integral_const_mul,loss,Z,← integral_const_mul,
    ← integral_add (loss_int _ _ _) ((Zint _ _).const_mul _)]
  apply integral_mono ((distance_int σ e z t).const_mul _)
    ((loss_int σ z z).add ((Zint σ z).const_mul _))
  intro u
  simp only [Pi.add_apply]
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Wpos z u).le
  have h1 := sq_nonneg (u-z-(|z|+4)*e)
  have h2 : ((|z|+4)*e)^2 = (|z|+4)^2 := by rw [mul_pow,← sq_abs e,he,one_pow,mul_one]
  linarith only [h1,h2]

theorem linear_pull (hs : Band ν w b) (ha : 0.034 ≤ a) (hn : a*Z ν z ≤ Z μ z)
    (hm : 0 ≤ m) (hl : m*loss σ z z ≤ loss μ z z) (hz : m*Z σ z ≤ Z μ z)
    (he : |e|=1) : pull μ ν σ m e z ≤ 2*|z|+6 := by
  have h1 := mul_le_mul_of_nonneg_left (lin_dist σ z (post ν z) he) hm
  have h2 : e*(z-post ν z) ≤ |z|+2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,he,one_mul]
    linarith [hs.abs_mean z,hs.cap,abs_sub z (post ν z)]
  have h3 := mul_le_mul_of_nonneg_left h2
    (by have := Zpos σ z; positivity : 0 ≤ 2*(|z|+4)*(m*Z σ z))
  have h4 := mul_le_mul_of_nonneg_left hz
    (by positivity : 0 ≤ (|z|+4)^2+2*(|z|+4)*(|z|+2))
  rw [pull,div_le_iff₀ (Zpos μ z)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(|z|+4))
  linarith only [h1,h3,h4,hl,local_loss hs ha hn]

def L (s : Side) (w z : ℝ) :=
  min (2*z+6) ((max s.dist (z+1)+2*w)*s.ratio*
    exp (((z+2*w)^2-(max (s.dist-z) 0)^2)/2))

def N (s : Side) (w z : ℝ) :=
  (s.dist+2*w)*s.ratio*exp (((z+2*w)^2-(s.dist+z)^2)/2)

end Wits.Gaussian.Local.Scatter
end
end

/-! ### PracPeak -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

theorem descending (hw : 0 < w) (hx : 1 ≤ x) (ht : y+1 ≤ x) (hz : x ≤ z) :
    (z+2*w)*W y z ≤ (x+2*w)*W y x := by
  have h1 : z-x ≤ ((z-y)^2-(x-y)^2)/2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ z+x-2*y-2)]
  let a := ((z-y)^2-(x-y)^2)/2
  have h2 : 1+(z-x) ≤ exp a := by unfold a;linarith only [h1,Real.add_one_le_exp (((z-y)^2-(x-y)^2)/2)]
  have h3 : z+2*w ≤ (x+2*w)*exp a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by linarith))
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0 ≤ x+2*w-1)]
  apply le_trans (mul_le_mul_of_nonneg_right h3 (Wpos y z).le)
  rw [mul_assoc,W,W,← Real.exp_add]
  unfold a
  exact le_of_eq (by ring_nf)

theorem kernel_peak (hw : 0 < w) (hd : 4.2 ≤ D) (hz : D ≤ z) (y : ℝ) :
    (z+2*w)*W y z ≤ (max D (y+1)+2*w)*exp (-((max (D-y) 0)^2)/2) := by
  have hi (u : ℝ) (hu : D ≤ u) : W y u ≤ exp (-((max (D-y) 0)^2)/2) := by
    apply Real.exp_le_exp.mpr
    have ht : max (D-y) 0 ≤ |u-y| := max_le (by linarith [le_abs_self (u-y)]) (abs_nonneg _)
    have hh := pow_le_pow_left₀ (le_max_right _ _) ht 2
    rw [sq_abs] at hh
    linarith
  have h1 := le_max_left D (y+1)
  rcases le_total z (max D (y+1)) with h|h
  · exact mul_le_mul (add_le_add h le_rfl) (hi _ hz) (Wpos _ _).le (by linarith)
  exact le_trans (descending hw (by linarith) (le_max_right _ _) h)
    (mul_le_mul_of_nonneg_left (hi _ h1) (by linarith))

theorem Far.kernel {s : Side} (he : Far σ e s) (h1 : |e|=1) (hs : Band ν w b) (z : ℝ) :
    distance σ e z (post ν z) ≤
      (max s.dist (e*z+1)+2*w)*exp (-((max (s.dist-e*z) 0)^2)/2) := by
  rw [distance_id]
  refine le_trans (integral_mono_ae (distance_int _ _ _ _)
    (integrable_const (μ := σ) ((max s.dist (e*z+1)+2*w)*exp (-((max (s.dist-e*z) 0)^2)/2))) ?_)
      (le_of_eq (by rw [integral_const,probReal_univ,one_smul]))
  filter_upwards [he] with u hu
  have ht : W (e*z) (e*u) = W z u := by
    rw [W,W,← mul_sub,mul_pow,← sq_abs e,h1,one_pow,one_mul]
  have hi := kernel_peak hs.pos s.far hu (e*z)
  rw [ht] at hi
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Wpos _ _).le) hi
  have hh := neg_le_abs (e*post ν z)
  rw [abs_mul,h1,one_mul] at hh
  linarith only [hh,hs.abs_mean z]

end Wits.Gaussian.Local.Scatter
end
end

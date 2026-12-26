/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathACForce

@[expose] public section

/-! ### V13EndPathACTrunc -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def cutRow60 (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  shortRow false (fitted0 θ) x (realSignal θ i x)
def jump60 (θ : ℝ) (k : Fin 12) :=
  cutRow60 θ k.castSucc (seam θ k)-cutRow60 θ k.succ (seam θ k)
def seam60 (θ : ℝ) (k : Fin 12) :=
  sourcePdf (seam θ k)*(cutSpeed θ k*jump60 θ k)
def body60 (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  sourceW (phaseCut θ) i x*(2*shortRow true (fitted0 θ)
    (pointW (phaseCut θ) i x) (cellSeries θ i x)*(ell i θ x).re)

theorem cJump_real (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    cJump false k θ = (jump60 θ k:ℂ) := by
  rw [cJump,phase_real_row ht,phase_real_row ht,←phase_cell_value ht,←phase_cell_value ht,
    (phase_endpoints θ k.castSucc).1,(phase_endpoints θ k.succ).2,jump60,Complex.ofReal_sub]
  rfl

theorem cSeam_real (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    (cSeam k θ).re = seam60 θ k := by
  have hn : diskNode k.castSucc θ 1 = (seam θ k:ℂ) := by
    simpa only [Complex.ofReal_one,(phase_endpoints θ k.castSucc).1] using!
      diskNode_real k.castSucc θ 1
  rw [cSeam,hn,cPdf_real,cJump_real ht,Complex.re_ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

theorem cBodyRow_real (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    (cBodyRow i θ x).re = body60 θ i x := by
  simp only [cBodyRow,real_phase_source,phase_real_row ht,Complex.re_ofReal_mul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,mul_zero,add_zero,sub_zero]
  rfl

theorem cBodyRow_continuous (ht : phaseOk τ) (i : Fin 13) : Continuous (cBodyRow i τ) := by
  have hs := joint_source (continuous_const (y:=τ)) (continuous_id (X:=ℝ)) i
  have hu := cRow_cont_param (continuous_const (y:=τ)) (continuous_id (X:=ℝ))
    (fun _ => phase_regular ht false) true i
  have he := joint_ell (continuous_const (y:=τ)) Complex.continuous_ofReal
    (fun _ => length_nonzero ht i)
  exact hs.mul ((continuous_const.mul hu).mul he)

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V14BridgeWideTaylor -/
section
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Wide
open V13.FixedPath
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

def poly (p : Fin 29 → ℝ) (r : ℝ) := ∑ j, p j*r^j.val

theorem taylor :
    ∃ p : Fin 29 → ℝ, (∀ j, |p j| ≤ 10^8) ∧ ∀ r : ℝ, |r| ≤ 1 →
      |truncForce (pinned+0.00026*r) - poly p r| ≤ 5e-27 := by
  obtain ⟨F,h⟩ := truncForce_disk
  let p : Fin 29 → ℝ := fun j => (0.2275:ℝ)^j.val * tcoeff F j.val
  refine ⟨p,?_,?_⟩
  · intro j
    dsimp [p]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (0.2275:ℝ)^j.val)]
    have ha : (0.2275:ℝ)^j.val ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.2275) (by norm_num)
    have hb : (3.5:ℝ)⁻¹^j.val ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3.5⁻¹) (by norm_num)
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans
      ((h.coefficient j.val).trans (mul_le_of_le_one_right (by positivity) hb))
  intro r hr
  have he : poly p r = truncW F 29 (0.2275*r) := by
    rw [poly,truncW,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [p]
    rw [mul_pow]
    ring
  have ht := series_tail h (x:=0.2275*r) (r:=0.2275) (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.2275)]
    exact mul_le_of_le_one_right (by norm_num) hr) (by norm_num) 29
  rw [centerRow,show (0.004:ℝ)/3.5*(0.2275*r) = 0.00026*r by ring] at ht
  rw [he]
  exact ht.trans (by norm_num)

theorem powers {r : ℝ} (hr : |r| ≤ 1) (n : ℕ) :
    |r^n - (0:ℝ)^n| ≤ |r| := by
  cases n with
  | zero => simp
  | succ n =>
    rw [zero_pow (by omega : n+1 ≠ 0),sub_zero,pow_succ,abs_mul,abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)

theorem sum29 {a : Fin 29 → ℝ} {e : ℝ} (h : ∀ i, |a i| ≤ e) :
    |∑ i, a i| ≤ 29*e := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i

def slope (i : Fin 29) : ℝ := if i=1 then 5.5316e-11 else 0

theorem linearize {p : Fin 29 → ℝ} (hc : ∀ j, |p j - slope j| ≤ 2e-14)
    {r : ℝ} (hr : |r| ≤ 1) :
    |poly p r - poly p 0 - 5.5316e-11*r| ≤ 5.8e-13*|r| := by
  let a (j : Fin 29) := (p j-slope j)*(r^j.val-(0:ℝ)^j.val)
  have hs : ∑ j, a j = poly p r - poly p 0 - 5.5316e-11*r := by
    simp only [a,sub_mul,mul_sub,Finset.sum_sub_distrib,poly]
    simp [slope,ite_mul]
    ring
  rw [←hs]
  refine (sum29 (e:=2e-14*|r|) ?_).trans (by linarith)
  intro i
  dsimp [a]
  rw [abs_mul]
  exact mul_le_mul (hc i) (powers hr _) (abs_nonneg _) (by norm_num)
end Wits.Gaussian.V14.Inward.Reach.Joint.Wide
end
end

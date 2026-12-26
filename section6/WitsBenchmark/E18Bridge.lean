/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Vary
public import WitsBenchmark.E18Panel

@[expose] public section

/-! Claim E.18. The first variation in physical coordinates (`Force.Family.terms`)
is the translated force `continuousForce` of the coefficient tables. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables Outer.Debit.Moving Outer.Debit.Moving.Trial

/-! ### Derivatives of the polynomial tables -/

section deriv
variable {f g : ℂ → ℂ} {f' g' w : ℂ}

theorem dot_deriv (hf : HasDerivAt f f' w) (k : ℕ) (l : List ℤ) :
    HasDerivAt (fun w => dotC (fun k => T k (f w)) k l) (f'*dotC (fun k => D k (f w)) k l) w := by
  induction l generalizing k with
  | nil => simpa [dotC] using hasDerivAt_const w (0:ℂ)
  | cons a l ih =>
    have h := (((T_deriv k (f w)).comp w hf).mul_const (Outer.ordinate a:ℂ)).add (ih (k+1))
    refine HasDerivAt.congr_deriv (h) (Eq.symm ?_)
    rw [dotC]
    ring

theorem poly_deriv (hf : HasDerivAt f f' w) (hg : HasDerivAt g g' w) (k : ℕ)
    (p : Outer.Polynomial) :
    HasDerivAt (fun w => polyC (fun k => T k (f w)) (fun k => T k (g w)) k p)
      (f'*polyC (fun k => D k (f w)) (fun k => T k (g w)) k p+
        g'*polyC (fun k => T k (f w)) (fun k => D k (g w)) k p) w := by
  induction p generalizing k with
  | nil => simpa [polyC] using hasDerivAt_const w (0:ℂ)
  | cons l p ih =>
    have h := (((T_deriv k (g w)).comp w hg).mul (dot_deriv hf 0 l)).add (ih (k+1))
    refine HasDerivAt.congr_deriv (h) (Eq.symm ?_)
    rw [polyC,polyC]
    simp only [Function.comp_apply]
    ring
end deriv

/-- The derivative of a cut in the phase variable. -/
theorem cut_deriv (l : List ℤ) (x : ℝ) :
    HasDerivAt (fun x => cutPos x l) (dotC (fun k => D k x) 0 l).re x := by
  have h := (dot_deriv (hasDerivAt_id' (x:ℂ)) 0 l).real_of_complex
  rw [one_mul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only
  rw [dot_real,Complex.ofReal_re]
  rfl

theorem cut_rate (l : List ℤ) (x d : ℝ) :
    (dotC (fun k => D k x) 0 l).re*d = cutVel x d l := by
  have h := congrArg Complex.re (dot_tangent x d 0 l)
  rw [Complex.re_ofReal_mul,Complex.ofReal_re] at h
  rw [mul_comm]
  exact h

/-! ### One cell -/

def middle (l r z : ℝ) := blend l r z

theorem unit_arg {l r : ℝ} (h : l < r) (z : ℝ) : 2*(blend l r z-l)/(r-l)-1 = z := by
  have hn : r-l ≠ 0 := by linarith only [h]
  rw [blend]
  field_simp
  ring

theorem cell_integral {l r : ℝ} (h : l < r) (A : ℝ → ℝ) :
    ∫ s in l..r, A s = ∫ z in (-1:ℝ)..1, (r-l)/2*A (blend l r z) := by
  have hn : (r-l)/2 ≠ 0 := by linarith only [h]
  have hs (z : ℝ) : blend l r z = (r-l)/2*z+(l+r)/2 := by rw [blend]; ring
  simp only [hs]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add A hn,
    smul_eq_mul,mul_inv_cancel_left₀ hn]
  congr 1 <;> ring

theorem dens_classical (x : ℝ) :
    Central.dens Reference.classical x = Bernstein.Arithmetic.normal (x/5)/5 := by
  have hd : Central.dens Reference.classical x = (Real.sqrt (2*Real.pi*5^2))⁻¹*Real.exp (-(x-0)^2/(2*5^2)) := rfl
  rw [hd]
  unfold Bernstein.Arithmetic.normal Bernstein.Arithmetic.unit
  simp only [sub_zero]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
  have he : -(x/5)*(x/5)/2 = -x^2/(2*5^2) := by ring
  rw [he]
  field_simp

theorem density_dens (l r z : ℝ) :
    Bernstein.Tables.density l r z = (r-l)/2*Central.dens Reference.classical (blend l r z) := by
  rw [Bernstein.Tables.density,dens_classical]
  ring

theorem dens_cont : Continuous (Central.dens Reference.classical) := by
  unfold Central.dens gaussianPDFReal
  fun_prop

/-- The source integral of a function of the policy, cell by cell. -/
theorem source_integral {m : ℕ} {a : Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial}
    {x L : ℝ} (h0 : a 0 = -L) (hL : a (Fin.last (m+1)) = L)
    (ha : ∀ i : Fin (m+1), a i.castSucc < a i.succ) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ s, F (basic a P x s) ∂(mu Reference.classical L) =
      ∑ i : Fin (m+1), ∫ z in (-1:ℝ)..1,
        Bernstein.Tables.density (a i.castSucc) (a i.succ) z*F (Outer.trial (P i) x z) := by
  have hm : StrictMono a := Fin.strictMono_iff_lt_succ.mpr ha
  let G : ℝ → ℝ := fun s => F (basic a P x s)*Central.dens Reference.classical s
  have hv : ((⟨Reference.classical.σ^2,sq_nonneg _⟩ : NNReal)) ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    change (5:ℝ)^2 = 0 at h'
    norm_num at h'
  have h₁ : ∫ s, F (basic a P x s) ∂(mu Reference.classical L) = ∫ s in (-L)..L, G s := by
    have hle : -L ≤ L := by
      rw [←h0,←hL]; exact hm.monotone (Fin.zero_le _)
    rw [mu,←integral_indicator measurableSet_Icc,Parameters.source,
      integral_gaussianReal_eq_integral_smul hv,intervalIntegral.integral_of_le hle,
      ←integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc (-L) L
    · simp only [indicator_of_mem hs,smul_eq_mul,G,Central.dens]
      ring
    simp only [indicator_of_notMem hs,smul_zero]
  have hu (i : Fin (m+1)) {s : ℝ} (hs : s ∈ Ioc (a i.castSucc) (a i.succ)) :
      basic a P x s = u a P x i s := by
    unfold basic assemble
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hs _
    · intro j _ hj
      refine indicator_of_notMem (fun hc => ?_) _
      rcases lt_or_gt_of_ne hj with hj|hj
      · have := hm.monotone (Fin.castSucc_lt_iff_succ_le.mp (show j.castSucc < i.castSucc from hj))
        linarith only [this,hc.2,hs.1]
      · have := hm.monotone (Fin.castSucc_lt_iff_succ_le.mp (show i.castSucc < j.castSucc from hj))
        linarith only [this,hc.1,hs.2]
    · intro hn
      exact absurd (Finset.mem_univ i) hn
  have hz (i : Fin (m+1)) : Continuous (fun s => F (u a P x i s)*Central.dens Reference.classical s) := by
    refine (hF.comp ?_).mul dens_cont
    have ht : Continuous (fun z => Outer.trial (P i) x z) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      have h := (poly_deriv (hasDerivAt_const (z:ℂ) (x:ℂ)) (hasDerivAt_id' (z:ℂ)) 0
        (P i)).real_of_complex
      refine h.continuousAt.congr (Eventually.of_forall fun t => ?_)
      simp only
      rw [poly_real,Complex.ofReal_re]
      rfl
    unfold u
    exact ht.comp (by fun_prop)
  have hi (i : Fin (m+1)) : IntervalIntegrable G volume (a i.castSucc) (a i.succ) ∧
      ∫ s in a i.castSucc..a i.succ, G s = ∫ z in (-1:ℝ)..1,
        Bernstein.Tables.density (a i.castSucc) (a i.succ) z*F (Outer.trial (P i) x z) := by
    have he : ∀ s ∈ Ioc (a i.castSucc) (a i.succ), F (u a P x i s)*
        Central.dens Reference.classical s = G s := fun s hs => by
      simp only [G]; rw [hu i hs]
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha i).le]
      exact (((hz i).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun he
        measurableSet_Ioc
    rw [intervalIntegral.integral_of_le (ha i).le,←setIntegral_congr_fun measurableSet_Ioc he,
      ←intervalIntegral.integral_of_le (ha i).le,cell_integral (ha i)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [u]
    rw [unit_arg (ha i),density_dens]
    ring
  let b : ℕ → ℝ := fun k => if h : k < m+2 then a ⟨k,h⟩ else 0
  have hb (i : Fin (m+1)) : b i.val = a i.castSucc ∧ b (i.val+1) = a i.succ := by
    constructor
    · exact dif_pos (show i.val < m+2 by omega)
    · exact dif_pos (show i.val+1 < m+2 by omega)
  have h₂ := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := volume) (a := b)
    (n := m+1) fun k hk => by
      have h := (hi ⟨k,hk⟩).1
      rw [←(hb ⟨k,hk⟩).1,←(hb ⟨k,hk⟩).2] at h
      exact h
  have hb0 : b 0 = -L := by rw [←h0]; exact dif_pos (by omega)
  have hbn : b (m+1) = L := by rw [←hL]; exact dif_pos (by omega)
  rw [h₁,←hb0,←hbn,←h₂,Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hb i).1,(hb i).2]
  exact (hi i).2

end Wits.Gaussian.V14.Interpolation.Extension

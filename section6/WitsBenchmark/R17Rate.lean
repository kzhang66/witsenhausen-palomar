/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17Mesh

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 8: logarithmic derivatives in the observation, and
the mesh sum over all integers below the sum over a window with heavier end terms. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {ε r s a c h x y k l β c₀ c₁ k₀ κ : ℝ} {i j m : ℕ} {f g : ℝ → ℝ} {I : Set ℝ}

/-- `f ≥ 0` with `ε f' ≤ r f` on `I`. -/
def Rate (ε : ℝ) (I : Set ℝ) (r : ℝ) (f : ℝ → ℝ) : Prop := ∀ x ∈ I, 0 ≤ f x ∧ ∃ f', HasDerivAt f f' x ∧ ε*f' ≤ r*f x

theorem Rate.mul (hf : Rate ε I r f) (hg : Rate ε I s g) : Rate ε I (r+s) (fun x => f x*g x) := by
  intro x hx
  obtain ⟨f₀,f',d₁,b₁⟩ := hf x hx
  obtain ⟨g₀,g',d₂,b₂⟩ := hg x hx
  refine ⟨mul_nonneg f₀ g₀,_,d₁.mul d₂,?_⟩
  beta_reduce
  linarith only [mul_le_mul_of_nonneg_right b₁ g₀,mul_le_mul_of_nonneg_left b₂ f₀]
theorem Rate.mono (hf : Rate ε I r f) (h : r ≤ s) : Rate ε I s f := fun x hx => by
  obtain ⟨f₀,f',d₁,b₁⟩ := hf x hx
  exact ⟨f₀,f',d₁,b₁.trans (mul_le_mul_of_nonneg_right h f₀)⟩
theorem Rate.add (hf : Rate ε I r f) (hg : Rate ε I r g) : Rate ε I r (fun x => f x+g x) := by
  intro x hx
  obtain ⟨f₀,f',d₁,b₁⟩ := hf x hx
  obtain ⟨g₀,g',d₂,b₂⟩ := hg x hx
  exact ⟨add_nonneg f₀ g₀,_,d₁.add d₂,by beta_reduce;linarith only [b₁,b₂]⟩
theorem Rate.const (ε : ℝ) (I : Set ℝ) (hc : 0 ≤ c) : Rate ε I 0 (fun _ => c) := fun x _ => ⟨hc,0,hasDerivAt_const x c,by linarith only⟩
theorem Rate.expo (ε : ℝ) (I : Set ℝ) (c : ℝ) : Rate ε I (ε*c) (fun x => Real.exp (c*x)) := fun x _ =>
  ⟨(Real.exp_pos _).le,Real.exp (c*x)*c,by simpa using ((hasDerivAt_id' x).const_mul c).exp,by linarith only⟩
theorem Rate.congr (hf : Rate ε I r f) (h : ∀ x, g x = f x) : Rate ε I r g := by
  have : g = f := funext h
  rwa [this]
theorem Rate.sub (hf : Rate ε I r f) {J : Set ℝ} (h : J ⊆ I) : Rate ε J r f := fun x hx => hf x (h hx)

theorem Rate.go (hf : Rate 1 I r f) (hh : 0 ≤ h) (hI : Set.Icc x (x+h) ⊆ I) : f (x+h) ≤ Real.exp (r*h)*f x := by
  have ha : AntitoneOn (fun z => Real.exp (-r*z)*f z) (Set.Icc x (x+h)) := by
    have hd (z : ℝ) (hz : z ∈ Set.Icc x (x+h)) : ∃ d, HasDerivAt (fun z => Real.exp (-r*z)*f z) d z ∧ d ≤ 0 := by
      obtain ⟨f₀,f',d₁,b₁⟩ := hf z (hI hz)
      have e : HasDerivAt (fun z : ℝ => Real.exp (-r*z)) (Real.exp (-r*z)*(-r)) z := by simpa using ((hasDerivAt_id' z).const_mul (-r)).exp
      refine ⟨_,e.mul d₁,?_⟩
      have := mul_le_mul_of_nonneg_left b₁ (Real.exp_pos (-r*z)).le
      linarith only [this]
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro z hz;obtain ⟨d,h₁,_⟩ := hd z hz;exact h₁.continuousAt.continuousWithinAt
    · intro z hz;obtain ⟨d,h₁,_⟩ := hd z (interior_subset hz);exact h₁.differentiableAt.differentiableWithinAt
    intro z hz
    obtain ⟨d,h₁,h₂⟩ := hd z (interior_subset hz)
    rw [h₁.deriv];exact h₂
  have := ha (left_mem_Icc.mpr (by linarith only [hh])) (right_mem_Icc.mpr (by linarith only [hh])) (by linarith only [hh])
  have e : Real.exp (r*h)*f x = Real.exp (r*(x+h))*(Real.exp (-r*x)*f x) := by rw [←mul_assoc,←Real.exp_add];ring_nf
  have e' : f (x+h) = Real.exp (r*(x+h))*(Real.exp (-r*(x+h))*f (x+h)) := by rw [←mul_assoc,←Real.exp_add];ring_nf;rw [Real.exp_zero,one_mul]
  rw [e,e']
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
theorem Rate.flip (hf : Rate (-1) I r f) : Rate 1 (Neg.neg ⁻¹' I) r (fun x => f (-x)) := by
  intro x hx
  obtain ⟨f₀,f',d₁,b₁⟩ := hf (-x) hx
  refine ⟨f₀,-f',?_,by linarith only [b₁]⟩
  have := d₁.comp x (hasDerivAt_neg x)
  simpa using! this
theorem Rate.back (hf : Rate (-1) I r f) (hh : 0 ≤ h) (hI : Set.Icc (x-h) x ⊆ I) : f (x-h) ≤ Real.exp (r*h)*f x := by
  have := hf.flip.go (x:=-x) hh (fun z hz => hI ⟨by linarith only [hz.2],by linarith only [hz.1]⟩)
  rw [neg_neg,show -(-x+h) = x-h by ring] at this
  exact this

/-! ### Window -/
theorem window {T : ℤ → ℝ} {ρ₁ ρ₂ : ℝ} (hT : ∀ n, 0 ≤ T n) (sT : Summable T) (n₀ : ℤ) (N : ℕ) (hN : 0 < N)
    (r₀ : 0 ≤ ρ₁) (r₁ : ρ₁ < 1) (s₀ : 0 ≤ ρ₂) (s₁ : ρ₂ < 1) (h₁ : ∀ n ≤ n₀, T (n-1) ≤ ρ₁*T n) (h₂ : ∀ n, n₀+N-1 ≤ n → T (n+1) ≤ ρ₂*T n) :
    ∑' n, T n ≤ (∑ m ∈ Finset.range N, T (n₀+m))+ρ₁/(1-ρ₁)*T n₀+ρ₂/(1-ρ₂)*T (n₀+N-1) := by
  have a₁ (J : ℕ) : T (n₀-J) ≤ ρ₁^J*T n₀ := by
    induction J with
    | zero => simp
    | succ J ih =>
      have := h₁ (n₀-J) (by omega)
      rw [show n₀-((J+1:ℕ):ℤ) = n₀-J-1 by push_cast;ring,pow_succ]
      linarith only [this,mul_le_mul_of_nonneg_left ih r₀]
  have a₂ (J : ℕ) : T (n₀+N-1+J) ≤ ρ₂^J*T (n₀+N-1) := by
    induction J with
    | zero => simp
    | succ J ih =>
      have := h₂ (n₀+N-1+J) (by omega)
      rw [show n₀+N-1+((J+1:ℕ):ℤ) = n₀+N-1+J+1 by push_cast;ring,pow_succ]
      linarith only [this,mul_le_mul_of_nonneg_left ih s₀]
  have key (J : ℕ) : ∑ m ∈ Finset.range (N+2*J), T (n₀-J+m) ≤ (∑ m ∈ Finset.range N, T (n₀+m))+
      (∑ m ∈ Finset.range J, ρ₁^(m+1))*T n₀+(∑ m ∈ Finset.range J, ρ₂^(m+1))*T (n₀+N-1) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [show N+2*(J+1) = N+2*J+1+1 by ring,sum_range_succ,sum_range_succ',sum_range_succ (fun m => ρ₁^(m+1)),sum_range_succ (fun m => ρ₂^(m+1))]
      have e₁ : ∑ m ∈ Finset.range (N+2*J), T (n₀-((J+1:ℕ):ℤ)+((m+1:ℕ):ℤ)) = ∑ m ∈ Finset.range (N+2*J), T (n₀-J+m) :=
        sum_congr rfl fun m _ => by congr 1;push_cast;ring
      have e₂ : n₀-((J+1:ℕ):ℤ)+((0:ℕ):ℤ) = n₀-((J+1:ℕ):ℤ) := by push_cast;ring
      have e₃ : n₀-((J+1:ℕ):ℤ)+((N+2*J+1:ℕ):ℤ) = n₀+N-1+((J+1:ℕ):ℤ) := by push_cast;ring
      rw [e₁,e₂,e₃]
      linarith only [ih,a₁ (J+1),a₂ (J+1)]
  have geo (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (J : ℕ) : ∑ m ∈ Finset.range J, ρ^(m+1) ≤ ρ/(1-ρ) := by
    have p : 0 < 1-ρ := sub_pos.mpr h₁
    rw [le_div_iff₀ p]
    have : ∀ J : ℕ, (∑ m ∈ Finset.range J, ρ^(m+1))*(1-ρ) = ρ-ρ^(J+1) := by
      intro J
      induction J with
      | zero => simp
      | succ J ih => rw [sum_range_succ,add_mul,ih,pow_succ ρ (J+1)];ring
    rw [this];linarith only [pow_nonneg h₀ (J+1)]
  refine sT.tsum_le_of_sum_le fun s => ?_
  obtain ⟨J,hJ⟩ : ∃ J : ℕ, ∀ n ∈ s, n₀-J ≤ n ∧ n < n₀+N+J := by
    refine ⟨∑ n ∈ s, (n-n₀).natAbs,fun n hn => ?_⟩
    have := single_le_sum (f:=fun n => (n-n₀).natAbs) (fun _ _ => Nat.zero_le _) hn
    (try simp only at this)
    omega
  have hs : s ⊆ (Finset.range (N+2*J)).image fun m : ℕ => n₀-J+m := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := hJ n hn
    exact Finset.mem_image.mpr ⟨(n-(n₀-J)).toNat,Finset.mem_range.mpr (by omega),by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hT _).trans ?_
  rw [sum_image (fun a _ b _ h => by simpa using h)]
  refine (key J).trans ?_
  have := mul_le_mul_of_nonneg_right (geo ρ₁ r₀ r₁ J) (hT n₀)
  have := mul_le_mul_of_nonneg_right (geo ρ₂ s₀ s₁ J) (hT (n₀+N-1))
  linarith only [this,mul_le_mul_of_nonneg_right (geo ρ₁ r₀ r₁ J) (hT n₀)]

/-! ### Derivatives of the one-variable constants -/
theorem half_d (c z : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (c*z)) (Real.exp (c*z)*c) z := by simpa using ((hasDerivAt_id' z).const_mul c).exp
def hA' (z : ℝ) := 0.8825*Real.exp (z/2)-0.325*Real.exp (-(z/2))
def hB' (z : ℝ) := 1.765*Real.exp (z/2)-2-3.5*Real.exp (-z)
def hD' (z : ℝ) := -(0.8825*Real.exp (-(z/2)))
theorem hA_deriv (z : ℝ) : HasDerivAt hA (hA' z) z := by
  have h := (((half_d (1/2) z).const_mul 1.765).sub_const 2).fun_add ((half_d (-(1/2)) z).const_mul 0.65)
  have e : (fun z => 1.765*Real.exp (1/2*z)-2+0.65*Real.exp (-(1/2)*z)) = hA := by funext z;unfold hA;ring_nf
  change HasDerivAt (fun z => 1.765*Real.exp (1/2*z)-2+0.65*Real.exp (-(1/2)*z)) _ z at h
  rw [e] at h
  refine HasDerivAt.congr_deriv h ?_
  unfold hA'
  ring_nf
theorem hB_deriv (z : ℝ) : HasDerivAt hB (hB' z) z := by
  have h := ((((half_d (1/2) z).const_mul 3.53).sub_const 4).fun_sub ((hasDerivAt_id' z).const_mul 2)).fun_add ((half_d (-1) z).const_mul 3.5)
  have e : (fun z => 3.53*Real.exp (1/2*z)-4-2*z+3.5*Real.exp (-1*z)) = hB := by funext z;unfold hB;ring_nf
  change HasDerivAt (fun z => 3.53*Real.exp (1/2*z)-4-2*z+3.5*Real.exp (-1*z)) _ z at h
  rw [e] at h
  refine HasDerivAt.congr_deriv h ?_
  unfold hB'
  ring_nf
theorem hD_deriv (z : ℝ) : HasDerivAt hD (hD' z) z := by
  have h := ((half_d (-(1/2)) z).const_mul 1.765).sub_const 2
  have e : (fun z => 1.765*Real.exp (-(1/2)*z)-2) = hD := by funext z;unfold hD;ring_nf
  rw [e] at h
  refine HasDerivAt.congr_deriv h ?_
  unfold hD'
  ring_nf
theorem hA'_abs (z : ℝ) : -(1.5*hA z) ≤ hA' z ∧ hA' z ≤ 1.5*hA z := by
  have h₁ := hA_up z
  have h₂ := hA_dn z
  unfold hA hA'
  constructor
  · linarith only [h₂]
  linarith only [h₁]
theorem hB'_abs (z : ℝ) : -(2*hB z)+0.96 ≤ hB' z ∧ hB' z ≤ 2*hB z-0.96 := by
  have h₁ := hB_up z
  have h₂ := hB_dn z
  unfold hB hB'
  constructor
  · linarith only [h₁]
  linarith only [h₂]

/-! ### Rates of the components -/
theorem rate_A (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (y₀ : 0 ≤ y) (k₀' : 0 ≤ k) : Rate ε I 1 (Ax k y) := by
  have h := ((Rate.const ε I y₀).mono (show (0:ℝ) ≤ 1 by norm_num)).add
    ((((Rate.const ε I (show 0 ≤ k*0.65*Real.exp (-y) by positivity)).mul (Rate.expo ε I 1))).mono (by rcases he with h|h <;> rw [h] <;> norm_num : _ ≤ (1:ℝ)))
  refine h.congr fun x => ?_
  unfold Ax hC
  rw [show -(y-x) = -y+1*x by ring,Real.exp_add];ring
theorem rate_A' (I : Set ℝ) (y₀ : 0 ≤ y) (k₀' : 0 ≤ k) : Rate (-1) I 0 (Ax k y) := by
  have h := (Rate.const (-1) I y₀).add
    ((((Rate.const (-1) I (show 0 ≤ k*0.65*Real.exp (-y) by positivity)).mul (Rate.expo (-1) I 1))).mono (by norm_num : _ ≤ (0:ℝ)))
  refine h.congr fun x => ?_
  unfold Ax hC
  rw [show -(y-x) = -y+1*x by ring,Real.exp_add];ring
theorem rate_S (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    Rate ε I 3 (Sx c₀ c₁ k₀ κ) := by
  have w₁ := ((Rate.const ε I h₀).mul (Rate.expo ε I (-k₀))).mono (s:=3) (by rcases he with h|h <;> rw [h] <;> linarith)
  have w₂ := ((Rate.const ε I h₁).mul (Rate.expo ε I κ)).mono (s:=3) (by rcases he with h|h <;> rw [h] <;> linarith)
  exact w₁.add w₂
theorem rate_BD (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (hy : 4.2 ≤ y) : Rate ε I 3 (fun x => y*hB (y-x)+hD (y-x)) := by
  intro x _
  have hd := (hasDerivAt_id' x).const_sub y
  have d₁ := ((hB_deriv (y-x)).comp x hd).const_mul y
  have d₂ := (hD_deriv (y-x)).comp x hd
  refine ⟨BD_pos hy _,_,d₁.add d₂,?_⟩
  obtain ⟨b₁,b₂⟩ := hB'_abs (y-x)
  have b₃ := hD_hB (y-x)
  have b₄ := hB_low (y-x)
  have y₀ : 0 ≤ y := by linarith only [hy]
  have b₅ := mul_le_mul_of_nonneg_left b₁ y₀
  have b₆ := mul_le_mul_of_nonneg_left b₂ y₀
  have b₇ : hD' (y-x) = -(1/2)*(hD (y-x)+2) := by unfold hD hD';ring
  have b₈ : 4.2*hB (y-x) ≤ y*hB (y-x) := mul_le_mul_of_nonneg_right hy (by linarith only [b₄])
  have b₉ : -2 ≤ hD (y-x) := by unfold hD;linarith only [Real.exp_pos (-((y-x)/2))]
  beta_reduce
  rcases he with h|h <;> rw [h]
  · linarith only [b₅,b₃,b₄,b₇,b₈,hy]
  linarith only [b₆,b₃,b₄,b₇,b₈,b₉,hy]
theorem rate_G (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    Rate ε I 3 (fun x => Gx k y (Sx c₀ c₁ k₀ κ x) x) := by
  have h := ((Rate.const ε I k₀').mul ((rate_S he I h₀ h₁ a₀ a₁ b₀ b₁).add (rate_BD he I hy))).mono (s:=3) (by norm_num)
  refine h.congr fun x => ?_
  unfold Gx;ring
theorem rate_H (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (k₀' : 0 ≤ k) : Rate ε I 1.5 (Hx k) := by
  intro x _
  refine ⟨Hx_nonneg k₀' x,_,(hA_deriv x).const_mul k,?_⟩
  obtain ⟨b₁,b₂⟩ := hA'_abs x
  have b₁ := mul_le_mul_of_nonneg_left b₁ k₀'
  have b₂ := mul_le_mul_of_nonneg_left b₂ k₀'
  unfold Hx
  rcases he with h|h <;> rw [h] <;> linarith only [b₁,b₂]
theorem rate_nd (ε c : ℝ) (hI : ∀ x ∈ I, -(ε*x) ≤ c) : Rate ε I c nd := fun x hx =>
  ⟨(nd_pos x).le,_,nd_deriv x,by have := mul_le_mul_of_nonneg_right (hI x hx) (nd_pos x).le;linarith only [this]⟩
theorem rate_M (ε c : ℝ) (i j : ℕ) (hI : ∀ x ∈ I, ε*(y*slope i j (β+y*x-y^2/2)) ≤ c) : Rate ε I c (fun x => mono i j (β+y*x-y^2/2)) := by
  intro x hx
  have h := ((((hasDerivAt_id' x).const_mul y).const_add β).sub_const (y^2/2))
  have h' := (mono_deriv i j (β+y*x-y^2/2)).comp x h
  refine ⟨(mono_pos _ _ _).le,_,h',?_⟩
  have := mul_le_mul_of_nonneg_right (hI x hx) (mono_pos i j (β+y*x-y^2/2)).le
  linarith only [this]

end Wits.Gaussian.V14.R17
end

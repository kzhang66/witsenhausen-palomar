/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17UpSum

@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 1: the paid amount at one observation above an
analytic function, at the exact gap `y`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v k y r β x S s q l c : ℝ} {m : ℕ}

theorem loB_low (x : ℝ) : -(1/2) ≤ loB x := by
  unfold loB
  refine le_min (by linarith only [sq_nonneg (max (x-1/4) 0)]) ?_
  linarith only [Real.add_one_le_exp (-x/2-1/8)]

/-- Far term of the near pair. -/
def Zf (x : ℝ) : ℝ := 0.0315*Real.exp (-4*x)
theorem Zf_pos (x : ℝ) : 0 < Zf x := by unfold Zf;positivity
theorem Zf_far (hy : 0 ≤ y) (hy' : y ≤ 12.1) (hx : 0 ≤ x) : 8*cab y*Real.exp (-4.2*(x+1.65))/0.9949 ≤ Zf x := by
  have h₁ : Real.exp (-(24*0.28875)) ≤ 0.000979 := by
    have := big_exp (z:=1.33475) (M:=0.000979) (L:=0.28875) 24 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    exact_mod_cast this
  have h₂ : Real.exp (-4.2*(x+1.65)) ≤ Real.exp (-(24*0.28875))*Real.exp (-4*x) := by
    rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [hx])
  have h₃ : cab y ≤ 4.0001 := by unfold cab;have : (y+0.5)/4.2 ≤ 3.0001 := (by rw [div_le_iff₀ (by norm_num)];norm_num;linarith only [hy']);linarith only [this]
  have h₄ := cab_pos hy
  have h₅ : Real.exp (-4.2*(x+1.65)) ≤ 0.000979*Real.exp (-4*x) := h₂.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  have h₆ := mul_le_mul h₃ h₅ (Real.exp_pos _).le (by norm_num)
  unfold Zf
  rw [div_le_iff₀ (by norm_num)]
  have := Real.exp_pos (-4*x)
  linarith only [h₆,this]

/-- The loss at the share `s`. -/
def Ls (k y S x s P : ℝ) : ℝ := s*(1-s)*(k*(S+y*hB x+hD x))+(1-s)*(k*hC x)+s*(k*hA (y-x)*P)

theorem low_mean (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y) (hy' : y ≤ 12.1)
    (hr : Real.exp β ≤ r) (x₀ : 0 ≤ x) (hx : x ≤ y+1.65) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (S₀ : 0 ≤ S) (hS : 0 ≤ y-x → (m+l)*hiA (y-x)-y*loB (y-x) ≤ S) (hS' : y-x < 0 → (m+l)/4+y/2 ≤ S) (hs : s = sig (β+y*x-y^2/2)) :
    y*s-Ls k y S x s (qm m l s)-Zf x ≤ post Φ x := by
  have sg : shareAt β y x = s := by rw [share_sig,hs]
  have s₀ : 0 ≤ s := by rw [hs];exact (sig_pos _).le
  have s₁ : s ≤ 1 := by rw [hs];exact (sig_lt _).le
  have q₀ : 0 ≤ 1-s := by linarith only [s₁]
  have y₀ : 0 ≤ y := by linarith only [hy]
  have k₀ : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have hb := hiB_le (z:=x) (by linarith only [x₀])
  rw [abs_of_nonneg x₀] at hb
  have hb := (le_max_left _ _).trans hb
  obtain ⟨_,_,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have k₁ := (h x ⟨x₀,hx⟩).1
  have t₀ := (Real.exp_pos β).le
  have k₂ := double_order hu hw (by linarith only [hy] : 1 ≤ y) t₀ hr x
  obtain ⟨g,m₀,m₁,⟨hDD,_⟩,_,hF⟩ := likelihood_box hu x
  obtain ⟨g',n₂,n₁,⟨hE,_⟩,hG,_⟩ := likelihood_box hw (x-y)
  rw [abs_of_nonneg x₀] at hF
  have hq := double_equation U V t₀ y x
  have ho := odds_shift β y x 0
  rw [zero_mul,add_zero,sub_zero] at ho
  have o₀ : 0 ≤ Adjacent.odds (Real.exp β) y x := by rw [ho];exact (Real.exp_pos _).le
  have sg' : lone (Adjacent.odds (Real.exp β) y x) = s := by rw [ho];exact sg
  have k₃ := low_real (e:=s) (f:=s) hu.pos hv o₀ hq (hu.lower _) (hw.lower _) m₀ m₁ n₂ n₁
    hDD hF hE hG s₀ sg'.ge sg'.le s₁ y₀ le_rfl le_rfl
  rw [max_self,min_self] at k₃
  have P := qm_range (m:=m) l₀ l₁ s₀ s₁
  have B := qm_bern (m:=m) l₀ l₁ s₀
  have A₀ : 0 ≤ hA (y-x) := by linarith only [hA_low (y-x)]
  have c₁ : -(hC x+s*(y*hB x+hD x)) ≤ min (loA x-y*s*hiB x) 0 := by
    refine le_min ?_ (by linarith only [(hC_pos x).le,mul_nonneg s₀ (BD_pos hy x)])
    have e : loA x = -hiA (-x) := hiA_neg x
    have := hiA_mix x s₀ s₁
    have := mul_le_mul_of_nonneg_left hb (mul_nonneg y₀ s₀)
    rw [e]
    linarith only [this,hiA_mix x s₀ s₁]
  have ab : |x-y| = |y-x| := abs_sub_comm _ _
  have c₂ : -(hA (y-x)*qm m l s+(1-s)*S) ≤ min (loA (x-y)+y*(1-s)*loB |x-y|) 0 := by
    have w₀ : 0 ≤ (1-s)*S := mul_nonneg q₀ S₀
    have w₁ : 0 ≤ hA (y-x)*qm m l s := mul_nonneg A₀ P.1
    refine le_min ?_ (by linarith only [w₀,w₁])
    have e : loA (x-y) = -hiA (y-x) := by rw [hiA_neg,neg_sub]
    rw [e,ab]
    have lb := mul_le_mul_of_nonneg_left (loB_low |y-x|) (mul_nonneg y₀ q₀)
    have hAA := hiA_le (y-x)
    rcases le_or_gt 0 (y-x) with d|d
    · have a₀ : 0 ≤ hiA (y-x) := le_trans (by linarith only [d]) (le_max_left _ _)
      have t₁ := mul_le_mul_of_nonneg_left B a₀
      have t₂ := mul_le_mul_of_nonneg_right hAA P.1
      have t₃ := mul_le_mul_of_nonneg_left (hS d) q₀
      rw [abs_of_nonneg d]
      linarith only [t₁,t₂,t₃]
    have t₃ := mul_le_mul_of_nonneg_left (hS' d) q₀
    have ml : 0 ≤ (m:ℝ)+l := by positivity
    rcases le_total 0 (hiA (y-x)) with a₀|a₀
    · have t₁ := mul_le_mul_of_nonneg_left B a₀
      have t₂ := mul_le_mul_of_nonneg_right hAA P.1
      have a₁ : hiA (y-x) ≤ 1/4 := by
        refine max_le (by linarith only [d]) ?_
        have : Real.exp ((y-x)/2-1/8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [d])
        linarith only [this]
      have t₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a₁ ml) q₀
      linarith only [t₁,t₂,t₃,t₄,lb]
    have t₄ := mul_nonneg q₀ ml
    linarith only [t₃,t₄,lb,a₀,w₁]
  have c₃ : -((hC x+s*(y*hB x+hD x))*(1-s)+(hA (y-x)*qm m l s+(1-s)*S)*s) ≤
      min (loA x-y*s*hiB x) 0*(1-s)+min (loA (x-y)+y*(1-s)*loB |x-y|) 0*s := by
    linarith only [mul_le_mul_of_nonneg_right c₁ q₀,mul_le_mul_of_nonneg_right c₂ s₀]
  have L₀ : 0 ≤ (hC x+s*(y*hB x+hD x))*(1-s)+(hA (y-x)*qm m l s+(1-s)*S)*s := by
    have := (hC_pos x).le
    have := BD_pos hy x
    have := P.1
    positivity
  have K₀ : 0 ≤ v/(1-v/2) := div_nonneg v₀ (by linarith only [hv])
  have c₄ := mul_le_mul_of_nonneg_left c₃ K₀
  have c₅ := mul_le_mul_of_nonneg_right hk L₀
  have c₆ := Zf_far y₀ hy' x₀
  unfold Ls
  linarith only [k₁,k₂,k₃,c₄,c₅,c₆]

/-- The subtracted part. -/
def Ns (k y S x s P : ℝ) : ℝ := y*s*(Ls k y S x s P+Zf x)

theorem low_paid (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y) (hy' : y ≤ 12.1)
    (hr : Real.exp β ≤ r) (x₀ : 0 ≤ x) (hx : x ≤ y+1.65) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (S₀ : 0 ≤ S) (hS : 0 ≤ y-x → (m+l)*hiA (y-x)-y*loB (y-x) ≤ S) (hS' : y-x < 0 → (m+l)/4+y/2 ≤ S) (hs : s = sig (β+y*x-y^2/2)) (c₀ : 0 ≤ c) :
    (2*c-c^2)*(y*s)^2-2*c*Ns k y S x s (qm m l s) ≤ posPost Φ x := by
  have L := low_mean (m:=m) h v₀ hv hk hy hy' hr x₀ hx l₀ l₁ S₀ hS hS' hs
  have s₀ : 0 ≤ s := by rw [hs];exact (sig_pos _).le
  have y₀ : 0 ≤ y := by linarith only [hy]
  have a₀ : 0 ≤ c*(y*s) := by positivity
  have := mul_le_mul_of_nonneg_left (L.trans (le_max_left (post Φ x) 0)) a₀
  unfold posPost Ns
  nlinarith only [this,sq_nonneg (max (post Φ x) 0-c*(y*s))]

theorem Ns_nonneg {P : ℝ} (hy : 4.2 ≤ y) (k₀ : 0 ≤ k) (S₀ : 0 ≤ S) (s₀ : 0 ≤ s) (s₁ : s ≤ 1) (hP : 0 ≤ P) : 0 ≤ Ns k y S x s P := by
  have := (hC_pos x).le
  have b := BD_pos hy x
  have := (Zf_pos x).le
  have : 0 ≤ hA (y-x) := by linarith only [hA_low (y-x)]
  have : 0 ≤ 1-s := by linarith only [s₁]
  have : 0 ≤ y := by linarith only [hy]
  have : 0 ≤ S+y*hB x+hD x := by linarith only [S₀,b]
  unfold Ns Ls
  positivity

end Wits.Gaussian.V14.R17
end

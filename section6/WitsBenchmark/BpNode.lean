/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpPt

@[expose] public section

/-! Contribution of one node to the packed sums. Errors in units of `2^-224`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
theorem G_even (c t : ℝ) : G c (-t) = G c t := by rw [G,G,neg_sq]
theorem G_pos {c : ℝ} (hc : CC c) (t : ℝ) : 0 < G c t := mul_pos hc.1 (Real.exp_pos _)
theorem G_le {c : ℝ} (hc : CC c) (t : ℝ) : G c t ≤ 0.4 := by
  rw [G]
  refine (mul_le_mul hc.2.1 (Real.exp_le_one_iff.mpr (by have := sq_nonneg t;linarith)) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
theorem G_lip {c : ℝ} (hc : CC c) (a b : ℝ) : |G c a-G c b| ≤ 0.4*|a-b| := by
  have h (x : ℝ) : HasDerivAt (fun t => Real.exp (-(t^2/2))) (Real.exp (-(x^2/2))*(-x)) x := by
    have h1 : HasDerivAt (fun t : ℝ => -(t^2/2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1
      norm_num
    exact h1.exp
  have h2 : ∀ x : ℝ, ‖Real.exp (-(x^2/2))*(-x)‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    have := Real.add_one_le_exp (x^2/2)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]
  have h3 := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun t => Real.exp (-(t^2/2)))
    (fun x _ => (h x).hasDerivWithinAt) (fun x _ => h2 x) (Set.mem_univ b) (Set.mem_univ a)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul] at h3
  rw [G,G,←mul_sub,abs_mul,abs_of_pos hc.1]
  exact mul_le_mul hc.2.1 h3 (abs_nonneg _) (by norm_num)
theorem G_mul (c t d : ℝ) : Real.exp (-(d^2/2))*(G c t*Real.exp (t*d)) = G c (t-d) := by
  rw [G,G,mul_assoc c,mul_left_comm,←Real.exp_add,←Real.exp_add]
  congr 2
  ring
theorem S0_err {c : ℝ} (hc : CC c) : |(S0:ℝ)-c/5*2^224| ≤ 2 ∧ S0 ≤ 2^224 := by
  have h1 : S0 = F0/2^40/5 := by decide +kernel
  have h2 := fdiv F0 (b:=2^40) (by norm_num)
  have h3 := fdiv (F0/2^40) (b:=5) (by norm_num)
  have h4 := abs_le.mp hc.2.2.2
  rw [←h1] at h3
  refine ⟨?_,by decide +kernel⟩
  rw [abs_le]
  norm_num at h2 h3 h4 ⊢
  constructor <;> linarith [h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
theorem abs_diff {a b : ℕ} {x y e f : ℝ} (ha : |(a:ℝ)-x| ≤ e) (hb : |(b:ℝ)-y| ≤ f) : |((a-b+(b-a):ℕ):ℝ)-(|x-y|)| ≤ e+f := by
  have h : ((a-b+(b-a):ℕ):ℝ) = |(a:ℝ)-b| := by
    rcases le_total b a with h|h
    · have h' : (b:ℝ) ≤ a := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (by linarith)]
    · have h' : (a:ℝ) ≤ b := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by linarith),neg_sub]
  rw [h]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have : (a:ℝ)-b-(x-y) = (a-x)-(b-y) := by ring
  rw [this]
  exact (abs_sub _ _).trans (add_le_add ha hb)
/-- the real weight -/
noncomputable def wR (c X l k : ℝ) : ℝ := k*l*(c/5)*Real.exp (-(X^2/50))
theorem c64_real : (c64:ℝ) = 64*2^224 := by
  rw [show c64 = 64*2^224 by decide +kernel,Nat.cast_mul,castQ]
  norm_num
theorem wei_err {c X l k : ℝ} (hc : CC c) {x L q : ℕ} (hX : |X| ≤ 50) (hl0 : 0 ≤ l) (hl : l ≤ 10) (hk0 : 0 ≤ k) (hk : k ≤ 1.01)
    (hx : |(x:ℝ)-(X+64)*2^224| ≤ 2000) (hL : |(L:ℝ)-l*2^224| ≤ 3) (hq : |(q:ℝ)-k*2^224| ≤ 2) :
    |(wei x L q:ℝ)-wR c X l k*2^224| ≤ 5000 := by
  have hc64 : |(c64:ℝ)-64*2^224| ≤ 0 := by rw [c64_real,sub_self,abs_zero]
  have h1 := abs_diff hx hc64
  have e1 : |(X+64)*2^224-64*2^224| = |X| * (2:ℝ)^224 := by
    rw [show (X+64)*2^224-64*2^224 = X*(2:ℝ)^224 by ring,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^224)]
  rw [e1] at h1
  set z := x-c64+(c64-x) with hz
  have hz' : (z:ℝ) ≤ 50.1*2^224 := by
    have := (abs_le.mp h1).2
    have h2 := mul_le_mul_of_nonneg_right hX (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have h2 := mu_err h1 h1 (X:=50) (by rwa [abs_abs]) hz'
  have hd := fdiv (mu z z) (b:=50) (by norm_num)
  have e2 : |X| * |X| = X^2 := by rw [←sq,sq_abs]
  rw [e2] at h2
  have h3 : |((mu z z/50:ℕ):ℝ)-X^2/50*2^224| ≤ 4010 := by
    rw [abs_le] at h2 ⊢
    norm_num at h2 hd ⊢
    constructor <;> linarith [h2.1,h2.2,hd.1,hd.2]
  have hX2 : X^2/50 ≤ 50 := by
    rw [←sq_abs X]
    have := pow_le_pow_left₀ (abs_nonneg X) hX 2
    linarith
  have h4 : ((mu z z/50:ℕ):ℝ) ≤ 51*2^224 := by
    have := (abs_le.mp h3).2
    have h5 := mul_le_mul_of_nonneg_right hX2 (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  obtain ⟨k1,k2⟩ := expo_err (by positivity) h3 h4
  have hE0 := Real.exp_pos (-(X^2/50))
  have hE1 : Real.exp (-(X^2/50)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h6 := mu_err (S0_err hc).1 k2 (X:=0.08) (Y:=1) (by rw [abs_of_pos (by linarith [hc.1])];linarith [hc.2.1]) (by rw [one_mul];exact_mod_cast k1)
  have hL' : (L:ℝ) ≤ 10.1*2^224 := by
    have := (abs_le.mp hL).2
    have h5 := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have hq' : (q:ℝ) ≤ 1.02*2^224 := by
    have := (abs_le.mp hq).2
    have h5 := mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have hc5 : c/5*Real.exp (-(X^2/50)) ≤ 0.08 := (mul_le_mul (by linarith [hc.2.1] : c/5 ≤ 0.08) hE1 hE0.le (by norm_num)).trans (by norm_num)
  have hc50 : 0 ≤ c/5*Real.exp (-(X^2/50)) := by have := hc.1;positivity
  have h7 := mu_err h6 hL (X:=0.08) (by rwa [abs_of_nonneg hc50]) hL'
  have h8 := mu_err h7 hq (X:=0.8) (by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hc5 hl hl0 (by norm_num)).trans (by norm_num)) hq'
  have e3 : wR c X l k = c/5*Real.exp (-(X^2/50))*l*k := by rw [wR];ring
  have e4 : wei x L q = mu (mu (mu S0 (expo (mu z z/50))) L) q := rfl
  rw [e3,e4]
  refine h8.trans ?_
  norm_num
/-- `∑ tau * dp`: a table entry times the powers of a shift -/
noncomputable def Kh (j d : ℕ) : ℕ := ∑ r ∈ range 52, tau j r*dp d r
theorem Kh_err {c : ℝ} (hc : CC c) (j : ℕ) {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) :
    |(Kh j d:ℝ)/2^224-G c (j/135)*Real.exp (j/135*(d/2^224))*2^224| ≤ 3e-32*(G c (j/135)*Real.exp (j/135*(d/2^224))*2^224)+15400 := by
  have hdn : d ≤ 2^224 := by
    have : (d:ℝ) ≤ 2^224 := hd.trans (by norm_num)
    exact_mod_cast this
  have h := ker_real hc j (d:=(d:ℝ)/2^224) (by positivity) ((div_le_iff₀ (by positivity)).mpr hd)
  have h2 : |(Kh j d:ℝ)/2^224-∑ r ∈ range 52, (tau j r:ℝ)*((d:ℝ)/2^224)^r| ≤ 1400 := by
    rw [Kh,Nat.cast_sum,sum_div,←sum_sub_distrib]
    have hs : ∀ r ∈ range 52, |((tau j r*dp d r:ℕ):ℝ)/2^224-tau j r*((d:ℝ)/2^224)^r| ≤ (r:ℝ) := by
      intro r _
      have h3 := dp_err hdn r
      have h4 : (tau j r:ℝ) ≤ 2^224 := by exact_mod_cast (tau_lt hc j r).le
      have e : ((tau j r*dp d r:ℕ):ℝ)/2^224-tau j r*((d:ℝ)/2^224)^r = (tau j r:ℝ)/2^224*(dp d r-((d:ℝ)/2^224)^r*2^224) := by
        push_cast
        field_simp
        (try ring)
      rw [e,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (tau j r:ℝ)/2^224)]
      refine (mul_le_mul ((div_le_one (by positivity)).mpr h4) (?_ : _ ≤ (r:ℝ)) (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
      rw [abs_le]
      constructor <;> linarith [h3.1,h3.2,Nat.cast_nonneg (α:=ℝ) r]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hs).trans ?_)
    norm_num [sum_range_succ]
  rw [abs_le] at h h2 ⊢
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]
theorem node_err {c X l k : ℝ} (hc : CC c) {x L q d : ℕ} (hX : |X| ≤ 50) (hl0 : 0 ≤ l) (hl : l ≤ 10) (hk0 : 0 ≤ k) (hk : k ≤ 1.01)
    (hx : |(x:ℝ)-(X+64)*2^224| ≤ 2000) (hL : |(L:ℝ)-l*2^224| ≤ 3) (hq : |(q:ℝ)-k*2^224| ≤ 2)
    (hd : (d:ℝ) ≤ 0.35*2^224) (hw : wR c X l k ≤ 1) (j : ℕ) {v : ℝ} (hv : |(j:ℝ)/135-d/2^224-v| ≤ 20001/2^224) :
    |(mu (wei x L q) (bex (dvec 52 d one 0)):ℝ)*Kh j d/2^224/2^224-wR c X l k*G c v*2^224| ≤ 4e-32*(wR c X l k*G c v*2^224)+30000 := by
  have h1 := wei_err hc hX hl0 hl hk0 hk hx hL hq
  have h2 := bex_err hd
  have h3 := Kh_err hc j hd
  set w := wR c X l k with hwdef
  have hw0 : 0 ≤ w := by
    rw [hwdef,wR]
    have := hc.1
    have := Real.exp_pos (-(X^2/50))
    positivity
  set δ := (d:ℝ)/2^224 with hδ
  set b := Real.exp (-(δ^2/2)) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  set K := G c (j/135)*Real.exp (j/135*δ) with hK
  have hK0 : 0 ≤ K := mul_nonneg (G_pos hc _).le (Real.exp_pos _).le
  have hbK : b*K = G c (j/135-δ) := G_mul _ _ _
  have hδ1 : δ ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hδ0 : 0 ≤ δ := by positivity
  have hb9 : 0.9 ≤ b := by
    have := Real.add_one_le_exp (-(δ^2/2))
    nlinarith
  have hK1 : K ≤ 0.45 := by
    have := G_le hc (j/135-δ)
    rw [←hbK] at this
    nlinarith
  have hY : (bex (dvec 52 d one 0):ℝ) ≤ 1.01*2^224 := by
    have := (abs_le.mp h2).2
    linarith
  have h4 := mu_err h1 h2 (X:=w) (by rw [abs_of_nonneg hw0]) hY
  set B := (mu (wei x L q) (bex (dvec 52 d one 0)):ℝ)
  have h5 : |B-w*b*2^224| ≤ 1e-55*(w*b*2^224)+10800 := by
    refine h4.trans ?_
    have := mul_le_mul_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 5600)
    linarith
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hwb : w*b ≤ 1 := (mul_le_mul hw hb1 hb0.le (by norm_num)).trans (by norm_num)
  have hwb0 : 0 ≤ w*b := by positivity
  have hB1 : B ≤ 1.01*2^224 := by
    have := (abs_le.mp h5).2
    linarith
  -- the product
  have h6 : B*Kh j d/2^224/2^224-w*(b*K)*2^224 = B/2^224*(Kh j d/2^224-K*2^224)+(B-w*b*2^224)*K := by
    field_simp
    (try ring)
  have hB2 : 0 ≤ B/2^224 := by positivity
  have hB3 : B/2^224 ≤ 1.01 := (div_le_iff₀ (by positivity)).mpr hB1
  have h7 : |B/2^224*(Kh j d/2^224-K*2^224)| ≤ 3e-32*(w*(b*K)*2^224)+16000 := by
    rw [abs_mul,abs_of_nonneg hB2]
    refine (mul_le_mul_of_nonneg_left h3 hB2).trans ?_
    have e : B/2^224*(3e-32*(K*2^224)+15400) = 3e-32*(B*K)+15400*(B/2^224) := by
      field_simp
      (try ring)
    rw [e]
    have h8 := mul_le_mul_of_nonneg_right (abs_le.mp h5).2 hK0
    have h9 : (1e-55*(w*b*2^224)+10800)*K ≤ (1e-55*(1*2^224)+10800)*0.45 := by
      refine mul_le_mul ?_ hK1 hK0 (by positivity)
      have := mul_le_mul_of_nonneg_right hwb (by positivity : (0:ℝ) ≤ 2^224)
      linarith
    norm_num at h8 h9 ⊢
    linarith
  have h8 : |(B-w*b*2^224)*K| ≤ 1e-55*(w*(b*K)*2^224)+4900 := by
    rw [abs_mul,abs_of_nonneg hK0]
    refine (mul_le_mul_of_nonneg_right h5 hK0).trans ?_
    linarith
  have h9 := abs_add_le (B/2^224*(Kh j d/2^224-K*2^224)) ((B-w*b*2^224)*K)
  rw [←h6,hbK] at h9
  rw [hbK] at h7 h8
  have h10 := (G_lip hc (j/135-δ) v).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have h11 : |w*G c (j/135-δ)*2^224-w*G c v*2^224| ≤ 8001 := by
    rw [show w*G c (j/135-δ)*2^224-w*G c v*2^224 = w*(G c (j/135-δ)-G c v)*2^224 by ring,abs_mul,abs_mul,abs_of_nonneg hw0,
      abs_of_pos (by positivity : (0:ℝ) < 2^224)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hw h10 (abs_nonneg _) (by norm_num)) (by positivity)).trans ?_
    norm_num
  generalize B*Kh j d/2^224/2^224 = V at *
  have hp1 : 0 ≤ w*G c v*2^224 := by have := (G_pos hc v).le;positivity
  have h12 := h9.trans (add_le_add h7 h8)
  generalize w*G c (j/135-δ)*2^224 = P at *
  generalize w*G c v*2^224 = Q at *
  rw [abs_le] at h11 h12 ⊢
  constructor <;> linarith [h11.1,h11.2,h12.1,h12.2]
end Bp

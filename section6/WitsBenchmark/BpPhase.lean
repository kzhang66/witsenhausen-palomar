/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpFamS
public import WitsBenchmark.V13EndPathADConsequences
public import WitsBenchmark.V13EndPathACDiscrete

@[expose] public section

/-! Seven phases give the two tests at the pin. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.S
open Finset
open Wits.Gaussian.V13.FixedPath
open Wits.Gaussian.V14.Phase (τ7)
def iv : List (List ℤ) := [[0,0,0,80,0,0,0],[-4,36,-180,0,180,-36,4],[4,-54,540,-980,540,-54,4],[45,-360,585,0,-585,360,-45],[-45,540,-1755,2520,-1755,540,-45],[-81,324,-405,0,405,-324,81],[81,-486,1215,-1620,1215,-486,81]]
def l7 (f : Fin 7 → ℤ) : List ℤ := [f 0,f 1,f 2,f 3,f 4,f 5,f 6]
def az (r : ℕ) (f : Fin 7 → ℤ) : ℤ := dotZ (iv.getD r []) (l7 f)
/-- eighty times the sum of the absolute coefficients -/
def QZ (f : Fin 7 → ℤ) : ℤ := |az 0 f|+|az 1 f|+|az 2 f|+|az 3 f|+|az 4 f|+|az 5 f|+|az 6 f|
theorem az_eq (r : Fin 7) (f : Fin 7 → ℤ) : az r f = ∑ k, inverse80 r k*f k := by
  rw [Fin.sum_univ_seven]
  fin_cases r <;> simp [az,iv,l7,dotZ,inverse80] <;> ring
theorem row_sum (r : Fin 7) : ∑ k, |inverse80 r k| ≤ 7200 := by revert r;decide +kernel
theorem solve_close {y : Fin 7 → ℝ} {f : Fin 7 → ℤ} {D δ : ℝ} (hD : 0 < D) (h : ∀ k, |y k-f k/D| ≤ δ) (r : Fin 7) : |solve7 y r-(az r f:ℝ)/(80*D)| ≤ 90*δ := by
  have e : solve7 y r-(az r f:ℝ)/(80*D) = ∑ k, (inverse80 r k:ℝ)/80*(y k-f k/D) := by
    rw [solve7,az_eq,Int.cast_sum,sum_div,←sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [inverse7,Int.cast_mul]
    field_simp
    try ring
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (h 0)
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun k => |(inverse80 r k:ℝ)|/80*δ) fun k _ => ?_).trans ?_)
  · rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 80)]
    exact mul_le_mul_of_nonneg_left (h k) (by positivity)
  · rw [←sum_mul,←sum_div]
    have : ∑ k, |(inverse80 r k:ℝ)| ≤ 7200 := by exact_mod_cast row_sum r
    exact mul_le_mul_of_nonneg_right (by linarith) δ0
theorem amp_close {y : Fin 7 → ℝ} {f : Fin 7 → ℤ} {D δ : ℝ} (hD : 0 < D) (h : ∀ k, |y k-f k/D| ≤ δ) : amplitude7 (solve7 y) ≤ (QZ f:ℝ)/(80*D)+630*δ+4/10^20 := by
  have t (r : Fin 7) : |solve7 y r| ≤ (|az r f|:ℤ)/(80*D)+90*δ := by
    have h1 := abs_sub_abs_le_abs_sub (solve7 y r) ((az r f:ℝ)/(80*D))
    rw [abs_div ((az r f:ℤ):ℝ),abs_of_pos (by positivity : 0 < 80*D)] at h1
    have := solve_close hD h r
    rw [Int.cast_abs]
    linarith
  rw [amplitude7,Fin.sum_univ_seven,QZ]
  push_cast
  have t0 := t 0
  have t1 := t 1
  have t2 := t 2
  have t3 := t 3
  have t4 := t 4
  have t5 := t 5
  have t6 := t 6
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show ((3:Fin 7):ℕ) = 3 from rfl,show ((4:Fin 7):ℕ) = 4 from rfl,show ((5:Fin 7):ℕ) = 5 from rfl,show ((6:Fin 7):ℕ) = 6 from rfl,Int.cast_abs] at t0 t1 t2 t3 t4 t5 t6
  simp only [add_div]
  linarith
/-- test of the seven forces, scale `80*2^100` -/
def FTest (f : Fin 7 → ℤ) : Prop := |f 3| ≤ 50000000 ∧
  10^18*(2*|az 2 f|+3*|az 3 f|+4*|az 4 f|+5*|az 5 f|+6*|az 6 f|)+7420*(80*2^100) ≤ 10^18*az 1 f ∧ 10^18*QZ f ≤ 9000*(80*2^100)
instance (f : Fin 7 → ℤ) : Decidable (FTest f) := by unfold FTest;infer_instance
theorem force_test {f : Fin 7 → ℤ} (hf : ∀ n, |val430 (force430 (τ7 n))-(f n:ℝ)/2^100| ≤ 2.5e-23) (h : FTest f) : forceTest ∧ amplitude7 force7 ≤ 1e-14 := by
  obtain ⟨h1,h2,h3⟩ := h
  have hD : (0:ℝ) < 2^100 := by positivity
  have hy : ∀ k, |phaseSamples force430 k-(f k:ℝ)/2^100| ≤ 2.5e-23 := hf
  have c := solve_close hD hy
  have g1 : |(f 3:ℝ)| ≤ 50000000 := by exact_mod_cast h1
  have g2 : (10:ℝ)^18*(2*|(az 2 f:ℝ)|+3*|(az 3 f:ℝ)|+4*|(az 4 f:ℝ)|+5*|(az 5 f:ℝ)|+6*|(az 6 f:ℝ)|)+7420*(80*2^100) ≤ 10^18*(az 1 f:ℝ) := by exact_mod_cast h2
  have g3 : (10:ℝ)^18*(QZ f:ℝ) ≤ 9000*(80*2^100) := by exact_mod_cast h3
  have hE : (0:ℝ) < 80*2^100 := by positivity
  have c0 := c 0
  have c1 := abs_le.mp (c 1)
  have b (r : Fin 7) : |force7 r| ≤ |(az r f:ℝ)|/(80*2^100)+90*2.5e-23 := by
    have h1 := abs_sub_abs_le_abs_sub (solve7 (phaseSamples force430) r) ((az r f:ℝ)/(80*2^100))
    rw [abs_div ((az r f:ℤ):ℝ),abs_of_pos hE] at h1
    have := c r
    rw [force7]
    linarith
  have b2 := b 2
  have b3 := b 3
  have b4 := b 4
  have b5 := b 5
  have b6 := b 6
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show ((3:Fin 7):ℕ) = 3 from rfl,show ((4:Fin 7):ℕ) = 4 from rfl,show ((5:Fin 7):ℕ) = 5 from rfl,show ((6:Fin 7):ℕ) = 6 from rfl] at c0 c1 b2 b3 b4 b5 b6
  refine ⟨⟨?_,?_⟩,?_⟩
  · have e : force7 0 = phaseSamples force430 3 := by
      rw [force7,solve7,Fin.sum_univ_seven]
      simp [inverse7,inverse80]
    have h4 := hy 3
    have h5 := abs_sub_abs_le_abs_sub (phaseSamples force430 3) ((f 3:ℝ)/2^100)
    have h6 : |(f 3:ℝ)/2^100| ≤ 4e-23 := by
      rw [abs_div,abs_of_pos hD,div_le_iff₀ hD]
      exact g1.trans (by norm_num)
    rw [e]
    norm_num at h4 h5 h6 ⊢
    linarith
  · rw [testedRate,lt_div_iff₀ (by norm_num),higher7,Fin.sum_univ_five]
    have g4 : 2*(|(az 2 f:ℝ)|/(80*2^100))+3*(|(az 3 f:ℝ)|/(80*2^100))+4*(|(az 4 f:ℝ)|/(80*2^100))+5*(|(az 5 f:ℝ)|/(80*2^100))+6*(|(az 6 f:ℝ)|/(80*2^100))+7.42e-15 ≤ (az 1 f:ℝ)/(80*2^100) := by
      rw [le_div_iff₀ hE]
      have : (2*(|(az 2 f:ℝ)|/(80*2^100))+3*(|(az 3 f:ℝ)|/(80*2^100))+4*(|(az 4 f:ℝ)|/(80*2^100))+5*(|(az 5 f:ℝ)|/(80*2^100))+6*(|(az 6 f:ℝ)|/(80*2^100))+7.42e-15)*(80*2^100) =
          2*|(az 2 f:ℝ)|+3*|(az 3 f:ℝ)|+4*|(az 4 f:ℝ)|+5*|(az 5 f:ℝ)|+6*|(az 6 f:ℝ)|+7.42e-15*(80*2^100) := by field_simp
      rw [this]
      linarith
    change _ < force7 1-(((((0:Fin 5).succ.succ.val:ℝ)*|force7 (0:Fin 5).succ.succ|)+(((1:Fin 5).succ.succ.val:ℝ)*|force7 (1:Fin 5).succ.succ|)+(((2:Fin 5).succ.succ.val:ℝ)*|force7 (2:Fin 5).succ.succ|)+
      (((3:Fin 5).succ.succ.val:ℝ)*|force7 (3:Fin 5).succ.succ|)+(((4:Fin 5).succ.succ.val:ℝ)*|force7 (4:Fin 5).succ.succ|)))-1/10^16
    rw [show (0:Fin 5).succ.succ = (2:Fin 7) from rfl,show (1:Fin 5).succ.succ = (3:Fin 7) from rfl,show (2:Fin 5).succ.succ = (4:Fin 7) from rfl,show (3:Fin 5).succ.succ = (5:Fin 7) from rfl,
      show (4:Fin 5).succ.succ = (6:Fin 7) from rfl,Fin.val_two,show ((3:Fin 7):ℕ) = 3 from rfl,show ((4:Fin 7):ℕ) = 4 from rfl,show ((5:Fin 7):ℕ) = 5 from rfl,show ((6:Fin 7):ℕ) = 6 from rfl]
    have c1 : (az 1 f:ℝ)/(80*2^100)-90*2.5e-23 ≤ force7 1 := by
      rw [force7]
      linarith [c1.1]
    push_cast
    generalize (az 1 f:ℝ)/(80*2^100) = a1 at *
    generalize |(az 2 f:ℝ)|/(80*2^100) = a2 at *
    generalize |(az 3 f:ℝ)|/(80*2^100) = a3 at *
    generalize |(az 4 f:ℝ)|/(80*2^100) = a4 at *
    generalize |(az 5 f:ℝ)|/(80*2^100) = a5 at *
    generalize |(az 6 f:ℝ)|/(80*2^100) = a6 at *
    norm_num at b2 b3 b4 b5 b6 c1 g4 ⊢
    linarith
  · have h4 := amp_close hD hy
    have h5 : (QZ f:ℝ)/(80*2^100) ≤ 9e-15 := by
      rw [div_le_iff₀ hE]
      linarith
    rw [force7]
    refine h4.trans ?_
    norm_num at h5 ⊢
    linarith
/-! ### Residuals -/
def EE : ℤ := 263000000000
def RG7 (c : List ℕ) (g : Fin 7 → List (List ℕ)) : ℤ := sumZ 13 fun i => sumZ 48 fun j => ((Wn zs50 qs48 c i j:ℤ)+100000000)*(QZ (fun n => gZ (g n) i j)+EE)^2
def RD7 (c : List ℕ) (e : Fin 7 → List (List ℕ)) : ℤ := sumZ 12 fun k => if k = 6 then 0 else ((Sn c (k+1):ℤ)+100000000)*(QZ (fun n => eZ (e n) k)+EE)^2
def RTest (c : List ℕ) (g e : Fin 7 → List (List ℕ)) : Prop := 100001*RG7 c g*10^30 ≤ 176599*(2^224*(6400*2^192)) ∧ 100001*RD7 c e*10^32 ≤ 255970*(2^224*(6400*2^192)) ∧ Sn c 13*10^10 ≤ 2^224
instance (c : List ℕ) (g e : Fin 7 → List (List ℕ)) : Decidable (RTest c g e) := by unfold RTest;infer_instance
theorem center : τ7 3 = pinned := by
  rw [Wits.Gaussian.V14.Phase.τ7,sweep,sample7,show ((3:Fin 7):ℕ) = 3 from rfl]
  norm_num
theorem QZ_nonneg (f : Fin 7 → ℤ) : 0 ≤ QZ f := by unfold QZ;positivity
theorem amp_ee {y : Fin 7 → ℝ} {f : Fin 7 → ℤ} (h : ∀ k, |y k-f k/2^96| ≤ 2e-24) : 0 ≤ amplitude7 (solve7 y) ∧ amplitude7 (solve7 y) ≤ ((QZ f+EE:ℤ):ℝ)/(80*2^96) := by
  constructor
  · rw [amplitude7];positivity
  · refine (amp_close (by positivity) h).trans ?_
    rw [Int.cast_add,add_div,add_assoc]
    refine add_le_add le_rfl ?_
    rw [EE,le_div_iff₀ (by positivity)]
    norm_num
theorem residual_test {c : Fin 7 → List ℕ} {g e : Fin 7 → List (List ℕ)} (G : ∀ n, Got (τ7 n) qs48 zs50 (c n) zr (g n) (e n)) (hf : amplitude7 force7 ≤ 1e-14) (h : RTest (c 3) g e) : residualTest := by
  obtain ⟨h1,h2,h3⟩ := h
  have G3 := G 3
  rw [center] at G3
  have hS : (0:ℝ) < 2^224 := by positivity
  have pt : (1:ℝ)/10^110+1e-60 ≤ 100000000/2^224 := by norm_num
  have term {W : ℕ} {w a : ℝ} {Q : ℤ} (hw : |(W:ℝ)/2^224-w| ≤ 1e-60) (ha0 : 0 ≤ a) (ha : a ≤ ((Q+EE:ℤ):ℝ)/(80*2^96)) :
      (w+1/10^110)*a^2 ≤ ((((W:ℤ)+100000000)*(Q+EE)^2:ℤ):ℝ)/(2^224*(6400*2^192)) := by
    have e : ((((W:ℤ)+100000000)*(Q+EE)^2:ℤ):ℝ)/(2^224*(6400*2^192)) = ((W:ℝ)/2^224+100000000/2^224)*(((Q+EE:ℤ):ℝ)/(80*2^96))^2 := by
      rw [div_pow,←add_div,div_mul_div_comm,show ((80:ℝ)*2^96)^2 = 6400*2^192 by norm_num]
      push_cast
      rfl
    rw [e]
    have := (abs_le.mp hw).1
    have p : 0 ≤ (W:ℝ)/2^224 := by positivity
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ ha0 ha 2) (by positivity) (by positivity)
  have hG : ∑ i, ∑ j, paddedWeight i j*Gb i j^2 ≤ (RG7 (c 3) g:ℝ)/(2^224*(6400*2^192)) := by
    rw [RG7,sumZ_eq,Int.cast_sum,sum_div,←Fin.sum_univ_eq_sum_range (fun i => (((sumZ 48 fun j => ((Wn zs50 qs48 (c 3) i j:ℤ)+100000000)*(QZ (fun n => gZ (g n) i j)+EE)^2:ℤ):ℝ))/(2^224*(6400*2^192))) 13]
    refine sum_le_sum fun i _ => ?_
    rw [sumZ_eq,Int.cast_sum,sum_div,←Fin.sum_univ_eq_sum_range (fun j => ((((Wn zs50 qs48 (c 3) i j:ℤ)+100000000)*(QZ (fun n => gZ (g n) i j)+EE)^2:ℤ):ℝ)/(2^224*(6400*2^192))) 48]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨a0,a1⟩ := amp_ee (y:=phaseSamples fun θ => g430 θ i j) (f:=fun n => gZ (g n) i j) fun n => by
      have h := (G n).node i j
      rw [abs_sub_comm] at h
      have e : ((gZ (g n) i j:ℤ):ℝ)/2^96 = γ (g n) i j := by
        rw [gZ,γ,Int.cast_sub,sub_div,Int.cast_natCast]
        norm_num
      rw [e]
      exact h.trans (by norm_num)
    exact term (G3.wt i j) a0 a1
  have hD : ∑ k ∈ seamSet true, paddedCut k*Db k^2 ≤ (RD7 (c 3) e:ℝ)/(2^224*(6400*2^192)) := by
    rw [RD7,sumZ_eq,Int.cast_sum,sum_div,←Fin.sum_univ_eq_sum_range (fun k => (((if k = 6 then 0 else ((Sn (c 3) (k+1):ℤ)+100000000)*(QZ (fun n => eZ (e n) k)+EE)^2:ℤ):ℝ))/(2^224*(6400*2^192))) 12,
      seamSet,if_pos rfl,sum_filter]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : (k:ℕ) = 6
    · rw [if_neg (by omega),if_pos hk]
      simp
    rw [if_pos (by omega),if_neg hk]
    obtain ⟨a0,a1⟩ := amp_ee (y:=phaseSamples fun θ => jump430 θ k) (f:=fun n => eZ (e n) k) fun n => by
      rw [abs_sub_comm]
      exact (G n).jump k
    exact term (G3.src k.succ.castSucc) a0 a1
  have q1 : (100001:ℝ)*(RG7 (c 3) g:ℝ)*10^30 ≤ 176599*(2^224*(6400*2^192)) := by exact_mod_cast h1
  have q2 : (100001:ℝ)*(RD7 (c 3) e:ℝ)*10^32 ≤ 255970*(2^224*(6400*2^192)) := by exact_mod_cast h2
  have q3 : (Sn (c 3) 13:ℝ)*10^10 ≤ 2^224 := by exact_mod_cast h3
  have hp : (0:ℝ) < 2^224*(6400*2^192) := by positivity
  have r1 : (RG7 (c 3) g:ℝ)/(2^224*(6400*2^192)) ≤ 1.76599e-30/1.00001 := by
    rw [div_le_iff₀ hp]
    linarith
  have r2 : (RD7 (c 3) e:ℝ)/(2^224*(6400*2^192)) ≤ 2.5597e-32/1.00001 := by
    rw [div_le_iff₀ hp]
    linarith
  have r3 : paddedEndpoint*amplitude7 force7^2 ≤ 1.1e-38 := by
    have a0 : 0 ≤ amplitude7 force7 := by rw [amplitude7];positivity
    have h4 : -1e-60 ≤ (wei ((c 3).getD 13 0) one one:ℝ)/2^224-val430 (source430 (phaseCut pinned 13)) := (abs_le.mp (G3.src (13:Fin 14))).1
    have h5 : (Sn (c 3) 13:ℝ)/2^224 ≤ 1e-10 := by
      rw [div_le_iff₀ hS]
      linarith
    have h6 : paddedEndpoint ≤ 1.1e-10 := by
      rw [paddedEndpoint]
      have h7 : val430 (source430 (phaseCut pinned 13)) ≤ (Sn (c 3) 13:ℝ)/2^224+1e-60 := by
        change _ ≤ (wei ((c 3).getD 13 0) one one:ℝ)/2^224+1e-60
        linarith only [h4]
      norm_num at h5 h7 ⊢
      linarith
    exact (mul_le_mul h6 (pow_le_pow_left₀ a0 hf 2) (by positivity) (by norm_num)).trans (by norm_num)
  constructor
  · rw [sumG7]
    have := mul_le_mul_of_nonneg_left (hG.trans r1) (by norm_num : (0:ℝ) ≤ 1.00001)
    refine lt_of_le_of_lt (add_le_add this le_rfl) ?_
    norm_num
  · rw [codeSumD7]
    have := mul_le_mul_of_nonneg_left (add_le_add (hD.trans r2) r3) (by norm_num : (0:ℝ) ≤ 1.00001)
    refine lt_of_le_of_lt (add_le_add this le_rfl) ?_
    norm_num
end Bp.S

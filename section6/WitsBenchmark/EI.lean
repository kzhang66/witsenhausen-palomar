/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EX

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 19: from digits to polynomials in the offset of the test point. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
/-- a difference of two naturals -/
structure P2 where
  p : Nat
  n : Nat
def fp {α : Type} (a : P2) (k : P2 → α) : α := bnd a.p fun p => bnd a.n fun n => k ⟨p,n⟩
theorem fp_eq {α : Type} (a : P2) (k : P2 → α) : fp a k = k a := by unfold fp; rw [bnd_eq,bnd_eq]
def pad2 (a b : P2) : P2 := ⟨Nat.add a.p b.p,Nat.add a.n b.n⟩
def pmu (a b : P2) : P2 := ⟨Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n),Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)⟩
def psc (k : Nat) (a : P2) : P2 := ⟨Nat.mul k a.p,Nat.mul k a.n⟩
def png (a : P2) : P2 := ⟨a.n,a.p⟩
/-- zero iff the two values differ by at most t -/
def nearN (a b : P2) (t : Nat) : Nat := bnd (Nat.add a.p b.n) fun x => bnd (Nat.add a.n b.p) fun y => Nat.add (Nat.sub x (Nat.add y t)) (Nat.sub y (Nat.add x t))
noncomputable section
def P2.v (a : P2) : ℝ := (a.p:ℝ)-a.n
theorem pad2_v (a b : P2) : (pad2 a b).v = a.v+b.v := by unfold pad2 P2.v; push_cast [Nat.add_eq]; ring
theorem pmu_v (a b : P2) : (pmu a b).v = a.v*b.v := by unfold pmu P2.v; push_cast [Nat.add_eq,Nat.mul_eq]; ring
theorem psc_v (k : ℕ) (a : P2) : (psc k a).v = k*a.v := by unfold psc P2.v; push_cast [Nat.mul_eq]; ring
theorem png_v (a : P2) : (png a).v = -a.v := by unfold png P2.v; ring
theorem nearN_ok {a b : P2} {t : ℕ} (h : nearN a b t = 0) : |a.v-b.v| ≤ t := by
  unfold nearN at h; simp only [bnd_eq,Nat.add_eq,Nat.sub_eq,Nat.add_eq_zero,Nat.sub_eq_zero_iff_le] at h
  have h₁ : (a.p:ℝ)+b.n ≤ a.n+b.p+t := by exact_mod_cast h.1
  have h₂ : (a.n:ℝ)+b.p ≤ a.p+b.n+t := by exact_mod_cast h.2
  unfold P2.v; rw [abs_le]; constructor <;> linarith
end
/-- digit pairs of the functional f of the side w: values (o = 0) and products with ν (o = 96) -/
def dP (D : Nat → Nat) (o f k : Nat) : P2 := ⟨D (Nat.add o (Nat.add (Nat.mul 16 f) k)),D (Nat.add o (Nat.add (Nat.mul 16 f) (Nat.add 8 k)))⟩
/-- multiplied by s^k and 125^(8-k) 7!/k! -/
def cN (k : Nat) : Nat := List.getD [300407409667968750000,2403259277343750000,9613037109375000,25634765625000,51269531250,82031250,109375,125] k 0
def odd (k : Nat) : Nat := Nat.mod k 2
def swp (e : Nat) (a : P2) : P2 := ⟨Nat.add (Nat.mul (Nat.sub 1 e) a.p) (Nat.mul e a.n),Nat.add (Nat.mul (Nat.sub 1 e) a.n) (Nat.mul e a.p)⟩
def dQ (D : Nat → Nat) (s o f k : Nat) : P2 := psc (cN k) (swp (Nat.mul s (odd k)) (dP D o f k))
def c1 (r : Nat) : Nat := List.getD [1,2,3,4,5,6,7,7,0] r 0
def c2 (r : Nat) : Nat := List.getD [0,0,1,1,1,1,1,1,1] r 0
def c3 (r : Nat) : Nat := List.getD [1,2,3,4,5,6,7,0,0] r 0
def c4 (r : Nat) : Nat := List.getD [0,1,1,1,1,1,1,1,0] r 0
/-- the coefficient of d^r, exactly -/
def gmP (D : Nat → Nat) (s w f r : Nat) : P2 :=
  pad2 (pad2 (psc (c1 r) (dQ D s w f r)) (psc (c2 r) (png (dQ D s w f (Nat.sub r 2))))) (pad2 (psc (c3 r) (dQ D s (Nat.add w 96) f (Nat.add r 1))) (psc (c4 r) (png (dQ D s (Nat.add w 96) f (Nat.sub r 1)))))
def H95 : Nat := 39614081257132168796771975168
def N0 : Nat := 300407409667968750000
def H64 : Nat := 18446744073709551616
/-- W0 = N0 2^76 -/
def W0 : Nat := Nat.mul N0 75557863725914323419136
def c5 (r : Nat) : Nat := List.getD [1,1,1,1,1,1,1,0] r 0
def c6 (r : Nat) : Nat := List.getD [0,1,1,1,1,1,1,1] r 0
def edP (D : Nat → Nat) (s w f k : Nat) : P2 := pad2 (psc (c5 k) (dQ D s (Nat.add w 96) f k)) (psc (c6 k) (dQ D s w f (Nat.sub k 1)))
/-- Horner: acc e^n + sum over k < n of g k S^(m-k) e^k -/
def hor (g : Nat → P2) (e : P2) (m n : Nat) (acc : P2) : P2 :=
  Nat.rec (motive := fun _ => P2 → P2) (fun a => a) (fun k ih a => fp (pad2 (pmu a e) (psc (Nat.pow S (Nat.sub m k)) (g k))) ih) n acc
/-- 8 S^4 cc(e/S) -/
def c8 (e : P2) : P2 := fp (pmu e e) fun e2 => pad2 ⟨Nat.mul 8 (Nat.pow S 4),0⟩ (pad2 (png (psc (Nat.mul 4 (Nat.pow S 2)) e2)) (pmu e2 e2))
def edV (D : Nat → Nat) (s w f : Nat) (e : P2) : P2 := pmu (c8 e) (hor (edP D s w f) e 7 8 ⟨0,0⟩)
def W1 : Nat := Nat.mul (Nat.mul 8 (Nat.pow S 11)) W0
def H116 : Nat := 83076749736557242056487941267521536
/-- all tables of a side against its digits -/
def chkT (D TT TE RT SL SR : Nat → Nat) (el er : P2) (s w : Nat) : Nat :=
  Nat.add (runN (fun f => runN (fun r => nearN (gmP D s (Nat.mul 192 w) f r) ⟨Nat.mul (TT (Nat.add (Nat.mul 9 f) r)) W0,Nat.mul H95 W0⟩ W0) 9) 6)
   (Nat.add (runN (fun f => Nat.add (nearN (edV D s (Nat.mul 192 w) f el) ⟨Nat.mul (TE (Nat.mul 2 f)) W1,Nat.mul H95 W1⟩ W1)
      (nearN (edV D s (Nat.mul 192 w) f er) ⟨Nat.mul (TE (Nat.add (Nat.mul 2 f) 1)) W1,Nat.mul H95 W1⟩ W1)) 6)
    (Nat.add (runN (fun f => runN (fun t => Nat.sub (D (Nat.add (Nat.add 384 (Nat.mul 24 w)) (Nat.add (Nat.mul 6 t) f))) (Nat.mul (RT (Nat.add (Nat.mul 3 f) t)) H116)) 3) 6)
      (runN (fun e => Nat.add (nearN ⟨D (Nat.add (Nat.add 402 (Nat.mul 24 w)) (Nat.mul 3 e)),D (Nat.add (Nat.add 403 (Nat.mul 24 w)) (Nat.mul 3 e))⟩ ⟨Nat.mul (SL e) H116,Nat.mul H95 H116⟩ H116)
        (Nat.sub (D (Nat.add (Nat.add 404 (Nat.mul 24 w)) (Nat.mul 3 e))) (Nat.mul (SR e) H116))) 2)))
theorem runN_zero {f : ℕ → ℕ} : ∀ {N}, runN f N = 0 → ∀ i < N, f i = 0
  | 0,_,i,hi => absurd hi (Nat.not_lt_zero _)
  | N+1,h,i,hi => by
    have e : runN f (N+1) = runN f N+f N := rfl
    rw [e,Nat.add_eq_zero] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|h'
    · exact runN_zero h.1 i h'
    · rw [h']; exact h.2
theorem runN_sum (f : ℕ → ℕ) : ∀ N, runN f N = ∑ i ∈ range N, f i
  | 0 => rfl
  | N+1 => by rw [sum_range_succ,← runN_sum f N]; rfl
noncomputable section
theorem hor_v (g : ℕ → P2) (e : P2) (m : ℕ) : ∀ n acc, (hor g e m n acc).v = acc.v*e.v^n+∑ k ∈ range n, (g k).v*(S:ℝ)^(m-k)*e.v^k
  | 0,acc => by simp [hor]
  | n+1,acc => by
    have : hor g e m (n+1) acc = hor g e m n (pad2 (pmu acc e) (psc (Nat.pow S (Nat.sub m n)) (g n))) := by
      change fp _ (hor g e m n) = _; rw [fp_eq]
    rw [this,hor_v g e m n,pad2_v,pmu_v,psc_v,sum_range_succ]
    simp only [Nat.pow_eq,Nat.sub_eq]; push_cast; ring
theorem c8_v (e : P2) : (c8 e).v = 8*(S:ℝ)^4*cc (e.v/S) := by
  unfold c8; rw [fp_eq]; simp only [pad2_v,png_v,psc_v,pmu_v]
  have hS := S_pos.ne'
  have : (⟨Nat.mul 8 (Nat.pow S 4),0⟩:P2).v = 8*(S:ℝ)^4 := by unfold P2.v; simp only [Nat.mul_eq,Nat.pow_eq]; push_cast; ring
  rw [this]; simp only [Nat.mul_eq,Nat.pow_eq]; push_cast
  unfold cc; field_simp; (try ring)
section rows
variable {D : ℕ → ℕ} {s w : ℕ} {σ : ℝ}
theorem swp_v (hs : (s = 1 ∧ σ = -1) ∨ (s = 0 ∧ σ = 1)) (k : ℕ) (a : P2) : (swp (Nat.mul s (odd k)) a).v = σ^k*a.v := by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases Nat.even_or_odd k with h|h
    · have : odd k = 0 := Nat.even_iff.mp h
      rw [this,h.neg_one_pow]; unfold swp P2.v; norm_num
    · have : odd k = 1 := Nat.odd_iff.mp h
      rw [this,h.neg_one_pow]; unfold swp P2.v; norm_num
  · unfold swp P2.v; norm_num
theorem dQ_f (hs : (s = 1 ∧ σ = -1) ∨ (s = 0 ∧ σ = 1)) (f k : ℕ) : (dQ D s (Nat.mul 192 w) f k).v = cN k*(σ^k*fd (fun j => (D j:ℝ)) w f k) := by
  unfold dQ; rw [psc_v,swp_v hs]
  have : (dP D (Nat.mul 192 w) f k).v = fd (fun j => (D j:ℝ)) w f k := by
    unfold dP P2.v fd; simp only [Nat.mul_eq,Nat.add_eq]
    rw [show 192*w+(16*f+k) = 192*w+16*f+k by ring,show 192*w+(16*f+(8+k)) = 192*w+16*f+8+k by ring]
  rw [this]
theorem dQ_v (hs : (s = 1 ∧ σ = -1) ∨ (s = 0 ∧ σ = 1)) (f k : ℕ) : (dQ D s (Nat.add (Nat.mul 192 w) 96) f k).v = cN k*(σ^k*vd (fun j => (D j:ℝ)) w f k) := by
  unfold dQ; rw [psc_v,swp_v hs]
  have : (dP D (Nat.add (Nat.mul 192 w) 96) f k).v = vd (fun j => (D j:ℝ)) w f k := by
    unfold dP P2.v vd; simp only [Nat.mul_eq,Nat.add_eq]
    rw [show 192*w+96+(16*f+k) = 192*w+96+16*f+k by ring,show 192*w+96+(16*f+(8+k)) = 192*w+96+16*f+8+k by ring]
  rw [this]
theorem gm_poly (hs : (s = 1 ∧ σ = -1) ∨ (s = 0 ∧ σ = 1)) (f : ℕ) (d : ℝ) :
    Lnode (fun j => (D j:ℝ)) w f σ d = cc d*(∑ r ∈ range 9, (gmP D s (Nat.mul 192 w) f r).v*d^r)/(N0*2^140) := by
  have hS : (S:ℝ)*2^100 = 2^140 := by norm_num [S]
  unfold Lnode; rw [hS]
  have key : ∑ k ∈ range 7, d^k/(k.factorial:ℝ)*(σ/125)^k*((1-d^2)*fd (fun j => (D j:ℝ)) w f k+d*(σ/125)*fd (fun j => (D j:ℝ)) w f (k+1)+
      (σ/125)*vd (fun j => (D j:ℝ)) w f (k+1)-d*vd (fun j => (D j:ℝ)) w f k) = (∑ r ∈ range 9, (gmP D s (Nat.mul 192 w) f r).v*d^r)/N0 := by
    unfold gmP
    simp only [pad2_v,psc_v,png_v,dQ_f hs,dQ_v hs]
    generalize fd (fun j => (D j:ℝ)) w f = F
    generalize vd (fun j => (D j:ℝ)) w f = V
    rw [eq_div_iff (by norm_num [N0])]
    simp only [sum_range_succ,range_zero,sum_empty,c1,c2,c3,c4,cN,List.getD_cons_zero,List.getD_cons_succ,List.getD_nil,Nat.factorial,N0,Nat.add_eq,Nat.sub_eq]
    norm_num
    ring
  rw [key,mul_div_assoc',div_div]
theorem ed_poly (hs : (s = 1 ∧ σ = -1) ∨ (s = 0 ∧ σ = 1)) (f : ℕ) (e : P2) :
    Ledge (fun j => (D j:ℝ)) w f σ (e.v/S) = (edV D s (Nat.mul 192 w) f e).v/(8*(S:ℝ)^11*(N0*2^140)) := by
  have hS : (S:ℝ)*2^100 = 2^140 := by norm_num [S]
  have hS' := S_pos.ne'
  unfold Ledge edV; rw [pmu_v,c8_v,hor_v,hS]
  have key : ∑ k ∈ range 7, (e.v/S)^k/(k.factorial:ℝ)*(σ/125)^k*(vd (fun j => (D j:ℝ)) w f k+e.v/S*fd (fun j => (D j:ℝ)) w f k) =
      (∑ k ∈ range 8, (edP D s (Nat.mul 192 w) f k).v*(e.v/S)^k)/N0 := by
    unfold edP
    simp only [pad2_v,psc_v,dQ_f hs,dQ_v hs]
    generalize fd (fun j => (D j:ℝ)) w f = F
    generalize vd (fun j => (D j:ℝ)) w f = V
    generalize e.v/S = d
    rw [eq_div_iff (by norm_num [N0])]
    simp only [sum_range_succ,range_zero,sum_empty,c5,c6,cN,List.getD_cons_zero,List.getD_cons_succ,List.getD_nil,Nat.factorial,N0,Nat.sub_eq]
    norm_num
    ring
  have hz : ∑ k ∈ range 8, (edP D s (Nat.mul 192 w) f k).v*(S:ℝ)^(7-k)*e.v^k = (S:ℝ)^7*∑ k ∈ range 8, (edP D s (Nat.mul 192 w) f k).v*(e.v/S)^k := by
    rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [show (S:ℝ)^7 = S^(7-k)*S^k by rw [← pow_add]; congr 1; omega,div_pow]; field_simp; (try ring)
  have h0 : (⟨0,0⟩:P2).v = 0 := by simp [P2.v]
  rw [key,hz,h0,zero_mul,zero_add]
  have : (N0:ℝ) ≠ 0 := by norm_num [N0]
  field_simp; (try ring)
end rows
/-- a side of a cell after the evaluation -/
structure PolOK (Cc σ eL eR : ℝ) (TT TE RT SL SR : ℕ → ℕ) (kn ke : ℝ → Fin 6 → ℝ) (ks : ℝ → ℝ) : Prop where
  node : ∀ (i : Fin 6) t d', |t-Cc-d'| ≤ σ → |d'|+σ ≤ 0.1375 → |kn t i-cc d'*∑ r ∈ range 9, ((TT (9*i+r):ℝ)-H95)/2^64*d'^r| ≤ ((RT (3*i):ℝ)+2)/2^64
  left : ∀ (i : Fin 6) t, |t-Cc-eL| ≤ σ → |ke t i-((TE (2*i):ℝ)-H95)/2^64| ≤ ((RT (3*i+1):ℝ)+1)/2^64
  right : ∀ (i : Fin 6) t, |t-Cc-eR| ≤ σ → |ke t i-((TE (2*i+1):ℝ)-H95)/2^64| ≤ ((RT (3*i+2):ℝ)+1)/2^64
  sleft : ∀ t, |t-Cc-eL| ≤ σ → |ks t-((SL 0:ℝ)-H95)/2^64| ≤ ((SR 0:ℝ)+1)/2^64
  sright : ∀ t, |t-Cc-eR| ≤ σ → |ks t-((SL 1:ℝ)-H95)/2^64| ≤ ((SR 1:ℝ)+1)/2^64
theorem UU_eq : UU = 2^180 := by norm_num [UU,S]
theorem cc_le {d : ℝ} (h : |d| ≤ 0.1375) : 0 ≤ cc d ∧ cc d ≤ 1 := by
  have := sq_abs d; have h2 : d^2 ≤ 0.02 := by rw [← this]; nlinarith [abs_nonneg d]
  unfold cc; constructor <;> nlinarith [sq_nonneg d,sq_nonneg (d^2)]
theorem side_ok {Cc σ eL eR s : ℝ} {kn ke : ℝ → Fin 6 → ℝ} {ks : ℝ → ℝ} {D TT TE RT SL SR : ℕ → ℕ} {el er : P2} {sf w : ℕ} (hσ : 0 ≤ σ)
    (hs : (sf = 1 ∧ s = -1) ∨ (sf = 0 ∧ s = 1)) (hel : eL = el.v/S) (her : eR = er.v/S)
    (h : DigOK Cc σ eL eR s w kn ke ks (fun j => (D j:ℝ))) (hc : chkT D TT TE RT SL SR el er sf w = 0) : PolOK Cc σ eL eR TT TE RT SL SR kn ke ks := by
  unfold chkT at hc
  simp only [Nat.add_eq,Nat.add_eq_zero] at hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have hN0 : (N0:ℝ) ≠ 0 := by norm_num [N0]
  have hW : (W0:ℝ) = N0*2^140/2^64 := by
    have h₀ : W0 = N0*75557863725914323419136 := rfl
    rw [h₀]; push_cast; ring
  have hN : (0:ℝ) < N0*2^140 := by norm_num [N0]
  have hS := S_pos
  have hrad (f t : ℕ) (hf : f < 6) (ht : t < 3) : (D (384+24*w+(6*t+f)):ℝ)/UU ≤ (RT (3*f+t):ℝ)/2^64 := by
    have : D (384+24*w+(6*t+f)) ≤ RT (3*f+t)*H116 := Nat.sub_eq_zero_iff_le.mp (runN_zero (runN_zero h₃ f hf) t ht)
    have : (D (384+24*w+(6*t+f)):ℝ) ≤ RT (3*f+t)*H116 := by exact_mod_cast this
    rw [UU_eq,div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (RT (3*f+t):ℝ)*H116*2^64 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by norm_num [H116]; ring
  have hedge (f : ℕ) (hf : f < 6) (o : ℕ) (e : P2) (hn : nearN (edV D sf (Nat.mul 192 w) f e) ⟨Nat.mul (TE o) W1,Nat.mul H95 W1⟩ W1 = 0) :
      |Ledge (fun j => (D j:ℝ)) w f s (e.v/S)-((TE o:ℝ)-H95)/2^64| ≤ 1/2^64 := by
    have := nearN_ok hn
    have hv : (⟨Nat.mul (TE o) W1,Nat.mul H95 W1⟩:P2).v = ((TE o:ℝ)-H95)*W1 := by unfold P2.v; push_cast [Nat.mul_eq]; ring
    rw [hv] at this
    have hW1 : (W1:ℝ) = 8*(S:ℝ)^11*(N0*2^140)/2^64 := by
      have : (W1:ℝ) = 8*(S:ℝ)^11*W0 := by unfold W1; simp only [Nat.mul_eq,Nat.pow_eq]; push_cast; ring
      rw [this,hW]; ring
    have hp : (0:ℝ) < 8*(S:ℝ)^11*(N0*2^140) := by positivity
    rw [ed_poly hs,show (edV D sf (Nat.mul 192 w) f e).v/(8*(S:ℝ)^11*(N0*2^140))-((TE o:ℝ)-H95)/2^64 =
      ((edV D sf (Nat.mul 192 w) f e).v-((TE o:ℝ)-H95)*W1)/(8*(S:ℝ)^11*(N0*2^140)) by rw [hW1]; field_simp; (try ring),abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact this.trans (le_of_eq (by rw [hW1]; ring))
  have hsl (e : ℕ) (he : e < 2) {x : ℝ} (hx : |x-((D (402+24*w+3*e):ℝ)-D (403+24*w+3*e))/UU| ≤ (D (404+24*w+3*e):ℝ)/UU) :
      |x-((SL e:ℝ)-H95)/2^64| ≤ ((SR e:ℝ)+1)/2^64 := by
    have hh := runN_zero h₄ e he
    simp only [Nat.add_eq,Nat.add_eq_zero] at hh
    have g₁ := nearN_ok hh.1
    have g₂ : D (404+24*w+3*e) ≤ SR e*H116 := Nat.sub_eq_zero_iff_le.mp hh.2
    have g₂' : (D (404+24*w+3*e):ℝ) ≤ SR e*H116 := by exact_mod_cast g₂
    have hv : (⟨Nat.mul (SL e) H116,Nat.mul H95 H116⟩:P2).v = ((SL e:ℝ)-H95)*H116 := by unfold P2.v; push_cast [Nat.mul_eq]; ring
    rw [hv] at g₁
    have hv' : (⟨D (402+24*w+3*e),D (403+24*w+3*e)⟩:P2).v = (D (402+24*w+3*e):ℝ)-D (403+24*w+3*e) := rfl
    have g₁' : |(D (402+24*w+3*e):ℝ)-D (403+24*w+3*e)-((SL e:ℝ)-H95)*H116| ≤ H116 := g₁
    have hH : (H116:ℝ) = 2^180/2^64 := by norm_num [H116]
    have a₁ : |((D (402+24*w+3*e):ℝ)-D (403+24*w+3*e))/UU-((SL e:ℝ)-H95)/2^64| ≤ 1/2^64 := by
      rw [UU_eq,show ((D (402+24*w+3*e):ℝ)-D (403+24*w+3*e))/2^180-((SL e:ℝ)-H95)/2^64 = ((D (402+24*w+3*e):ℝ)-D (403+24*w+3*e)-((SL e:ℝ)-H95)*H116)/2^180 by
        rw [hH]; field_simp; (try ring),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^180),div_le_iff₀ (by positivity)]
      exact g₁'.trans (le_of_eq (by rw [hH]; ring))
    have a₂ : (D (404+24*w+3*e):ℝ)/UU ≤ (SR e:ℝ)/2^64 := by
      rw [UU_eq,div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (SR e:ℝ)*H116*2^64 := mul_le_mul_of_nonneg_right g₂' (by positivity)
        _ = _ := by rw [hH]; field_simp
    refine (abs_sub_le _ _ _).trans ((add_le_add (hx.trans a₂) a₁).trans (le_of_eq (by ring)))
  refine ⟨fun i t d' h₅ h₆ => ?_,fun i t h₅ => ?_,fun i t h₅ => ?_,fun t h₅ => ?_,fun t h₅ => ?_⟩
  · have g₁ := h.node i t d' h₅ h₆
    have hr := hrad i 0 i.2 (by norm_num)
    rw [show 384+24*w+(6*0+(i:ℕ)) = 384+24*w+i by ring] at hr
    have hd : |d'| ≤ 0.1375 := by linarith
    have g₂ : |Lnode (fun j => (D j:ℝ)) w i s d'-cc d'*∑ r ∈ range 9, ((TT (9*i+r):ℝ)-H95)/2^64*d'^r| ≤ 2/2^64 := by
      rw [gm_poly hs,show cc d'*(∑ r ∈ range 9, (gmP D sf (Nat.mul 192 w) i r).v*d'^r)/(N0*2^140)-cc d'*∑ r ∈ range 9, ((TT (9*i+r):ℝ)-H95)/2^64*d'^r =
        cc d'*∑ r ∈ range 9, ((gmP D sf (Nat.mul 192 w) i r).v/(N0*2^140)-((TT (9*i+r):ℝ)-H95)/2^64)*d'^r by
          rw [mul_div_assoc,← mul_sub,sum_div,← sum_sub_distrib]; congr 1; exact sum_congr rfl fun r _ => by ring]
      have ht (r) (hr : r ∈ range 9) : |((gmP D sf (Nat.mul 192 w) i r).v/(N0*2^140)-((TT (9*i+r):ℝ)-H95)/2^64)*d'^r| ≤ 1/2^64*0.1375^r := by
        have := nearN_ok (runN_zero (runN_zero h₁ i i.2) r (mem_range.mp hr))
        have hv : (⟨Nat.mul (TT (Nat.mul 9 i+r)) W0,Nat.mul H95 W0⟩:P2).v = ((TT (9*i+r):ℝ)-H95)*W0 := by unfold P2.v; push_cast [Nat.mul_eq,Nat.add_eq]; ring
        rw [hv] at this
        rw [abs_mul,abs_pow]
        refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) hd r) (by positivity) (by positivity)
        rw [show (gmP D sf (Nat.mul 192 w) i r).v/(N0*2^140)-((TT (9*i+r):ℝ)-H95)/2^64 = ((gmP D sf (Nat.mul 192 w) i r).v-((TT (9*i+r):ℝ)-H95)*W0)/(N0*2^140) by
          rw [hW]; field_simp; (try ring),abs_div,abs_of_pos hN,div_le_iff₀ hN]
        exact this.trans (le_of_eq (by rw [hW]; ring))
      have hc := cc_le hd
      rw [abs_mul,abs_of_nonneg hc.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_))
      rw [← mul_sum]; norm_num [sum_range_succ]
    refine (abs_sub_le _ _ _).trans ((add_le_add (g₁.trans hr) g₂).trans (le_of_eq ?_))
    rw [show 3*(i:ℕ)+0 = 3*i by ring]; ring
  · have g₁ := h.left i t h₅
    have hr := hrad i 1 i.2 (by norm_num)
    rw [show 384+24*w+(6*1+(i:ℕ)) = 390+24*w+i by ring] at hr
    have hh := runN_zero h₂ i i.2
    simp only [Nat.add_eq,Nat.add_eq_zero] at hh
    have g₂ := hedge i i.2 _ el hh.1
    rw [← hel] at g₂
    exact (abs_sub_le _ _ _).trans ((add_le_add (g₁.trans hr) g₂).trans (le_of_eq (by ring)))
  · have g₁ := h.right i t h₅
    have hr := hrad i 2 i.2 (by norm_num)
    rw [show 384+24*w+(6*2+(i:ℕ)) = 396+24*w+i by ring] at hr
    have hh := runN_zero h₂ i i.2
    simp only [Nat.add_eq,Nat.add_eq_zero] at hh
    have g₂ := hedge i i.2 _ er hh.2
    rw [← her] at g₂
    exact (abs_sub_le _ _ _).trans ((add_le_add (g₁.trans hr) g₂).trans (le_of_eq (by ring)))
  · exact hsl 0 (by norm_num) (h.sleft t h₅)
  · refine hsl 1 (by norm_num) ?_
    rw [show 402+24*w+3*1 = 405+24*w by ring,show 403+24*w+3*1 = 406+24*w by ring,show 404+24*w+3*1 = 407+24*w by ring]; exact h.sright t h₅
end
end Wits.Gaussian.V14.Red.EP

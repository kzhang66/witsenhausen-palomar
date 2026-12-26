/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EV

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 12: what the digits of a sum of nodes say. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
noncomputable section
def fd (a : ℕ → ℝ) (w i k : ℕ) : ℝ := a (192*w+16*i+k)-a (192*w+16*i+8+k)
def vd (a : ℕ → ℝ) (w i k : ℕ) : ℝ := a (192*w+96+16*i+k)-a (192*w+96+16*i+8+k)
def Lnode (a : ℕ → ℝ) (w i : ℕ) (s d : ℝ) : ℝ :=
  cc d*(∑ k ∈ range 7, d^k/(k.factorial:ℝ)*(s/125)^k*((1-d^2)*fd a w i k+d*(s/125)*fd a w i (k+1)+(s/125)*vd a w i (k+1)-d*vd a w i k))/(S*2^100)
def Ledge (a : ℕ → ℝ) (w i : ℕ) (s e : ℝ) : ℝ :=
  cc e*(∑ k ∈ range 7, e^k/(k.factorial:ℝ)*(s/125)^k*(vd a w i k+e*fd a w i k))/(S*2^100)
theorem Lnode_add (a b : ℕ → ℝ) (w i : ℕ) (s d : ℝ) : Lnode (fun j => a j+b j) w i s d = Lnode a w i s d+Lnode b w i s d := by
  unfold Lnode; rw [← add_div,← mul_add,← sum_add_distrib]
  congr 2; exact sum_congr rfl fun k _ => by unfold fd vd; ring
theorem Ledge_add (a b : ℕ → ℝ) (w i : ℕ) (s d : ℝ) : Ledge (fun j => a j+b j) w i s d = Ledge a w i s d+Ledge b w i s d := by
  unfold Ledge; rw [← add_div,← mul_add,← sum_add_distrib]
  congr 2; exact sum_congr rfl fun k _ => by unfold fd vd; ring
theorem Lnode_zero (w i : ℕ) (s d : ℝ) : Lnode (fun _ => 0) w i s d = 0 := by simp [Lnode,fd,vd]
theorem Ledge_zero (w i : ℕ) (s d : ℝ) : Ledge (fun _ => 0) w i s d = 0 := by simp [Ledge,fd,vd]
/-- `kn`, `ke`, `ks` are sums of the three tests times the functionals -/
structure DigOK (Cc σ eL eR s : ℝ) (w : ℕ) (kn ke : ℝ → Fin 6 → ℝ) (ks : ℝ → ℝ) (a : ℕ → ℝ) : Prop where
  node : ∀ (i : Fin 6) t d', |t-Cc-d'| ≤ σ → |d'|+σ ≤ 0.1375 → |kn t i-Lnode a w i s d'| ≤ a (384+24*w+i)/UU
  left : ∀ (i : Fin 6) t, |t-Cc-eL| ≤ σ → |ke t i-Ledge a w i s eL| ≤ a (390+24*w+i)/UU
  right : ∀ (i : Fin 6) t, |t-Cc-eR| ≤ σ → |ke t i-Ledge a w i s eR| ≤ a (396+24*w+i)/UU
  sleft : ∀ t, |t-Cc-eL| ≤ σ → |ks t-(a (402+24*w)-a (403+24*w))/UU| ≤ a (404+24*w)/UU
  sright : ∀ t, |t-Cc-eR| ≤ σ → |ks t-(a (405+24*w)-a (406+24*w))/UU| ≤ a (407+24*w)/UU
variable {Cc σ eL eR s : ℝ} {w : ℕ} {kn ke kn' ke' : ℝ → Fin 6 → ℝ} {ks ks' : ℝ → ℝ} {a b : ℕ → ℝ}
theorem add_close {p q x y r t : ℝ} (h₁ : |p-x| ≤ r) (h₂ : |q-y| ≤ t) : |p+q-(x+y)| ≤ r+t := by
  rw [show p+q-(x+y) = (p-x)+(q-y) by ring]; exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
theorem DigOK.add (h : DigOK Cc σ eL eR s w kn ke ks a) (h' : DigOK Cc σ eL eR s w kn' ke' ks' b) :
    DigOK Cc σ eL eR s w (fun t i => kn t i+kn' t i) (fun t i => ke t i+ke' t i) (fun t => ks t+ks' t) (fun j => a j+b j) := by
  refine ⟨fun i t d' h₁ h₂ => ?_,fun i t h₁ => ?_,fun i t h₁ => ?_,fun t h₁ => ?_,fun t h₁ => ?_⟩
  · rw [Lnode_add,add_div]; exact add_close (h.node i t d' h₁ h₂) (h'.node i t d' h₁ h₂)
  · rw [Ledge_add,add_div]; exact add_close (h.left i t h₁) (h'.left i t h₁)
  · rw [Ledge_add,add_div]; exact add_close (h.right i t h₁) (h'.right i t h₁)
  · rw [add_div,show (a (402+24*w)+b (402+24*w)-(a (403+24*w)+b (403+24*w)))/UU = (a (402+24*w)-a (403+24*w))/UU+(b (402+24*w)-b (403+24*w))/UU by ring]
    exact add_close (h.sleft t h₁) (h'.sleft t h₁)
  · rw [add_div,show (a (405+24*w)+b (405+24*w)-(a (406+24*w)+b (406+24*w)))/UU = (a (405+24*w)-a (406+24*w))/UU+(b (405+24*w)-b (406+24*w))/UU by ring]
    exact add_close (h.sright t h₁) (h'.sright t h₁)
theorem DigOK.zero : DigOK Cc σ eL eR s w (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) := by
  constructor <;> intros <;> simp [Lnode_zero,Ledge_zero]
theorem DigOK.sum {kn ke : ℕ → ℝ → Fin 6 → ℝ} {ks : ℕ → ℝ → ℝ} {a : ℕ → ℕ → ℝ} : ∀ N, (∀ n < N, DigOK Cc σ eL eR s w (kn n) (ke n) (ks n) (a n)) →
    DigOK Cc σ eL eR s w (fun t i => ∑ n ∈ range N, kn n t i) (fun t i => ∑ n ∈ range N, ke n t i) (fun t => ∑ n ∈ range N, ks n t) (fun j => ∑ n ∈ range N, a n j)
  | 0,_ => by simpa using DigOK.zero
  | N+1,h => by
    simp only [sum_range_succ]
    exact (DigOK.sum N fun n hn => h n (by omega)).add (h N (by omega))
/-- one node: reading of the digits -/
theorem lin_node {a : ℕ → ℝ} {w i n : ℕ} {s d x F V p : ℝ} (hx : x = s*((n:ℝ)/125)) (hf : ∀ k < 8, fd a w i k = p*(n:ℝ)^k*F) (hv : ∀ k < 8, vd a w i k = p*(n:ℝ)^k*V) :
    Lnode a w i s d = p/2^100*(kap x d*((1+d*x-d^2)*(F/S)+(x-d)*(V/S))) ∧ Ledge a w i s d = p/2^100*(kap x d*(V/S+d*(F/S))) := by
  have hpow (k : ℕ) : (x*d)^k/(k.factorial:ℝ) = d^k/(k.factorial:ℝ)*(s/125)^k*(n:ℝ)^k := by
    rw [hx,show s*((n:ℝ)/125)*d = d*(s/125)*n by ring,mul_pow,mul_pow]; ring
  have hS := S_pos.ne'
  constructor
  · unfold Lnode kap Ex
    have : ∑ k ∈ range 7, d^k/(k.factorial:ℝ)*(s/125)^k*((1-d^2)*fd a w i k+d*(s/125)*fd a w i (k+1)+(s/125)*vd a w i (k+1)-d*vd a w i k) =
        (∑ k ∈ range 7, (x*d)^k/(k.factorial:ℝ))*(p*((1+d*x-d^2)*F+(x-d)*V)) := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.mp hk
      rw [hf k (by omega),hf (k+1) (by omega),hv k (by omega),hv (k+1) (by omega),hpow,hx,pow_succ]; ring
    rw [this,div_eq_iff (by positivity)]; field_simp; (try ring)
  · unfold Ledge kap Ex
    have : ∑ k ∈ range 7, d^k/(k.factorial:ℝ)*(s/125)^k*(vd a w i k+d*fd a w i k) = (∑ k ∈ range 7, (x*d)^k/(k.factorial:ℝ))*(p*(V+d*F)) := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.mp hk
      rw [hf k (by omega),hv k (by omega),hpow]; ring
    rw [this,div_eq_iff (by positivity)]; field_simp; (try ring)
theorem getD_cen (F V : FV) (i : Fin 6) :
    (cen F ++ cen V).getD (2*i) 0 = (F.at i).p ∧ (cen F ++ cen V).getD (2*i+1) 0 = (F.at i).n ∧
    (cen F ++ cen V).getD (12+2*i) 0 = (V.at i).p ∧ (cen F ++ cen V).getD (12+2*i+1) 0 = (V.at i).n := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩
variable {y μ : ℝ} {f : Fin 6 → ℝ} {F V W : FV} {L K : List ℕ} {p q n n' : ℕ}
theorem dig_left (h : TestOK y μ Cc σ eL eR (s*(n/125)) (p/2^100) f F V L) :
    DigOK Cc σ eL eR s 0 (fun t i => ker y μ t*f i) (fun t i => edg y μ t*f i) (fun t => slo y μ t) (fun j => (ad F V W L K p q n n' j:ℝ)) := by
  have hf (i : Fin 6) : ∀ k < 8, fd (fun j => (ad F V W L K p q n n' j:ℝ)) 0 i k = p*(n:ℝ)^k*(F.at i).c := by
    intro k hk; have := i.2
    unfold fd ad B3.c; beta_reduce
    rw [if_pos (by omega),if_pos (by omega),show (192*0+16*(i:ℕ)+k)/8 = 2*i by omega,show (192*0+16*(i:ℕ)+k)%8 = k by omega,
      show (192*0+16*(i:ℕ)+8+k)/8 = 2*i+1 by omega,show (192*0+16*(i:ℕ)+8+k)%8 = k by omega,(getD_cen F V i).1,(getD_cen F V i).2.1]
    push_cast; ring
  have hv (i : Fin 6) : ∀ k < 8, vd (fun j => (ad F V W L K p q n n' j:ℝ)) 0 i k = p*(n:ℝ)^k*(V.at i).c := by
    intro k hk; have := i.2
    unfold vd ad B3.c; beta_reduce
    rw [if_pos (by omega),if_pos (by omega),show (192*0+96+16*(i:ℕ)+k)/8 = 12+2*i by omega,show (192*0+96+16*(i:ℕ)+k)%8 = k by omega,
      show (192*0+96+16*(i:ℕ)+8+k)/8 = 12+2*i+1 by omega,show (192*0+96+16*(i:ℕ)+8+k)%8 = k by omega,(getD_cen F V i).2.2.1,(getD_cen F V i).2.2.2]
    push_cast; ring
  have hr (j : ℕ) (hj : j < 24) : ad F V W L K p q n n' (384+j) = L.getD j 0 := by
    unfold ad; rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show 384+j-384 = j by omega]
  refine ⟨fun i t d' h₁ h₂ => ?_,fun i t h₁ => ?_,fun i t h₁ => ?_,fun t h₁ => ?_,fun t h₁ => ?_⟩
  · rw [(lin_node (d:=d') rfl (hf i) (hv i)).1,show 384+24*0+(i:ℕ) = 384+i by ring,hr _ (by omega)]; exact h.node i t d' h₁ h₂
  · rw [(lin_node (d:=eL) rfl (hf i) (hv i)).2,show 390+24*0+(i:ℕ) = 384+(6+i) by ring,hr _ (by omega)]; exact h.left i t h₁
  · rw [(lin_node (d:=eR) rfl (hf i) (hv i)).2,show 396+24*0+(i:ℕ) = 384+(12+i) by ring,hr _ (by omega)]; exact h.right i t h₁
  · rw [show 402+24*0 = 384+18 by rfl,show 403+24*0 = 384+19 by rfl,show 404+24*0 = 384+20 by rfl,hr _ (by omega),hr _ (by omega),hr _ (by omega)]; exact h.sleft t h₁
  · rw [show 405+24*0 = 384+21 by rfl,show 406+24*0 = 384+22 by rfl,show 407+24*0 = 384+23 by rfl,hr _ (by omega),hr _ (by omega),hr _ (by omega)]; exact h.sright t h₁
theorem dig_right (h : TestOK y μ Cc σ eL eR (s*(n'/125)) (q/2^100) f F W K) :
    DigOK Cc σ eL eR s 1 (fun t i => ker y μ t*f i) (fun t i => edg y μ t*f i) (fun t => slo y μ t) (fun j => (ad F V W L K p q n n' j:ℝ)) := by
  have hf (i : Fin 6) : ∀ k < 8, fd (fun j => (ad F V W L K p q n n' j:ℝ)) 1 i k = q*(n':ℝ)^k*(F.at i).c := by
    intro k hk; have := i.2
    unfold fd ad B3.c; beta_reduce
    rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega),show (192*1+16*(i:ℕ)+k-192)/8 = 2*i by omega,show (192*1+16*(i:ℕ)+k-192)%8 = k by omega,
      show (192*1+16*(i:ℕ)+8+k-192)/8 = 2*i+1 by omega,show (192*1+16*(i:ℕ)+8+k-192)%8 = k by omega,(getD_cen F W i).1,(getD_cen F W i).2.1]
    push_cast; ring
  have hv (i : Fin 6) : ∀ k < 8, vd (fun j => (ad F V W L K p q n n' j:ℝ)) 1 i k = q*(n':ℝ)^k*(W.at i).c := by
    intro k hk; have := i.2
    unfold vd ad B3.c; beta_reduce
    rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega),show (192*1+96+16*(i:ℕ)+k-192)/8 = 12+2*i by omega,show (192*1+96+16*(i:ℕ)+k-192)%8 = k by omega,
      show (192*1+96+16*(i:ℕ)+8+k-192)/8 = 12+2*i+1 by omega,show (192*1+96+16*(i:ℕ)+8+k-192)%8 = k by omega,(getD_cen F W i).2.2.1,(getD_cen F W i).2.2.2]
    push_cast; ring
  have hr (j : ℕ) : ad F V W L K p q n n' (408+j) = K.getD j 0 := by
    unfold ad; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),show 408+j-408 = j by omega]
  refine ⟨fun i t d' h₁ h₂ => ?_,fun i t h₁ => ?_,fun i t h₁ => ?_,fun t h₁ => ?_,fun t h₁ => ?_⟩
  · rw [(lin_node (d:=d') rfl (hf i) (hv i)).1,show 384+24*1+(i:ℕ) = 408+i by ring,hr]; exact h.node i t d' h₁ h₂
  · rw [(lin_node (d:=eL) rfl (hf i) (hv i)).2,show 390+24*1+(i:ℕ) = 408+(6+i) by ring,hr]; exact h.left i t h₁
  · rw [(lin_node (d:=eR) rfl (hf i) (hv i)).2,show 396+24*1+(i:ℕ) = 408+(12+i) by ring,hr]; exact h.right i t h₁
  · rw [show 402+24*1 = 408+18 by rfl,show 403+24*1 = 408+19 by rfl,show 404+24*1 = 408+20 by rfl,hr,hr,hr]; exact h.sleft t h₁
  · rw [show 405+24*1 = 408+21 by rfl,show 406+24*1 = 408+22 by rfl,show 407+24*1 = 408+23 by rfl,hr,hr,hr]; exact h.sright t h₁
end
end Wits.Gaussian.V14.Red.EP

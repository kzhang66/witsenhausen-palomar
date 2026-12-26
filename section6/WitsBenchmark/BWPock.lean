/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWPade
public import WitsBenchmark.PracPocketRaw_M

@[expose] public section

/-! `receipt` (family PracPocket) in natural numbers -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Pock
open Wits.Gaussian.Local.Low Wits.Gaussian.Local.Low.Rise Wits.Gaussian.Local.Scatter.Narrow
open BW BW.Pade
noncomputable section
def K₆ : Nat := 60000000000
def K₁ : Nat := 1000
def K₃ : Nat := 6000
def K₂ : Nat := 200000000000000000000000000000
def eL (R G M j : Nat) : Nat := force (raw% 2500*Nat.pow (j+2*R) 2) fun a => force (raw% 2500*Nat.pow (G-j) 2) fun b => force (raw% (2*j+K₃)*1000000) fun c =>
  pick (Nat.ble (raw% a) (raw% b+K₆)) (force (fS (raw% ((G+((j+K₁)-G))+2*R)*M) 1000000 a b) fun v => raw% v-(v-c)) c
def eN (R G M i j : Nat) : Nat := force (raw% 2500*Nat.pow (j+2*R) 2) fun a => force (raw% 2500*Nat.pow (G+i) 2) fun b => fS (raw% (G+2*R)*M) 1000000 a b
def eF (R i j l n : Nat) : Nat := inl%
  let c := 1000000-i*i; 2000000*(2*j*1000000+2*R*c)*(l+n)+c*(l*l+n*n)
def eH (K G i j l : Nat) : Nat := force (raw% 1000*G) fun u => force (raw% K+1000*j) fun v =>
  raw% (pick (Nat.ble v u) (raw% 2*j*1000000000-(i*i-1000000)*(u-v)) (raw% 2*j*1000000000+(j*j-1000000)*(v-u)))*l*1000
def cell (R G M K n : Nat) : Nat := force (raw% 10*n) fun i => force (raw% i+10) fun j => force (eL R G M j) fun l =>
  raw% (pick (Nat.ble (raw% i+1) 1000) (force (eN R G M i j) (eF R i j l)) (eH K G i j l))*force (raw% 2500*i*i) (fN 39895 100000)
def test (R G M B A : Nat) : Bool := both (Nat.ble (raw% 2*R) G) (force (raw% 1000*B+1+(1000*R*R)/(G-2*R)) fun K =>
  Nat.ble (raw% Sm (cell R G M K) 800+K₂) (raw% A*K₂))
theorem frc {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
theorem mn_if (a b c v K : Nat) : (if (a:Int)-b > (K:Int) then (c:Int) else min (c:Int) v) = ((if a ≤ b+K then v-(v-c) else c : Nat) : Int) := by
  split <;> split <;> omega
theorem cM : (1000000:Int) = ((1000000:Nat):Int) := by norm_num
theorem cK : (60000000000:Int) = ((K₆:Nat):Int) := by unfold K₆; norm_num
theorem eL_eq (R G M B : Nat) (j : Nat) : ceilingL ⟨R,G,M,B⟩ j = (eL R G M j : Int) := by
  unfold ceilingL nearArg eL
  simp only [frc,pick_ble]
  have ha : (2500:Int)*(((j:Int)+2*R)^2-(max ((G:Int)-j) 0)^2) = ((2500*(j+2*R)^2 : Nat) : Int)-((2500*(G-j)^2 : Nat) : Int) := by
    have : (max ((G:Int)-j) 0) = ((G-j : Nat) : Int) := by omega
    rw [this]; push_cast; ring
  have hm : (max (G:Int) (j+1000)+2*R)*M = ((((G+((j+K₁)-G))+2*R)*M : Nat) : Int) := by
    have : max (G:Int) (j+1000) = ((G+((j+K₁)-G) : Nat) : Int) := by unfold K₁; omega
    rw [this]; push_cast; ring
  have hc : (2*(j:Int)+6000)*1000000 = (((2*j+K₃)*1000000 : Nat) : Int) := by unfold K₃; push_cast; ring
  rw [ha,hm,hc,cM,cK,fS_eq,mn_if]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq]
theorem eN_eq (R G M B i j : Nat) : ceilingN ⟨R,G,M,B⟩ i j = (eN R G M i j : Int) := by
  unfold ceilingN awayArg eN
  simp only [frc]
  have ha : (2500:Int)*(((j:Int)+2*R)^2-((G:Int)+i)^2) = ((2500*(j+2*R)^2 : Nat) : Int)-((2500*(G+i)^2 : Nat) : Int) := by push_cast; ring
  have hm : ((G:Int)+2*R)*M = (((G+2*R)*M : Nat) : Int) := by push_cast; ring
  rw [ha,hm,cM,fS_eq]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.pow_eq]
theorem eF_eq (R G M B i j l n : Nat) (h : i ≤ 1000) : feeInt ⟨R,G,M,B⟩ i j l n = (eF R i j l n : Int) := by
  unfold feeInt eF
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  have : ((1000000-i*i : Nat) : Int) = 1000000-(i:Int)^2 := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  push_cast [this]
  ring
set_option maxRecDepth 20000 in
theorem eH_eq (R G M B i j l : Nat) (hR : 2*R ≤ G) (hi : 1000 ≤ i) (hj : i ≤ j) : faceInt ⟨R,G,M,B⟩ i j l = (eH (1000*B+1+(1000*R*R)/(G-2*R)) G i j l : Int) := by
  unfold faceInt lowerArg eH
  simp only [frc,pick_ble,Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  have hq : (1000*(R:Int)^2)/((G:Int)-2*R) = (((1000*R*R)/(G-2*R) : Nat) : Int) := by rw [Int.natCast_ediv,Nat.cast_sub hR]; push_cast; ring_nf
  rw [hq]
  generalize (1000*R*R)/(G-2*R) = q
  have hs : ((G:Int)-B-j)*1000-(1+(q:Int)) = ((1000*G : Nat) : Int)-((1000*B+1+q+1000*j : Nat) : Int) := by push_cast; ring
  rw [hs]
  generalize 1000*G = u
  generalize 1000*B+1+q+1000*j = v
  have h₁ : ((i*i-1000000 : Nat) : Int) = (i:Int)^2-1000000 := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have h₂ : ((j*j-1000000 : Nat) : Int) = (j:Int)^2-1000000 := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have h₃ : i*i-1000000 ≤ j*j-1000000 := Nat.sub_le_sub_right (Nat.mul_le_mul hj hj) _
  rw [← h₁,← h₂]
  obtain ⟨x,h_x⟩ : ∃ z, z = i*i-1000000 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_x] at *
  obtain ⟨y,h_y⟩ : ∃ z, z = j*j-1000000 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_y] at *
  rw [Nat.cast_mul,Nat.cast_mul]
  congr 2
  split
  · rename_i h
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ((v+w : Nat) : Int)-(v:Int) = (w:Int) := by push_cast; ring
    have m : x*w ≤ y*w := Nat.mul_le_mul_right _ h₃
    rw [e,Nat.add_sub_cancel_left,← Nat.cast_mul,← Nat.cast_mul,min_eq_left (by exact_mod_cast m)]
    omega
  · rename_i h
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    have e : (u:Int)-((u+w : Nat) : Int) = -(w:Int) := by push_cast; ring
    have m : x*w ≤ y*w := Nat.mul_le_mul_right _ h₃
    have m' : (x:Int)*w ≤ (y:Int)*w := by exact_mod_cast m
    rw [e,Nat.add_sub_cancel_left,min_eq_right (by linarith),Nat.cast_add,Nat.cast_mul y w]
    have : (0:Int) ≤ (y:Int)*w := by positivity
    rw [max_eq_left (by push_cast; nlinarith)]
    push_cast; ring
theorem cA : (39895:Int) = ((39895:Nat):Int) := by norm_num
theorem cB : (100000:Int) = ((100000:Nat):Int) := by norm_num
theorem cell_eq (R G M B n : Nat) (hR : 2*R ≤ G) : chargeCell ⟨R,G,M,B⟩ n = (cell R G M (1000*B+1+(1000*R*R)/(G-2*R)) n : Int) := by
  unfold chargeCell lossInt cell
  simp only [frc,pick_ble]
  have h₀ : (10:Int)*(n:Int) = ((10*n : Nat) : Int) := by push_cast; ring
  have h₁ : (((10*n : Nat) : Int))+10 = ((10*n+10 : Nat) : Int) := by push_cast; ring
  have h₂ : (-2500:Int)*(((10*n : Nat) : Int))^2 = -((2500*(10*n)*(10*n) : Nat) : Int) := by push_cast; ring
  have ht := tN_eq 39895 100000 (2500*(10*n)*(10*n))
  rw [h₀,h₁,h₂,eL_eq,eN_eq,cA,cB,ht,← fN_eq]
  simp only [Nat.mul_eq,Nat.add_eq]
  generalize 10*n = i
  rw [Nat.cast_mul]
  congr 1
  by_cases h : i < 1000
  · rw [if_pos (by exact_mod_cast h),if_pos (by omega),eF_eq _ _ _ _ _ _ _ _ (by omega)]
  · rw [if_neg (by exact_mod_cast h),if_neg (by omega),eH_eq _ _ _ _ _ _ _ hR (by omega) (by omega)]
theorem fin_of {t A : Nat} {T : Int} (e : T = (t : Int)) (h : Nat.ble (raw% t+K₂) (raw% A*K₂) = true) : decide (T+2*10^29 ≤ (A:Int)*(2*10^29)) = true := by
  rw [ble_iff] at h
  simp only [Nat.mul_eq,Nat.add_eq] at h
  apply decide_eq_true
  have k : (2*10^29:Int) = ((K₂:Nat):Int) := by unfold K₂; norm_num
  rw [e,k]
  exact_mod_cast h
theorem bill_of {R G M B A : Nat} (h : test R G M B A = true) : receipt ⟨R,G,M,B⟩ A = true := by
  have h' := both_iff.mp h
  have hR := ble_iff.mp h'.1
  have h₂ := h'.2
  rw [force_eq] at h₂
  exact fin_of (tile_eq 800 fun i _ => cell_eq R G M B i hR) h₂
end
end BW.Pock

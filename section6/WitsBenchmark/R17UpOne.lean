/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17UpRow

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 15: the constants of a row computed in the kernel. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

def P60 : ℕ := 1152921504606846976
def P140 : ℕ := 1393796574908163946345982392040522594123776
theorem P60_eq : P60 = 2^60 := by unfold P60;norm_num
theorem P140_eq : P140 = 2^140 := by unfold P140;norm_num

/-- The part of a test that does not depend on the price. -/
def cC (kn C₀ C₁ i : ℕ) : ℕ := Nat.add (Nat.add (dc (Nat.mul kn kn) 1573856 100000) (dc (exHi 15960 (Nat.mul 38 i) 1000) 48 75557863725914323419136000000))
  (Nat.add 851083777008700 (Nat.add (dc (Nat.mul (Nat.mul kn C₀) (Nat.mul kn C₀)) 495 687194767360000000000)
    (dc (Nat.mul (Nat.mul kn C₁) (Nat.mul kn C₁)) 495 720575940379279360000000000)))

/-- All constants of a row, then the pass. -/
def rowUp (L : ℕ → ℕ → ℕ) (t : RT) (kn C₀ C₁ kk ke lq z N lo hi i : ℕ) : Bool :=
  force (dc i P60 100) fun yS =>
  force (dc (exHi 0 i 100) (Nat.mul kn 65) (Nat.mul 100 P140)) fun al =>
  force (dc (exHi i 0 200) (Nat.mul 353 (Nat.mul i kn)) (Nat.mul 10000 P140)) fun b₁ =>
  force (dc (exHi 0 i 100) (Nat.mul 35 (Nat.mul i kn)) (Nat.mul 1000 P140)) fun b₂ =>
  force (dc (exHi 0 i 200) (Nat.mul 1765 kn) (Nat.mul 1000 P140)) fun b₃ =>
  force (dc (Nat.sub N (Nat.succ z)) (Nat.mul 8388608 kn) 10) fun E =>
  force (Nat.div (Nat.mul (Nat.add (Nat.add (Nat.mul 400 i) (Nat.mul i i)) 20000) (Nat.mul 1048576 kn)) 10000) fun L' =>
  force (Nat.div (Nat.mul 8388608 kn) 10) fun de =>
  force (dc kn 1850736640 1000) fun h₁ =>
  force (dc kn 68157440 100) fun h₂ =>
  force (Nat.mul 2097152 kn) fun hL =>
  force (dc (exHi 20 0 i) 1 S100) fun e₁ =>
  force (dc (exHi 0 20 i) 1 S100) fun e₂ =>
  force (dc (exHi 0 1600 (Nat.mul i i)) 1 S100) fun e₃ =>
  force (dc (exHi 0 (Nat.mul 10 kk) i) 1 S100) fun e₄ =>
  force (dc (exHi (Nat.mul 10 ke) 0 i) 1 S100) fun e₅ =>
  force (dc (exHi (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
    15957720 (Nat.mul i 12089258196146291747061760000000000)) fun P =>
  force (dc (exHi (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100) fun R =>
  force (dc (exHi (Nat.mul i i) (Nat.mul 8000 z) (Nat.mul 400 i)) 1 S100) fun p =>
  force (dc (exHi (Nat.mul 8000 z) (Nat.mul i i) (Nat.mul 400 i)) 1 S100) fun r =>
  force (dc (exHi (Nat.mul 8000 (Nat.mul z kk)) (Nat.mul (Nat.mul i i) kk) (Nat.mul 800 i)) (Nat.mul kn C₀) V160) fun a =>
  force (dc (exHi (Nat.mul (Nat.mul i i) ke) (Nat.mul 8000 (Nat.mul z ke)) (Nat.mul 800 i)) (Nat.mul kn C₁) (Nat.mul 1024 V160)) fun b =>
  force (cC kn C₀ C₁ i) fun C =>
  fst yS al b₁ b₂ b₃ E L' de h₁ h₂ hL (Nat.mul 20004 (Nat.sub 16 lq)) (Nat.mul 20004 lq) (Nat.mul 20016 (Nat.sub 16 lq)) (Nat.mul 20016 lq) e₁ e₂ e₃ e₄ e₅
    (fin4 L (Nat.add (Nat.pred N) (Nat.sub 210 z)) C t i lo hi) (Nat.sub N 2) P R p r a b

def pz (kn C₀ C₁ kk ke lq m : ℕ) : Par := ⟨kn/2^40,lq/16,C₀/2^20,C₁/2^30,kk/4,ke/4,m⟩

/-- Ranges of the parameters. -/
structure PR (kn C₀ C₁ kk ke lq m : ℕ) : Prop where
  k₀ : 0 < kn
  k₁ : kn ≤ 11300000000
  c₀ : 0 < C₀
  c₁ : 0 < C₁
  kk : kk ≤ 12
  ke : ke ≤ 12
  lq : lq ≤ 16
  m : m ≤ 3

variable {kn C₀ C₁ kk ke lq m z N lo hi i : ℕ}
theorem PR.ok (h : PR kn C₀ C₁ kk ke lq m) : (pz kn C₀ C₁ kk ke lq m).Ok := by
  have k₀ : (0:ℝ) < kn := by exact_mod_cast h.k₀
  have k₁ : (kn:ℝ) ≤ 11300000000 := by exact_mod_cast h.k₁
  have c₀ : (0:ℝ) < C₀ := by exact_mod_cast h.c₀
  have c₁ : (0:ℝ) < C₁ := by exact_mod_cast h.c₁
  have a₁ : (kk:ℝ) ≤ 12 := by exact_mod_cast h.kk
  have a₂ : (ke:ℝ) ≤ 12 := by exact_mod_cast h.ke
  have a₃ : (lq:ℝ) ≤ 16 := by exact_mod_cast h.lq
  unfold pz
  constructor <;> (try dsimp only)
  · positivity
  · rw [div_le_iff₀ (by positivity)];linarith only [k₁]
  · positivity
  · linarith only [a₃]
  · positivity
  · positivity
  · positivity
  · linarith only [a₁]
  · positivity
  · linarith only [a₂]
  exact h.m

theorem ex_one {a b q : ℕ} (hq : 0 < q) (hp : a ≤ 1000*q+b) : Real.exp (((a:ℝ)-b)/q)*2^60 ≤ dc (exHi a b q) 1 S100 :=
  dc_ok S_pos (exHi_ok hq hp) (by rw [S100_eq];push_cast;ring)

theorem ex_at {a b q : ℕ} {x : ℝ} (hq : 0 < q) (hp : a ≤ 1000*q+b) (hx : ((a:ℝ)-b)/q = x) : Real.exp x*2^160 ≤ exHi a b q := by
  rw [←hx];exact exHi_ok hq hp

/-- The constants as a structure. -/
def co (kn kk ke lq z N i : ℕ) : Co := ⟨dc i P60 100,dc (exHi 0 i 100) (Nat.mul kn 65) (Nat.mul 100 P140),
  dc (exHi i 0 200) (Nat.mul 353 (Nat.mul i kn)) (Nat.mul 10000 P140),
  dc (exHi 0 i 100) (Nat.mul 35 (Nat.mul i kn)) (Nat.mul 1000 P140),
  dc (exHi 0 i 200) (Nat.mul 1765 kn) (Nat.mul 1000 P140),
  dc (Nat.sub N (Nat.succ z)) (Nat.mul 8388608 kn) 10,
  Nat.div (Nat.mul (Nat.add (Nat.add (Nat.mul 400 i) (Nat.mul i i)) 20000) (Nat.mul 1048576 kn)) 10000,
  Nat.div (Nat.mul 8388608 kn) 10,dc kn 1850736640 1000,dc kn 68157440 100,Nat.mul 2097152 kn,
  Nat.mul 20004 (Nat.sub 16 lq),Nat.mul 20004 lq,Nat.mul 20016 (Nat.sub 16 lq),Nat.mul 20016 lq,
  dc (exHi 20 0 i) 1 S100,dc (exHi 0 20 i) 1 S100,dc (exHi 0 1600 (Nat.mul i i)) 1 S100,dc (exHi 0 (Nat.mul 10 kk) i) 1 S100,dc (exHi (Nat.mul 10 ke) 0 i) 1 S100⟩

theorem co_ok (h : PR kn C₀ C₁ kk ke lq m) (hi : 420 ≤ i) (hi' : i ≤ 1210) (hz : z+1 ≤ N) : (co kn kk ke lq z N i).Ok (pz kn C₀ C₁ kk ke lq m) ((i:ℝ)/100) z N := by
  have i₀ : 0 < i := by omega
  have i₁ : (0:ℝ) < i := by exact_mod_cast i₀
  have p₁ : 0 < P140 := by unfold P140;norm_num
  have r₁ : (P140:ℝ) = 2^140 := by unfold P140;norm_num
  have r₂ : (P60:ℝ) = 2^60 := by unfold P60;norm_num
  have a₃ := h.lq
  have l₁ : ((16-lq:ℕ):ℝ) = 16-lq := by rw [Nat.cast_sub a₃];rfl
  have kk' := h.kk
  have ke' := h.ke
  unfold pz
  constructor <;> dsimp only [co]
  · exact dc_one (by norm_num) (by rw [r₂];push_cast;ring)
  · refine dc_ok (Nat.mul_pos (by norm_num) p₁) (ex_at (x:=-((i:ℝ)/100)) (by norm_num) (by omega) (by push_cast;ring)) ?_
    simp only [Nat.mul_eq,Nat.cast_mul,r₁];push_cast;ring
  · refine dc_ok (Nat.mul_pos (by norm_num) p₁) (ex_at (x:=(i:ℝ)/100/2) (by norm_num) (by omega) (by push_cast;ring)) ?_
    simp only [Nat.mul_eq,Nat.cast_mul,r₁];push_cast;ring
  · refine dc_ok (Nat.mul_pos (by norm_num) p₁) (ex_at (x:=-((i:ℝ)/100)) (by norm_num) (by omega) (by push_cast;ring)) ?_
    simp only [Nat.mul_eq,Nat.cast_mul,r₁];push_cast;ring
  · refine dc_ok (Nat.mul_pos (by norm_num) p₁) (ex_at (x:=-((i:ℝ)/100/2)) (by norm_num) (by omega) (by push_cast;ring)) ?_
    simp only [Nat.mul_eq,Nat.cast_mul,r₁];push_cast;ring
  · refine dc_one (by norm_num) ?_
    rw [show ((Nat.sub N (Nat.succ z):ℕ):ℝ) = N-(z+1) by rw [show Nat.sub N (Nat.succ z) = N-(z+1) from rfl,Nat.cast_sub hz];push_cast;ring]
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine (div_lo _ _).trans (le_of_eq ?_)
    simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;ring
  · refine (div_lo _ _).trans (le_of_eq ?_)
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · exact dc_one (by norm_num) (by push_cast;ring)
  · exact dc_one (by norm_num) (by push_cast;ring)
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.sub_eq,Nat.cast_mul,l₁];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.sub_eq,Nat.cast_mul,l₁];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (by omega))
    congr 2;push_cast;field_simp;norm_num
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (by omega))
    congr 2;push_cast;field_simp;norm_num
  · refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos i₀ i₀) (Nat.zero_le _))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (Nat.zero_le _))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  refine le_trans (le_of_eq ?_) (ex_one i₀ (by simp only [Nat.mul_eq];omega))
  congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)

theorem st_ok (h : PR kn C₀ C₁ kk ke lq m) (hi : 420 ≤ i) (hi' : i ≤ 1210) (hz : z ≤ 100) : St (pz kn C₀ C₁ kk ke lq m) ((i:ℝ)/100) (-z)
    (dc (exHi (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
      15957720 (Nat.mul i 12089258196146291747061760000000000))
    (dc (exHi (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100)
    (dc (exHi (Nat.mul i i) (Nat.mul 8000 z) (Nat.mul 400 i)) 1 S100)
    (dc (exHi (Nat.mul 8000 z) (Nat.mul i i) (Nat.mul 400 i)) 1 S100)
    (dc (exHi (Nat.mul 8000 (Nat.mul z kk)) (Nat.mul (Nat.mul i i) kk) (Nat.mul 800 i)) (Nat.mul kn C₀) V160)
    (dc (exHi (Nat.mul (Nat.mul i i) ke) (Nat.mul 8000 (Nat.mul z ke)) (Nat.mul 800 i)) (Nat.mul kn C₁) (Nat.mul 1024 V160)) := by
  have i₀ : 0 < i := by omega
  have i₁ : (0:ℝ) < i := by exact_mod_cast i₀
  have v₀ : 0 < V160 := by unfold V160;norm_num
  have hx : kx ((i:ℝ)/100) (-z) = ((i:ℝ)^2-8000*z)/(200*i) := by unfold kx;push_cast;field_simp;(try ring)
  have k₁ := h.kk
  have k₂ := h.ke
  have z₁ : z*kk ≤ 100*12 := Nat.mul_le_mul hz k₁
  have z₂ : i*i*ke ≤ i*1210*12 := Nat.mul_le_mul (Nat.mul_le_mul_left i hi') k₂
  have z₃ : i*i ≤ i*1210 := Nat.mul_le_mul_left i hi'
  constructor
  · unfold Pw nd
    rw [hx]
    have e := exHi_ok (a:=Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (b:=Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (q:=Nat.mul 80000 (Nat.mul i i))
      (Nat.mul_pos (by norm_num) (Nat.mul_pos i₀ i₀)) (by
        have := Nat.mul_le_mul_right (i*i) hz
        simp only [Nat.mul_eq,Nat.add_eq];omega)
    have e' : (((Nat.mul 16000 (Nat.mul z (Nat.mul i i)):ℕ):ℝ)-(Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z)):ℕ))/(Nat.mul 80000 (Nat.mul i i):ℕ) =
        -((((i:ℝ)^2-8000*z)/(200*i))^2/2) := by
      simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
    rw [e'] at e
    have r := mul_le_mul_of_nonneg_right root_range.2 (Real.exp_pos (-((((i:ℝ)^2-8000*z)/(200*i))^2/2))).le
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (show 0 ≤ 0.4/((i:ℝ)/100) by positivity)) (by positivity)) ?_
    refine dc_ok (Nat.mul_pos i₀ (by norm_num)) e ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · rw [hx]
    refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos (by norm_num) (Nat.mul_pos i₀ i₀)) (by simp only [Nat.mul_eq,Nat.add_eq];nlinarith only [hz,hi]))
    congr 2;simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
  · rw [hx]
    refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos (by norm_num) i₀) (by simp only [Nat.mul_eq];omega))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · rw [hx]
    refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos (by norm_num) i₀) (by simp only [Nat.mul_eq];omega))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · rw [hx]
    refine dc_ok v₀ (ex_at (Nat.mul_pos (by norm_num) i₀) (by simp only [Nat.mul_eq];omega)
      (show _ = -(pz kn C₀ C₁ kk ke lq m).k₀*(((i:ℝ)^2-8000*z)/(200*i)) from ?_)) ?_
    · unfold pz;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
    rw [V160_eq];unfold pz;simp only [Nat.mul_eq,Nat.cast_mul];ring
  rw [hx]
  refine dc_ok (Nat.mul_pos (by norm_num) v₀) (ex_at (Nat.mul_pos (by norm_num) i₀) (by simp only [Nat.mul_eq];omega)
    (show _ = (pz kn C₀ C₁ kk ke lq m).κ*(((i:ℝ)^2-8000*z)/(200*i)) from ?_)) ?_
  · unfold pz;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  rw [show ((Nat.mul 1024 V160:ℕ):ℝ) = 1024*2^160 by rw [Nat.mul_eq,Nat.cast_mul,V160_eq];norm_num];unfold pz;simp only [Nat.mul_eq,Nat.cast_mul];ring

theorem cC_ok (hi : 420 ≤ i) : ((pz kn C₀ C₁ kk ke lq m).k^2*0.98366+farB ((i:ℝ)/100)+(4.4e-11+4.95e-8*(((pz kn C₀ C₁ kk ke lq m).k*(pz kn C₀ C₁ kk ke lq m).c₀)^2+
    ((pz kn C₀ C₁ kk ke lq m).k*(pz kn C₀ C₁ kk ke lq m).c₁)^2)))*2^84 ≤ cC kn C₀ C₁ i := by
  have h₁ : ((kn:ℝ)/2^40)^2*0.98366*2^84 ≤ dc (Nat.mul kn kn) 1573856 100000 := dc_one (by norm_num) (by rw [Nat.mul_eq,Nat.cast_mul];push_cast;ring)
  have h₂ : farB ((i:ℝ)/100)*2^84 ≤ dc (exHi 15960 (Nat.mul 38 i) 1000) 48 75557863725914323419136000000 := by
    refine dc_ok (Y:=Real.exp (-3.8*((i:ℝ)/100-4.2))) (by norm_num) (ex_at (by norm_num) (by omega) (by rw [Nat.mul_eq,Nat.cast_mul];push_cast;ring)) ?_
    unfold farB;push_cast;ring
  have h₃ : 4.95e-8*((kn:ℝ)/2^40*(C₀/2^20))^2*2^84 ≤ dc (Nat.mul (Nat.mul kn C₀) (Nat.mul kn C₀)) 495 687194767360000000000 :=
    dc_one (by norm_num) (by simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring)
  have h₄ : 4.95e-8*((kn:ℝ)/2^40*(C₁/2^30))^2*2^84 ≤ dc (Nat.mul (Nat.mul kn C₁) (Nat.mul kn C₁)) 495 720575940379279360000000000 :=
    dc_one (by norm_num) (by simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring)
  have h₅ : (4.4e-11:ℝ)*2^84 ≤ (851083777008700:ℕ) := by norm_num
  unfold cC pz
  (try dsimp only)
  simp only [Nat.add_eq]
  generalize dc (Nat.mul kn kn) 1573856 100000 = a at *
  generalize dc (exHi 15960 (Nat.mul 38 i) 1000) 48 75557863725914323419136000000 = b at *
  generalize dc (Nat.mul (Nat.mul kn C₀) (Nat.mul kn C₀)) 495 687194767360000000000 = c at *
  generalize dc (Nat.mul (Nat.mul kn C₁) (Nat.mul kn C₁)) 495 720575940379279360000000000 = d at *
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem rowUp_ok {L : ℕ → ℕ → ℕ} {t : RT} (h : PR kn C₀ C₁ kk ke lq m) (hL : Lit L) (hi₀ : 420 ≤ i) (hi' : i ≤ 1210) (hz : z ≤ 100) (hN : 2 ≤ N) (hz₁ : z+1 ≤ N)
    (hM : hi/4+210-z+N ≤ 426) (hs : sgl t 0 320 = true) (hn : hi ≤ 320) (ho : t.at leafHi hi i = 0) (H : rowUp L t kn C₀ C₁ kk ke lq z N lo hi i = true) :
    ∀ K, lo ≤ K → K ≤ hi → (pz kn C₀ C₁ kk ke lq m).R (Dl L) z N (K+840-4*z) ((i:ℝ)/100) ≤ (dHi (t.at leafHi K i):ℝ)/2097152000 := by
  unfold rowUp at H
  simp only [force_eq] at H
  have hy : 4.2 ≤ (i:ℝ)/100 := by
    have : (420:ℝ) ≤ i := by exact_mod_cast hi₀
    linarith only [this]
  exact prices_ok hy (co_ok h hi₀ hi' hz₁) h.ok hN hL (st_ok h hi₀ hi' hz) (by omega) hM (by omega) hs hn ho (cC_ok hi₀) H

end Wits.Gaussian.V14.R17
end

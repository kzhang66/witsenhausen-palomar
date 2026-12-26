/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColReals_T
public import WitsBenchmark.E17ColNod
public import WitsBenchmark.E17ColCap

@[expose] public section

/-! E.17, force columns: the finishing tests of one node. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

theorem zle_ok {x y : ℤ} (h : zle x y = true) : x ≤ y := by
  cases x with
  | ofNat m => cases y with
    | ofNat n => exact Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h)
    | negSucc n => exact absurd h (by simp [zle])
  | negSucc m => cases y with
    | ofNat n => exact (Int.negSucc_lt_zero m).le.trans (Int.natCast_nonneg n)
    | negSucc n =>
      have : n ≤ m := Nat.le_of_ble_eq_true h
      omega
theorem zmin_eq (x : ℤ) : zmin x = min x 0 := by
  cases x with
  | ofNat m => exact (min_eq_right (Int.natCast_nonneg m)).symm
  | negSucc m => exact (min_eq_left (Int.negSucc_lt_zero m).le).symm
theorem zmax_eq (x : ℤ) : zmax x = max x 0 := by
  cases x with
  | ofNat m => exact (max_eq_left (Int.natCast_nonneg m)).symm
  | negSucc m => exact (max_eq_right (Int.negSucc_lt_zero m).le).symm
theorem neg_nat (n : ℕ) : Int.negOfNat n = -(n:ℤ) := by cases n <;> rfl
theorem zsub_eq (x : ℤ) (n : ℕ) : zsub x n = x-n := by unfold zsub;rw [za_eq,neg_nat];rfl
theorem zd_sub (m n : ℕ) : zd m n = (m:ℤ)-n := by rw [zd_eq];exact Int.subNatNat_eq_coe

theorem under_ok {l u d : ℕ} {c v : ℤ} (h : under (2097152000*l) (2097152000*u) d c v = true) (hd : 0 < d) {F x : ℝ}
    (hl : (l:ℝ)/1152921504606846976 ≤ F) (hu : F ≤ (u:ℝ)/1152921504606846976)
    (hx : (v:ℝ)*1152921504606846976 ≤ d*x) (hF : 0 < F) : rd c ≤ F*x := by
  unfold under at h
  simp only [seqZ_eq,zm_eq] at h
  obtain ⟨h₁,h₂⟩ := cond_true h
  have h₁ : (c:ℝ)*(d:ℝ) ≤ (2097152000*(l:ℝ))*v := by exact_mod_cast zle_ok h₁
  have h₂ : (c:ℝ)*(d:ℝ) ≤ (2097152000*(u:ℝ))*v := by exact_mod_cast zle_ok h₂
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ (by norm_num)] at hl
  rw [le_div_iff₀ (by norm_num)] at hu
  have h₃ : (c:ℝ)*(d:ℝ) ≤ 2097152000*(F*1152921504606846976)*v := by
    rcases le_total 0 (v:ℝ) with hv|hv
    · have := mul_le_mul_of_nonneg_right hl hv
      linarith only [h₁,this]
    have := mul_le_mul_of_nonpos_right hu hv
    linarith only [h₂,this]
  have h₄ := mul_le_mul_of_nonneg_left hx hF.le
  unfold rd
  rw [div_le_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_right ?_ hd'
  linarith only [h₃,h₄]
theorem above_ok {l u d : ℕ} {c v : ℤ} (h : above (2097152000*l) (2097152000*u) d c v = true) (hd : 0 < d) {F x : ℝ}
    (hl : (l:ℝ)/1152921504606846976 ≤ F) (hu : F ≤ (u:ℝ)/1152921504606846976)
    (hx : d*x ≤ (v:ℝ)*1152921504606846976) (hF : 0 < F) : F*x ≤ rd c := by
  unfold above at h
  simp only [seqZ_eq,zm_eq] at h
  obtain ⟨h₁,h₂⟩ := cond_true h
  have h₁ : (2097152000*(l:ℝ))*v ≤ (c:ℝ)*(d:ℝ) := by exact_mod_cast zle_ok h₁
  have h₂ : (2097152000*(u:ℝ))*v ≤ (c:ℝ)*(d:ℝ) := by exact_mod_cast zle_ok h₂
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ (by norm_num)] at hl
  rw [le_div_iff₀ (by norm_num)] at hu
  have h₃ : 2097152000*(F*1152921504606846976)*v ≤ (c:ℝ)*(d:ℝ) := by
    rcases le_total 0 (v:ℝ) with hv|hv
    · have := mul_le_mul_of_nonneg_right hu hv
      linarith only [h₂,this]
    have := mul_le_mul_of_nonpos_right hl hv
    linarith only [h₁,this]
  have h₄ := mul_le_mul_of_nonneg_left hx hF.le
  unfold rd
  rw [le_div_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_right ?_ hd'
  linarith only [h₃,h₄]

/-- What the digits of a node say: `x i` is the difference of digit `i` and the offset digit. -/
structure Digits (D : ℕ) (A : ℕ → ℝ) : Prop where
  near : ∀ i < 14, |((digF D i:ℝ)-(digF D 5:ℝ))-340282366920938463463374607431768211456*(scl i*A i)| ≤ (EPS:ℝ)

theorem mix_box {u v w : ℝ} (h : Mom u v w) (L : ℕ → ℝ) :
    480*L 0+min (10*L 2) 0-(80*|L 1|+|L 3|) ≤ 960*mix u v w L ∧
    960*mix u v w L ≤ 480*L 0+max (10*L 2) 0+(80*|L 1|+|L 3|) := by
  have h₁ := mul_le_mul_of_nonneg_right h.third (abs_nonneg (L 1))
  have h₃ := mul_le_mul_of_nonneg_right h.fifth (abs_nonneg (L 3))
  rw [←abs_mul] at h₁ h₃
  obtain ⟨a₁,b₁⟩ := abs_le.mp h₁
  obtain ⟨a₃,b₃⟩ := abs_le.mp h₃
  have hv := (abs_le.mp h.fourth).2
  have h₂ : min (10*L 2) 0 ≤ 40*(v*L 2) ∧ 40*(v*L 2) ≤ max (10*L 2) 0 := by
    rcases le_total 0 (L 2) with hL|hL
    · rw [min_eq_right (by positivity),max_eq_left (by positivity)]
      have := mul_le_mul_of_nonneg_right hv hL
      exact ⟨by have := mul_nonneg h.pos hL;linarith only [this],by linarith only [this]⟩
    rw [min_eq_left (by linarith only [hL]),max_eq_right (by linarith only [hL])]
    have := mul_le_mul_of_nonpos_right hv hL
    exact ⟨by linarith only [this],by have := mul_nonpos_of_nonneg_of_nonpos h.pos hL;linarith only [this]⟩
  unfold mix
  constructor
  · linarith only [a₁,a₃,h₂.1]
  linarith only [b₁,b₃,h₂.2]

theorem EPS_real : (EPS:ℝ) = 12259964326927110866866776217202473468949912977468817408 := by unfold EPS;norm_num
theorem EPS_nn : (0:ℝ) ≤ EPS := Nat.cast_nonneg _

/-- The four sums of one side, the error and the tail. Here `K = 2^128*2^17*scale`. -/
theorem sideOK_ok {l u d c E V j : ℕ} {x₀ x₁ x₂ x₃ : ℤ}
    (h : sideOK (2097152000*l) (2097152000*u) d c E V j x₀ x₁ x₂ x₃ = true) (hd : 0 < d)
    {F s q e : ℝ} (hs : 0 ≤ s) {L : ℕ → ℝ} (hF : 0 < F)
    (hl : (l:ℝ)/1152921504606846976 ≤ F) (hu : F ≤ (u:ℝ)/1152921504606846976)
    (h₀ : |(x₀:ℝ)-s*L 0| ≤ EPS) (h₁ : |(x₁:ℝ)-s*L 1| ≤ EPS) (h₂ : |(x₂:ℝ)-s*L 2| ≤ EPS) (h₃ : |(x₃:ℝ)-s*L 3| ≤ EPS)
    (hE : q*e ≤ E) (hd' : (d:ℝ) = 960*(s*T70)*1152921504606846976) (hq : (c:ℝ)*q = 960*(s*T70))
    {a b γ : ℝ} (hm : Mom a b γ) :
    rd (claim V j) ≤ F*(mix a b γ L-e) ∧ F*(mix a b γ L+e) ≤ rd (claim V (j+1)) := by
  unfold sideOK at h
  simp only [seqN_eq] at h
  obtain ⟨t₁,t₂⟩ := cond_true h
  obtain ⟨m₁,m₂⟩ := mix_box hm L
  obtain ⟨a₀,b₀⟩ := abs_le.mp h₀
  obtain ⟨a₂,b₂⟩ := abs_le.mp h₂
  have hT : (0:ℝ) ≤ T70 := Nat.cast_nonneg _
  have hE' := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α:=ℝ) c)
  have k₁ : s*|L 1| ≤ |(x₁:ℝ)|+EPS := by
    rw [←abs_of_nonneg hs,←abs_mul]
    have := abs_sub_abs_le_abs_sub (s*L 1) (x₁:ℝ)
    rw [abs_sub_comm] at this
    linarith only [this,h₁]
  have k₃ : s*|L 3| ≤ |(x₃:ℝ)|+EPS := by
    rw [←abs_of_nonneg hs,←abs_mul]
    have := abs_sub_abs_le_abs_sub (s*L 3) (x₃:ℝ)
    rw [abs_sub_comm] at this
    linarith only [this,h₃]
  have w : ((Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 80 (Nat.add (zn x₁) EPS)) (zn x₃)) EPS) T70) (Nat.mul c E):ℕ):ℝ) =
      (80*(|(x₁:ℝ)|+EPS)+|(x₃:ℝ)|+EPS)*T70+c*E := by
    simp only [Nat.add_eq,Nat.mul_eq,zn_eq]
    push_cast
    rw [abs_cast,abs_cast]
  have W : (80*(s*|L 1|)+s*|L 3|)*T70 ≤ (80*(|(x₁:ℝ)|+EPS)+|(x₃:ℝ)|+EPS)*T70 :=
    mul_le_mul_of_nonneg_right (by linarith only [k₁,k₃]) hT
  constructor
  · refine under_ok t₁ hd hl hu ?_ hF
    simp only [zsub_eq,zm_eq,za_eq,zmin_eq,Int.ofNat_eq_coe]
    rw [Int.cast_sub,Int.cast_natCast,w]
    have p₂ : min (10*((x₂:ℝ)-EPS)) 0 ≤ s*min (10*L 2) 0 := by
      rw [mul_min_of_nonneg _ _ hs,mul_zero]
      exact min_le_min_right _ (by linarith only [b₂])
    have p : (480*((x₀:ℝ)-EPS)+min (10*((x₂:ℝ)-EPS)) 0)*T70 ≤ (480*(s*L 0)+s*min (10*L 2) 0)*T70 :=
      mul_le_mul_of_nonneg_right (by linarith only [p₂,b₀]) hT
    have m := mul_le_mul_of_nonneg_left m₁ (mul_nonneg hs hT)
    rw [hd']
    push_cast
    have key : (480*((x₀:ℝ)-EPS)+min (10*((x₂:ℝ)-EPS)) 0)*T70-((80*(|(x₁:ℝ)|+EPS)+|(x₃:ℝ)|+EPS)*T70+c*E) ≤
        960*(s*T70)*(mix a b γ L-e) := by
      have : (c:ℝ)*(q*e) = 960*(s*T70)*e := by rw [←mul_assoc,hq]
      rw [this] at hE'
      linarith only [p,W,m,hE']
    have := mul_le_mul_of_nonneg_right key (by norm_num : (0:ℝ) ≤ 1152921504606846976)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · ring
    ring
  refine above_ok t₂ hd hl hu ?_ hF
  simp only [zm_eq,za_eq,zmax_eq,Int.ofNat_eq_coe]
  rw [Int.cast_add,Int.cast_natCast,w]
  have p₂ : s*max (10*L 2) 0 ≤ max (10*((x₂:ℝ)+EPS)) 0 := by
    rw [mul_max_of_nonneg _ _ hs,mul_zero]
    exact max_le_max_right _ (by linarith only [a₂])
  have p : (480*(s*L 0)+s*max (10*L 2) 0)*T70 ≤ (480*((x₀:ℝ)+EPS)+max (10*((x₂:ℝ)+EPS)) 0)*T70 :=
    mul_le_mul_of_nonneg_right (by linarith only [p₂,a₀]) hT
  have m := mul_le_mul_of_nonneg_left m₂ (mul_nonneg hs hT)
  rw [hd']
  push_cast
  have key : 960*(s*T70)*(mix a b γ L+e) ≤
      (480*((x₀:ℝ)+EPS)+max (10*((x₂:ℝ)+EPS)) 0)*T70+((80*(|(x₁:ℝ)|+EPS)+|(x₃:ℝ)|+EPS)*T70+c*E) := by
    have : (c:ℝ)*(q*e) = 960*(s*T70)*e := by rw [←mul_assoc,hq]
    rw [this] at hE'
    linarith only [p,W,m,hE']
  have := mul_le_mul_of_nonneg_right key (by norm_num : (0:ℝ) ≤ 1152921504606846976)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · ring
  ring
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col

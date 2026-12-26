/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColCell

@[expose] public section

/-! E.17, force columns: the kernel test of one gap row and its meaning, the slot totals. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-! ### Slot values in terms of the real data -/
/-- Scale of slot `i`. -/
def scl : ℕ → ℝ
  | 5 => 0
  | 1 => 59029581035870565172450000000
  | 0 | 2 | 3 | 4 => 34359738368000000000000000000
  | 6 | 7 | 8 | 9 => 1677721600000000000000000000000
  | _ => 19807040628566084398805417984
/-- Entry `i` of part `x` of a site. -/
def ent (T : Site) : Bool → ℕ → ℝ
  | _,5 => 0
  | _,1 => T.P
  | true,2 => T.l₁ 0 | true,3 => T.l₁ 1 | true,4 => T.l₁ 2 | true,0 => T.l₁ 3
  | true,6 => T.r₁ 0 | true,7 => T.r₁ 1 | true,8 => T.r₁ 2 | true,9 => T.r₁ 3
  | true,10 => T.s₁ | true,11 => T.p₁ | true,12 => T.q₁ | true,13 => T.k₁
  | false,2 => T.l₀ 0 | false,3 => T.l₀ 1 | false,4 => T.l₀ 2 | false,0 => T.l₀ 3
  | false,6 => T.r₀ 0 | false,7 => T.r₀ 1 | false,8 => T.r₀ 2 | false,9 => T.r₀ 3
  | false,10 => T.s₀ | false,11 => T.p₀ | false,12 => T.q₀ | false,13 => T.k₀
  | _,_ => 0

theorem lift_real {c : ℤ} (h : 1 ≤ lift c) : (lift c:ℝ) = (BIAS:ℝ)+(c:ℝ) := by
  have := lift_ok h
  have h' : ((lift c:ℤ):ℝ) = ((c+BIAS:ℤ):ℝ) := by rw [this]
  push_cast at h'
  rw [h',add_comm]

theorem slot_lift {n : ℕ} {c : ℤ} {x : ℝ} (e : n = lift c) (h : 1 ≤ n) (hc : (c:ℝ) = x) :
    (n:ℝ) = (BIAS:ℝ)+x := by
  subst e
  rw [lift_real h,hc]
theorem slot_nat {n m : ℕ} {x : ℝ} (e : n = m*T70+BIAS) (hc : (m:ℝ)*(T70:ℝ) = x) :
    (n:ℝ) = (BIAS:ℝ)+x := by
  rw [e,Nat.cast_add,Nat.cast_mul,hc,add_comm]
theorem T70_real : (T70:ℝ) = 1180591620717411303449 := by unfold T70;norm_num

theorem num_L {G Z S : ℤ} (hG : G = 20*Z+S) (x : Bool) (i : ℕ) :
    num ((Z:ℝ)/50) ((S:ℝ)/1000) (cond x 1 0) i = (Lz G Z S (bl x) i:ℝ)/50^i/125000000000 := by
  have h := Lz_eq hG (β:=((bl x:ℕ):ℤ)) i
  rw [←h]
  cases x <;> simp [bl]
theorem num_R {G Z S : ℤ} (hG : G = 20*Z+S) (x : Bool) (i : ℕ) :
    num ((S:ℝ)/1000) ((Z:ℝ)/50) (cond x 0 1) i = (Rz G Z S (br x) i:ℝ)/1000^i/50000000000000 := by
  have h := Rz_eq hG (β:=((br x:ℕ):ℤ)) i
  rw [←h]
  cases x <;> simp [br]

theorem ent_L (R : ℕ) (G Z S : ℤ) (a b : ℕ → ℕ) (x : Bool) :
    ent (siteR R G Z S a b) x 2 = (midN a b:ℝ)/33554432*num ((Z:ℝ)/50) ((S:ℝ)/1000) (cond x 1 0) 0 ∧
    ent (siteR R G Z S a b) x 3 = (midN a b:ℝ)/33554432*num ((Z:ℝ)/50) ((S:ℝ)/1000) (cond x 1 0) 1 ∧
    ent (siteR R G Z S a b) x 4 = (midN a b:ℝ)/33554432*num ((Z:ℝ)/50) ((S:ℝ)/1000) (cond x 1 0) 2 ∧
    ent (siteR R G Z S a b) x 0 = (midN a b:ℝ)/33554432*num ((Z:ℝ)/50) ((S:ℝ)/1000) (cond x 1 0) 3 ∧
    ent (siteR R G Z S a b) x 6 = (midN a b:ℝ)/33554432*num ((S:ℝ)/1000) ((Z:ℝ)/50) (cond x 0 1) 0 ∧
    ent (siteR R G Z S a b) x 7 = (midN a b:ℝ)/33554432*num ((S:ℝ)/1000) ((Z:ℝ)/50) (cond x 0 1) 1 ∧
    ent (siteR R G Z S a b) x 8 = (midN a b:ℝ)/33554432*num ((S:ℝ)/1000) ((Z:ℝ)/50) (cond x 0 1) 2 ∧
    ent (siteR R G Z S a b) x 9 = (midN a b:ℝ)/33554432*num ((S:ℝ)/1000) ((Z:ℝ)/50) (cond x 0 1) 3 := by
  cases x <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem slot_real {R : ℕ} {G Z S : ℤ} {a b : ℕ → ℕ} (hG : G = 20*Z+S) {x : Bool}
    (h : InRange (slotP R G Z S a b x)) (i : ℕ) (hi : i < 14) :
    (slotP R G Z S a b x i:ℝ) = (BIAS:ℝ)+scl i*ent (siteR R G Z S a b) x i := by
  have hh := (h i hi).1
  obtain ⟨e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉⟩ := ent_L R G Z S a b x
  interval_cases i
  · refine slot_lift (c:=(midN a b:ℤ)*(Lz G Z S (bl x) 3*65536)) rfl hh ?_
    rw [e₅,num_L hG];simp only [scl];push_cast;ring
  · refine slot_lift (c:=Pz G Z S*(T70:ℤ)) rfl hh ?_
    have : ent (siteR R G Z S a b) x 1 = (Pz G Z S:ℝ)/50000000 := by cases x <;> rfl
    rw [this]
    simp only [scl]
    rw [Int.cast_mul,Int.cast_natCast,T70_real]
    ring
  · refine slot_lift (c:=(midN a b:ℤ)*(Lz G Z S (bl x) 0*8192000000)) rfl hh ?_
    rw [e₂,num_L hG];simp only [scl];push_cast;ring
  · refine slot_lift (c:=(midN a b:ℤ)*(Lz G Z S (bl x) 1*163840000)) rfl hh ?_
    rw [e₃,num_L hG];simp only [scl];push_cast;ring
  · refine slot_lift (c:=(midN a b:ℤ)*(Lz G Z S (bl x) 2*3276800)) rfl hh ?_
    rw [e₄,num_L hG];simp only [scl];push_cast;ring
  · have : slotP R G Z S a b x 5 = BIAS := rfl
    rw [this]
    simp only [scl,zero_mul,add_zero]
  · refine slot_lift (c:=(midN a b:ℤ)*(Rz G Z S (br x) 0*1000000000)) rfl hh ?_
    rw [e₆,num_R hG];simp only [scl];push_cast;ring
  · refine slot_lift (c:=(midN a b:ℤ)*(Rz G Z S (br x) 1*1000000)) rfl hh ?_
    rw [e₇,num_R hG];simp only [scl];push_cast;ring
  · refine slot_lift (c:=(midN a b:ℤ)*(Rz G Z S (br x) 2*1000)) rfl hh ?_
    rw [e₈,num_R hG];simp only [scl];push_cast;ring
  · refine slot_lift (c:=(midN a b:ℤ)*(Rz G Z S (br x) 3*1)) rfl hh ?_
    rw [e₉,num_R hG];simp only [scl];push_cast;ring
  · refine slot_nat (m:=dsN R G Z S (eP R S x)) rfl ?_
    have : ent (siteR R G Z S a b) x 10 = (dsN R G Z S (eP R S x):ℝ)/16777216 := by cases x <;> rfl
    rw [this,T70_real];simp only [scl];ring
  · refine slot_nat (m:=ddN a b (thN a b (eP R S x)) (VL G Z S (bl x)) (dL R G Z S a b (bl x))) rfl ?_
    have : ent (siteR R G Z S a b) x 11 =
      (ddN a b (thN a b (eP R S x)) (VL G Z S (bl x)) (dL R G Z S a b (bl x)):ℝ)/16777216 := by cases x <;> rfl
    rw [this,T70_real];simp only [scl];ring
  · refine slot_nat (m:=ddN a b (thN a b (eP R S x)) (VR G Z S (br x)) (dR R G Z S a b (br x))) rfl ?_
    have : ent (siteR R G Z S a b) x 12 =
      (ddN a b (thN a b (eP R S x)) (VR G Z S (br x)) (dR R G Z S a b (br x)):ℝ)/16777216 := by cases x <;> rfl
    rw [this,T70_real];simp only [scl];ring
  · refine slot_nat (m:=ckN R G Z S a b (eP R S x) (thN a b (eP R S x)) (VL G Z S (bl x)) (dL R G Z S a b (bl x))
      (VR G Z S (br x)) (dR R G Z S a b (br x))) rfl ?_
    have : ent (siteR R G Z S a b) x 13 = (ckN R G Z S a b (eP R S x) (thN a b (eP R S x)) (VL G Z S (bl x))
      (dL R G Z S a b (bl x)) (VR G Z S (br x)) (dR R G Z S a b (br x)):ℝ)/16777216 := by cases x <;> rfl
    rw [this,T70_real];simp only [scl];ring
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col

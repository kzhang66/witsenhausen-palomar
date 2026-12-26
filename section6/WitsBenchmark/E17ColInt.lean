/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColSum

@[expose] public section

/-! E.17, force columns: the integers of one ordinate `z = Z/50`, `y₀ = S/1000`, `r = R/1000`,
`G = 20*Z+S`. Signed values are exact; error terms are naturals in units of `2^-24`. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- `c^n*hermite n (x/c)` with `q = c^2`. -/
def herm (x q : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x
  | n+2 => x*herm x q (n+1)-((n:ℤ)+1)*q*herm x q n

theorem herm_eq (x c : ℤ) (hc : (c:ℝ) ≠ 0) (n : ℕ) :
    (herm x (c^2) n:ℝ) = (c:ℝ)^n*hermite n (x/c) ∧
    (herm x (c^2) (n+1):ℝ) = (c:ℝ)^(n+1)*hermite (n+1) (x/c) := by
  induction n with
  | zero =>
    constructor
    · simp [herm,hermite]
    simp only [herm,hermite,zero_add,pow_one]
    field_simp
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [show herm x (c^2) (n+1+1) = x*herm x (c^2) (n+1)-((n:ℤ)+1)*c^2*herm x (c^2) n from rfl,
      show hermite (n+1+1) ((x:ℝ)/c) = (x/c)*hermite (n+1) (x/c)-((n:ℝ)+1)*hermite n (x/c) from rfl]
    push_cast
    rw [ih.1,ih.2]
    field_simp
    try ring

def hz (Z : ℤ) (n : ℕ) : ℤ := herm Z 2500 n
def hs (S : ℤ) (n : ℕ) : ℤ := herm S 1000000 n
theorem hz_eq (Z : ℤ) (n : ℕ) : hermite n ((Z:ℝ)/50) = (hz Z n:ℝ)/50^n := by
  have h := (herm_eq Z 50 (by norm_num) n).1
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast h.symm
theorem hs_eq (S : ℤ) (n : ℕ) : hermite n ((S:ℝ)/1000) = (hs S n:ℝ)/1000^n := by
  have h := (herm_eq S 1000 (by norm_num) n).1
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast h.symm

theorem abs_cast (x : ℤ) : ((x.natAbs:ℕ):ℝ) = |(x:ℝ)| := by
  rw [Nat.cast_natAbs,Int.cast_abs]
theorem hz_abs (Z : ℤ) (n : ℕ) : |hermite n ((Z:ℝ)/50)| = ((hz Z n).natAbs:ℝ)/50^n := by
  rw [hz_eq,abs_div,abs_cast,abs_of_pos (by positivity : (0:ℝ) < 50^n)]
theorem hs_abs (S : ℤ) (n : ℕ) : |hermite n ((S:ℝ)/1000)| = ((hs S n).natAbs:ℝ)/1000^n := by
  rw [hs_eq,abs_div,abs_cast,abs_of_pos (by positivity : (0:ℝ) < 1000^n)]

def rdN (R : ℕ) (S : ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => R*(n+1)*((hs S n).natAbs+rdN R S n)
theorem rdN_eq (R : ℕ) (S : ℤ) (n : ℕ) :
    rad ((R:ℝ)/1000) ((S:ℝ)/1000) n = (rdN R S n:ℝ)/1000^n := by
  induction n with
  | zero => simp [rad,rdN]
  | succ n ih =>
    rw [rad_succ,ih,hs_abs,rdN,pow_succ]
    push_cast
    ring

/-- Quotient in units `2^-24`, rounded up. -/
def up24 (n d : ℕ) : ℕ := n*16777216/d+1
theorem up24_ok (n : ℕ) {d : ℕ} (hd : 0 < d) : (n:ℝ)/d ≤ (up24 n d:ℝ)/16777216 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hd' (by norm_num),mul_comm (up24 n d:ℝ)]
  unfold up24
  have h := (Nat.lt_mul_div_succ (n*16777216) hd).le
  exact_mod_cast h
theorem up24_le {x : ℝ} {n d : ℕ} (hd : 0 < d) (h : x ≤ (n:ℝ)/d) :
    x ≤ (up24 n d:ℝ)/16777216 := h.trans (up24_ok n hd)

section
variable (R : ℕ) (G Z S : ℤ)
def Pz : ℤ := G*(Z*S-50000)
def dPz : ℕ := R*(Z*(S+G)-50000).natAbs+Z.natAbs*R^2
def Xz : ℤ := S^2-1000000
def dXz : ℕ := R*(2*S.natAbs+R)
def Yz : ℤ := Z^2-2500
/-- Numerators: `β` is 0 or 1. -/
def Lz (β : ℤ) (i : ℕ) : ℤ := hz Z (i+3)*Xz S+20*S*hz Z (i+4)-β*(Pz G Z S*hz Z (i+2))
def Rz (β : ℤ) (i : ℕ) : ℤ := 20*Yz Z*hs S (i+3)+Z*hs S (i+4)-β*(Pz G Z S*hs S (i+2))
def dLz (β i : ℕ) : ℕ := (hz Z (i+3)).natAbs*dXz R S+20*R*(hz Z (i+4)).natAbs+
  β*(dPz R G Z S*(hz Z (i+2)).natAbs)
def dRz (β i : ℕ) : ℕ := 20*(Yz Z).natAbs*rdN R S (i+3)+Z.natAbs*rdN R S (i+4)+
  β*(dPz R G Z S*((hs S (i+2)).natAbs+rdN R S (i+2))+(Pz G Z S).natAbs*rdN R S (i+2))
end

def wL (f : ℕ → ℕ) : ℕ := 60000000*f 0+200000*f 1+500*f 2+f 3
def wR (f : ℕ → ℕ) : ℕ := 480000000000*f 0+80000000*f 1+10000*f 2+f 3
theorem wL_eq (f : ℕ → ℕ) (c : ℝ) : wt (fun i => (f i:ℝ)/50^i/c) = (wL f:ℝ)/(960*125000*c) := by
  unfold wt wL
  push_cast
  rcases eq_or_ne c 0 with rfl|hc
  · simp
  field_simp
  try ring
theorem wR_eq (f : ℕ → ℕ) (c : ℝ) : wt (fun i => (f i:ℝ)/1000^i/c) = (wR f:ℝ)/(960*1000000000*c) := by
  unfold wt wR
  push_cast
  rcases eq_or_ne c 0 with rfl|hc
  · simp
  field_simp
  try ring

section
variable {R : ℕ} {G Z S : ℤ} (hG : G = 20*Z+S)
include hG

theorem Pz_eq : Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000) = (Pz G Z S:ℝ)/50000000 := by
  have h : (G:ℝ) = 20*Z+S := by exact_mod_cast hG
  unfold Adjacent.poly Pz
  push_cast
  rw [h]
  ring
theorem Pz_abs : |Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)| = ((Pz G Z S).natAbs:ℝ)/50000000 := by
  rw [Pz_eq hG,abs_div,abs_cast];norm_num

theorem dPz_ok {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) :
    |Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)| ≤ (dPz R G Z S:ℝ)/50000000 := by
  have h : (G:ℝ) = 20*Z+S := by exact_mod_cast hG
  have he : Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000) =
      (y-(S:ℝ)/1000)*(((Z*(S+G)-50000:ℤ):ℝ)/50000)+(Z:ℝ)/50*(y-(S:ℝ)/1000)^2 := by
    unfold Adjacent.poly
    push_cast
    rw [h]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_div,abs_div,←abs_cast,←abs_cast Z]
  have h₁ := mul_le_mul_of_nonneg_right hy
    (show 0 ≤ ((Z*(S+G)-50000:ℤ).natAbs:ℝ)/50000 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 2)
    (show 0 ≤ (Z.natAbs:ℝ)/50 by positivity)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 50000),abs_of_pos (by norm_num : (0:ℝ) < 50)]
  refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
  unfold dPz
  push_cast
  ring

theorem Lz_eq {β : ℤ} (i : ℕ) : num ((Z:ℝ)/50) ((S:ℝ)/1000) β i =
    (Lz G Z S β i:ℝ)/50^i/125000000000 := by
  unfold num Lz Xz
  rw [Pz_eq hG,hz_eq,hz_eq,hz_eq,pow_add,pow_add,pow_add]
  push_cast
  field_simp
  try ring

theorem Rz_eq {β : ℤ} (i : ℕ) : num ((S:ℝ)/1000) ((Z:ℝ)/50) β i =
    (Rz G Z S β i:ℝ)/1000^i/50000000000000 := by
  unfold num Rz Yz
  rw [poly_comm,Pz_eq hG,hs_eq,hs_eq,hs_eq,pow_add,pow_add,pow_add]
  push_cast
  field_simp
  try ring
end

theorem square_move {R : ℕ} {S : ℤ} {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000) :
    |y^2-((S:ℝ)/1000)^2| ≤ (dXz R S:ℝ)/1000000 := by
  have he : y^2-((S:ℝ)/1000)^2 = (y-(S:ℝ)/1000)*(2*((S:ℝ)/1000)+(y-(S:ℝ)/1000)) := by ring
  rw [he,abs_mul]
  have h₁ : |2*((S:ℝ)/1000)+(y-(S:ℝ)/1000)| ≤ 2*(S.natAbs:ℝ)/1000+(R:ℝ)/1000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_div,←abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by norm_num : (0:ℝ) < 1000)]
    linarith only [hy]
  refine (mul_le_mul hy h₁ (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  unfold dXz
  push_cast
  ring

theorem abs_three {a b c x y z : ℝ} (h₁ : |a| ≤ x) (h₂ : |b| ≤ y) (h₃ : |c| ≤ z) :
    |a+b-c| ≤ x+y+z := by
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

section
variable {R : ℕ} {G Z S : ℤ} (hG : G = 20*Z+S) {y : ℝ} (hy : |y-(S:ℝ)/1000| ≤ (R:ℝ)/1000)
include hG hy

theorem dLz_ok (β i : ℕ) :
    |num ((Z:ℝ)/50) y β i-num ((Z:ℝ)/50) ((S:ℝ)/1000) β i| ≤ (dLz R G Z S β i:ℝ)/50^i/125000000000 := by
  have he : num ((Z:ℝ)/50) y β i-num ((Z:ℝ)/50) ((S:ℝ)/1000) β i =
      hermite (i+3) ((Z:ℝ)/50)*(y^2-((S:ℝ)/1000)^2)+hermite (i+4) ((Z:ℝ)/50)*(y-(S:ℝ)/1000)-
      (β:ℝ)*((Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000))*
        hermite (i+2) ((Z:ℝ)/50)) := by
    unfold num
    ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left (square_move hy) (abs_nonneg (hermite (i+3) ((Z:ℝ)/50)))
  have h₂ := mul_le_mul_of_nonneg_left hy (abs_nonneg (hermite (i+4) ((Z:ℝ)/50)))
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (dPz_ok hG hy)
    (abs_nonneg (hermite (i+2) ((Z:ℝ)/50)))) (Nat.cast_nonneg (α:=ℝ) β)
  rw [←abs_mul] at h₁ h₂
  rw [←abs_mul,←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) β),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) β)] at h₃
  refine (abs_three h₁ h₂ h₃).trans (le_of_eq ?_)
  rw [hz_abs,hz_abs,hz_abs,pow_add,pow_add,pow_add]
  unfold dLz
  push_cast
  field_simp
  try ring

theorem dRz_ok (β i : ℕ) :
    |num y ((Z:ℝ)/50) β i-num ((S:ℝ)/1000) ((Z:ℝ)/50) β i| ≤
      (dRz R G Z S β i:ℝ)/1000^i/50000000000000 := by
  have hr : (0:ℝ) ≤ (R:ℝ)/1000 := by positivity
  have hb := fun n => hermite_ball hr n y hy
  have he : num y ((Z:ℝ)/50) β i-num ((S:ℝ)/1000) ((Z:ℝ)/50) β i =
      (hermite (i+3) y-hermite (i+3) ((S:ℝ)/1000))*(((Z:ℝ)/50)^2-1)+
      (hermite (i+4) y-hermite (i+4) ((S:ℝ)/1000))*((Z:ℝ)/50)-
      (β:ℝ)*((Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000))*hermite (i+2) y+
        Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)*(hermite (i+2) y-hermite (i+2) ((S:ℝ)/1000))) := by
    unfold num
    rw [poly_comm y,poly_comm ((S:ℝ)/1000)]
    ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_right (hb (i+3)) (abs_nonneg (((Z:ℝ)/50)^2-1))
  have h₂ := mul_le_mul_of_nonneg_right (hb (i+4)) (abs_nonneg ((Z:ℝ)/50))
  have h₄ : |hermite (i+2) y| ≤ |hermite (i+2) ((S:ℝ)/1000)|+rad ((R:ℝ)/1000) ((S:ℝ)/1000) (i+2) := by
    have := abs_sub_abs_le_abs_sub (hermite (i+2) y) (hermite (i+2) ((S:ℝ)/1000))
    linarith only [this,hb (i+2)]
  have h₅ : |(Adjacent.poly ((Z:ℝ)/50) y-Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000))*hermite (i+2) y+
        Adjacent.poly ((Z:ℝ)/50) ((S:ℝ)/1000)*(hermite (i+2) y-hermite (i+2) ((S:ℝ)/1000))| ≤
      (dPz R G Z S:ℝ)/50000000*(|hermite (i+2) ((S:ℝ)/1000)|+rad ((R:ℝ)/1000) ((S:ℝ)/1000) (i+2))+
      ((Pz G Z S).natAbs:ℝ)/50000000*rad ((R:ℝ)/1000) ((S:ℝ)/1000) (i+2) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul];exact mul_le_mul (dPz_ok hG hy) h₄ (abs_nonneg _) (by positivity)
    rw [abs_mul,Pz_abs hG]
    exact mul_le_mul_of_nonneg_left (hb (i+2)) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) β)
  rw [←abs_mul] at h₁ h₂
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) β),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) β)] at h₃
  refine (abs_three h₁ h₂ h₃).trans (le_of_eq ?_)
  have hY : |((Z:ℝ)/50)^2-1| = ((Yz Z).natAbs:ℝ)/2500 := by
    rw [abs_cast,show ((Z:ℝ)/50)^2-1 = (Yz Z:ℝ)/2500 by unfold Yz;push_cast;ring,abs_div]
    norm_num
  have hZ : |(Z:ℝ)/50| = (Z.natAbs:ℝ)/50 := by rw [abs_div,abs_cast];norm_num
  rw [hY,hZ,hs_abs,rdN_eq,rdN_eq,rdN_eq,pow_add,pow_add,pow_add]
  unfold dRz
  push_cast
  field_simp
  try ring
end
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col

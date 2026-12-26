/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightNum
public import WitsBenchmark.E17VarStairs_T
public import WitsBenchmark.E17SrcRun

@[expose] public section

/-! E.17, light route: integer bounds for the mean and the variance of the source on a cell, read from
the proved table of `E17SrcRun`. A cell has its right end at `i/400` and width `j/400`. With `m` the
mean, `l` the left end and `w` the width: `m = 25 (om l - om c)/∫om`, `V = 25 - m (m-l) - 25 w om(c)/∫om`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Outer Outer.Debit
open Wits.Gaussian.V14.Outer (integrate_density interval_mass_pos)
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {a b c l p w x y g : ℝ} {A B G i j n z : ℤ}

/-! ### The real formulas -/
theorem dens_om (x : ℝ) : dens classical x = dens classical 0*om x := by
  rw [Geo.dens_exp (p:=classical) rfl x,Geo.dens_exp (p:=classical) rfl 0]
  unfold om
  rw [show (-(1/50)*(0:ℝ)^2) = 0 by ring,Real.exp_zero,mul_one]
  congr 2
  ring
theorem dens_zero_pos : 0 < dens classical 0 := gaussianPDFReal_pos _ _ _ classical.Vpos

theorem mass_in (h : a < b) : Source.mass classical a b = dens classical 0*In a b := by
  have h₁ : (∫ x in a..b, dens classical x) = Source.mass classical a b := by
    have := integrate_density classical (fun _ => 1) h.le
    simp only [one_mul,setIntegral_const,smul_eq_mul,mul_one] at this
    exact this.symm
  rw [←h₁,In,←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => dens_om x
theorem mass_tail (h : a < b) : Geo.tail classical a-Geo.tail classical b = dens classical 0*In a b := by
  rw [←mass_in h,Source.mass,Geo.span classical h.le]

theorem mean_real (h : a < b) : meanX classical a b = 25*(om a-om b)/In a b := by
  rw [mean_formula (p:=classical) rfl h,mass_tail h,dens_om a,dens_om b,
    show 25*(dens classical 0*om a-dens classical 0*om b) = dens classical 0*(25*(om a-om b)) by ring,
    mul_div_mul_left _ _ dens_zero_pos.ne']
theorem var_real (h : a < b) : Source.variance classical a b =
    25-meanX classical a b*(meanX classical a b-a)-25*(b-a)*om b/In a b := by
  have hi := in_pos h
  have e : 25*(a*dens classical a-b*dens classical b)/(Geo.tail classical a-Geo.tail classical b) =
      a*meanX classical a b-25*(b-a)*om b/In a b := by
    rw [mean_real h,mass_tail h,dens_om a,dens_om b,
      show 25*(a*(dens classical 0*om a)-b*(dens classical 0*om b)) =
        dens classical 0*(25*(a*om a-b*om b)) by ring,mul_div_mul_left _ _ dens_zero_pos.ne']
    field_simp
    ring
  rw [variance_formula (p:=classical) rfl h,e]
  ring

/-! ### Rounding -/
def gdown (z : ℤ) : ℤ := z/5242880
def gupp (z : ℤ) : ℤ := cup z 5242880
theorem gdown_le (z : ℤ) : gz (gdown z) ≤ rd z := by
  have h := floor_le (n:=z) (d:=5242880) (by norm_num)
  unfold gz gdown rd
  push_cast at h
  linarith only [h]
theorem le_gupp (z : ℤ) : rd z ≤ gz (gupp z) := by
  have h := le_cup (n:=z) (d:=5242880) (by norm_num)
  unfold gz gupp rd
  push_cast at h
  linarith only [h]
theorem gz_rd (k : ℤ) : gz k = rd (k*5242880) := by
  unfold gz rd
  push_cast
  ring

def gm (G : ℤ) : ℤ := G-G/8388608-1
def gp (G : ℤ) : ℤ := G+G/8388608+1
def er (E : ℤ) : ℤ := E/134217728+1
def qHi (n G : ℤ) : ℤ := cup n (if 0 ≤ n then gm G else gp G)
def qLo (n G : ℤ) : ℤ := n/(if 0 ≤ n then gp G else gm G)

theorem qHi_ok (h₀ : 0 < gm G) (h₁ : (gm G:ℝ) ≤ g) (h₂ : g ≤ gp G) (hx : x ≤ n) : x/g ≤ (qHi n G:ℤ) := by
  have hm : (0:ℝ) < gm G := by exact_mod_cast h₀
  have hg := hm.trans_le h₁
  have hp := hg.trans_le h₂
  unfold qHi
  refine (div_le_div_of_nonneg_right hx hg.le).trans ?_
  split_ifs with hn
  · refine le_trans ?_ (le_cup h₀)
    exact div_le_div_of_nonneg_left (by exact_mod_cast hn) hm h₁
  refine le_trans ?_ (le_cup (by exact_mod_cast hp))
  have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hn).le
  rw [div_le_div_iff₀ hg hp]
  exact mul_le_mul_of_nonpos_left h₂ hn'
theorem qLo_ok (h₀ : 0 < gm G) (h₁ : (gm G:ℝ) ≤ g) (h₂ : g ≤ gp G) (hx : (n:ℝ) ≤ x) : (qLo n G:ℤ) ≤ x/g := by
  have hm : (0:ℝ) < gm G := by exact_mod_cast h₀
  have hg := hm.trans_le h₁
  have hp := hg.trans_le h₂
  unfold qLo
  refine le_trans ?_ (div_le_div_of_nonneg_right hx hg.le)
  split_ifs with hn
  · refine (floor_le (by exact_mod_cast hp)).trans ?_
    exact div_le_div_of_nonneg_left (by exact_mod_cast hn) hg h₂
  refine (floor_le h₀).trans ?_
  have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hn).le
  rw [div_le_div_iff₀ hm hg]
  exact mul_le_mul_of_nonpos_left h₁ hn'

theorem part_lt (hE : 0 ≤ A) : (A:ℝ)/134217728 ≤ (er A:ℤ) := by
  have h : A < (A/134217728+1)*134217728 := by omega
  have h' : (A:ℝ) < ((A/134217728+1:ℤ):ℝ)*134217728 := by exact_mod_cast h
  unfold er
  linarith only [h']
/-- A table weight and its true value. -/
theorem weight_near {r : ℝ} (h₀ : 0 ≤ r) (h₁ : (1-1/2^28)*r ≤ A) (h₂ : (A:ℝ) ≤ (1+1/2^28)*r) :
    0 ≤ A ∧ |(A:ℝ)-r| ≤ (A:ℝ)/134217728 := by
  have hA : (0:ℝ) ≤ A := le_trans (mul_nonneg (by norm_num) h₀) h₁
  refine ⟨by exact_mod_cast hA,abs_le.mpr ⟨?_,?_⟩⟩ <;>
  · norm_num at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₀]
theorem mass_near (h₀ : 0 ≤ g) (h₁ : (1-1/2^24)*g ≤ G) (h₂ : (G:ℝ) ≤ (1+1/2^24)*g) :
    (gm G:ℝ) ≤ g ∧ g ≤ gp G := by
  have hG : (0:ℝ) ≤ G := le_trans (mul_nonneg (by norm_num) h₀) h₁
  have h : G < (G/8388608+1)*8388608 := by omega
  have h' : (G:ℝ) < (((G/8388608:ℤ):ℝ)+1)*8388608 := by exact_mod_cast h
  unfold gm gp
  push_cast
  norm_num at h₁ h₂
  constructor <;> linarith only [h₁,h₂,h',h₀,hG]

/-! ### Mean -/
def mHi (A B G : ℤ) : ℤ := qHi (52428800000*(A-B+er (A+B))) G
def mLo (A B G : ℤ) : ℤ := qLo (52428800000*(A-B-er (A+B))) G
def pLo (x y l : ℤ) : ℤ := if 0 ≤ x then dn x (max 0 (x-l)) else dn x (y-l)
def pHi (x y l : ℤ) : ℤ := if 0 ≤ y then up y (y-l) else up y (max 0 (x-l))
def cellHi (i j A B G : ℤ) : ℤ :=
  52428800000-pLo (mLo A B G) (mHi A B G) ((i-j)*5242880)-qLo (131072000*j*(B-er B)) G
def cellLo (i j A B G : ℤ) : ℤ :=
  52428800000-pHi (mLo A B G) (mHi A B G) ((i-j)*5242880)-qHi (131072000*j*(B+er B)) G

theorem prod_lo {X Y L : ℤ} {m t : ℝ} (h₁ : rd X ≤ m) (h₂ : m ≤ rd Y) (ht : 0 ≤ t) (e : t = m-rd L) :
    rd (pLo X Y L) ≤ m*t := by
  unfold pLo
  split_ifs with h
  · refine (rd_dn _ _).trans (mul_le_mul h₁ ?_ ?_ ((rd_nonneg h).trans h₁))
    · rw [rd_max,rd_sub]
      exact max_le (by simpa [rd] using ht) (by rw [e];linarith only [h₁])
    exact rd_nonneg (le_max_left _ _)
  have h₃ : rd X ≤ 0 := by simpa [rd] using rd_mono (not_le.mp h).le
  refine (rd_dn _ _).trans ((mul_le_mul_of_nonpos_left ?_ h₃).trans (mul_le_mul_of_nonneg_right h₁ ht))
  rw [rd_sub,e]
  linarith only [h₂]
theorem prod_hi {X Y L : ℤ} {m t : ℝ} (h₁ : rd X ≤ m) (h₂ : m ≤ rd Y) (ht : 0 ≤ t) (e : t = m-rd L) :
    m*t ≤ rd (pHi X Y L) := by
  unfold pHi
  split_ifs with h
  · refine le_trans (mul_le_mul h₂ ?_ ht (rd_nonneg h)) (rd_up _ _)
    rw [rd_sub,e]
    linarith only [h₂]
  have h₃ : rd Y ≤ 0 := by simpa [rd] using rd_mono (not_le.mp h).le
  refine (mul_le_mul_of_nonneg_right h₂ ht).trans ((mul_le_mul_of_nonpos_left ?_ h₃).trans (rd_up _ _))
  rw [rd_max,rd_sub]
  exact max_le (by simpa [rd] using ht) (by rw [e];linarith only [h₁])

/-- The three table numbers of a cell. -/
def wA (i j : ℤ) : ℤ := Wz wt (i-j)
def wB (i : ℤ) : ℤ := Wz wt i
def wG (i j : ℤ) : ℤ := Jz jt i-Jz jt (i-j)
def inside (i j G : ℤ) : Bool := decide (0 < j ∧ -18561 ≤ i-j ∧ i ≤ 18561 ∧ 0 < gm G)

/-- Everything about one cell of the grid. -/
theorem cell_ok (h : inside i j (wG i j) = true) :
    gz (i-j) < gz i ∧
    (rd (mLo (wA i j) (wB i) (wG i j)) ≤ meanX classical (gz (i-j)) (gz i) ∧
      meanX classical (gz (i-j)) (gz i) ≤ rd (mHi (wA i j) (wB i) (wG i j))) ∧
    rd (cellLo i j (wA i j) (wB i) (wG i j)) ≤ Source.variance classical (gz (i-j)) (gz i) ∧
    Source.variance classical (gz (i-j)) (gz i) ≤ rd (cellHi i j (wA i j) (wB i) (wG i j)) := by
  simp only [inside,decide_eq_true_eq] at h
  obtain ⟨hj,h₁,h₂,h₃⟩ := h
  have hl : gz (i-j) < gz i := by
    have : ((i-j:ℤ):ℝ) < i := by exact_mod_cast (by omega : i-j < i)
    unfold gz
    linarith only [this]
  obtain ⟨a₁,a₂⟩ := wz_ok table_ok (k:=i-j) (abs_le.mpr ⟨h₁,by omega⟩)
  obtain ⟨b₁,b₂⟩ := wz_ok table_ok (k:=i) (abs_le.mpr ⟨by omega,h₂⟩)
  obtain ⟨g₁,g₂⟩ := jz_ok table_ok (l:=i-j) (k:=i) (by omega) h₁ h₂
  change _ ≤ (wA i j:ℝ) at a₁
  change (wA i j:ℝ) ≤ _ at a₂
  change _ ≤ (wB i:ℝ) at b₁
  change (wB i:ℝ) ≤ _ at b₂
  change _ ≤ (wG i j:ℝ) at g₁
  change (wG i j:ℝ) ≤ _ at g₂
  have hi := in_pos hl
  have oa := om_pos (gz (i-j))
  have ob := om_pos (gz i)
  have S : (0:ℝ) < 2^110 := by positivity
  have e₁ : meanX classical (gz (i-j)) (gz i)*2097152000 =
      52428800000*(2^110*om (gz (i-j))-2^110*om (gz i))/(2^110*In (gz (i-j)) (gz i)) := by
    rw [mean_real hl,show 52428800000*(2^110*om (gz (i-j))-2^110*om (gz i)) =
      2^110*(25*(om (gz (i-j))-om (gz i))*2097152000) by ring,mul_div_mul_left _ _ S.ne']
    ring
  have e₂ : 25*(gz i-gz (i-j))*om (gz i)/In (gz (i-j)) (gz i)*2097152000 =
      131072000*j*(2^110*om (gz i))/(2^110*In (gz (i-j)) (gz i)) := by
    have : gz i-gz (i-j) = (j:ℝ)/400 := by unfold gz;push_cast;ring
    rw [this,show 131072000*(j:ℝ)*(2^110*om (gz i)) = 2^110*(131072000*(j:ℝ)*om (gz i)) by ring,
      mul_div_mul_left _ _ S.ne']
    ring
  have vr := var_real hl
  have mi := mean_inside (p:=classical) rfl hl
  have hj' : (0:ℝ) ≤ j := by exact_mod_cast hj.le
  obtain ⟨A₀,A₁⟩ := weight_near (mul_pos S oa).le a₁ a₂
  obtain ⟨B₀,B₁⟩ := weight_near (mul_pos S ob).le b₁ b₂
  obtain ⟨G₁,G₂⟩ := mass_near (mul_pos S hi).le g₁ g₂
  generalize wA i j = A at *
  generalize wB i = B at *
  generalize wG i j = G at *
  generalize 2^110*om (gz (i-j)) = a at *
  generalize 2^110*om (gz i) = b at *
  generalize 2^110*In (gz (i-j)) (gz i) = g at *
  generalize 25*(gz i-gz (i-j))*om (gz i)/In (gz (i-j)) (gz i) = t at *
  generalize meanX classical (gz (i-j)) (gz i) = m at *
  have E₁ := part_lt (add_nonneg A₀ B₀)
  have E₂ := part_lt B₀
  push_cast at E₁
  rw [abs_le] at A₁ B₁
  have U : (0:ℝ) < 2097152000 := by norm_num
  have M₁ : rd (mLo A B G) ≤ m := by
    unfold rd mLo
    rw [div_le_iff₀ U,e₁]
    refine qLo_ok h₃ G₁ G₂ ?_
    push_cast
    linarith only [E₁,A₁.1,A₁.2,B₁.1,B₁.2]
  have M₂ : m ≤ rd (mHi A B G) := by
    unfold rd mHi
    rw [le_div_iff₀ U,e₁]
    refine qHi_ok h₃ G₁ G₂ ?_
    push_cast
    linarith only [E₁,A₁.1,A₁.2,B₁.1,B₁.2]
  have T₁ : rd (qLo (131072000*j*(B-er B)) G) ≤ t := by
    unfold rd
    rw [div_le_iff₀ U,e₂]
    refine qLo_ok h₃ G₁ G₂ ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith only [E₂,B₁.1,B₁.2]) (by positivity)
  have T₂ : t ≤ rd (qHi (131072000*j*(B+er B)) G) := by
    unfold rd
    rw [le_div_iff₀ U,e₂]
    refine qHi_ok h₃ G₁ G₂ ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith only [E₂,B₁.1,B₁.2]) (by positivity)
  have hs : 0 ≤ m-gz (i-j) := by linarith only [mi.1]
  have P₁ := prod_lo M₁ M₂ hs (by rw [gz_rd])
  have P₂ := prod_hi M₁ M₂ hs (by rw [gz_rd])
  have k₂₅ : rd 52428800000 = 25 := by norm_num [rd]
  refine ⟨hl,⟨M₁,M₂⟩,?_,?_⟩
  · unfold cellLo
    rw [rd_sub,rd_sub,k₂₅,vr]
    linarith only [P₂,T₂]
  unfold cellHi
  rw [rd_sub,rd_sub,k₂₅,vr]
  linarith only [P₁,T₁]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
end

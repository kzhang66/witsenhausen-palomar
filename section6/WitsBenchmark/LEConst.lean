/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanAssembly
public import WitsBenchmark.V14TabPiCheck
public import WitsBenchmark.PG_M

public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-! Lane E, part 4: the data common to all panels (`Common`), with certified constants. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace PanPlan.Static
open Pan (Nd Gd)
/-- `P T_k(ζ/D)` with `P = D^k`; the entries of the list are these values within `2-2^-50` units -/
def chk (ζ D : ℤ) : List ℤ → ℤ → ℤ → ℤ → Prop
  | [],_,_,_ => True
  | a::l,h,h',P => |a*P-2^104*h| *2^50 ≤ (2^51-1)*P ∧ chk ζ D l h' (2*ζ*h'-D*D*h) (P*D)
def chkDec (ζ D : ℤ) : (l : List ℤ) → (h h' P : ℤ) → Decidable (chk ζ D l h h' P)
  | [],_,_,_ => .isTrue trivial
  | a::l,h,h',P => @instDecidableAnd _ _ (Int.decLe _ _) (chkDec ζ D l h' (2*ζ*h'-D*D*h) (P*D))
instance (ζ D : ℤ) (l : List ℤ) (h h' P : ℤ) : Decidable (chk ζ D l h h' P) := chkDec ζ D l h h' P
/-- test of a node with the coordinate `ζ/D` and the weight `ω/Ω` -/
def nodeT (ζ D ω Ω : ℤ) (n : Nd) : Prop := n.t.length = 11 ∧ chk ζ D n.t 1 ζ 1 ∧ |(n.a:ℤ)*(80*D)-2^104*(13*D-8*ζ)| *2^50 ≤ (2^50-1)*(80*D) ∧
  |(n.b:ℤ)*(80*D)-2^104*(13*D+8*ζ)| *2^50 ≤ (2^50-1)*(80*D) ∧ |(n.q:ℤ)*Ω-2^104*ω| ≤ Ω
instance (ζ D ω Ω : ℤ) (n : Nd) : Decidable (nodeT ζ D ω Ω n) := by unfold nodeT; infer_instance
/-- the entries `Q ζ_j/2^200` are the values `(r/100) T_j(X/D)` -/
def chkZ (r X D : ℤ) : List ℤ → ℤ → ℤ → ℤ → Prop
  | [],_,_,_ => True
  | a::l,h,h',P => |r*h*2^200-100*P*a| ≤ 200*P ∧ chkZ r X D l h' (2*X*h'-D*D*h) (P*D)
def chkZDec (r X D : ℤ) : (l : List ℤ) → (h h' P : ℤ) → Decidable (chkZ r X D l h h' P)
  | [],_,_,_ => .isTrue trivial
  | a::l,h,h',P => @instDecidableAnd _ _ (Int.decLe _ _) (chkZDec r X D l h' (2*X*h'-D*D*h) (P*D))
instance (r X D : ℤ) (l : List ℤ) (h h' P : ℤ) : Decidable (chkZ r X D l h h' P) := chkZDec r X D l h h' P
def X24 : ℤ := 2019608851170409103136702544616298213289186676253744686449535343596279921500985662881443298
def za : List ℤ := [1831909370455248914117836785268925366875311412912383832243569, 1816237131840388561327403771035600130802943679385328169759075, 1769488572343673206603173994469943973757524474123111699252652, 1692463572779240993259581688289287002086589869542791785440204, 1586480052245003741867911486170409620195670020168478744495402, 1453351418161485473546528987880197093688580725358713848512937, 1295355538368085722200745004681298970108361726344643614229303, 1115195766172803130571783075082792363940407788603551190275422, 915954685227624457058918392634462683437655706456191916121784, 701041365667585430755620695952807766862535890781776979483653, 474133033975587484402428989788645003649162747778468085023349, 239112154617755519713052700409089908398009144184077936927268, 0, -239112154617755519713052700409089908398009144184077936927268, -474133033975587484402428989788645003649162747778468085023349, -701041365667585430755620695952807766862535890781776979483653, -915954685227624457058918392634462683437655706456191916121784, -1115195766172803130571783075082792363940407788603551190275422, -1295355538368085722200745004681298970108361726344643614229303, -1453351418161485473546528987880197093688580725358713848512937, -1586480052245003741867911486170409620195670020168478744495402, -1692463572779240993259581688289287002086589869542791785440204, -1769488572343673206603173994469943973757524474123111699252652, -1816237131840388561327403771035600130802943679385328169759075, -1831909370455248914117836785268925366875311412912383832243569]
def zw : List ℤ := [1847978750897838816873256406192336992900533442850211760596582, 1832169036505655127654837137448193114406478273064146837914857, 1785010401925635252275131661088101377036099250211910924684693, 1707309744470286966884665738186561449473314342082640836189680, 1600396543931363423814121236049097423881596950169956628219046, 1466100114812024819805709066721251454159533187861860461219190, 1306718306248507526781453294196047206688259636224859786283946, 1124978185174318947506623277495799314501288558679020937558540, 923989375448919408436628203096168496450266721425105880298291, 707190851331336180148213859952393799905189714385125900356317, 478292095677127725493678366892054170347839613987051138400747, 241209629658262147078956671465309995313781154220780374970489, 0, -241209629658262147078956671465309995313781154220780374970489, -478292095677127725493678366892054170347839613987051138400747, -707190851331336180148213859952393799905189714385125900356317, -923989375448919408436628203096168496450266721425105880298291, -1124978185174318947506623277495799314501288558679020937558540, -1306718306248507526781453294196047206688259636224859786283946, -1466100114812024819805709066721251454159533187861860461219190, -1600396543931363423814121236049097423881596950169956628219046, -1707309744470286966884665738186561449473314342082640836189680, -1785010401925635252275131661088101377036099250211910924684693, -1832169036505655127654837137448193114406478273064146837914857, -1847978750897838816873256406192336992900533442850211760596582]
def E1 : ℤ := 1461461541814044734226239312366161015274210391749
def E2 : ℤ := 1461421447397185640951777811024512132105329089995
def L2 : ℤ := 1411965743695424507508857192728570223734551239724995589061361292466257174357546532574725854
/-- `∑ i<n, 2^340/((i+1) 2^(i+1))`, rounded down -/
def logs : ℕ → ℕ
  | 0 => 0
  | n+1 => logs n+2^(340-(n+1))/(n+1)
theorem logs_val : (|(logs 320:ℤ)-L2*2^40| ≤ 2^42) := by decide +kernel

noncomputable section
open Real Finset
open Wits.Gaussian.V14.Interpolation (node pin)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff rootW weightW meshScale nodes_checked)
open Wits.Gaussian.V14 (Outer.cheb Outer.recur)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (same_cheb)

/-! ### Chebyshev values -/
theorem cheb_lip {x y ε : ℝ} (hx : |x| ≤ 1.2) (hy : |y| ≤ 1.2) (h : |x-y| ≤ ε) (n : ℕ) :
    |Outer.cheb n x| ≤ 3^n ∧ |Outer.cheb n x-Outer.cheb n y| ≤ 8^n*ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h
  induction n using Nat.twoStepInduction with
  | zero => simp [Outer.cheb,hε]
  | one => simp only [Outer.cheb,pow_one]; constructor <;> linarith
  | more n h₀ h₁ =>
    obtain ⟨a₀,b₀⟩ := h₀
    obtain ⟨a₁,b₁⟩ := h₁
    have p₀ : (0:ℝ) < 3^n := by positivity
    have q₀ : (3:ℝ)^n ≤ 8^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have e : Outer.cheb (n+2) x-Outer.cheb (n+2) y = 2*y*(Outer.cheb (n+1) x-Outer.cheb (n+1) y)+2*(x-y)*Outer.cheb (n+1) x-(Outer.cheb n x-Outer.cheb n y) := by
      rw [Outer.recur,Outer.recur]; ring
    have m₁ : |2*x*Outer.cheb (n+1) x| ≤ 2.4*3^(n+1) := by
      rw [abs_mul,abs_mul,abs_two]; exact mul_le_mul (by linarith) a₁ (abs_nonneg _) (by norm_num)
    have m₂ : |2*y*(Outer.cheb (n+1) x-Outer.cheb (n+1) y)| ≤ 2.4*(8^(n+1)*ε) := by
      rw [abs_mul,abs_mul,abs_two]; exact mul_le_mul (by linarith) b₁ (abs_nonneg _) (by norm_num)
    have m₃ : |2*(x-y)*Outer.cheb (n+1) x| ≤ 2*ε*3^(n+1) := by
      rw [abs_mul,abs_mul,abs_two]; exact mul_le_mul (by linarith) a₁ (abs_nonneg _) (by linarith)
    constructor
    · rw [Outer.recur]
      refine (abs_sub _ _).trans ((add_le_add m₁ a₀).trans ?_)
      simp only [pow_succ]; linarith
    · rw [e]
      refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add m₂ m₃)) b₀).trans ?_)
      have := mul_le_mul_of_nonneg_right q₀ hε
      simp only [pow_succ]; linarith [mul_nonneg p₀.le hε]

theorem chk_ok {ζ D : ℤ} (hD : 0 < D) (l : List ℤ) (k : ℕ) {h h' P : ℤ} (hP : (P:ℝ) = D^k) (h₀ : (h:ℝ) = D^k*Outer.cheb k (ζ/D))
    (h₁ : (h':ℝ) = D^(k+1)*Outer.cheb (k+1) (ζ/D)) (hc : chk ζ D l h h' P) :
    ∀ i < l.length, |(l.getD i 0:ℝ)/2^104-Outer.cheb (k+i) (ζ/D)| ≤ (2-1/2^50)/2^104 := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  induction l generalizing k h h' P with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    obtain ⟨c₁,c₂⟩ := hc
    intro i hi
    cases i with
    | zero =>
      have c : |((a:ℝ)*P-2^104*h:ℝ)| *2^50 ≤ (2^51-1)*(P:ℝ) := by exact_mod_cast c₁
      have hk : (0:ℝ) < D^k := by positivity
      rw [hP,h₀,show (a:ℝ)*D^k-2^104*(D^k*Outer.cheb k (ζ/D)) = (a-2^104*Outer.cheb k (ζ/D))*D^k by ring,abs_mul,abs_of_pos hk] at c
      have c' : |(a:ℝ)-2^104*Outer.cheb k (ζ/D)| *2^50 ≤ 2^51-1 := le_of_mul_le_mul_right (by linarith) hk
      rw [List.getD_cons_zero,add_zero,show (a:ℝ)/2^104-Outer.cheb k (ζ/D) = (a-2^104*Outer.cheb k (ζ/D))/2^104 by field_simp,abs_div,
        abs_of_pos (by positivity : (0:ℝ) < 2^104)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [le_sub_iff_add_le,←le_sub_iff_add_le,le_sub_iff_add_le]
      have : |(a:ℝ)-2^104*Outer.cheb k (ζ/D)| ≤ (2^51-1)/2^50 := (le_div_iff₀ (by positivity)).mpr c'
      norm_num at this ⊢
      linarith
    | succ i =>
      rw [List.getD_cons_succ,show k+(i+1) = k+1+i by ring]
      refine ih (k+1) (by push_cast; rw [hP]; ring) h₁ ?_ c₂ i (by simpa using hi)
      rw [Outer.recur]; push_cast; rw [h₀,h₁]; field_simp; (try ring)

theorem node_ok {z w : ℝ} {ζ D ω Ω : ℤ} {n : Nd} (hD : 0 < D) (hΩ : 0 < Ω) (hz : |z| ≤ 1.15) (hζ : |z-ζ/D| ≤ 1/2^190) (hw : w = ω/Ω) (h : nodeT ζ D ω Ω n) :
    NodeOk n z w := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hΩ' : (0:ℝ) < Ω := by exact_mod_cast hΩ
  have hp : (0:ℝ) < 2^104 := by positivity
  have hy : |(ζ:ℝ)/D| ≤ 1.2 := by
    have := abs_sub_abs_le_abs_sub ((ζ:ℝ)/D) z
    rw [abs_sub_comm] at this
    have : (1:ℝ)/2^190 ≤ 0.05 := by norm_num
    linarith
  have hu := abs_le.mp hζ
  refine ⟨h₁,fun k hk => ?_,?_,?_,?_⟩
  · have c := chk_ok hD n.t 0 (by simp) (by simp [Outer.cheb]) (by first | (simp [Outer.cheb]; done) | (simp [Outer.cheb]; field_simp)) h₂ k (by omega)
    rw [zero_add] at c
    have l := (cheb_lip (ε := 1/2^190) hy (hz.trans (by norm_num)) (by rw [abs_sub_comm]; exact hζ) k).2
    have l' : (8:ℝ)^k*(1/2^190) ≤ 1/2^50/2^104 := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (show k ≤ 10 by omega)) (by positivity)).trans ?_
      norm_num
    refine (abs_sub_le _ (Outer.cheb k (ζ/D)) _).trans ((add_le_add c (l.trans l')).trans_eq ?_)
    ring
  · have c : |((n.a:ℝ)*(80*D)-2^104*(13*D-8*ζ):ℝ)| *2^50 ≤ (2^50-1)*(80*(D:ℝ)) := by exact_mod_cast h₃
    have e : (n.a:ℝ)*(80*D)-2^104*(13*D-8*ζ) = (n.a/2^104-((1-ζ/D)/10+1/16))*(2^104*(80*D)) := by field_simp; (try ring)
    rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^104*(80*D))] at c
    have c' : |(n.a:ℝ)/2^104-((1-ζ/D)/10+1/16)| ≤ (2^50-1)/2^50/2^104 := by
      rw [le_div_iff₀ hp,le_div_iff₀ (by positivity)]
      exact le_of_mul_le_mul_right (by linarith) (by positivity : (0:ℝ) < 80*D)
    rw [abs_le] at c' ⊢
    norm_num at c' hu ⊢
    constructor <;> linarith [c'.1,c'.2,hu.1,hu.2]
  · have c : |((n.b:ℝ)*(80*D)-2^104*(13*D+8*ζ):ℝ)| *2^50 ≤ (2^50-1)*(80*(D:ℝ)) := by exact_mod_cast h₄
    have e : (n.b:ℝ)*(80*D)-2^104*(13*D+8*ζ) = (n.b/2^104-((1+ζ/D)/10+1/16))*(2^104*(80*D)) := by field_simp; (try ring)
    rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^104*(80*D))] at c
    have c' : |(n.b:ℝ)/2^104-((1+ζ/D)/10+1/16)| ≤ (2^50-1)/2^50/2^104 := by
      rw [le_div_iff₀ hp,le_div_iff₀ (by positivity)]
      exact le_of_mul_le_mul_right (by linarith) (by positivity : (0:ℝ) < 80*D)
    rw [abs_le] at c' ⊢
    norm_num at c' hu ⊢
    constructor <;> linarith [c'.1,c'.2,hu.1,hu.2]
  · have c : |((n.q:ℝ)*Ω-2^104*ω:ℝ)| ≤ (Ω:ℝ) := by exact_mod_cast h₅
    rw [hw,show (n.q:ℝ)/2^104-ω/Ω = (n.q*Ω-2^104*ω)/(2^104*Ω) by field_simp,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104*Ω),
      div_le_div_iff₀ (by positivity) hp]
    nlinarith

/-! ### `cos (k π/24)` -/
theorem cos24 : |cos (π/24)-X24/2^300| ≤ 1/2^290 := by
  have h₆ : |cos (π/6)-1764124903928501520343367326890579666985448525254359479261095336888665998220644649600469751/2^300| ≤ 4/2^300 := by
    rw [cos_pi_div_six,abs_le]
    have l : (1764124903928501520343367326890579666985448525254359479261095336888665998220644649600469751-4)/2^300*2 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have u : √3 ≤ (1764124903928501520343367326890579666985448525254359479261095336888665998220644649600469751+4)/2^300*2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    constructor <;> linarith
  have p₁ : 0 ≤ cos (π/12) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have p₂ : 0 ≤ cos (π/24) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have s₁ : cos (π/12)^2 = 1/2+cos (π/6)/2 := by rw [cos_sq]; ring_nf
  have s₂ : cos (π/24)^2 = 1/2+cos (π/12)/2 := by rw [cos_sq]; ring_nf
  have b₆ := abs_le.mp h₆
  have l₁ : (1967625658621447424890955985821331010658252273403292473029034215564667184628581611590602863-4)/2^300 ≤ cos (π/12) := le_of_sq_le_sq (by rw [s₁]; refine le_trans ?_ (show 1/2+(1764124903928501520343367326890579666985448525254359479261095336888665998220644649600469751-4)/2^300/2 ≤ _ by linarith [b₆.1]); norm_num) p₁
  have u₁ : cos (π/12) ≤ (1967625658621447424890955985821331010658252273403292473029034215564667184628581611590602863+4)/2^300 := le_of_sq_le_sq (by rw [s₁]; refine le_trans (show _ ≤ 1/2+(1764124903928501520343367326890579666985448525254359479261095336888665998220644649600469751+4)/2^300/2 by linarith [b₆.2]) ?_; norm_num) (by norm_num)
  have l₂ : (2019608851170409103136702544616298213289186676253744686449535343596279921500985662881443298-4)/2^300 ≤ cos (π/24) := le_of_sq_le_sq (by rw [s₂]; refine le_trans ?_ (show 1/2+(1967625658621447424890955985821331010658252273403292473029034215564667184628581611590602863-4)/2^300/2 ≤ _ by linarith [l₁]); norm_num) p₂
  have u₂ : cos (π/24) ≤ (2019608851170409103136702544616298213289186676253744686449535343596279921500985662881443298+4)/2^300 := le_of_sq_le_sq (by rw [s₂]; refine le_trans (show _ ≤ 1/2+(1967625658621447424890955985821331010658252273403292473029034215564667184628581611590602863+4)/2^300/2 by linarith [u₁]) ?_; norm_num) (by norm_num)
  have e : ((X24:ℤ):ℝ) = 2019608851170409103136702544616298213289186676253744686449535343596279921500985662881443298 := by norm_num [X24]
  rw [e,abs_le]
  norm_num at l₂ u₂ ⊢
  constructor <;> linarith

theorem chkZ_ok {r X D : ℤ} (hD : 0 < D) (l : List ℤ) (k : ℕ) {h h' P : ℤ} (hP : (P:ℝ) = D^k) (h₀ : (h:ℝ) = D^k*Outer.cheb k (X/D))
    (h₁ : (h':ℝ) = D^(k+1)*Outer.cheb (k+1) (X/D)) (hc : chkZ r X D l h h' P) :
    ∀ i < l.length, |r/100*Outer.cheb (k+i) (X/D)-(l.getD i 0:ℝ)/2^200| ≤ 2/2^200 := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  induction l generalizing k h h' P with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    obtain ⟨c₁,c₂⟩ := hc
    intro i hi
    cases i with
    | zero =>
      have c : |((r:ℝ)*h*2^200-100*P*a:ℝ)| ≤ 200*(P:ℝ) := by exact_mod_cast c₁
      have hk : (0:ℝ) < D^k := by positivity
      rw [hP,h₀,show (r:ℝ)*(D^k*Outer.cheb k (X/D))*2^200-100*D^k*a = (r/100*Outer.cheb k (X/D)-a/2^200)*(100*2^200*D^k) by field_simp; (try ring),abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < 100*2^200*D^k)] at c
      rw [List.getD_cons_zero,add_zero,le_div_iff₀ (by positivity)]
      exact le_of_mul_le_mul_right (by linarith) (by positivity : (0:ℝ) < 100*D^k)
    | succ i =>
      rw [List.getD_cons_succ,show k+(i+1) = k+1+i by ring]
      refine ih (k+1) (by push_cast; rw [hP]; ring) h₁ ?_ c₂ i (by simpa using hi)
      rw [Outer.recur]; push_cast; rw [h₀,h₁]; field_simp; (try ring)

theorem strip_z {r : ℤ} {l : List ℤ} (hr : 0 ≤ r) (hr' : r ≤ 115) (hl : l.length = 25) (h : chkZ r X24 (2^300) l 1 X24 1) (k : ℕ) (hk : k < 25) :
    |r/100*cos (node 24 k)-(l.getD k 0:ℝ)/((2^200:ℤ):ℝ)| ≤ 1/2^190 := by
  have c := chkZ_ok (D := 2^300) (by norm_num) l 0 (by simp) (by simp [Outer.cheb]) (by first | (simp [Outer.cheb]; done) | (simp [Outer.cheb]; field_simp)) h k (by omega)
  rw [zero_add] at c
  have hc := cos24
  have e : cos (node 24 k) = Outer.cheb k (cos (π/24)) := by
    rw [same_cheb,Wits.Gaussian.V14.Interpolation.cheb_at]
    unfold node; congr 1; push_cast; ring
  have hX : |(X24:ℝ)/2^300| ≤ 1.2 := by norm_num [X24,abs_of_pos]
  have d := (cheb_lip (ε := 1/2^290) ((abs_cos_le_one (π/24)).trans (by norm_num)) hX hc k).2
  have d' : (8:ℝ)^k*(1/2^290) ≤ 1/2^215 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (show k ≤ 24 by omega)) (by positivity)).trans ?_
    norm_num
  rw [e]
  have r₁ : |(r:ℝ)/100| ≤ 1.15 := by
    have a : (0:ℝ) ≤ r := by exact_mod_cast hr
    have b : (r:ℝ) ≤ 115 := by exact_mod_cast hr'
    rw [abs_of_nonneg (by positivity)]; linarith
  have f : |(r:ℝ)/100*Outer.cheb k (cos (π/24))-r/100*Outer.cheb k (X24/2^300)| ≤ 1.15*(1/2^215) := by
    rw [←mul_sub,abs_mul]; exact mul_le_mul r₁ (d.trans d') (abs_nonneg _) (by norm_num)
  have p : ((2^300:ℤ):ℝ) = 2^300 := by norm_num
  have p' : ((2^200:ℤ):ℝ) = 2^200 := by norm_num
  rw [p] at c
  rw [p']
  refine (abs_sub_le _ _ _).trans ((add_le_add f c).trans ?_)
  norm_num

/-! ### Exponentials, `1/√(2π)`, `log 2` -/
theorem exp1 : |exp (-(1/36450))-E1/2^160| ≤ 2/2^160 := by
  have a : |(-(1/36450):ℝ)| = 1/36450 := by rw [abs_neg]; exact abs_of_pos (by norm_num)
  have h := Real.exp_bound (x := -(1/36450)) (by rw [a]; norm_num) (show 0 < 12 by norm_num)
  rw [a] at h
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [abs_le] at h ⊢
  norm_num [E1] at h ⊢
  constructor <;> linarith [h.1,h.2]
theorem exp2 : |exp (-(2/36450))-E2/2^160| ≤ 2/2^160 := by
  have a : |(-(2/36450):ℝ)| = 2/36450 := by rw [abs_neg]; exact abs_of_pos (by norm_num)
  have h := Real.exp_bound (x := -(2/36450)) (by rw [a]; norm_num) (show 0 < 12 by norm_num)
  rw [a] at h
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [abs_le] at h ⊢
  norm_num [E2] at h ⊢
  constructor <;> linarith [h.1,h.2]
open Wits.Gaussian.V14.FitRule in
theorem unit160 : (C160:ℝ)/2^160 ≤ 1/√(2*π) ∧ 1/√(2*π) ≤ (C160+1)/2^160 := by
  obtain ⟨p₁,p₂⟩ := pi_pair
  obtain ⟨n₁,n₂,-⟩ := pi_numeric
  have n₃ : U^2 ≤ ((C160:ℝ)+1)^2*(2*πlo) := by norm_num [πlo,Wits.Gaussian.Reference.Rule.angle,U,C160]
  have hs : 0 < √(2*π) := by positivity
  have hq : √(2*π)^2 = 2*π := Real.sq_sqrt (by positivity)
  have hU : U = 2^160 := rfl
  rw [hU] at n₂ n₃
  constructor
  · rw [div_le_div_iff₀ (by positivity) hs,one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,hq]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans n₂
  · rw [div_le_div_iff₀ hs (by positivity),one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,hq]
    exact n₃.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem logs_ok (n : ℕ) (hn : n ≤ 340) : |((∑ i ∈ range n, (1/2:ℝ)^(i+1)/((i+1:ℕ):ℝ))*2^340-(logs n:ℝ):ℝ)| ≤ (n:ℝ) := by
  induction n with
  | zero => simp [logs]
  | succ n ih =>
    have ih := ih (by omega)
    rw [sum_range_succ,add_mul,logs]
    have e : (1/2:ℝ)^(n+1)/((n+1:ℕ):ℝ)*2^340 = ((2^(340-(n+1)):ℕ):ℝ)/((n+1:ℕ):ℝ) := by
      have t : (2:ℝ)^340 = ((2^(340-(n+1)):ℕ):ℝ)*2^(n+1) := by rw [Nat.cast_pow,Nat.cast_ofNat,←pow_add]; congr 1; omega
      have u : (1/2:ℝ)^(n+1)*2^(n+1) = 1 := by rw [←mul_pow]; norm_num
      rw [t]
      calc _ = ((2^(340-(n+1)):ℕ):ℝ)/((n+1:ℕ):ℝ)*((1/2:ℝ)^(n+1)*2^(n+1)) := by ring
        _ = _ := by rw [u,mul_one]
    have a := Nat.lt_floor_add_one (((2^(340-(n+1)):ℕ):ℝ)/((n+1:ℕ):ℝ))
    have b := Nat.floor_le (show 0 ≤ ((2^(340-(n+1)):ℕ):ℝ)/((n+1:ℕ):ℝ) by positivity)
    rw [Nat.floor_div_eq_div] at a b
    rw [e,Nat.cast_add (logs n)]
    rw [abs_le] at ih ⊢
    generalize ((2^(340-(n+1)):ℕ):ℝ)/((n+1:ℕ):ℝ) = y at *
    push_cast at *
    constructor <;> linarith [ih.1,ih.2]
theorem log2 : |Real.log 2-L2/2^300| ≤ 1/2^290 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1/2) (by norm_num [abs_of_pos]) 320
  have g := logs_ok 320 (by norm_num)
  simp only [Nat.cast_add,Nat.cast_one] at g
  have v : |((logs 320:ℝ)-L2*2^40:ℝ)| ≤ (2:ℝ)^42 := by exact_mod_cast logs_val
  have e : Real.log (1-1/2) = -Real.log 2 := by rw [show (1-1/2:ℝ) = 2⁻¹ by norm_num,Real.log_inv]
  rw [e] at h
  set s := ∑ i ∈ range 320, (1/2:ℝ)^(i+1)/(i+1)
  have t : (|(1/2:ℝ)|^(320+1)/(1-|(1/2:ℝ)|)) ≤ 1/2^310 := by norm_num [abs_of_pos]
  have h := abs_le.mp (h.trans t)
  have g := abs_le.mp g
  have v := abs_le.mp v
  rw [abs_le]
  norm_num at g h v ⊢
  constructor <;> linarith [g.1,g.2,h.1,h.2,v.1,v.2]

/-! ### Lists -/
theorem forall₂_fin {α : Type} {n : ℕ} {R : α → Fin n → Prop} {l : List α} (d : α) (hl : l.length = n) (h : ∀ i : Fin n, R (l.getD i d) i) :
    List.Forall₂ R l (List.finRange n) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hl],fun i h₁ h₂ => ?_⟩
  have := h ⟨i,by simpa using h₂⟩
  rw [List.getD_eq_getElem _ _ h₁] at this
  simpa using this
theorem forall₂_range {α : Type} {n : ℕ} {R : α → ℕ → Prop} {l : List α} (d : α) (hl : l.length = n) (h : ∀ i < n, R (l.getD i d) i) :
    List.Forall₂ R l (List.range n) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hl],fun i h₁ h₂ => ?_⟩
  have := h i (by simpa using h₂)
  rw [List.getD_eq_getElem _ _ h₁] at this
  simpa using this
theorem digits (G N : ℕ) : G%2^(256*N) = ∑ n ∈ range N, G/2^(256*n)%2^256*2^(256*n) := by
  induction N with
  | zero => simp [Nat.mod_one]
  | succ N ih => rw [sum_range_succ,←ih,show 256*(N+1) = 256*N+256 by ring,pow_add,Nat.mod_mul]; ring

/-! ### The common data -/
def bad : Nd := ⟨[],0,0,0⟩
/-- everything about `g` that is a statement on integers; `r/100` is the half-width of the strip, `l` its points -/
def comT (r : ℤ) (l : List ℤ) (g : Gd) : Prop :=
  (g.nds.length = 48 ∧ ∀ j : Fin 48, nodeT (rootW j) (10^82) (weightW j) (10^82) (g.nds.getD j bad)) ∧ g.QN = Pan.N0*(g.nds.map Nd.q).sum ∧
  (g.J < 2^(256*24) ∧ ∀ n < 24, |((g.J/2^(256*n)%2^256:ℕ):ℤ)*(540^n*(n.factorial:ℤ))*2^56-E1| +2 ≤ 540^n*(n.factorial:ℤ)*2^56) ∧
  |(g.q2:ℤ)*2^56-E2| +2 ≤ 2^56 ∧ |(g.kc.f:ℤ)*17280*2^56-Wits.Gaussian.V14.FitRule.C160| +1 ≤ 17280*2^56 ∧
  |(g.kc.c:ℤ)*2160*2^56-Wits.Gaussian.V14.FitRule.C160| +1 ≤ 2160*2^56 ∧
  (l.length = 25 ∧ chkZ r X24 (2^300) l 1 X24 1) ∧ (g.sp.length = 25 ∧ ∀ k < 25, nodeT (l.getD k 0) (2^200) 0 1 (g.sp.getD k bad)) ∧
  nodeT (-1) 1 0 1 g.le ∧ nodeT 1 1 0 1 g.ri
instance (r : ℤ) (l : List ℤ) (g : Gd) : Decidable (comT r l g) := by unfold comT; infer_instance
theorem common_of {r : ℤ} {q : ℝ} {l : List ℤ} {g : Gd} (hq : q = r/100) (hr : 0 ≤ r) (hr' : r ≤ 115) (h : comT r l g) : Common q g := by
  obtain ⟨⟨a₁,a₂⟩,b,⟨c₁,c₂⟩,d,e,f,⟨s₁,s₂⟩,⟨t₁,t₂⟩,u,v⟩ := h
  obtain ⟨p₁,p₂⟩ := unit160
  have hu : (1/√(2*π))-Wits.Gaussian.V14.FitRule.C160/2^160 ∈ Set.Icc (0:ℝ) (1/2^160) := ⟨by linarith,by rw [add_div] at p₂; linarith⟩
  have hM : ((meshScale:ℤ):ℝ) = ((10^82:ℤ):ℝ) := rfl
  have hscale {K : ℕ} (hK : 0 < K) {x : ℕ} (h : |((x:ℤ)*(K:ℤ)*2^56-(Wits.Gaussian.V14.FitRule.C160:ℤ):ℤ)| +1 ≤ (K:ℤ)*2^56) : |(x:ℝ)/2^104-1/(K*√(2*π))| ≤ 1/2^104 := by
    have h' : |((x:ℝ)*K*2^56-Wits.Gaussian.V14.FitRule.C160:ℝ)| +1 ≤ (K:ℝ)*2^56 := by
      have := (Int.cast_le (R := ℝ)).mpr h
      push_cast at this; norm_num at this ⊢; exact this
    have hK' : (0:ℝ) < K := by exact_mod_cast hK
    have hs : 0 < √(2*π) := by positivity
    have e₁ : (x:ℝ)/2^104-1/(K*√(2*π)) = ((x*K*2^56-Wits.Gaussian.V14.FitRule.C160)/2^160-(1/√(2*π)-Wits.Gaussian.V14.FitRule.C160/2^160))/K := by
      field_simp; (try ring)
    rw [e₁,abs_div,abs_of_pos hK',div_le_iff₀ hK']
    have h₂ := abs_le.mp (show |((x:ℝ)*K*2^56-Wits.Gaussian.V14.FitRule.C160:ℝ)| ≤ (K:ℝ)*2^56-1 by linarith)
    obtain ⟨u₁,u₂⟩ := hu
    have q₁ := div_le_div_of_nonneg_right h₂.1 (show (0:ℝ) ≤ 2^160 by positivity)
    have q₂ := div_le_div_of_nonneg_right h₂.2 (show (0:ℝ) ≤ 2^160 by positivity)
    have e₂ : (K*2^56-1:ℝ)/2^160 = 1/2^104*K-1/2^160 := by field_simp; (try ring)
    rw [neg_div] at q₁
    rw [e₂] at q₁ q₂
    have : (0:ℝ) < 1/2^160 := by positivity
    rw [abs_le]
    constructor <;> linarith
  refine ⟨forall₂_fin bad a₁ fun j => ?_,b,⟨fun n => g.J/2^(256*n)%2^256,?_,fun n hn => ?_⟩,?_,?_,?_,forall₂_range bad t₁ fun k hk => ?_,?_,?_⟩
  · refine node_ok (by norm_num) (by norm_num) ((nodes_checked j).2.le.trans (by norm_num)) ?_ ?_ (a₂ j)
    · rw [ruleNode,hM,sub_self,abs_zero]; positivity
    · rw [ruleCoeff,hM]
  · rw [←digits,Nat.mod_eq_of_lt c₁]
  · have h₁ : |(((g.J/2^(256*n)%2^256:ℕ):ℝ)*(540^n*n.factorial)*2^56-E1:ℝ)| +2 ≤ 540^n*(n.factorial:ℝ)*2^56 := by
      have h := c₂ n hn
      generalize g.J/2^(256*n)%2^256 = y at *
      have := (Int.cast_le (R := ℝ)).mpr h
      push_cast at this; norm_num at this ⊢; exact this
    generalize ((g.J/2^(256*n)%2^256:ℕ):ℝ) = y at *
    set K : ℝ := 540^n*n.factorial
    have hK : 0 < K := by positivity
    have e₁ : y/2^104-exp (-(1/36450))/K = ((y*K*2^56-E1)/2^160-(exp (-(1/36450))-E1/2^160))/K := by field_simp; (try ring)
    rw [e₁,abs_div,abs_of_pos hK,div_le_iff₀ hK]
    have h₂ := abs_le.mp (show |y*K*2^56-E1| ≤ K*2^56-2 by linarith)
    have h₃ := abs_le.mp exp1
    have q₁ := div_le_div_of_nonneg_right h₂.1 (show (0:ℝ) ≤ 2^160 by positivity)
    have q₂ := div_le_div_of_nonneg_right h₂.2 (show (0:ℝ) ≤ 2^160 by positivity)
    have e₂ : (K*2^56-2:ℝ)/2^160 = 1/2^104*K-2/2^160 := by field_simp; (try ring)
    rw [neg_div] at q₁
    rw [e₂] at q₁ q₂
    rw [abs_le]
    constructor <;> linarith [h₃.1,h₃.2]
  · have h₁ : |((g.q2:ℝ)*2^56-E2:ℝ)| +2 ≤ (2:ℝ)^56 := by exact_mod_cast d
    have h₂ := abs_le.mp (show |((g.q2:ℝ)*2^56-E2:ℝ)| ≤ (2:ℝ)^56-2 by linarith)
    have h₃ := abs_le.mp exp2
    rw [abs_le]
    norm_num at h₂ h₃ ⊢
    constructor <;> linarith [h₃.1,h₃.2,h₂.1,h₂.2]
  · have := hscale (K := 17280) (by norm_num) (by push_cast; exact e)
    norm_num at this ⊢; exact this
  · have := hscale (K := 2160) (by norm_num) (by push_cast; exact f)
    norm_num at this ⊢; exact this
  · refine node_ok (by norm_num) (by norm_num) ?_ (by rw [hq]; exact strip_z hr hr' s₁ s₂ k hk) (by simp) (t₂ k hk)
    have a : (0:ℝ) ≤ r := by exact_mod_cast hr
    have b : (r:ℝ) ≤ 115 := by exact_mod_cast hr'
    rw [hq,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ r/100)]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans (by linarith)
  · exact node_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) u
  · exact node_ok (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) v
theorem common_arc : Common 1.14 Pan.gda := common_of (r := 114) (l := za) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem common_wide : Common 1.15 Pan.gdw := common_of (r := 115) (l := zw) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
end
end PanPlan.Static

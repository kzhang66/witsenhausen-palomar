/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathMoment

@[expose] public section

/-! ### V13EndPathSquare -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem shift_first (h : Data μ U V M) (y t b : ℝ) :
    avg μ U V (factor y b t) =
      avg μ U V (factor y 0 t) - b*mass μ U V t y := by
  have h₀ := average_integrable h (F:=factor y 0 t)
    (by unfold factor bell gauss atTime;fun_prop)
  have h₁ := average_integrable h (F:=bell y t) (by unfold bell gauss atTime;fun_prop)
  simp only [mass,avg]
  rw [←integral_const_mul,←integral_sub h₀ (h₁.const_mul b)]
  exact integral_congr_ae (.of_forall fun x => by simp only [factor];ring)

theorem derivative_mean (h : Data μ U V M) (a y : ℝ) :
    HasDerivAt (fun t => post μ U V t y) (postD μ U V a y) a := by
  let b := post μ U V a y
  have hd := (moment_diff h a b y)
  have h₁ : HasDerivAt (fun t => avg μ U V (factor y 0 t) - b*mass μ U V t y)
      (0*mass μ U V a y+avg μ U V (l1 y b a)) a := by
    rw [zero_mul,zero_add]
    exact hd.2.1.congr_of_eventuallyEq (.of_forall fun t => (shift_first h y t b).symm)
  have hd' := quotient_derivative (P:=fun t => mass μ U V t y)
    (N:=fun t => avg μ U V (factor y 0 t)) hd.1.differentiableAt
    (mass_pos h a y).ne' (b:=b) rfl h₁
  simp only [mul_zero,sub_zero] at hd'
  exact hd'

theorem quad (h : Data μ U V M) {A B C E' : ℝ × ℝ → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (z : ℝ) (he : ∀ p, E' p = A p - 2*z*B p + z^2*C p) :
    avg μ U V E' = avg μ U V A - 2*z*avg μ U V B + z^2*avg μ U V C := by
  have hi := average_integrable h ha
  have hj := (average_integrable h hb).const_mul (2*z)
  have hk := (average_integrable h hc).const_mul (z^2)
  unfold avg
  rw [←integral_const_mul,←integral_const_mul,←integral_sub hi hj,←integral_add (hi.sub' hj) hk]
  exact integral_congr_ae (.of_forall fun _ => he _)

theorem shift_cost (h : Data μ U V M) (y t b d : ℝ) :
    avg μ U V (cost y d t) =
      avg μ U V (cost y b t)-2*(d-b)*avg μ U V (factor y b t)+(d-b)^2*mass μ U V t y := by
  apply quad h (C:=bell y t)
  · unfold cost bell gauss atTime;fun_prop
  · unfold factor bell gauss atTime;fun_prop
  · unfold bell gauss atTime;fun_prop
  · intro p;unfold cost factor;ring

theorem shift_change (h : Data μ U V M) (y t b d : ℝ) :
    avg μ U V (change y d t) =
      avg μ U V (change y b t)-2*(d-b)*avg μ U V (l1 y b t)+(d-b)^2*avg μ U V (l0 y t) := by
  apply quad h
  · unfold change bell gauss atTime;fun_prop
  · unfold l1 Flow.D gauss atTime;fun_prop
  · unfold l0 bell gauss atTime;fun_prop
  · intro p;unfold change l1 Flow.D l0 bell;ring

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V14OuterCheb -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*cheb (n+1) x-cheb n x
theorem recur (n : ℕ) (x : ℝ) :
    cheb (n+2) x = 2*x*cheb (n+1) x-cheb n x := by rw [cheb]

theorem cheb_mirror (n : ℕ) (x : ℝ) : cheb n (-x) = (-1:ℝ)^n*cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih ik =>
    rw [recur,recur,ih,ik,pow_succ,pow_succ];ring

theorem cheb_one (n : ℕ) : cheb n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih ik => rw [cheb,ih,ik];ring

theorem cheb_energy (n : ℕ) (x : ℝ) :
    cheb n x^2+cheb (n+1) x^2-2*x*cheb n x*cheb (n+1) x = 1-x^2 := by
  induction n with
  | zero => rw [cheb,cheb];ring
  | succ n ih =>
    rw [recur n x]
    linarith only [ih]

theorem cheb_bounded (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |cheb n x| ≤ 1 := by
  rcases hx.eq_or_lt with h|h
  · rcases le_total 0 x with he|he
    · rw [abs_of_nonneg he] at h
      rw [h,cheb_one,abs_one]
    · rw [abs_of_nonpos he] at h
      rw [show x = -1 by linarith,cheb_mirror,cheb_one,mul_one,abs_pow,abs_neg,abs_one,one_pow]
  have hi : 0 < 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have he : (1-x^2)*cheb n x^2 ≤ (1-x^2)*1^2 := by
    linarith only [cheb_energy n x,sq_nonneg (cheb (n+1) x - x*cheb n x)]
  exact (sq_le_sq.mp ((mul_le_mul_iff_of_pos_left hi).mp he)).trans_eq abs_one


theorem cheb_progress {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ cheb n x ∧ cheb n x ≤ cheb (n+1) x := by
  induction n with
  | zero => exact ⟨le_rfl,hx⟩
  | succ n ih =>
    have h := ih.1.trans ih.2
    refine ⟨h,?_⟩
    rw [recur]
    nlinarith only [ih.2,mul_nonneg (sub_nonneg.mpr hx) (zero_le_one.trans h)]

theorem cheb_up {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (n : ℕ) :
    cheb n x ≤ cheb n y ∧ cheb (n+1) x - cheb n x ≤ cheb (n+1) y - cheb n y := by
  induction n with
  | zero => exact ⟨le_rfl,sub_le_sub_right hy _⟩
  | succ n ih =>
    have h : cheb (n+1) x ≤ cheb (n+1) y := by linarith [ih.1,ih.2]
    refine ⟨h,?_⟩
    rw [recur,recur]
    have hi := mul_le_mul (sub_le_sub_right hy 1) h
      (zero_le_one.trans (cheb_progress hx _).1) (sub_nonneg.mpr (hx.trans hy))
    linarith only [ih.2,hi]

theorem cheb_majorant {x y : ℝ} (hy : 1 ≤ y) (hx : |x| ≤ y) (n : ℕ) :
    |cheb n x| ≤ cheb n y := by
  rcases le_total |x| 1 with h|h
  · exact (cheb_bounded _ h).trans (cheb_progress hy _).1
  have hh := (cheb_up h hx n).1
  have hm : |cheb n x| = |cheb n (|x|)| := by
    rcases le_total 0 x with ha|ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha,cheb_mirror,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [hm,abs_of_nonneg (zero_le_one.trans (cheb_progress h n).1)]
  exact hh

theorem ellipse {r : ℝ} (hr : 0 < r) (n : ℕ) :
    cheb n ((r+r⁻¹)/2) = (r^n+(r^n)⁻¹)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [cheb]
  | one => simp [cheb]
  | more n h₀ h₁ =>
    rw [recur,h₀,h₁,pow_succ,pow_succ]
    field_simp
    ring

theorem phase_weight {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 3.356) (n : ℕ) :
    |cheb n (2*θ/3.29462462351828166-1)| ≤ (1.35^n+(1.35^n)⁻¹)/2 := by
  rw [←ellipse (by norm_num : (0:ℝ) < 1.35)]
  apply cheb_majorant (by norm_num)
  rw [abs_le]
  constructor <;> norm_num <;> linarith

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterLift -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Lift

/- phase/lift13.txt read by folded.cpp at double precision, in units of 2^(-105). -/
def matrix : Fin 13 → Fin 11 → ℤ := ![
  ![15922016206514394833669442240512, 5266594333007315975967764119552, 5199540456612482192903459831808, 5405998334598265171274843029504, 6171771793173645935391274958848, 5885592557094449221820280209408, 254726280318366891730656034816, 4639444930521463813287444480, 9571777263915618067808256, 1314675592138461020160, 6333207357511470],
  ![431624274424173401674350592, 15594107699012717988716193251328, 6045188141307353976627970179072, 6285224107195821216691189186560, 7175542139979006731630113980416, 6842819019797446512727340089344, 296154689420986607546558054400, 5393999279411154745858981888, 11128520854851874881273856, 1528493020792734875648, 7363233411402651],
  ![45191862448546442641408, 10895375340505827462363480064, 15414359104099902984567715266560, 7534139443603889087033892667392, 8601369520645059904259617718272, 8202532129836847889940276576256, 355002572528858561387004166144, 6465822385435013432754569216, 13339831085023194729414656, 1832214629235497631744, 8826356281202105],
  ![83003654924501385216, 17230271018693336611422208, 144503099720599922175572443136, 16030947417014800508285867786240, 10763246717397592376381586538496, 10264165120323040646148533518336, 444229289797141806334554931200, 8090948935314446759340539904, 16692678159203940035461120, 2292725367321257836544, 11044781885281174],
  ![1392975546029422080, 289160112314698226991104, 2105292138407212124223832064, 1151491928558827458947048275968, 19193691153937304258468424712192, 13720882115109239353477708120064, 593834729462482663704721620992, 10815780459436354503633272832, 22314359377792974245068800, 3064858575301781225472, 14764391302998394],
  ![136997079887187728, 28438468370734891663360, 207052360749159386691141632, 100358376395936733415090421760, 6050081129979485060201497755648, 23571445040800547265093792956416, 891025737941369523642809974784, 16228654686471949581434224640, 33481821700263245288308736, 4598700174063725182976, 22153390502972292],
  ![42073636786637872, 8733834253867842273280, 63588551151233429596536832, 30821400576248565919381454848, 1692232765031933456841298673664, 17596654577234192092801175388160, 1692232765031896865094326288384, 30821400576246195372311969792, 63588551151223576941559808, 8733834253865966370816, 42073636786621104],
  ![22153390502981048, 4598700174064697212928, 33481821700268313349718016, 16228654686473143651061989376, 891025737941385708453970837504, 8486074146026364289389600702464, 6050081129979410750807646142464, 100358376395930189121881899008, 207052360749129665517453312, 28438468370729107718144, 136997079887134688],
  ![14764391303004106, 3064858575302402506752, 22314359377796161110802432, 10815780459437055992051793920, 593834729462488433941744189440, 5655645319906221461990075793408, 19193691153937585733445135368192, 1151491928558795652274679971840, 2105292138406994146043625472, 289160112314650948796416, 1392975546028938240],
  ![11044781885285402, 2292725367321713704960, 16692678159206261465284608, 8090948935314940440061411328, 444229289797144409978089504768, 4230812344169555897029717131264, 10763246717397799541964445581312, 16030947417015097745861274238976, 144503099720591460334085079040, 17230271018691309386858496, 83003654924476350464],
  ![8826356281205429, 1832214629235850477568, 13339831085024966403424256, 6465822385435367475498713088, 355002572528858420649515810816, 3381022594779604491028328873984, 8601369520645173620150208823296, 7534139443604167184310882795520, 15414359104100733898698965123072, 10895375340505427240130969600, 45191862448536946737152],
  ![7363233411405383, 1528493020793021136896, 11128520854853290072997888, 5393999279411420827672903680, 296154689420984848327953612800, 2820558987360265937342940839936, 7175542139979064152525362954240, 6285224107196019375074793488384, 6045188141308139854762946330624, 15594107699014145629798069698560, 431624274424124267248484352],
  ![6333207357513768, 1314675592138696163328, 9571777263916756234141696, 4639444930521653479043235840, 254726280318363302924702973952, 2425997375471242196264872312832, 6171771793173643683591461273600, 5405998334598391272064409403392, 5199540456613114948651105386496, 5266594333008690699754018963456, 15922016206517355950424438341632]]

def cap : Fin 11 → ℕ := ![45,35,16,16,16,16,16,16,16,35,45]
def shift (v : Fin 11 → ℝ) (i : Fin 13) := ∑ j, (matrix i j:ℝ)*v j/(2:ℝ)^105

def total (i : Fin 12) :=
  ∑ j, (matrix i.succ j - matrix i.castSucc j).natAbs * cap j

theorem check : ∀ i, total i < 29*2^105 := by decide +kernel

theorem shift_diff {v : Fin 11 → ℝ} (hv : ∀ j, |v j| ≤ (cap j:ℝ)/100) (i : Fin 12) :
    |shift v i.succ - shift v i.castSucc| < 0.29 := by
  rw [shift,shift,←Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (b:=((total i:ℕ):ℝ)/(100*2^105)) ?_ ?_
  · rw [total,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^105),
      Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    have hi := mul_le_mul_of_nonneg_left (hv j)
      (abs_nonneg ((matrix i.succ j:ℝ) - matrix i.castSucc j))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 100*2^105)]
  · have hc : (total i:ℝ) < 29*2^105 := by exact_mod_cast check i
    rw [div_lt_iff₀ (by positivity)]
    linarith

end Lift

end Wits.Gaussian.V14.Outer
end
end

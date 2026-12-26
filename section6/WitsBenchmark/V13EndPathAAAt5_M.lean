/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathAAMachin

@[expose] public section

/-! ### V13EndPathAAAt5 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem atan430_5 : angle 128 (1/5) = 8883029244805039525045318170017284014440053017250095988280933871895530391506907009036690980113776544343687702817048588840340897428807540342620176154505738335514881835504811123236585624879872374815161495575602432369603534246979383906097924307832162423320813857557796926150958376758912/45001160368351646774679427163824124784272535018295292263801681729737940605195908098965532765595842281134783188643961930559125677283682752148678609351315867637333441679089513053050868383900228175677634334721631175816568698087147469853979480313398153779047561329207383096218109130859375 := by
  norm_num [angle]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathAAAt239 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem atan430_239 : angle 128 (1/239) = 3535729409064508329100273576219552462003016544547519917737538144537492496405228235360563968528633457292164819473730835877359798096568174316551232991160304350817607038634520196362483908895234534742526547154427200995487219908797642979451072535094023363085879742105654401014094515647441942118882080693744934228446291262730478354718570032492827053100727262557106266268957376769403723177709625999812389688664113570261489723975749786630058891029042066880107814128680732525090712808323530863717394851370599069753754680378259862225800634612669009748282366736149782358416316637158152676435478457820603459088353431131337864682832441094932335173629545801437714981727026532623589727168263524530358750984515853188075192192/845044260025696195822906888767702786640137319779881882594535137602742405920566747643856174468805269131638262409095004242031250103291218050634861473391695484943923539394818271524190242475106433058450760241654533829283530901053420411617622403020419295784213982915671278226424724552172603749439357276614924674301819455922548776712452541328653740714393966343754971862469046136768930450309987621675265620436262204418918153873397622019268588923754899936223783742055699071893191376460807461755956988524174374425729507650180422381059571613466524632374781352162071159742987638408824948816674773740206520951648692251071584859622270220577122247503881142491889120503462350785601770937005289999920100361220986775084522897875 := by
  norm_num [angle]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathAAFixed -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def eps430 : ℝ := 1/(d430:ℝ)
def val430 (j : ℤ) : ℝ := (j:ℝ)/d430
def sf430 (x : ℝ) := ⌊x*d430⌋
def prod430 (j k : ℤ) := j*k/(d430:ℤ)

theorem d430_pos : (0:ℝ) < d430 := by norm_num [d430]
theorem eps430_pos : 0 < eps430 := one_div_pos.mpr d430_pos
set_option exponentiation.threshold 2000 in
theorem eps430_tiny : eps430 < 1/10^129 := by
  have h : ((10^129:ℕ):ℝ) < ((2^430:ℕ):ℝ) := Nat.cast_lt.mpr (by decide +kernel)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  change 1/((2^430:ℕ):ℝ) < 1/10^129
  exact one_div_lt_one_div_of_lt (by positivity) h
theorem val430_d : val430 d430 = 1 := by
  rw [val430,Int.cast_natCast,div_self d430_pos.ne']

theorem phase_round (x : ℝ) :
    val430 (sf430 x) ≤ x ∧ x < val430 (sf430 x)+eps430 := by
  unfold val430 sf430 eps430
  rw [←add_div,div_le_iff₀ d430_pos,lt_div_iff₀ d430_pos]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem phase_width (x : ℝ) : |val430 (sf430 x)-x| ≤ eps430 := by
  have hh := phase_round x
  rw [abs_le];constructor <;> linarith only [hh.1,hh.2,eps430_pos]

theorem phase_floor_I (hx : x ∈ Icc (0:ℝ) 1) : val430 (sf430 x) ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr
    (mul_nonneg hx.1 d430_pos.le))) d430_pos.le, (phase_round x).1.trans hx.2⟩

theorem prod430_eq (j k : ℤ) : prod430 j k = sf430 (val430 j*val430 k) := by
  have hs := d430_pos
  have he : val430 j*val430 k*d430= ((j*k:ℤ):ℝ)/((d430:ℤ):ℝ) := by
    unfold val430
    push_cast
    field_simp
  rw [sf430,he,floor_divided (by norm_num [d430] : (0:ℤ)<d430),prod430]

theorem unit_product (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*b ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg ha.1 hb.1,mul_le_one₀ ha.2 hb.1 hb.2⟩

theorem product_gap (ha : a ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (b x : ℝ) :
    |a*b-x*y| ≤ |b-y|+|a-x| := by
  refine (abs_sub_le _ (a*y) _).trans ?_
  rw [←mul_sub,←sub_mul,abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hy.1]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha.2)
    (mul_le_of_le_one_right (abs_nonneg _) hy.2)

theorem prod430_bound {j k : ℤ} (hj : val430 j ∈ Icc (0:ℝ) 1)
    (hk : val430 k ∈ Icc (0:ℝ) 1) (x : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    val430 (prod430 j k) ∈ Icc (0:ℝ) 1 ∧
    |val430 (prod430 j k)-x*y| ≤ eps430+ (|val430 k-y|+|val430 j-x|) := by
  rw [prod430_eq]
  exact ⟨phase_floor_I (unit_product hj hk),(abs_sub_le _ (val430 j*val430 k) _).trans
    (add_le_add (phase_width _) (product_gap hj hy _ _))⟩

end Wits.Gaussian.V13.FixedPath
end
end

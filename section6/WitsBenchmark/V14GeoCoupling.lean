/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPermitted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet
variable {U B : ℝ} {A Q V Y C : ℕ}

theorem coupled_harm (hu : 0 ≤ U) (hb : 0 < B) (hq : 0 < Q)
    (ha : ((Q:ℝ)*prec)*U ≤ A) (hc : (prec:ℝ)*B ≤ C) :
    (prec:ℝ)*harm U B ≤ (A:ℝ)*C/(A+(Q:ℝ)*C) := by
  have hp : 0 < (C:ℝ) := lt_of_lt_of_le (mul_pos precision_pos hb) hc
  have ht : 0 < U+B := by linarith
  have h1 := mul_le_mul_of_nonneg_right ha (mul_nonneg hb.le hp.le)
  have h2 := mul_le_mul_of_nonneg_right hc (mul_nonneg hu (Nat.cast_nonneg (α:=ℝ) A))
  rw [harm,← mul_div_assoc,div_le_div_iff₀ ht (by positivity)]
  linarith only [h1,h2]

theorem scaled_harm (hu : 0 ≤ U) (hb : 0 < B) (hq : 0 < Q)
    (ha : ((Q:ℝ)*prec)*U ≤ A) (hc : (prec:ℝ)*B ≤ C) (G : ℕ) :
    (prec:ℝ)*(((G:ℝ)/2000)^2*harm U B) ≤
    natUp (G*G*A*C) (4000000*(A+Q*C)) := by
  have hp : 0 < (C:ℝ) := lt_of_lt_of_le (mul_pos precision_pos hb) hc
  have ht : 0 < C := by exact_mod_cast hp
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (coupled_harm hu hb hq ha hc) (sq_nonneg _))
    (le_trans ?_ (up_ratio _ _ (by positivity)))
  push_cast
  exact le_of_eq (by field_simp;ring)

def obsScalar (U B v y : ℝ) :=
  if max (2/y) 0.5 ≤ v*B/(U+B) then v^2*harm U B else (v+0.621)^2*harm U B

theorem scalar_bill (hu : 0 ≤ U) (hb : 0 < B) (hy : 0 < Y) (hq : 0 < Q)
    (ha : ((Q:ℝ)*prec)*U ≤ A) (hc : (sheetLo (noiseAt V Y):ℝ) ≤ (prec:ℝ)*B)
    (hd : (prec:ℝ)*B ≤ (sheetUp (noiseAt V Y):ℝ)) :
    (prec:ℝ)*obsScalar U B ((V:ℝ)/2000) ((Y:ℝ)/100) ≤ (billCap V Y Q A:ℝ) := by
  let C := sheetLo (noiseAt V Y)
  have hh : 0 ≤ harm U B := div_nonneg (mul_nonneg hu hb.le) (add_nonneg hu hb.le)
  have he : obsScalar U B ((V:ℝ)/2000) ((Y:ℝ)/100) ≤
      (((if permit V Y Q A C then V else V+1242:ℕ):ℝ)/2000)^2 * harm U B := by
    by_cases ht : permit V Y Q A C = true
    · rw [if_pos ht,obsScalar,if_pos (permit_valid hu hb hy hq ha hc ht)]
    rw [if_neg ht]
    have hv : ((V+1242:ℕ):ℝ)/2000 = (V:ℝ)/2000+0.621 := by
      rw [Nat.cast_add,add_div]
      norm_num
    rw [hv,obsScalar]
    split
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ (V:ℝ)/2000)
        (by linarith) 2) hh
    exact le_rfl
  exact le_trans (mul_le_mul_of_nonneg_left he precision_pos.le)
    (scaled_harm hu hb hq ha hd _)

theorem cap_bound (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (hi : 40 ≤ i) (hi' : i ≤ 113) (hj : 60 ≤ j) (hj' : j ≤ 167) (hn : n < 1250) :
    (prec:ℝ)*obsCap p (((i:ℝ)+1)/10) (((j:ℝ)+1)/40) (sendTo i j) (obs n) ≤
      billCap (signalN i j) (sight n) (qLower40 (r40 i j)) (fullFee i j n) := by
  let B := capB i j n
  let Y := sight n
  let Q := qLower40 (r40 i j)
  obtain ⟨hu,ha⟩ := scaled_envelope hp hQ hi hi' hj' n
  have hb : 0 < B := phi_pos 0 _
  obtain ⟨hc,hd⟩ := close_upper hs (close40 hi hi' hj hj' hn)
  have hq : 0 < Q := (tail_bitmap hQ (cap40 hi' hj')).1
  have hy : 0 < Y := by unfold Y sight;omega
  have he := scalar_bill (V:=signalN i j) hu hb (show 0 < sight n from hy) hq ha hc hd
  rw [signal_exact,y_exact] at he
  exact he

def rangeBill (V Q W : ℕ) :=
  serial (fun n => billCap V (sight n) Q (wordAt W n)) 1250

theorem obs_core (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (hi : 40 ≤ i) (hi' : i ≤ 113) (hj : 60 ≤ j) (hj' : j ≤ 167)
    {H : ℕ → ℕ} (hH : Ready H j) {old : ℕ} (ho : stripe oldPrice 1250 = old) :
    let v := sendTo i j
    let Q := qLower40 (r40 i j)
    let W := packedFee old H i j
    (∑ n ∈ Finset.range 1250,
      0.01*obsCap p (((i:ℝ)+1)/10) (((j:ℝ)+1)/40) v (obs n)) ≤
        (rangeBill (signalN i j) Q W:ℝ)/(100*prec) := by
  dsimp only
  rw [← ho,rangeBill,serial_sum,Nat.cast_sum,
    le_div_iff₀ (by have := precision_pos;positivity),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  have ht := Finset.mem_range.mp hn
  rw [fee_unpacked hH hQ hi' hj' ht]
  exact le_trans (le_of_eq (by ring)) (cap_bound hp hQ hs hi hi' hj hj' ht)

end Wits.Gaussian.V14.Geo

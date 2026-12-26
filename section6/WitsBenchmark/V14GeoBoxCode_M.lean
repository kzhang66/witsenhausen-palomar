/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoObsFast_M
public import WitsBenchmark.V14GeoCutBook

@[expose] public section

/-! ### V14GeoBoxCode -/
section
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

def lowNoise (L U Y : ℕ) := max (20*Y-U) (L-20*(Y+1))
def highNoise (L U Y : ℕ) := max (20*Y-L) (U-20*(Y+1))

def boxBill (L U Y Q A : ℕ) :=
  let C := sheetLo (highNoise L U Y)
  let D := sheetUp (lowNoise L U Y)
  let G := if permit L Y Q A C then U else U+1242
  natUp (G*G*A*D) (4000000*(A+Q*D))

def widen (j : ℕ) := 4*(j/4)+3

def boxCode (i j I J : ℕ) :=
  let L := signalN i j
  let U := signalN I J
  let k := widen J
  let Q := qLower40 (r40 I k)
  let W := packedFee oldBand cutBook I k
  serial (fun n => boxBill L U (sight n) Q (wordAt W n)) 1250 +
    80000*(bellUpper (50*(L-3000))+bellUpper (50*(28000-U)))

theorem book_ready (j : ℕ) : Ready cutBook (widen j) := by
  refine ⟨band0_ok.symm,?_⟩
  intro k hk
  have he : q40 (widen j) (k+1) = 4*min (k+1) (j/4+1) := by unfold q40 widen;omega
  rw [he,cutBook,show 4*min (k+1) (j/4+1)/4=min (k+1) (j/4+1) by omega]
  exact completeBands _ (by omega)

variable {Q A L U Y V : ℕ} {F B : ℝ}

theorem bounds_noise (hs : SheetVerified) (hl : 12380 ≤ L) (hu : U ≤ 14800)
    (hv : V ∈ Icc L U) (hy : Y ∈ Icc (150:ℕ) 1399) :
    let b := bell (point (50*noiseAt V Y))
    (sheetLo (highNoise L U Y):ℝ) ≤ (prec:ℝ)*b ∧
      (prec:ℝ)*b ≤ (sheetUp (lowNoise L U Y):ℝ) := by
  obtain ⟨h1,h2⟩ := hv
  obtain ⟨h3,h4⟩ := hy
  have hx : lowNoise L U Y ≤ noiseAt V Y := by unfold lowNoise noiseAt;omega
  have ha : noiseAt V Y ≤ highNoise L U Y := by unfold highNoise noiseAt;omega
  have hb : highNoise L U Y < 16000 := by unfold highNoise;omega
  have ht := hs _ (lt_of_le_of_lt (hx.trans ha) hb)
  have hz := hs _ hb
  rw [sheetOK,decide_eq_true_eq] at ht hz
  have hm (a b : ℕ) (h : a ≤ b) : (prec:ℝ)*bell (point (50*b)) ≤
      (prec:ℝ)*bell (point (50*a)) :=
    mul_le_mul_of_nonneg_left (bell_order (point_nn _) (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_left 50 h)) (Nat.cast_nonneg _))) precision_pos.le
  rw [ht.2,hz.1]
  exact ⟨(bell_bounds _).1.trans (hm _ _ ha),(hm _ _ hx).trans (bell_bounds _).2⟩

theorem box_scalar (hs : SheetVerified) (hl : 12380 ≤ L) (hu : U ≤ 14800)
    (hv : V ∈ Icc L U) (hy : Y ∈ Icc (150:ℕ) 1399)
    (hq : 0 < Q) (hf : 0 ≤ F) (ha : ((Q:ℝ)*prec)*F ≤ A) :
    let B := bell (point (50*noiseAt V Y))
    (prec:ℝ)*obsScalar F B ((V:ℝ)/2000) ((Y:ℝ)/100) ≤ (boxBill L U Y Q A:ℝ) := by
  let B := bell (point (50*noiseAt V Y))
  have hb : 0 < B := phi_pos 0 _
  obtain ⟨hc,hd⟩ := bounds_noise hs hl hu hv hy
  have hn := mul_nonneg precision_pos.le (show 0 ≤ harm F B from
    div_nonneg (mul_nonneg hf hb.le) (add_nonneg hf hb.le))
  have h1 := (Nat.cast_le (α:=ℝ)).mpr hv.1
  have h2 := (Nat.cast_le (α:=ℝ)).mpr hv.2
  have ht (g t : ℝ) (hg : 0 ≤ g) (hu : g ≤ t) :
      (prec:ℝ)*(g^2*harm F B) ≤ (prec:ℝ)*(t^2*harm F B) := by
    rw [mul_left_comm,mul_left_comm (prec:ℝ) (t^2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hu _) hn
  dsimp only [boxBill,obsScalar]
  by_cases h : permit L Y Q A (sheetLo (highNoise L U Y)) = true
  · have hy' : 0 < Y := lt_of_lt_of_le (by decide) hy.1
    have he := permit_valid hf hb hy' hq ha hc h
    have hg : max (2/((Y:ℝ)/100)) 0.5 ≤ V/2000*B/(F+B) := he.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h1 (by norm_num)) hb.le) (add_nonneg hf hb.le))
    rw [if_pos h,if_pos hg]
    exact (ht _ _ (by positivity) (div_le_div_of_nonneg_right h2 (by norm_num))).trans
      (scaled_harm hf hb hq ha hd U)
  rw [if_neg h]
  have hh : (V:ℝ)/2000+0.621 ≤ ((U+1242:ℕ):ℝ)/2000 := by
    push_cast
    linarith only [h2]
  split
  · exact (ht _ _ (by positivity) (by linarith only [hh])).trans (scaled_harm hf hb hq ha hd (U+1242))
  exact (ht _ _ (by positivity) hh).trans (scaled_harm hf hb hq ha hd (U+1242))

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoFirstObs -/
section
namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem first_obs : obsBill oldBand cutBook 40 167 = 5646317030416348 := by decide +kernel

end Wits.Gaussian.V14.Geo
end

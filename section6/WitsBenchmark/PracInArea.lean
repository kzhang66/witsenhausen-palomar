/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInBottom

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {i : ℤ} {b : Region} {c d : Tune} {A : List ℤ}

theorem linear_int (a K L : ℝ) :
    (∫ z in a..a+0.025, blend (portion a z) K L) = (K+L)/80 := by
  let f := fun z => K*z+(L-K)*20*(z-a)^2
  have hd (z : ℝ) : HasDerivAt f (blend (portion a z) K L) z := by
    have he := hasDerivAt_id' z
    convert (he.const_mul K).add (((he.sub_const a).pow 2).const_mul ((L-K)*20)) using 1
    unfold portion blend;ring
  have hc : Continuous (fun z => blend (portion a z) K L) := by unfold portion blend;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) (hc.intervalIntegrable _ _)]
  unfold f;ring

theorem money_plus (x y : ℤ) : money (x+y) = money x + money y := by
  unfold money;rw [Int.cast_add,add_div]

def tab (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (n : ℕ) :=
  blend (portion (coord j) t) (money (area A b c j n)) (money (area A b d (j+1) n))/80

theorem floor_int (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (n : ℕ) :
    (∫ z in coord ((n:ℤ)-280)..coord ((n:ℤ)-280)+0.025, floorAt A b c d j t ((n:ℤ)-280) z) =
      tab A b c d j t n := by
  let i : ℤ := n-280
  let f := fun (c : Tune) (j a : ℤ) => money (knotCost b c i j a (lead A i) (rear b i))
  let w := fun a => blend (portion (coord j) t) (f c j a) (f d (j+1) a)
  have hh : floorAt A b c d j t i = fun z =>
      blend (portion (coord i) z) (w i) (w (i+1)) := by
    funext z;unfold floorAt lineMoney w f blend;ring
  change (∫ z in coord i..coord i+0.025, floorAt A b c d j t i z) = _
  rw [hh,linear_int]
  simp only [w,f,i,tab,area,Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_one,money_plus,blend]
  ring

theorem cell_lower (hv : covered A b H) (hc : regular c) (hd : regular d)
    (hn : n < 560) (hj : j < 24) (ht : t ∈ shortInterval (coord j))
    (he : Integrable (whole t (coord j) c d (size b.jump) H)) :
    tab A b c d j t n ≤
      ∫ z in coord ((n:ℤ)-280)..coord (((n+1:ℕ):ℤ)-280), whole t (coord j) c d (size b.jump) H z := by
  have hh : Continuous (floorAt A b c d j t ((n:ℤ)-280)) := by
    unfold floorAt lineMoney blend portion;fun_prop
  rw [show ((n+1:ℕ):ℤ)-280 = ((n:ℤ)-280)+1 by omega,next_coord,← floor_int]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hh.intervalIntegrable _ _)
    he.intervalIntegrable (fun _ hz => cell_point hv hc hd (by omega) (by omega) hj ht hz)

end Wits.Gaussian.Local.Low.Incoming

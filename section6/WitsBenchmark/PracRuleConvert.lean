/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleReconstruct

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
variable {D : ℤ} {c : Raw.Cell} {d : Node}

theorem coded_mass (hd : 0 < D) (c : Raw.Cell) (d : Node) :
    (atomI D c d).2.2 = fixedQty (decodeCell D c) d := by
  have hb : (0:ℝ)<scale := by norm_num [scale]
  have hD : (0:ℝ)<D := Int.cast_pos.mpr hd
  have hs := positive
  have hh : 0 < 10*base*D*den := mul_pos (mul_pos (mul_pos (by norm_num) base_pos) hd) den_pos
  change Int.ofNat d.2*(c.2.1-c.1)*normal*exponential (-(xn c d)^2) (50*(xd D)^2)/
    (10*base*D*den) = _
  rw [coded_exponent hd,fixed_mass,← floor_divided hh]
  congr 1
  simp only [weight,decodeCell,recover,base_code,normal_code,scale_code]
  have hq : ((Int.ofNat d.2 : ℤ):ℝ) = (d.2:ℝ) := Int.cast_natCast _
  push_cast
  rw [hq]
  field_simp
  try ring

def atomR (c : Piece) (d : Node) : Atom :=
  (round (loc c d),round (out c d),fixedQty c d)

theorem coded_atom (hd : 0 < D) (c : Raw.Cell) (hn : d ∈ nodes) :
    atomI D c d = atomR (decodeCell D c) d := by
  apply Prod.ext
  · change xn c d*den/xd D=round (loc (decodeCell D c) d)
    rw [coded_location hd,fixed_fraction _ (xd_pos hd)]
  apply Prod.ext
  · change polyI d.1 c.2.2 1 d.1*den/(D*base^c.2.2.length)=round (out (decodeCell D c) d)
    rw [coded_signal hd c hn,fixed_fraction _ (mul_pos hd (pow_pos base_pos _))]
  exact coded_mass hd c d

theorem coded_list (hd : 0 < D) (c : Raw.Cell) :
    samples.map (atomI D c) = nodes.map (atomR (decodeCell D c)) := by
  rw [sample_code]
  exact List.map_congr_left fun _ hn => coded_atom hd c hn

end Wits.Gaussian.Reference.Rule

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKKernels_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def numeratorN (i j : Fin 13) (z : ℕ) :=
  bigN (distN i j)*hiN j*expN (distN i j) z*100000000
def denominatorN (i : Fin 13) := arcScale*loN i*EqualMix.U
def limitN (i j : Fin 13) (z : ℕ) := EqualMix.up (numeratorN i j z) (denominatorN i)

theorem loN_pos (i : Fin 13) : 0 < (loN i:ℝ) := by exact_mod_cast (mass_subtract i).2.2

theorem weight_ratio {m : Fin 13 → ℝ} (hm : boxedMass m) (i j : Fin 13) :
    0 ≤ m j/m i ∧ m j/m i ≤ (hiN j:ℝ)/loN i := by
  have hp (k) := (mul_pos massUnit_pos (loN_pos k)).trans_le (hm k).1
  refine ⟨(div_pos (hp j) (hp i)).le,(div_le_div_iff₀ (hp i) (loN_pos i)).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right (hm j).2 (loN_pos i).le).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hm i).1 (Nat.cast_nonneg _)))

theorem limitN_cap (i j : Fin 13) (z : ℕ) :
    ((distN i j:ℝ)/arcScale+0.66)*((hiN j:ℝ)/loN i)*
      ((expN (distN i j) z:ℝ)/EqualMix.U) ≤ (limitN i j z:ℝ)/100000000 := by
  have hp := arith_scale
  have hq := loN_pos i
  have hs := EqualMix.uR
  have hd : 0 < denominatorN i := by
    exact mul_pos (mul_pos (by norm_num [arcScale]) (mass_subtract i).2.2) EqualMix.upos
  refine (le_div_iff₀ (by norm_num : (0:ℝ)<100000000)).mpr
    (le_trans (le_of_eq ?_) (EqualMix.up_le _ hd))
  unfold numeratorN denominatorN bigN
  push_cast
  rw [width_cast]
  field_simp

def safeArg (i j : Fin 13) (z : ℕ) : Prop :=
  halfWidth+2*z*stepN ≤ distN i j ∧ momentN (distN i j) z < EqualMix.U

theorem major_entry {m : Fin 13 → ℝ} (hm : boxedMass m) (i j : Fin 13)
    (hij : j ≠ i) (z : ℕ) (hs : safeArg i j z) :
    tableEntry m (separation centerRef) (abscissa z) i j ≤ (limitN i j z:ℝ)/100000000 := by
  rw [tableEntry,cast_distance i j hij]
  have hh := weight_ratio hm i j
  refine le_trans ?_ (limitN_cap i j z)
  have hp := arith_scale
  have hD : 0 ≤ (distN i j:ℝ)/arcScale+0.66 :=
    add_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le) (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh.2 hD)
    (major_exp hs.1 hs.2) (Real.exp_pos _).le
      (mul_nonneg hD (div_nonneg (Nat.cast_nonneg _) (loN_pos i).le))

end Wits.Gaussian.V13.FixedPath

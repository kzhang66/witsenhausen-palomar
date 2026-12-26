/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoArrow_M

@[expose] public section

/-! ### V14GeoInv -/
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

def upperInv (j : ℕ) := (0x1140888aa43aae181b097a8378c11c603f6ff8d7e93beb29f0e6f62479ee3c66ddec0ed2b757e3a34dcd5ee491713c3818dbca8dc496d21b6105ac86d4496929b41859ce6cc886550b22f58dbac50061933053d7ef6bdaa5dedae841708eb6815a5eacbf1627aaf8156e3ab03d54b4a8a7537aa95194732a1ee5022a7a7539f09b544cd9260492ce894d7499da468920148e73466f22d2d13708828434c2142906fa81f240341fb7cfaae7bd13d259e31cee8875c23a209cb04e2866fc537241b330d6a269d7342f19b98cade63f8314198438bf345e272e5a96d0cb3a458622b7995610a82c52a9289e13f409cca4cfa25c812898917a475522f691214863c41b820290fbb47b103c231d5f8e5706ff236961a9a0cf4864e0310f17d70b93459da2b8d15170a33c4ee02611125988d5443ee20990f9e0777839021b250ce4061b02e2015b30a2c04bf02340104507748363818660ad804be820880d8e056c020880ad802b60000 >>> (17*j))%131072
def polyLeft (j n : ℕ) := j*8*153^4*5040*unit^7 +
  40*19*(400^2*153^2*n^3*840*unit^4 + 400^4*n^7)
def polyRight (n : ℕ) := 40*8*n*153^4*5040*unit^6 +
  40*19*(400*153^3*n*5040*unit^6+400^3*153*n^5*42*unit^2)

theorem all_inverses : ∀ j : Fin 169, upperInv j.val ≤ 72000 ∧
    polyLeft j.val (upperInv j.val) ≤ polyRight (upperInv j.val) := by decide +kernel

theorem poly_eq (j n : ℕ) :
    (polyRight n:ℝ)-polyLeft j n =
      (deltaPoly (point n)-(j:ℝ)/40)*(40*8*153^4*5040*unit^7) := by
  unfold polyRight polyLeft point deltaPoly unit
  push_cast
  ring

theorem inv_safe (hj : j ≤ 168) :
    gamma ((j:ℝ)/40) ≤ point (upperInv j) ∧ point (upperInv j) ≤ 0.72 := by
  obtain ⟨hl,hu⟩ := all_inverses ⟨j,by omega⟩
  change upperInv j ≤ 72000 at hl
  change polyLeft j (upperInv j) ≤ polyRight (upperInv j) at hu
  have hx : point (upperInv j) ∈ Icc (0:ℝ) 0.72 := by
    refine ⟨point_nn _,?_⟩
    have hh : (upperInv j:ℝ) ≤ 72000 := by exact_mod_cast hl
    unfold point unit
    norm_num
    linarith
  refine ⟨inv_cover ⟨by positivity,?_⟩ hx ?_,hx.2⟩
  · have hh : (j:ℝ) ≤ 168 := by exact_mod_cast hj
    linarith only [hh]
  have hh : 0 ≤ (polyRight (upperInv j):ℝ)-polyLeft j (upperInv j) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hu)
  rw [poly_eq] at hh
  have hpos : 0 < (unit:ℝ) := by exact_mod_cast unit_pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (by positivity))

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoTrig07 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {z x d : ℝ} {j n : ℕ}

theorem deg01 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-(sin z) := by
  exact sub_nonneg.mpr (Real.sin_le hz)

theorem deg02 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ cos z-(1-z^2/2) := by
  apply raise_zero (f:=fun z => cos z-(1-z^2/2))
    (d:=fun z => z-(sin z)) _ (by norm_num) deg01 hz
  intro z
  convert ((Real.hasDerivAt_cos z).sub ((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2))) using 1
  ring

theorem deg03 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ sin z-(z-z^3/6) := by
  apply raise_zero (f:=fun z => sin z-(z-z^3/6))
    (d:=fun z => cos z-(1-z^2/2)) _ (by norm_num) deg02 hz
  intro z
  convert ((Real.hasDerivAt_sin z).sub ((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6))) using 1
  ring

theorem deg04 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ 1-z^2/2+z^4/24-(cos z) := by
  apply raise_zero (f:=fun z => 1-z^2/2+z^4/24-(cos z))
    (d:=fun z => sin z-(z-z^3/6)) _ (by norm_num) deg03 hz
  intro z
  convert ((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (Real.hasDerivAt_cos z)) using 1
  ring

theorem deg05 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-z^3/6+z^5/120-(sin z) := by
  apply raise_zero (f:=fun z => z-z^3/6+z^5/120-(sin z))
    (d:=fun z => 1-z^2/2+z^4/24-(cos z)) _ (by norm_num) deg04 hz
  intro z
  convert ((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (Real.hasDerivAt_sin z)) using 1
  ring

theorem deg06 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ cos z-(1-z^2/2+z^4/24-z^6/720) := by
  apply raise_zero (f:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720))
    (d:=fun z => z-z^3/6+z^5/120-(sin z)) _ (by norm_num) deg05 hz
  intro z
  convert ((Real.hasDerivAt_cos z).sub ((((hasDerivAt_const z (1:ℝ)).sub (((hasDerivAt_id' z).pow 2).div_const 2)).add (((hasDerivAt_id' z).pow 4).div_const 24)).sub (((hasDerivAt_id' z).pow 6).div_const 720))) using 1
  ring

theorem deg07 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ sin z-(z-z^3/6+z^5/120-z^7/5040) := by
  apply raise_zero (f:=fun z => sin z-(z-z^3/6+z^5/120-z^7/5040))
    (d:=fun z => cos z-(1-z^2/2+z^4/24-z^6/720)) _ (by norm_num) deg06 hz
  intro z
  convert ((Real.hasDerivAt_sin z).sub ((((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add (((hasDerivAt_id' z).pow 5).div_const 120)).sub (((hasDerivAt_id' z).pow 7).div_const 5040))) using 1
  ring


end Wits.Gaussian.V14.Geo
end
end

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseTable
public import WitsBenchmark.BWPracSky020_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Rise
set_option maxRecDepth 25000
set_option maxHeartbeats 350000000
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section

def nodes20 := grid20_0 ++ grid20_1 ++ grid20_2 ++ grid20_3 ++ grid20_4 ++ grid20_5 ++ grid20_6 ++ grid20_7 ++ grid20_8 ++ grid20_9 ++ grid20_10

theorem ready20 : Ready ⟨64000,49400,46750,37400⟩ nodes20 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes20,List.all_append,check20_0,check20_1,check20_2,check20_3,check20_4,check20_5,check20_6,check20_7,check20_8,check20_9,check20_10,Bool.and_self]

theorem physical20 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 6.4 ≤ r) (hd : 2.0 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes20 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=0.5)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready20
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise

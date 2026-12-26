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

def nodes225 := grid225_0 ++ grid225_1 ++ grid225_2 ++ grid225_3 ++ grid225_4 ++ grid225_5 ++ grid225_6 ++ grid225_7 ++ grid225_8 ++ grid225_9 ++ grid225_10

theorem ready225 : Ready ⟨124000,38300,39700,37600⟩ nodes225 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes225,List.all_append,check225_0,check225_1,check225_2,check225_3,check225_4,check225_5,check225_6,check225_7,check225_8,check225_9,check225_10,Bool.and_self]

theorem physical225 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 2.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) :
    heights (p.fit T) (T r) nodes225 := by
  have hs : TravelSpec 0.27 3.55 3.32 2.96 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=1.0)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready225
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise

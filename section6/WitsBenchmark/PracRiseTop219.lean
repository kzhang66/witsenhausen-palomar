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

def nodes219 := grid219_0 ++ grid219_1 ++ grid219_2 ++ grid219_3 ++ grid219_4 ++ grid219_5 ++ grid219_6 ++ grid219_7 ++ grid219_8 ++ grid219_9 ++ grid219_10

theorem ready219 : Ready ⟨124000,36620,35800,32800⟩ nodes219 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes219,List.all_append,check219_0,check219_1,check219_2,check219_3,check219_4,check219_5,check219_6,check219_7,check219_8,check219_9,check219_10,Bool.and_self]

theorem physical219 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 1.9 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) :
    heights (p.fit T) (T r) nodes219 := by
  have hs : TravelSpec 0.27 3.55 3.32 2.96 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=0.4)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready219
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise

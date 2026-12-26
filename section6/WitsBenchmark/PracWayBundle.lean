/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayFloor_M
public import WitsBenchmark.PracRoad000_M
public import WitsBenchmark.PracRoad016_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {ρ L : ℝ} {j : ℕ}

def WayCover (mode i j : ℕ) :=
  ∀ d ∈ Icc (num i) (num j), ∃ v : Data, d ∈ Icc (lo v) (hi v) ∧ wayTest v mode = true

theorem way_direct (h : wayTest v n = true) : WayCover n v.left v.right :=
  fun _ hd => ⟨v,hd,h⟩

theorem way_unite {k : ℕ} (h : WayCover n i j) (g : WayCover n j k) : WayCover n i k := by
  intro d hd
  rcases le_total d (num j) with hl|hl
  · exact h _ ⟨hd.1,hl⟩
  exact g _ ⟨hl,hd.2⟩

theorem road0 : WayCover 0 60000 900000 :=
  (way_unite (i:=60000) (n:=0) (j:=215000) (k:=900000) (way_unite (i:=60000) (n:=0) (j:=100000) (k:=215000) (way_unite (i:=60000) (n:=0) (j:=70000) (k:=100000) (way_direct (v:=roadData0) (n:=0) roadChecked0)
      (way_unite (i:=70000) (n:=0) (j:=80000) (k:=100000) (way_direct (v:=roadData1) (n:=0) roadChecked1)
      (way_direct (v:=roadData2) (n:=0) roadChecked2)))
      (way_unite (i:=100000) (n:=0) (j:=150000) (k:=215000) (way_unite (i:=100000) (n:=0) (j:=125000) (k:=150000) (way_direct (v:=roadData3) (n:=0) roadChecked3)
      (way_direct (v:=roadData4) (n:=0) roadChecked4))
      (way_unite (i:=150000) (n:=0) (j:=182500) (k:=215000) (way_direct (v:=roadData5) (n:=0) roadChecked5)
      (way_direct (v:=roadData6) (n:=0) roadChecked6))))
      (way_unite (i:=215000) (n:=0) (j:=450000) (k:=900000) (way_unite (i:=215000) (n:=0) (j:=280000) (k:=450000) (way_direct (v:=roadData7) (n:=0) roadChecked7)
      (way_unite (i:=280000) (n:=0) (j:=365000) (k:=450000) (way_direct (v:=roadData8) (n:=0) roadChecked8)
      (way_direct (v:=roadData9) (n:=0) roadChecked9)))
      (way_unite (i:=450000) (n:=0) (j:=650000) (k:=900000) (way_unite (i:=450000) (n:=0) (j:=550000) (k:=650000) (way_direct (v:=roadData10) (n:=0) roadChecked10)
      (way_direct (v:=roadData11) (n:=0) roadChecked11))
      (way_unite (i:=650000) (n:=0) (j:=775000) (k:=900000) (way_direct (v:=roadData12) (n:=0) roadChecked12)
      (way_direct (v:=roadData13) (n:=0) roadChecked13)))))

theorem road1 : WayCover 1 900000 1470000 :=
  (way_unite (i:=900000) (n:=1) (j:=1325000) (k:=1470000) (way_unite (i:=900000) (n:=1) (j:=1100000) (k:=1325000) (way_direct (v:=roadData14) (n:=1) roadChecked14)
      (way_unite (i:=1100000) (n:=1) (j:=1260000) (k:=1325000) (way_direct (v:=roadData15) (n:=1) roadChecked15)
      (way_direct (v:=roadData16) (n:=1) roadChecked16)))
      (way_unite (i:=1325000) (n:=1) (j:=1430000) (k:=1470000) (way_unite (i:=1325000) (n:=1) (j:=1390000) (k:=1430000) (way_direct (v:=roadData17) (n:=1) roadChecked17)
      (way_direct (v:=roadData18) (n:=1) roadChecked18))
      (way_unite (i:=1430000) (n:=1) (j:=1450000) (k:=1470000) (way_direct (v:=roadData19) (n:=1) roadChecked19)
      (way_direct (v:=roadData20) (n:=1) roadChecked20))))

theorem road2 : WayCover 2 1470000 1550000 :=
  (way_direct (v:=roadData21) (n:=2) roadChecked21)

end Wits.Gaussian.Local.Low.Probe

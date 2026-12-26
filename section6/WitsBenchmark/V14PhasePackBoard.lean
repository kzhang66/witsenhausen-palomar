/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePackLink
public import WitsBenchmark.V14PhaseMassChecked

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200
open Parameters

open V13.FixedPath

structure Fields7 where
  x : ℤ
  u : ℤ
  m : ℤ
  q : Bool
  target : ℤ
  deriving DecidableEq

def fields7 (p : RayRow) : Fields7 := ⟨p.x,p.u,p.m,p.q,p.target⟩

def core7 (n : Fin 7) (i : Fin 13) (j : Fin 48) : Fields7 :=
  ⟨nodeA7 n i j,nodeS7 n i j,mass7 n i j,true,lineValues (phaseLine i j) n⟩

def boardPanel7 (n : Fin 7) (i : Fin 13) := List.ofFn (core7 n i)
def boardCore7 (n : Fin 7) := (List.ofFn (boardPanel7 n)).flatten

def seamL7 (n : Fin 7) (v : Fin 12 → ℤ) (k : Fin 12) : Fields7 :=
  ⟨edgeX7 n k,edgeU7 n k.castSucc 1,0,false,v k⟩

def seamR7 (n : Fin 7) (v : Fin 12 → ℤ) (k : Fin 12) : Fields7 :=
  ⟨edgeX7 n k,edgeU7 n k.succ (-1),0,false,v k - lineValues (phaseEdge k) n⟩

def boardEnds7 (n : Fin 7) (v : Fin 12 → ℤ) :=
  (List.ofFn fun k => [seamL7 n v k,seamR7 n v k]).flatten

def board7 (n : Fin 7) (v : Fin 12 → ℤ) :=
  boardCore7 n ++ boardEnds7 n v

def seedCheck7 (p : RayRow) := decide (seeds7 p.u = (p.a,p.b,p.d,p.e))

def rightInputs7 (n : Fin 7) (v : Fin 12 → ℤ) (rows : List RayRow) :=
  rows.map fields7 = board7 n v ∧ rows.all seedCheck7 = true ∧ rows.length ≤ 648

def checkedList7 (rows : List RayRow) (fields : List Fields7) :=
  rows.map fields7 = fields ∧ rows.all seedCheck7 = true

theorem checkedList7_append {rows more : List RayRow} {x y : List Fields7}
    (h : checkedList7 rows x) (g : checkedList7 more y) :
    checkedList7 (rows ++ more) (x ++ y) := by
  rw [checkedList7,List.map_append,List.all_append,h.1,g.1,h.2,g.2]
  exact ⟨rfl,rfl⟩

theorem core7_mem (n : Fin 7) (v : Fin 12 → ℤ) (i : Fin 13) (j : Fin 48) :
    core7 n i j ∈ board7 n v := by
  exact List.mem_append_left _ (List.mem_flatten.mpr
    ⟨boardPanel7 n i,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)

theorem ends7_mem (n : Fin 7) (v : Fin 12 → ℤ) (k : Fin 12) :
    seamL7 n v k ∈ board7 n v ∧ seamR7 n v k ∈ board7 n v := by
  constructor <;> apply List.mem_append_right (boardCore7 n) <;>
    refine List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,?_⟩ <;> simp

theorem board7_map (n : Fin 7) (v : Fin 12 → ℤ) (f : Fields7 → ℤ)
    (hz : ∀ p, p.m = 0 → f p = 0) :
    ((board7 n v).map f).sum =
      (List.ofFn fun i => (List.ofFn fun j => f (core7 n i j)).sum).sum := by
  simp only [board7,boardCore7,boardEnds7,List.map_append,List.sum_append,
    List.map_flatten,List.sum_flatten,List.map_map,List.map_ofFn]
  have hl (k : Fin 12) : f (seamL7 n v k) = 0 := hz _ rfl
  have hr (k : Fin 12) : f (seamR7 n v k) = 0 := hz _ rfl
  simp [Function.comp_def,boardPanel7,hl,hr]

end Wits.Gaussian.V14.Phase

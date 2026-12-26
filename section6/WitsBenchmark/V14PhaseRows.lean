/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseSum
public import WitsBenchmark.V14PhaseNodes
public import WitsBenchmark.V13EndPathAAJump

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def entry7 (n : Fin 7) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  mesh7 (nodeS7 n i j) k * mass7 n i j

def density7 (n : Fin 7) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn (entry7 n k i)).sum).sum

def moment7 (n : Fin 7) (k : ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j => entry7 n k i j * nodeS7 n i j).sum).sum

def fit7 (n : Fin 7) (k : ℤ) := moment7 n k / density7 n k

def rowCoeff7 (q : Bool) (h : ℤ → ℤ) (u k : ℤ) :=
  let e := u-h k
  let z := k*d430-u*135
  if q then e*(2*135*(d430:ℤ)^2+e*z) else e*e

def row7 (q : Bool) (h : ℤ → ℤ) (x u : ℤ) :=
  (if q then (u-x)/25 else (u-x)^2/(25*(d430:ℤ))) +
  double7 (rowCoeff7 q h u) retained135 u / divisor430 q

theorem entry7_eq (n : Fin 7) (k : ℤ) (i : Fin 13) (j : Fin 48) :
    entry430 (τ7 n) k i j = entry7 n k i j := by
  rw [entry430,entry7,nodeS_eq,mass7_eq,mesh7_eq]

theorem density7_eq (n : Fin 7) (k : ℤ) : mass430 (τ7 n) k = density7 n k := by
  simp only [mass430,density7,List.sum_ofFn,entry7_eq]

theorem moment7_eq (n : Fin 7) (k : ℤ) : mean430 (τ7 n) k = moment7 n k := by
  simp only [mean430,moment7,List.sum_ofFn,entry7_eq,nodeS_eq]

theorem fit7_eq (n : Fin 7) : fit430 (τ7 n) = fit7 n := by
  funext k
  rw [fit430,fit7,density7_eq,moment7_eq]

theorem row7_eq (q : Bool) (θ x u : ℝ) :
    row430 q θ x u = row7 q (fit430 θ) (sf430 x) (sf430 u) := by
  rw [row430,noise430,effort430,row7,double7_eq]
  cases q <;> simp only [tally430,rowCoeff7,mul_assoc,if_true,if_false,Bool.false_eq_true]

def g7 (n : Fin 7) (h : ℤ → ℤ) (i : Fin 13) (j : Fin 48) :=
  row7 true h (nodeA7 n i j) (nodeS7 n i j)

def edgeX7 (n : Fin 7) (k : Fin 12) :=
  end7 n k.succ.castSucc * (d430:ℤ) / scale7

def edgeU7 (n : Fin 7) (i : Fin 13) (v : ℤ) :=
  signal7 n i v 1 * (d430:ℤ) / cellD 1

def d7 (n : Fin 7) (h : ℤ → ℤ) (k : Fin 12) :=
  row7 false h (edgeX7 n k) (edgeU7 n k.castSucc 1) -
  row7 false h (edgeX7 n k) (edgeU7 n k.succ (-1))

theorem edgeU_eq (n : Fin 7) (i : Fin 13) (v : ℤ) :
    sf430 (realSignal (τ7 n) i (pointW (phaseCut (τ7 n)) i v)) = edgeU7 n i v := by
  have h := series_cast n i v 1 (by norm_num)
  rw [Int.cast_one,div_one] at h
  rw [phase_cell_value (within7 n),h,scaled _ _ (by decide +kernel : 0 < cellD 1),edgeU7]

theorem edge_limits (n : Fin 7) (k : Fin 12) :
    sf430 (realSignal (τ7 n) k.castSucc (seam (τ7 n) k)) = edgeU7 n k.castSucc 1 ∧
    sf430 (realSignal (τ7 n) k.succ (seam (τ7 n) k)) = edgeU7 n k.succ (-1) := by
  have hl := edgeU_eq n k.castSucc 1
  have hr := edgeU_eq n k.succ (-1)
  rw [Int.cast_one,(phase_endpoints _ _).1] at hl
  rw [Int.cast_neg,Int.cast_one,(phase_endpoints _ _).2] at hr
  exact ⟨hl,hr⟩

theorem g7_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    g430 (τ7 n) i j = g7 n (fit7 n) i j := by
  rw [g430,g7,row7_eq,fit7_eq,nodeA_eq,nodeS_eq]

theorem d7_eq (n : Fin 7) (k : Fin 12) :
    jump430 (τ7 n) k = d7 n (fit7 n) k := by
  have hx : sf430 (seam (τ7 n) k) = edgeX7 n k := by
    rw [seam,end_eq,scaled _ _ scale7_pos,edgeX7]
  rw [jump430,d7,row7_eq,row7_eq,fit7_eq,hx,(edge_limits n k).1,(edge_limits n k).2]

end Wits.Gaussian.V14.Phase

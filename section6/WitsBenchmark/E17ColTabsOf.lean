/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColTail
public import WitsBenchmark.E17ColTree_M
public import WitsBenchmark.E17SrcDT

@[expose] public section

/-! E.17: all tables of the light route from a search tree of proved gap blocks. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
set_option autoImplicit false

/-- The tables, with the force columns of the block tree `T` (`cnt` blocks). -/
def tabsWith (T : Col.BT) (cnt : ℕ) : Tabs where
  qlo := Src.qlo
  qhi := Src.qhi
  pu n w := Int.ofNat (Col.puF n w)
  pl n w := Int.ofNat (Col.plF n w)
  mu n w := Int.ofNat (Col.muF n w)
  ml n w := Int.ofNat (Col.mlF n w)
  kap i := Int.ofNat (Col.kapT i)
  ext i := Int.ofNat (Col.extT i)
  cap i := Int.ofNat (Col.capT' i)
  far i := Int.ofNat (Col.farT i)
  count := Nat.mul 256 cnt
  ent := Col.entOf T

theorem tabsWith_ok {T : Col.BT} (h : T.Good) (cnt : ℕ) : (tabsWith T cnt).OK where
  q := src_q rfl rfl
  pu _ _ hn hw := Col.pu_ok hn hw
  pl _ _ hn hw := Col.pl_ok hn hw
  pp n w := by
    change 0 ≤ rx (Col.plF n w:ℤ)
    rw [Col.rx_nat]
    positivity
  mu _ _ hn hw := Col.mu_ok hn hw
  ml _ _ hn hw := Col.ml_ok hn hw
  kap := Col.kap_tab
  ext := Col.ext_tab
  cap := Col.cap_tab
  far := Col.far_tab
  ent e _ := Col.entOf_ok h e
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light

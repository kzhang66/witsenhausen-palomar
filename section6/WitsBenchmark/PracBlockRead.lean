/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockUndo
public import WitsBenchmark.PracBlockCloud

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {cs : List Piece}

def wts (cs : List Piece) := computedRows (massI cs) (signalI cs)

theorem wts_pos (hc : Checked cs) (hi : InRange cs) (z : ℤ) (i : Slot cs) :
    0 ≤ wts cs z i :=
  (decode_nonneg _).mp (site_exact ((packed_cloud hc hi).mass i) (signalI cs i) z).1

theorem wts_last (hi : InRange cs) (i : Slot cs) :
    wts cs 87360 i = 0 :=
  site_end _ (U:=signalI cs i) (inside_signal hi (cs.get_mem i.1) _)

theorem read_shifted (hc : Checked cs) (hi : InRange cs) (j k : ℕ) :
    (lev (psOf cs) j k:ℤ) = shifted (wts cs (j-87360)) (signalI cs) k := lev_raw hc hi j k

theorem read_d (hc : Checked cs) (hi : InRange cs) (j : ℕ) :
    (totalD (psOf cs) j:ℤ) = ∑ i, wts cs (j-87360) i := by
  rw [totalD,read_shifted hc hi]
  simp only [shifted,pow_zero,mul_one]

theorem read_e (hc : Checked cs) (hi : InRange cs) (j : ℕ) :
    (totalE (psOf cs) j:ℤ) = imom (wts cs (j-87360)) (signalI cs) 2 :=
  sec_eq (read_shifted hc hi j 0) (read_shifted hc hi j 1) (read_shifted hc hi j 2) (wts_pos hc hi _)

theorem read_p (hc : Checked cs) (hi : InRange cs) (j : ℕ) :
    (totalP (psOf cs) j:ℤ) = imom (wts cs (j-87360)) (signalI cs) 1 ^ 2 /
      imom (wts cs (j-87360)) (signalI cs) 0 :=
  project_eq (read_shifted hc hi j 0) (read_shifted hc hi j 1)

end Wits.Gaussian.Reference.Rule.Block

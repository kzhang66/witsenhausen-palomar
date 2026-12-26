/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleInside65_M
public import WitsBenchmark.PracRuleCloudOpt

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

abbrev Slot (cs : List Piece) := Fin cs.length × Fin nodes.length

def massI (cs : List Piece) (i : Slot cs) :=
  fixedQty (cs.get i.1) (nodes.get i.2)
def sourceI (cs : List Piece) (i : Slot cs) :=
  round (loc (cs.get i.1) (nodes.get i.2))
def signalI (cs : List Piece) (i : Slot cs) :=
  round (out (cs.get i.1) (nodes.get i.2))
def decode {ι : Type} (v : ι → ℤ) (i : ι) := cents (v i)

variable {cs : List Piece}

theorem list_indexed {α : Type} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  have he := List.sum_ofFn (f:=f ∘ l.get)
  rw [← List.map_ofFn,List.ofFn_get] at he
  exact he

theorem aggregate_indexed (cs : List Piece) (f : ℝ → ℝ) :
    aggregate fixedCell cs f = ∑ i, fixedCell (cs.get i) f := by
  rw [← list_indexed cs (fun c => fixedCell c f)]
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [aggregate,List.map_cons,List.sum_cons,ih]

theorem atoms_indexed (cs : List Piece) :
    aggregate fixedCell cs = atomPrice (decode (massI cs)) (decode (sourceI cs)) (decode (signalI cs)) := by
  funext f
  rw [aggregate_indexed,atomPrice,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact list_indexed nodes (fixedPay (cs.get i) f)

theorem slots_max (h : Checked cs) : Fintype.card (Slot cs) ≤ 864 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,data_checked.1]
  have hh := h.1
  omega

theorem packed_cloud (hc : Checked cs) (hi : InRange cs) :
    Cloud (decode (massI cs)) (decode (signalI cs)) := by
  have hh (i : Slot cs) := mass_enclosure (hc.2 _ (cs.get_mem i.1)) (nodes.get_mem i.2)
  refine ⟨fun i => (hh i).1.1,fun i => inside_signal hi (cs.get_mem i.1) _,?_⟩
  have he : (∑ i, decode (massI cs) i) ≤ ∑ _i : Slot cs, (1:ℝ) :=
    Finset.sum_le_sum fun i _ => (hh i).1.2.trans (hh i).2.1
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at he
  exact he.trans (by exact_mod_cast slots_max hc)

def packedPrice (cs : List Piece) :=
  gaussianPrice (decode (massI cs)) (decode (sourceI cs)) (decode (signalI cs))

theorem packed_optimal (hc : Checked cs) (hi : InRange cs) :
    optimal (aggregate fixedCell cs) = packedPrice cs := by
  rw [atoms_indexed]
  exact cloud_optimum (packed_cloud hc hi) _

end Wits.Gaussian.Reference.Rule

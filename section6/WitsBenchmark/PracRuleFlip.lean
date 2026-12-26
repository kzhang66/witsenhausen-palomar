/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCells0_M
public import WitsBenchmark.PracRuleSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def flipCoeff : ℕ → List ℝ → List ℝ
  | _, [] => []
  | n, u::us => ((-1:ℝ)^(n+1)*u)::flipCoeff (n+1) us

def negative (c : Piece) : Piece := (-c.2.1,-c.1,flipCoeff 0 c.2.2)
def doubled (cs : List Piece) := (cs.map negative).reverse ++ cs

theorem flip_size (n : ℕ) (us : List ℝ) :
    size (flipCoeff n us)=size us ∧ coeffMass n (flipCoeff n us)=coeffMass n us := by
  induction us generalizing n with
  | nil => simp [flipCoeff,size,coeffMass]
  | cons u us ih =>
    simp only [flipCoeff,size,coeffMass,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      (ih _).1,(ih _).2,and_self]

theorem negative_ok {c : Piece} (h : ValidCell c) : ValidCell (negative c) := by
  have ha : center (negative c) = -center c := by simp only [negative,center];ring
  have hb : half (negative c) = half c := by simp only [negative,half];ring
  rw [ValidCell,ha,hb,abs_neg]
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  have hh := h.2.2.2
  change boundedCoeffs (flipCoeff 0 c.2.2)
  cases he : c.2.2 with
  | nil => trivial
  | cons u us =>
    rw [he] at hh
    simpa [flipCoeff,boundedCoeffs,(flip_size 1 us).1,(flip_size 1 us).2] using hh

theorem ref_valid : ∀ c ∈ pieces, ValidCell c := by
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false]
  rintro c (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact valid_ref0
  · exact valid_ref1
  · exact valid_ref2
  · exact valid_ref3
  · exact valid_ref4
  · exact valid_ref5
  · exact valid_ref6
  · exact valid_ref7
  · exact valid_ref8

theorem all_reference : Checked (doubled pieces) := by
  refine ⟨by simp [doubled,pieces],?_⟩
  intro c hc
  rw [doubled,List.mem_append,List.mem_reverse,List.mem_map] at hc
  rcases hc with ⟨d,hd,rfl⟩ | h
  · exact negative_ok (ref_valid d hd)
  exact ref_valid c h

end Wits.Gaussian.Reference.Rule

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleQuantity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def fixedCell (c : Piece) (f : ℝ → ℝ) := (nodes.map (fixedPay c f)).sum
def roundCap : ℝ := 864*(3*10^9*unitErr)

variable {cs : List Piece} {c : Piece}

theorem unrounded_nonnegative (hs : ∀ c ∈ cs, ValidCell c) :
    Nonnegative (aggregate estimate cs) := by
  intro g hg
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [aggregate]
    apply add_nonneg _ (ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)))
    have hh : ∀ xs : List Node, (∀ d ∈ xs, d ∈ nodes) → 0 ≤ applyTo xs (atom c g) := by
      intro xs
      induction xs with
      | nil => intro;exact le_rfl
      | cons d ds h =>
        intro hd
        rw [applyTo,weight_exact]
        obtain ⟨⟨h0,h1⟩,_,_⟩ := mass_enclosure (hs c List.mem_cons_self) (hd d List.mem_cons_self)
        exact add_nonneg (mul_nonneg (h0.trans h1) (add_nonneg
          (mul_nonneg (by norm_num) (sq_nonneg _)) (R_nn _ _))) (h (fun t ht => hd t (List.mem_cons_of_mem _ ht)))
    exact hh _ fun _ hd => hd

theorem atom_sum_bound (hc : ValidCell c) (hf : Receiver f) :
    |fixedCell c f - estimate c f| ≤ 48*(3*10^9*unitErr) := by
  have hh : ∀ xs : List Node, (∀ d ∈ xs, d ∈ nodes) →
      |(xs.map (fixedPay c f)).sum - applyTo xs (atom c f)| ≤ xs.length*(3*10^9*unitErr) := by
    intro xs
    induction xs with
    | nil => simp [applyTo]
    | cons d ds ih =>
      intro hd
      rw [List.map_cons,List.sum_cons,applyTo,add_sub_add_comm,List.length_cons,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm ((ds.length:ℝ)*_)]
      exact (abs_add_le _ _).trans
        (add_le_add (single_round hc (hd d List.mem_cons_self) hf)
          (ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))))
  have he := hh nodes fun _ hd => hd
  rw [data_checked.1,Nat.cast_ofNat] at he
  exact he

theorem all_rounded (hs : Checked cs) (hf : Receiver f) :
    |aggregate fixedCell cs f - aggregate estimate cs f| ≤ roundCap := by
  have hh : ∀ ds : List Piece, (∀ c ∈ ds, ValidCell c) →
      |aggregate fixedCell ds f - aggregate estimate ds f| ≤ ds.length*(48*(3*10^9*unitErr)) := by
    intro ds
    induction ds with
    | nil => simp [aggregate]
    | cons c cs ih =>
      intro hd
      rw [aggregate,aggregate,add_sub_add_comm,List.length_cons,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,add_comm ((cs.length:ℝ)*_)]
      exact (abs_add_le _ _).trans
        (add_le_add (atom_sum_bound (hd c List.mem_cons_self) hf)
          (ih (fun d ht => hd d (List.mem_cons_of_mem _ ht))))
  apply (hh cs hs.2).trans
  have hp := unit_positive
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs.1 : (cs.length:ℝ) ≤ 18)
    (by positivity : 0 ≤ 48*(3*10^9*unitErr))).trans_eq (by unfold roundCap;ring)

end Wits.Gaussian.Reference.Rule

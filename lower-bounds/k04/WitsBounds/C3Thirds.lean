module
public import WitsBounds.C3RowInput
@[expose] public section
/- Kaiqing Zhang, AI-assisted. Prices and movement costs for the contact phases
   0, 1/3 and -1/3, encoded by s = 1 + 3 δ. -/
namespace ContactsV3.Thirds
open Four.Row ContactsV3.Row
open ContactsV3.Row (price price_nonneg price_at dist_cast moveFloor moveFloor_le)
noncomputable section
set_option maxHeartbeats 3000000

def deviation (r s a : ℕ) := Four.Row.dist (3*a+s) (3*r+1)

def caps (r s A B : ℕ) (p : ℕ → ℕ) :=
  (List.range (2*r+1)).all (fun a => decide (B*p a ≤ A*deviation r s a ^ 2*10^6))

structure PriceOK (r s A B : ℕ) (p : ℕ → ℕ) (c h δ : ℝ) : Prop where
  pos : 0 < B
  phase : δ = ((s:ℝ)-1)/3
  small : s ≤ 2
  ratio : (A:ℝ)/B = c*h^2/9
  cost_nn : 0 ≤ c
  verified : caps r s A B p = true

variable {r s A B : ℕ} {p : ℕ → ℕ} {c h δ : ℝ}

theorem PriceOK.cap (ok : Thirds.PriceOK r s A B p c h δ) {a : ℕ} (ha : a < 2*r+1) :
    B*p a ≤ A*deviation r s a ^ 2*10^6 :=
  of_decide_eq_true (List.all_eq_true.mp ok.verified a (List.mem_range.mpr ha))

theorem PriceOK.shift (ok : Thirds.PriceOK r s A B p c h δ) : |δ| ≤ 1/2 := by
  have hs : (s:ℝ) ≤ 2 := by exact_mod_cast ok.small
  rw [ok.phase,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) s]

theorem PriceOK.exact (ok : Thirds.PriceOK r s A B p c h δ) (a : ℕ) :
    (A:ℝ)/B*(deviation r s a:ℝ)^2 =
      c*h^2*((a:ℝ)-r+δ)^2 := by
  rw [ok.ratio,deviation,dist_cast,sq_abs,ok.phase]
  push_cast;ring

theorem PriceOK.bounds (ok : Thirds.PriceOK r s A B p c h δ) (u : ℤ) :
    0 ≤ price r p u ∧ price r p u ≤ c*h^2*((u:ℝ)+δ)^2 := by
  refine ⟨price_nonneg r p u,?_⟩
  by_cases hu : -(r:ℤ) ≤ u ∧ u ≤ r
  · let a := (u+r).toNat
    have ha : a < 2*r+1 := by unfold a;omega
    have h : (u:ℝ) = (a:ℝ)-r := by exact_mod_cast (show u=(a:ℤ)-r by unfold a;omega)
    have hb : (0:ℝ)<B := by exact_mod_cast ok.pos
    rw [price,if_pos hu,h,← ok.exact]
    have e : (B:ℝ)*p a ≤ (A:ℝ)*(deviation r s a:ℝ)^2*10^6 := by exact_mod_cast ok.cap ha
    change (p a:ℝ)/10^6 ≤ _
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hb]
    linarith only [e]
  · rw [price,if_neg hu]
    have := ok.cost_nn
    positivity
def outside (r s : ℕ) := 3*(r+1) - Four.Row.dist s 1

theorem PriceOK.outside {r s A B : ℕ} {p : ℕ → ℕ} {c h δ : ℝ}
    (ok : Thirds.PriceOK r s A B p c h δ) :
    (A:ℝ)/B * (outside r s:ℝ)^2 = c*h^2*((r:ℝ)+1-|δ|)^2 := by
  have hs := ok.small
  rw [ok.ratio,Thirds.outside,Nat.cast_sub (by unfold Four.Row.dist;omega),
    dist_cast,ok.phase,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  push_cast; ring

def moveRow (r s A B : ℕ) (p : ℕ → ℕ) (wi a : ℕ) :=
  if a=2*r+1 then moveFloor A B (outside r s) 0 wi
  else moveFloor A B (deviation r s a) (p a) wi

def moveRows (n r s A B : ℕ) (p w : ℕ → ℕ) :=
  (List.range n).map fun i => (List.range (2*r+2)).map (moveRow r s A B p (w i))

theorem movement_eq {g : Grid} {s A B : ℕ} {p w : ℕ → ℕ}
    (hm : g.fees=Thirds.moveRows g.n g.r s A B p w)
    {i a : ℕ} (hi : i < g.n) (ha : a ≤ g.star) :
    movement g i a = moveRow g.r s A B p (w i) a := by
  unfold Grid.star at ha
  rw [movement,hm,moveRows,get_map _ hi,get_map _ (by omega : a < 2*g.r+2)]

variable {g : Grid} {links : Links} {s A B : ℕ} {p w y : ℕ → ℕ} {c h δ : ℝ}

theorem fees_of_rows
    (hd : 2 ≤ g.d) (ok : Thirds.PriceOK g.r s A B p c h δ)
    (hm : g.fees = Thirds.moveRows g.n g.r s A B p w)
    (hl : linksOK g links p w = true) :
    Fees g links (weight72 w) (price g.r p) c h δ := by
  refine ⟨hd,ok.shift,ok.cost_nn,fun _ _ => by unfold weight72;positivity,
    price_nonneg _ _,fun u hu => if_neg hu,?_,?_,?_⟩
  · intro i hi a ha
    rw [movement_eq hm hi ha.le,moveRow,if_neg (show a≠2*g.r+1 from ha.ne)]
    apply le_trans (moveFloor_le ok.pos (ok.cap ha))
    rw [ok.exact,net,price_at ha]
    push_cast
    exact le_rfl
  · intro i hi
    rw [movement_eq hm hi le_rfl,moveRow,Grid.star,if_pos rfl]
    apply le_trans (moveFloor_le ok.pos (by simp))
    rw [ok.outside,Nat.cast_zero,zero_div,sub_zero]
    exact le_rfl
  · exact fun _ hi hi' _ hb _ ha h => links_sound hd hl hi hi' hb ha h

end
end ContactsV3.Thirds
#print axioms ContactsV3.Thirds.fees_of_rows

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19Score_M

@[expose] public section

/-! The records with the masses and deviations of the sites at scale `2^60` (mids, radii and `RL` stay at
`2^36`): the outer cells have mass below `2^-36`. This concerns `Reads.mass`, `Reads.dev` and the scales `2^96`, `2^132` of
`pairOK`. The integer sums `mixI`, `devI`, `sqI` and the sites are those of `W19.Rec`. -/
namespace W19.Rec60
open Finset
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Samples mixedSum devSum squareSum height Recorded center)
open W19.Rec (Site zeroSite atD sumIdx fin_sum mixI devI sqI Dm_pos)
set_option autoImplicit false

local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "Dm" => Wits.Gaussian.V14.MovingPanels.D

/-- The three inequalities of `Recorded` at `(i,j)`, multiplied by `D 2^96 lam i` resp. `D 2^132`. -/
def pairOK (P : PanelM) (L : ℕ → ℕ → ℤ) (lam : ℕ → ℤ) (RL : ℕ → ℕ → ℤ) (sites : List Site)
    (i j : ℕ) : Bool :=
  let MI := mixI L sites i j
  let DI := devI L sites i j
  let sg := Wits.Gaussian.V14.MovingPanels.signed P i j
  let rd := Wits.Gaussian.V14.MovingPanels.rad P i j
  decide ((sg-rd)*2^96*lam i ≤ (MI-DI)*Dm+(if i = j then RL i j else -RL i j)*2^60*lam i*Dm) &&
  (decide (i = j) || decide ((MI+DI)*Dm+RL i j*2^60*lam i*Dm ≤ (sg+rd)*2^96*lam i)) &&
  decide (sqI sites i j*Dm ≤ Wits.Gaussian.V14.MovingPanels.gram P i j*2^132)

def recOK (P : PanelM) (n : ℕ) (L : ℕ → ℕ → ℤ) (lam : ℕ → ℤ) (RL : ℕ → ℕ → ℤ)
    (sites : List Site) : Bool :=
  (List.range n).all fun i => decide (0 < lam i) &&
    (List.range n).all fun j => pairOK P L lam RL sites i j

theorem Dm_pos : (0:ℝ) < (Dm:ℝ) := by
  unfold Wits.Gaussian.V14.MovingPanels.D
  norm_num

section
variable {n N : ℕ} (P : PanelM) (S : Samples n N) (sites : List Site) (L : ℕ → ℕ → ℤ)
  (lam : ℕ → ℤ) (RL : ℕ → ℕ → ℤ)

/-- The samples are read from the sites (mass and deviation at scale `2^60`, mids and radii at `2^36`) and the lifts are `L (b/48) i/lam i`. -/
structure Reads : Prop where
  len : sites.length = N
  mass : ∀ b : Fin N, S.mass b = ((sites.getD b zeroSite).m:ℝ)/2^60
  dev : ∀ b : Fin N, S.dev b = ((sites.getD b zeroSite).d:ℝ)/2^60
  mid : ∀ (b : Fin N) (j : Fin n), S.mid b j = (atD (sites.getD b zeroSite).u j:ℝ)/2^36
  radius : ∀ (b : Fin N) (j : Fin n), S.radius b j = (atD (sites.getD b zeroSite).ρ j:ℝ)/2^36
  lift : ∀ (b : Fin N) (i : Fin n), S.lift b i = (L (b/48) i:ℝ)/(lam i:ℝ)

variable {P S sites L lam RL}

theorem Reads.mixed (h : Reads S sites L lam) (i j : Fin n) (hl : 0 < (lam i:ℝ)) :
    mixedSum S.mass S.lift S.mid i j = (mixI L sites i j:ℝ)/(2^96*lam i) := by
  unfold mixedSum mixI
  rw [←fin_sum sites h.len,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [h.mass,h.mid,h.lift]
  push_cast
  ring

theorem Reads.devs (h : Reads S sites L lam) (i j : Fin n) (hl : 0 < (lam i:ℝ)) :
    devSum S i j = (devI L sites i j:ℝ)/(2^96*lam i) := by
  unfold devSum devI
  rw [←fin_sum sites h.len,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [h.mass,h.mid,h.lift,h.dev,h.radius,abs_div,abs_of_pos hl,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^36)]
  push_cast
  ring

theorem Reads.squares (h : Reads S sites L lam) (i j : Fin n) :
    squareSum S i j = (sqI sites i j:ℝ)/2^132 := by
  unfold squareSum sqI height
  rw [←fin_sum sites h.len,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [h.mass,h.mid,h.mid,h.dev,h.radius,h.radius,abs_div,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^36)]
  push_cast
  ring

/-- Soundness of the integer check of `Recorded`. -/
theorem rec_ok (h : Reads S sites L lam) (hc : recOK P n L lam RL sites = true) :
    Recorded P S (fun i j => (RL i j:ℝ)/2^36) := by
  intro i j
  unfold recOK at hc
  rw [List.all_eq_true] at hc
  have hi := hc i (List.mem_range.mpr i.isLt)
  rw [Bool.and_eq_true,List.all_eq_true] at hi
  have hl : (0:ℤ) < lam i := of_decide_eq_true hi.1
  have hl' : (0:ℝ) < lam i := by exact_mod_cast hl
  have hp := hi.2 j (List.mem_range.mpr j.isLt)
  unfold pairOK at hp
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hp
  have hD := Dm_pos
  have hK : (0:ℝ) < 2^96*lam i := by positivity
  dsimp only
  rw [h.mixed i j hl',h.devs i j hl',h.squares i j]
  unfold center
  set MI := mixI L sites i j
  set DI := devI L sites i j
  set sg := Wits.Gaussian.V14.MovingPanels.signed P i j
  set rd := Wits.Gaussian.V14.MovingPanels.rad P i j
  refine ⟨?_,?_,?_⟩
  · have e : ((MI:ℝ)/(2^96*lam i)-DI/(2^96*lam i)+(if i = j then (RL i j:ℝ)/2^36 else -((RL i j:ℝ)/2^36)))-
        ((sg:ℝ)/Dm-rd/Dm) =
        (((MI:ℝ)-DI)*Dm+(if (i:ℕ) = j then (RL i j:ℝ) else -(RL i j:ℝ))*2^60*lam i*Dm-
          (sg-rd)*2^96*lam i)/(Dm*(2^96*lam i)) := by
      by_cases hij : i = j
      · have hij' : (i:ℕ) = j := congrArg Fin.val hij
        rw [if_pos hij,if_pos hij']
        (ring_nf; field_simp; ring)
      · have hij' : (i:ℕ) ≠ j := fun e => hij (Fin.ext e)
        rw [if_neg hij,if_neg hij']
        (ring_nf; field_simp; ring)
    have h₁' : ((sg:ℝ)-rd)*2^96*lam i ≤ ((MI:ℝ)-DI)*Dm+
        (if (i:ℕ) = j then (RL i j:ℝ) else -(RL i j:ℝ))*2^60*lam i*Dm := by
      have e : ((if (i:ℕ) = j then RL i j else -RL i j : ℤ):ℝ) =
          (if (i:ℕ) = j then (RL i j:ℝ) else -(RL i j:ℝ)) := by
        split_ifs <;> push_cast <;> rfl
      rw [←e]
      exact_mod_cast h₁
    have : 0 ≤ ((MI:ℝ)/(2^96*lam i)-DI/(2^96*lam i)+
        (if i = j then (RL i j:ℝ)/2^36 else -((RL i j:ℝ)/2^36)))-((sg:ℝ)/Dm-rd/Dm) := by
      rw [e]
      exact div_nonneg (by linarith) (mul_pos hD hK).le
    linarith
  · intro hij
    have hij' : (i:ℕ) ≠ j := fun e => hij (Fin.ext e)
    have h₂' := h₂.resolve_left hij'
    have h₂'' : ((MI:ℝ)+DI)*Dm+(RL i j:ℝ)*2^60*lam i*Dm ≤ ((sg:ℝ)+rd)*2^96*lam i := by
      exact_mod_cast h₂'
    have e : ((sg:ℝ)/Dm+rd/Dm)-((MI:ℝ)/(2^96*lam i)+DI/(2^96*lam i)+(RL i j:ℝ)/2^36) =
        (((sg:ℝ)+rd)*2^96*lam i-(((MI:ℝ)+DI)*Dm+(RL i j:ℝ)*2^60*lam i*Dm))/(Dm*(2^96*lam i)) := by
      field_simp
    have : 0 ≤ ((sg:ℝ)/Dm+rd/Dm)-((MI:ℝ)/(2^96*lam i)+DI/(2^96*lam i)+(RL i j:ℝ)/2^36) := by
      rw [e]
      exact div_nonneg (by linarith) (mul_pos hD hK).le
    linarith
  · have h₃' : (sqI sites i j:ℝ)*Dm ≤ (Wits.Gaussian.V14.MovingPanels.gram P i j:ℝ)*2^132 := by
      exact_mod_cast h₃
    rw [div_le_div_iff₀ (by positivity) hD]
    exact h₃'
end

end W19.Rec60

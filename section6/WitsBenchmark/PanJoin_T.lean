/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.F_d0
public import WitsBenchmark.F_d1
public import WitsBenchmark.F_d2
public import WitsBenchmark.F_d3
public import WitsBenchmark.F_d4
public import WitsBenchmark.F_d5
public import WitsBenchmark.F_d6
public import WitsBenchmark.F_d7
public import WitsBenchmark.F_d8
public import WitsBenchmark.F_d9
public import WitsBenchmark.F_d10
public import WitsBenchmark.F_d11
public import WitsBenchmark.F_s12
public import WitsBenchmark.F_q13
public import WitsBenchmark.F_x0
public import WitsBenchmark.LEAll
public import WitsBenchmark.PanA10
public import WitsBenchmark.B13
public import WitsBenchmark.CS3
public import WitsBenchmark.GF

@[expose] public section

/-! The premises of E.18 (`ArcPrice`, `LateRows 3.1838`, `EarlyLoose 3.1838`, `WideNear`) of `all_nine` and `theorem61_split_nine` from the 15 panels, without
further premises. No node statement of E.18 is used. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
/-- all layers -/
theorem layers : Layers := ⟨table_layer,A.cell_layer,sum_layer,solve_layer,row_layer,force_layer,weightLayer,curveLayer,scoreLayer⟩
namespace Static
theorem ran_d0 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d0 sgf_d0 Pan.gp_d0 := by
  refine ⟨Pan.as_d0,[Pan.sd_d0_0,Pan.sd_d0_1,Pan.sd_d0_2,Pan.sd_d0_3,Pan.sd_d0_4,Pan.sd_d0_5,Pan.sd_d0_6,Pan.sd_d0_7,Pan.sd_d0_8,Pan.sd_d0_9,Pan.sd_d0_10,Pan.sd_d0_11,Pan.sd_d0_12],Pan.tG_d0,Pan.tA_d0,rfl,fun j hj => ?_,Pan.tF_d0,Pan.tX_d0⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d0_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d1 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d1 sgf_d1 Pan.gp_d1 := by
  refine ⟨Pan.as_d1,[Pan.sd_d1_0,Pan.sd_d1_1,Pan.sd_d1_2,Pan.sd_d1_3,Pan.sd_d1_4,Pan.sd_d1_5,Pan.sd_d1_6,Pan.sd_d1_7,Pan.sd_d1_8,Pan.sd_d1_9,Pan.sd_d1_10,Pan.sd_d1_11,Pan.sd_d1_12],Pan.tG_d1,Pan.tA_d1,rfl,fun j hj => ?_,Pan.tF_d1,Pan.tX_d1⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d1_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d2 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d2 sgf_d2 Pan.gp_d2 := by
  refine ⟨Pan.as_d2,[Pan.sd_d2_0,Pan.sd_d2_1,Pan.sd_d2_2,Pan.sd_d2_3,Pan.sd_d2_4,Pan.sd_d2_5,Pan.sd_d2_6,Pan.sd_d2_7,Pan.sd_d2_8,Pan.sd_d2_9,Pan.sd_d2_10,Pan.sd_d2_11,Pan.sd_d2_12],Pan.tG_d2,Pan.tA_d2,rfl,fun j hj => ?_,Pan.tF_d2,Pan.tX_d2⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d2_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d3 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d3 sgf_d3 Pan.gp_d3 := by
  refine ⟨Pan.as_d3,[Pan.sd_d3_0,Pan.sd_d3_1,Pan.sd_d3_2,Pan.sd_d3_3,Pan.sd_d3_4,Pan.sd_d3_5,Pan.sd_d3_6,Pan.sd_d3_7,Pan.sd_d3_8,Pan.sd_d3_9,Pan.sd_d3_10,Pan.sd_d3_11,Pan.sd_d3_12],Pan.tG_d3,Pan.tA_d3,rfl,fun j hj => ?_,Pan.tF_d3,Pan.tX_d3⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d3_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d4 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d4 sgf_d4 Pan.gp_d4 := by
  refine ⟨Pan.as_d4,[Pan.sd_d4_0,Pan.sd_d4_1,Pan.sd_d4_2,Pan.sd_d4_3,Pan.sd_d4_4,Pan.sd_d4_5,Pan.sd_d4_6,Pan.sd_d4_7,Pan.sd_d4_8,Pan.sd_d4_9,Pan.sd_d4_10,Pan.sd_d4_11,Pan.sd_d4_12],Pan.tG_d4,Pan.tA_d4,rfl,fun j hj => ?_,Pan.tF_d4,Pan.tX_d4⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d4_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d5 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d5 sgf_d5 Pan.gp_d5 := by
  refine ⟨Pan.as_d5,[Pan.sd_d5_0,Pan.sd_d5_1,Pan.sd_d5_2,Pan.sd_d5_3,Pan.sd_d5_4,Pan.sd_d5_5,Pan.sd_d5_6,Pan.sd_d5_7,Pan.sd_d5_8,Pan.sd_d5_9,Pan.sd_d5_10,Pan.sd_d5_11,Pan.sd_d5_12],Pan.tG_d5,Pan.tA_d5,rfl,fun j hj => ?_,Pan.tF_d5,Pan.tX_d5⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d5_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d6 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d6 sgf_d6 Pan.gp_d6 := by
  refine ⟨Pan.as_d6,[Pan.sd_d6_0,Pan.sd_d6_1,Pan.sd_d6_2,Pan.sd_d6_3,Pan.sd_d6_4,Pan.sd_d6_5,Pan.sd_d6_6,Pan.sd_d6_7,Pan.sd_d6_8,Pan.sd_d6_9,Pan.sd_d6_10,Pan.sd_d6_11,Pan.sd_d6_12],Pan.tG_d6,Pan.tA_d6,rfl,fun j hj => ?_,Pan.tF_d6,Pan.tX_d6⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d6_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d7 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d7 sgf_d7 Pan.gp_d7 := by
  refine ⟨Pan.as_d7,[Pan.sd_d7_0,Pan.sd_d7_1,Pan.sd_d7_2,Pan.sd_d7_3,Pan.sd_d7_4,Pan.sd_d7_5,Pan.sd_d7_6,Pan.sd_d7_7,Pan.sd_d7_8,Pan.sd_d7_9,Pan.sd_d7_10,Pan.sd_d7_11,Pan.sd_d7_12],Pan.tG_d7,Pan.tA_d7,rfl,fun j hj => ?_,Pan.tF_d7,Pan.tX_d7⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d7_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d8 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d8 sgf_d8 Pan.gp_d8 := by
  refine ⟨Pan.as_d8,[Pan.sd_d8_0,Pan.sd_d8_1,Pan.sd_d8_2,Pan.sd_d8_3,Pan.sd_d8_4,Pan.sd_d8_5,Pan.sd_d8_6,Pan.sd_d8_7,Pan.sd_d8_8,Pan.sd_d8_9,Pan.sd_d8_10,Pan.sd_d8_11,Pan.sd_d8_12],Pan.tG_d8,Pan.tA_d8,rfl,fun j hj => ?_,Pan.tF_d8,Pan.tX_d8⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d8_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d9 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d9 sgf_d9 Pan.gp_d9 := by
  refine ⟨Pan.as_d9,[Pan.sd_d9_0,Pan.sd_d9_1,Pan.sd_d9_2,Pan.sd_d9_3,Pan.sd_d9_4,Pan.sd_d9_5,Pan.sd_d9_6,Pan.sd_d9_7,Pan.sd_d9_8,Pan.sd_d9_9,Pan.sd_d9_10,Pan.sd_d9_11,Pan.sd_d9_12],Pan.tG_d9,Pan.tA_d9,rfl,fun j hj => ?_,Pan.tF_d9,Pan.tX_d9⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d9_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d10 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d10 sgf_d10 Pan.gp_d10 := by
  refine ⟨Pan.as_d10,[Pan.sd_d10_0,Pan.sd_d10_1,Pan.sd_d10_2,Pan.sd_d10_3,Pan.sd_d10_4,Pan.sd_d10_5,Pan.sd_d10_6,Pan.sd_d10_7,Pan.sd_d10_8,Pan.sd_d10_9,Pan.sd_d10_10,Pan.sd_d10_11,Pan.sd_d10_12],Pan.tG_d10,Pan.tA_d10,rfl,fun j hj => ?_,Pan.tF_d10,Pan.tX_d10⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d10_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_d11 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_d11 sgf_d11 Pan.gp_d11 := by
  refine ⟨Pan.as_d11,[Pan.sd_d11_0,Pan.sd_d11_1,Pan.sd_d11_2,Pan.sd_d11_3,Pan.sd_d11_4,Pan.sd_d11_5,Pan.sd_d11_6,Pan.sd_d11_7,Pan.sd_d11_8,Pan.sd_d11_9,Pan.sd_d11_10,Pan.sd_d11_11,Pan.sd_d11_12],Pan.tG_d11,Pan.tA_d11,rfl,fun j hj => ?_,Pan.tF_d11,Pan.tX_d11⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_d11_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_s12 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_s12 sgf_s12 Pan.gp_s12 := by
  refine ⟨Pan.as_s12,[Pan.sd_s12_0,Pan.sd_s12_1,Pan.sd_s12_2,Pan.sd_s12_3,Pan.sd_s12_4,Pan.sd_s12_5,Pan.sd_s12_6,Pan.sd_s12_7,Pan.sd_s12_8,Pan.sd_s12_9,Pan.sd_s12_10,Pan.sd_s12_11,Pan.sd_s12_12],Pan.tG_s12,Pan.tA_s12,rfl,fun j hj => ?_,Pan.tF_s12,Pan.tX_s12⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_s12_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_q13 : Ran Pan.hsA Pan.hrA 11 Pan.gda Pan.pd_q13 sgf_q13 Pan.gp_q13 := by
  refine ⟨Pan.as_q13,[Pan.sd_q13_0,Pan.sd_q13_1,Pan.sd_q13_2,Pan.sd_q13_3,Pan.sd_q13_4,Pan.sd_q13_5,Pan.sd_q13_6,Pan.sd_q13_7,Pan.sd_q13_8,Pan.sd_q13_9,Pan.sd_q13_10,Pan.sd_q13_11,Pan.sd_q13_12],Pan.tG_q13,Pan.tA_q13,rfl,fun j hj => ?_,Pan.tF_q13,Pan.tX_q13⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_q13_12⟩
  | n+13,h => exact absurd h (by omega)
theorem ran_x0 : Ran Pan.hsA Pan.hrA 12 Pan.gdw Pan.pd_x0 sgf_x0 Pan.gp_x0 := by
  refine ⟨Pan.as_x0,[Pan.sd_x0_0,Pan.sd_x0_1,Pan.sd_x0_2,Pan.sd_x0_3,Pan.sd_x0_4,Pan.sd_x0_5,Pan.sd_x0_6,Pan.sd_x0_7,Pan.sd_x0_8,Pan.sd_x0_9,Pan.sd_x0_10,Pan.sd_x0_11,Pan.sd_x0_12,Pan.sd_x0_13],Pan.tG_x0,Pan.tA_x0,rfl,fun j hj => ?_,Pan.tF_x0,Pan.tX_x0⟩
  match j,hj with
  | 0,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_0⟩
  | 1,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_1⟩
  | 2,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_2⟩
  | 3,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_3⟩
  | 4,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_4⟩
  | 5,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_5⟩
  | 6,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_6⟩
  | 7,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_7⟩
  | 8,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_8⟩
  | 9,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_9⟩
  | 10,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_10⟩
  | 11,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_11⟩
  | 12,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_12⟩
  | 13,_ => exact ⟨List.cons_ne_nil _ _,Pan.tE_x0_13⟩
  | n+14,h => exact absurd h (by omega)
/-- **the 15 panels** -/
theorem panels : Panels Pan.hsA Pan.hrA := panels_of Pan.tab_a Pan.tab_w ran_d0 ran_d1 ran_d2 ran_d3 ran_d4 ran_d5 ran_d6 ran_d7 ran_d8 ran_d9 ran_d10 ran_d11 ran_s12 ran_q13 ran_x0
end Static
end PanPlan
namespace Wits.Gaussian.V14.Split
open Set InnerPaper.Near.TrialGrid Outer.Debit
open Need (WideNear)
open Reference (benchmark)
/-- the new part of E.18 alone, from the two reads of the base -/
theorem premises_core (b₁ : 1.17127e-16 < arcCost phase-benchmark ∧ ∃ w, HasDerivAt arcCost w phase ∧ w ∈ Set.Ioo (2.60e-16:ℝ) 2.602e-16)
    (b₂ : ∃ d, HasDerivAt wideCost d phase ∧ |d| < 1e-24) : ArcPrice ∧ LateRows 3.1838 ∧ EarlyLoose 3.1838 ∧ WideNear :=
  premises_of_panels b₁ b₂ PanPlan.layers PanPlan.Static.panels
end Wits.Gaussian.V14.Split
end


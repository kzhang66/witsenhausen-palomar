/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10Asm
public import WitsBenchmark.W10SW100_0_M
public import WitsBenchmark.W10SW100_16_M
public import WitsBenchmark.W10SW100_28_M
public import WitsBenchmark.W10SW100_46_M
public import WitsBenchmark.W10SW100_48_M
public import WitsBenchmark.W10SW100_66_M
public import WitsBenchmark.W10SW100_82

@[expose] public section

namespace W21.W100
open W19 W19.Cube
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable def segs : List Seg := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82]
noncomputable def tots : List Total := [t0.tot pkW PW100,t1.tot pkW PW100,t2.tot pkW PW100,t3.tot pkW PW100,t4.tot pkW PW100,t5.tot pkW PW100,t6.tot pkW PW100,t7.tot pkW PW100,t8.tot pkW PW100,t9.tot pkW PW100,t10.tot pkW PW100,t11.tot pkW PW100,t12.tot pkW PW100,t13.tot pkW PW100,t14.tot pkW PW100,t15.tot pkW PW100,t16.tot pkW PW100,t17.tot pkW PW100,t18.tot pkW PW100,t19.tot pkW PW100,t20.tot pkW PW100,t21.tot pkW PW100,t22.tot pkW PW100,t23.tot pkW PW100,t24.tot pkW PW100,t25.tot pkW PW100,t26.tot pkW PW100,t27.tot pkW PW100,t28.tot pkW PW100,t29.tot pkW PW100,t30.tot pkW PW100,t31.tot pkW PW100,t32.tot pkW PW100,t33.tot pkW PW100,t34.tot pkW PW100,t35.tot pkW PW100,t36.tot pkW PW100,t37.tot pkW PW100,t38.tot pkW PW100,t39.tot pkW PW100,t40.tot pkW PW100,t41.tot pkW PW100,t42.tot pkW PW100,t43.tot pkW PW100,t44.tot pkW PW100,t45.tot pkW PW100,t46.tot pkW PW100,t47.tot pkW PW100,t48.tot pkW PW100,t49.tot pkW PW100,t50.tot pkW PW100,t51.tot pkW PW100,t52.tot pkW PW100,t53.tot pkW PW100,t54.tot pkW PW100,t55.tot pkW PW100,t56.tot pkW PW100,t57.tot pkW PW100,t58.tot pkW PW100,t59.tot pkW PW100,t60.tot pkW PW100,t61.tot pkW PW100,t62.tot pkW PW100,t63.tot pkW PW100,t64.tot pkW PW100,t65.tot pkW PW100,t66.tot pkW PW100,t67.tot pkW PW100,t68.tot pkW PW100,t69.tot pkW PW100,t70.tot pkW PW100,t71.tot pkW PW100,t72.tot pkW PW100,t73.tot pkW PW100,t74.tot pkW PW100,t75.tot pkW PW100,t76.tot pkW PW100,t77.tot pkW PW100,t78.tot pkW PW100,t79.tot pkW PW100,t80.tot pkW PW100,t81.tot pkW PW100,t82.tot pkW PW100]
/-- All rows of the window, by packed blocks. -/
theorem segs_ok : W21.SegsGood PW100 segs tots := ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81,h82,trivial⟩
theorem chain : chainOK (-(57*PW100.H)) segs (57*PW100.H+1) = true := by decide +kernel
end W21.W100

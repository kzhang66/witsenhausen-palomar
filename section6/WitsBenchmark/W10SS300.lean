/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10Asm
public import WitsBenchmark.W10SS300_0_M
public import WitsBenchmark.W10SS300_16_M
public import WitsBenchmark.W10SS300_32_M
public import WitsBenchmark.W10SS300_48_M
public import WitsBenchmark.W10SS300_64_M
public import WitsBenchmark.W10SS300_80_M

@[expose] public section

namespace W21.S300
open W19 W19.Cube
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable def segs : List Seg := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85]
noncomputable def tots : List Total := [t0.tot pkS PS300,t1.tot pkS PS300,t2.tot pkS PS300,t3.tot pkS PS300,t4.tot pkS PS300,t5.tot pkS PS300,t6.tot pkS PS300,t7.tot pkS PS300,t8.tot pkS PS300,t9.tot pkS PS300,t10.tot pkS PS300,t11.tot pkS PS300,t12.tot pkS PS300,t13.tot pkS PS300,t14.tot pkS PS300,t15.tot pkS PS300,t16.tot pkS PS300,t17.tot pkS PS300,t18.tot pkS PS300,t19.tot pkS PS300,t20.tot pkS PS300,t21.tot pkS PS300,t22.tot pkS PS300,t23.tot pkS PS300,t24.tot pkS PS300,t25.tot pkS PS300,t26.tot pkS PS300,t27.tot pkS PS300,t28.tot pkS PS300,t29.tot pkS PS300,t30.tot pkS PS300,t31.tot pkS PS300,t32.tot pkS PS300,t33.tot pkS PS300,t34.tot pkS PS300,t35.tot pkS PS300,t36.tot pkS PS300,t37.tot pkS PS300,t38.tot pkS PS300,t39.tot pkS PS300,t40.tot pkS PS300,t41.tot pkS PS300,t42.tot pkS PS300,t43.tot pkS PS300,t44.tot pkS PS300,t45.tot pkS PS300,t46.tot pkS PS300,t47.tot pkS PS300,t48.tot pkS PS300,t49.tot pkS PS300,t50.tot pkS PS300,t51.tot pkS PS300,t52.tot pkS PS300,t53.tot pkS PS300,t54.tot pkS PS300,t55.tot pkS PS300,t56.tot pkS PS300,t57.tot pkS PS300,t58.tot pkS PS300,t59.tot pkS PS300,t60.tot pkS PS300,t61.tot pkS PS300,t62.tot pkS PS300,t63.tot pkS PS300,t64.tot pkS PS300,t65.tot pkS PS300,t66.tot pkS PS300,t67.tot pkS PS300,t68.tot pkS PS300,t69.tot pkS PS300,t70.tot pkS PS300,t71.tot pkS PS300,t72.tot pkS PS300,t73.tot pkS PS300,t74.tot pkS PS300,t75.tot pkS PS300,t76.tot pkS PS300,t77.tot pkS PS300,t78.tot pkS PS300,t79.tot pkS PS300,t80.tot pkS PS300,t81.tot pkS PS300,t82.tot pkS PS300,t83.tot pkS PS300,t84.tot pkS PS300,t85.tot pkS PS300]
/-- All rows of the window, by packed blocks. -/
theorem segs_ok : W21.SegsGood PS300 segs tots := ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81,h82,h83,h84,h85,trivial⟩
theorem chain : chainOK (-(57*PS300.H)) segs (57*PS300.H+1) = true := by decide +kernel
end W21.S300

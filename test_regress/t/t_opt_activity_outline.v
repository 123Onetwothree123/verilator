// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Clocked block with a large, sparse body. V3ActivityOutline should move the
// right-hand sides into an activity region block.

module t(output bit [31:0] sum);
  bit clk = 0;
  always #5 clk = ~clk;

  bit [5:0] cyc = 0;
  bit [31:0] r0 = 1;
  bit [31:0] r1 = 3;
  bit [31:0] r2 = 5;
  bit [31:0] r3 = 7;
  bit [31:0] r4 = 9;
  bit [31:0] r5 = 11;
  bit [31:0] r6 = 13;
  bit [31:0] r7 = 15;
  bit [31:0] r8 = 17;
  bit [31:0] r9 = 19;
  bit [31:0] r10 = 21;
  bit [31:0] r11 = 23;
  bit [31:0] r12 = 25;
  bit [31:0] r13 = 27;
  bit [31:0] r14 = 29;
  bit [31:0] r15 = 31;

  always @(posedge clk) begin
    cyc <= cyc + 6'd1;
    if (cyc == 6'd0) begin
      r0 <= r0 * 32'd3 + 32'd1;
      r1 <= r1 * 32'd5 + r0;
      r2 <= r2 * 32'd7 + r1;
      r3 <= r3 * 32'd3 + r2;
      r4 <= r4 * 32'd5 + r3;
      r5 <= r5 * 32'd7 + r4;
      r6 <= r6 * 32'd3 + r5;
      r7 <= r7 * 32'd5 + r6;
      r8 <= r8 * 32'd7 + r7;
      r9 <= r9 * 32'd3 + r8;
      r10 <= r10 * 32'd5 + r9;
      r11 <= r11 * 32'd7 + r10;
      r12 <= r12 * 32'd3 + r11;
      r13 <= r13 * 32'd5 + r12;
      r14 <= r14 * 32'd7 + r13;
      r15 <= r15 * 32'd3 + r14;
    end
  end

  assign sum = r0 ^ r1 ^ r2 ^ r3 ^ r4 ^ r5 ^ r6 ^ r7 ^ r8 ^ r9 ^ r10 ^ r11 ^ r12 ^ r13
               ^ r14 ^ r15 ^ {26'd0, cyc};

  initial begin
    repeat (4) @(posedge clk);
    repeat (256) @(posedge clk);
    $display("SUM %h", sum);
    $finish;
  end
endmodule

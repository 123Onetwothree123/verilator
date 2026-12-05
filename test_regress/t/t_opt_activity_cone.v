// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// A large combinational block fed only by a clocked register. The block should
// be marked as an activity region and gated by input shadows.

module t(output bit [31:0] sum);
  bit clk = 0;
  always #5 clk = ~clk;

  bit [5:0] cyc = 0;
  bit [31:0] r = 1;
  bit [31:0] c0, c1, c2, c3, c4, c5, c6, c7;
  bit [31:0] c8, c9, c10, c11, c12, c13, c14, c15;

  always_ff @(posedge clk) begin
    cyc <= cyc + 6'd1;
    if (cyc == 6'd0) r <= r * 32'd3 + 32'd1;
  end

  always_comb begin
    c0 = r ^ 32'h1234_5678;
    c1 = c0 + 32'd3;
    c2 = c1 * 32'd5;
    c3 = c2 ^ (r >> 3);
    c4 = c3 + 32'd11;
    c5 = c4 * 32'd7;
    c6 = c5 ^ (r << 5);
    c7 = c6 + 32'd13;
    c8 = c7 * 32'd3;
    c9 = c8 ^ (r >> 7);
    c10 = c9 + 32'd17;
    c11 = c10 * 32'd5;
    c12 = c11 ^ (r << 9);
    c13 = c12 + 32'd19;
    c14 = c13 * 32'd7;
    c15 = c14 ^ (r >> 11);
    sum = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7
        + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15;
  end

  initial begin
    repeat (4) @(posedge clk);
    repeat (256) @(posedge clk);
    $display("SUM %h", sum);
    $finish;
  end
endmodule

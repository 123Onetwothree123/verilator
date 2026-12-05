// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk,
    input [63:0] a,
    output reg [7:0] y
);

  reg [63:0] wide;

  always @(posedge clk) begin
    wide <= a;
  end

  always @* begin
    y = wide[7:0];
  end

endmodule

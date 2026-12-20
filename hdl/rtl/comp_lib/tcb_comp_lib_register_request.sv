////////////////////////////////////////////////////////////////////////////////
// TCB-Lite (Tightly Coupled Bus) library register slice for request path
////////////////////////////////////////////////////////////////////////////////
// Copyright 2022 Iztok Jeras
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
////////////////////////////////////////////////////////////////////////////////

module tcb_comp_lib_register_request #(
    // TCB-Lite parameters
    parameter  int unsigned DLY = 1,
    parameter  bit          MOD = 1,
    parameter  int unsigned ADR = 32,
    parameter  int unsigned DAT = 32,
    localparam int unsigned BYT = DAT/8,
    localparam int unsigned OFF = $clog2(BYT),
    localparam int unsigned SIZ = $clog2(OFF+1),
    // optimizations
    parameter string OPT = "COMPLEXITY"  // optimization for "POWER" or "COMPLEXITY"
)(
    // system signals
    input  logic           clk,
    input  logic           rst,
    // TCB-Lite subordinate interfaces
    input  logic           sub_req_vld,
    output logic           sub_req_rdy,
    input  logic           sub_req_lck,
    input  logic           sub_req_wen,
    input  logic           sub_req_ren,
    input  logic [ADR-1:0] sub_req_adr,
    input  logic [SIZ-1:0] sub_req_siz,
    input  logic [BYT-1:0] sub_req_byt,
    input  logic [DAT-1:0] sub_req_wdt,
    output logic [DAT-1:0] sub_rsp_rdt,
    output logic           sub_rsp_err,
    // TCB-Lite manager interface
    output logic           man_req_vld,
    input  logic           man_req_rdy,
    output logic           man_req_lck,
    output logic           man_req_wen,
    output logic           man_req_ren,
    output logic [ADR-1:0] man_req_adr,
    output logic [SIZ-1:0] man_req_siz,
    output logic [BYT-1:0] man_req_byt,
    output logic [DAT-1:0] man_req_wdt,
    input  logic [DAT-1:0] man_rsp_rdt,
    input  logic           man_rsp_err
);

////////////////////////////////////////////////////////////////////////////////
// register request path
////////////////////////////////////////////////////////////////////////////////

    // TCB transfer
    logic sub_req_trn;

    assign sub_req_trn = sub_req_vld & sub_req_rdy;

    // handshake
    always_ff @(posedge clk, posedge rst)
    if (rst) begin
        man_req_vld <= 1'b0;
    end else begin
        if (sub_req_rdy) begin
            man_req_vld <= sub_req_vld;
        end
    end

    // request
    always_ff @(posedge clk)
    if (sub_req_trn) begin
        man_req_lck <= sub_req_lck;
        man_req_wen <= sub_req_wen;
        man_req_ren <= sub_req_ren;
        man_req_adr <= sub_req_adr;
        man_req_siz <= sub_req_siz;
        man_req_byt <= sub_req_byt;
//      man_req_wdt <= sub_req_wdt;
    end

    generate
    case (OPT)
        "POWER": begin
            case (MOD)
                // logarithmic size
                1'b0: begin: byt
                    // write data
                    for (genvar i=0; i<BYT; i++) begin: wdt
                        always_ff @(posedge clk)
                        if (sub_req_trn & sub_req_wen) begin
                            if (i < (1<<sub_req_siz)) begin
                                man_req_wdt[i*8+:8] <= sub_req_wdt[i*8+:8];
                            end
                        end
                    end: wdt
                end: byt
                // byte enable
                1'b1: begin: byt
                    // write data
                    for (genvar i=0; i<BYT; i++) begin: wdt
                        always_ff @(posedge clk)
                        if (sub_req_trn & sub_req_wen) begin
                            if (sub_req_byt[i]) begin
                                man_req_wdt[i*8+:8] <= sub_req_wdt[i*8+:8];
                            end
                        end
                    end: wdt
                end: byt
            endcase
        end
        "COMPLEXITY": begin
            always_ff @(posedge clk)
            if (sub_req_trn & sub_req_wen) begin
                man_req_wdt <= sub_req_wdt;
            end
        end
    endcase
    endgenerate

    // response
    assign sub_rsp_rdt = man_rsp_rdt;
    assign sub_rsp_err = man_rsp_err;

    // handshake (valid is checked to avoid pipeline bubbles)
    assign sub_req_rdy = man_req_rdy | ~man_req_vld;

endmodule: tcb_comp_lib_register_request

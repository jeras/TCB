////////////////////////////////////////////////////////////////////////////////
// TCB-Lite (Tightly Coupled Bus) library register slice for response path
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

module tcb_comp_lib_register_response #(
    // TCB-Lite parameters
    parameter  int unsigned DLY = 1,
    parameter  bit          MOD = 1,
    parameter  int unsigned ADR = 32,
    parameter  int unsigned DAT = 32,
    localparam int unsigned BYT = DAT/8,
    localparam int unsigned OFF = $clog2(BYT),
    localparam int unsigned SIZ = $clog2(OFF+1),
    // optimizations
    parameter string OPT = "POWER"  // optimization for "POWER" or "COMPLEXITY"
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
// register response path
////////////////////////////////////////////////////////////////////////////////

    // handshake
    assign man_req_vld = sub_req_vld;

    // request
    assign man_req_lck = sub_req_lck;
    assign man_req_wen = sub_req_wen;
    assign man_req_ren = sub_req_ren;
    assign man_req_adr = sub_req_adr;
    assign man_req_siz = sub_req_siz;
    assign man_req_byt = sub_req_byt;
    assign man_req_wdt = sub_req_wdt;

    // response (data)
    generate
    case (OPT)
        "POWER": begin
            case (MOD)
                1'b0: begin: byt
                    // read data (logarithmic size)
                    for (genvar i=0; i<BYT; i++) begin: rdt
                        always_ff @(posedge clk)
                        if (man.trn_dly[DLY] & sub_req_ren) begin
                            if (i < (1<<sub_req_siz)) begin
                                sub_rsp_rdt[i*8+:8] <= man_rsp_rdt[i*8+:8];
                            end
                        end
                    end: rdt
                end: byt
                1'b1: begin: byt
                    // read data (byte enable)
                    for (genvar i=0; i<BYT; i++) begin: rdt
                        always_ff @(posedge clk)
                        if (man.trn_dly[DLY] & sub_req_ren) begin
                            if (sub_req_byt[i]) begin
                                sub_rsp_rdt[i*8+:8] <= man_rsp_rdt[i*8+:8];
                            end
                        end
                    end: rdt
                end: byt
            endcase
        end
        "COMPLEXITY": begin
            always_ff @(posedge clk)
            if (man.trn_dly[DLY] & ~sub_req_wen) begin
                sub_rsp_rdt <= man_rsp_rdt;
            end
        end
    endcase
    endgenerate

    // response (error)
    always_ff @(posedge clk)
    begin
        if (man.trn_dly[DLY]) begin
            sub_rsp_err <= man_rsp_err;
        end
    end

    // handshake
    assign sub_req_rdy = man_req_rdy;

endmodule: tcb_comp_lib_register_response

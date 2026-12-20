////////////////////////////////////////////////////////////////////////////////
// TCB-Lite (Tightly Coupled Bus) library demultiplexer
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

module tcb_comp_lib_demultiplexer #(
    // TCB-Lite parameters
    parameter  int unsigned DLY = 1,
    parameter  int unsigned ADR = 32,
    parameter  int unsigned DAT = 32,
    localparam int unsigned BYT = DAT/8,
    localparam int unsigned OFF = $clog2(BYT),
    localparam int unsigned SIZ = $clog2(OFF+1),
    // interconnect parameters (manager interface number and logarithm)
    parameter  int unsigned IFN = 2,
    localparam int unsigned IFL = $clog2(IFN)
)(
    // system signals
    input  logic               clk,
    input  logic               rst,
    // control
    input  logic [IFL    -1:0] sel,  // select
    // TCB-Lite subordinate interface
    input  logic               sub_req_vld,
    output logic               sub_req_rdy,
    input  logic               sub_req_lck,
    input  logic               sub_req_wen,
    input  logic               sub_req_ren,
    input  logic     [ADR-1:0] sub_req_adr,
    input  logic     [SIZ-1:0] sub_req_siz,
    input  logic     [BYT-1:0] sub_req_byt,
    input  logic     [DAT-1:0] sub_req_wdt,
    output logic     [DAT-1:0] sub_rsp_rdt,
    output logic               sub_rsp_err,
    // TCB-Lite manager interfaces
    output logic [IFN    -1:0] man_req_vld,
    input  logic [IFN    -1:0] man_req_rdy,
    output logic [IFN    -1:0] man_req_lck,
    output logic [IFN    -1:0] man_req_wen,
    output logic [IFN    -1:0] man_req_ren,
    output logic [IFN*ADR-1:0] man_req_adr,
    output logic [IFN*SIZ-1:0] man_req_siz,
    output logic [IFN*BYT-1:0] man_req_byt,
    output logic [IFN*DAT-1:0] man_req_wdt,
    input  logic [IFN*DAT-1:0] man_rsp_rdt,
    input  logic [IFN    -1:0] man_rsp_err
);

////////////////////////////////////////////////////////////////////////////////
// local signals
////////////////////////////////////////////////////////////////////////////////

    // TCB transfer
    logic           sub_req_trn;

    // demultiplexer signals
    logic [IFL-1:0] req_sel;
    logic [IFL-1:0] rsp_sel;

    // response
    logic [DAT-1:0] rdt [IFN-1:0];  // read data
    logic           err [IFN-1:0];  // bus error

    // handshake
    logic rdy [IFN-1:0];

////////////////////////////////////////////////////////////////////////////////
// control
////////////////////////////////////////////////////////////////////////////////

    assign sub_req_trn = sub_req_vld & sub_req_rdy;

    // TODO: this code only works with DLY=1

    // request select
    assign req_sel = sel;

    // response select
    generate
    if (DLY == 0) begin
        assign rsp_sel = req_sel;
    end
    else if (DLY == 1) begin
        always_ff @(posedge clk, posedge rst)
        if (rst) begin
            rsp_sel <= '0;
        end else if (sub_req_trn) begin
            rsp_sel <= req_sel;
        end
    end
    endgenerate

////////////////////////////////////////////////////////////////////////////////
// request
////////////////////////////////////////////////////////////////////////////////

    // replicate request signals
    generate
    for (genvar i=0; i<IFN; i++) begin: gen_req
        // handshake
        assign man_req_vld[i] = (req_sel == i) ? sub_req_vld : 1'b0;
        // request
        assign man_req_lck[i         ] = (req_sel == i[IFL-1:0]) ? sub_req_lck : 'x;
        assign man_req_wen[i         ] = (req_sel == i[IFL-1:0]) ? sub_req_wen : 'x;
        assign man_req_ren[i         ] = (req_sel == i[IFL-1:0]) ? sub_req_ren : 'x;
        assign man_req_adr[i*ADR+:ADR] = (req_sel == i[IFL-1:0]) ? sub_req_adr : 'x;
        assign man_req_siz[i*SIZ+:SIZ] = (req_sel == i[IFL-1:0]) ? sub_req_siz : 'x;
        assign man_req_byt[i*BYT+:BYT] = (req_sel == i[IFL-1:0]) ? sub_req_byt : 'x;
        assign man_req_wdt[i*DAT+:DAT] = (req_sel == i[IFL-1:0]) ? sub_req_wdt : 'x;
    end: gen_req
    endgenerate

////////////////////////////////////////////////////////////////////////////////
// response
////////////////////////////////////////////////////////////////////////////////

    // organize response signals into indexable array
    // since a dynamic index can't be used on an array of interfaces
    generate
    for (genvar i=0; i<IFN; i++) begin: gen_rsp
        // response
        assign rdt[i] = man_rsp_rdt[i*DAT+:DAT];
        assign err[i] = man_rsp_err[i         ];
        // handshake
        assign rdy[i] = man_req_rdy[i         ];
    end: gen_rsp
    endgenerate

    // response multiplexer
    assign sub_rsp_rdt = rdt[rsp_sel];
    assign sub_rsp_err = err[rsp_sel];

    // handshake multiplexer
    assign sub_req_rdy = rdy[req_sel];

endmodule: tcb_comp_lib_demultiplexer

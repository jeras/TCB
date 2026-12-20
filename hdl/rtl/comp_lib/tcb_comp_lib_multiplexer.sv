////////////////////////////////////////////////////////////////////////////////
// TCB-Lite (Tightly Coupled Bus) library multiplexer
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

module tcb_comp_lib_multiplexer #(
    // TCB-Lite parameters
    parameter  int unsigned DLY = 1,
    parameter  int unsigned ADR = 32,
    parameter  int unsigned DAT = 32,
    localparam int unsigned BYT = DAT/8,
    localparam int unsigned OFF = $clog2(BYT),
    localparam int unsigned SIZ = $clog2(OFF+1),
    // interconnect parameters (subordinate interface number and logarithm)
    parameter  int unsigned IFN = 2,
    localparam int unsigned IFL = $clog2(IFN)
)(
    // system signals
    input  logic               clk,
    input  logic               rst,
    // control
    input  logic [IFL    -1:0] sel,  // select
    // TCB-Lite subordinate interfaces
    input  logic [IFN    -1:0] sub_req_vld,
    output logic [IFN    -1:0] sub_req_rdy,
    input  logic [IFN    -1:0] sub_req_lck,
    input  logic [IFN    -1:0] sub_req_wen,
    input  logic [IFN    -1:0] sub_req_ren,
    input  logic [IFN*ADR-1:0] sub_req_adr,
    input  logic [IFN*SIZ-1:0] sub_req_siz,
    input  logic [IFN*BYT-1:0] sub_req_byt,
    input  logic [IFN*DAT-1:0] sub_req_wdt,
    output logic [IFN*DAT-1:0] sub_rsp_rdt,
    output logic [IFN    -1:0] sub_rsp_err,
    // TCB-Lite manager interface
    output logic               man_req_vld,
    input  logic               man_req_rdy,
    output logic               man_req_lck,
    output logic               man_req_wen,
    output logic               man_req_ren,
    output logic     [ADR-1:0] man_req_adr,
    output logic     [SIZ-1:0] man_req_siz,
    output logic     [BYT-1:0] man_req_byt,
    output logic     [DAT-1:0] man_req_wdt,
    input  logic     [DAT-1:0] man_rsp_rdt,
    input  logic               man_rsp_err
);

////////////////////////////////////////////////////////////////////////////////
// local signals
////////////////////////////////////////////////////////////////////////////////

    // TCB transfer
    logic           man_req_trn;

    // multiplexer select
    logic [IFL-1:0] sub_sel;
    logic [IFL-1:0] man_sel;

    // handshake
    logic vld [IFN-1:0];

    // request
    logic           lck [IFN-1:0];
    logic           wen [IFN-1:0];
    logic           ren [IFN-1:0];
    logic [ADR-1:0] adr [IFN-1:0];
    logic [SIZ-1:0] siz [IFN-1:0];
    logic [BYT-1:0] byt [IFN-1:0];
    logic [DAT-1:0] wdt [IFN-1:0];

////////////////////////////////////////////////////////////////////////////////
// control
////////////////////////////////////////////////////////////////////////////////

    // TCB transfer
    assign man_req_trn = man_req_vld & man_req_rdy;

    // subordinate (request) select
    assign sub_sel = sel;

    // multiplexer select
    always_ff @(posedge clk, posedge rst)
    if (rst) begin
        man_sel <= '0;
    end else if (man_req_trn) begin
        man_sel <= sub_sel;
    end

////////////////////////////////////////////////////////////////////////////////
// request
////////////////////////////////////////////////////////////////////////////////

    // organize request signals into indexable array
    // since a dynamix index can't be used on an array of interfaces
    generate
    for (genvar i=0; i<IFN; i++) begin: gen_req
        // handshake
        assign vld[i] = sub_req_vld[i         ];
        // request
        assign lck[i] = sub_req_lck[i         ];
        assign wen[i] = sub_req_wen[i         ];
        assign ren[i] = sub_req_ren[i         ];
        assign adr[i] = sub_req_adr[i*ADR+:ADR];
        assign siz[i] = sub_req_siz[i*SIZ+:SIZ];
        assign byt[i] = sub_req_byt[i*BYT+:BYT];
        assign wdt[i] = sub_req_wdt[i*DAT+:DAT];
    end: gen_req
    endgenerate

    // handshake multiplexer
    assign man_req_vld = vld[sub_sel];
    // request multiplexer
    assign man_req_lck = lck[sub_sel];
    assign man_req_wen = wen[sub_sel];
    assign man_req_ren = ren[sub_sel];
    assign man_req_adr = adr[sub_sel];
    assign man_req_siz = siz[sub_sel];
    assign man_req_byt = byt[sub_sel];
    assign man_req_wdt = wdt[sub_sel];

////////////////////////////////////////////////////////////////////////////////
// response
////////////////////////////////////////////////////////////////////////////////

    // replicate response signals
    generate
    for (genvar i=0; i<IFN; i++) begin: gen_rsp
        // response
        assign sub_rsp_rdt[i*DAT+:DAT] = (man_sel == i[IFL-1:0]) ? man_rsp_rdt : 'x;
        assign sub_rsp_err[i         ] = (man_sel == i[IFL-1:0]) ? man_rsp_err : 'x;
        // handshake
        assign sub_req_rdy[i         ] = (sub_sel == i[IFL-1:0]) ? man_req_rdy : '0;
    end: gen_rsp
    endgenerate

endmodule: tcb_comp_lib_multiplexer

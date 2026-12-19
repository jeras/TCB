////////////////////////////////////////////////////////////////////////////////
// TCB-Lite (Tightly Coupled Bus) library priority/round-robin arbiter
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

module tcb_comp_lib_arbiter #(
    // TCB-Lite parameters
    parameter  int unsigned DLY = 1,
    parameter  int unsigned ADR = 32,
    parameter  int unsigned DAT = 32,
    localparam int unsigned BYT = DAT/8,
    localparam int unsigned OFF = $clog2(BYT),
    localparam int unsigned SIZ = $clog2(OFF+1),
    // arbitration priority mode
    parameter  string       MOD = "FX",  // "FX" - fixed priority, "RR" - round robin (TODO)
    // interconnect parameters (manager interface number and logarithm)
    parameter  int unsigned IFN = 2,
    localparam int unsigned IFL = $clog2(IFN),
    // interface priorities (lower number is higher priority)
    parameter  bit unsigned [IFN*IFL-1:0] PRI = {IFN{{IFL{1'bx}}}}
)(
    // system signals
    input  logic               clk,
    input  logic               rst,
    // TCB-Lite monitor interfaces
    input  logic [IFN    -1:0] mon_req_vld,
    output logic [IFN    -1:0] mon_req_rdy,
    input  logic [IFN    -1:0] mon_req_lck,
    input  logic [IFN    -1:0] mon_req_wen,
    input  logic [IFN*ADR-1:0] mon_req_adr,
    input  logic [IFN*SIZ-1:0] mon_req_siz,
    input  logic [IFN*BYT-1:0] mon_req_byt,
    input  logic [IFN*DAT-1:0] mon_req_wdt,
    output logic [IFN*DAT-1:0] mon_rsp_rdt,
    output logic [IFN    -1:0] mon_rsp_err,
    // control
    output logic [    IFL-1:0] sel  // select
);

////////////////////////////////////////////////////////////////////////////////
// local signals
////////////////////////////////////////////////////////////////////////////////

    // interface signal copies which can be indexed
    logic [IFN    -1:0] tcb_vld;  // valid
    logic [IFN    -1:0] tcb_trn;  // transfer
    logic [IFN    -1:0] tcb_lck;  // lock
    // select signal
    logic [    IFL-1:0] sel_cmb;  // combinational
    logic [    IFL-1:0] sel_reg;  // registered
    logic               sel_lck;  // locked

    // extract valid and transfer from TCB interfaces
    generate
    for (genvar i=0; i<IFN; i++) begin: map
        assign tcb_vld[i] = mon_req_vld[i];
        assign tcb_trn[i] = mon_req_vld[i] & mon_req_rdy[i];
        assign tcb_lck[i] = mon_req_lck[i];
    end: map
    endgenerate

////////////////////////////////////////////////////////////////////////////////
// fixed priority arbiter
////////////////////////////////////////////////////////////////////////////////

    typedef logic [IFN-1:0] select_t;

    // priority reorder
    function automatic select_t reorder (
        input logic        [IFN    -1:0] val,  // input
        input bit unsigned [IFN*IFL-1:0] ord   // order
    );
        for (int unsigned i=0; i<IFN; i++) begin
            reorder[i] = val[ord[i]*IFL+:IFL];
        end
    endfunction: reorder

    // priority encode
    function automatic logic [IFL-1:0] encode (
        input select_t val
    );
        encode = 'x;  // optimization of undefined encodings
        for (int i=IFN; i>=0; i--) begin
            if (val[i])  encode = i[IFL-1:0];
        end
    endfunction: encode

    // combinational select
    assign sel_cmb = PRI[encode(reorder(tcb_vld, PRI))*IFL+:IFL];

    // locking
    always_ff @(posedge clk, posedge rst)
    if (rst) begin
        sel_lck <= 1'b0;
    end else begin
        if (tcb_trn[sel_cmb]) begin
            sel_lck <= tcb_lck[sel_cmb];
        end
    end

    // registered select
    always_ff @(posedge clk)
    if (tcb_trn[sel_cmb] & tcb_lck[sel_cmb]) begin
        sel_reg <= sel_cmb;
    end

    // multiplexer between combinational and registered priority
    assign sel = sel_lck ? sel_reg : sel_cmb;

endmodule: tcb_comp_lib_arbiter

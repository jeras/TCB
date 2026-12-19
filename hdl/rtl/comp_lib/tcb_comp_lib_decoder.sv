////////////////////////////////////////////////////////////////////////////////
// TCB-Lite (Tightly Coupled Bus) library decoder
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

module tcb_comp_lib_decoder #(
    // TCB-Lite parameters
    parameter  int unsigned ADR = 32,  // address width
    parameter  int unsigned DAT = 32,  // data width
    localparam int unsigned BYT = DAT/8,          // byte enable width
    localparam int unsigned OFF = $clog2(BYT),    // address offset size
    localparam int unsigned SIZ = $clog2(OFF+1),  // logarithmic size width
    // interconnect parameters (subordinate interface number and logarithm)
    parameter  int unsigned IFN = 2,
    localparam int unsigned IFL = $clog2(IFN),
    // decoder address and mask array
    parameter  logic [IFN*ADR-1:0] DAM = {IFN{{ADR{1'bx}}}}
)(
    // TCB-Lite monitor interface
    input  logic           mon_req_vld,  // request handshake valid
    output logic           mon_req_rdy,  // request handshake ready
    input  logic           mon_req_lck,  // arbitration lock
    input  logic           mon_req_wen,  // write enable
    input  logic [ADR-1:0] mon_req_adr,  // address
    input  logic [SIZ-1:0] mon_req_siz,  // transfer size
    input  logic [BYT-1:0] mon_req_byt,  // byte enable
    input  logic [DAT-1:0] mon_req_wdt,  // write data
    // control
    output logic [IFL-1:0] sel,  // decoder select
    output logic           err   // decoder error (no matches)
);

////////////////////////////////////////////////////////////////////////////////
// local signals
////////////////////////////////////////////////////////////////////////////////

    logic [ADR-1:0] adr;

    // extract address from TCB
    assign adr = mon_req_adr;

////////////////////////////////////////////////////////////////////////////////
// decoder
////////////////////////////////////////////////////////////////////////////////

    // match
    logic [IFN-1:0] mch;

    // match
    generate
        for (genvar i=0; i<IFN; i++) begin
            assign mch[i] = adr ==? DAM[i*ADR+:ADR];
        end
    endgenerate

    // encode (convert from one-hot to binary encoding)
    function logic [IFL-1:0] encode (
        input logic [IFN-1:0] val
    );
        encode = '0;
        for (int i=0; i<IFN; i++) begin
            encode |= val[i] ? i[IFL-1:0] : '0;
        end
    endfunction: encode

    // address decoder
    assign sel = encode(mch);  // decoder select
    assign err =      ~|mch;   // decoder error

endmodule: tcb_comp_lib_decoder

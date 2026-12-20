////////////////////////////////////////////////////////////////////////////////
// TCB lite (Tightly Coupled Bus) library log. size to byte enable mode conversion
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

module tcb_comp_lib_logsize2byteena #(
    // TCB-Lite parameters
    parameter  int unsigned DLY = 1,
    parameter  int unsigned ADR = 32,
    parameter  int unsigned DAT = 32,
    localparam int unsigned BYT = DAT/8,
    localparam int unsigned OFF = $clog2(BYT),
    localparam int unsigned SIZ = $clog2(OFF+1),
    // interconnect parameters
    parameter  bit ALIGNED = 1'b1
)(
    // system signals
    input  logic           clk,
    input  logic           rst,
    // TCB-Lite subordinate interface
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
// local signals
////////////////////////////////////////////////////////////////////////////////

    // TCB transfer
    logic sub_req_trn;

////////////////////////////////////////////////////////////////////////////////
// request
////////////////////////////////////////////////////////////////////////////////

    // handshake
    assign man_req_vld = sub_req_vld;

    // request
    assign man_req_lck = sub_req_lck;
    assign man_req_wen = sub_req_wen;
    assign man_req_ren = sub_req_ren;
    assign man_req_adr = sub_req_adr;
    assign man_req_siz = sub_req_siz;

////////////////////////////////////////////////////////////////////////////////
// local signals
////////////////////////////////////////////////////////////////////////////////

    // request/response
    logic           req_ndn, rsp_ndn;  // endianness
    logic [OFF-1:0] req_off, rsp_off;  // address offset
    logic [SIZ-1:0] req_siz, rsp_siz;  // logarithmic size

    // manager/subordinate read/write data
    logic [BYT-1:0][8-1:0] sub_wdt, man_wdt;
    logic [BYT-1:0][8-1:0] sub_rdt, man_rdt;

    // prefix OR operation
    function automatic [OFF-1:0] prefix_or (
        input logic [OFF-1:0] val
    );
        prefix_or[OFF-1] = val[OFF-1];
        for (int unsigned i=OFF-1; i>0; i--) begin
            prefix_or[i-1] = prefix_or[i] | val[i-1];
        end
    endfunction: prefix_or

    // request/response logarithmic size, address offset
    assign req_siz = sub_req_siz;
    assign req_off = sub_req_adr[OFF-1:0];

    // request/response logarithmic size, address offset
    generate
    case (DLY)
        0: begin
            assign rsp_siz = sub_req_siz;
            assign rsp_off = sub_req_adr[OFF-1:0];
        end
        1: begin
            always_ff @(posedge clk)
            if (sub_req_trn) begin
                rsp_siz <= sub_req_siz;
                rsp_off <= sub_req_adr[OFF-1:0];
            end
        end
    endcase
    endgenerate

////////////////////////////////////////////////////////////////////////////////
// multiplexers
////////////////////////////////////////////////////////////////////////////////

    // local data signals
    assign sub_wdt = sub_req_wdt;
    assign man_rdt = man_rsp_rdt;

    generate
    if (ALIGNED == 1'b1) begin: aligned

        // offset mask
        logic [OFF-1:0] req_msk;

        // offset mask
        for (genvar i=0; i<OFF; i++) begin
            assign req_msk[i] = (i >= req_siz);
        end

        // byte enable
        for (genvar i=0; i<BYT; i++) begin
            assign man_req_byt[i] = (req_off & req_msk) == (i[OFF-1:0] & req_msk);
        end

        // write access
        for (genvar i=0; i<BYT; i++) begin
            assign man_wdt[i] = sub_wdt[i[OFF-1:0] & ~req_msk];
        end

        // read access
        for (genvar i=0; i<BYT; i++) begin
            assign sub_rdt[i] = man_rdt[(~prefix_or(i[OFF-1:0]) & rsp_off) | i[OFF-1:0]];
        end

    end: aligned
    else begin: unaligned

        // byte enable
        logic [BYT-1:0] sub_req_ben;

        // logarithmic size mode (subordinate interface) byte enable
        for (genvar i=0; i<BYT; i++) begin: logsize2byteena
            assign sub_req_ben[i] = (i < (1<<req_siz)) ? 1'b1 : 1'b0;
        end: logsize2byteena

        // byte enable
        for (genvar i=0; i<BYT; i++) begin: ben
            assign man_req_byt[i] = sub_req_ben[(i-integer'(req_off)) % BYT];
        end: ben

        // write data
        for (genvar i=0; i<BYT; i++) begin: wdt
            always_comb
            unique case (req_ndn)
                1'b0   :  man_wdt[i] = sub_wdt[(               i-integer'(req_off)) % BYT];
                1'b1   :  man_wdt[i] = sub_wdt[((1<<req_siz)-1-i+integer'(req_off)) % BYT];
                default:  man_wdt[i] = 8'hxx;
            endcase
        end: wdt

        // read data
        for (genvar i=0; i<BYT; i++) begin: rdt
            always_comb
            unique case (rsp_ndn)
                1'b0   :  sub_rdt[i] = man_rdt[(               i+integer'(rsp_off)) % BYT];
                1'b1   :  sub_rdt[i] = man_rdt[((1<<req_siz)-1-i+integer'(rsp_off)) % BYT];
                default:  sub_rdt[i] = 8'hxx;
            endcase
        end: rdt

    end: unaligned
    endgenerate

    // local data signals
    assign sub_rsp_rdt = sub_rdt;
    assign man_req_wdt = man_wdt;

////////////////////////////////////////////////////////////////////////////////
// response
////////////////////////////////////////////////////////////////////////////////

    // response status/error
    assign sub_rsp_err = man_rsp_err;

    // handshake
    assign sub_req_rdy = man_req_rdy;
    assign sub_req_trn = sub_req_vld & sub_req_rdy;

endmodule: tcb_comp_lib_logsize2byteena

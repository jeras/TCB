////////////////////////////////////////////////////////////////////////////////
// TCB-Lite (Tightly Coupled Bus) library error subordinate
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

module tcb_comp_lib_error #(
    // TCB-Lite parameters
    parameter  int unsigned DLY = 1,
    parameter  int unsigned ADR = 32,
    parameter  int unsigned DAT = 32,
    localparam int unsigned BYT = DAT/8,
    localparam int unsigned OFF = $clog2(BYT),
    localparam int unsigned SIZ = $clog2(OFF+1)
)(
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
    output logic           sub_rsp_err
);

////////////////////////////////////////////////////////////////////////////////
// TCB access
////////////////////////////////////////////////////////////////////////////////

    // response is immediate
    assign sub_rsp_rdy = 1'b1;

    // read data is don't care
    assign sub_rsp_rdt = 'x;

    // the response status is always an error
    assign sub_rsp_err = 1'b1;

endmodule: tcb_comp_lib_error

////////////////////////////////////////////////////////////////////////////////
// TCB-Lite interface peripheral: GPIO controller
//
// NOTE: In case this module is connected to asynchronous signals,
//       the input signals `gpio_i` require a CDC synchronizer.
//       By default a 2 FF synchronizer is implemented by the SYS_CDC parameter.
////////////////////////////////////////////////////////////////////////////////
// Copyright 2023 Iztok Jeras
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

module tcb_comp_dev_gpio #(
    // TCB-Lite parameters
    parameter  int unsigned DLY = 1,
    parameter  int unsigned ADR = 32,
    parameter  int unsigned DAT = 32,
    localparam int unsigned BYT = DAT/8,
    localparam int unsigned OFF = $clog2(BYT),
    localparam int unsigned SIZ = $clog2(OFF+1),
    // GPIO parameters
    parameter  int unsigned GPIO_DAT = 32,  // GPIO data width
    parameter  int unsigned GPIO_CDC =  2,  // implement clock domain crossing stages (0 - bypass)
    // optional implementation configuration
    parameter  bit                SYS_IEN =   '0,  // input enable implementation
    parameter  bit [GPIO_DAT-1:0] SYS_IRQ =   '1,  // interrupt request implementation mask
    parameter  bit                SYS_MIN = 1'b0,  // minimalistic response implementation (configuration is write only)
    // register reset default values and write masks
    parameter  int unsigned      REG_DAT = 32,
    parameter  bit [REG_DAT-1:0] REG_RST [0:4-1] = '{default: '0},
    parameter  bit [REG_DAT-1:0] REG_MSK [0:4-1] = '{default: '1}
    // NOTE 1: if none of the interrupts are enabled, the controller has a smaller address space
)(
    // GPIO signals
    output logic [GPIO_DAT-1:0] gpio_o,
    output logic [GPIO_DAT-1:0] gpio_e,
    input  logic [GPIO_DAT-1:0] gpio_i,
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
    // IRQ interface
    output logic           irq
);

////////////////////////////////////////////////////////////////////////////////
// GPIO instance
////////////////////////////////////////////////////////////////////////////////

    logic         sys_req_trn;
    logic [3-1:0] sys_req_adr;

    assign sys_req_trn = sub_req_vld & sub_req_rdy;

    // check whether at least one GPIO pin has enabled interrupt support
    generate
    if (~|SYS_IRQ) begin
        assign sys_req_adr =        sub_req_adr[OFF+:3];
    end else begin
        assign sys_req_adr = {1'b0, sub_req_adr[OFF+:2]};
    end
    endgenerate

    // TCB variant independent instance
    tcb_dev_gpio #(
        // GPIO parameters
        .GPIO_DAT (GPIO_DAT),
        .GPIO_CDC (GPIO_CDC),
        // system interface parameters
        .SYS_DAT  (DAT),
        // optional implementation configuration
        .SYS_IEN  (SYS_IEN),
        .SYS_IRQ  (SYS_IRQ),
        .SYS_MIN  (SYS_MIN)
    ) gpio (
        // GPIO signals
        .gpio_o   (gpio_o),
        .gpio_e   (gpio_e),
        .gpio_i   (gpio_i),
        // system signals
        .clk      (clk),
        .rst      (rst),
        // system write interface
        .sys_wen  (sys_req_trn & sub_req_wen),
        .sys_wad  (sys_req_adr),
        .sys_wdt  (sub_req_wdt),
        // system read interface
        .sys_ren  (sys_req_trn & sub_req_ren),
        .sys_rad  (sys_req_adr),
        .sys_rdt  (sub_rsp_rdt),
        // interrupt request interface
        .irq      (irq)
    );

    // TCB status response
    assign sub_rsp_err = 1'b0;

    // TCB backpressure
    assign sub_req_rdy = 1'b1;

endmodule: tcb_comp_dev_gpio

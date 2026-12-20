////////////////////////////////////////////////////////////////////////////////
// TCB-Lite interface peripheral: UART controller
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

module tcb_comp_dev_uart #(
    // TCB-Lite parameters
    parameter  int unsigned DLY = 1,
    parameter  int unsigned ADR = 32,
    parameter  int unsigned DAT = 32,
    localparam int unsigned BYT = DAT/8,
    localparam int unsigned OFF = $clog2(BYT),
    localparam int unsigned SIZ = $clog2(OFF+1),
    // UART parameters
    parameter  int unsigned UART_BDR = 8,  // baudrate number width
    parameter  int unsigned UART_DAT = 8,  // shifter data width
//    parameter string PARITY   = "NONE",         // parity type "EVEN", "ODD", "NONE"
//    parameter int    STOPSIZE = 1,              // number of stop bits
    // FIFO parameters
    parameter  int unsigned FIFO_SIZ = 32,             // size
    localparam int unsigned FIFO_ADR = $clog2(FIFO_SIZ),     // address width
    localparam int unsigned FIFO_CNT = $clog2(FIFO_SIZ+1),   // counter width
    // configuration register parameters (write enable, reset value)
    parameter  bit CFG_TX_BDR_WEN = 1'b1, parameter  logic [UART_BDR-1:0] CFG_TX_BDR_RST = '0,  // TX baudrate
    parameter  bit CFG_TX_IRQ_WEN = 1'b1, parameter  logic [FIFO_CNT-1:0] CFG_TX_IRQ_RST = '0,  // TX interrupt level
    parameter  bit CFG_RX_BDR_WEN = 1'b1, parameter  logic [UART_BDR-1:0] CFG_RX_BDR_RST = '0,  // RX baudrate
    parameter  bit CFG_RX_SMP_WEN = 1'b1, parameter  logic [UART_BDR-1:0] CFG_RX_SMP_RST = '0,  // RX sample
    parameter  bit CFG_RX_IRQ_WEN = 1'b1, parameter  logic [FIFO_CNT-1:0] CFG_RX_IRQ_RST = '0,  // RX interrupt level
    // TCB parameters
    parameter  bit          SYS_MIN = 1'b0   // minimalistic response implementation
)(
    // UART
    input  logic uart_rxd,  // receive
    output logic uart_txd,  // transmit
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
    // interrupts
    output logic           irq_tx,    // TX FIFO load is below limit
    output logic           irq_rx     // RX FIFO load is above limit
);

////////////////////////////////////////////////////////////////////////////////
// GPIO instance
////////////////////////////////////////////////////////////////////////////////

    logic         sys_req_trn;
    logic [4-1:0] sys_req_adr;

    assign sys_req_trn = sub_req_vld & sub_req_rdy;
    assign sys_req_adr = sub_req_adr[OFF+:4];

    // TCB variant independent instance
    tcb_dev_uart #(
        // UART parameters
        .UART_BDR  (UART_BDR),
        .UART_DAT  (UART_DAT),
    //  .PARITY
    //  .STOPSIZE
        // FIFO parameters
        .FIFO_SIZ  (FIFO_SIZ),
        // configuration register parameters (write enable, reset value)
        .CFG_TX_BDR_WEN (CFG_TX_BDR_WEN),  .CFG_TX_BDR_RST (CFG_TX_BDR_RST),
        .CFG_TX_IRQ_WEN (CFG_TX_IRQ_WEN),  .CFG_TX_IRQ_RST (CFG_TX_IRQ_RST),
        .CFG_RX_BDR_WEN (CFG_RX_BDR_WEN),  .CFG_RX_BDR_RST (CFG_RX_BDR_RST),
        .CFG_RX_SMP_WEN (CFG_RX_SMP_WEN),  .CFG_RX_SMP_RST (CFG_RX_SMP_RST),
        .CFG_RX_IRQ_WEN (CFG_RX_IRQ_WEN),  .CFG_RX_IRQ_RST (CFG_RX_IRQ_RST),
        // system interface parameters
        .SYS_DAT  (DAT),
        // TCB parameters
        .SYS_MIN  (SYS_MIN)
    ) uart (
        // UART signals
        .uart_rxd (uart_rxd),
        .uart_txd (uart_txd),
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
        .irq_tx   (irq_tx),
        .irq_rx   (irq_rx)
    );

    // TCB status response
    assign sub_rsp_err = 1'b0;

    // TCB backpressure
    assign sub_req_rdy = 1'b1;

endmodule: tcb_comp_dev_uart

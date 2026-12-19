package rvspeccore.checker

import chisel3._
import chisel3.util._
import chiseltest._
import org.scalatest.flatspec.AnyFlatSpec
import rvspeccore.core._
import rvspeccore.core.tool.TLBSig
import rvspeccore.core.spec.instset.IBaseInsts

class CheckerRepairRegressionSpec extends AnyFlatSpec with ChiselScalatestTester {
  private class Harness(stateful: Boolean) extends Module {
    implicit val config: RVConfig = RVConfig(
      "XLEN"       -> 64,
      "extensions" -> Seq("Zicsr", "S", "U"),
      "functions"  -> Seq("Privileged", "TLB"),
      "formal"     -> Seq("CheckMem", "CheckNPC")
    )
    implicit val XLEN: Int = 64
    val io = IO(new Bundle {
      val valid = Input(Bool())
      val sync  = Input(Bool())
      val pte   = Input(UInt(64.W))
      val fault = Input(Bool())
    })
    val suppliedState = State.wireInit()
    suppliedState.pc                 := 0x1000.U
    suppliedState.privilege.mode     := 1.U
    suppliedState.privilege.csr.satp := (BigInt(8) << 60).U
    def commit(port: InstCommit): Unit = {
      port.valid := io.valid
      port.inst  := Mux(io.sync, 0.U, 0x13.U)
      port.pc    := 0x1000.U
      port.npc   := Mux(io.sync, 0x1000.U, Mux(io.fault, 0.U, 0x1004.U))
      port.excp  := io.fault && !io.sync
    }
    def reports(data: TLBSig, fetch: TLBSig, mem: MemIO): Unit = {
      mem   := 0.U.asTypeOf(new MemIO)
      data  := 0.U.asTypeOf(new TLBSig)
      fetch := 0.U.asTypeOf(new TLBSig)
      // Only the instruction source is driven. Old DT-only wiring cannot
      // correctly execute the X=1 case using these reports.
      fetch.read.valid    := io.valid && !io.sync
      fetch.read.addr     := 0.U // SATP.PPN=0, VPN[2]=0
      fetch.read.level    := 2.U
      fetch.read.memWidth := 64.U
      fetch.read.data     := io.pte
    }
    if (stateful) {
      val addi    = (new IBaseInsts {}).ADDI
      val checker = Module(new CheckerWithState(false, Some(addi)))
      commit(checker.io.instCommit)
      checker.io.state := suppliedState
      checker.io.event := 0.U.asTypeOf(new ConnectHelper.EventSig())
      when(io.valid && !io.sync && io.fault) {
        checker.io.event.valid         := true.B
        checker.io.event.cause         := 12.U
        checker.io.event.exceptionPC   := 0x1000.U
        checker.io.event.exceptionInst := 0x13.U
      }
      reports(checker.io.dtlbmem.get, checker.io.itlbmem.get, checker.io.mem.get)
    } else {
      val checker = Module(new CheckerWithAction(false))
      commit(checker.io.instCommit)
      checker.io.privilege := suppliedState.privilege
      checker.io.writeback := 0.U.asTypeOf(new WriteBack)
      reports(checker.io.dtlbmem.get, checker.io.itlbmem.get, checker.io.mem.get)
    }
  }

  behavior of "Instruction page-table report wiring"
  for (stateful <- Seq(false, true)) {
    it should s"drive actual fetch translation in ${if (stateful) "CheckerWithState" else "CheckerWithAction"}" in {
      test(new Harness(stateful)) { c =>
        c.io.valid.poke(false.B); c.io.sync.poke(false.B)
        c.io.pte.poke(0xcb.U); c.io.fault.poke(false.B); c.clock.step()
        for ((pte, fault) <- Seq(0xcb -> false, 0xc3 -> true, 0xcb -> false)) {
          if (stateful) {
            c.io.sync.poke(true.B); c.io.valid.poke(true.B); c.io.fault.poke(false.B)
            c.clock.step(); c.io.sync.poke(false.B)
          }
          c.io.valid.poke(true.B); c.io.pte.poke(pte.U); c.io.fault.poke(fault.B)
          c.clock.step() // production checker validates expected trap and next PC
          c.io.valid.poke(false.B); c.io.fault.poke(false.B); c.clock.step()
        }
      }
    }
  }
}
